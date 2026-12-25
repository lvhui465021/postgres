/*-------------------------------------------------------------------------
 *
 * execExpr.c
 * 	  表达式求值基础设施。
 *
 * 	在执行器启动期间，我们使用 ExecInitExpr() 等函数将每棵表达式树
 * 	（此前已由解析器和规划器处理）编译为一个 ExprState。这会将表达式树
 * 	转换为一个扁平的 ExprEvalSteps 数组，可将其视为程序中的指令序列。
 * 	在运行时，我们从第一条指令开始依次执行各个步骤，直到遇到
 * 	EEOP_DONE_{RETURN|NO_RETURN} 操作码。
 *
 * 	本文件包含 "编译" 逻辑。它独立于我们所使用的具体执行技术
 * 	（switch 语句、计算 goto、JIT 编译等）。
 *
 * 	有关背景信息，请参见 src/backend/executor/README，特别是
 * 	"Expression Trees and ExprState nodes"、"Expression Initialization"
 * 	和 "Expression Evaluation" 章节。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/execExpr.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/nbtree.h"
#include "catalog/objectaccess.h"
#include "catalog/pg_proc.h"
#include "catalog/pg_type.h"
#include "executor/execExpr.h"
#include "executor/nodeSubplan.h"
#include "funcapi.h"
#include "jit/jit.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "nodes/subscripting.h"
#include "optimizer/optimizer.h"
#include "pgstat.h"
#include "utils/acl.h"
#include "utils/array.h"
#include "utils/builtins.h"
#include "utils/jsonfuncs.h"
#include "utils/jsonpath.h"
#include "utils/lsyscache.h"
#include "utils/typcache.h"


typedef struct ExprSetupInfo
{
	/*
	 * 从 inner/outer/scan/old/new 元组槽中获取的最大属性号：
	 */
	AttrNumber	last_inner;
	AttrNumber	last_outer;
	AttrNumber	last_scan;
	AttrNumber	last_old;
	AttrNumber	last_new;
	/* 表达式中出现的 MULTIEXPR SubPlan 节点： */
	List	   *multiexpr_subplans;
} ExprSetupInfo;

static void ExecReadyExpr(ExprState *state);
static void ExecInitExprRec(Expr *node, ExprState *state,
							Datum *resv, bool *resnull);
static void ExecInitFunc(ExprEvalStep *scratch, Expr *node, List *args,
						 Oid funcid, Oid inputcollid,
						 ExprState *state);
static void ExecInitSubPlanExpr(SubPlan *subplan,
								ExprState *state,
								Datum *resv, bool *resnull);
static void ExecCreateExprSetupSteps(ExprState *state, Node *node);
static void ExecPushExprSetupSteps(ExprState *state, ExprSetupInfo *info);
static bool expr_setup_walker(Node *node, ExprSetupInfo *info);
static bool ExecComputeSlotInfo(ExprState *state, ExprEvalStep *op);
static void ExecInitWholeRowVar(ExprEvalStep *scratch, Var *variable,
								ExprState *state);
static void ExecInitSubscriptingRef(ExprEvalStep *scratch,
									SubscriptingRef *sbsref,
									ExprState *state,
									Datum *resv, bool *resnull);
static bool isAssignmentIndirectionExpr(Expr *expr);
static void ExecInitCoerceToDomain(ExprEvalStep *scratch, CoerceToDomain *ctest,
								   ExprState *state,
								   Datum *resv, bool *resnull);
static void ExecBuildAggTransCall(ExprState *state, AggState *aggstate,
								  ExprEvalStep *scratch,
								  FunctionCallInfo fcinfo, AggStatePerTrans pertrans,
								  int transno, int setno, int setoff, bool ishash,
								  bool nullcheck);
static void ExecInitJsonExpr(JsonExpr *jsexpr, ExprState *state,
							 Datum *resv, bool *resnull,
							 ExprEvalStep *scratch);
static void ExecInitJsonCoercion(ExprState *state, JsonReturning *returning,
								 ErrorSaveContext *escontext, bool omit_quotes,
								 bool exists_coerce,
								 Datum *resv, bool *resnull);


/*
 * ExecInitExpr：为执行准备表达式树
 *
 * 此函数构建并返回一个实现给定 Expr 节点树的 ExprState。返回的
 * ExprState 随后可交给 ExecEvalExpr 执行。由于对 ExecInitExpr 和
 * ExecEvalExpr 而言，Expr 树本身是只读的，因此同一计划树的多次不同
 * 执行可以并发进行。（但请注意，ExprState 在运行时会发生变化，因此
 * 不能并发复用。）
 *
 * 必须在生命周期至少覆盖该表达式重复执行需求的内存上下文中调用
 * 此函数。通常该上下文与关联 ExprContext 的每查询（per-query）上下文
 * 相同。
 *
 * 树中发现的任何 Aggref、WindowFunc 或 SubPlan 节点都会被添加到父
 * PlanState 持有的相应节点列表中。
 *
 * 注意：不存在 ExecEndExpr 函数；我们假设所需的任何资源清理都可以
 * 通过直接释放构建该状态树的内存上下文来完成。需要额外清理工作的
 * 函数可以在 ExprContext 中注册关闭回调。
 *
 * 	'node' 是待编译表达式树的根节点。
 * 	'parent' 是拥有该表达式的 PlanState 节点。
 *
 * 如果正在准备的表达式不与计划树关联，'parent' 可以为 NULL。
 * （若如此，其中不能包含聚合或子计划。）此类情况通常应经由
 * ExecPrepareExpr 调用，而不是直接调用此处。
 *
 * 此外，如果 'node' 为 NULL，我们直接返回 NULL。这对某些可能存在
 * 也可能不存在待编译表达式的调用方很方便。请注意，不能将 NULL 的
 * ExprState 指针交给 ExecEvalExpr，但 ExecQual 和 ExecCheck 可以接受它
 * （并将其视为 "true"）。
 */
ExprState *
ExecInitExpr(Expr *node, PlanState *parent)
{
	ExprState  *state;
	ExprEvalStep scratch = {0};

	/* 特殊情况：NULL 表达式生成 NULL ExprState 指针 */
	if (node == NULL)
		return NULL;

	/* 使用空步骤列表初始化 ExprState */
	state = makeNode(ExprState);
	state->expr = node;
	state->parent = parent;
	state->ext_params = NULL;

	/* 按需插入设置（setup）步骤 */
	ExecCreateExprSetupSteps(state, (Node *) node);

	/* 编译表达式本体 */
	ExecInitExprRec(node, state, &state->resvalue, &state->resnull);

	/* 最后追加一个 DONE 步骤 */
	scratch.opcode = EEOP_DONE_RETURN;
	ExprEvalPushStep(state, &scratch);

	ExecReadyExpr(state);

	return state;
}

/*
 * ExecInitExprWithParams：为执行准备独立的表达式树
 *
 * 这与 ExecInitExpr 相同，区别在于没有父 PlanState，而是可能提供
 * 描述 PARAM_EXTERN 参数的 ParamListInfo。
 */
ExprState *
ExecInitExprWithParams(Expr *node, ParamListInfo ext_params)
{
	ExprState  *state;
	ExprEvalStep scratch = {0};

	/* 特殊情况：NULL 表达式生成 NULL ExprState 指针 */
	if (node == NULL)
		return NULL;

	/* 使用空步骤列表初始化 ExprState */
	state = makeNode(ExprState);
	state->expr = node;
	state->parent = NULL;
	state->ext_params = ext_params;

	/* 按需插入设置（setup）步骤 */
	ExecCreateExprSetupSteps(state, (Node *) node);

	/* 编译表达式本体 */
	ExecInitExprRec(node, state, &state->resvalue, &state->resnull);

	/* 最后追加一个 DONE 步骤 */
	scratch.opcode = EEOP_DONE_RETURN;
	ExprEvalPushStep(state, &scratch);

	ExecReadyExpr(state);

	return state;
}

/*
 * ExecInitQual：准备供 ExecQual 执行的过滤条件（qual）
 *
 * 准备合取布尔表达式（具有隐式 AND 语义的 qual 列表）的求值，若没有
 * 子表达式为 false 则返回 true。
 *
 * 如果列表为空，必须返回 true。由于这是非常常见的情况，我们进一步
 * 优化为返回 NULL ExprState 指针，而不是构造一个计算常量 TRUE 的
 * ExprState。（ExecQual 的某些热点调用方会检测这种情况，从而完全避免
 * 调用 ExecQual。）
 *
 * 如果任何子表达式产生 NULL，则该合取式的结果为 false。这使得 ExecQual
 * 主要用于评估 WHERE 子句，因为 SQL 规定 WHERE 结果为空值的元组不会
 * 被选中。
 */
ExprState *
ExecInitQual(List *qual, PlanState *parent)
{
	ExprState  *state;
	ExprEvalStep scratch = {0};
	List	   *adjust_jumps = NIL;

	/* 针对空约束列表进行短路（此处及 ExecQual 中） */
	if (qual == NIL)
		return NULL;

	Assert(IsA(qual, List));

	state = makeNode(ExprState);
	state->expr = (Expr *) qual;
	state->parent = parent;
	state->ext_params = NULL;

	/* 将表达式标记为供 ExecQual() 使用 */
	state->flags = EEO_FLAG_IS_QUAL;

	/* 按需插入设置（setup）步骤 */
	ExecCreateExprSetupSteps(state, (Node *) qual);

	/*
	 * ExecQual() 需要对返回 NULL 的表达式返回 false。这使我们能够在首次
	 * 遇到 NULL 时短路求值。由于 qual 求值是热点路径，因此值得使用一个比
	 * BOOL_AND（其 NULL 处理更复杂）更简单的专用操作码来进行 qual 求值。
	 */
	scratch.opcode = EEOP_QUAL;

	/*
	 * 我们可以使用 ExprState 的 resvalue/resnull 作为每个 qual 表达式的目标。
	 */
	scratch.resvalue = &state->resvalue;
	scratch.resnull = &state->resnull;

	foreach_ptr(Expr, node, qual)
	{
		/* 先对表达式求值 */
		ExecInitExprRec(node, state, &state->resvalue, &state->resnull);

		/* 然后生成 EEOP_QUAL 以检测其是否为 false（或 NULL） */
		scratch.d.qualexpr.jumpdone = -1;
		ExprEvalPushStep(state, &scratch);
		adjust_jumps = lappend_int(adjust_jumps,
								   state->steps_len - 1);
	}

	/* 调整跳转目标 */
	foreach_int(jump, adjust_jumps)
	{
		ExprEvalStep *as = &state->steps[jump];

		Assert(as->opcode == EEOP_QUAL);
		Assert(as->d.qualexpr.jumpdone == -1);
		as->d.qualexpr.jumpdone = state->steps_len;
	}

	/*
	 * 最后，我们无需再做其他操作。最后一个 qual 表达式必定产生了 TRUE，
	 * 且其结果已存储在所需的输出位置中，因此已完成。
	 */
	scratch.opcode = EEOP_DONE_RETURN;
	ExprEvalPushStep(state, &scratch);

	ExecReadyExpr(state);

	return state;
}

/*
 * ExecInitCheck：准备供 ExecCheck 执行的检查约束
 *
 * 这与 ExecInitQual/ExecQual 非常相似，区别在于合取式的 NULL 结果会被
 * 视为 TRUE。此行为适用于评估 CHECK 约束，因为 SQL 规定结果为 NULL 的
 * 约束条件不算作失败。
 *
 * 请注意，与 ExecInitQual 一样，此函数预期输入采用隐式 AND 格式。如果
 * ExecCheck 的调用方持有普通显式 AND 格式的表达式，只需调用 ExecInitExpr
 * 即可生成适用于 ExecCheck 的输入。
 */
ExprState *
ExecInitCheck(List *qual, PlanState *parent)
{
	/* 针对空约束列表进行短路（此处及 ExecCheck 中） */
	if (qual == NIL)
		return NULL;

	Assert(IsA(qual, List));

	/*
	 * 只需将隐式 AND 列表转换为显式 AND（如果有多于一项），然后按常规方式
	 * 编译。与 ExecQual 不同，我们不能在 NULL 结果处短路，因此需要常规的
	 * AND 行为。
	 */
	return ExecInitExpr(make_ands_explicit(qual), parent);
}

/*
 * 对表达式列表调用 ExecInitExpr()，返回 ExprState 列表。
 */
List *
ExecInitExprList(List *nodes, PlanState *parent)
{
	List	   *result = NIL;
	ListCell   *lc;

	foreach(lc, nodes)
	{
		Expr	   *e = lfirst(lc);

		result = lappend(result, ExecInitExpr(e, parent));
	}

	return result;
}

/*
 * 		ExecBuildProjectionInfo
 *
 * 构建一个 ProjectionInfo 节点，用于在给定的 econtext 中对给定的 tlist
 * 求值，并将结果存入元组槽中。（调用方必须确保该元组槽的描述符与 tlist
 * 匹配！）
 *
 * inputDesc 可以为 NULL，但如果不为 NULL，我们会检查 tlist 中的简单 Var
 * 是否与描述符匹配。对于关系扫描计划节点，提供 inputDesc 很重要，它作为
 * 交叉检查，确保关系自计划制定后未被更改。在计划的更高层，则无需重新检查。
 *
 * 此功能通过在内部构建一个一次完成整个投影操作的 ExprState 来实现。
 *
 * 注意：在 PG v10 之前，targetList 是 ExprState 列表；现在它应为规划器
 * 创建的目标列表，因为编译工作在此处完成。
 */
ProjectionInfo *
ExecBuildProjectionInfo(List *targetList,
						ExprContext *econtext,
						TupleTableSlot *slot,
						PlanState *parent,
						TupleDesc inputDesc)
{
	ProjectionInfo *projInfo = makeNode(ProjectionInfo);
	ExprState  *state;
	ExprEvalStep scratch = {0};
	ListCell   *lc;

	projInfo->pi_exprContext = econtext;
	/* 我们将 ExprState 嵌入到 ProjectionInfo 中，以避免额外的 palloc */
	projInfo->pi_state.type = T_ExprState;
	state = &projInfo->pi_state;
	state->expr = (Expr *) targetList;
	state->parent = parent;
	state->ext_params = NULL;

	state->resultslot = slot;

	/* 按需插入设置（setup）步骤 */
	ExecCreateExprSetupSteps(state, (Node *) targetList);

	/* 现在编译每个 tlist 列 */
	foreach(lc, targetList)
	{
		TargetEntry *tle = lfirst_node(TargetEntry, lc);
		Var		   *variable = NULL;
		AttrNumber	attnum = 0;
		bool		isSafeVar = false;

		/*
		 * 如果 tlist 表达式是安全的非系统 Var，则使用快速路径的 ASSIGN_*_VAR
		 * 操作码。"安全" 意味着我们在计划启动期间不需要应用
		 * CheckVarSlotCompatibility()。如果提供了源槽描述符，我们在此处执行
		 * 等效测试；如果未提供，则假设无需检查，因为当前处理的是非关系扫描
		 * 层级的表达式。
		 */
		if (tle->expr != NULL &&
			IsA(tle->expr, Var) &&
			((Var *) tle->expr)->varattno > 0)
		{
			/* 非系统 Var，但它有多安全？ */
			variable = (Var *) tle->expr;
			attnum = variable->varattno;

			if (inputDesc == NULL)
				isSafeVar = true;	/* 无法检查，直接假设没问题 */
			else if (attnum <= inputDesc->natts)
			{
				Form_pg_attribute attr = TupleDescAttr(inputDesc, attnum - 1);

				/*
				 * 如果用户属性已被删除或类型不匹配，不要使用 ASSIGN_*_VAR。而是交给
				 * 常规表达式机制处理（它可能会报错）。
				 */
				if (!attr->attisdropped && variable->vartype == attr->atttypid)
				{
					isSafeVar = true;
				}
			}
		}

		if (isSafeVar)
		{
			/* 快速路径：直接生成一个 EEOP_ASSIGN_*_VAR 步骤 */
			switch (variable->varno)
			{
				case INNER_VAR:
					/* 从 inner 节点获取元组 */
					scratch.opcode = EEOP_ASSIGN_INNER_VAR;
					break;

				case OUTER_VAR:
					/* 从 outer 节点获取元组 */
					scratch.opcode = EEOP_ASSIGN_OUTER_VAR;
					break;

					/* INDEX_VAR 由 default 分支处理 */

				default:

					/*
					 * 从正在扫描的关系获取元组，或者如果请求了旧值/新值，则从 old/new
					 * 元组槽中获取。
					 */
					switch (variable->varreturningtype)
					{
						case VAR_RETURNING_DEFAULT:
							scratch.opcode = EEOP_ASSIGN_SCAN_VAR;
							break;
						case VAR_RETURNING_OLD:
							scratch.opcode = EEOP_ASSIGN_OLD_VAR;
							state->flags |= EEO_FLAG_HAS_OLD;
							break;
						case VAR_RETURNING_NEW:
							scratch.opcode = EEOP_ASSIGN_NEW_VAR;
							state->flags |= EEO_FLAG_HAS_NEW;
							break;
					}
					break;
			}

			scratch.d.assign_var.attnum = attnum - 1;
			scratch.d.assign_var.resultnum = tle->resno - 1;
			ExprEvalPushStep(state, &scratch);
		}
		else
		{
			/*
			 * 否则，按常规方式编译该列表达式。
			 *
			 * 我们不能让表达式直接求值到结果槽中，因为结果槽（以及 exprstate 本身）
			 * 在多次执行之间可能会发生变化。因此，我们改为先求值到 ExprState 的
			 * resvalue/resnull 中，然后再移入结果槽。
			 */
			ExecInitExprRec(tle->expr, state,
							&state->resvalue, &state->resnull);

			/*
			 * 该列可能会在上层节点中被多次引用，因此强制将其值设为只读（R/O）——
			 * 但仅在它可能是扩展 Datum 时才这样做。
			 */
			if (get_typlen(exprType((Node *) tle->expr)) == -1)
				scratch.opcode = EEOP_ASSIGN_TMP_MAKE_RO;
			else
				scratch.opcode = EEOP_ASSIGN_TMP;
			scratch.d.assign_tmp.resultnum = tle->resno - 1;
			ExprEvalPushStep(state, &scratch);
		}
	}

	scratch.opcode = EEOP_DONE_NO_RETURN;
	ExprEvalPushStep(state, &scratch);

	ExecReadyExpr(state);

	return projInfo;
}

/*
 * 		ExecBuildUpdateProjection
 *
 * 构建一个 ProjectionInfo 节点，用于在 UPDATE 期间构造新元组。投影将在
 * 给定的 econtext 中执行，结果存入给定的元组槽中。（调用方必须确保该
 * 元组槽具有与目标关系匹配的描述符！）
 *
 * 当 evalTargetList 为 false 时，targetList 包含已由子计划节点计算好
 * 的 UPDATE ... SET 表达式；假设此 tlist 中的值在 "outer" 元组槽中可用。
 * 当 evalTargetList 为 true 时，targetList 包含必须计算的 UPDATE ... SET
 * 表达式（其中可能包含对 outer、inner 或 scan 元组槽的引用）。
 *
 * 无论哪种情况，targetColnos 都包含与 targetList 的非 resjunk 条目对应
 * 的目标列号列表。tlist 的值会被赋给结果元组槽的这些列。未在
 * targetColnos 中列出的目标列从 UPDATE 的旧元组填充，假设旧元组在
 * "scan" 元组槽中可用。
 *
 * targetList 还可以包含 resjunk 列。如果 evalTargetList 为 true，这些
 * 列必须求值，但其值会被丢弃。
 *
 * relDesc 必须描述我们打算更新的关系。
 *
 * 这基本上是 ExecBuildProjectionInfo 的特化变体。不过，它还会执行等效于
 * ExecCheckPlanOutput 的合理性检查。由于我们从不构建等效于整个待赋值元组
 * 的普通 tlist，没有方便的方式调用 ExecCheckPlanOutput，因此必须在此处
 * 执行安全检查。
 */
ProjectionInfo *
ExecBuildUpdateProjection(List *targetList,
						  bool evalTargetList,
						  List *targetColnos,
						  TupleDesc relDesc,
						  ExprContext *econtext,
						  TupleTableSlot *slot,
						  PlanState *parent)
{
	ProjectionInfo *projInfo = makeNode(ProjectionInfo);
	ExprState  *state;
	int			nAssignableCols;
	bool		sawJunk;
	Bitmapset  *assignedCols;
	ExprSetupInfo deform = {0, 0, 0, 0, 0, NIL};
	ExprEvalStep scratch = {0};
	int			outerattnum;
	ListCell   *lc,
			   *lc2;

	projInfo->pi_exprContext = econtext;
	/* 我们将 ExprState 嵌入到 ProjectionInfo 中，以避免额外的 palloc */
	projInfo->pi_state.type = T_ExprState;
	state = &projInfo->pi_state;
	if (evalTargetList)
		state->expr = (Expr *) targetList;
	else
		state->expr = NULL;		/* 未使用 */
	state->parent = parent;
	state->ext_params = NULL;

	state->resultslot = slot;

	/*
	 * 检查 targetList 以确定有多少非 resjunk 列，并验证非 resjunk 列位于
	 * resjunk 列之前。
	 */
	nAssignableCols = 0;
	sawJunk = false;
	foreach(lc, targetList)
	{
		TargetEntry *tle = lfirst_node(TargetEntry, lc);

		if (tle->resjunk)
			sawJunk = true;
		else
		{
			if (sawJunk)
				elog(ERROR, "subplan target list is out of order");
			nAssignableCols++;
		}
	}

	/* 每个非 resjunk 列应对应一个 targetColnos 条目 */
	if (nAssignableCols != list_length(targetColnos))
		elog(ERROR, "targetColnos does not match subplan target list");

	/*
	 * 为 targetColnos 中的列构建位图集（bitmapset）。（我们本可以使用
	 * list_member_int() 测试，但在列数很多时这会导致 O(N^2) 行为的风险。）
	 */
	assignedCols = NULL;
	foreach(lc, targetColnos)
	{
		AttrNumber	targetattnum = lfirst_int(lc);

		assignedCols = bms_add_member(assignedCols, targetattnum);
	}

	/*
	 * 我们需要插入 EEOP_*_FETCHSOME 步骤，以确保输入元组已被充分解构。
	 * scan 元组必须至少解构到我们所需的最后一个旧列。
	 */
	for (int attnum = relDesc->natts; attnum > 0; attnum--)
	{
		CompactAttribute *attr = TupleDescCompactAttr(relDesc, attnum - 1);

		if (attr->attisdropped)
			continue;
		if (bms_is_member(attnum, assignedCols))
			continue;
		deform.last_scan = attnum;
		break;
	}

	/*
	 * 如果我们要实际计算 tlist，也将其输入需求合并进来；否则，只需要获取
	 * "outer" 元组中相应数量的列。
	 */
	if (evalTargetList)
		expr_setup_walker((Node *) targetList, &deform);
	else
		deform.last_outer = nAssignableCols;

	ExecPushExprSetupSteps(state, &deform);

	/*
	 * 现在生成代码来计算 tlist 的可赋值表达式，或从 outer 元组获取它们，并顺便
	 * 验证它们的数据类型是否正确。上面的检查确保 forboth() 将精确遍历所有
	 * 非 resjunk 列。注意，我们不会对剩余的任何 resjunk 列进行求值。
	 */
	outerattnum = 0;
	forboth(lc, targetList, lc2, targetColnos)
	{
		TargetEntry *tle = lfirst_node(TargetEntry, lc);
		AttrNumber	targetattnum = lfirst_int(lc2);
		Form_pg_attribute attr;

		Assert(!tle->resjunk);

		/*
		 * 应用与 ExecCheckPlanOutput() 相当的合理性检查。
		 */
		if (targetattnum <= 0 || targetattnum > relDesc->natts)
			ereport(ERROR,
					(errcode(ERRCODE_DATATYPE_MISMATCH),
					 errmsg("table row type and query-specified row type do not match"),
					 errdetail("Query has too many columns.")));
		attr = TupleDescAttr(relDesc, targetattnum - 1);

		if (attr->attisdropped)
			ereport(ERROR,
					(errcode(ERRCODE_DATATYPE_MISMATCH),
					 errmsg("table row type and query-specified row type do not match"),
					 errdetail("Query provides a value for a dropped column at ordinal position %d.",
							   targetattnum)));
		if (exprType((Node *) tle->expr) != attr->atttypid)
			ereport(ERROR,
					(errcode(ERRCODE_DATATYPE_MISMATCH),
					 errmsg("table row type and query-specified row type do not match"),
					 errdetail("Table has type %s at ordinal position %d, but query expects %s.",
							   format_type_be(attr->atttypid),
							   targetattnum,
							   format_type_be(exprType((Node *) tle->expr)))));

		/* 好了，生成执行赋值的代码。 */
		if (evalTargetList)
		{
			/*
			 * 我们必须对 TLE 的表达式求值并赋值。我们不像 ExecBuildProjectionInfo
			 * 那样为 "安全" Var 大费周章；这是一条使用相对较少的路径，不值得为此
			 * 增加额外代码。
			 */
			ExecInitExprRec(tle->expr, state,
							&state->resvalue, &state->resnull);
			/* 此处也无需担心只读性。 */
			scratch.opcode = EEOP_ASSIGN_TMP;
			scratch.d.assign_tmp.resultnum = targetattnum - 1;
			ExprEvalPushStep(state, &scratch);
		}
		else
		{
			/* 直接从 outer 元组赋值。 */
			scratch.opcode = EEOP_ASSIGN_OUTER_VAR;
			scratch.d.assign_var.attnum = outerattnum;
			scratch.d.assign_var.resultnum = targetattnum - 1;
			ExprEvalPushStep(state, &scratch);
		}
		outerattnum++;
	}

	/*
	 * 现在生成代码以复制所有未被赋值的旧列，并确保已删除的列设为 NULL。
	 */
	for (int attnum = 1; attnum <= relDesc->natts; attnum++)
	{
		CompactAttribute *attr = TupleDescCompactAttr(relDesc, attnum - 1);

		if (attr->attisdropped)
		{
			/* 将空值放入 ExprState 的 resvalue/resnull 中 ... */
			scratch.opcode = EEOP_CONST;
			scratch.resvalue = &state->resvalue;
			scratch.resnull = &state->resnull;
			scratch.d.constval.value = (Datum) 0;
			scratch.d.constval.isnull = true;
			ExprEvalPushStep(state, &scratch);
			/* ... 然后将其赋给结果槽 */
			scratch.opcode = EEOP_ASSIGN_TMP;
			scratch.d.assign_tmp.resultnum = attnum - 1;
			ExprEvalPushStep(state, &scratch);
		}
		else if (!bms_is_member(attnum, assignedCols))
		{
			/* 类型肯定正确，因此无需检查 */
			scratch.opcode = EEOP_ASSIGN_SCAN_VAR;
			scratch.d.assign_var.attnum = attnum - 1;
			scratch.d.assign_var.resultnum = attnum - 1;
			ExprEvalPushStep(state, &scratch);
		}
	}

	scratch.opcode = EEOP_DONE_NO_RETURN;
	ExprEvalPushStep(state, &scratch);

	ExecReadyExpr(state);

	return projInfo;
}

/*
 * ExecPrepareExpr --- 在正常计划树上下文之外初始化表达式执行。
 *
 * 它与 ExecInitExpr 的区别在于，我们不假设调用方已在 EState 的每查询
 * 上下文中运行。此外，我们会将传入的表达式树交给 expression_planner()
 * 处理，以准备执行。（在普通计划树中，常规规划过程已对表达式做了相应
 * 转换，但独立表达式尚未经历该过程。）
 */
ExprState *
ExecPrepareExpr(Expr *node, EState *estate)
{
	ExprState  *result;
	MemoryContext oldcontext;

	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	node = expression_planner(node);

	result = ExecInitExpr(node, NULL);

	MemoryContextSwitchTo(oldcontext);

	return result;
}

/*
 * ExecPrepareQual --- 在正常计划树上下文之外初始化过滤条件（qual）执行。
 *
 * 它与 ExecInitQual 的区别在于，我们不假设调用方已在 EState 的每查询
 * 上下文中运行。此外，我们会将传入的表达式树交给 expression_planner()
 * 处理，以准备执行。（在普通计划树中，常规规划过程已对表达式做了相应
 * 转换，但独立表达式尚未经历该过程。）
 */
ExprState *
ExecPrepareQual(List *qual, EState *estate)
{
	ExprState  *result;
	MemoryContext oldcontext;

	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	qual = (List *) expression_planner((Expr *) qual);

	result = ExecInitQual(qual, NULL);

	MemoryContextSwitchTo(oldcontext);

	return result;
}

/*
 * ExecPrepareCheck -- 在正常计划树上下文之外初始化检查约束执行。
 *
 * 详见 ExecPrepareExpr() 和 ExecInitCheck()。
 */
ExprState *
ExecPrepareCheck(List *qual, EState *estate)
{
	ExprState  *result;
	MemoryContext oldcontext;

	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	qual = (List *) expression_planner((Expr *) qual);

	result = ExecInitCheck(qual, NULL);

	MemoryContextSwitchTo(oldcontext);

	return result;
}

/*
 * 对 Expr 列表的每个成员调用 ExecPrepareExpr()，并返回 ExprState 列表。
 *
 * 详见 ExecPrepareExpr()。
 */
List *
ExecPrepareExprList(List *nodes, EState *estate)
{
	List	   *result = NIL;
	MemoryContext oldcontext;
	ListCell   *lc;

	/* 确保列表单元节点也在正确的上下文中 */
	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	foreach(lc, nodes)
	{
		Expr	   *e = (Expr *) lfirst(lc);

		result = lappend(result, ExecPrepareExpr(e, estate));
	}

	MemoryContextSwitchTo(oldcontext);

	return result;
}

/*
 * ExecCheck - 评估检查约束
 *
 * 对于检查约束，NULL 结果被视为 TRUE，即约束通过。
 *
 * 如果调用方持有的约束为隐式 AND 格式，则可能已通过 ExecInitCheck
 * （也可能经由 ExecPrepareCheck）准备；但经 ExecInitExpr 或
 * ExecPrepareExpr 准备的常规布尔表达式同样适用。
 */
bool
ExecCheck(ExprState *state, ExprContext *econtext)
{
	Datum		ret;
	bool		isnull;

	/* 针对空约束列表进行短路（此处及 ExecInitCheck 中） */
	if (state == NULL)
		return true;

	/* 验证表达式不是使用 ExecInitQual 编译的 */
	Assert(!(state->flags & EEO_FLAG_IS_QUAL));

	ret = ExecEvalExprSwitchContext(state, econtext, &isnull);

	if (isnull)
		return true;

	return DatumGetBool(ret);
}

/*
 * 准备已编译的表达式以供执行。在执行任何 ExprState 之前都必须调用此函数。
 *
 * 注意：尽管目前它仅调用 ExecReadyInterpretedExpr()，未来很可能会扩展以
 * 支持更多表达式求值方法。因此应调用此函数，而不是直接调用
 * ExecReadyInterpretedExpr()。
 */
static void
ExecReadyExpr(ExprState *state)
{
	if (jit_compile_expr(state))
		return;

	ExecReadyInterpretedExpr(state);
}

/*
 * 将计算 node 所需的步骤追加到 ExprState->steps，必要时会递归处理 node
 * 的子表达式。
 *
 * node - 待求值的表达式
 * state - 待追加所需操作的 ->steps 所属的 ExprState
 * resv / resnull - 存储 node 结果的位置
 */
static void
ExecInitExprRec(Expr *node, ExprState *state,
				Datum *resv, bool *resnull)
{
	ExprEvalStep scratch = {0};

	/* 防止因表达式过于复杂而导致栈溢出 */
	check_stack_depth();

	/* 步骤的输出位置始终是调用方指定的位置 */
	Assert(resv != NULL && resnull != NULL);
	scratch.resvalue = resv;
	scratch.resnull = resnull;

	/* case 分支应按照 enum NodeTag 中的顺序排列 */
	switch (nodeTag(node))
	{
		case T_Var:
			{
				Var		   *variable = (Var *) node;

				if (variable->varattno == InvalidAttrNumber)
				{
					/* 整行 Var */
					ExecInitWholeRowVar(&scratch, variable, state);
				}
				else if (variable->varattno <= 0)
				{
					/* 系统列 */
					scratch.d.var.attnum = variable->varattno;
					scratch.d.var.vartype = variable->vartype;
					scratch.d.var.varreturningtype = variable->varreturningtype;
					switch (variable->varno)
					{
						case INNER_VAR:
							scratch.opcode = EEOP_INNER_SYSVAR;
							break;
						case OUTER_VAR:
							scratch.opcode = EEOP_OUTER_SYSVAR;
							break;

							/* INDEX_VAR 由 default 分支处理 */

						default:
							switch (variable->varreturningtype)
							{
								case VAR_RETURNING_DEFAULT:
									scratch.opcode = EEOP_SCAN_SYSVAR;
									break;
								case VAR_RETURNING_OLD:
									scratch.opcode = EEOP_OLD_SYSVAR;
									state->flags |= EEO_FLAG_HAS_OLD;
									break;
								case VAR_RETURNING_NEW:
									scratch.opcode = EEOP_NEW_SYSVAR;
									state->flags |= EEO_FLAG_HAS_NEW;
									break;
							}
							break;
					}
				}
				else
				{
					/* 常规用户列 */
					scratch.d.var.attnum = variable->varattno - 1;
					scratch.d.var.vartype = variable->vartype;
					scratch.d.var.varreturningtype = variable->varreturningtype;
					switch (variable->varno)
					{
						case INNER_VAR:
							scratch.opcode = EEOP_INNER_VAR;
							break;
						case OUTER_VAR:
							scratch.opcode = EEOP_OUTER_VAR;
							break;

							/* INDEX_VAR 由 default 分支处理 */

						default:
							switch (variable->varreturningtype)
							{
								case VAR_RETURNING_DEFAULT:
									scratch.opcode = EEOP_SCAN_VAR;
									break;
								case VAR_RETURNING_OLD:
									scratch.opcode = EEOP_OLD_VAR;
									state->flags |= EEO_FLAG_HAS_OLD;
									break;
								case VAR_RETURNING_NEW:
									scratch.opcode = EEOP_NEW_VAR;
									state->flags |= EEO_FLAG_HAS_NEW;
									break;
							}
							break;
					}
				}

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_Const:
			{
				Const	   *con = (Const *) node;

				scratch.opcode = EEOP_CONST;
				scratch.d.constval.value = con->constvalue;
				scratch.d.constval.isnull = con->constisnull;

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_Param:
			{
				Param	   *param = (Param *) node;
				ParamListInfo params;

				switch (param->paramkind)
				{
					case PARAM_EXEC:
						scratch.opcode = EEOP_PARAM_EXEC;
						scratch.d.param.paramid = param->paramid;
						scratch.d.param.paramtype = param->paramtype;
						ExprEvalPushStep(state, &scratch);
						break;
					case PARAM_EXTERN:

						/*
						 * 如果存在相关的 ParamCompileHook，则使用它；否则编译标准的
						 * EEOP_PARAM_EXTERN 步骤。若提供了 ext_params，则其优先级高于父节点的
						 * EState（如有）中的信息。
						 */
						if (state->ext_params)
							params = state->ext_params;
						else if (state->parent &&
								 state->parent->state)
							params = state->parent->state->es_param_list_info;
						else
							params = NULL;
						if (params && params->paramCompile)
						{
							params->paramCompile(params, param, state,
												 resv, resnull);
						}
						else
						{
							scratch.opcode = EEOP_PARAM_EXTERN;
							scratch.d.param.paramid = param->paramid;
							scratch.d.param.paramtype = param->paramtype;
							ExprEvalPushStep(state, &scratch);
						}
						break;
					default:
						elog(ERROR, "unrecognized paramkind: %d",
							 (int) param->paramkind);
						break;
				}
				break;
			}

		case T_Aggref:
			{
				Aggref	   *aggref = (Aggref *) node;

				scratch.opcode = EEOP_AGGREF;
				scratch.d.aggref.aggno = aggref->aggno;

				if (state->parent && IsA(state->parent, AggState))
				{
					AggState   *aggstate = (AggState *) state->parent;

					aggstate->aggs = lappend(aggstate->aggs, aggref);
				}
				else
				{
					/* 规划器出错 */
					elog(ERROR, "Aggref found in non-Agg plan node");
				}

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_GroupingFunc:
			{
				GroupingFunc *grp_node = (GroupingFunc *) node;
				Agg		   *agg;

				if (!state->parent || !IsA(state->parent, AggState) ||
					!IsA(state->parent->plan, Agg))
					elog(ERROR, "GroupingFunc found in non-Agg plan node");

				scratch.opcode = EEOP_GROUPING_FUNC;

				agg = (Agg *) (state->parent->plan);

				if (agg->groupingSets)
					scratch.d.grouping_func.clauses = grp_node->cols;
				else
					scratch.d.grouping_func.clauses = NIL;

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_WindowFunc:
			{
				WindowFunc *wfunc = (WindowFunc *) node;
				WindowFuncExprState *wfstate = makeNode(WindowFuncExprState);

				wfstate->wfunc = wfunc;

				if (state->parent && IsA(state->parent, WindowAggState))
				{
					WindowAggState *winstate = (WindowAggState *) state->parent;
					int			nfuncs;

					winstate->funcs = lappend(winstate->funcs, wfstate);
					nfuncs = ++winstate->numfuncs;
					if (wfunc->winagg)
						winstate->numaggs++;

					/* 目前使用旧式表达式初始化聚合 */
					wfstate->args = ExecInitExprList(wfunc->args,
													 state->parent);
					wfstate->aggfilter = ExecInitExpr(wfunc->aggfilter,
													  state->parent);

					/*
					 * 如果窗口函数的参数中包含任何窗口函数，则报错；嵌套窗口函数在语义上
					 * 没有意义。（这本应在更早阶段捕获，但我们仍在此处做防御性检查。）
					 */
					if (nfuncs != winstate->numfuncs)
						ereport(ERROR,
								(errcode(ERRCODE_WINDOWING_ERROR),
								 errmsg("window function calls cannot be nested")));
				}
				else
				{
					/* 规划器出错 */
					elog(ERROR, "WindowFunc found in non-WindowAgg plan node");
				}

				scratch.opcode = EEOP_WINDOW_FUNC;
				scratch.d.window_func.wfstate = wfstate;
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_MergeSupportFunc:
			{
				/* 必定位于 MERGE 中，否则说明某处出错 */
				if (!state->parent ||
					!IsA(state->parent, ModifyTableState) ||
					((ModifyTableState *) state->parent)->operation != CMD_MERGE)
					elog(ERROR, "MergeSupportFunc found in non-merge plan node");

				scratch.opcode = EEOP_MERGE_SUPPORT_FUNC;
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_SubscriptingRef:
			{
				SubscriptingRef *sbsref = (SubscriptingRef *) node;

				ExecInitSubscriptingRef(&scratch, sbsref, state, resv, resnull);
				break;
			}

		case T_FuncExpr:
			{
				FuncExpr   *func = (FuncExpr *) node;

				ExecInitFunc(&scratch, node,
							 func->args, func->funcid, func->inputcollid,
							 state);
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_OpExpr:
			{
				OpExpr	   *op = (OpExpr *) node;

				ExecInitFunc(&scratch, node,
							 op->args, op->opfuncid, op->inputcollid,
							 state);
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_DistinctExpr:
			{
				DistinctExpr *op = (DistinctExpr *) node;

				ExecInitFunc(&scratch, node,
							 op->args, op->opfuncid, op->inputcollid,
							 state);

				/*
				 * 将调用指令的操作码修改为 EEOP_DISTINCT。
				 *
				 * XXX：历史上我们没有调用 pgstat 的函数使用统计基础设施——考虑到我们对
				 * 常规函数和操作符求值都会调用它，这似乎不一致。如果决定在此处启用，
				 * 我们可能需要为是否启用 FUSAGE 分别设置操作码。
				 */
				scratch.opcode = EEOP_DISTINCT;
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_NullIfExpr:
			{
				NullIfExpr *op = (NullIfExpr *) node;

				ExecInitFunc(&scratch, node,
							 op->args, op->opfuncid, op->inputcollid,
							 state);

				/*
				 * 如果第一个参数是 varlena 类型，我们需要确保传递给比较函数的值是
				 * 只读指针。
				 */
				scratch.d.func.make_ro =
					(get_typlen(exprType((Node *) linitial(op->args))) == -1);

				/*
				 * 将调用指令的操作码修改为 EEOP_NULLIF。
				 *
				 * XXX：历史上我们没有调用 pgstat 的函数使用统计基础设施——考虑到我们对
				 * 常规函数和操作符求值都会调用它，这似乎不一致。如果决定在此处启用，
				 * 我们可能需要为是否启用 FUSAGE 分别设置操作码。
				 */
				scratch.opcode = EEOP_NULLIF;
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_ScalarArrayOpExpr:
			{
				ScalarArrayOpExpr *opexpr = (ScalarArrayOpExpr *) node;
				Expr	   *scalararg;
				Expr	   *arrayarg;
				FmgrInfo   *finfo;
				FunctionCallInfo fcinfo;
				AclResult	aclresult;
				Oid			cmpfuncid;

				/*
				 * 选择正确的比较函数。当执行哈希化的 NOT IN 子句时，opfuncid 将是不等
				 * 比较函数，而 negfuncid 将设为相等比较函数。哈希探测需要使用相等函数。
				 */
				if (OidIsValid(opexpr->negfuncid))
				{
					Assert(OidIsValid(opexpr->hashfuncid));
					cmpfuncid = opexpr->negfuncid;
				}
				else
					cmpfuncid = opexpr->opfuncid;

				Assert(list_length(opexpr->args) == 2);
				scalararg = (Expr *) linitial(opexpr->args);
				arrayarg = (Expr *) lsecond(opexpr->args);

				/* 检查调用函数的权限 */
				aclresult = object_aclcheck(ProcedureRelationId, cmpfuncid,
											GetUserId(),
											ACL_EXECUTE);
				if (aclresult != ACLCHECK_OK)
					aclcheck_error(aclresult, OBJECT_FUNCTION,
								   get_func_name(cmpfuncid));
				InvokeFunctionExecuteHook(cmpfuncid);

				if (OidIsValid(opexpr->hashfuncid))
				{
					aclresult = object_aclcheck(ProcedureRelationId, opexpr->hashfuncid,
												GetUserId(),
												ACL_EXECUTE);
					if (aclresult != ACLCHECK_OK)
						aclcheck_error(aclresult, OBJECT_FUNCTION,
									   get_func_name(opexpr->hashfuncid));
					InvokeFunctionExecuteHook(opexpr->hashfuncid);
				}

				/* 设置主要的 fmgr 查找信息 */
				finfo = palloc0_object(FmgrInfo);
				fcinfo = palloc0(SizeForFunctionCallInfo(2));
				fmgr_info(cmpfuncid, finfo);
				fmgr_info_set_expr((Node *) node, finfo);
				InitFunctionCallInfoData(*fcinfo, finfo, 2,
										 opexpr->inputcollid, NULL, NULL);

				/*
				 * 如果设置了 hashfuncid，我们创建 EEOP_HASHED_SCALARARRAYOP 步骤而不是
				 * EEOP_SCALARARRAYOP。只要数组中的元素数量不是非常少，这就能提供比常规
				 * 线性搜索快得多的查找性能。
				 */
				if (OidIsValid(opexpr->hashfuncid))
				{
					/* 将标量直接求值到函数的左参数中 */
					ExecInitExprRec(scalararg, state,
									&fcinfo->args[0].value, &fcinfo->args[0].isnull);

					/*
					 * 将数组参数求值到我们的返回值位置中。这样做没有风险，因为返回值保证会被
					 * EEOP_HASHED_SCALARARRAYOP 覆盖，且不会传递给任何其他表达式。
					 */
					ExecInitExprRec(arrayarg, state, resv, resnull);

					/* 然后执行该操作 */
					scratch.opcode = EEOP_HASHED_SCALARARRAYOP;
					scratch.d.hashedscalararrayop.inclause = opexpr->useOr;
					scratch.d.hashedscalararrayop.finfo = finfo;
					scratch.d.hashedscalararrayop.fcinfo_data = fcinfo;
					scratch.d.hashedscalararrayop.saop = opexpr;


					ExprEvalPushStep(state, &scratch);
				}
				else
				{
					/* 将标量直接求值到函数的左参数中 */
					ExecInitExprRec(scalararg, state,
									&fcinfo->args[0].value,
									&fcinfo->args[0].isnull);

					/*
					 * 将数组参数求值到我们的返回值位置中。这样做没有风险，因为返回值保证会被
					 * EEOP_SCALARARRAYOP 覆盖，且不会传递给任何其他表达式。
					 */
					ExecInitExprRec(arrayarg, state, resv, resnull);

					/* 然后执行该操作 */
					scratch.opcode = EEOP_SCALARARRAYOP;
					scratch.d.scalararrayop.element_type = InvalidOid;
					scratch.d.scalararrayop.useOr = opexpr->useOr;
					scratch.d.scalararrayop.finfo = finfo;
					scratch.d.scalararrayop.fcinfo_data = fcinfo;
					scratch.d.scalararrayop.fn_addr = finfo->fn_addr;
					ExprEvalPushStep(state, &scratch);
				}
				break;
			}

		case T_BoolExpr:
			{
				BoolExpr   *boolexpr = (BoolExpr *) node;
				int			nargs = list_length(boolexpr->args);
				List	   *adjust_jumps = NIL;
				int			off;
				ListCell   *lc;

				/* 分配 AND/OR 所有步骤共用的临时（scratch）内存 */
				if (boolexpr->boolop != NOT_EXPR)
					scratch.d.boolexpr.anynull = palloc_object(bool);

				/*
				 * 对每个参数，先对参数本身求值，再执行该布尔操作对应的处理。
				 *
				 * 我们可以将每个参数求值到结果区域中，因为短路逻辑意味着我们只需要记住
				 * 之前的 NULL 值。
				 *
				 * AND/OR 被拆分为独立的 STEP_FIRST（一个）/ STEP（零个或多个）/
				 * STEP_LAST（一个）步骤，因为它们各自需要完成不同的工作。FIRST/LAST
				 * 的拆分是有效的，因为 AND/OR 至少有两个参数。
				 */
				off = 0;
				foreach(lc, boolexpr->args)
				{
					Expr	   *arg = (Expr *) lfirst(lc);

					/* 将参数求值到我们的输出变量中 */
					ExecInitExprRec(arg, state, resv, resnull);

					/* 执行相应的步骤类型 */
					switch (boolexpr->boolop)
					{
						case AND_EXPR:
							Assert(nargs >= 2);

							if (off == 0)
								scratch.opcode = EEOP_BOOL_AND_STEP_FIRST;
							else if (off + 1 == nargs)
								scratch.opcode = EEOP_BOOL_AND_STEP_LAST;
							else
								scratch.opcode = EEOP_BOOL_AND_STEP;
							break;
						case OR_EXPR:
							Assert(nargs >= 2);

							if (off == 0)
								scratch.opcode = EEOP_BOOL_OR_STEP_FIRST;
							else if (off + 1 == nargs)
								scratch.opcode = EEOP_BOOL_OR_STEP_LAST;
							else
								scratch.opcode = EEOP_BOOL_OR_STEP;
							break;
						case NOT_EXPR:
							Assert(nargs == 1);

							scratch.opcode = EEOP_BOOL_NOT_STEP;
							break;
						default:
							elog(ERROR, "unrecognized boolop: %d",
								 (int) boolexpr->boolop);
							break;
					}

					scratch.d.boolexpr.jumpdone = -1;
					ExprEvalPushStep(state, &scratch);
					adjust_jumps = lappend_int(adjust_jumps,
											   state->steps_len - 1);
					off++;
				}

				/* 调整跳转目标 */
				foreach(lc, adjust_jumps)
				{
					ExprEvalStep *as = &state->steps[lfirst_int(lc)];

					Assert(as->d.boolexpr.jumpdone == -1);
					as->d.boolexpr.jumpdone = state->steps_len;
				}

				break;
			}

		case T_SubPlan:
			{
				SubPlan    *subplan = (SubPlan *) node;

				/*
				 * MULTIEXPR SubPlan 的实际执行此前已经完成。此处我们只需返回一个虚拟的
				 * NULL record 值，以防该目标列表元素被赋值给某个地方。
				 */
				if (subplan->subLinkType == MULTIEXPR_SUBLINK)
				{
					scratch.opcode = EEOP_CONST;
					scratch.d.constval.value = (Datum) 0;
					scratch.d.constval.isnull = true;
					ExprEvalPushStep(state, &scratch);
					break;
				}

				ExecInitSubPlanExpr(subplan, state, resv, resnull);
				break;
			}

		case T_FieldSelect:
			{
				FieldSelect *fselect = (FieldSelect *) node;

				/* 将行/记录参数求值到结果区域 */
				ExecInitExprRec(fselect->arg, state, resv, resnull);

				/* 并提取字段 */
				scratch.opcode = EEOP_FIELDSELECT;
				scratch.d.fieldselect.fieldnum = fselect->fieldnum;
				scratch.d.fieldselect.resulttype = fselect->resulttype;
				scratch.d.fieldselect.rowcache.cacheptr = NULL;

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_FieldStore:
			{
				FieldStore *fstore = (FieldStore *) node;
				TupleDesc	tupDesc;
				ExprEvalRowtypeCache *rowcachep;
				Datum	   *values;
				bool	   *nulls;
				int			ncolumns;
				ListCell   *l1,
						   *l2;

				/* 查出复合类型中的列数 */
				tupDesc = lookup_rowtype_tupdesc(fstore->resulttype, -1);
				ncolumns = tupDesc->natts;
				ReleaseTupleDesc(tupDesc);

				/* 为列值创建工作区 */
				values = palloc_array(Datum, ncolumns);
				nulls = palloc_array(bool, ncolumns);

				/* 创建共享的复合类型查找缓存结构体 */
				rowcachep = palloc_object(ExprEvalRowtypeCache);
				rowcachep->cacheptr = NULL;

				/* 生成对复合输入值求值的代码 */
				ExecInitExprRec(fstore->arg, state, resv, resnull);

				/* 接着将输入元组拆解到我们的工作区中 */
				scratch.opcode = EEOP_FIELDSTORE_DEFORM;
				scratch.d.fieldstore.fstore = fstore;
				scratch.d.fieldstore.rowcache = rowcachep;
				scratch.d.fieldstore.values = values;
				scratch.d.fieldstore.nulls = nulls;
				scratch.d.fieldstore.ncolumns = ncolumns;
				ExprEvalPushStep(state, &scratch);

				/* 计算新字段值，存入工作区列中 */
				forboth(l1, fstore->newvals, l2, fstore->fieldnums)
				{
					Expr	   *e = (Expr *) lfirst(l1);
					AttrNumber	fieldnum = lfirst_int(l2);
					Datum	   *save_innermost_caseval;
					bool	   *save_innermost_casenull;

					if (fieldnum <= 0 || fieldnum > ncolumns)
						elog(ERROR, "field number %d is out of range in FieldStore",
							 fieldnum);

					/*
					 * 使用 CaseTestExpr 机制向下传递被替换字段的旧值；如果 newval 本身是
					 * 需要获取并修改旧值的 FieldStore 或 SubscriptingRef，就需要用到它。
					 * 复用 CASE 机制是安全的，因为此处与需要该值的位置之间不可能存在 CASE，
					 * 字段赋值也不可能位于 CASE 内部。（因此保存和恢复 innermost_caseval
					 * 只是出于谨慎，但我们还是这样做。）
					 *
					 * 另一个不那么明显的地方是，将该字段的 values[]/nulls[] 条目同时用作
					 * caseval 源和此子表达式的结果地址也是安全的。这之所以成立，仅因为：
					 * (1) FieldStore 和 SubscriptingRef 都会先对各自的 arg 或 refexpr 输入
					 * 求值，并且 (2) 任何此类 CaseTestExpr 直接就是 arg 或 refexpr 输入。
					 * 因此对 caseval 的任何读取都会发生在可能覆盖它之前。此外，如果
					 * newvals/fieldnums 列表中的多个条目指向同一字段，它们实际上会按从左到右
					 * 的顺序应用，这正是我们想要的行为。
					 */
					save_innermost_caseval = state->innermost_caseval;
					save_innermost_casenull = state->innermost_casenull;
					state->innermost_caseval = &values[fieldnum - 1];
					state->innermost_casenull = &nulls[fieldnum - 1];

					ExecInitExprRec(e, state,
									&values[fieldnum - 1],
									&nulls[fieldnum - 1]);

					state->innermost_caseval = save_innermost_caseval;
					state->innermost_casenull = save_innermost_casenull;
				}

				/* 最后构造结果元组 */
				scratch.opcode = EEOP_FIELDSTORE_FORM;
				scratch.d.fieldstore.fstore = fstore;
				scratch.d.fieldstore.rowcache = rowcachep;
				scratch.d.fieldstore.values = values;
				scratch.d.fieldstore.nulls = nulls;
				scratch.d.fieldstore.ncolumns = ncolumns;
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_RelabelType:
			{
				/* relabel 在运行时无需做任何操作 */
				RelabelType *relabel = (RelabelType *) node;

				ExecInitExprRec(relabel->arg, state, resv, resnull);
				break;
			}

		case T_CoerceViaIO:
			{
				CoerceViaIO *iocoerce = (CoerceViaIO *) node;
				Oid			iofunc;
				bool		typisvarlena;
				Oid			typioparam;
				FunctionCallInfo fcinfo_in;

				/* 将参数求值到该步骤的结果区域 */
				ExecInitExprRec(iocoerce->arg, state, resv, resnull);

				/*
				 * 同时准备输出函数和输入函数调用，以便在单个求值步骤内完成以提高速度——
				 * 这可能是非常常见的操作。
				 *
				 * 我们在此不检查权限，因为类型的输入/输出函数被假定为所有人均可执行。
				 */
				if (state->escontext == NULL)
					scratch.opcode = EEOP_IOCOERCE;
				else
					scratch.opcode = EEOP_IOCOERCE_SAFE;

				/* 查找源类型的输出函数 */
				scratch.d.iocoerce.finfo_out = palloc0_object(FmgrInfo);
				scratch.d.iocoerce.fcinfo_data_out = palloc0(SizeForFunctionCallInfo(1));

				getTypeOutputInfo(exprType((Node *) iocoerce->arg),
								  &iofunc, &typisvarlena);
				fmgr_info(iofunc, scratch.d.iocoerce.finfo_out);
				fmgr_info_set_expr((Node *) node, scratch.d.iocoerce.finfo_out);
				InitFunctionCallInfoData(*scratch.d.iocoerce.fcinfo_data_out,
										 scratch.d.iocoerce.finfo_out,
										 1, InvalidOid, NULL, NULL);

				/* 查找结果类型的输入函数 */
				scratch.d.iocoerce.finfo_in = palloc0_object(FmgrInfo);
				scratch.d.iocoerce.fcinfo_data_in = palloc0(SizeForFunctionCallInfo(3));

				getTypeInputInfo(iocoerce->resulttype,
								 &iofunc, &typioparam);
				fmgr_info(iofunc, scratch.d.iocoerce.finfo_in);
				fmgr_info_set_expr((Node *) node, scratch.d.iocoerce.finfo_in);
				InitFunctionCallInfoData(*scratch.d.iocoerce.fcinfo_data_in,
										 scratch.d.iocoerce.finfo_in,
										 3, InvalidOid, NULL, NULL);

				/*
				 * 我们可以预加载输入函数的第二个和第三个参数，因为它们是常量。
				 */
				fcinfo_in = scratch.d.iocoerce.fcinfo_data_in;
				fcinfo_in->args[1].value = ObjectIdGetDatum(typioparam);
				fcinfo_in->args[1].isnull = false;
				fcinfo_in->args[2].value = Int32GetDatum(-1);
				fcinfo_in->args[2].isnull = false;

				fcinfo_in->context = (Node *) state->escontext;

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_ArrayCoerceExpr:
			{
				ArrayCoerceExpr *acoerce = (ArrayCoerceExpr *) node;
				Oid			resultelemtype;
				ExprState  *elemstate;

				/* 将参数求值到该步骤的结果区域 */
				ExecInitExprRec(acoerce->arg, state, resv, resnull);

				resultelemtype = get_element_type(acoerce->resulttype);
				if (!OidIsValid(resultelemtype))
					ereport(ERROR,
							(errcode(ERRCODE_INVALID_PARAMETER_VALUE),
							 errmsg("target type is not an array")));

				/*
				 * 为逐元素表达式构造一个子表达式；但在检查它是否平凡（trivial）之前，
				 * 先不要将其就绪（ready）。我们假设它没有任何 Var 引用，但含有一个代表
				 * 源数组元素值的 CaseTestExpr。
				 */
				elemstate = makeNode(ExprState);
				elemstate->expr = acoerce->elemexpr;
				elemstate->parent = state->parent;
				elemstate->ext_params = state->ext_params;

				elemstate->innermost_caseval = palloc_object(Datum);
				elemstate->innermost_casenull = palloc_object(bool);

				ExecInitExprRec(acoerce->elemexpr, elemstate,
								&elemstate->resvalue, &elemstate->resnull);

				if (elemstate->steps_len == 1 &&
					elemstate->steps[0].opcode == EEOP_CASE_TESTVAL)
				{
					/* 很平凡，因此运行时无需逐元素工作 */
					elemstate = NULL;
				}
				else
				{
					/* 非平凡，因此追加一个 DONE 步骤 */
					scratch.opcode = EEOP_DONE_RETURN;
					ExprEvalPushStep(elemstate, &scratch);
					/* 并将该子表达式就绪 */
					ExecReadyExpr(elemstate);
				}

				scratch.opcode = EEOP_ARRAYCOERCE;
				scratch.d.arraycoerce.elemexprstate = elemstate;
				scratch.d.arraycoerce.resultelemtype = resultelemtype;

				if (elemstate)
				{
					/* 为 array_map 设置工作区 */
					scratch.d.arraycoerce.amstate = palloc0_object(ArrayMapState);
				}
				else
				{
					/* 如果没有子表达式，则不需要工作区 */
					scratch.d.arraycoerce.amstate = NULL;
				}

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_ConvertRowtypeExpr:
			{
				ConvertRowtypeExpr *convert = (ConvertRowtypeExpr *) node;
				ExprEvalRowtypeCache *rowcachep;

				/* 出于空间考虑，缓存结构体必须置于外置内存中 */
				rowcachep = palloc(2 * sizeof(ExprEvalRowtypeCache));
				rowcachep[0].cacheptr = NULL;
				rowcachep[1].cacheptr = NULL;

				/* 将参数求值到该步骤的结果区域 */
				ExecInitExprRec(convert->arg, state, resv, resnull);

				/* 并压入转换步骤 */
				scratch.opcode = EEOP_CONVERT_ROWTYPE;
				scratch.d.convert_rowtype.inputtype =
					exprType((Node *) convert->arg);
				scratch.d.convert_rowtype.outputtype = convert->resulttype;
				scratch.d.convert_rowtype.incache = &rowcachep[0];
				scratch.d.convert_rowtype.outcache = &rowcachep[1];
				scratch.d.convert_rowtype.map = NULL;

				ExprEvalPushStep(state, &scratch);
				break;
			}

			/* 注意 CaseWhen 表达式在此块内处理 */
		case T_CaseExpr:
			{
				CaseExpr   *caseExpr = (CaseExpr *) node;
				List	   *adjust_jumps = NIL;
				Datum	   *caseval = NULL;
				bool	   *casenull = NULL;
				ListCell   *lc;

				/*
				 * 如果存在测试表达式，我们必须对其求值，并将值保存到 CaseTestExpr 占位符
				 * 可以找到的位置。
				 */
				if (caseExpr->arg != NULL)
				{
					/* 将 testexpr 求值到 caseval/casenull 工作区 */
					caseval = palloc_object(Datum);
					casenull = palloc_object(bool);

					ExecInitExprRec(caseExpr->arg, state,
									caseval, casenull);

					/*
					 * 由于该值可能被多次读取，强制设为只读（R/O）——但仅在它可能是扩展
					 * Datum 时才这样做。
					 */
					if (get_typlen(exprType((Node *) caseExpr->arg)) == -1)
					{
						/* 原地修改 caseval */
						scratch.opcode = EEOP_MAKE_READONLY;
						scratch.resvalue = caseval;
						scratch.resnull = casenull;
						scratch.d.make_readonly.value = caseval;
						scratch.d.make_readonly.isnull = casenull;
						ExprEvalPushStep(state, &scratch);
						/* 恢复 scratch 字段的常规设置 */
						scratch.resvalue = resv;
						scratch.resnull = resnull;
					}
				}

				/*
				 * 准备依次评估每个 WHEN 子句；一旦某个为 true，就返回相应 THEN 子句的值。
				 * 如果都不为 true，则返回 ELSE 子句的值，若没有 ELSE 子句则返回 NULL。
				 */
				foreach(lc, caseExpr->args)
				{
					CaseWhen   *when = (CaseWhen *) lfirst(lc);
					Datum	   *save_innermost_caseval;
					bool	   *save_innermost_casenull;
					int			whenstep;

					/*
					 * 使 testexpr 结果对条件内的 CaseTestExpr 节点可见。我们必须保存并恢复
					 * innermost_caseval 字段之前的设置，以防此节点本身位于更大的 CASE 内。
					 *
					 * 如果没有 test 表达式，实际上不需要保存和恢复这些字段；但无条件这样做
					 * 代码更少。
					 */
					save_innermost_caseval = state->innermost_caseval;
					save_innermost_casenull = state->innermost_casenull;
					state->innermost_caseval = caseval;
					state->innermost_casenull = casenull;

					/* 将条件求值到 CASE 的结果变量中 */
					ExecInitExprRec(when->expr, state, resv, resnull);

					state->innermost_caseval = save_innermost_caseval;
					state->innermost_casenull = save_innermost_casenull;

					/* 如果 WHEN 结果不为 true，跳转到下一个 CASE 分支 */
					scratch.opcode = EEOP_JUMP_IF_NOT_TRUE;
					scratch.d.jump.jumpdone = -1;	/* 稍后计算 */
					ExprEvalPushStep(state, &scratch);
					whenstep = state->steps_len - 1;

					/*
					 * 如果 WHEN 结果为 true，计算 THEN 结果，并将其存入 CASE 的结果变量中。
					 */
					ExecInitExprRec(when->result, state, resv, resnull);

					/* 生成 JUMP 步骤以跳转到 CASE 代码末尾 */
					scratch.opcode = EEOP_JUMP;
					scratch.d.jump.jumpdone = -1;	/* 稍后计算 */
					ExprEvalPushStep(state, &scratch);

					/*
					 * 尚不知道该跳转的地址，待整个 CASE 表达式构建完成后再计算。
					 */
					adjust_jumps = lappend_int(adjust_jumps,
											   state->steps_len - 1);

					/*
					 * 但我们现在可以设置 WHEN 测试的跳转目标，使其跳转到下一个 WHEN
					 * 子表达式或 ELSE。
					 */
					state->steps[whenstep].d.jump.jumpdone = state->steps_len;
				}

				/* transformCaseExpr 始终会添加一个默认值 */
				Assert(caseExpr->defresult);

				/* 将 ELSE 表达式求值到 CASE 的结果变量中 */
				ExecInitExprRec(caseExpr->defresult, state,
								resv, resnull);

				/* 调整跳转目标 */
				foreach(lc, adjust_jumps)
				{
					ExprEvalStep *as = &state->steps[lfirst_int(lc)];

					Assert(as->opcode == EEOP_JUMP);
					Assert(as->d.jump.jumpdone == -1);
					as->d.jump.jumpdone = state->steps_len;
				}

				break;
			}

		case T_CaseTestExpr:
			{
				/*
				 * 从 innermost_caseval 标识的位置读取。注意，如果此节点实际上不在
				 * CaseExpr、ArrayCoerceExpr 等结构内部，innermost_caseval 可能为 NULL。
				 * 这种情况会发生是因为系统的某些部分会借用 CaseTestExpr 来读取外部通过
				 * econtext->caseValue_datum 提供的值。我们会通过生成专用操作来处理这种情况。
				 */
				if (state->innermost_caseval == NULL)
					scratch.opcode = EEOP_CASE_TESTVAL_EXT;
				else
				{
					scratch.opcode = EEOP_CASE_TESTVAL;
					scratch.d.casetest.value = state->innermost_caseval;
					scratch.d.casetest.isnull = state->innermost_casenull;
				}
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_ArrayExpr:
			{
				ArrayExpr  *arrayexpr = (ArrayExpr *) node;
				int			nelems = list_length(arrayexpr->elements);
				ListCell   *lc;
				int			elemoff;

				/*
				 * 通过先计算每个元素，再构造数组来求值。元素被计算到与 ARRAYEXPR 步骤
				 * 关联的临时数组中。
				 */
				scratch.opcode = EEOP_ARRAYEXPR;
				scratch.d.arrayexpr.elemvalues =
					palloc_array(Datum, nelems);
				scratch.d.arrayexpr.elemnulls =
					palloc_array(bool, nelems);
				scratch.d.arrayexpr.nelems = nelems;

				/* 填充该步骤的其余字段 */
				scratch.d.arrayexpr.multidims = arrayexpr->multidims;
				scratch.d.arrayexpr.elemtype = arrayexpr->element_typeid;

				/* 执行一次系统目录查找以获取类型信息 */
				get_typlenbyvalalign(arrayexpr->element_typeid,
									 &scratch.d.arrayexpr.elemlength,
									 &scratch.d.arrayexpr.elembyval,
									 &scratch.d.arrayexpr.elemalign);

				/* 准备对所有参数求值 */
				elemoff = 0;
				foreach(lc, arrayexpr->elements)
				{
					Expr	   *e = (Expr *) lfirst(lc);

					ExecInitExprRec(e, state,
									&scratch.d.arrayexpr.elemvalues[elemoff],
									&scratch.d.arrayexpr.elemnulls[elemoff]);
					elemoff++;
				}

				/* 然后将所有元素收集到一个数组中 */
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_RowExpr:
			{
				RowExpr    *rowexpr = (RowExpr *) node;
				int			nelems = list_length(rowexpr->args);
				TupleDesc	tupdesc;
				int			i;
				ListCell   *l;

				/* 构建描述结果元组的 tupdesc */
				if (rowexpr->row_typeid == RECORDOID)
				{
					/* 通用 record，使用给定表达式的类型 */
					tupdesc = ExecTypeFromExprList(rowexpr->args);
					/* ... 但采用 RowExpr 的列别名 */
					ExecTypeSetColNames(tupdesc, rowexpr->colnames);
					/* 登记（bless）该 tupdesc，以便稍后查找 */
					BlessTupleDesc(tupdesc);
				}
				else
				{
					/* 它已被转换为命名类型，使用该类型 */
					tupdesc = lookup_rowtype_tupdesc_copy(rowexpr->row_typeid, -1);
				}

				/*
				 * 在命名类型情况下，tupdesc 的列数可能多于 args 列表中的元素数，因为
				 * 自解析 ROW() 以来该类型可能已添加了新列。我们希望这些额外的列成为
				 * 空值，因此确保工作区数组足够大，并将所有额外列初始化为读取为 NULL。
				 */
				Assert(nelems <= tupdesc->natts);
				nelems = Max(nelems, tupdesc->natts);

				/*
				 * 通过先构造每个字段的 Datum，再用最终步骤构造复合 Datum 来求值。
				 */
				scratch.opcode = EEOP_ROW;
				scratch.d.row.tupdesc = tupdesc;

				/* 用于存放各字段 Datum 的空间 */
				scratch.d.row.elemvalues =
					palloc_array(Datum, nelems);
				scratch.d.row.elemnulls =
					palloc_array(bool, nelems);
				/* 如上所述，确保任何额外列为 NULL */
				memset(scratch.d.row.elemnulls, true, sizeof(bool) * nelems);

				/* 设置求值过程，跳过所有已删除的列 */
				i = 0;
				foreach(l, rowexpr->args)
				{
					Form_pg_attribute att = TupleDescAttr(tupdesc, i);
					Expr	   *e = (Expr *) lfirst(l);

					if (!att->attisdropped)
					{
						/*
						 * 防止自 RowExpr 创建以来对行类型执行了 ALTER COLUMN TYPE。
						 * XXX 我们是否也应检查 typmod？不确定是否能确保它保持一致。
						 */
						if (exprType((Node *) e) != att->atttypid)
							ereport(ERROR,
									(errcode(ERRCODE_DATATYPE_MISMATCH),
									 errmsg("ROW() column has type %s instead of type %s",
											format_type_be(exprType((Node *) e)),
											format_type_be(att->atttypid))));
					}
					else
					{
						/*
						 * 忽略原始表达式并插入一个 NULL。我们并不在意它是哪种类型的 NULL，
						 * 因此始终构造一个 int4 NULL。
						 */
						e = (Expr *) makeNullConst(INT4OID, -1, InvalidOid);
					}

					/* 将列表达式求值到合适的工作区槽中 */
					ExecInitExprRec(e, state,
									&scratch.d.row.elemvalues[i],
									&scratch.d.row.elemnulls[i]);
					i++;
				}

				/* 最后构造行值 */
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_RowCompareExpr:
			{
				RowCompareExpr *rcexpr = (RowCompareExpr *) node;
				int			nopers = list_length(rcexpr->opnos);
				List	   *adjust_jumps = NIL;
				ListCell   *l_left_expr,
						   *l_right_expr,
						   *l_opno,
						   *l_opfamily,
						   *l_inputcollid;
				ListCell   *lc;

				/*
				 * 遍历每个字段并准备比较。为了处理 NULL 结果，准备跳转到表达式之后。
				 * 如果某次比较产生 != 0 的结果，则跳转到最终步骤。
				 */
				Assert(list_length(rcexpr->largs) == nopers);
				Assert(list_length(rcexpr->rargs) == nopers);
				Assert(list_length(rcexpr->opfamilies) == nopers);
				Assert(list_length(rcexpr->inputcollids) == nopers);

				forfive(l_left_expr, rcexpr->largs,
						l_right_expr, rcexpr->rargs,
						l_opno, rcexpr->opnos,
						l_opfamily, rcexpr->opfamilies,
						l_inputcollid, rcexpr->inputcollids)
				{
					Expr	   *left_expr = (Expr *) lfirst(l_left_expr);
					Expr	   *right_expr = (Expr *) lfirst(l_right_expr);
					Oid			opno = lfirst_oid(l_opno);
					Oid			opfamily = lfirst_oid(l_opfamily);
					Oid			inputcollid = lfirst_oid(l_inputcollid);
					int			strategy;
					Oid			lefttype;
					Oid			righttype;
					Oid			proc;
					FmgrInfo   *finfo;
					FunctionCallInfo fcinfo;

					get_op_opfamily_properties(opno, opfamily, false,
											   &strategy,
											   &lefttype,
											   &righttype);
					proc = get_opfamily_proc(opfamily,
											 lefttype,
											 righttype,
											 BTORDER_PROC);
					if (!OidIsValid(proc))
						elog(ERROR, "missing support function %d(%u,%u) in opfamily %u",
							 BTORDER_PROC, lefttype, righttype, opfamily);

					/* 设置主要的 fmgr 查找信息 */
					finfo = palloc0_object(FmgrInfo);
					fcinfo = palloc0(SizeForFunctionCallInfo(2));
					fmgr_info(proc, finfo);
					fmgr_info_set_expr((Node *) node, finfo);
					InitFunctionCallInfoData(*fcinfo, finfo, 2,
											 inputcollid, NULL, NULL);

					/*
					 * 如果我们对索引支持函数强制执行权限检查，就需要在此处检查。但索引支持
					 * 机制并不这样做，因此这段代码也不这样做。
					 */

					/* 将左右参数直接求值到 fcinfo 中 */
					ExecInitExprRec(left_expr, state,
									&fcinfo->args[0].value, &fcinfo->args[0].isnull);
					ExecInitExprRec(right_expr, state,
									&fcinfo->args[1].value, &fcinfo->args[1].isnull);

					scratch.opcode = EEOP_ROWCOMPARE_STEP;
					scratch.d.rowcompare_step.finfo = finfo;
					scratch.d.rowcompare_step.fcinfo_data = fcinfo;
					scratch.d.rowcompare_step.fn_addr = finfo->fn_addr;
					/* 跳转目标在下方填充 */
					scratch.d.rowcompare_step.jumpnull = -1;
					scratch.d.rowcompare_step.jumpdone = -1;

					ExprEvalPushStep(state, &scratch);
					adjust_jumps = lappend_int(adjust_jumps,
											   state->steps_len - 1);
				}

				/*
				 * 我们可能遇到零列的行类型，此时行必然比较为相等。
				 */
				if (nopers == 0)
				{
					scratch.opcode = EEOP_CONST;
					scratch.d.constval.value = Int32GetDatum(0);
					scratch.d.constval.isnull = false;
					ExprEvalPushStep(state, &scratch);
				}

				/* 最后，检查上一次比较结果 */
				scratch.opcode = EEOP_ROWCOMPARE_FINAL;
				scratch.d.rowcompare_final.cmptype = rcexpr->cmptype;
				ExprEvalPushStep(state, &scratch);

				/* 调整跳转目标 */
				foreach(lc, adjust_jumps)
				{
					ExprEvalStep *as = &state->steps[lfirst_int(lc)];

					Assert(as->opcode == EEOP_ROWCOMPARE_STEP);
					Assert(as->d.rowcompare_step.jumpdone == -1);
					Assert(as->d.rowcompare_step.jumpnull == -1);

					/* 跳转到比较求值步骤 */
					as->d.rowcompare_step.jumpdone = state->steps_len - 1;
					/* 跳转到后续表达式 */
					as->d.rowcompare_step.jumpnull = state->steps_len;
				}

				break;
			}

		case T_CoalesceExpr:
			{
				CoalesceExpr *coalesce = (CoalesceExpr *) node;
				List	   *adjust_jumps = NIL;
				ListCell   *lc;

				/* 我们假设至少有一个参数 */
				Assert(coalesce->args != NIL);

				/*
				 * 准备对所有 COALESCE 参数求值，在每个参数之后压入一个在非 NULL 时短路
				 * 的步骤。
				 */
				foreach(lc, coalesce->args)
				{
					Expr	   *e = (Expr *) lfirst(lc);

					/* 将参数直接求值到结果 Datum 中 */
					ExecInitExprRec(e, state, resv, resnull);

					/* 如果非 NULL，跳转到 COALESCE 表达式末尾 */
					scratch.opcode = EEOP_JUMP_IF_NOT_NULL;
					scratch.d.jump.jumpdone = -1;	/* 稍后调整 */
					ExprEvalPushStep(state, &scratch);

					adjust_jumps = lappend_int(adjust_jumps,
											   state->steps_len - 1);
				}

				/*
				 * 无需添加常量 NULL 返回——只有在已经在返回 NULL 时，我们才能到达
				 * 表达式末尾。
				 */

				/* 调整跳转目标 */
				foreach(lc, adjust_jumps)
				{
					ExprEvalStep *as = &state->steps[lfirst_int(lc)];

					Assert(as->opcode == EEOP_JUMP_IF_NOT_NULL);
					Assert(as->d.jump.jumpdone == -1);
					as->d.jump.jumpdone = state->steps_len;
				}

				break;
			}

		case T_MinMaxExpr:
			{
				MinMaxExpr *minmaxexpr = (MinMaxExpr *) node;
				int			nelems = list_length(minmaxexpr->args);
				TypeCacheEntry *typentry;
				FmgrInfo   *finfo;
				FunctionCallInfo fcinfo;
				ListCell   *lc;
				int			off;

				/* 查找该数据类型的 B-树比较函数 */
				typentry = lookup_type_cache(minmaxexpr->minmaxtype,
											 TYPECACHE_CMP_PROC);
				if (!OidIsValid(typentry->cmp_proc))
					ereport(ERROR,
							(errcode(ERRCODE_UNDEFINED_FUNCTION),
							 errmsg("could not identify a comparison function for type %s",
									format_type_be(minmaxexpr->minmaxtype))));

				/*
				 * 如果我们对索引支持函数强制执行权限检查，就需要在此处检查。但索引支持
				 * 机制并不这样做，因此这段代码也不这样做。
				 */

				/* 执行函数查找 */
				finfo = palloc0_object(FmgrInfo);
				fcinfo = palloc0(SizeForFunctionCallInfo(2));
				fmgr_info(typentry->cmp_proc, finfo);
				fmgr_info_set_expr((Node *) node, finfo);
				InitFunctionCallInfoData(*fcinfo, finfo, 2,
										 minmaxexpr->inputcollid, NULL, NULL);

				scratch.opcode = EEOP_MINMAX;
				/* 分配存储参数的空间 */
				scratch.d.minmax.values = palloc_array(Datum, nelems);
				scratch.d.minmax.nulls = palloc_array(bool, nelems);
				scratch.d.minmax.nelems = nelems;

				scratch.d.minmax.op = minmaxexpr->op;
				scratch.d.minmax.finfo = finfo;
				scratch.d.minmax.fcinfo_data = fcinfo;

				/* 将表达式求值到 minmax->values/nulls 中 */
				off = 0;
				foreach(lc, minmaxexpr->args)
				{
					Expr	   *e = (Expr *) lfirst(lc);

					ExecInitExprRec(e, state,
									&scratch.d.minmax.values[off],
									&scratch.d.minmax.nulls[off]);
					off++;
				}

				/* 并压入最终比较步骤 */
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_SQLValueFunction:
			{
				SQLValueFunction *svf = (SQLValueFunction *) node;

				scratch.opcode = EEOP_SQLVALUEFUNCTION;
				scratch.d.sqlvaluefunction.svf = svf;

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_XmlExpr:
			{
				XmlExpr    *xexpr = (XmlExpr *) node;
				int			nnamed = list_length(xexpr->named_args);
				int			nargs = list_length(xexpr->args);
				int			off;
				ListCell   *arg;

				scratch.opcode = EEOP_XMLEXPR;
				scratch.d.xmlexpr.xexpr = xexpr;

				/* 分配存储所有参数的空间 */
				if (nnamed)
				{
					scratch.d.xmlexpr.named_argvalue = palloc_array(Datum, nnamed);
					scratch.d.xmlexpr.named_argnull = palloc_array(bool, nnamed);
				}
				else
				{
					scratch.d.xmlexpr.named_argvalue = NULL;
					scratch.d.xmlexpr.named_argnull = NULL;
				}

				if (nargs)
				{
					scratch.d.xmlexpr.argvalue = palloc_array(Datum, nargs);
					scratch.d.xmlexpr.argnull = palloc_array(bool, nargs);
				}
				else
				{
					scratch.d.xmlexpr.argvalue = NULL;
					scratch.d.xmlexpr.argnull = NULL;
				}

				/* 准备参数执行 */
				off = 0;
				foreach(arg, xexpr->named_args)
				{
					Expr	   *e = (Expr *) lfirst(arg);

					ExecInitExprRec(e, state,
									&scratch.d.xmlexpr.named_argvalue[off],
									&scratch.d.xmlexpr.named_argnull[off]);
					off++;
				}

				off = 0;
				foreach(arg, xexpr->args)
				{
					Expr	   *e = (Expr *) lfirst(arg);

					ExecInitExprRec(e, state,
									&scratch.d.xmlexpr.argvalue[off],
									&scratch.d.xmlexpr.argnull[off]);
					off++;
				}

				/* 并求值实际的 XML 表达式 */
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_JsonValueExpr:
			{
				JsonValueExpr *jve = (JsonValueExpr *) node;

				Assert(jve->raw_expr != NULL);
				ExecInitExprRec(jve->raw_expr, state, resv, resnull);
				Assert(jve->formatted_expr != NULL);
				ExecInitExprRec(jve->formatted_expr, state, resv, resnull);
				break;
			}

		case T_JsonConstructorExpr:
			{
				JsonConstructorExpr *ctor = (JsonConstructorExpr *) node;
				List	   *args = ctor->args;
				ListCell   *lc;
				int			nargs = list_length(args);
				int			argno = 0;

				if (ctor->func)
				{
					ExecInitExprRec(ctor->func, state, resv, resnull);
				}
				else if ((ctor->type == JSCTOR_JSON_PARSE && !ctor->unique) ||
						 ctor->type == JSCTOR_JSON_SERIALIZE)
				{
					/* 使用第一个参数的值作为结果 */
					ExecInitExprRec(linitial(args), state, resv, resnull);
				}
				else
				{
					JsonConstructorExprState *jcstate;

					jcstate = palloc0_object(JsonConstructorExprState);

					scratch.opcode = EEOP_JSON_CONSTRUCTOR;
					scratch.d.json_constructor.jcstate = jcstate;

					jcstate->constructor = ctor;
					jcstate->arg_values = palloc_array(Datum, nargs);
					jcstate->arg_nulls = palloc_array(bool, nargs);
					jcstate->arg_types = palloc_array(Oid, nargs);
					jcstate->nargs = nargs;

					foreach(lc, args)
					{
						Expr	   *arg = (Expr *) lfirst(lc);

						jcstate->arg_types[argno] = exprType((Node *) arg);

						if (IsA(arg, Const))
						{
							/* 不要每一轮都对常量参数求值 */
							Const	   *con = (Const *) arg;

							jcstate->arg_values[argno] = con->constvalue;
							jcstate->arg_nulls[argno] = con->constisnull;
						}
						else
						{
							ExecInitExprRec(arg, state,
											&jcstate->arg_values[argno],
											&jcstate->arg_nulls[argno]);
						}
						argno++;
					}

					/* 为 datum_to_json[b]() 准备类型缓存 */
					if (ctor->type == JSCTOR_JSON_SCALAR)
					{
						bool		is_jsonb =
							ctor->returning->format->format_type == JS_FORMAT_JSONB;

						jcstate->arg_type_cache =
							palloc(sizeof(*jcstate->arg_type_cache) * nargs);

						for (int i = 0; i < nargs; i++)
						{
							JsonTypeCategory category;
							Oid			outfuncid;
							Oid			typid = jcstate->arg_types[i];

							json_categorize_type(typid, is_jsonb,
												 &category, &outfuncid);

							jcstate->arg_type_cache[i].outfuncid = outfuncid;
							jcstate->arg_type_cache[i].category = (int) category;
						}
					}

					ExprEvalPushStep(state, &scratch);
				}

				if (ctor->coercion)
				{
					Datum	   *innermost_caseval = state->innermost_caseval;
					bool	   *innermost_isnull = state->innermost_casenull;

					state->innermost_caseval = resv;
					state->innermost_casenull = resnull;

					ExecInitExprRec(ctor->coercion, state, resv, resnull);

					state->innermost_caseval = innermost_caseval;
					state->innermost_casenull = innermost_isnull;
				}
			}
			break;

		case T_JsonIsPredicate:
			{
				JsonIsPredicate *pred = (JsonIsPredicate *) node;

				ExecInitExprRec((Expr *) pred->expr, state, resv, resnull);

				scratch.opcode = EEOP_IS_JSON;
				scratch.d.is_json.pred = pred;

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_JsonExpr:
			{
				JsonExpr   *jsexpr = castNode(JsonExpr, node);

				/*
				 * 无需为 JSON_TABLE() 初始化完整的 JsonExprState，因为上游调用方
				 * tfuncFetchRows() 只关心 formatted_expr 的值。
				 */
				if (jsexpr->op == JSON_TABLE_OP)
					ExecInitExprRec((Expr *) jsexpr->formatted_expr, state,
									resv, resnull);
				else
					ExecInitJsonExpr(jsexpr, state, resv, resnull, &scratch);
				break;
			}

		case T_NullTest:
			{
				NullTest   *ntest = (NullTest *) node;

				if (ntest->nulltesttype == IS_NULL)
				{
					if (ntest->argisrow)
						scratch.opcode = EEOP_NULLTEST_ROWISNULL;
					else
						scratch.opcode = EEOP_NULLTEST_ISNULL;
				}
				else if (ntest->nulltesttype == IS_NOT_NULL)
				{
					if (ntest->argisrow)
						scratch.opcode = EEOP_NULLTEST_ROWISNOTNULL;
					else
						scratch.opcode = EEOP_NULLTEST_ISNOTNULL;
				}
				else
				{
					elog(ERROR, "unrecognized nulltesttype: %d",
						 (int) ntest->nulltesttype);
				}
				/* 初始化缓存，以防它是行测试 */
				scratch.d.nulltest_row.rowcache.cacheptr = NULL;

				/* 先将参数求值到结果变量中 */
				ExecInitExprRec(ntest->arg, state,
								resv, resnull);

				/* 然后压入对该参数的测试 */
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_BooleanTest:
			{
				BooleanTest *btest = (BooleanTest *) node;

				/*
				 * 将参数直接求值到结果 Datum 中。这样做没问题，因为 resv/resnull 绝对
				 * 不会在其他任何地方使用，且会被下面的 EEOP_BOOLTEST_IS_* 步骤覆盖。
				 */
				ExecInitExprRec(btest->arg, state, resv, resnull);

				switch (btest->booltesttype)
				{
					case IS_TRUE:
						scratch.opcode = EEOP_BOOLTEST_IS_TRUE;
						break;
					case IS_NOT_TRUE:
						scratch.opcode = EEOP_BOOLTEST_IS_NOT_TRUE;
						break;
					case IS_FALSE:
						scratch.opcode = EEOP_BOOLTEST_IS_FALSE;
						break;
					case IS_NOT_FALSE:
						scratch.opcode = EEOP_BOOLTEST_IS_NOT_FALSE;
						break;
					case IS_UNKNOWN:
						/* 与标量 IS NULL 测试相同 */
						scratch.opcode = EEOP_NULLTEST_ISNULL;
						break;
					case IS_NOT_UNKNOWN:
						/* 与标量 IS NOT NULL 测试相同 */
						scratch.opcode = EEOP_NULLTEST_ISNOTNULL;
						break;
					default:
						elog(ERROR, "unrecognized booltesttype: %d",
							 (int) btest->booltesttype);
				}

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_CoerceToDomain:
			{
				CoerceToDomain *ctest = (CoerceToDomain *) node;

				ExecInitCoerceToDomain(&scratch, ctest, state,
									   resv, resnull);
				break;
			}

		case T_CoerceToDomainValue:
			{
				/*
				 * 从 innermost_domainval 标识的位置读取。注意，如果我们正在编译独立的
				 * 域检查而不是嵌入在更大表达式中的域检查，innermost_domainval 可能为
				 * NULL。这种情况下我们必须从 econtext->domainValue_datum 读取。我们会
				 * 通过生成专用操作来处理这种情况。
				 */
				if (state->innermost_domainval == NULL)
					scratch.opcode = EEOP_DOMAIN_TESTVAL_EXT;
				else
				{
					scratch.opcode = EEOP_DOMAIN_TESTVAL;
					/* 我们与 case testval 共享指令联合体变体 */
					scratch.d.casetest.value = state->innermost_domainval;
					scratch.d.casetest.isnull = state->innermost_domainnull;
				}
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_CurrentOfExpr:
			{
				scratch.opcode = EEOP_CURRENTOFEXPR;
				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_NextValueExpr:
			{
				NextValueExpr *nve = (NextValueExpr *) node;

				scratch.opcode = EEOP_NEXTVALUEEXPR;
				scratch.d.nextvalueexpr.seqid = nve->seqid;
				scratch.d.nextvalueexpr.seqtypid = nve->typeId;

				ExprEvalPushStep(state, &scratch);
				break;
			}

		case T_ReturningExpr:
			{
				ReturningExpr *rexpr = (ReturningExpr *) node;
				int			retstep;

				/* 如果 OLD/NEW 行不存在，跳过表达式求值 */
				scratch.opcode = EEOP_RETURNINGEXPR;
				scratch.d.returningexpr.nullflag = rexpr->retold ?
					EEO_FLAG_OLD_IS_NULL : EEO_FLAG_NEW_IS_NULL;
				scratch.d.returningexpr.jumpdone = -1;	/* 在下方设置 */
				ExprEvalPushStep(state, &scratch);
				retstep = state->steps_len - 1;

				/* 求值待返回表达式的步骤 */
				ExecInitExprRec(rexpr->retexpr, state, resv, resnull);

				/* OLD/NEW 行不存在时使用的跳转目标 */
				state->steps[retstep].d.returningexpr.jumpdone = state->steps_len;

				/* 更新 ExprState 标志 */
				if (rexpr->retold)
					state->flags |= EEO_FLAG_HAS_OLD;
				else
					state->flags |= EEO_FLAG_HAS_NEW;

				break;
			}

		default:
			elog(ERROR, "unrecognized node type: %d",
				 (int) nodeTag(node));
			break;
	}
}

/*
 * 向 ExprState->steps 添加另一个表达式求值步骤。
 *
 * 请注意，这可能会重新分配 es->steps，因此在表达式仍在构建期间，不得
 * 使用指向该数组内部的指针。
 */
void
ExprEvalPushStep(ExprState *es, const ExprEvalStep *s)
{
	if (es->steps_alloc == 0)
	{
		es->steps_alloc = 16;
		es->steps = palloc_array(ExprEvalStep, es->steps_alloc);
	}
	else if (es->steps_alloc == es->steps_len)
	{
		es->steps_alloc *= 2;
		es->steps = repalloc(es->steps,
							 sizeof(ExprEvalStep) * es->steps_alloc);
	}

	memcpy(&es->steps[es->steps_len++], s, sizeof(ExprEvalStep));
}

/*
 * 执行对类函数表达式求值所需的设置：将参数求值步骤追加到 *state 中的
 * steps 列表，并设置好 *scratch 以备压入。
 *
 * 此处不压入 *scratch，以便调用方可以覆盖操作码，这对 DISTINCT 等类函数
 * 情况非常有用。
 */
static void
ExecInitFunc(ExprEvalStep *scratch, Expr *node, List *args, Oid funcid,
			 Oid inputcollid, ExprState *state)
{
	int			nargs = list_length(args);
	AclResult	aclresult;
	FmgrInfo   *flinfo;
	FunctionCallInfo fcinfo;
	int			argno;
	ListCell   *lc;

	/* 检查调用函数的权限 */
	aclresult = object_aclcheck(ProcedureRelationId, funcid, GetUserId(), ACL_EXECUTE);
	if (aclresult != ACLCHECK_OK)
		aclcheck_error(aclresult, OBJECT_FUNCTION, get_func_name(funcid));
	InvokeFunctionExecuteHook(funcid);

	/*
	 * 对 nargs 的安全检查。正常情况下这绝不应失败，因为解析器应该更早检查。
	 * 但如果服务器编译时的 FUNC_MAX_ARGS 小于 pg_proc 中声明的某些函数，
	 * 则可能会失败？
	 */
	if (nargs > FUNC_MAX_ARGS)
		ereport(ERROR,
				(errcode(ERRCODE_TOO_MANY_ARGUMENTS),
				 errmsg_plural("cannot pass more than %d argument to a function",
							   "cannot pass more than %d arguments to a function",
							   FUNC_MAX_ARGS,
							   FUNC_MAX_ARGS)));

	/* 为本次调用分配函数查找数据和参数工作区 */
	scratch->d.func.finfo = palloc0_object(FmgrInfo);
	scratch->d.func.fcinfo_data = palloc0(SizeForFunctionCallInfo(nargs));
	flinfo = scratch->d.func.finfo;
	fcinfo = scratch->d.func.fcinfo_data;

	/* 设置主要的 fmgr 查找信息 */
	fmgr_info(funcid, flinfo);
	fmgr_info_set_expr((Node *) node, flinfo);

	/* 同时初始化函数调用参数结构体 */
	InitFunctionCallInfoData(*fcinfo, flinfo,
							 nargs, inputcollid, NULL, NULL);

	/* 保留该信息的额外副本，以在运行时省去一次间接引用 */
	scratch->d.func.fn_addr = flinfo->fn_addr;
	scratch->d.func.nargs = nargs;

	/* 此处仅支持非集合返回函数 */
	if (flinfo->fn_retset)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("set-valued function called in context that cannot accept a set"),
				 state->parent ?
				 executor_errposition(state->parent->state,
									  exprLocation((Node *) node)) : 0));

	/* 构建将参数直接求值到 fcinfo 结构体中的代码 */
	argno = 0;
	foreach(lc, args)
	{
		Expr	   *arg = (Expr *) lfirst(lc);

		if (IsA(arg, Const))
		{
			/*
			 * 不要每一轮都对常量参数求值；这对比较中的常量尤其有价值。
			 */
			Const	   *con = (Const *) arg;

			fcinfo->args[argno].value = con->constvalue;
			fcinfo->args[argno].isnull = con->constisnull;
		}
		else
		{
			ExecInitExprRec(arg, state,
							&fcinfo->args[argno].value,
							&fcinfo->args[argno].isnull);
		}
		argno++;
	}

	/* 根据严格性（strictness）和统计级别插入适当的操作码 */
	if (pgstat_track_functions <= flinfo->fn_stats)
	{
		if (flinfo->fn_strict && nargs > 0)
		{
			/* 如果可用，选择针对 nargs 优化的实现。 */
			if (nargs == 1)
				scratch->opcode = EEOP_FUNCEXPR_STRICT_1;
			else if (nargs == 2)
				scratch->opcode = EEOP_FUNCEXPR_STRICT_2;
			else
				scratch->opcode = EEOP_FUNCEXPR_STRICT;
		}
		else
			scratch->opcode = EEOP_FUNCEXPR;
	}
	else
	{
		if (flinfo->fn_strict && nargs > 0)
			scratch->opcode = EEOP_FUNCEXPR_STRICT_FUSAGE;
		else
			scratch->opcode = EEOP_FUNCEXPR_FUSAGE;
	}
}

/*
 * 将计算 SubPlan 节点所需的步骤追加到 ExprState->steps。
 *
 * subplan - 待求值的 SubPlan 表达式
 * state - 待追加所需操作的 ->steps 所属的 ExprState
 * resv / resnull - 存储该节点结果的位置
 */
static void
ExecInitSubPlanExpr(SubPlan *subplan,
					ExprState *state,
					Datum *resv, bool *resnull)
{
	ExprEvalStep scratch = {0};
	SubPlanState *sstate;
	ListCell   *pvar;
	ListCell   *l;

	if (!state->parent)
		elog(ERROR, "SubPlan found with no parent plan");

	/*
	 * 生成为子计划计算输入参数的步骤。
	 *
	 * 我们将参数表达式求值到 resv/resnull 中，然后使用 PARAM_SET 更新参数。
	 * 我们这样做而不直接求值到参数中，是为了避免依赖指针值保持稳定或被包含
	 * 在生成的表达式中。对多个参数复用 resv/resnull 是可以的，因为每次参数
	 * 求值后都会紧跟一个 EEOP_PARAM_SET（因此值在可能被再次覆盖前已保存）。
	 *
	 * 我们需要执行的任何计算都可以在父 econtext 中进行，因为 Param 值不
	 * 需要具备每查询的生命周期。
	 */
	Assert(list_length(subplan->parParam) == list_length(subplan->args));
	forboth(l, subplan->parParam, pvar, subplan->args)
	{
		int			paramid = lfirst_int(l);
		Expr	   *arg = (Expr *) lfirst(pvar);

		ExecInitExprRec(arg, state, resv, resnull);

		scratch.opcode = EEOP_PARAM_SET;
		scratch.resvalue = resv;
		scratch.resnull = resnull;
		scratch.d.param.paramid = paramid;
		/* paramtype 实际上未使用，但我们不妨填上 */
		scratch.d.param.paramtype = exprType((Node *) arg);
		ExprEvalPushStep(state, &scratch);
	}

	sstate = ExecInitSubPlan(subplan, state->parent);

	/* 将 SubPlanState 节点添加到 state->parent->subPlan */
	state->parent->subPlan = lappend(state->parent->subPlan,
									 sstate);

	scratch.opcode = EEOP_SUBPLAN;
	scratch.resvalue = resv;
	scratch.resnull = resnull;
	scratch.d.subplan.sstate = sstate;

	ExprEvalPushStep(state, &scratch);
}

/*
 * 添加执行表达式主体之前所需的设置（setup）步骤。
 */
static void
ExecCreateExprSetupSteps(ExprState *state, Node *node)
{
	ExprSetupInfo info = {0, 0, 0, 0, 0, NIL};

	/* 预扫描以查明需要什么。 */
	expr_setup_walker(node, &info);

	/* 并生成这些步骤。 */
	ExecPushExprSetupSteps(state, &info);
}

/*
 * 按 "info" 指示添加执行表达式设置的步骤。
 * 这在构建覆盖多个表达式的 ExprState 时很有用。
 */
static void
ExecPushExprSetupSteps(ExprState *state, ExprSetupInfo *info)
{
	ExprEvalStep scratch = {0};
	ListCell   *lc;

	scratch.resvalue = NULL;
	scratch.resnull = NULL;

	/*
	 * 根据表达式中出现的任何 Var 的需要，添加拆解 ExprState 的
	 * inner/outer/scan/old/new 槽的步骤。
	 */
	if (info->last_inner > 0)
	{
		scratch.opcode = EEOP_INNER_FETCHSOME;
		scratch.d.fetch.last_var = info->last_inner;
		scratch.d.fetch.fixed = false;
		scratch.d.fetch.kind = NULL;
		scratch.d.fetch.known_desc = NULL;
		if (ExecComputeSlotInfo(state, &scratch))
			ExprEvalPushStep(state, &scratch);
	}
	if (info->last_outer > 0)
	{
		scratch.opcode = EEOP_OUTER_FETCHSOME;
		scratch.d.fetch.last_var = info->last_outer;
		scratch.d.fetch.fixed = false;
		scratch.d.fetch.kind = NULL;
		scratch.d.fetch.known_desc = NULL;
		if (ExecComputeSlotInfo(state, &scratch))
			ExprEvalPushStep(state, &scratch);
	}
	if (info->last_scan > 0)
	{
		scratch.opcode = EEOP_SCAN_FETCHSOME;
		scratch.d.fetch.last_var = info->last_scan;
		scratch.d.fetch.fixed = false;
		scratch.d.fetch.kind = NULL;
		scratch.d.fetch.known_desc = NULL;
		if (ExecComputeSlotInfo(state, &scratch))
			ExprEvalPushStep(state, &scratch);
	}
	if (info->last_old > 0)
	{
		scratch.opcode = EEOP_OLD_FETCHSOME;
		scratch.d.fetch.last_var = info->last_old;
		scratch.d.fetch.fixed = false;
		scratch.d.fetch.kind = NULL;
		scratch.d.fetch.known_desc = NULL;
		if (ExecComputeSlotInfo(state, &scratch))
			ExprEvalPushStep(state, &scratch);
	}
	if (info->last_new > 0)
	{
		scratch.opcode = EEOP_NEW_FETCHSOME;
		scratch.d.fetch.last_var = info->last_new;
		scratch.d.fetch.fixed = false;
		scratch.d.fetch.kind = NULL;
		scratch.d.fetch.known_desc = NULL;
		if (ExecComputeSlotInfo(state, &scratch))
			ExprEvalPushStep(state, &scratch);
	}

	/*
	 * 添加执行表达式中出现的任何 MULTIEXPR SubPlan 的步骤。我们需要在引用其
	 * 输出的任何 Param 被使用之前对这些 SubPlan 求值，但要在为它们可能包含的
	 * 任何 Var 引用做好准备之后。（MULTIEXPR SubPlan 之间不可能存在交叉引用，
	 * 因此无需担心它们的顺序。）
	 */
	foreach(lc, info->multiexpr_subplans)
	{
		SubPlan    *subplan = (SubPlan *) lfirst(lc);

		Assert(subplan->subLinkType == MULTIEXPR_SUBLINK);

		/* 结果可以忽略，但最好找个地方存放 */
		ExecInitSubPlanExpr(subplan, state,
							&state->resvalue, &state->resnull);
	}
}

/*
 * expr_setup_walker：ExecCreateExprSetupSteps 的表达式遍历函数
 */
static bool
expr_setup_walker(Node *node, ExprSetupInfo *info)
{
	if (node == NULL)
		return false;
	if (IsA(node, Var))
	{
		Var		   *variable = (Var *) node;
		AttrNumber	attnum = variable->varattno;

		switch (variable->varno)
		{
			case INNER_VAR:
				info->last_inner = Max(info->last_inner, attnum);
				break;

			case OUTER_VAR:
				info->last_outer = Max(info->last_outer, attnum);
				break;

				/* INDEX_VAR 由 default 分支处理 */

			default:
				switch (variable->varreturningtype)
				{
					case VAR_RETURNING_DEFAULT:
						info->last_scan = Max(info->last_scan, attnum);
						break;
					case VAR_RETURNING_OLD:
						info->last_old = Max(info->last_old, attnum);
						break;
					case VAR_RETURNING_NEW:
						info->last_new = Max(info->last_new, attnum);
						break;
				}
				break;
		}
		return false;
	}

	/* 一并收集所有 MULTIEXPR SubPlan */
	if (IsA(node, SubPlan))
	{
		SubPlan    *subplan = (SubPlan *) node;

		if (subplan->subLinkType == MULTIEXPR_SUBLINK)
			info->multiexpr_subplans = lappend(info->multiexpr_subplans,
											   subplan);
	}

	/*
	 * 不要检查 Aggref 或 WindowFunc 的参数或过滤器，因为它们不代表要在调用
	 * 表达式的 econtext 中求值的表达式。GroupingFunc 参数根本不会被求值。
	 */
	if (IsA(node, Aggref))
		return false;
	if (IsA(node, WindowFunc))
		return false;
	if (IsA(node, GroupingFunc))
		return false;
	return expression_tree_walker(node, expr_setup_walker, info);
}

/*
 * 计算 EEOP_*_FETCHSOME 操作的附加信息。
 *
 * 目标是确定一个槽是否是 'fixed'（固定的），即表达式的每次求值都将拥有
 * 相同类型的槽和等效的描述符。
 *
 * EEOP_OLD_FETCHSOME 和 EEOP_NEW_FETCHSOME 用于在显式引用 OLD/NEW 列时
 * 处理 RETURNING。在这两种情况下，元组描述符都来自父扫描节点，因此我们
 * 将它们与 EEOP_SCAN_FETCHSOME 同等对待。
 *
 * 如果需要拆解步骤则返回 true，否则返回 false。
 */
static bool
ExecComputeSlotInfo(ExprState *state, ExprEvalStep *op)
{
	PlanState  *parent = state->parent;
	TupleDesc	desc = NULL;
	const TupleTableSlotOps *tts_ops = NULL;
	bool		isfixed = false;
	ExprEvalOp	opcode = op->opcode;

	Assert(opcode == EEOP_INNER_FETCHSOME ||
		   opcode == EEOP_OUTER_FETCHSOME ||
		   opcode == EEOP_SCAN_FETCHSOME ||
		   opcode == EEOP_OLD_FETCHSOME ||
		   opcode == EEOP_NEW_FETCHSOME);

	if (op->d.fetch.known_desc != NULL)
	{
		desc = op->d.fetch.known_desc;
		tts_ops = op->d.fetch.kind;
		isfixed = op->d.fetch.kind != NULL;
	}
	else if (!parent)
	{
		isfixed = false;
	}
	else if (opcode == EEOP_INNER_FETCHSOME)
	{
		PlanState  *is = innerPlanState(parent);

		if (parent->inneropsset && !parent->inneropsfixed)
		{
			isfixed = false;
		}
		else if (parent->inneropsset && parent->innerops)
		{
			isfixed = true;
			tts_ops = parent->innerops;
			desc = ExecGetResultType(is);
		}
		else if (is)
		{
			tts_ops = ExecGetResultSlotOps(is, &isfixed);
			desc = ExecGetResultType(is);
		}
	}
	else if (opcode == EEOP_OUTER_FETCHSOME)
	{
		PlanState  *os = outerPlanState(parent);

		if (parent->outeropsset && !parent->outeropsfixed)
		{
			isfixed = false;
		}
		else if (parent->outeropsset && parent->outerops)
		{
			isfixed = true;
			tts_ops = parent->outerops;
			desc = ExecGetResultType(os);
		}
		else if (os)
		{
			tts_ops = ExecGetResultSlotOps(os, &isfixed);
			desc = ExecGetResultType(os);
		}
	}
	else if (opcode == EEOP_SCAN_FETCHSOME ||
			 opcode == EEOP_OLD_FETCHSOME ||
			 opcode == EEOP_NEW_FETCHSOME)
	{
		desc = parent->scandesc;

		if (parent->scanops)
			tts_ops = parent->scanops;

		if (parent->scanopsset)
			isfixed = parent->scanopsfixed;
	}

	if (isfixed && desc != NULL && tts_ops != NULL)
	{
		op->d.fetch.fixed = true;
		op->d.fetch.kind = tts_ops;
		op->d.fetch.known_desc = desc;
	}
	else
	{
		op->d.fetch.fixed = false;
		op->d.fetch.kind = NULL;
		op->d.fetch.known_desc = NULL;
	}

	/* 如果已知槽始终是虚拟（virtual）槽，则永远无需拆解 */
	if (op->d.fetch.fixed && op->d.fetch.kind == &TTSOpsVirtual)
		return false;

	return true;
}

/*
 * 为整行变量的求值准备步骤。调用方仍需压入该步骤。
 */
static void
ExecInitWholeRowVar(ExprEvalStep *scratch, Var *variable, ExprState *state)
{
	PlanState  *parent = state->parent;

	/* 填充除目标以外的所有字段 */
	scratch->opcode = EEOP_WHOLEROW;
	scratch->d.wholerow.var = variable;
	scratch->d.wholerow.first = true;
	scratch->d.wholerow.slow = false;
	scratch->d.wholerow.tupdesc = NULL; /* 在运行时填充 */
	scratch->d.wholerow.junkFilter = NULL;

	/* 如果 Var 引用 OLD/NEW，则更新 ExprState 标志 */
	if (variable->varreturningtype == VAR_RETURNING_OLD)
		state->flags |= EEO_FLAG_HAS_OLD;
	else if (variable->varreturningtype == VAR_RETURNING_NEW)
		state->flags |= EEO_FLAG_HAS_NEW;

	/*
	 * 如果输入元组来自子查询，它可能包含 "resjunk" 列（例如 GROUP BY 或
	 * ORDER BY 列），我们不希望在整行结果中保留这些列。我们可以通过让元组
	 * 经过一个 JunkFilter 来去除这些列——但要创建一个 JunkFilter，我们必须
	 * 获取该子查询的目标列表。幸运的是，可能出现这种情况的场景不多，且我们
	 * 可以通过检查父 PlanState 来识别所有这些场景。我们假设在没有父计划的
	 * 独立表达式中不会存在此问题。（整行 Var 可能出现在此类表达式中，但它们
	 * 将始终引用表行。）
	 */
	if (parent)
	{
		PlanState  *subplan = NULL;

		switch (nodeTag(parent))
		{
			case T_SubqueryScanState:
				subplan = ((SubqueryScanState *) parent)->subplan;
				break;
			case T_CteScanState:
				subplan = ((CteScanState *) parent)->cteplanstate;
				break;
			default:
				break;
		}

		if (subplan)
		{
			bool		junk_filter_needed = false;
			ListCell   *tlist;

			/* 检测子查询 tlist 是否确实包含任何 junk 列 */
			foreach(tlist, subplan->plan->targetlist)
			{
				TargetEntry *tle = (TargetEntry *) lfirst(tlist);

				if (tle->resjunk)
				{
					junk_filter_needed = true;
					break;
				}
			}

			/* 如果包含，现在构建 JunkFilter */
			if (junk_filter_needed)
			{
				scratch->d.wholerow.junkFilter =
					ExecInitJunkFilter(subplan->plan->targetlist,
									   ExecInitExtraTupleSlot(parent->state, NULL,
															  &TTSOpsVirtual));
			}
		}
	}
}

/*
 * 准备 SubscriptingRef 表达式的求值。
 */
static void
ExecInitSubscriptingRef(ExprEvalStep *scratch, SubscriptingRef *sbsref,
						ExprState *state, Datum *resv, bool *resnull)
{
	bool		isAssignment = (sbsref->refassgnexpr != NULL);
	int			nupper = list_length(sbsref->refupperindexpr);
	int			nlower = list_length(sbsref->reflowerindexpr);
	const SubscriptRoutines *sbsroutines;
	SubscriptingRefState *sbsrefstate;
	SubscriptExecSteps methods;
	char	   *ptr;
	List	   *adjust_jumps = NIL;
	ListCell   *lc;
	int			i;

	/* 查找下标支持方法 */
	sbsroutines = getSubscriptingRoutines(sbsref->refcontainertype, NULL);
	if (!sbsroutines)
		ereport(ERROR,
				(errcode(ERRCODE_DATATYPE_MISMATCH),
				 errmsg("cannot subscript type %s because it does not support subscripting",
						format_type_be(sbsref->refcontainertype)),
				 state->parent ?
				 executor_errposition(state->parent->state,
									  exprLocation((Node *) sbsref)) : 0));

	/* 分配 sbsrefstate，并预留足够空间以容纳逐下标数组 */
	sbsrefstate = palloc0(MAXALIGN(sizeof(SubscriptingRefState)) +
						  (nupper + nlower) * (sizeof(Datum) +
											   2 * sizeof(bool)));

	/* 填充 SubscriptingRefState 的常量字段 */
	sbsrefstate->isassignment = isAssignment;
	sbsrefstate->numupper = nupper;
	sbsrefstate->numlower = nlower;
	/* 设置逐下标数组 */
	ptr = ((char *) sbsrefstate) + MAXALIGN(sizeof(SubscriptingRefState));
	sbsrefstate->upperindex = (Datum *) ptr;
	ptr += nupper * sizeof(Datum);
	sbsrefstate->lowerindex = (Datum *) ptr;
	ptr += nlower * sizeof(Datum);
	sbsrefstate->upperprovided = (bool *) ptr;
	ptr += nupper * sizeof(bool);
	sbsrefstate->lowerprovided = (bool *) ptr;
	ptr += nlower * sizeof(bool);
	sbsrefstate->upperindexnull = (bool *) ptr;
	ptr += nupper * sizeof(bool);
	sbsrefstate->lowerindexnull = (bool *) ptr;
	/* 注释掉的代码：ptr += nlower * sizeof(bool); */

	/*
	 * 给容器类型专用代码一次机会。它必须用函数指针填充 "methods" 结构体，
	 * 供我们在下面的执行步骤中可能使用；它还可以选择性地设置由 workspace
	 * 字段指向的一些数据。
	 */
	memset(&methods, 0, sizeof(methods));
	sbsroutines->exec_setup(sbsref, sbsrefstate, &methods);

	/*
	 * 对数组输入求值。将其求值到 resv/resnull 中是安全的，因为我们不会将其
	 * 用作任何其他子表达式的目标，而且它会被最后压入的最终
	 * EEOP_SBSREF_FETCH/ASSIGN 步骤覆盖。
	 */
	ExecInitExprRec(sbsref->refexpr, state, resv, resnull);

	/*
	 * 如果 refexpr 产生 NULL 且操作应为严格（strict）的，则结果为 NULL。
	 * 由于我们已将数组求值到了所需的目标位置，因此只需用 JUMP_IF_NULL 即可
	 * 实现。
	 */
	if (!isAssignment && sbsroutines->fetch_strict)
	{
		scratch->opcode = EEOP_JUMP_IF_NULL;
		scratch->d.jump.jumpdone = -1;	/* 稍后调整 */
		ExprEvalPushStep(state, scratch);
		adjust_jumps = lappend_int(adjust_jumps,
								   state->steps_len - 1);
	}

	/* 对上界下标求值 */
	i = 0;
	foreach(lc, sbsref->refupperindexpr)
	{
		Expr	   *e = (Expr *) lfirst(lc);

		/* 切片时可以省略单个下标边界 */
		if (!e)
		{
			sbsrefstate->upperprovided[i] = false;
			sbsrefstate->upperindexnull[i] = true;
		}
		else
		{
			sbsrefstate->upperprovided[i] = true;
			/* 每个下标都被求值到相应的数组条目中 */
			ExecInitExprRec(e, state,
							&sbsrefstate->upperindex[i],
							&sbsrefstate->upperindexnull[i]);
		}
		i++;
	}

	/* 类似地对下界下标求值 */
	i = 0;
	foreach(lc, sbsref->reflowerindexpr)
	{
		Expr	   *e = (Expr *) lfirst(lc);

		/* 切片时可以省略单个下标边界 */
		if (!e)
		{
			sbsrefstate->lowerprovided[i] = false;
			sbsrefstate->lowerindexnull[i] = true;
		}
		else
		{
			sbsrefstate->lowerprovided[i] = true;
			/* 每个下标都被求值到相应的数组条目中 */
			ExecInitExprRec(e, state,
							&sbsrefstate->lowerindex[i],
							&sbsrefstate->lowerindexnull[i]);
		}
		i++;
	}

	/* SBSREF_SUBSCRIPTS 一次性检查并转换所有下标 */
	if (methods.sbs_check_subscripts)
	{
		scratch->opcode = EEOP_SBSREF_SUBSCRIPTS;
		scratch->d.sbsref_subscript.subscriptfunc = methods.sbs_check_subscripts;
		scratch->d.sbsref_subscript.state = sbsrefstate;
		scratch->d.sbsref_subscript.jumpdone = -1;	/* 稍后调整 */
		ExprEvalPushStep(state, scratch);
		adjust_jumps = lappend_int(adjust_jumps,
								   state->steps_len - 1);
	}

	if (isAssignment)
	{
		Datum	   *save_innermost_caseval;
		bool	   *save_innermost_casenull;

		/* 检查未实现的方法 */
		if (!methods.sbs_assign)
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
					 errmsg("type %s does not support subscripted assignment",
							format_type_be(sbsref->refcontainertype))));

		/*
		 * 我们可能遇到嵌套赋值情况，其中 refassgnexpr 本身就是 FieldStore 或
		 * SubscriptingRef，需要获取并修改被替换的数组元素或切片的旧值。若如此，
		 * 我们必须提取该值并通过 CaseTestExpr 机制向下传递。复用 CASE 机制是
		 * 安全的，因为此处与需要该值的位置之间不可能存在 CASE，数组赋值也不可能
		 * 位于 CASE 内部。（因此保存和恢复 innermost_caseval 只是出于谨慎，但我
		 * 们还是这样做。）
		 *
		 * 由于获取旧元素可能开销不小，因此仅在参数确实需要时才执行。
		 */
		if (isAssignmentIndirectionExpr(sbsref->refassgnexpr))
		{
			if (!methods.sbs_fetch_old)
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
						 errmsg("type %s does not support subscripted assignment",
								format_type_be(sbsref->refcontainertype))));
			scratch->opcode = EEOP_SBSREF_OLD;
			scratch->d.sbsref.subscriptfunc = methods.sbs_fetch_old;
			scratch->d.sbsref.state = sbsrefstate;
			ExprEvalPushStep(state, scratch);
		}

		/* SBSREF_OLD 将提取出的值放入 prevvalue/prevnull */
		save_innermost_caseval = state->innermost_caseval;
		save_innermost_casenull = state->innermost_casenull;
		state->innermost_caseval = &sbsrefstate->prevvalue;
		state->innermost_casenull = &sbsrefstate->prevnull;

		/* 将替换值求值到 replacevalue/replacenull */
		ExecInitExprRec(sbsref->refassgnexpr, state,
						&sbsrefstate->replacevalue, &sbsrefstate->replacenull);

		state->innermost_caseval = save_innermost_caseval;
		state->innermost_casenull = save_innermost_casenull;

		/* 并执行赋值 */
		scratch->opcode = EEOP_SBSREF_ASSIGN;
		scratch->d.sbsref.subscriptfunc = methods.sbs_assign;
		scratch->d.sbsref.state = sbsrefstate;
		ExprEvalPushStep(state, scratch);
	}
	else
	{
		/* 数组获取要简单得多 */
		scratch->opcode = EEOP_SBSREF_FETCH;
		scratch->d.sbsref.subscriptfunc = methods.sbs_fetch;
		scratch->d.sbsref.state = sbsrefstate;
		ExprEvalPushStep(state, scratch);
	}

	/* 调整跳转目标 */
	foreach(lc, adjust_jumps)
	{
		ExprEvalStep *as = &state->steps[lfirst_int(lc)];

		if (as->opcode == EEOP_SBSREF_SUBSCRIPTS)
		{
			Assert(as->d.sbsref_subscript.jumpdone == -1);
			as->d.sbsref_subscript.jumpdone = state->steps_len;
		}
		else
		{
			Assert(as->opcode == EEOP_JUMP_IF_NULL);
			Assert(as->d.jump.jumpdone == -1);
			as->d.jump.jumpdone = state->steps_len;
		}
	}
}

/*
 * 准备 SubscriptingRef 表达式求值的辅助函数：判断 expr 是否是需要传入
 * 旧元素值的嵌套 FieldStore 或 SubscriptingRef。
 *
 * （我们也可以在 FieldStore 中使用此函数，但在那种情况下传递旧值开销很低，
 * 没有必要。）
 *
 * 注意：看起来这似乎需要递归，但在大多数情况下并不需要；CaseTestExpr
 * （如有）将直接是顶层节点的 arg 或 refexpr。嵌套赋值场景会产生这样的
 * 表达式树：每一层赋值都有自己的 CaseTestExpr，而递归结构出现在 newvals
 * 或 refassgnexpr 字段中。不过存在一个例外：如果数组是域数组（array-of-domain），
 * refassgnexpr 将是一个 CoerceToDomain 或 RelabelType，我们需要能够穿透它。
 */
static bool
isAssignmentIndirectionExpr(Expr *expr)
{
	if (expr == NULL)
		return false;			/* 只是出于谨慎 */
	if (IsA(expr, FieldStore))
	{
		FieldStore *fstore = (FieldStore *) expr;

		if (fstore->arg && IsA(fstore->arg, CaseTestExpr))
			return true;
	}
	else if (IsA(expr, SubscriptingRef))
	{
		SubscriptingRef *sbsRef = (SubscriptingRef *) expr;

		if (sbsRef->refexpr && IsA(sbsRef->refexpr, CaseTestExpr))
			return true;
	}
	else if (IsA(expr, CoerceToDomain))
	{
		CoerceToDomain *cd = (CoerceToDomain *) expr;

		return isAssignmentIndirectionExpr(cd->arg);
	}
	else if (IsA(expr, RelabelType))
	{
		RelabelType *r = (RelabelType *) expr;

		return isAssignmentIndirectionExpr(r->arg);
	}
	return false;
}

/*
 * 准备 CoerceToDomain 表达式的求值。
 */
static void
ExecInitCoerceToDomain(ExprEvalStep *scratch, CoerceToDomain *ctest,
					   ExprState *state, Datum *resv, bool *resnull)
{
	DomainConstraintRef *constraint_ref;
	Datum	   *domainval = NULL;
	bool	   *domainnull = NULL;
	ListCell   *l;

	scratch->d.domaincheck.resulttype = ctest->resulttype;
	/* 仅在需要时分配工作区 */
	scratch->d.domaincheck.checkvalue = NULL;
	scratch->d.domaincheck.checknull = NULL;
	scratch->d.domaincheck.escontext = state->escontext;

	/*
	 * 对参数求值——可以直接将其存入 resv/resnull，如果约束失败就会报错，
	 * 否则它就是需要返回的值。
	 */
	ExecInitExprRec(ctest->arg, state, resv, resnull);

	/*
	 * 注意：如果参数是 varlena 类型，它可能是一个可读写（R/W）的扩展对象。
	 * 我们希望返回 R/W 指针作为最终结果，但必须向检查表达式中的任何函数传递
	 * R/O 指针作为待测试值。不过，除非确实至少存在一个检查表达式，否则我们
	 * 不费事生成 MAKE_READONLY 步骤。在测试之前，domainval/domainnull 为 NULL。
	 */

	/*
	 * 收集与该域关联的约束。
	 *
	 * 注意：在 PG v10 之前，我们在表达式每次求值期间都会重新检查约束集合。
	 * 现在我们在执行器初始化期间将它们固化到 ExprState 中。这意味着我们不再
	 * 需要 typcache.c 提供已编译的表达式。
	 */
	constraint_ref = palloc_object(DomainConstraintRef);
	InitDomainConstraintRef(ctest->resulttype,
							constraint_ref,
							CurrentMemoryContext,
							false);

	/*
	 * 编译检查每条域约束的代码。NOTNULL 约束可直接应用于 resv/resnull 值，
	 * 但对于 CHECK 约束则需要做更多工作。
	 */
	foreach(l, constraint_ref->constraints)
	{
		DomainConstraintState *con = (DomainConstraintState *) lfirst(l);
		Datum	   *save_innermost_domainval;
		bool	   *save_innermost_domainnull;

		scratch->d.domaincheck.constraintname = con->name;

		switch (con->constrainttype)
		{
			case DOM_CONSTRAINT_NOTNULL:
				scratch->opcode = EEOP_DOMAIN_NOTNULL;
				ExprEvalPushStep(state, scratch);
				break;
			case DOM_CONSTRAINT_CHECK:
				/* 如果尚未分配，则为 CHECK 输出分配工作区 */
				if (scratch->d.domaincheck.checkvalue == NULL)
				{
					scratch->d.domaincheck.checkvalue =
						palloc_object(Datum);
					scratch->d.domaincheck.checknull =
						palloc_object(bool);
				}

				/*
				 * 如果是第一次经过，确定 CoerceToDomainValue 节点应从何处读取。
				 */
				if (domainval == NULL)
				{
					/*
					 * 由于该值可能被多次读取，强制设为只读（R/O）——但仅在它可能是扩展
					 * Datum 时才这样做。
					 */
					if (get_typlen(ctest->resulttype) == -1)
					{
						ExprEvalStep scratch2 = {0};

						/* 是的，因此为 MAKE_READONLY 创建输出工作区 */
						domainval = palloc_object(Datum);
						domainnull = palloc_object(bool);

						/* 生成 MAKE_READONLY */
						scratch2.opcode = EEOP_MAKE_READONLY;
						scratch2.resvalue = domainval;
						scratch2.resnull = domainnull;
						scratch2.d.make_readonly.value = resv;
						scratch2.d.make_readonly.isnull = resnull;
						ExprEvalPushStep(state, &scratch2);
					}
					else
					{
						/* 不是，因此从 resv/resnull 读取即可 */
						domainval = resv;
						domainnull = resnull;
					}
				}

				/*
				 * 设置由 CoerceToDomainValue 节点返回的值。我们必须保存并恢复
				 * innermost_domainval/null 字段，以防此节点本身位于另一个域的检查表达式内。
				 */
				save_innermost_domainval = state->innermost_domainval;
				save_innermost_domainnull = state->innermost_domainnull;
				state->innermost_domainval = domainval;
				state->innermost_domainnull = domainnull;

				/* 对检查表达式的值求值 */
				ExecInitExprRec(con->check_expr, state,
								scratch->d.domaincheck.checkvalue,
								scratch->d.domaincheck.checknull);

				state->innermost_domainval = save_innermost_domainval;
				state->innermost_domainnull = save_innermost_domainnull;

				/* 现在测试结果 */
				scratch->opcode = EEOP_DOMAIN_CHECK;
				ExprEvalPushStep(state, scratch);

				break;
			default:
				elog(ERROR, "unrecognized constraint type: %d",
					 (int) con->constrainttype);
				break;
		}
	}
}

/*
 * 为一个分组集（grouping sets）阶段中的所有聚合状态转移/合并函数调用构建
 * 代码。它必须调用该阶段中所有基于排序的转移（若 doSort 为 true）、所有
 * 基于哈希的转移（若 doHash 为 true），或两者都调用（两者均为 true）。
 *
 * 生成的表达式将针对每组转移值先检查过滤器，然后计算聚合输入，对于严格
 * （strict）状态转移函数检查输入不为 NULL，最后为每个并发计算的分组集
 * 调用状态转移。
 *
 * 如果 nullcheck 为 true，生成的代码将检查指向 AggStatePerGroup 数组的
 * 指针是否为 NULL，如果是则跳过求值。
 */
ExprState *
ExecBuildAggTrans(AggState *aggstate, AggStatePerPhase phase,
				  bool doSort, bool doHash, bool nullcheck)
{
	ExprState  *state = makeNode(ExprState);
	PlanState  *parent = &aggstate->ss.ps;
	ExprEvalStep scratch = {0};
	bool		isCombine = DO_AGGSPLIT_COMBINE(aggstate->aggsplit);
	ExprSetupInfo deform = {0, 0, 0, 0, 0, NIL};

	state->expr = (Expr *) aggstate;
	state->parent = parent;

	scratch.resvalue = &state->resvalue;
	scratch.resnull = &state->resnull;

	/*
	 * 首先弄清楚我们需要哪些槽，以及每个槽需要多少列。
	 */
	for (int transno = 0; transno < aggstate->numtrans; transno++)
	{
		AggStatePerTrans pertrans = &aggstate->pertrans[transno];

		expr_setup_walker((Node *) pertrans->aggref->aggdirectargs,
						  &deform);
		expr_setup_walker((Node *) pertrans->aggref->args,
						  &deform);
		expr_setup_walker((Node *) pertrans->aggref->aggorder,
						  &deform);
		expr_setup_walker((Node *) pertrans->aggref->aggdistinct,
						  &deform);
		expr_setup_walker((Node *) pertrans->aggref->aggfilter,
						  &deform);
	}
	ExecPushExprSetupSteps(state, &deform);

	/*
	 * 为每个转移值/分组集组合生成指令。
	 */
	for (int transno = 0; transno < aggstate->numtrans; transno++)
	{
		AggStatePerTrans pertrans = &aggstate->pertrans[transno];
		FunctionCallInfo trans_fcinfo = pertrans->transfn_fcinfo;
		List	   *adjust_bailout = NIL;
		NullableDatum *strictargs = NULL;
		bool	   *strictnulls = NULL;
		int			argno;
		ListCell   *bail;

		/*
		 * 如果存在过滤器，先生成过滤器代码。在计算输入之前这样做，以避免可能
		 * 不必要的计算，或者更糟的是产生意外的副作用。执行合并时，所有必要的
		 * 过滤都已完成。
		 */
		if (pertrans->aggref->aggfilter && !isCombine)
		{
			/* 对过滤表达式求值 */
			ExecInitExprRec(pertrans->aggref->aggfilter, state,
							&state->resvalue, &state->resnull);
			/* 若为 false 则跳出 */
			scratch.opcode = EEOP_JUMP_IF_NOT_TRUE;
			scratch.d.jump.jumpdone = -1;	/* 稍后调整 */
			ExprEvalPushStep(state, &scratch);
			adjust_bailout = lappend_int(adjust_bailout,
										 state->steps_len - 1);
		}

		/*
		 * 对聚合/合并函数的参数求值。
		 */
		argno = 0;
		if (isCombine)
		{
			/*
			 * 合并两个聚合转移值。输入不再直接来自元组，而是（可能已反序列化的）
			 * 转移值。
			 */
			TargetEntry *source_tle;

			Assert(pertrans->numSortCols == 0);
			Assert(list_length(pertrans->aggref->args) == 1);

			strictargs = trans_fcinfo->args + 1;
			source_tle = (TargetEntry *) linitial(pertrans->aggref->args);

			/*
			 * 如果我们在调用合并函数之前必须反序列化输入状态，则会设置
			 * deserialfn_oid。
			 */
			if (!OidIsValid(pertrans->deserialfn_oid))
			{
				/*
				 * 从 1 开始，因为第 0 个参数将是转移值
				 */
				ExecInitExprRec(source_tle->expr, state,
								&trans_fcinfo->args[argno + 1].value,
								&trans_fcinfo->args[argno + 1].isnull);
			}
			else
			{
				FunctionCallInfo ds_fcinfo = pertrans->deserialfn_fcinfo;

				/* 对参数求值 */
				ExecInitExprRec(source_tle->expr, state,
								&ds_fcinfo->args[0].value,
								&ds_fcinfo->args[0].isnull);

				/* 出于类型安全原因提供的虚拟第二个参数 */
				ds_fcinfo->args[1].value = PointerGetDatum(NULL);
				ds_fcinfo->args[1].isnull = false;

				/*
				 * 不要用 NULL 输入调用严格的（strict）反序列化函数
				 */
				if (pertrans->deserialfn.fn_strict)
					scratch.opcode = EEOP_AGG_STRICT_DESERIALIZE;
				else
					scratch.opcode = EEOP_AGG_DESERIALIZE;

				scratch.d.agg_deserialize.fcinfo_data = ds_fcinfo;
				scratch.d.agg_deserialize.jumpnull = -1;	/* 稍后调整 */
				scratch.resvalue = &trans_fcinfo->args[argno + 1].value;
				scratch.resnull = &trans_fcinfo->args[argno + 1].isnull;

				ExprEvalPushStep(state, &scratch);
				/* 除非函数是严格的，否则不要添加调整项 */
				if (pertrans->deserialfn.fn_strict)
					adjust_bailout = lappend_int(adjust_bailout,
												 state->steps_len - 1);

				/* 恢复 scratch 字段的常规设置 */
				scratch.resvalue = &state->resvalue;
				scratch.resnull = &state->resnull;
			}
			argno++;

			Assert(pertrans->numInputs == argno);
		}
		else if (!pertrans->aggsortrequired)
		{
			ListCell   *arg;

			/*
			 * 不带 ORDER BY / DISTINCT 的普通状态转移函数，或者带有 ORDER BY /
			 * DISTINCT 但规划器已提供了预排序输入。
			 */
			strictargs = trans_fcinfo->args + 1;

			foreach(arg, pertrans->aggref->args)
			{
				TargetEntry *source_tle = (TargetEntry *) lfirst(arg);

				/*
				 * 不要为预排序聚合中可能存在的任何 ORDER BY 子句初始化参数。
				 */
				if (argno == pertrans->numTransInputs)
					break;

				/*
				 * 从 1 开始，因为第 0 个参数将是转移值
				 */
				ExecInitExprRec(source_tle->expr, state,
								&trans_fcinfo->args[argno + 1].value,
								&trans_fcinfo->args[argno + 1].isnull);
				argno++;
			}
			Assert(pertrans->numTransInputs == argno);
		}
		else if (pertrans->numInputs == 1)
		{
			/*
			 * 非预排序的 DISTINCT 和/或 ORDER BY 情况，仅按单列排序。
			 */
			TargetEntry *source_tle =
				(TargetEntry *) linitial(pertrans->aggref->args);

			Assert(list_length(pertrans->aggref->args) == 1);

			ExecInitExprRec(source_tle->expr, state,
							&state->resvalue,
							&state->resnull);
			strictnulls = &state->resnull;
			argno++;

			Assert(pertrans->numInputs == argno);
		}
		else
		{
			/*
			 * 非预排序的 DISTINCT 和/或 ORDER BY 情况，按多列排序。
			 */
			Datum	   *values = pertrans->sortslot->tts_values;
			bool	   *nulls = pertrans->sortslot->tts_isnull;
			ListCell   *arg;

			strictnulls = nulls;

			foreach(arg, pertrans->aggref->args)
			{
				TargetEntry *source_tle = (TargetEntry *) lfirst(arg);

				ExecInitExprRec(source_tle->expr, state,
								&values[argno], &nulls[argno]);
				argno++;
			}
			Assert(pertrans->numInputs == argno);
		}

		/*
		 * 对于严格的 transfn，遇到 NULL 输入时什么也不做，只是保留先前的
		 * transValue。这对普通聚合以及排序/去重聚合都适用。
		 */
		if (trans_fcinfo->flinfo->fn_strict && pertrans->numTransInputs > 0)
		{
			if (strictnulls)
				scratch.opcode = EEOP_AGG_STRICT_INPUT_CHECK_NULLS;
			else if (strictargs && pertrans->numTransInputs == 1)
				scratch.opcode = EEOP_AGG_STRICT_INPUT_CHECK_ARGS_1;
			else
				scratch.opcode = EEOP_AGG_STRICT_INPUT_CHECK_ARGS;
			scratch.d.agg_strict_input_check.nulls = strictnulls;
			scratch.d.agg_strict_input_check.args = strictargs;
			scratch.d.agg_strict_input_check.jumpnull = -1; /* 稍后调整 */
			scratch.d.agg_strict_input_check.nargs = pertrans->numTransInputs;
			ExprEvalPushStep(state, &scratch);
			adjust_bailout = lappend_int(adjust_bailout,
										 state->steps_len - 1);
		}

		/* 处理具有预排序输入的 DISTINCT 聚合 */
		if (pertrans->numDistinctCols > 0 && !pertrans->aggsortrequired)
		{
			if (pertrans->numDistinctCols > 1)
				scratch.opcode = EEOP_AGG_PRESORTED_DISTINCT_MULTI;
			else
				scratch.opcode = EEOP_AGG_PRESORTED_DISTINCT_SINGLE;

			scratch.d.agg_presorted_distinctcheck.pertrans = pertrans;
			scratch.d.agg_presorted_distinctcheck.jumpdistinct = -1;	/* 稍后调整 */
			ExprEvalPushStep(state, &scratch);
			adjust_bailout = lappend_int(adjust_bailout,
										 state->steps_len - 1);
		}

		/*
		 * 调用状态转移函数（针对每个并发求值的分组集调用一次）。按适用情况对基于
		 * 排序和基于哈希的计算都这样做。
		 */
		if (doSort)
		{
			int			processGroupingSets = Max(phase->numsets, 1);
			int			setoff = 0;

			for (int setno = 0; setno < processGroupingSets; setno++)
			{
				ExecBuildAggTransCall(state, aggstate, &scratch, trans_fcinfo,
									  pertrans, transno, setno, setoff, false,
									  nullcheck);
				setoff++;
			}
		}

		if (doHash)
		{
			int			numHashes = aggstate->num_hashes;
			int			setoff;

			/* 在 MIXED 模式下，前面还会有转移值 */
			if (aggstate->aggstrategy != AGG_HASHED)
				setoff = aggstate->maxsets;
			else
				setoff = 0;

			for (int setno = 0; setno < numHashes; setno++)
			{
				ExecBuildAggTransCall(state, aggstate, &scratch, trans_fcinfo,
									  pertrans, transno, setno, setoff, true,
									  nullcheck);
				setoff++;
			}
		}

		/* 调整提前退出的跳转目标 */
		foreach(bail, adjust_bailout)
		{
			ExprEvalStep *as = &state->steps[lfirst_int(bail)];

			if (as->opcode == EEOP_JUMP_IF_NOT_TRUE)
			{
				Assert(as->d.jump.jumpdone == -1);
				as->d.jump.jumpdone = state->steps_len;
			}
			else if (as->opcode == EEOP_AGG_STRICT_INPUT_CHECK_ARGS ||
					 as->opcode == EEOP_AGG_STRICT_INPUT_CHECK_ARGS_1 ||
					 as->opcode == EEOP_AGG_STRICT_INPUT_CHECK_NULLS)
			{
				Assert(as->d.agg_strict_input_check.jumpnull == -1);
				as->d.agg_strict_input_check.jumpnull = state->steps_len;
			}
			else if (as->opcode == EEOP_AGG_STRICT_DESERIALIZE)
			{
				Assert(as->d.agg_deserialize.jumpnull == -1);
				as->d.agg_deserialize.jumpnull = state->steps_len;
			}
			else if (as->opcode == EEOP_AGG_PRESORTED_DISTINCT_SINGLE ||
					 as->opcode == EEOP_AGG_PRESORTED_DISTINCT_MULTI)
			{
				Assert(as->d.agg_presorted_distinctcheck.jumpdistinct == -1);
				as->d.agg_presorted_distinctcheck.jumpdistinct = state->steps_len;
			}
			else
				Assert(false);
		}
	}

	scratch.resvalue = NULL;
	scratch.resnull = NULL;
	scratch.opcode = EEOP_DONE_NO_RETURN;
	ExprEvalPushStep(state, &scratch);

	ExecReadyExpr(state);

	return state;
}

/*
 * 为单个转移值构建状态转移/合并函数调用。由于存在多个调用点（某些分组集
 * 情况下的哈希和排序），因此从 ExecBuildAggTrans() 中拆分出来。
 */
static void
ExecBuildAggTransCall(ExprState *state, AggState *aggstate,
					  ExprEvalStep *scratch,
					  FunctionCallInfo fcinfo, AggStatePerTrans pertrans,
					  int transno, int setno, int setoff, bool ishash,
					  bool nullcheck)
{
	ExprContext *aggcontext;
	int			adjust_jumpnull = -1;

	if (ishash)
		aggcontext = aggstate->hashcontext;
	else
		aggcontext = aggstate->aggcontexts[setno];

	/* 添加 NULL 指针检查？ */
	if (nullcheck)
	{
		scratch->opcode = EEOP_AGG_PLAIN_PERGROUP_NULLCHECK;
		scratch->d.agg_plain_pergroup_nullcheck.setoff = setoff;
		/* 稍后调整 */
		scratch->d.agg_plain_pergroup_nullcheck.jumpnull = -1;
		ExprEvalPushStep(state, scratch);
		adjust_jumpnull = state->steps_len - 1;
	}

	/*
	 * 确定适当的转移实现。
	 *
	 * 对于无序聚合以及具有预排序输入的 ORDER BY / DISTINCT 聚合：
	 *
	 * 如果 pg_aggregate 表中不存在转移状态的初始值，我们将让外层 procNode
	 * 返回的第一个非 NULL 值成为初始值。（这对 max() 和 min() 等聚合很有用。）
	 * noTransValue 标志表明我们需要这样做。如果为 true，则生成
	 * EEOP_AGG_INIT_STRICT_PLAIN_TRANS{,_BYVAL} 步骤。此步骤还需要完成下面
	 * 描述的工作：
	 *
	 * 如果函数是严格的，但确实有初始值，则选择
	 * EEOP_AGG_STRICT_PLAIN_TRANS{,_BYVAL}，它在转移值已变为 NULL（因为先前的
	 * 转移函数返回了 NULL）时跳过转移函数。此步骤还需要完成下面描述的工作：
	 *
	 * 否则我们调用 EEOP_AGG_PLAIN_TRANS{,_BYVAL}，它不需要执行上述任何检查。
	 *
	 * 让各步骤承担重叠的职责并不美观，但聚合对性能非常敏感，因此这样做是值得的。
	 *
	 * 对于有序聚合：
	 *
	 * 只需在用于单有序列的较快路径和用于多列的路径之间进行选择。严格性检查等
	 * 工作在聚合最终化时完成。参见 process_ordered_aggregate_{single, multi}
	 * 和 advance_transition_function。
	 */
	if (!pertrans->aggsortrequired)
	{
		if (pertrans->transtypeByVal)
		{
			if (fcinfo->flinfo->fn_strict &&
				pertrans->initValueIsNull)
				scratch->opcode = EEOP_AGG_PLAIN_TRANS_INIT_STRICT_BYVAL;
			else if (fcinfo->flinfo->fn_strict)
				scratch->opcode = EEOP_AGG_PLAIN_TRANS_STRICT_BYVAL;
			else
				scratch->opcode = EEOP_AGG_PLAIN_TRANS_BYVAL;
		}
		else
		{
			if (fcinfo->flinfo->fn_strict &&
				pertrans->initValueIsNull)
				scratch->opcode = EEOP_AGG_PLAIN_TRANS_INIT_STRICT_BYREF;
			else if (fcinfo->flinfo->fn_strict)
				scratch->opcode = EEOP_AGG_PLAIN_TRANS_STRICT_BYREF;
			else
				scratch->opcode = EEOP_AGG_PLAIN_TRANS_BYREF;
		}
	}
	else if (pertrans->numInputs == 1)
		scratch->opcode = EEOP_AGG_ORDERED_TRANS_DATUM;
	else
		scratch->opcode = EEOP_AGG_ORDERED_TRANS_TUPLE;

	scratch->d.agg_trans.pertrans = pertrans;
	scratch->d.agg_trans.setno = setno;
	scratch->d.agg_trans.setoff = setoff;
	scratch->d.agg_trans.transno = transno;
	scratch->d.agg_trans.aggcontext = aggcontext;
	ExprEvalPushStep(state, scratch);

	/* 修正 jumpnull */
	if (adjust_jumpnull != -1)
	{
		ExprEvalStep *as = &state->steps[adjust_jumpnull];

		Assert(as->opcode == EEOP_AGG_PLAIN_PERGROUP_NULLCHECK);
		Assert(as->d.agg_plain_pergroup_nullcheck.jumpnull == -1);
		as->d.agg_plain_pergroup_nullcheck.jumpnull = state->steps_len;
	}
}

/*
 * 构建一个对 'keyColIdx' 给出的属性号调用指定哈希函数的 ExprState。
 * 当 numCols > 1 时，各个哈希函数返回的哈希值会合并为单个哈希值。
 *
 * desc：待哈希列的元组描述符
 * ops：用于给定 TupleDesc 的 TupleTableSlotOps
 * hashfunctions：要调用的每个哈希函数的 FmgrInfo，numCols 个。
 * 它们直接用于返回的 ExprState 中，因此必须保持已分配状态。
 * collations：调用哈希函数时使用的排序规则。
 * numCols：hashfunctions、collations 和 keyColIdx 的数组长度。
 * parent：将对生成的 ExprState 进行求值的 PlanState 节点
 * init_value：通常为 0，但可设为其他值作为哈希种子。非零值会略慢一些，
 * 因此最好仅在经证实值得时使用。
 */
ExprState *
ExecBuildHash32FromAttrs(TupleDesc desc, const TupleTableSlotOps *ops,
						 FmgrInfo *hashfunctions, Oid *collations,
						 int numCols, AttrNumber *keyColIdx,
						 PlanState *parent, uint32 init_value)
{
	ExprState  *state = makeNode(ExprState);
	ExprEvalStep scratch = {0};
	NullableDatum *iresult = NULL;
	intptr_t	opcode;
	AttrNumber	last_attnum = 0;

	Assert(numCols >= 0);

	state->parent = parent;

	/*
	 * 创建一个在依次对各个列进行哈希之间存储中间哈希值的位置。仅当需要哈希
	 * 多于一列，或存在初始值加一列时才需要这样做。
	 */
	if ((int64) numCols + (init_value != 0) > 1)
		iresult = palloc_object(NullableDatum);

	/* 找出最大的 attnum，以便将元组拆解到该位置 */
	for (int i = 0; i < numCols; i++)
		last_attnum = Max(last_attnum, keyColIdx[i]);

	scratch.opcode = EEOP_INNER_FETCHSOME;
	scratch.d.fetch.last_var = last_attnum;
	scratch.d.fetch.fixed = false;
	scratch.d.fetch.kind = ops;
	scratch.d.fetch.known_desc = desc;
	if (ExecComputeSlotInfo(state, &scratch))
		ExprEvalPushStep(state, &scratch);

	if (init_value == 0)
	{
		/*
		 * 没有初始值，因此可以直接赋入第一个属性的哈希函数结果，无需考虑将该结果
		 * 与任何初始值合并。
		 */
		opcode = EEOP_HASHDATUM_FIRST;
	}
	else
	{
		/*
		 * 设置用于设定初始值的操作。通常我们将其存储在中间哈希值位置，但如果没有
		 * 要哈希的列，则将其存储在 ExprState 的 result 字段中。
		 */
		scratch.opcode = EEOP_HASHDATUM_SET_INITVAL;
		scratch.d.hashdatum_initvalue.init_value = UInt32GetDatum(init_value);
		scratch.resvalue = numCols > 0 ? &iresult->value : &state->resvalue;
		scratch.resnull = numCols > 0 ? &iresult->isnull : &state->resnull;

		ExprEvalPushStep(state, &scratch);

		/*
		 * 使用初始值时要使用 NEXT32 操作，因为 FIRST 操作会覆盖已存储的初始值。
		 */
		opcode = EEOP_HASHDATUM_NEXT32;
	}

	for (int i = 0; i < numCols; i++)
	{
		FmgrInfo   *finfo;
		FunctionCallInfo fcinfo;
		Oid			inputcollid = collations[i];
		AttrNumber	attnum = keyColIdx[i] - 1;

		finfo = &hashfunctions[i];
		fcinfo = palloc0(SizeForFunctionCallInfo(1));

		/* 同时初始化函数调用参数结构体 */
		InitFunctionCallInfoData(*fcinfo, finfo, 1, inputcollid, NULL, NULL);

		/*
		 * 获取该 attnum 的 inner Var，并将其存入哈希函数的第 1 个参数中。
		 */
		scratch.opcode = EEOP_INNER_VAR;
		scratch.resvalue = &fcinfo->args[0].value;
		scratch.resnull = &fcinfo->args[0].isnull;
		scratch.d.var.attnum = attnum;
		scratch.d.var.vartype = TupleDescAttr(desc, attnum)->atttypid;
		scratch.d.var.varreturningtype = VAR_RETURNING_DEFAULT;

		ExprEvalPushStep(state, &scratch);

		/* 调用哈希函数 */
		scratch.opcode = opcode;

		if (i == numCols - 1)
		{
			/*
			 * 对最后一列进行哈希的结果存储在 ExprState 中。
			 */
			scratch.resvalue = &state->resvalue;
			scratch.resnull = &state->resnull;
		}
		else
		{
			Assert(iresult != NULL);

			/* 中间值存储在中间结果中 */
			scratch.resvalue = &iresult->value;
			scratch.resnull = &iresult->isnull;
		}

		/*
		 * NEXT32 操作码需要查看中间结果。我们不妨对所有操作都设置该字段。
		 * FIRST 操作码不会查看它。
		 */
		scratch.d.hashdatum.iresult = iresult;

		scratch.d.hashdatum.finfo = finfo;
		scratch.d.hashdatum.fcinfo_data = fcinfo;
		scratch.d.hashdatum.fn_addr = finfo->fn_addr;
		scratch.d.hashdatum.jumpdone = -1;

		ExprEvalPushStep(state, &scratch);

		/* 后续的 attnum 必须与前一个合并 */
		opcode = EEOP_HASHDATUM_NEXT32;
	}

	scratch.resvalue = NULL;
	scratch.resnull = NULL;
	scratch.opcode = EEOP_DONE_RETURN;
	ExprEvalPushStep(state, &scratch);

	ExecReadyExpr(state);

	return state;
}

/*
 * 构建一个对给定的 'hash_exprs' 调用指定哈希函数的 ExprState。当存在
 * 多个表达式时，各个哈希函数返回的哈希值会合并为单个哈希值。
 *
 * 如果任何 hash_expr 产生 NULL 且相应的哈希操作符是严格的，则创建的
 * ExprState 将返回 NULL。（如果操作符不是严格的，我们将 NULL 值视为具有
 * 哈希值 0。哈希函数本身始终被视为严格的。）
 *
 * desc：待哈希表达式的元组描述符
 * ops：用于 TupleDesc 的 TupleTableSlotOps
 * hashfunc_oids：要调用的每个哈希函数的 Oid，每个 'hash_expr' 一个
 * collations：调用哈希函数时使用的排序规则
 * hash_exprs：要对其值进行哈希的表达式列表
 * opstrict：每个哈希函数对应比较操作符的严格性标志
 * parent：将对 'hash_exprs' 进行求值的 PlanState 节点
 * init_value：通常为 0，但可设为其他值作为哈希种子。使用非零值效率略低，
 * 但可能有用。
 */
ExprState *
ExecBuildHash32Expr(TupleDesc desc, const TupleTableSlotOps *ops,
					const Oid *hashfunc_oids, const List *collations,
					const List *hash_exprs, const bool *opstrict,
					PlanState *parent, uint32 init_value)
{
	ExprState  *state = makeNode(ExprState);
	ExprEvalStep scratch = {0};
	NullableDatum *iresult = NULL;
	List	   *adjust_jumps = NIL;
	ListCell   *lc;
	ListCell   *lc2;
	intptr_t	strict_opcode;
	intptr_t	opcode;
	int			num_exprs = list_length(hash_exprs);

	Assert(num_exprs == list_length(collations));

	state->parent = parent;

	/* 按需插入设置（setup）步骤。 */
	ExecCreateExprSetupSteps(state, (Node *) hash_exprs);

	/*
	 * 创建一个在依次对各个表达式进行哈希之间存储中间哈希值的位置。仅当需要
	 * 哈希多于一个表达式，或存在初始值加一个表达式时才需要这样做。
	 */
	if ((int64) num_exprs + (init_value != 0) > 1)
		iresult = palloc_object(NullableDatum);

	if (init_value == 0)
	{
		/*
		 * 没有初始值，因此可以直接赋入第一个 hash_expr 的哈希函数结果，无需考虑
		 * 将该结果与任何初始值合并。
		 */
		strict_opcode = EEOP_HASHDATUM_FIRST_STRICT;
		opcode = EEOP_HASHDATUM_FIRST;
	}
	else
	{
		/*
		 * 设置用于设定初始值的操作。通常我们将其存储在中间哈希值位置，但如果没有
		 * 要哈希的表达式，则将其存储在 ExprState 的 result 字段中。
		 */
		scratch.opcode = EEOP_HASHDATUM_SET_INITVAL;
		scratch.d.hashdatum_initvalue.init_value = UInt32GetDatum(init_value);
		scratch.resvalue = num_exprs > 0 ? &iresult->value : &state->resvalue;
		scratch.resnull = num_exprs > 0 ? &iresult->isnull : &state->resnull;

		ExprEvalPushStep(state, &scratch);

		/*
		 * 使用初始值时要使用 NEXT32/NEXT32_STRICT 操作，因为 FIRST/FIRST_STRICT
		 * 操作会覆盖已存储的初始值。
		 */
		strict_opcode = EEOP_HASHDATUM_NEXT32_STRICT;
		opcode = EEOP_HASHDATUM_NEXT32;
	}

	forboth(lc, hash_exprs, lc2, collations)
	{
		Expr	   *expr = (Expr *) lfirst(lc);
		FmgrInfo   *finfo;
		FunctionCallInfo fcinfo;
		int			i = foreach_current_index(lc);
		Oid			funcid;
		Oid			inputcollid = lfirst_oid(lc2);

		funcid = hashfunc_oids[i];

		/* 分配哈希函数查找数据。 */
		finfo = palloc0_object(FmgrInfo);
		fcinfo = palloc0(SizeForFunctionCallInfo(1));

		fmgr_info(funcid, finfo);

		/*
		 * 构建用于对哈希函数参数求值的步骤，并将结果值放入哈希函数的第 0 个参数中。
		 */
		ExecInitExprRec(expr,
						state,
						&fcinfo->args[0].value,
						&fcinfo->args[0].isnull);

		if (i == num_exprs - 1)
		{
			/* 对最后一个表达式进行哈希的结果存储在 state 中 */
			scratch.resvalue = &state->resvalue;
			scratch.resnull = &state->resnull;
		}
		else
		{
			Assert(iresult != NULL);

			/* 中间值存储在中间结果中 */
			scratch.resvalue = &iresult->value;
			scratch.resnull = &iresult->isnull;
		}

		/*
		 * NEXT32 操作码需要查看中间结果。我们不妨对所有操作都设置该字段。
		 * FIRST 操作码不会查看它。
		 */
		scratch.d.hashdatum.iresult = iresult;

		/* 同时初始化函数调用参数结构体 */
		InitFunctionCallInfoData(*fcinfo, finfo, 1, inputcollid, NULL, NULL);

		scratch.d.hashdatum.finfo = finfo;
		scratch.d.hashdatum.fcinfo_data = fcinfo;
		scratch.d.hashdatum.fn_addr = finfo->fn_addr;

		scratch.opcode = opstrict[i] ? strict_opcode : opcode;
		scratch.d.hashdatum.jumpdone = -1;

		ExprEvalPushStep(state, &scratch);
		adjust_jumps = lappend_int(adjust_jumps, state->steps_len - 1);

		/*
		 * 对于后续的键，我们必须将哈希值与之前的哈希值合并。
		 */
		strict_opcode = EEOP_HASHDATUM_NEXT32_STRICT;
		opcode = EEOP_HASHDATUM_NEXT32;
	}

	/* 调整跳转目标 */
	foreach(lc, adjust_jumps)
	{
		ExprEvalStep *as = &state->steps[lfirst_int(lc)];

		Assert(as->opcode == EEOP_HASHDATUM_FIRST ||
			   as->opcode == EEOP_HASHDATUM_FIRST_STRICT ||
			   as->opcode == EEOP_HASHDATUM_NEXT32 ||
			   as->opcode == EEOP_HASHDATUM_NEXT32_STRICT);
		Assert(as->d.hashdatum.jumpdone == -1);
		as->d.hashdatum.jumpdone = state->steps_len;
	}

	scratch.resvalue = NULL;
	scratch.resnull = NULL;
	scratch.opcode = EEOP_DONE_RETURN;
	ExprEvalPushStep(state, &scratch);

	ExecReadyExpr(state);

	return state;
}

/*
 * 构建可使用 ExecQual() 求值的等值表达式，当表达式上下文的 inner/outer
 * 元组满足 NOT DISTINCT 时返回 true。也就是说，两个 NULL 匹配，而一个
 * NULL 与一个非 NULL 不匹配。
 *
 * desc：待比较元组的元组描述符
 * numCols：要检查的属性数量
 * keyColIdx：属性列号数组
 * eqFunctions：要使用的等值函数的 OID 数组
 * parent：父执行器节点
 */
ExprState *
ExecBuildGroupingEqual(TupleDesc ldesc, TupleDesc rdesc,
					   const TupleTableSlotOps *lops, const TupleTableSlotOps *rops,
					   int numCols,
					   const AttrNumber *keyColIdx,
					   const Oid *eqfunctions,
					   const Oid *collations,
					   PlanState *parent)
{
	ExprState  *state = makeNode(ExprState);
	ExprEvalStep scratch = {0};
	int			maxatt = -1;
	List	   *adjust_jumps = NIL;
	ListCell   *lc;

	/*
	 * 当实际没有列需要比较时，结果始终为 true。参见 ExecQual() 中的特殊情况。
	 */
	if (numCols == 0)
		return NULL;

	state->expr = NULL;
	state->flags = EEO_FLAG_IS_QUAL;
	state->parent = parent;

	scratch.resvalue = &state->resvalue;
	scratch.resnull = &state->resnull;

	/* 计算所需的最大属性号 */
	for (int natt = 0; natt < numCols; natt++)
	{
		int			attno = keyColIdx[natt];

		if (attno > maxatt)
			maxatt = attno;
	}
	Assert(maxatt >= 0);

	/* 压入拆解步骤 */
	scratch.opcode = EEOP_INNER_FETCHSOME;
	scratch.d.fetch.last_var = maxatt;
	scratch.d.fetch.fixed = false;
	scratch.d.fetch.known_desc = ldesc;
	scratch.d.fetch.kind = lops;
	if (ExecComputeSlotInfo(state, &scratch))
		ExprEvalPushStep(state, &scratch);

	scratch.opcode = EEOP_OUTER_FETCHSOME;
	scratch.d.fetch.last_var = maxatt;
	scratch.d.fetch.fixed = false;
	scratch.d.fetch.known_desc = rdesc;
	scratch.d.fetch.kind = rops;
	if (ExecComputeSlotInfo(state, &scratch))
		ExprEvalPushStep(state, &scratch);

	/*
	 * 从最后一个字段（最低有效排序键）开始比较。如果处理的是已排序输入，
	 * 它最可能不同。
	 */
	for (int natt = numCols; --natt >= 0;)
	{
		int			attno = keyColIdx[natt];
		Form_pg_attribute latt = TupleDescAttr(ldesc, attno - 1);
		Form_pg_attribute ratt = TupleDescAttr(rdesc, attno - 1);
		Oid			foid = eqfunctions[natt];
		Oid			collid = collations[natt];
		FmgrInfo   *finfo;
		FunctionCallInfo fcinfo;
		AclResult	aclresult;

		/* 检查调用函数的权限 */
		aclresult = object_aclcheck(ProcedureRelationId, foid, GetUserId(), ACL_EXECUTE);
		if (aclresult != ACLCHECK_OK)
			aclcheck_error(aclresult, OBJECT_FUNCTION, get_func_name(foid));

		InvokeFunctionExecuteHook(foid);

		/* 设置主要的 fmgr 查找信息 */
		finfo = palloc0_object(FmgrInfo);
		fcinfo = palloc0(SizeForFunctionCallInfo(2));
		fmgr_info(foid, finfo);
		fmgr_info_set_expr(NULL, finfo);
		InitFunctionCallInfoData(*fcinfo, finfo, 2,
								 collid, NULL, NULL);

		/* 左参数 */
		scratch.opcode = EEOP_INNER_VAR;
		scratch.d.var.attnum = attno - 1;
		scratch.d.var.vartype = latt->atttypid;
		scratch.d.var.varreturningtype = VAR_RETURNING_DEFAULT;
		scratch.resvalue = &fcinfo->args[0].value;
		scratch.resnull = &fcinfo->args[0].isnull;
		ExprEvalPushStep(state, &scratch);

		/* 右参数 */
		scratch.opcode = EEOP_OUTER_VAR;
		scratch.d.var.attnum = attno - 1;
		scratch.d.var.vartype = ratt->atttypid;
		scratch.d.var.varreturningtype = VAR_RETURNING_DEFAULT;
		scratch.resvalue = &fcinfo->args[1].value;
		scratch.resnull = &fcinfo->args[1].isnull;
		ExprEvalPushStep(state, &scratch);

		/* 评估相异性（distinctness） */
		scratch.opcode = EEOP_NOT_DISTINCT;
		scratch.d.func.finfo = finfo;
		scratch.d.func.fcinfo_data = fcinfo;
		scratch.d.func.fn_addr = finfo->fn_addr;
		scratch.d.func.nargs = 2;
		scratch.resvalue = &state->resvalue;
		scratch.resnull = &state->resnull;
		ExprEvalPushStep(state, &scratch);

		/* 然后生成 EEOP_QUAL 以检测结果是否为 false（或 NULL） */
		scratch.opcode = EEOP_QUAL;
		scratch.d.qualexpr.jumpdone = -1;
		scratch.resvalue = &state->resvalue;
		scratch.resnull = &state->resnull;
		ExprEvalPushStep(state, &scratch);
		adjust_jumps = lappend_int(adjust_jumps,
								   state->steps_len - 1);
	}

	/* 调整跳转目标 */
	foreach(lc, adjust_jumps)
	{
		ExprEvalStep *as = &state->steps[lfirst_int(lc)];

		Assert(as->opcode == EEOP_QUAL);
		Assert(as->d.qualexpr.jumpdone == -1);
		as->d.qualexpr.jumpdone = state->steps_len;
	}

	scratch.resvalue = NULL;
	scratch.resnull = NULL;
	scratch.opcode = EEOP_DONE_RETURN;
	ExprEvalPushStep(state, &scratch);

	ExecReadyExpr(state);

	return state;
}

/*
 * 构建可使用 ExecQual() 求值的等值表达式，当表达式上下文的 inner/outer
 * 元组相等时返回 true。假设 inner/outer 槽中的 Datum 与 'eqfunctions'
 * 参数的顺序和数量相同。NULL 视为相等。
 *
 * desc：待比较元组的元组描述符
 * lops：inner 元组槽的槽操作
 * rops：outer 元组槽的槽操作
 * eqFunctions：要使用的等值函数的 OID 数组，必须与 'param_exprs' 列表
 * 长度相同。
 * collations：用于等值比较的排序规则 OID。必须与 'param_exprs' 列表长度
 * 相同。
 * parent：父执行器节点
 */
ExprState *
ExecBuildParamSetEqual(TupleDesc desc,
					   const TupleTableSlotOps *lops,
					   const TupleTableSlotOps *rops,
					   const Oid *eqfunctions,
					   const Oid *collations,
					   const List *param_exprs,
					   PlanState *parent)
{
	ExprState  *state = makeNode(ExprState);
	ExprEvalStep scratch = {0};
	int			maxatt = list_length(param_exprs);
	List	   *adjust_jumps = NIL;
	ListCell   *lc;

	state->expr = NULL;
	state->flags = EEO_FLAG_IS_QUAL;
	state->parent = parent;

	scratch.resvalue = &state->resvalue;
	scratch.resnull = &state->resnull;

	/* 压入拆解步骤 */
	scratch.opcode = EEOP_INNER_FETCHSOME;
	scratch.d.fetch.last_var = maxatt;
	scratch.d.fetch.fixed = false;
	scratch.d.fetch.known_desc = desc;
	scratch.d.fetch.kind = lops;
	if (ExecComputeSlotInfo(state, &scratch))
		ExprEvalPushStep(state, &scratch);

	scratch.opcode = EEOP_OUTER_FETCHSOME;
	scratch.d.fetch.last_var = maxatt;
	scratch.d.fetch.fixed = false;
	scratch.d.fetch.known_desc = desc;
	scratch.d.fetch.kind = rops;
	if (ExecComputeSlotInfo(state, &scratch))
		ExprEvalPushStep(state, &scratch);

	for (int attno = 0; attno < maxatt; attno++)
	{
		Form_pg_attribute att = TupleDescAttr(desc, attno);
		Oid			foid = eqfunctions[attno];
		Oid			collid = collations[attno];
		FmgrInfo   *finfo;
		FunctionCallInfo fcinfo;
		AclResult	aclresult;

		/* 检查调用函数的权限 */
		aclresult = object_aclcheck(ProcedureRelationId, foid, GetUserId(), ACL_EXECUTE);
		if (aclresult != ACLCHECK_OK)
			aclcheck_error(aclresult, OBJECT_FUNCTION, get_func_name(foid));

		InvokeFunctionExecuteHook(foid);

		/* 设置主要的 fmgr 查找信息 */
		finfo = palloc0_object(FmgrInfo);
		fcinfo = palloc0(SizeForFunctionCallInfo(2));
		fmgr_info(foid, finfo);
		fmgr_info_set_expr(NULL, finfo);
		InitFunctionCallInfoData(*fcinfo, finfo, 2,
								 collid, NULL, NULL);

		/* 左参数 */
		scratch.opcode = EEOP_INNER_VAR;
		scratch.d.var.attnum = attno;
		scratch.d.var.vartype = att->atttypid;
		scratch.d.var.varreturningtype = VAR_RETURNING_DEFAULT;
		scratch.resvalue = &fcinfo->args[0].value;
		scratch.resnull = &fcinfo->args[0].isnull;
		ExprEvalPushStep(state, &scratch);

		/* 右参数 */
		scratch.opcode = EEOP_OUTER_VAR;
		scratch.d.var.attnum = attno;
		scratch.d.var.vartype = att->atttypid;
		scratch.d.var.varreturningtype = VAR_RETURNING_DEFAULT;
		scratch.resvalue = &fcinfo->args[1].value;
		scratch.resnull = &fcinfo->args[1].isnull;
		ExprEvalPushStep(state, &scratch);

		/* 评估相异性（distinctness） */
		scratch.opcode = EEOP_NOT_DISTINCT;
		scratch.d.func.finfo = finfo;
		scratch.d.func.fcinfo_data = fcinfo;
		scratch.d.func.fn_addr = finfo->fn_addr;
		scratch.d.func.nargs = 2;
		scratch.resvalue = &state->resvalue;
		scratch.resnull = &state->resnull;
		ExprEvalPushStep(state, &scratch);

		/* 然后生成 EEOP_QUAL 以检测结果是否为 false（或 NULL） */
		scratch.opcode = EEOP_QUAL;
		scratch.d.qualexpr.jumpdone = -1;
		scratch.resvalue = &state->resvalue;
		scratch.resnull = &state->resnull;
		ExprEvalPushStep(state, &scratch);
		adjust_jumps = lappend_int(adjust_jumps,
								   state->steps_len - 1);
	}

	/* 调整跳转目标 */
	foreach(lc, adjust_jumps)
	{
		ExprEvalStep *as = &state->steps[lfirst_int(lc)];

		Assert(as->opcode == EEOP_QUAL);
		Assert(as->d.qualexpr.jumpdone == -1);
		as->d.qualexpr.jumpdone = state->steps_len;
	}

	scratch.resvalue = NULL;
	scratch.resnull = NULL;
	scratch.opcode = EEOP_DONE_RETURN;
	ExprEvalPushStep(state, &scratch);

	ExecReadyExpr(state);

	return state;
}

/*
 * 压入用于对 JsonExpr 及其各种附属表达式求值的步骤。
 */
static void
ExecInitJsonExpr(JsonExpr *jsexpr, ExprState *state,
				 Datum *resv, bool *resnull,
				 ExprEvalStep *scratch)
{
	JsonExprState *jsestate = palloc0_object(JsonExprState);
	ListCell   *argexprlc;
	ListCell   *argnamelc;
	List	   *jumps_return_null = NIL;
	List	   *jumps_to_end = NIL;
	ListCell   *lc;
	ErrorSaveContext *escontext;
	bool		returning_domain =
		get_typtype(jsexpr->returning->typid) == TYPTYPE_DOMAIN;

	Assert(jsexpr->on_error != NULL);

	jsestate->jsexpr = jsexpr;

	/*
	 * 对 formatted_expr 求值，将结果存入 jsestate->formatted_expr。
	 */
	ExecInitExprRec((Expr *) jsexpr->formatted_expr, state,
					&jsestate->formatted_expr.value,
					&jsestate->formatted_expr.isnull);

	/* 如果 formatted_expr 求值为 NULL，则 JUMP 到返回 NULL */
	jumps_return_null = lappend_int(jumps_return_null, state->steps_len);
	scratch->opcode = EEOP_JUMP_IF_NULL;
	scratch->resnull = &jsestate->formatted_expr.isnull;
	scratch->d.jump.jumpdone = -1;	/* 在下方设置 */
	ExprEvalPushStep(state, scratch);

	/*
	 * 对 pathspec 表达式求值，将结果存入 jsestate->pathspec。
	 */
	ExecInitExprRec((Expr *) jsexpr->path_spec, state,
					&jsestate->pathspec.value,
					&jsestate->pathspec.isnull);

	/* 如果 path_spec 求值为 NULL，则 JUMP 到返回 NULL */
	jumps_return_null = lappend_int(jumps_return_null, state->steps_len);
	scratch->opcode = EEOP_JUMP_IF_NULL;
	scratch->resnull = &jsestate->pathspec.isnull;
	scratch->d.jump.jumpdone = -1;	/* 在下方设置 */
	ExprEvalPushStep(state, scratch);

	/* 计算 PASSING 参数的步骤。 */
	jsestate->args = NIL;
	forboth(argexprlc, jsexpr->passing_values,
			argnamelc, jsexpr->passing_names)
	{
		Expr	   *argexpr = (Expr *) lfirst(argexprlc);
		String	   *argname = lfirst_node(String, argnamelc);
		JsonPathVariable *var = palloc_object(JsonPathVariable);

		var->name = argname->sval;
		var->namelen = strlen(var->name);
		var->typid = exprType((Node *) argexpr);
		var->typmod = exprTypmod((Node *) argexpr);

		ExecInitExprRec(argexpr, state, &var->value, &var->isnull);

		jsestate->args = lappend(jsestate->args, var);
	}

	/* jsonpath 求值步骤；参见 ExecEvalJsonExprPath()。 */
	scratch->opcode = EEOP_JSONEXPR_PATH;
	scratch->resvalue = resv;
	scratch->resnull = resnull;
	scratch->d.jsonexpr.jsestate = jsestate;
	ExprEvalPushStep(state, scratch);

	/*
	 * 当 formatted_expr 或 pathspec 为 NULL 时，跳转跳过 EEOP_JSONEXPR_PATH
	 * 步骤后返回 NULL 的步骤。调整上面添加的 JUMP 的跳转目标地址。
	 */
	foreach(lc, jumps_return_null)
	{
		ExprEvalStep *as = &state->steps[lfirst_int(lc)];

		as->d.jump.jumpdone = state->steps_len;
	}
	scratch->opcode = EEOP_CONST;
	scratch->resvalue = resv;
	scratch->resnull = resnull;
	scratch->d.constval.value = (Datum) 0;
	scratch->d.constval.isnull = true;
	ExprEvalPushStep(state, scratch);

	escontext = jsexpr->on_error->btype != JSON_BEHAVIOR_ERROR ?
		&jsestate->escontext : NULL;

	/*
	 * 为了软处理类型强制转换错误，在初始化强制转换表达式时以及在
	 * EEOP_JSONEXPR_COERCION 步骤中使用以下 ErrorSaveContext 传递给
	 * ExecInitExprRec()。
	 */
	jsestate->escontext.type = T_ErrorSaveContext;

	/*
	 * 对 EEOP_JSONEXPR_PATH 计算的结果值或如上所述因 NULL 输入而返回的 NULL
	 * 进行类型强制转换的步骤。
	 */
	jsestate->jump_eval_coercion = -1;
	if (jsexpr->use_json_coercion)
	{
		jsestate->jump_eval_coercion = state->steps_len;

		ExecInitJsonCoercion(state, jsexpr->returning, escontext,
							 jsexpr->omit_quotes,
							 jsexpr->op == JSON_EXISTS_OP,
							 resv, resnull);
	}
	else if (jsexpr->use_io_coercion)
	{
		/*
		 * 此处只需初始化目标类型输入函数的 FunctionCallInfo，它由
		 * ExecEvalJsonExprPath() 本身调用，因此无需额外步骤。
		 */
		Oid			typinput;
		Oid			typioparam;
		FmgrInfo   *finfo;
		FunctionCallInfo fcinfo;

		getTypeInputInfo(jsexpr->returning->typid, &typinput, &typioparam);
		finfo = palloc0_object(FmgrInfo);
		fcinfo = palloc0(SizeForFunctionCallInfo(3));
		fmgr_info(typinput, finfo);
		fmgr_info_set_expr((Node *) jsexpr->returning, finfo);
		InitFunctionCallInfoData(*fcinfo, finfo, 3, InvalidOid, NULL, NULL);

		/*
		 * 我们可以预加载输入函数的第二个和第三个参数，因为它们是常量。
		 */
		fcinfo->args[1].value = ObjectIdGetDatum(typioparam);
		fcinfo->args[1].isnull = false;
		fcinfo->args[2].value = Int32GetDatum(jsexpr->returning->typmod);
		fcinfo->args[2].isnull = false;
		fcinfo->context = (Node *) escontext;

		jsestate->input_fcinfo = fcinfo;
	}

	/*
	 * 如有需要，添加一个特殊步骤来检查强制转换求值是否遇到错误，但因 ON ERROR
	 * 行为不是 ERROR 而未抛出。若确实发生错误，它会设置 jsestate->error。
	 */
	if (jsestate->jump_eval_coercion >= 0 && escontext != NULL)
	{
		scratch->opcode = EEOP_JSONEXPR_COERCION_FINISH;
		scratch->d.jsonexpr.jsestate = jsestate;
		ExprEvalPushStep(state, scratch);
	}

	jsestate->jump_empty = jsestate->jump_error = -1;

	/*
	 * 用于检查 jsestate->error 并在存在 ON ERROR 表达式时返回该表达式的步骤。
	 * 这同时处理在 EEOP_JSONEXPR_PATH 中的 jsonpath 求值期间以及后续强制转换
	 * 求值期间发生的错误。
	 *
	 * 除非 RETURNING 域类型（此时必须检查约束），否则通过避免为值为 NULL
	 * 的 ON ERROR 表达式生成额外步骤来加速常见情况。ExecEvalJsonExprPath()
	 * 出错时已经返回 NULL，因此典型场景中无需额外步骤。注意，JSON_VALUE()
	 * 和 JSON_QUERY() 的默认 ON ERROR 行为是返回 NULL。
	 */
	if (jsexpr->on_error->btype != JSON_BEHAVIOR_ERROR &&
		(!(IsA(jsexpr->on_error->expr, Const) &&
		   ((Const *) jsexpr->on_error->expr)->constisnull) ||
		 returning_domain))
	{
		ErrorSaveContext *saved_escontext;

		jsestate->jump_error = state->steps_len;

		/* 如果为 false 则 JUMP 到末尾，即跳过 ON ERROR 表达式。 */
		jumps_to_end = lappend_int(jumps_to_end, state->steps_len);
		scratch->opcode = EEOP_JUMP_IF_NOT_TRUE;
		scratch->resvalue = &jsestate->error.value;
		scratch->resnull = &jsestate->error.isnull;
		scratch->d.jump.jumpdone = -1;	/* 在下方设置 */
		ExprEvalPushStep(state, scratch);

		/*
		 * 对 ON ERROR 表达式求值的步骤；软处理错误，以便在稍后添加的
		 * COERCION_FINISH 步骤中重新抛出。
		 */
		saved_escontext = state->escontext;
		state->escontext = escontext;
		ExecInitExprRec((Expr *) jsexpr->on_error->expr,
						state, resv, resnull);
		state->escontext = saved_escontext;

		/* 如有需要，对 ON ERROR 表达式进行类型强制转换的步骤 */
		if (jsexpr->on_error->coerce)
			ExecInitJsonCoercion(state, jsexpr->returning, escontext,
								 jsexpr->omit_quotes, false,
								 resv, resnull);

		/*
		 * 添加 COERCION_FINISH 步骤，以检查强制转换期间可能发生的错误并重新抛出。
		 */
		if (jsexpr->on_error->coerce ||
			IsA(jsexpr->on_error->expr, CoerceViaIO) ||
			IsA(jsexpr->on_error->expr, CoerceToDomain))
		{
			scratch->opcode = EEOP_JSONEXPR_COERCION_FINISH;
			scratch->resvalue = resv;
			scratch->resnull = resnull;
			scratch->d.jsonexpr.jsestate = jsestate;
			ExprEvalPushStep(state, scratch);
		}

		/* JUMP 到末尾，以跳过下面添加的 ON EMPTY 步骤。 */
		jumps_to_end = lappend_int(jumps_to_end, state->steps_len);
		scratch->opcode = EEOP_JUMP;
		scratch->d.jump.jumpdone = -1;
		ExprEvalPushStep(state, scratch);
	}

	/*
	 * 检查 jsestate->empty 并在存在 ON EMPTY 表达式时返回该表达式的步骤。
	 *
	 * 关于值为 NULL 的表达式的优化细节，参见上面的注释。
	 */
	if (jsexpr->on_empty != NULL &&
		jsexpr->on_empty->btype != JSON_BEHAVIOR_ERROR &&
		(!(IsA(jsexpr->on_empty->expr, Const) &&
		   ((Const *) jsexpr->on_empty->expr)->constisnull) ||
		 returning_domain))
	{
		ErrorSaveContext *saved_escontext;

		jsestate->jump_empty = state->steps_len;

		/* 如果为 false 则 JUMP 到末尾，即跳过 ON EMPTY 表达式。 */
		jumps_to_end = lappend_int(jumps_to_end, state->steps_len);
		scratch->opcode = EEOP_JUMP_IF_NOT_TRUE;
		scratch->resvalue = &jsestate->empty.value;
		scratch->resnull = &jsestate->empty.isnull;
		scratch->d.jump.jumpdone = -1;	/* 在下方设置 */
		ExprEvalPushStep(state, scratch);

		/*
		 * 对 ON EMPTY 表达式求值的步骤；软处理错误，以便在稍后添加的
		 * COERCION_FINISH 步骤中重新抛出。
		 */
		saved_escontext = state->escontext;
		state->escontext = escontext;
		ExecInitExprRec((Expr *) jsexpr->on_empty->expr,
						state, resv, resnull);
		state->escontext = saved_escontext;

		/* 如有需要，对 ON EMPTY 表达式进行类型强制转换的步骤 */
		if (jsexpr->on_empty->coerce)
			ExecInitJsonCoercion(state, jsexpr->returning, escontext,
								 jsexpr->omit_quotes, false,
								 resv, resnull);

		/*
		 * 添加 COERCION_FINISH 步骤，以检查强制转换期间可能发生的错误并重新抛出。
		 */
		if (jsexpr->on_empty->coerce ||
			IsA(jsexpr->on_empty->expr, CoerceViaIO) ||
			IsA(jsexpr->on_empty->expr, CoerceToDomain))
		{

			scratch->opcode = EEOP_JSONEXPR_COERCION_FINISH;
			scratch->resvalue = resv;
			scratch->resnull = resnull;
			scratch->d.jsonexpr.jsestate = jsestate;
			ExprEvalPushStep(state, scratch);
		}
	}

	foreach(lc, jumps_to_end)
	{
		ExprEvalStep *as = &state->steps[lfirst_int(lc)];

		as->d.jump.jumpdone = state->steps_len;
	}

	jsestate->jump_end = state->steps_len;
}

/*
 * 初始化 EEOP_JSONEXPR_COERCION 步骤，以将 resv 中给出的值强制转换为给定
 * 的 RETURNING 类型。
 */
static void
ExecInitJsonCoercion(ExprState *state, JsonReturning *returning,
					 ErrorSaveContext *escontext, bool omit_quotes,
					 bool exists_coerce,
					 Datum *resv, bool *resnull)
{
	ExprEvalStep scratch = {0};

	/* 用于 json_populate_type() */
	scratch.opcode = EEOP_JSONEXPR_COERCION;
	scratch.resvalue = resv;
	scratch.resnull = resnull;
	scratch.d.jsonexpr_coercion.targettype = returning->typid;
	scratch.d.jsonexpr_coercion.targettypmod = returning->typmod;
	scratch.d.jsonexpr_coercion.json_coercion_cache = NULL;
	scratch.d.jsonexpr_coercion.escontext = escontext;
	scratch.d.jsonexpr_coercion.omit_quotes = omit_quotes;
	scratch.d.jsonexpr_coercion.exists_coerce = exists_coerce;
	scratch.d.jsonexpr_coercion.exists_cast_to_int = exists_coerce &&
		getBaseType(returning->typid) == INT4OID;
	scratch.d.jsonexpr_coercion.exists_check_domain = exists_coerce &&
		DomainHasConstraints(returning->typid, NULL);
	ExprEvalPushStep(state, &scratch);
}
