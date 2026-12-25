/*-------------------------------------------------------------------------
 *
 * nodeMergejoin.c
 * 	  支持归并连接的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeMergejoin.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecMergeJoin			对外部和内部关系执行归并连接。
 * 		ExecInitMergeJoin		创建并初始化运行时状态
 * 		ExecEndMergeJoin		清理节点。
 *
 * 说明
 *
 * 		归并连接是通过连接满足形如 ((= outerKey innerKey) ...) 的连接子句的
 * 		内部元组和外部元组来完成的。连接子句列表由查询规划器提供，
 * 		可能包含多个 (= outerKey innerKey) 子句（用于复合排序键）。
 *
 * 		然而，查询执行器需要知道外部元组是"大于"还是"小于"内部元组，
 * 		以便能够"同步"这两个关系。例如，考虑以下关系：
 *
 * 				outer: (0 ^1 1 2 5 5 5 6 6 7)	当前元组：1
 * 				inner: (1 ^3 5 5 5 5 6)			当前元组：3
 *
 * 		为了继续归并连接，执行器需要扫描内部和外部关系直到匹配的元组 5。
 * 		它需要知道当前内部元组 3 "大于"外部元组 1，因此应该先扫描外部关系
 * 		以寻找匹配元组，依此类推。
 *
 * 		因此，我们并不直接执行归并连接子句，而是分别求值左、右两端的键表达式，
 * 		然后逐列进行比较（参见 MJCompare）。规划器为我们提供了关于输入排序
 * 		顺序的足够信息，使我们能够确定如何进行比较。我们可以使用合适的
 * 		B-树比较函数，因为 Postgres 中唯一的顺序概念由 B-树操作符族指定。
 *
 *
 * 		考虑上述关系，假设执行器刚刚将第一个外部 "5" 与最后一个内部 "5"
 * 		连接起来。下一步自然是将第二个外部 "5" 与所有内部 "5" 连接起来。
 * 		这需要将内部"游标"重新定位到指向第一个内部 "5"。这是通过"标记"
 * 		第一个内部 5 实现的，以便在与第二个外部 5 连接之前将"游标"恢复到
 * 		该位置。访问方法接口提供了用于标记和恢复元组位置的例程。
 *
 *
 * 		归并连接算法的基本操作如下：
 *
 * 		Join {
 * 			get initial outer and inner tuples				INITIALIZE（获取初始外部和内部元组）
 * 			do forever {
 * 				while (outer != inner) {					SKIP_TEST
 * 					if (outer < inner)
 * 						advance outer						SKIPOUTER_ADVANCE（推进外部）
 * 					else
 * 						advance inner						SKIPINNER_ADVANCE（推进内部）
 * 				}
 * 				mark inner position							SKIP_TEST（标记内部位置）
 * 				do forever {
 * 					while (outer == inner) {
 * 						join tuples							JOINTUPLES（连接元组）
 * 						advance inner position				NEXTINNER（推进内部位置）
 * 					}
 * 					advance outer position					NEXTOUTER（推进外部位置）
 * 					if (outer == mark)						TESTOUTER
 * 						restore inner position to mark		TESTOUTER（将内部位置恢复到标记处）
 * 					else
 * 						break	// 返回外层循环顶部
 * 				}
 * 			}
 * 		}
 *
 * 		归并连接操作以状态机的方式编码。在每个状态下，我们执行某些操作，
 * 		然后转入另一个状态。该状态存储在节点的执行状态信息中，并在多次
 * 		ExecMergeJoin 调用之间保留。 -cim 10/31/89
 */
#include "postgres.h"

#include "access/nbtree.h"
#include "executor/execdebug.h"
#include "executor/instrument.h"
#include "executor/nodeMergejoin.h"
#include "miscadmin.h"
#include "utils/lsyscache.h"
#include "utils/sortsupport.h"


/*
 * ExecMergeJoin 状态机的各个状态
 */
#define EXEC_MJ_INITIALIZE_OUTER		1
#define EXEC_MJ_INITIALIZE_INNER		2
#define EXEC_MJ_JOINTUPLES				3
#define EXEC_MJ_NEXTOUTER				4
#define EXEC_MJ_TESTOUTER				5
#define EXEC_MJ_NEXTINNER				6
#define EXEC_MJ_SKIP_TEST				7
#define EXEC_MJ_SKIPOUTER_ADVANCE		8
#define EXEC_MJ_SKIPINNER_ADVANCE		9
#define EXEC_MJ_ENDOUTER				10
#define EXEC_MJ_ENDINNER				11

/*
 * 每个归并连接子句的运行时数据
 */
typedef struct MergeJoinClauseData
{
	/* 可执行的表达式树 */
	ExprState  *lexpr;			/* 左手侧（外部）输入表达式 */
	ExprState  *rexpr;			/* 右手侧（内部）输入表达式 */

	/*
	 * 如果我们有当前的左或右输入元组，表达式的值会加载到以下字段中：
	 */
	Datum		ldatum;			/* 当前左手侧值 */
	Datum		rdatum;			/* 当前右手侧值 */
	bool		lisnull;		/* 以及它们的 isnull 标志 */
	bool		risnull;

	/*
	 * 比较左、右值所需的全部信息都存储在此处。
	 */
	SortSupportData ssup;
}			MergeJoinClauseData;

/* MJEvalOuterValues 和 MJEvalInnerValues 的结果类型 */
typedef enum
{
	MJEVAL_MATCHABLE,			/* 正常的、可能可匹配的元组 */
	MJEVAL_NONMATCHABLE,		/* 因包含 NULL 而无法连接的元组 */
	MJEVAL_ENDOFJOIN,			/* 输入结束（物理结束或有效结束） */
} MJEvalResult;


#define MarkInnerTuple(innerTupleSlot, mergestate) \
	ExecCopySlot((mergestate)->mj_MarkedTupleSlot, (innerTupleSlot))


/*
 * MJExamineQuals
 *
 * 本函数解构可归并连接表达式的列表；该列表由规划器以 "leftexpr = rightexpr"
 * 形式、按与输入排序列相匹配的顺序传给我们。我们构建一个 MergeJoinClause
 * 结构体数组，其中包含运行时所需的信息。每个结构体本质上告诉我们如何比较
 * 原始子句中的两个表达式。
 *
 * 除了表达式本身，规划器还传入了用于标识每个归并键预期排序顺序的 B-树
 * 操作符族 OID、排序规则 OID、B-树策略号（BTLessStrategyNumber 或
 * BTGreaterStrategyNumber）以及 nulls-first 标志。可归并连接操作符是该
 * 操作符族中的等值操作符，且两个输入保证按操作符族和排序规则分别以升序或
 * 降序排列，并将 NULL 置于范围的指定一端。这使我们能够从操作符族中获取
 * 所需的比较函数。
 */
static MergeJoinClause
MJExamineQuals(List *mergeclauses,
			   Oid *mergefamilies,
			   Oid *mergecollations,
			   bool *mergereversals,
			   bool *mergenullsfirst,
			   PlanState *parent)
{
	MergeJoinClause clauses;
	int			nClauses = list_length(mergeclauses);
	int			iClause;
	ListCell   *cl;

	clauses = (MergeJoinClause) palloc0(nClauses * sizeof(MergeJoinClauseData));

	iClause = 0;
	foreach(cl, mergeclauses)
	{
		OpExpr	   *qual = (OpExpr *) lfirst(cl);
		MergeJoinClause clause = &clauses[iClause];
		Oid			opfamily = mergefamilies[iClause];
		Oid			collation = mergecollations[iClause];
		bool		reversed = mergereversals[iClause];
		bool		nulls_first = mergenullsfirst[iClause];
		int			op_strategy;
		Oid			op_lefttype;
		Oid			op_righttype;
		Oid			sortfunc;

		if (!IsA(qual, OpExpr))
			elog(ERROR, "mergejoin clause is not an OpExpr");

		/*
		 * 准备用于执行的输入表达式。
		 */
		clause->lexpr = ExecInitExpr((Expr *) linitial(qual->args), parent);
		clause->rexpr = ExecInitExpr((Expr *) lsecond(qual->args), parent);

		/* 设置排序支持（sort support）数据 */
		clause->ssup.ssup_cxt = CurrentMemoryContext;
		clause->ssup.ssup_collation = collation;
		clause->ssup.ssup_reverse = reversed;
		clause->ssup.ssup_nulls_first = nulls_first;

		/* 提取该操作符声明的左/右数据类型 */
		get_op_opfamily_properties(qual->opno, opfamily, false,
								   &op_strategy,
								   &op_lefttype,
								   &op_righttype);
		if (IndexAmTranslateStrategy(op_strategy, get_opfamily_method(opfamily), opfamily, true) != COMPARE_EQ) /* 不应发生 */
			elog(ERROR, "cannot merge using non-equality operator %u",
				 qual->opno);

		/*
		 * sortsupport 例程必须知道原则上是否适用缩写优化。对于归并连接，
		 * 缩写优化永远不适用，因为没有方便的机会转换为替代表示。
		 */
		clause->ssup.abbreviate = false;

		/* 并获取匹配的排序支持函数或比较函数 */
		Assert(clause->ssup.comparator == NULL);
		sortfunc = get_opfamily_proc(opfamily,
									 op_lefttype,
									 op_righttype,
									 BTSORTSUPPORT_PROC);
		if (OidIsValid(sortfunc))
		{
			/* 排序支持函数可以提供比较器 */
			OidFunctionCall1(sortfunc, PointerGetDatum(&clause->ssup));
		}
		if (clause->ssup.comparator == NULL)
		{
			/* 排序支持函数不可用，改用比较函数 */
			sortfunc = get_opfamily_proc(opfamily,
										 op_lefttype,
										 op_righttype,
										 BTORDER_PROC);
			if (!OidIsValid(sortfunc))	/* 不应发生 */
				elog(ERROR, "missing support function %d(%u,%u) in opfamily %u",
					 BTORDER_PROC, op_lefttype, op_righttype, opfamily);
			/* 我们将使用垫片（shim）来调用旧式 B-树比较器 */
			PrepareSortSupportComparisonShim(sortfunc, &clause->ssup);
		}

		iClause++;
	}

	return clauses;
}

/*
 * MJEvalOuterValues
 *
 * 计算当前外部元组的归并连接表达式的值。我们还会检测当前外部元组是否不可能
 * 匹配任何元组 --- 如果它产生 NULL 输入，情况便是如此，因为我们假设归并连接
 * 操作符是严格（strict）的。如果 NULL 出现在第一个连接列，且该列按 NULLS LAST
 * 排序，那么我们还可以进一步断定后续元组也不可能匹配任何元组，因为它们在
 * 第一列必然都为 NULL。不过，只有当我们不处于 FillOuter 模式时，这种情况才
 * 有意义，否则无论如何我们都必须访问所有元组。
 *
 * 为方便调用方，我们也让此例程负责检测输入结束（空的外部元组），并在看到
 * 时返回 MJEVAL_ENDOFJOIN。这使得同一套代码既可用于真正的输入结束，也可用
 * 于由第一列 NULL 代表的有效输入结束。
 *
 * 我们在 OuterEContext 中求值这些值，每次移动到新元组时都可以重置该上下文。
 */
static MJEvalResult
MJEvalOuterValues(MergeJoinState *mergestate)
{
	ExprContext *econtext = mergestate->mj_OuterEContext;
	MJEvalResult result = MJEVAL_MATCHABLE;
	int			i;
	MemoryContext oldContext;

	/* 检查外部子计划是否结束 */
	if (TupIsNull(mergestate->mj_OuterTupleSlot))
		return MJEVAL_ENDOFJOIN;

	ResetExprContext(econtext);

	oldContext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	econtext->ecxt_outertuple = mergestate->mj_OuterTupleSlot;

	for (i = 0; i < mergestate->mj_NumClauses; i++)
	{
		MergeJoinClause clause = &mergestate->mj_Clauses[i];

		clause->ldatum = ExecEvalExpr(clause->lexpr, econtext,
									  &clause->lisnull);
		if (clause->lisnull)
		{
			/* 不可能匹配；是否可以提前结束连接？ */
			if (i == 0 && !clause->ssup.ssup_nulls_first &&
				!mergestate->mj_FillOuter)
				result = MJEVAL_ENDOFJOIN;
			else if (result == MJEVAL_MATCHABLE)
				result = MJEVAL_NONMATCHABLE;
		}
	}

	MemoryContextSwitchTo(oldContext);

	return result;
}

/*
 * MJEvalInnerValues
 *
 * 与上面类似，但针对内部元组。这里，我们必须准备好从真正的当前内部元组
 * 或已标记的内部元组加载数据，因此调用方必须告诉我们从哪个槽加载。
 */
static MJEvalResult
MJEvalInnerValues(MergeJoinState *mergestate, TupleTableSlot *innerslot)
{
	ExprContext *econtext = mergestate->mj_InnerEContext;
	MJEvalResult result = MJEVAL_MATCHABLE;
	int			i;
	MemoryContext oldContext;

	/* 检查内部子计划是否结束 */
	if (TupIsNull(innerslot))
		return MJEVAL_ENDOFJOIN;

	ResetExprContext(econtext);

	oldContext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	econtext->ecxt_innertuple = innerslot;

	for (i = 0; i < mergestate->mj_NumClauses; i++)
	{
		MergeJoinClause clause = &mergestate->mj_Clauses[i];

		clause->rdatum = ExecEvalExpr(clause->rexpr, econtext,
									  &clause->risnull);
		if (clause->risnull)
		{
			/* 不可能匹配；是否可以提前结束连接？ */
			if (i == 0 && !clause->ssup.ssup_nulls_first &&
				!mergestate->mj_FillInner)
				result = MJEVAL_ENDOFJOIN;
			else if (result == MJEVAL_MATCHABLE)
				result = MJEVAL_NONMATCHABLE;
		}
	}

	MemoryContextSwitchTo(oldContext);

	return result;
}

/*
 * MJCompare
 *
 * 比较当前两个输入元组的可归并连接值：如果它们相等（即所有归并连接等式
 * 都成立）则返回 0，如果 outer > inner 则返回 >0，如果 outer < inner 则返回 <0。
 *
 * 必须已分别为当前外部元组和内部元组调用过 MJEvalOuterValues 和
 * MJEvalInnerValues。
 */
static int
MJCompare(MergeJoinState *mergestate)
{
	int			result = 0;
	bool		nulleqnull = false;
	ExprContext *econtext = mergestate->js.ps.ps_ExprContext;
	int			i;
	MemoryContext oldContext;

	/*
	 * 在短期内存上下文中调用比较函数，以防它们泄漏内存。
	 */
	ResetExprContext(econtext);

	oldContext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	for (i = 0; i < mergestate->mj_NumClauses; i++)
	{
		MergeJoinClause clause = &mergestate->mj_Clauses[i];

		/*
		 * 针对 NULL 对 NULL 的特殊情况处理，否则使用标准比较。
		 */
		if (clause->lisnull && clause->risnull)
		{
			nulleqnull = true;	/* NULL "=" NULL（视为相等继续比较后续列） */
			continue;
		}

		result = ApplySortComparator(clause->ldatum, clause->lisnull,
									 clause->rdatum, clause->risnull,
									 &clause->ssup);

		if (result != 0)
			break;
	}

	/*
	 * 如果出现任何 NULL 对 NULL 的输入，我们不希望报告两个元组相等。
	 * 相反，如果 result 仍为 0，则将其改为 +1。这将导致推进连接的内部一侧。
	 *
	 * 同样，如果存在常量为 false 的 joinqual，也不要报告相等。我们必须将其
	 * 作为 mergequals 的一部分来检查，否则重新扫描逻辑会出错。
	 */
	if (result == 0 &&
		(nulleqnull || mergestate->mj_ConstFalseJoin))
		result = 1;

	MemoryContextSwitchTo(oldContext);

	return result;
}


/*
 * 生成一个伪连接元组，其中内部元组用 NULL 填充，并在其通过非连接限定条件
 * （non-join quals）时将其返回。
 */
static TupleTableSlot *
MJFillOuter(MergeJoinState *node)
{
	ExprContext *econtext = node->js.ps.ps_ExprContext;
	ExprState  *otherqual = node->js.ps.qual;

	ResetExprContext(econtext);

	econtext->ecxt_outertuple = node->mj_OuterTupleSlot;
	econtext->ecxt_innertuple = node->mj_NullInnerTupleSlot;

	if (ExecQual(otherqual, econtext))
	{
		/*
		 * 限定条件检查成功。现在形成所需的投影元组并返回包含它的槽。
		 */
		MJ_printf("ExecMergeJoin: returning outer fill tuple\n");

		return ExecProject(node->js.ps.ps_ProjInfo);
	}
	else
		InstrCountFiltered2(node, 1);

	return NULL;
}

/*
 * 生成一个伪连接元组，其中外部元组用 NULL 填充，并在其通过非连接限定条件
 * （non-join quals）时将其返回。
 */
static TupleTableSlot *
MJFillInner(MergeJoinState *node)
{
	ExprContext *econtext = node->js.ps.ps_ExprContext;
	ExprState  *otherqual = node->js.ps.qual;

	ResetExprContext(econtext);

	econtext->ecxt_outertuple = node->mj_NullOuterTupleSlot;
	econtext->ecxt_innertuple = node->mj_InnerTupleSlot;

	if (ExecQual(otherqual, econtext))
	{
		/*
		 * 限定条件检查成功。现在形成所需的投影元组并返回包含它的槽。
		 */
		MJ_printf("ExecMergeJoin: returning inner fill tuple\n");

		return ExecProject(node->js.ps.ps_ProjInfo);
	}
	else
		InstrCountFiltered2(node, 1);

	return NULL;
}


/*
 * 检查某个限定条件是否为常量 true 或常量 false。
 * 如果它为常量 false（或 NULL），则将 *is_const_false 设为 true。
 *
 * 常量 true 通常由 NIL 列表表示，但我们也允许实际的 bool Const。
 * 我们预期规划器已经丢弃了与常量 false 做 AND 运算的任何非常量项。
 */
static bool
check_constant_qual(List *qual, bool *is_const_false)
{
	ListCell   *lc;

	foreach(lc, qual)
	{
		Const	   *con = (Const *) lfirst(lc);

		if (!con || !IsA(con, Const))
			return false;
		if (con->constisnull || !DatumGetBool(con->constvalue))
			*is_const_false = true;
	}
	return true;
}


/* ----------------------------------------------------------------
 * 		ExecMergeTupleDump
 *
 * 		当定义了 EXEC_MERGEJOINDEBUG 时，此函数通过 MJ_dump() 宏调用
 * ----------------------------------------------------------------
 */
#ifdef EXEC_MERGEJOINDEBUG

static void
ExecMergeTupleDumpOuter(MergeJoinState *mergestate)
{
	TupleTableSlot *outerSlot = mergestate->mj_OuterTupleSlot;

	printf("==== outer tuple ====\n");
	if (TupIsNull(outerSlot))
		printf("(nil)\n");
	else
		MJ_debugtup(outerSlot);
}

static void
ExecMergeTupleDumpInner(MergeJoinState *mergestate)
{
	TupleTableSlot *innerSlot = mergestate->mj_InnerTupleSlot;

	printf("==== inner tuple ====\n");
	if (TupIsNull(innerSlot))
		printf("(nil)\n");
	else
		MJ_debugtup(innerSlot);
}

static void
ExecMergeTupleDumpMarked(MergeJoinState *mergestate)
{
	TupleTableSlot *markedSlot = mergestate->mj_MarkedTupleSlot;

	printf("==== marked tuple ====\n");
	if (TupIsNull(markedSlot))
		printf("(nil)\n");
	else
		MJ_debugtup(markedSlot);
}

static void
ExecMergeTupleDump(MergeJoinState *mergestate)
{
	printf("******** ExecMergeTupleDump ********\n");

	ExecMergeTupleDumpOuter(mergestate);
	ExecMergeTupleDumpInner(mergestate);
	ExecMergeTupleDumpMarked(mergestate);

	printf("********\n");
}
#endif

/* ----------------------------------------------------------------
 * 		ExecMergeJoin
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecMergeJoin(PlanState *pstate)
{
	MergeJoinState *node = castNode(MergeJoinState, pstate);
	ExprState  *joinqual;
	ExprState  *otherqual;
	bool		qualResult;
	int			compareResult;
	PlanState  *innerPlan;
	TupleTableSlot *innerTupleSlot;
	PlanState  *outerPlan;
	TupleTableSlot *outerTupleSlot;
	ExprContext *econtext;
	bool		doFillOuter;
	bool		doFillInner;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 从节点获取信息
	 */
	innerPlan = innerPlanState(node);
	outerPlan = outerPlanState(node);
	econtext = node->js.ps.ps_ExprContext;
	joinqual = node->js.joinqual;
	otherqual = node->js.ps.qual;
	doFillOuter = node->mj_FillOuter;
	doFillInner = node->mj_FillInner;

	/*
	 * 重置每元组内存上下文，以释放上一元组周期中分配的所有表达式求值存储空间。
	 */
	ResetExprContext(econtext);

	/*
	 * 好了，一切就绪..开始工作
	 */
	for (;;)
	{
		MJ_dump(node);

		/*
		 * 获取连接的当前状态，并据此执行相应操作。
		 */
		switch (node->mj_JoinState)
		{
				/*
				 * EXEC_MJ_INITIALIZE_OUTER 表示这是首次调用 ExecMergeJoin()，因此我们必须
				 * 为外部和内部子计划获取第一个可匹配的元组。我们在 INITIALIZE_OUTER 状态下
				 * 处理外部一侧，然后转入 INITIALIZE_INNER 状态处理内部子计划。
				 */
			case EXEC_MJ_INITIALIZE_OUTER:
				MJ_printf("ExecMergeJoin: EXEC_MJ_INITIALIZE_OUTER\n");

				outerTupleSlot = ExecProcNode(outerPlan);
				node->mj_OuterTupleSlot = outerTupleSlot;

				/* 计算连接值并检查是否不可匹配 */
				switch (MJEvalOuterValues(node))
				{
					case MJEVAL_MATCHABLE:
						/* 可以去获取第一个内部元组 */
						node->mj_JoinState = EXEC_MJ_INITIALIZE_INNER;
						break;
					case MJEVAL_NONMATCHABLE:
						/* 停留在同一状态以获取下一个外部元组 */
						if (doFillOuter)
						{
							/*
							 * 生成一个伪连接元组，其中内部元组用 NULL 填充，并在其通过非连接限定条件
							 * （non-join quals）时将其返回。
							 */
							TupleTableSlot *result;

							result = MJFillOuter(node);
							if (result)
								return result;
						}
						break;
					case MJEVAL_ENDOFJOIN:
						/* 没有更多外部元组 */
						MJ_printf("ExecMergeJoin: nothing in outer subplan\n");
						if (doFillInner)
						{
							/*
							 * 需要为剩余的内部元组发出右连接元组。我们将 MatchedInner 设为 true，
							 * 以强制 ENDOUTER 状态推进内部扫描。
							 */
							node->mj_JoinState = EXEC_MJ_ENDOUTER;
							node->mj_MatchedInner = true;
							break;
						}
						/* 否则就完成了。 */
						return NULL;
				}
				break;

			case EXEC_MJ_INITIALIZE_INNER:
				MJ_printf("ExecMergeJoin: EXEC_MJ_INITIALIZE_INNER\n");

				innerTupleSlot = ExecProcNode(innerPlan);
				node->mj_InnerTupleSlot = innerTupleSlot;

				/* 计算连接值并检查是否不可匹配 */
				switch (MJEvalInnerValues(node, innerTupleSlot))
				{
					case MJEVAL_MATCHABLE:

						/*
						 * 好了，我们已有初始元组。先跳过不匹配的元组。
						 */
						node->mj_JoinState = EXEC_MJ_SKIP_TEST;
						break;
					case MJEVAL_NONMATCHABLE:
						/* 如果需要，在推进之前先标记位置 */
						if (node->mj_ExtraMarks)
							ExecMarkPos(innerPlan);
						/* 停留在同一状态以获取下一个内部元组 */
						if (doFillInner)
						{
							/*
							 * 生成一个伪连接元组，其中外部元组用 NULL 填充，并在其通过非连接限定条件
							 * （non-join quals）时将其返回。
							 */
							TupleTableSlot *result;

							result = MJFillInner(node);
							if (result)
								return result;
						}
						break;
					case MJEVAL_ENDOFJOIN:
						/* 没有更多内部元组 */
						MJ_printf("ExecMergeJoin: nothing in inner subplan\n");
						if (doFillOuter)
						{
							/*
							 * 需要为所有外部元组（包括刚获取的这一条）发出左连接元组。我们将
							 * MatchedOuter 设为 false，以强制 ENDINNER 状态在推进外部扫描之前先发出
							 * 第一个元组。
							 */
							node->mj_JoinState = EXEC_MJ_ENDINNER;
							node->mj_MatchedOuter = false;
							break;
						}
						/* 否则就完成了。 */
						return NULL;
				}
				break;

				/*
				 * EXEC_MJ_JOINTUPLES 表示我们有两个满足归并子句的元组，因此我们将它们连接起来，
				 * 然后继续获取下一个内部元组（EXEC_MJ_NEXTINNER）。
				 */
			case EXEC_MJ_JOINTUPLES:
				MJ_printf("ExecMergeJoin: EXEC_MJ_JOINTUPLES\n");

				/*
				 * 设置状态机的下一个状态。无论我们返回此连接元组还是继续向下执行状态机，
				 * 后续都会发生正确的行为。
				 */
				node->mj_JoinState = EXEC_MJ_NEXTINNER;

				/*
				 * 检查额外的限定条件，以确定我们是否确实希望返回此连接元组。如果不希望，
				 * 则可以继续归并。我们必须区分额外的 joinqual（必须通过才能将元组视为
				 * 外连接逻辑中的"已匹配"）和 otherqual（必须通过才能实际返回元组）。
				 *
				 * 这里我们不费心调用 ResetExprContext，因为假设在检查归并限定条件时刚调用过
				 * 一次。每个元组重置一次应当足够了。我们确实需要设置 econtext 中指向这些
				 * 元组的链接，供 ExecQual 使用。
				 */
				outerTupleSlot = node->mj_OuterTupleSlot;
				econtext->ecxt_outertuple = outerTupleSlot;
				innerTupleSlot = node->mj_InnerTupleSlot;
				econtext->ecxt_innertuple = innerTupleSlot;

				qualResult = (joinqual == NULL ||
							  ExecQual(joinqual, econtext));
				MJ_DEBUG_QUAL(joinqual, qualResult);

				if (qualResult)
				{
					node->mj_MatchedOuter = true;
					node->mj_MatchedInner = true;

					/* 在反连接中，我们从不返回已匹配的元组 */
					if (node->js.jointype == JOIN_ANTI)
					{
						node->mj_JoinState = EXEC_MJ_NEXTOUTER;
						break;
					}

					/*
					 * 如果我们只需要考虑第一个匹配的内部元组，那么在处理完这一条之后就推进到
					 * 下一个外部元组。
					 */
					if (node->js.single_match)
						node->mj_JoinState = EXEC_MJ_NEXTOUTER;

					/*
					 * 在右反连接中，我们从不返回已匹配的元组。如果这不是 inner_unique 连接，
					 * 我们需要停留在当前外部元组上，继续扫描内部一侧以查找匹配项。
					 */
					if (node->js.jointype == JOIN_RIGHT_ANTI)
						break;

					qualResult = (otherqual == NULL ||
								  ExecQual(otherqual, econtext));
					MJ_DEBUG_QUAL(otherqual, qualResult);

					if (qualResult)
					{
						/*
						 * 限定条件检查成功。现在形成所需的投影元组并返回包含它的槽。
						 */
						MJ_printf("ExecMergeJoin: returning tuple\n");

						return ExecProject(node->js.ps.ps_ProjInfo);
					}
					else
						InstrCountFiltered2(node, 1);
				}
				else
					InstrCountFiltered1(node, 1);
				break;

				/*
				 * EXEC_MJ_NEXTINNER 表示将内部扫描推进到下一个元组。如果该元组非空，
				 * 我们接着将其与连接限定条件进行测试。
				 *
				 * 在推进之前，我们检查是否必须为此内部元组发出外连接填充元组。
				 */
			case EXEC_MJ_NEXTINNER:
				MJ_printf("ExecMergeJoin: EXEC_MJ_NEXTINNER\n");

				if (doFillInner && !node->mj_MatchedInner)
				{
					/*
					 * 生成一个伪连接元组，其中外部元组用 NULL 填充，并在其通过非连接限定条件
					 * （non-join quals）时将其返回。
					 */
					TupleTableSlot *result;

					node->mj_MatchedInner = true;	/* 只执行一次 */

					result = MJFillInner(node);
					if (result)
						return result;
				}

				/*
				 * 现在我们获取下一个内部元组（如果有）。如果没有，则推进到下一个外部元组
				 * （它可能能够与先前标记的元组连接）。
				 *
				 * 注意：这里不得执行 "extraMarks"，因为我们可能需要返回到先前标记的元组。
				 */
				innerTupleSlot = ExecProcNode(innerPlan);
				node->mj_InnerTupleSlot = innerTupleSlot;
				MJ_DEBUG_PROC_NODE(innerTupleSlot);
				node->mj_MatchedInner = false;

				/* 计算连接值并检查是否不可匹配 */
				switch (MJEvalInnerValues(node, innerTupleSlot))
				{
					case MJEVAL_MATCHABLE:

						/*
						 * 测试新的内部元组是否与外部元组匹配。
						 *
						 * 如果匹配，我们就将它们连接起来并转入下一个内部元组
						 * （EXEC_MJ_JOINTUPLES）。
						 *
						 * 如果不匹配，则推进到下一个外部元组。
						 */
						compareResult = MJCompare(node);
						MJ_DEBUG_COMPARE(compareResult);

						if (compareResult == 0)
							node->mj_JoinState = EXEC_MJ_JOINTUPLES;
						else if (compareResult < 0)
							node->mj_JoinState = EXEC_MJ_NEXTOUTER;
						else	/* compareResult > 0 不应发生 */
							elog(ERROR, "mergejoin input data is out of order");
						break;
					case MJEVAL_NONMATCHABLE:

						/*
						 * 它包含 NULL，因此无法匹配任何外部元组，所以我们可以跳过比较并假设
						 * 新元组大于当前外部元组。
						 */
						node->mj_JoinState = EXEC_MJ_NEXTOUTER;
						break;
					case MJEVAL_ENDOFJOIN:

						/*
						 * 没有更多内部元组了。然而，这可能只是内部计划的有效结束而不是物理结束，
						 * 因此强制将 mj_InnerTupleSlot 置为 NULL，以确保不会再获取更多内部元组。
						 * （我们需要这个变通方法，因为没有转入一个假定内部计划已耗尽的状态。）
						 */
						node->mj_InnerTupleSlot = NULL;
						node->mj_JoinState = EXEC_MJ_NEXTOUTER;
						break;
				}
				break;

				/*-------------------------------------------
				 * EXEC_MJ_NEXTOUTER 表示
				 *
				 * 				outer inner
				 *   外部元组 -  5		5  - 已标记元组
				 * 				  5		5
				 * 				  6		6  - 内部元组
				 * 				  7		7
				 *
				 * 我们知道刚刚遇到了第一个大于当前外部元组的内部元组（或者可能是内部流的
				 * 末尾），因此获取一个新的外部元组，然后继续将其与已标记元组进行测试
				 * （EXEC_MJ_TESTOUTER）。
				 *
				 * 在推进之前，我们检查是否必须为此外部元组发出外连接填充元组。
				 * ------------------------------------------------
				 */
			case EXEC_MJ_NEXTOUTER:
				MJ_printf("ExecMergeJoin: EXEC_MJ_NEXTOUTER\n");

				if (doFillOuter && !node->mj_MatchedOuter)
				{
					/*
					 * 生成一个伪连接元组，其中内部元组用 NULL 填充，并在其通过非连接限定条件
					 * （non-join quals）时将其返回。
					 */
					TupleTableSlot *result;

					node->mj_MatchedOuter = true;	/* 只执行一次 */

					result = MJFillOuter(node);
					if (result)
						return result;
				}

				/*
				 * 现在我们获取下一个外部元组（如果有）
				 */
				outerTupleSlot = ExecProcNode(outerPlan);
				node->mj_OuterTupleSlot = outerTupleSlot;
				MJ_DEBUG_PROC_NODE(outerTupleSlot);
				node->mj_MatchedOuter = false;

				/* 计算连接值并检查是否不可匹配 */
				switch (MJEvalOuterValues(node))
				{
					case MJEVAL_MATCHABLE:
						/* 去将新元组与已标记元组进行测试 */
						node->mj_JoinState = EXEC_MJ_TESTOUTER;
						break;
					case MJEVAL_NONMATCHABLE:
						/* 无法匹配，因此获取下一个外部元组 */
						node->mj_JoinState = EXEC_MJ_NEXTOUTER;
						break;
					case MJEVAL_ENDOFJOIN:
						/* 没有更多外部元组 */
						MJ_printf("ExecMergeJoin: end of outer subplan\n");
						innerTupleSlot = node->mj_InnerTupleSlot;
						if (doFillInner && !TupIsNull(innerTupleSlot))
						{
							/*
							 * 需要为剩余的内部元组发出右连接元组。
							 */
							node->mj_JoinState = EXEC_MJ_ENDOUTER;
							break;
						}
						/* 否则就完成了。 */
						return NULL;
				}
				break;

				/*--------------------------------------------------------
				 * EXEC_MJ_TESTOUTER：如果新的外部元组与已标记元组满足归并子句，那么我们
				 * 知道外部扫描中存在重复值，因此必须将内部扫描恢复到已标记元组，然后继续
				 * 将新的外部元组与这些内部元组连接起来。
				 *
				 * 这就是如下情况：
				 * 						  outer inner
				 * 							4	  5  - 已标记元组
				 * 			   外部元组 -	5	  5
				 * 			 新外部元组 -	5	  5
				 * 							6	  8  - 内部元组
				 * 							7	 12
				 *
				 * 				新外部元组 == 已标记元组
				 *
				 * 如果该外部元组未通过测试，那么我们就处理完了已标记的元组，必须寻找与
				 * 当前内部元组匹配的元组。因此我们将继续跳过外部元组，直到 outer >= inner
				 * （EXEC_MJ_SKIP_TEST）。
				 *
				 * 		这就是如下情况：
				 *
				 * 						  outer inner
				 * 							5	  5  - 已标记元组
				 * 			   外部元组 -	5	  5
				 * 			 新外部元组 -	6	  8  - 内部元组
				 * 							7	 12
				 *
				 * 				新外部元组 > 已标记元组
				 *
				 * ---------------------------------------------------------
				 */
			case EXEC_MJ_TESTOUTER:
				MJ_printf("ExecMergeJoin: EXEC_MJ_TESTOUTER\n");

				/*
				 * 这里我们必须将外部元组与已标记的内部元组进行比较。（我们可以忽略
				 * MJEvalInnerValues 的结果，因为已标记的内部元组肯定是可匹配的。）
				 */
				innerTupleSlot = node->mj_MarkedTupleSlot;
				(void) MJEvalInnerValues(node, innerTupleSlot);

				compareResult = MJCompare(node);
				MJ_DEBUG_COMPARE(compareResult);

				if (compareResult == 0)
				{
					/*
					 * 归并子句匹配成功，因此现在将内部扫描位置恢复到第一个标记处，并将该元组
					 * （以及后续元组）与新的外部元组连接。
					 *
					 * 如果我们能够确定不需要 mark 和 restore，那么就无需回退；当前内部元组
					 * 已经是第一个可能的匹配项。
					 *
					 * 注意：我们无需担心被重新扫描的内部元组的 MatchedInner 状态。我们知道它们
					 * 全部都会匹配这个新的外部元组，因此不会被作为填充元组发出。这*仅*在执行
					 * 右连接、右反连接或全连接时我们要求额外 joinqual 为常量的前提下才成立 ---
					 * 否则某些被重新扫描的元组可能会未通过额外 joinqual。对于常量为 true 的
					 * 额外 joinqual 显然不会发生这种情况，而常量为 false 的情况通过强制归并子句
					 * 永不匹配来处理，因此我们永远不会到达这里。
					 */
					if (!node->mj_SkipMarkRestore)
					{
						ExecRestrPos(innerPlan);

						/*
						 * ExecRestrPos 也许应该返回一个新的槽，但由于它没有这么做，因此使用
						 * 已标记的槽。（不能假设先前返回的 mj_InnerTupleSlot 仍保存着所需的元组。）
						 */
						node->mj_InnerTupleSlot = innerTupleSlot;
						/* 无需再次执行 MJEvalInnerValues */
					}

					node->mj_JoinState = EXEC_MJ_JOINTUPLES;
				}
				else if (compareResult > 0)
				{
					/* ----------------
					 * 	如果新的外部元组不匹配已标记的内部元组，则遇到如下情况：
					 *
					 * 			 outer inner
					 * 			   4	 4	- 已标记元组
					 *   新外部元组 - 5	 4
					 * 			   6	 5	- 内部元组
					 * 			   7
					 *
					 * 	这意味着所有后续外部元组都将大于已标记的内部元组。因此我们无需重新访问
					 * 	任何已标记元组，可以继续寻找与当前内部元组匹配的元组。如果没有更多内部
					 * 	元组，就不可能再有匹配项。
					 * ----------------
					 */
					innerTupleSlot = node->mj_InnerTupleSlot;

					/* 重新加载当前内部元组的比较数据 */
					switch (MJEvalInnerValues(node, innerTupleSlot))
					{
						case MJEVAL_MATCHABLE:
							/* 继续将其与当前外部元组进行比较 */
							node->mj_JoinState = EXEC_MJ_SKIP_TEST;
							break;
						case MJEVAL_NONMATCHABLE:

							/*
							 * 当前内部元组不可能匹配任何外部元组；推进内部扫描比推进外部扫描更好。
							 */
							node->mj_JoinState = EXEC_MJ_SKIPINNER_ADVANCE;
							break;
						case MJEVAL_ENDOFJOIN:
							/* 没有更多内部元组 */
							if (doFillOuter)
							{
								/*
								 * 需要为剩余的外部元组发出左连接元组。
								 */
								node->mj_JoinState = EXEC_MJ_ENDINNER;
								break;
							}
							/* 否则就完成了。 */
							return NULL;
					}
				}
				else			/* compareResult < 0 不应发生 */
					elog(ERROR, "mergejoin input data is out of order");
				break;

				/*----------------------------------------------------------
				 * EXEC_MJ_SKIP_TEST 表示比较元组，如果不匹配，则跳过较小的一方。
				 *
				 * 例如：
				 *
				 * 				outer inner
				 * 				  5		5
				 * 				  5		5
				 *   外部元组 -  6		8  - 内部元组
				 * 				  7    12
				 * 				  8    14
				 *
				 * 我们必须推进外部扫描，直到找到外部的 8。
				 *
				 * 另一方面：
				 *
				 * 				outer inner
				 * 				  5		5
				 * 				  5		5
				 *   外部元组 - 12		8  - 内部元组
				 * 				 14    10
				 * 				 17    12
				 *
				 * 我们必须推进内部扫描，直到找到内部的 12。
				 * ----------------------------------------------------------
				 */
			case EXEC_MJ_SKIP_TEST:
				MJ_printf("ExecMergeJoin: EXEC_MJ_SKIP_TEST\n");

				/*
				 * 在推进之前，确保当前元组不满足归并子句。如果满足，则更新已标记元组的
				 * 位置并前去连接它们。
				 */
				compareResult = MJCompare(node);
				MJ_DEBUG_COMPARE(compareResult);

				if (compareResult == 0)
				{
					if (!node->mj_SkipMarkRestore)
						ExecMarkPos(innerPlan);

					MarkInnerTuple(node->mj_InnerTupleSlot, node);

					node->mj_JoinState = EXEC_MJ_JOINTUPLES;
				}
				else if (compareResult < 0)
					node->mj_JoinState = EXEC_MJ_SKIPOUTER_ADVANCE;
				else
					/* compareResult > 0 */
					node->mj_JoinState = EXEC_MJ_SKIPINNER_ADVANCE;
				break;

				/*
				 * EXEC_MJ_SKIPOUTER_ADVANCE：跳过已知不会与任何内部元组连接的外部元组。
				 *
				 * 在推进之前，我们检查是否必须为此外部元组发出外连接填充元组。
				 */
			case EXEC_MJ_SKIPOUTER_ADVANCE:
				MJ_printf("ExecMergeJoin: EXEC_MJ_SKIPOUTER_ADVANCE\n");

				if (doFillOuter && !node->mj_MatchedOuter)
				{
					/*
					 * 生成一个伪连接元组，其中内部元组用 NULL 填充，并在其通过非连接限定条件
					 * （non-join quals）时将其返回。
					 */
					TupleTableSlot *result;

					node->mj_MatchedOuter = true;	/* 只执行一次 */

					result = MJFillOuter(node);
					if (result)
						return result;
				}

				/*
				 * 现在我们获取下一个外部元组（如果有）
				 */
				outerTupleSlot = ExecProcNode(outerPlan);
				node->mj_OuterTupleSlot = outerTupleSlot;
				MJ_DEBUG_PROC_NODE(outerTupleSlot);
				node->mj_MatchedOuter = false;

				/* 计算连接值并检查是否不可匹配 */
				switch (MJEvalOuterValues(node))
				{
					case MJEVAL_MATCHABLE:
						/* 去将新元组与当前内部元组进行测试 */
						node->mj_JoinState = EXEC_MJ_SKIP_TEST;
						break;
					case MJEVAL_NONMATCHABLE:
						/* 无法匹配，因此获取下一个外部元组 */
						node->mj_JoinState = EXEC_MJ_SKIPOUTER_ADVANCE;
						break;
					case MJEVAL_ENDOFJOIN:
						/* 没有更多外部元组 */
						MJ_printf("ExecMergeJoin: end of outer subplan\n");
						innerTupleSlot = node->mj_InnerTupleSlot;
						if (doFillInner && !TupIsNull(innerTupleSlot))
						{
							/*
							 * 需要为剩余的内部元组发出右连接元组。
							 */
							node->mj_JoinState = EXEC_MJ_ENDOUTER;
							break;
						}
						/* 否则就完成了。 */
						return NULL;
				}
				break;

				/*
				 * EXEC_MJ_SKIPINNER_ADVANCE：跳过已知不会与任何外部元组连接的内部元组。
				 *
				 * 在推进之前，我们检查是否必须为此内部元组发出外连接填充元组。
				 */
			case EXEC_MJ_SKIPINNER_ADVANCE:
				MJ_printf("ExecMergeJoin: EXEC_MJ_SKIPINNER_ADVANCE\n");

				if (doFillInner && !node->mj_MatchedInner)
				{
					/*
					 * 生成一个伪连接元组，其中外部元组用 NULL 填充，并在其通过非连接限定条件
					 * （non-join quals）时将其返回。
					 */
					TupleTableSlot *result;

					node->mj_MatchedInner = true;	/* 只执行一次 */

					result = MJFillInner(node);
					if (result)
						return result;
				}

				/* 如果需要，在推进之前先标记位置 */
				if (node->mj_ExtraMarks)
					ExecMarkPos(innerPlan);

				/*
				 * 现在我们获取下一个内部元组（如果有）
				 */
				innerTupleSlot = ExecProcNode(innerPlan);
				node->mj_InnerTupleSlot = innerTupleSlot;
				MJ_DEBUG_PROC_NODE(innerTupleSlot);
				node->mj_MatchedInner = false;

				/* 计算连接值并检查是否不可匹配 */
				switch (MJEvalInnerValues(node, innerTupleSlot))
				{
					case MJEVAL_MATCHABLE:
						/* 继续将其与当前外部元组进行比较 */
						node->mj_JoinState = EXEC_MJ_SKIP_TEST;
						break;
					case MJEVAL_NONMATCHABLE:

						/*
						 * 当前内部元组不可能匹配任何外部元组；推进内部扫描比推进外部扫描更好。
						 */
						node->mj_JoinState = EXEC_MJ_SKIPINNER_ADVANCE;
						break;
					case MJEVAL_ENDOFJOIN:
						/* 没有更多内部元组 */
						MJ_printf("ExecMergeJoin: end of inner subplan\n");
						outerTupleSlot = node->mj_OuterTupleSlot;
						if (doFillOuter && !TupIsNull(outerTupleSlot))
						{
							/*
							 * 需要为剩余的外部元组发出左连接元组。
							 */
							node->mj_JoinState = EXEC_MJ_ENDINNER;
							break;
						}
						/* 否则就完成了。 */
						return NULL;
				}
				break;

				/*
				 * EXEC_MJ_ENDOUTER 表示外部元组已耗尽，但正在执行右连接/右反连接/全连接，
				 * 因此必须对任何剩余的未匹配内部元组填充 NULL。
				 */
			case EXEC_MJ_ENDOUTER:
				MJ_printf("ExecMergeJoin: EXEC_MJ_ENDOUTER\n");

				Assert(doFillInner);

				if (!node->mj_MatchedInner)
				{
					/*
					 * 生成一个伪连接元组，其中外部元组用 NULL 填充，并在其通过非连接限定条件
					 * （non-join quals）时将其返回。
					 */
					TupleTableSlot *result;

					node->mj_MatchedInner = true;	/* 只执行一次 */

					result = MJFillInner(node);
					if (result)
						return result;
				}

				/* 如果需要，在推进之前先标记位置 */
				if (node->mj_ExtraMarks)
					ExecMarkPos(innerPlan);

				/*
				 * 现在我们获取下一个内部元组（如果有）
				 */
				innerTupleSlot = ExecProcNode(innerPlan);
				node->mj_InnerTupleSlot = innerTupleSlot;
				MJ_DEBUG_PROC_NODE(innerTupleSlot);
				node->mj_MatchedInner = false;

				if (TupIsNull(innerTupleSlot))
				{
					MJ_printf("ExecMergeJoin: end of inner subplan\n");
					return NULL;
				}

				/* 否则保持在 ENDOUTER 状态并处理下一个元组。 */
				break;

				/*
				 * EXEC_MJ_ENDINNER 表示内部元组已耗尽，但正在执行左连接/全连接，
				 * 因此必须对任何剩余的未匹配外部元组填充 NULL。
				 */
			case EXEC_MJ_ENDINNER:
				MJ_printf("ExecMergeJoin: EXEC_MJ_ENDINNER\n");

				Assert(doFillOuter);

				if (!node->mj_MatchedOuter)
				{
					/*
					 * 生成一个伪连接元组，其中内部元组用 NULL 填充，并在其通过非连接限定条件
					 * （non-join quals）时将其返回。
					 */
					TupleTableSlot *result;

					node->mj_MatchedOuter = true;	/* 只执行一次 */

					result = MJFillOuter(node);
					if (result)
						return result;
				}

				/*
				 * 现在我们获取下一个外部元组（如果有）
				 */
				outerTupleSlot = ExecProcNode(outerPlan);
				node->mj_OuterTupleSlot = outerTupleSlot;
				MJ_DEBUG_PROC_NODE(outerTupleSlot);
				node->mj_MatchedOuter = false;

				if (TupIsNull(outerTupleSlot))
				{
					MJ_printf("ExecMergeJoin: end of outer subplan\n");
					return NULL;
				}

				/* 否则保持在 ENDINNER 状态并处理下一个元组。 */
				break;

				/*
				 * 状态值损坏？
				 */
			default:
				elog(ERROR, "unrecognized mergejoin state: %d",
					 (int) node->mj_JoinState);
		}
	}
}

/* ----------------------------------------------------------------
 * 		ExecInitMergeJoin
 * ----------------------------------------------------------------
 */
MergeJoinState *
ExecInitMergeJoin(MergeJoin *node, EState *estate, int eflags)
{
	MergeJoinState *mergestate;
	TupleDesc	outerDesc,
				innerDesc;
	const TupleTableSlotOps *innerOps;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	MJ1_printf("ExecInitMergeJoin: %s\n",
			   "initializing node");

	/*
	 * 创建状态结构体
	 */
	mergestate = makeNode(MergeJoinState);
	mergestate->js.ps.plan = (Plan *) node;
	mergestate->js.ps.state = estate;
	mergestate->js.ps.ExecProcNode = ExecMergeJoin;
	mergestate->js.jointype = node->join.jointype;
	mergestate->mj_ConstFalseJoin = false;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &mergestate->js.ps);

	/*
	 * 我们需要两个额外的 econtext，以便从中计算左、右输入元组的连接表达式。
	 * 节点常规的 econtext 不行，因为它重置得太频繁。
	 */
	mergestate->mj_OuterEContext = CreateExprContext(estate);
	mergestate->mj_InnerEContext = CreateExprContext(estate);

	/*
	 * 初始化子节点
	 *
	 * 内部子节点必须支持 MARK/RESTORE，除非我们检测到不需要这样做。
	 * 请注意，如果存在非归并子句的 joinqual，则决不能设置 skip_mark_restore，
	 * 因为该逻辑无法正常工作。
	 */
	Assert(node->join.joinqual == NIL || !node->skip_mark_restore);
	mergestate->mj_SkipMarkRestore = node->skip_mark_restore;

	outerPlanState(mergestate) = ExecInitNode(outerPlan(node), estate, eflags);
	outerDesc = ExecGetResultType(outerPlanState(mergestate));
	innerPlanState(mergestate) = ExecInitNode(innerPlan(node), estate,
											  mergestate->mj_SkipMarkRestore ?
											  eflags :
											  (eflags | EXEC_FLAG_MARK));
	innerDesc = ExecGetResultType(innerPlanState(mergestate));

	/*
	 * 对于某些类型的内部子节点，每当我们越过一个永远不会返回的内部元组时
	 * 发出 MARK 是有利的。对于其他类型，在无法返回的元组上执行 MARK 是浪费
	 * 周期。检测适用哪种情况；如果我们希望发出"不必要的" MARK 调用，则设置
	 * mj_ExtraMarks。
	 *
	 * 目前，只有 Material 希望获得额外的 MARK，且仅当 eflags 未指定 REWIND
	 * 时才会有帮助。
	 *
	 * 请注意，对于 IndexScan 和 IndexOnlyScan，*必须*不设置 mj_ExtraMarks；
	 * 否则我们可能会尝试在第一个内部元组之前设置标记，而它们不支持这样做。
	 */
	if (IsA(innerPlan(node), Material) &&
		(eflags & EXEC_FLAG_REWIND) == 0 &&
		!mergestate->mj_SkipMarkRestore)
		mergestate->mj_ExtraMarks = true;
	else
		mergestate->mj_ExtraMarks = false;

	/*
	 * 初始化结果槽、类型和投影。
	 */
	ExecInitResultTupleSlotTL(&mergestate->js.ps, &TTSOpsVirtual);
	ExecAssignProjectionInfo(&mergestate->js.ps, NULL);

	/*
	 * 元组表初始化
	 */
	innerOps = ExecGetResultSlotOps(innerPlanState(mergestate), NULL);
	mergestate->mj_MarkedTupleSlot = ExecInitExtraTupleSlot(estate, innerDesc,
															innerOps);

	/*
	 * 初始化子表达式
	 */
	mergestate->js.ps.qual =
		ExecInitQual(node->join.plan.qual, (PlanState *) mergestate);
	mergestate->js.joinqual =
		ExecInitQual(node->join.joinqual, (PlanState *) mergestate);
	/* mergeclauses 在下面处理 */

	/*
	 * 检测是否只需要考虑第一个匹配的内部元组
	 */
	mergestate->js.single_match = (node->join.inner_unique ||
								   node->join.jointype == JOIN_SEMI);

	/* 如果需要，为外连接设置 NULL 元组 */
	switch (node->join.jointype)
	{
		case JOIN_INNER:
		case JOIN_SEMI:
			mergestate->mj_FillOuter = false;
			mergestate->mj_FillInner = false;
			break;
		case JOIN_LEFT:
		case JOIN_ANTI:
			mergestate->mj_FillOuter = true;
			mergestate->mj_FillInner = false;
			mergestate->mj_NullInnerTupleSlot =
				ExecInitNullTupleSlot(estate, innerDesc, &TTSOpsVirtual);
			break;
		case JOIN_RIGHT:
		case JOIN_RIGHT_ANTI:
			mergestate->mj_FillOuter = false;
			mergestate->mj_FillInner = true;
			mergestate->mj_NullOuterTupleSlot =
				ExecInitNullTupleSlot(estate, outerDesc, &TTSOpsVirtual);

			/*
			 * 无法处理带有非常量额外连接子句的右连接、右反连接或全连接。
			 * 规划器应该已经捕获了这种情况。
			 */
			if (!check_constant_qual(node->join.joinqual,
									 &mergestate->mj_ConstFalseJoin))
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
						 errmsg("RIGHT JOIN is only supported with merge-joinable join conditions")));
			break;
		case JOIN_FULL:
			mergestate->mj_FillOuter = true;
			mergestate->mj_FillInner = true;
			mergestate->mj_NullOuterTupleSlot =
				ExecInitNullTupleSlot(estate, outerDesc, &TTSOpsVirtual);
			mergestate->mj_NullInnerTupleSlot =
				ExecInitNullTupleSlot(estate, innerDesc, &TTSOpsVirtual);

			/*
			 * 无法处理带有非常量额外连接子句的右连接、右反连接或全连接。
			 * 规划器应该已经捕获了这种情况。
			 */
			if (!check_constant_qual(node->join.joinqual,
									 &mergestate->mj_ConstFalseJoin))
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
						 errmsg("FULL JOIN is only supported with merge-joinable join conditions")));
			break;
		default:
			elog(ERROR, "unrecognized join type: %d",
				 (int) node->join.jointype);
	}

	/*
	 * 预处理归并子句
	 */
	mergestate->mj_NumClauses = list_length(node->mergeclauses);
	mergestate->mj_Clauses = MJExamineQuals(node->mergeclauses,
											node->mergeFamilies,
											node->mergeCollations,
											node->mergeReversals,
											node->mergeNullsFirst,
											(PlanState *) mergestate);

	/*
	 * 初始化连接状态
	 */
	mergestate->mj_JoinState = EXEC_MJ_INITIALIZE_OUTER;
	mergestate->mj_MatchedOuter = false;
	mergestate->mj_MatchedInner = false;
	mergestate->mj_OuterTupleSlot = NULL;
	mergestate->mj_InnerTupleSlot = NULL;

	/*
	 * 初始化成功
	 */
	MJ1_printf("ExecInitMergeJoin: %s\n",
			   "node initialized");

	return mergestate;
}

/* ----------------------------------------------------------------
 * 		ExecEndMergeJoin
 *
 * 旧注释
 * 		释放通过 C 例程分配的存储空间。
 * ----------------------------------------------------------------
 */
void
ExecEndMergeJoin(MergeJoinState *node)
{
	MJ1_printf("ExecEndMergeJoin: %s\n",
			   "ending node processing");

	/*
	 * 关闭子计划
	 */
	ExecEndNode(innerPlanState(node));
	ExecEndNode(outerPlanState(node));

	MJ1_printf("ExecEndMergeJoin: %s\n",
			   "node processing ended");
}

void
ExecReScanMergeJoin(MergeJoinState *node)
{
	PlanState  *outerPlan = outerPlanState(node);
	PlanState  *innerPlan = innerPlanState(node);

	ExecClearTuple(node->mj_MarkedTupleSlot);

	node->mj_JoinState = EXEC_MJ_INITIALIZE_OUTER;
	node->mj_MatchedOuter = false;
	node->mj_MatchedInner = false;
	node->mj_OuterTupleSlot = NULL;
	node->mj_InnerTupleSlot = NULL;

	/*
	 * 如果子节点的 chgParam 不为 NULL，那么计划将在首次 ExecProcNode 时被重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
	if (innerPlan->chgParam == NULL)
		ExecReScan(innerPlan);
}
