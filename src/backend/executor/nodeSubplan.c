/*-------------------------------------------------------------------------
 *
 * nodeSubplan.c
 * 	  支持出现在表达式中的子查询的例程
 *
 * 本模块涉及执行 SubPlan 表达式节点，不应将其与出现在 FROM 中的子 SELECT
 * 混淆。SubPlan 分为 "initplan"（每个查询只需一次求值；除其他限制外，这要求
 * 它们不使用来自父计划层的任何直接相关变量）和 "regular"（常规）子计划
 * （每次需要其结果时都会重新求值）。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeSubplan.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 	 接口例程
 * 		ExecSubPlan  - 处理子查询
 * 		ExecInitSubPlan - 初始化子查询
 */
#include "postgres.h"

#include "access/htup_details.h"
#include "executor/executor.h"
#include "executor/nodeSubplan.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "utils/array.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"

static Datum ExecHashSubPlan(SubPlanState *node,
							 ExprContext *econtext,
							 bool *isNull);
static Datum ExecScanSubPlan(SubPlanState *node,
							 ExprContext *econtext,
							 bool *isNull);
static void buildSubPlanHash(SubPlanState *node, ExprContext *econtext);
static bool findPartialMatch(TupleHashTable hashtable, TupleTableSlot *slot,
							 FmgrInfo *eqfunctions);
static bool slotAllNulls(TupleTableSlot *slot);
static bool slotNoNulls(TupleTableSlot *slot);


/* ----------------------------------------------------------------
 * 		ExecSubPlan
 *
 * 这是执行常规 SubPlan 的主入口点。
 * ----------------------------------------------------------------
 */
Datum
ExecSubPlan(SubPlanState *node,
			ExprContext *econtext,
			bool *isNull)
{
	SubPlan    *subplan = node->subplan;
	EState	   *estate = node->planstate->state;
	ScanDirection dir = estate->es_direction;
	Datum		retval;

	CHECK_FOR_INTERRUPTS();

	/* 默认设置为非空 */
	*isNull = false;

	/* 合理性检查 */
	if (subplan->subLinkType == CTE_SUBLINK)
		elog(ERROR, "CTE subplans should not be executed via ExecSubPlan");
	if (subplan->setParam != NIL && subplan->subLinkType != MULTIEXPR_SUBLINK)
		elog(ERROR, "cannot set parent params from subquery");

	/* 求值时强制使用正向扫描模式 */
	estate->es_direction = ForwardScanDirection;

	/* 选择合适的求值策略 */
	if (subplan->useHashTable)
		retval = ExecHashSubPlan(node, econtext, isNull);
	else
		retval = ExecScanSubPlan(node, econtext, isNull);

	/* 恢复扫描方向 */
	estate->es_direction = dir;

	return retval;
}

/*
 * ExecHashSubPlan：将子查询结果存储在内存哈希表中
 */
static Datum
ExecHashSubPlan(SubPlanState *node,
				ExprContext *econtext,
				bool *isNull)
{
	bool		result = false;
	SubPlan    *subplan = node->subplan;
	PlanState  *planstate = node->planstate;
	TupleTableSlot *slot;

	/* 不应有任何直接相关 Var */
	if (subplan->parParam != NIL || subplan->args != NIL)
		elog(ERROR, "hashed subplan with direct correlation not supported");

	/*
	 * 如果是首次执行或需要重新扫描子计划，则构建哈希表。
	 */
	if (node->hashtable == NULL || planstate->chgParam != NULL)
		buildSubPlanHash(node, econtext);

	/*
	 * 空子计划的结果总是 FALSE；无需对左手侧求值。
	 */
	*isNull = false;
	if (!node->havehashrows && !node->havenullrows)
		return BoolGetDatum(false);

	/*
	 * 对左手侧表达式求值并形成投影元组。首先我们必须设置要使用的 econtext
	 * （警告：这是个变通做法！）。
	 */
	node->projLeft->pi_exprContext = econtext;
	slot = ExecProject(node->projLeft);

	/*
	 * 如果 LHS 全非空，则在主哈希表中探测精确匹配。如果找到，结果为 TRUE。
	 * 否则，扫描部分为空（partly-null）表，查看是否存在任何无法证明与 LHS
	 * 不相等的行；如果存在，结果为 UNKNOWN。（如果我们不关心 UNKNOWN，则跳过
	 * 该部分。）否则，结果为 FALSE。
	 *
	 * 注意：我们能够避免全表扫描主哈希表的原因是，假设组合操作符在两个输入都
	 * 非空时永远不会产生 NULL。如果它们会这样做，我们可能需要由于将 LHS 与某个
	 * 主表条目比较时得到 UNKNOWN 结果而产生 UNKNOWN 而不是 FALSE --- 而除非
	 * 哈希键碰巧匹配，否则我们甚至不会进行这种比较。
	 */
	if (slotNoNulls(slot))
	{
		if (node->havehashrows &&
			FindTupleHashEntry(node->hashtable,
							   slot,
							   node->cur_eq_comp,
							   node->lhs_hash_expr) != NULL)
			result = true;
		else if (node->havenullrows &&
				 findPartialMatch(node->hashnulls, slot, node->cur_eq_funcs))
			*isNull = true;
	}

	/*
	 * 当 LHS 部分或全部为 NULL 时，我们永远不会返回 TRUE。如果我们不关心
	 * UNKNOWN，直接返回 FALSE。否则，如果 LHS 全部为 NULL，立即返回 UNKNOWN。
	 * （由于组合操作符是严格的，只有在子查询为空时结果才可能为 FALSE，但我们
	 * 已经处理了那种情况。）否则，我们必须扫描主表和部分为空表，查看是否存在
	 * 任何无法证明与 LHS 不相等的行；如果存在，结果为 UNKNOWN。否则，结果为 FALSE。
	 */
	else if (node->hashnulls == NULL)
		 /* 直接返回 FALSE */ ;
	else if (slotAllNulls(slot))
		*isNull = true;
	/* 先扫描部分为空表，因为更有可能获得匹配 */
	else if (node->havenullrows &&
			 findPartialMatch(node->hashnulls, slot, node->cur_eq_funcs))
		*isNull = true;
	else if (node->havehashrows &&
			 findPartialMatch(node->hashtable, slot, node->cur_eq_funcs))
		*isNull = true;

	/*
	 * 注意：因为我们通常在每元组上下文中被调用，所以在返回之前必须显式清空
	 * 投影元组。否则会发生双重释放（double-free）：每元组上下文很可能会在
	 * 我们再次被调用之前被重置，然后元组槽会认为它仍需要释放该元组。
	 */
	ExecClearTuple(slot);

	/* 每次哈希表查找后也必须重置 innerecontext。 */
	ResetExprContext(node->innerecontext);

	return BoolGetDatum(result);
}

/*
 * ExecScanSubPlan：每次都必须重新扫描子计划的默认情况
 */
static Datum
ExecScanSubPlan(SubPlanState *node,
				ExprContext *econtext,
				bool *isNull)
{
	SubPlan    *subplan = node->subplan;
	PlanState  *planstate = node->planstate;
	SubLinkType subLinkType = subplan->subLinkType;
	MemoryContext oldcontext;
	TupleTableSlot *slot;
	Datum		result;
	bool		found = false;	/* 如果至少获取了一个子计划元组，则为 true */
	ListCell   *l;
	ArrayBuildStateAny *astate = NULL;

	/* 如果需要，在调用方上下文中初始化 ArrayBuildStateAny */
	if (subLinkType == ARRAY_SUBLINK)
		astate = initArrayResultAny(subplan->firstColType,
									CurrentMemoryContext, true);

	/*
	 * 我们可能处于一个短期表达式求值上下文中。切换到每查询上下文以操作子计划
	 * 的 chgParam、在其上调用 ExecProcNode 等。
	 */
	oldcontext = MemoryContextSwitchTo(econtext->ecxt_per_query_memory);

	/*
	 * 我们依赖调用方在必要时求值计划相关参数值。不过，我们仍需记录值（可能）
	 * 已发生变化这一事实，否则下面的 ExecReScan() 将不知道节点需要重新扫描。
	 */
	foreach(l, subplan->parParam)
	{
		int			paramid = lfirst_int(l);

		planstate->chgParam = bms_add_member(planstate->chgParam, paramid);
	}

	/* 完成之后，我们可以重置子计划 */
	ExecReScan(planstate);

	/*
	 * 对于除 EXPR_SUBLINK 和 ARRAY_SUBLINK 之外的所有 sublink 类型，结果以及
	 * 组合操作符的结果都是布尔型。如果子计划产生不止一个元组，我们对于
	 * ANY_SUBLINK 使用 OR 语义、对于 ALL_SUBLINK 使用 AND 语义跨元组组合结果。
	 * （ROWCOMPARE_SUBLINK 不允许子计划产生多个元组。）组合操作符产生的 NULL
	 * 结果按 OR 和 AND 的常规 SQL 语义处理。无输入元组时的结果：对于
	 * ANY_SUBLINK 为 FALSE，对于 ALL_SUBLINK 为 TRUE，对于 ROWCOMPARE_SUBLINK
	 * 为 NULL。
	 *
	 * 对于 EXPR_SUBLINK，我们要求子计划产生不超过一个元组，否则引发错误。
	 * 如果产生零个元组，则返回 NULL。假设获得一个元组，我们只使用其第一列
	 * （这种情况下只能有一个非垃圾列）。
	 *
	 * 对于 MULTIEXPR_SUBLINK，我们将每列的子计划输出推送给 setParam，然后
	 * 返回一个哑 false 值。子计划不得返回多个元组；如果产生零个元组，则将
	 * setParam 设为 NULL。
	 *
	 * 对于 ARRAY_SUBLINK，我们允许子计划产生任意数量的元组，并用第一列的值
	 * 构成一个数组。特别注意，如果未产生元组，我们将生成一个零元素数组（这是
	 * 对 8.3 之前返回 NULL 行为的变更）。
	 */
	result = BoolGetDatum(subLinkType == ALL_SUBLINK);
	*isNull = false;

	for (slot = ExecProcNode(planstate);
		 !TupIsNull(slot);
		 slot = ExecProcNode(planstate))
	{
		TupleDesc	tdesc = slot->tts_tupleDescriptor;
		Datum		rowresult;
		bool		rownull;
		int			col;
		ListCell   *plst;

		if (subLinkType == EXISTS_SUBLINK)
		{
			found = true;
			result = BoolGetDatum(true);
			break;
		}

		if (subLinkType == EXPR_SUBLINK)
		{
			/* 对于 EXPR sublink，不能允许多个输入元组 */
			if (found)
				ereport(ERROR,
						(errcode(ERRCODE_CARDINALITY_VIOLATION),
						 errmsg("more than one row returned by a subquery used as an expression")));
			found = true;

			/*
			 * 我们需要拷贝子计划的元组，以防结果是按引用传递类型 --- 我们的返回值将
			 * 指向这个已拷贝的元组！不能使用子计划的元组实例，因为在下次 ExecProcNode()
			 * 调用后它将不再有效。node->curTuple 跟踪已拷贝的元组以便最终释放。
			 */
			if (node->curTuple)
				heap_freetuple(node->curTuple);
			node->curTuple = ExecCopySlotHeapTuple(slot);

			result = heap_getattr(node->curTuple, 1, tdesc, isNull);
			/* 继续扫描子计划以确保只有一个元组 */
			continue;
		}

		if (subLinkType == MULTIEXPR_SUBLINK)
		{
			/* 对于 MULTIEXPR sublink，不能允许多个输入元组 */
			if (found)
				ereport(ERROR,
						(errcode(ERRCODE_CARDINALITY_VIOLATION),
						 errmsg("more than one row returned by a subquery used as an expression")));
			found = true;

			/*
			 * 我们需要拷贝子计划的元组，以防任何结果是按引用传递类型 --- 我们的输出值
			 * 将指向这个已拷贝的元组！不能使用子计划的元组实例，因为在下次 ExecProcNode()
			 * 调用后它将不再有效。node->curTuple 跟踪已拷贝的元组以便最终释放。
			 */
			if (node->curTuple)
				heap_freetuple(node->curTuple);
			node->curTuple = ExecCopySlotHeapTuple(slot);

			/*
			 * 现在从元组的各列设置所有 setParam 参数
			 */
			col = 1;
			foreach(plst, subplan->setParam)
			{
				int			paramid = lfirst_int(plst);
				ParamExecData *prmdata;

				prmdata = &(econtext->ecxt_param_exec_vals[paramid]);
				Assert(prmdata->execPlan == NULL);
				prmdata->value = heap_getattr(node->curTuple, col, tdesc,
											  &(prmdata->isnull));
				col++;
			}

			/* 继续扫描子计划以确保只有一个元组 */
			continue;
		}

		if (subLinkType == ARRAY_SUBLINK)
		{
			Datum		dvalue;
			bool		disnull;

			found = true;
			/* 暂存当前值 */
			Assert(subplan->firstColType == TupleDescAttr(tdesc, 0)->atttypid);
			dvalue = slot_getattr(slot, 1, &disnull);
			astate = accumArrayResultAny(astate, dvalue, disnull,
										 subplan->firstColType, oldcontext);
			/* 继续扫描子计划以收集所有值 */
			continue;
		}

		/* 对于 ROWCOMPARE sublink 同样不能允许多个输入元组 */
		if (subLinkType == ROWCOMPARE_SUBLINK && found)
			ereport(ERROR,
					(errcode(ERRCODE_CARDINALITY_VIOLATION),
					 errmsg("more than one row returned by a subquery used as an expression")));

		found = true;

		/*
		 * 对于 ALL、ANY 和 ROWCOMPARE sublink，加载表示子查询各列的 Param，
		 * 然后求值组合表达式。
		 */
		col = 1;
		foreach(plst, subplan->paramIds)
		{
			int			paramid = lfirst_int(plst);
			ParamExecData *prmdata;

			prmdata = &(econtext->ecxt_param_exec_vals[paramid]);
			Assert(prmdata->execPlan == NULL);
			prmdata->value = slot_getattr(slot, col, &(prmdata->isnull));
			col++;
		}

		rowresult = ExecEvalExprSwitchContext(node->testexpr, econtext,
											  &rownull);

		if (subLinkType == ANY_SUBLINK)
		{
			/* 按 OR 语义跨行组合 */
			if (rownull)
				*isNull = true;
			else if (DatumGetBool(rowresult))
			{
				result = BoolGetDatum(true);
				*isNull = false;
				break;			/* 无需查看更多行 */
			}
		}
		else if (subLinkType == ALL_SUBLINK)
		{
			/* 按 AND 语义跨行组合 */
			if (rownull)
				*isNull = true;
			else if (!DatumGetBool(rowresult))
			{
				result = BoolGetDatum(false);
				*isNull = false;
				break;			/* 无需查看更多行 */
			}
		}
		else
		{
			/* 必为 ROWCOMPARE_SUBLINK */
			result = rowresult;
			*isNull = rownull;
		}
	}

	MemoryContextSwitchTo(oldcontext);

	if (subLinkType == ARRAY_SUBLINK)
	{
		/* 我们在调用方的上下文中返回结果 */
		result = makeArrayResultAny(astate, oldcontext, true);
	}
	else if (!found)
	{
		/*
		 * 处理空子计划结果。对于除 EXPR 和 ROWCOMPARE 之外的所有 sublink 类型，
		 * result/isNull 先前已正确初始化；对于这两种类型，返回 NULL。
		 */
		if (subLinkType == EXPR_SUBLINK ||
			subLinkType == ROWCOMPARE_SUBLINK)
		{
			result = (Datum) 0;
			*isNull = true;
		}
		else if (subLinkType == MULTIEXPR_SUBLINK)
		{
			/* 不关心函数结果，但设置 setParam */
			foreach(l, subplan->setParam)
			{
				int			paramid = lfirst_int(l);
				ParamExecData *prmdata;

				prmdata = &(econtext->ecxt_param_exec_vals[paramid]);
				Assert(prmdata->execPlan == NULL);
				prmdata->value = (Datum) 0;
				prmdata->isnull = true;
			}
		}
	}

	return result;
}

/*
 * buildSubPlanHash：通过扫描子计划输出加载哈希表。
 */
static void
buildSubPlanHash(SubPlanState *node, ExprContext *econtext)
{
	SubPlan    *subplan = node->subplan;
	PlanState  *planstate = node->planstate;
	int			ncols = node->numCols;
	ExprContext *innerecontext = node->innerecontext;
	MemoryContext oldcontext;
	double		nentries;
	TupleTableSlot *slot;

	Assert(subplan->subLinkType == ANY_SUBLINK);

	/*
	 * 如果已有任何哈希表，则重置它们；否则创建空哈希表。
	 *
	 * 如果我们需要准确区分 IN 操作的 FALSE 和 UNKNOWN（即 NULL）结果，则必须
	 * 存储部分或全部为 NULL 的子计划输出行。我们将这类行存储在一个单独的哈希表
	 * 中，预期该表会比主表小得多。（我们可以使用哈希来消除不互异的部分为空行。
	 * 我们将其分开存放，以最小化不可避免的全表搜索的代价；参见
	 * findPartialMatch。）
	 *
	 * 如果不需要区分 FALSE 和 UNKNOWN，则无需存储包含 NULL 的子计划输出行。
	 *
	 * 由于每个哈希表的输入槽始终是 ExecProject() 生成的槽，因此我们可以对输入
	 * 操作使用 TTSOpsVirtual。这为 BuildTupleHashTable() 中创建的哈希
	 * ExprState 省去了不必要的 fetch inner op 步骤。
	 */
	node->havehashrows = false;
	node->havenullrows = false;

	nentries = planstate->plan->plan_rows;

	if (node->hashtable)
		ResetTupleHashTable(node->hashtable);
	else
		node->hashtable = BuildTupleHashTable(node->parent,
											  node->descRight,
											  &TTSOpsVirtual,
											  ncols,
											  node->keyColIdx,
											  node->tab_eq_funcoids,
											  node->tab_hash_funcs,
											  node->tab_collations,
											  nentries,
											  0,	/* 无附加数据 */
											  node->planstate->state->es_query_cxt,
											  node->tuplesContext,
											  innerecontext->ecxt_per_tuple_memory,
											  false);

	if (!subplan->unknownEqFalse)
	{
		if (ncols == 1)
			nentries = 1;		/* 只能有一个条目 */
		else
		{
			nentries /= 16;
			if (nentries < 1)
				nentries = 1;
		}

		if (node->hashnulls)
			ResetTupleHashTable(node->hashnulls);
		else
			node->hashnulls = BuildTupleHashTable(node->parent,
												  node->descRight,
												  &TTSOpsVirtual,
												  ncols,
												  node->keyColIdx,
												  node->tab_eq_funcoids,
												  node->tab_hash_funcs,
												  node->tab_collations,
												  nentries,
												  0,	/* 无附加数据 */
												  node->planstate->state->es_query_cxt,
												  node->tuplesContext,
												  innerecontext->ecxt_per_tuple_memory,
												  false);
	}
	else
		node->hashnulls = NULL;

	/*
	 * 我们可能处于一个短期表达式求值上下文中。切换到每查询上下文以操作子计划。
	 */
	oldcontext = MemoryContextSwitchTo(econtext->ecxt_per_query_memory);

	/*
	 * 将子计划重置到起始位置。
	 */
	ExecReScan(planstate);

	/*
	 * 扫描子计划并加载哈希表。请注意，当子查询输出重复行时，仅存储一份副本。
	 */
	for (slot = ExecProcNode(planstate);
		 !TupIsNull(slot);
		 slot = ExecProcNode(planstate))
	{
		int			col = 1;
		ListCell   *plst;
		bool		isnew;

		/*
		 * 加载表示原始子查询输出的 Param，然后形成要存储在哈希表中的投影元组。
		 */
		foreach(plst, subplan->paramIds)
		{
			int			paramid = lfirst_int(plst);
			ParamExecData *prmdata;

			prmdata = &(innerecontext->ecxt_param_exec_vals[paramid]);
			Assert(prmdata->execPlan == NULL);
			prmdata->value = slot_getattr(slot, col,
										  &(prmdata->isnull));
			col++;
		}
		slot = ExecProject(node->projRight);

		/*
		 * 如果结果包含任何 NULL，则单独存储或根本不存储。
		 */
		if (slotNoNulls(slot))
		{
			(void) LookupTupleHashEntry(node->hashtable, slot, &isnew, NULL);
			node->havehashrows = true;
		}
		else if (node->hashnulls)
		{
			(void) LookupTupleHashEntry(node->hashnulls, slot, &isnew, NULL);
			node->havenullrows = true;
		}

		/*
		 * 在每个内部元组之后重置 innerecontext，以释放 ExecProject 和哈希表查找
		 * 期间使用的任何内存。
		 */
		ResetExprContext(innerecontext);
	}

	/*
	 * 由于投影元组位于子查询的上下文而不是主上下文中，我们最好在子查询上下文
	 * 有任何可能被重置之前清空元组槽。否则将存在尝试双重释放的风险。
	 * （XXX 可能不再需要，但这样做也无害。）
	 */
	ExecClearTuple(node->projRight->pi_state.resultslot);

	MemoryContextSwitchTo(oldcontext);
}

/* 用于估算哈希表所需空间的规划器支持例程 */
Size
EstimateSubplanHashTableSpace(double nentries,
							  Size tupleWidth,
							  bool unknownEqFalse)
{
	Size		tab1space,
				tab2space;

	/* 估算主哈希表大小 */
	tab1space = EstimateTupleHashTableSpace(nentries,
											tupleWidth,
											0 /* 无附加数据 */ );

	/* 如果那部分已经太大，就直接放弃 */
	if (tab1space >= SIZE_MAX)
		return tab1space;

	/* 如果不需要 hashnulls 表，就完成了 */
	if (unknownEqFalse)
		return tab1space;

	/*
	 * 以与 buildSubPlanHash 相同的方式调整行数估算值，区别在于我们不费心处理
	 * 单个哈希列的特殊情况。（我们跳过该细节，因为让调用方提供列数在记号上
	 * 会很麻烦，而且该表无论如何对总估算值影响相对较小。）
	 */
	nentries /= 16;
	if (nentries < 1)
		nentries = 1;

	/*
	 * 同时减少 tupleWidth 也许是合理的，但另一方面我们并未计入元组空值位图
	 * 所占的空间。暂时保持不变。
	 */
	tab2space = EstimateTupleHashTableSpace(nentries,
											tupleWidth,
											0 /* 无附加数据 */ );

	/* 防范溢出 */
	if (tab2space >= SIZE_MAX - tab1space)
		return SIZE_MAX;

	return tab1space + tab2space;
}

/*
 * execTuplesUnequal
 * 		如果两个元组在指定字段上明确不相等，则返回 true。
 *
 * NULL 与任何其他值既不相等也不不等。只有当存在比较为不相等的非空字段时，
 * 才会得到 true 结果。
 *
 * slot1、slot2：要比较的元组（必须具有相同的列！）
 * numCols：要检查的属性数量
 * matchColIdx：属性列号数组
 * eqFunctions：要使用的等值比较函数的 fmgr 查找信息数组
 * evalContext：用于执行这些函数的短期内存上下文
 */
static bool
execTuplesUnequal(TupleTableSlot *slot1,
				  TupleTableSlot *slot2,
				  int numCols,
				  AttrNumber *matchColIdx,
				  FmgrInfo *eqfunctions,
				  const Oid *collations,
				  MemoryContext evalContext)
{
	MemoryContext oldContext;
	bool		result;
	int			i;

	/* 重置并切换到临时上下文。 */
	MemoryContextReset(evalContext);
	oldContext = MemoryContextSwitchTo(evalContext);

	/*
	 * 不检查所有字段我们就不能报告匹配，但一旦发现不相等的字段我们就可以报告
	 * 不匹配。因此，从最后一个字段（最不重要的排序键）开始比较。如果我们处理
	 * 的是有序输入，它最有可能不同。
	 */
	result = false;

	for (i = numCols; --i >= 0;)
	{
		AttrNumber	att = matchColIdx[i];
		Datum		attr1,
					attr2;
		bool		isNull1,
					isNull2;

		attr1 = slot_getattr(slot1, att, &isNull1);

		if (isNull1)
			continue;			/* 这里无法证明任何事情 */

		attr2 = slot_getattr(slot2, att, &isNull2);

		if (isNull2)
			continue;			/* 这里无法证明任何事情 */

		/* 应用特定于类型的等值比较函数 */
		if (!DatumGetBool(FunctionCall2Coll(&eqfunctions[i],
											collations[i],
											attr1, attr2)))
		{
			result = true;		/* 它们不相等 */
			break;
		}
	}

	MemoryContextSwitchTo(oldContext);

	return result;
}

/*
 * findPartialMatch：哈希表是否包含一个无法证明与该元组不同的条目？
 *
 * 我们必须扫描整个哈希表；无法有效地使用哈希键来引导探测，因为我们可能与
 * 哈希键同给定元组所得哈希键完全无关的元组产生部分匹配。
 *
 * 调用方必须提供要使用的等值比较函数，因为在跨类型情况下，这些函数不同于
 * 哈希表的内部函数。
 */
static bool
findPartialMatch(TupleHashTable hashtable, TupleTableSlot *slot,
				 FmgrInfo *eqfunctions)
{
	int			numCols = hashtable->numCols;
	AttrNumber *keyColIdx = hashtable->keyColIdx;
	TupleHashIterator hashiter;
	TupleHashEntry entry;

	InitTupleHashIterator(hashtable, &hashiter);
	while ((entry = ScanTupleHashTable(hashtable, &hashiter)) != NULL)
	{
		CHECK_FOR_INTERRUPTS();

		ExecStoreMinimalTuple(TupleHashEntryGetTuple(entry), hashtable->tableslot, false);
		if (!execTuplesUnequal(slot, hashtable->tableslot,
							   numCols, keyColIdx,
							   eqfunctions,
							   hashtable->tab_collations,
							   hashtable->tempcxt))
		{
			TermTupleHashIterator(&hashiter);
			return true;
		}
	}
	/* 这里无需调用 TermTupleHashIterator */
	return false;
}

/*
 * slotAllNulls：该槽是否完全为 NULL？
 *
 * 这不检查已删除的列，这没关系，因为我们仅在投影后的元组上使用它。
 */
static bool
slotAllNulls(TupleTableSlot *slot)
{
	int			ncols = slot->tts_tupleDescriptor->natts;
	int			i;

	for (i = 1; i <= ncols; i++)
	{
		if (!slot_attisnull(slot, i))
			return false;
	}
	return true;
}

/*
 * slotNoNulls：该槽是否完全不为 NULL？
 *
 * 这不检查已删除的列，这没关系，因为我们仅在投影后的元组上使用它。
 */
static bool
slotNoNulls(TupleTableSlot *slot)
{
	int			ncols = slot->tts_tupleDescriptor->natts;
	int			i;

	for (i = 1; i <= ncols; i++)
	{
		if (slot_attisnull(slot, i))
			return false;
	}
	return true;
}

/* ----------------------------------------------------------------
 * 		ExecInitSubPlan
 *
 * 为 SubPlan 创建一个 SubPlanState；这是 ExecInitExpr() 中特定于 SubPlan
 * 的部分。我们将其拆分出来，以便既可用于 InitPlan，也可用于常规 SubPlan。
 * 请注意，我们不将 SubPlan 链接到父节点的 subPlan 列表中，因为 InitPlan
 * 不应如此。相反，ExecInitExpr() 负责完成那一部分。
 *
 * 我们还依赖 ExecInitExpr()（更准确地说是 ExecInitSubPlanExpr()）来求值
 * 输入参数，因为这允许它们作为引用该 SubPlan 的表达式的一部分来求值。
 * ----------------------------------------------------------------
 */
SubPlanState *
ExecInitSubPlan(SubPlan *subplan, PlanState *parent)
{
	SubPlanState *sstate = makeNode(SubPlanState);
	EState	   *estate = parent->state;

	sstate->subplan = subplan;

	/* 将 SubPlanState 链接到已初始化的子计划 */
	sstate->planstate = (PlanState *) list_nth(estate->es_subplanstates,
											   subplan->plan_id - 1);

	/*
	 * 如果规划器错误地将并行不安全的子计划放入并行化子查询中，此检查可能失败；
	 * 参见 ExecSerializePlan。
	 */
	if (sstate->planstate == NULL)
		elog(ERROR, "subplan \"%s\" was not initialized",
			 subplan->plan_name);

	/* 同时也链接到父节点的状态 */
	sstate->parent = parent;

	/* 初始化子表达式 */
	sstate->testexpr = ExecInitExpr((Expr *) subplan->testexpr, parent);

	/*
	 * 初始化我的状态
	 */
	sstate->curTuple = NULL;
	sstate->curArray = PointerGetDatum(NULL);
	sstate->projLeft = NULL;
	sstate->projRight = NULL;
	sstate->hashtable = NULL;
	sstate->hashnulls = NULL;
	sstate->tuplesContext = NULL;
	sstate->innerecontext = NULL;
	sstate->keyColIdx = NULL;
	sstate->tab_eq_funcoids = NULL;
	sstate->tab_hash_funcs = NULL;
	sstate->tab_collations = NULL;
	sstate->cur_eq_funcs = NULL;

	/*
	 * 如果这是一个 initplan，它具有父计划将使用的输出参数，因此将这些参数
	 * 标记为需要求值。在首次需要其某个输出之前，我们不会实际运行该子计划。
	 *
	 * CTE 子计划的输出参数永远不会以常规方式求值，因此在这种情况下跳过此步骤。
	 *
	 * 请注意，这里我们不设置 parent->chgParam：父计划尚未运行，因此无需强制
	 * 它重新运行。
	 */
	if (subplan->setParam != NIL && subplan->parParam == NIL &&
		subplan->subLinkType != CTE_SUBLINK)
	{
		ListCell   *lst;

		foreach(lst, subplan->setParam)
		{
			int			paramid = lfirst_int(lst);
			ParamExecData *prm = &(estate->es_param_exec_vals[paramid]);

			prm->execPlan = sstate;
		}
	}

	/*
	 * 如果我们要对子查询输出做哈希，则初始化相关内容。（不过在需要之前不会
	 * 创建哈希表。）
	 */
	if (subplan->useHashTable)
	{
		int			ncols,
					i;
		TupleDesc	tupDescLeft;
		TupleDesc	tupDescRight;
		Oid		   *cross_eq_funcoids;
		TupleTableSlot *slot;
		FmgrInfo   *lhs_hash_funcs;
		List	   *oplist,
				   *lefttlist,
				   *righttlist;
		ListCell   *l;

		/* 我们需要一个内存上下文来保存哈希表的元组 */
		sstate->tuplesContext =
			BumpContextCreate(CurrentMemoryContext,
							  "SubPlan hashed tuples",
							  ALLOCSET_DEFAULT_SIZES);
		/* 以及用于函数求值的短期 exprcontext */
		sstate->innerecontext = CreateExprContext(estate);

		/*
		 * 我们使用 ExecProject 对左手侧和右手侧表达式列表求值并形成元组。（你可能会
		 * 认为我们可以直接使用子查询的输出元组，但如果必须插入对子查询输出数据
		 * 类型的任何运行时强制转换，情况就并非如此；无论如何这避免了存储子查询输出
		 * 中可能存在的任何 resjunk 列。）遍历组合表达式，为左手侧和右手侧构建 tlist。
		 *
		 * 我们还提取组合操作符本身，以初始化哈希表的等值比较和哈希函数。
		 */
		if (IsA(subplan->testexpr, OpExpr))
		{
			/* 单个组合操作符 */
			oplist = list_make1(subplan->testexpr);
		}
		else if (is_andclause(subplan->testexpr))
		{
			/* 多个组合操作符 */
			oplist = castNode(BoolExpr, subplan->testexpr)->args;
		}
		else
		{
			/* 在可哈希的子计划中不应该看到其他任何东西 */
			elog(ERROR, "unrecognized testexpr type: %d",
				 (int) nodeTag(subplan->testexpr));
			oplist = NIL;		/* 让编译器保持安静 */
		}
		ncols = list_length(oplist);

		lefttlist = righttlist = NIL;
		sstate->numCols = ncols;
		sstate->keyColIdx = (AttrNumber *) palloc(ncols * sizeof(AttrNumber));
		sstate->tab_eq_funcoids = (Oid *) palloc(ncols * sizeof(Oid));
		sstate->tab_collations = (Oid *) palloc(ncols * sizeof(Oid));
		sstate->tab_hash_funcs = (FmgrInfo *) palloc(ncols * sizeof(FmgrInfo));
		lhs_hash_funcs = (FmgrInfo *) palloc(ncols * sizeof(FmgrInfo));
		sstate->cur_eq_funcs = (FmgrInfo *) palloc(ncols * sizeof(FmgrInfo));
		/* 下面我们需要跨类型等值比较函数，但在 sstate 中不需要 */
		cross_eq_funcoids = (Oid *) palloc(ncols * sizeof(Oid));

		i = 1;
		foreach(l, oplist)
		{
			OpExpr	   *opexpr = lfirst_node(OpExpr, l);
			Expr	   *expr;
			TargetEntry *tle;
			Oid			rhs_eq_oper;
			Oid			left_hashfn;
			Oid			right_hashfn;

			Assert(list_length(opexpr->args) == 2);

			/* 处理左手侧参数 */
			expr = (Expr *) linitial(opexpr->args);
			tle = makeTargetEntry(expr,
								  i,
								  NULL,
								  false);
			lefttlist = lappend(lefttlist, tle);

			/* 处理右手侧参数 */
			expr = (Expr *) lsecond(opexpr->args);
			tle = makeTargetEntry(expr,
								  i,
								  NULL,
								  false);
			righttlist = lappend(righttlist, tle);

			/* 查找等值比较函数（可能是跨类型的） */
			cross_eq_funcoids[i - 1] = opexpr->opfuncid;
			fmgr_info(opexpr->opfuncid, &sstate->cur_eq_funcs[i - 1]);
			fmgr_info_set_expr((Node *) opexpr, &sstate->cur_eq_funcs[i - 1]);

			/* 查找右手侧类型的等值比较函数 */
			if (!get_compatible_hash_operators(opexpr->opno,
											   NULL, &rhs_eq_oper))
				elog(ERROR, "could not find compatible hash operator for operator %u",
					 opexpr->opno);
			sstate->tab_eq_funcoids[i - 1] = get_opcode(rhs_eq_oper);

			/* 查找关联的哈希函数 */
			if (!get_op_hash_functions(opexpr->opno,
									   &left_hashfn, &right_hashfn))
				elog(ERROR, "could not find hash function for hash operator %u",
					 opexpr->opno);
			fmgr_info(left_hashfn, &lhs_hash_funcs[i - 1]);
			fmgr_info(right_hashfn, &sstate->tab_hash_funcs[i - 1]);

			/* 设置排序规则 */
			sstate->tab_collations[i - 1] = opexpr->inputcollid;

			/* keyColIdx 只是列号 1..n */
			sstate->keyColIdx[i - 1] = i;

			i++;
		}

		/*
		 * 为左右两侧构造 tupdesc、槽和投影节点。左手侧表达式将在父计划节点的
		 * exprcontext 中求值，而我们在这里无法访问它。幸运的是，我们现在可以先传
		 * NULL，稍后再填入（警告：这是个变通做法！）。右手侧表达式将在我们自己的
		 * innerecontext 中求值。
		 */
		tupDescLeft = ExecTypeFromTL(lefttlist);
		slot = ExecInitExtraTupleSlot(estate, tupDescLeft, &TTSOpsVirtual);
		sstate->projLeft = ExecBuildProjectionInfo(lefttlist,
												   NULL,
												   slot,
												   parent,
												   NULL);

		sstate->descRight = tupDescRight = ExecTypeFromTL(righttlist);
		slot = ExecInitExtraTupleSlot(estate, tupDescRight, &TTSOpsVirtual);
		sstate->projRight = ExecBuildProjectionInfo(righttlist,
													sstate->innerecontext,
													slot,
													sstate->planstate,
													NULL);

		/* 构建用于生成哈希值的 ExprState */
		sstate->lhs_hash_expr = ExecBuildHash32FromAttrs(tupDescLeft,
														 &TTSOpsVirtual,
														 lhs_hash_funcs,
														 sstate->tab_collations,
														 sstate->numCols,
														 sstate->keyColIdx,
														 parent,
														 0);

		/*
		 * 创建用于在表中查找行的比较器（可能是跨类型比较）。
		 */
		sstate->cur_eq_comp = ExecBuildGroupingEqual(tupDescLeft, tupDescRight,
													 &TTSOpsVirtual, &TTSOpsMinimalTuple,
													 ncols,
													 sstate->keyColIdx,
													 cross_eq_funcoids,
													 sstate->tab_collations,
													 parent);
	}

	return sstate;
}

/* ----------------------------------------------------------------
 * 		ExecSetParamPlan
 *
 * 		执行子计划并设置其输出参数。
 *
 * 当请求 PARAM_EXEC 参数的值且该参数的 execPlan 字段已设置（表明该参数尚未
 * 求值）时，由 ExecEvalParamExec() 调用此函数。这允许对 initplan 进行惰性
 * 求值：直到/除非需要其输出，我们才运行该子计划。请注意，在求值完成后，
 * 此例程*必须*清除该计划的输出参数的 execPlan 字段！
 *
 * 此函数的结果存储在与 ExprContext 关联的 EState 中（特别是其
 * ecxt_param_exec_vals）；任何按引用传递的结果 Datum 都分配在 EState 的
 * 每查询内存中。传入的 econtext 可以是属于该 EState 的任何 ExprContext；
 * 具体是哪一个仅在某种程度上重要——即该 ExprContext 的每元组内存上下文
 * 用于求值传给子计划的任何参数。（因此原则上，ExprContext 的生命周期越短
 * 越好，因为返回后不再需要那些数据。在实践中，由于 initplan 参数从来不会比
 * Var、Aggref 等更复杂，求值它们目前无论如何都不会泄漏任何内存。）
 */
void
ExecSetParamPlan(SubPlanState *node, ExprContext *econtext)
{
	SubPlan    *subplan = node->subplan;
	PlanState  *planstate = node->planstate;
	SubLinkType subLinkType = subplan->subLinkType;
	EState	   *estate = planstate->state;
	ScanDirection dir = estate->es_direction;
	MemoryContext oldcontext;
	TupleTableSlot *slot;
	ListCell   *l;
	bool		found = false;
	ArrayBuildStateAny *astate = NULL;

	if (subLinkType == ANY_SUBLINK ||
		subLinkType == ALL_SUBLINK)
		elog(ERROR, "ANY/ALL subselect unsupported as initplan");
	if (subLinkType == CTE_SUBLINK)
		elog(ERROR, "CTE subplans should not be executed via ExecSetParamPlan");
	if (subplan->parParam || subplan->args)
		elog(ERROR, "correlated subplans should not be executed via ExecSetParamPlan");

	/*
	 * 不管调用方如何，强制使用正向扫描方向。在反向扫描中执行到这里很难但并非
	 * 不可能，因此无论如何让它能正常工作。
	 */
	estate->es_direction = ForwardScanDirection;

	/* 如果需要，在调用方上下文中初始化 ArrayBuildStateAny */
	if (subLinkType == ARRAY_SUBLINK)
		astate = initArrayResultAny(subplan->firstColType,
									CurrentMemoryContext, true);

	/*
	 * 必须切换到每查询内存上下文。
	 */
	oldcontext = MemoryContextSwitchTo(econtext->ecxt_per_query_memory);

	/*
	 * 运行计划。（如果需要重新扫描，首次 ExecProcNode 调用会处理它。）
	 */
	for (slot = ExecProcNode(planstate);
		 !TupIsNull(slot);
		 slot = ExecProcNode(planstate))
	{
		TupleDesc	tdesc = slot->tts_tupleDescriptor;
		int			i = 1;

		if (subLinkType == EXISTS_SUBLINK)
		{
			/* 只能有一个 setParam... */
			int			paramid = linitial_int(subplan->setParam);
			ParamExecData *prm = &(econtext->ecxt_param_exec_vals[paramid]);

			prm->execPlan = NULL;
			prm->value = BoolGetDatum(true);
			prm->isnull = false;
			found = true;
			break;
		}

		if (subLinkType == ARRAY_SUBLINK)
		{
			Datum		dvalue;
			bool		disnull;

			found = true;
			/* 暂存当前值 */
			Assert(subplan->firstColType == TupleDescAttr(tdesc, 0)->atttypid);
			dvalue = slot_getattr(slot, 1, &disnull);
			astate = accumArrayResultAny(astate, dvalue, disnull,
										 subplan->firstColType, oldcontext);
			/* 继续扫描子计划以收集所有值 */
			continue;
		}

		if (found &&
			(subLinkType == EXPR_SUBLINK ||
			 subLinkType == MULTIEXPR_SUBLINK ||
			 subLinkType == ROWCOMPARE_SUBLINK))
			ereport(ERROR,
					(errcode(ERRCODE_CARDINALITY_VIOLATION),
					 errmsg("more than one row returned by a subquery used as an expression")));

		found = true;

		/*
		 * 我们需要将子计划的元组拷贝到自己的上下文中，以防任何参数是按引用传递类型
		 * --- 存储在参数结构体中的指针将指向这个已拷贝的元组！node->curTuple
		 * 跟踪已拷贝的元组以便最终释放。
		 */
		if (node->curTuple)
			heap_freetuple(node->curTuple);
		node->curTuple = ExecCopySlotHeapTuple(slot);

		/*
		 * 现在从元组的各列设置所有 setParam 参数
		 */
		foreach(l, subplan->setParam)
		{
			int			paramid = lfirst_int(l);
			ParamExecData *prm = &(econtext->ecxt_param_exec_vals[paramid]);

			prm->execPlan = NULL;
			prm->value = heap_getattr(node->curTuple, i, tdesc,
									  &(prm->isnull));
			i++;
		}
	}

	if (subLinkType == ARRAY_SUBLINK)
	{
		/* 只能有一个 setParam... */
		int			paramid = linitial_int(subplan->setParam);
		ParamExecData *prm = &(econtext->ecxt_param_exec_vals[paramid]);

		/*
		 * 我们在查询上下文中构建结果数组，以便它不会消失；为了避免在重复调用间泄漏
		 * 内存，我们必须记住最新值，就像上面的 curTuple 一样。
		 */
		if (node->curArray != PointerGetDatum(NULL))
			pfree(DatumGetPointer(node->curArray));
		node->curArray = makeArrayResultAny(astate,
											econtext->ecxt_per_query_memory,
											true);
		prm->execPlan = NULL;
		prm->value = node->curArray;
		prm->isnull = false;
	}
	else if (!found)
	{
		if (subLinkType == EXISTS_SUBLINK)
		{
			/* 只能有一个 setParam... */
			int			paramid = linitial_int(subplan->setParam);
			ParamExecData *prm = &(econtext->ecxt_param_exec_vals[paramid]);

			prm->execPlan = NULL;
			prm->value = BoolGetDatum(false);
			prm->isnull = false;
		}
		else
		{
			/* 对于其他 sublink 类型，将所有输出参数设为 NULL */
			foreach(l, subplan->setParam)
			{
				int			paramid = lfirst_int(l);
				ParamExecData *prm = &(econtext->ecxt_param_exec_vals[paramid]);

				prm->execPlan = NULL;
				prm->value = (Datum) 0;
				prm->isnull = true;
			}
		}
	}

	MemoryContextSwitchTo(oldcontext);

	/* 恢复扫描方向 */
	estate->es_direction = dir;
}

/*
 * ExecSetParamPlanMulti
 *
 * 应用 ExecSetParamPlan，以求值 ParamID 列在 "params" 中的任何尚未求值的
 * initplan 输出参数。任何列出的但并非 initplan 输出的参数将被忽略。
 *
 * 与 ExecSetParamPlan 一样，可以使用属于当前 EState 的任何 ExprContext，
 * 但原则上生命周期越短的 ExprContext 越好。
 */
void
ExecSetParamPlanMulti(const Bitmapset *params, ExprContext *econtext)
{
	int			paramid;

	paramid = -1;
	while ((paramid = bms_next_member(params, paramid)) >= 0)
	{
		ParamExecData *prm = &(econtext->ecxt_param_exec_vals[paramid]);

		if (prm->execPlan != NULL)
		{
			/* 参数尚未求值，因此去求值它 */
			ExecSetParamPlan(prm->execPlan, econtext);
			/* ExecSetParamPlan 应该已经处理了此参数... */
			Assert(prm->execPlan == NULL);
		}
	}
}

/*
 * 将某个 initplan 标记为需要重新计算
 */
void
ExecReScanSetParamPlan(SubPlanState *node, PlanState *parent)
{
	PlanState  *planstate = node->planstate;
	SubPlan    *subplan = node->subplan;
	EState	   *estate = parent->state;
	ListCell   *l;

	/* 合理性检查 */
	if (subplan->parParam != NIL)
		elog(ERROR, "direct correlated subquery unsupported as initplan");
	if (subplan->setParam == NIL)
		elog(ERROR, "setParam list of initplan is empty");
	if (bms_is_empty(planstate->plan->extParam))
		elog(ERROR, "extParam set of initplan is empty");

	/*
	 * 不要实际重新扫描：如果需要，它会在 ExecSetParamPlan 内部发生。
	 */

	/*
	 * 将此子计划的输出参数标记为需要重新计算。
	 *
	 * CTE 子计划从不通过参数重新计算来执行；相反，它们在被 nodeCtescan.c 调用时
	 * 运行。因此不要将 CTE 子计划的输出参数标记为脏，但要为其设置 chgParam 位，
	 * 以便依赖它的计划节点会收到重新扫描的通知。
	 */
	foreach(l, subplan->setParam)
	{
		int			paramid = lfirst_int(l);
		ParamExecData *prm = &(estate->es_param_exec_vals[paramid]);

		if (subplan->subLinkType != CTE_SUBLINK)
			prm->execPlan = node;

		parent->chgParam = bms_add_member(parent->chgParam, paramid);
	}
}
