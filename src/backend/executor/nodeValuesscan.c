/*-------------------------------------------------------------------------
 *
 * nodeValuesscan.c
 * 	  用于扫描 Values 列表的支撑例程
 * 	  （范围表中的 "VALUES (...), (...), ..."）。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeValuesscan.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecValuesScan			扫描 Values 列表。
 * 		ExecValuesNext			按顺序检索下一个元组。
 * 		ExecInitValuesScan		创建并初始化 ValuesScan 节点。
 * 		ExecReScanValuesScan	重新扫描 Values 列表
 */
#include "postgres.h"

#include "executor/executor.h"
#include "executor/nodeValuesscan.h"
#include "jit/jit.h"
#include "optimizer/clauses.h"
#include "utils/expandeddatum.h"


static TupleTableSlot *ValuesNext(ValuesScanState *node);


/* ----------------------------------------------------------------
 * 						扫描支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		ValuesNext
 *
 * 		这是 ExecValuesScan 的主力函数
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ValuesNext(ValuesScanState *node)
{
	TupleTableSlot *slot;
	EState	   *estate;
	ExprContext *econtext;
	ScanDirection direction;
	int			curr_idx;

	/*
	 * 从 estate 和扫描状态获取信息
	 */
	estate = node->ss.ps.state;
	direction = estate->es_direction;
	slot = node->ss.ss_ScanTupleSlot;
	econtext = node->rowcontext;

	/*
	 * 获取下一个元组。如果无更多元组则返回 NULL。
	 */
	if (ScanDirectionIsForward(direction))
	{
		if (node->curr_idx < node->array_len)
			node->curr_idx++;
	}
	else
	{
		if (node->curr_idx >= 0)
			node->curr_idx--;
	}

	/*
	 * 始终清空结果槽；如果我们已到达数据末尾，这样做是合适的；如果尚未到达，仍需将其作为存储虚拟元组协议的第一步。在重置该槽可能持有指针的内存上下文之前先清空槽，似乎是明智之举。
	 */
	ExecClearTuple(slot);

	curr_idx = node->curr_idx;
	if (curr_idx >= 0 && curr_idx < node->array_len)
	{
		List	   *exprlist = node->exprlists[curr_idx];
		List	   *exprstatelist = node->exprstatelists[curr_idx];
		MemoryContext oldContext;
		Datum	   *values;
		bool	   *isnull;
		ListCell   *lc;
		int			resind;

		/*
		 * 清除上一轮周期的任何残留物。我们不仅使用 ResetExprContext，而是使用 ReScanExprContext，因为我们希望调用任何已注册的关闭回调。
		 */
		ReScanExprContext(econtext);

		/*
		 * 在每元组上下文中执行每 VALUES 行的工作。
		 */
		oldContext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

		/*
		 * 除非我们已为该行构建了表达式求值状态，否则在 econtext 的每元组内存中构建它。这有点不同寻常，但我们希望在移动到下一行时再次删除该求值状态，以避免长 Values 列表导致内存需求不断增长。对于无法这样处理的行，我们已在计划启动时构建好了求值状态。
		 */
		if (exprstatelist == NIL)
		{
			/*
			 * 将 parent 设为 NULL 而非我的计划节点，因为我们不想让此瞬态状态中的任何内容链接到永久状态中。唯一可能希望这样做的表达式类型是 SubPlan，而我们已经检查过不存在 SubPlan。
			 *
			 * 注意：传入 parent = NULL 还会禁用表达式的 JIT 编译，这是一项收益，因为在正常情况下它们只会被使用一次。
			 */
			exprstatelist = ExecInitExprList(exprlist, NULL);
		}

		/* 解析器应该已经检查过所有子列表长度相同 */
		Assert(list_length(exprstatelist) == slot->tts_tupleDescriptor->natts);

		/*
		 * 计算表达式并构建虚拟结果元组。我们之前已调用过 ExecClearTuple(slot)。
		 */
		values = slot->tts_values;
		isnull = slot->tts_isnull;

		resind = 0;
		foreach(lc, exprstatelist)
		{
			ExprState  *estate = (ExprState *) lfirst(lc);
			CompactAttribute *attr = TupleDescCompactAttr(slot->tts_tupleDescriptor,
														  resind);

			values[resind] = ExecEvalExpr(estate,
										  econtext,
										  &isnull[resind]);

			/*
			 * 我们必须强制将所有读写（R/W）展开 datum 设为只读状态，以防它们在计划节点的输出表达式中被多次引用，或者以防我们跳过输出投影且输出列在更上层计划节点中被多次引用。
			 */
			values[resind] = MakeExpandedObjectReadOnly(values[resind],
														isnull[resind],
														attr->attlen);

			resind++;
		}

		MemoryContextSwitchTo(oldContext);

		/*
		 * 并返回虚拟元组。
		 */
		ExecStoreVirtualTuple(slot);
	}

	return slot;
}

/*
 * ValuesRecheck -- 在 EvalPlanQual 中重新检查元组的访问方法例程
 */
static bool
ValuesRecheck(ValuesScanState *node, TupleTableSlot *slot)
{
	/* 无需检查 */
	return true;
}

/* ----------------------------------------------------------------
 * 		ExecValuesScan(node)
 *
 * 		顺序扫描 Values 列表并返回下一个满足条件的元组。我们调用 ExecScan() 例程，并向其传递合适的访问方法函数。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecValuesScan(PlanState *pstate)
{
	ValuesScanState *node = castNode(ValuesScanState, pstate);

	return ExecScan(&node->ss,
					(ExecScanAccessMtd) ValuesNext,
					(ExecScanRecheckMtd) ValuesRecheck);
}

/* ----------------------------------------------------------------
 * 		ExecInitValuesScan
 * ----------------------------------------------------------------
 */
ValuesScanState *
ExecInitValuesScan(ValuesScan *node, EState *estate, int eflags)
{
	ValuesScanState *scanstate;
	TupleDesc	tupdesc;
	ListCell   *vtl;
	int			i;
	PlanState  *planstate;

	/*
	 * ValuesScan 不应有任何子节点。
	 */
	Assert(outerPlan(node) == NULL);
	Assert(innerPlan(node) == NULL);

	/*
	 * 为节点创建新的 ScanState
	 */
	scanstate = makeNode(ValuesScanState);
	scanstate->ss.ps.plan = (Plan *) node;
	scanstate->ss.ps.state = estate;
	scanstate->ss.ps.ExecProcNode = ExecValuesScan;

	/*
	 * 杂项初始化
	 */
	planstate = &scanstate->ss.ps;

	/*
	 * 创建表达式上下文。我们需要两个，一个用于每子列表处理，另一个供 execScan.c 用于过滤条件和投影。我们取了点巧，使用 ExecAssignExprContext() 来构建两者。
	 */
	ExecAssignExprContext(estate, planstate);
	scanstate->rowcontext = planstate->ps_ExprContext;
	ExecAssignExprContext(estate, planstate);

	/*
	 * 获取关于 Values 列表的信息，并用它初始化扫描槽。
	 */
	tupdesc = ExecTypeFromExprList((List *) linitial(node->values_lists));
	ExecInitScanTupleSlot(estate, &scanstate->ss, tupdesc, &TTSOpsVirtual, 0);

	/*
	 * 初始化结果类型和投影。
	 */
	ExecInitResultTypeTL(&scanstate->ss.ps);
	ExecAssignScanProjectionInfo(&scanstate->ss);

	/*
	 * 初始化子表达式
	 */
	scanstate->ss.ps.qual =
		ExecInitQual(node->scan.plan.qual, (PlanState *) scanstate);

	/*
	 * 其他节点特定设置
	 */
	scanstate->curr_idx = -1;
	scanstate->array_len = list_length(node->values_lists);

	/*
	 * 将表达式子列表构成的列表转换为数组，以便在运行期更方便地寻址。同时，检测是否有任何子列表包含 SubPlan；仅对这些子列表提前执行表达式初始化。（这可避免 SubPlan 试图将自身连接到外层计划树所引发的问题。特别地，否则 EXPLAIN 将看不到这些子计划；而且如果我们尝试按处理更简单表达式的方式处理 SubPlan，还会遇到悬空指针和/或资源泄漏问题。）
	 */
	scanstate->exprlists = (List **)
		palloc(scanstate->array_len * sizeof(List *));
	scanstate->exprstatelists = (List **)
		palloc0(scanstate->array_len * sizeof(List *));
	i = 0;
	foreach(vtl, node->values_lists)
	{
		List	   *exprs = lfirst_node(List, vtl);

		scanstate->exprlists[i] = exprs;

		/*
		 * 在完全不存在 SubPlan 的简单情况下，可以避免 contain_subplans() 扫描的开销。
		 */
		if (estate->es_subplanstates &&
			contain_subplans((Node *) exprs))
		{
			int			saved_jit_flags;

			/*
			 * 由于这些表达式只使用一次，因此禁用它们的 JIT。这样做是值得的，因为通过 VALUES() 插入大量数据很常见。注意：这不会阻止在子计划*内部*使用 JIT，因为那是单独初始化的；这仅影响上层子表达式。
			 */
			saved_jit_flags = estate->es_jit_flags;
			estate->es_jit_flags = PGJIT_NONE;

			scanstate->exprstatelists[i] = ExecInitExprList(exprs,
															&scanstate->ss.ps);

			estate->es_jit_flags = saved_jit_flags;
		}
		i++;
	}

	return scanstate;
}

/* ----------------------------------------------------------------
 * 		ExecReScanValuesScan
 *
 * 		重新扫描关系。
 * ----------------------------------------------------------------
 */
void
ExecReScanValuesScan(ValuesScanState *node)
{
	if (node->ss.ps.ps_ResultTupleSlot)
		ExecClearTuple(node->ss.ps.ps_ResultTupleSlot);

	ExecScanReScan(&node->ss);

	node->curr_idx = -1;
}
