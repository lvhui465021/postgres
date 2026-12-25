/*-------------------------------------------------------------------------
 *
 * nodeWorktablescan.c
 * 	  处理 WorkTableScan 节点的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeWorktablescan.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "executor/executor.h"
#include "executor/nodeWorktablescan.h"
#include "utils/tuplestore.h"

static TupleTableSlot *WorkTableScanNext(WorkTableScanState *node);

/* ----------------------------------------------------------------
 * 		WorkTableScanNext
 *
 * 		这是 ExecWorkTableScan 的核心执行函数
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
WorkTableScanNext(WorkTableScanState *node)
{
	TupleTableSlot *slot;
	Tuplestorestate *tuplestorestate;

	/*
	 * 从 estate 和扫描状态获取信息
	 *
	 * 注意：我们故意不支持反向扫描。虽然这里只需多写几行代码，但它会迫使
	 * nodeRecursiveunion.c 在创建 tuplestore 时启用反向扫描，这会带来性能
	 * 开销。在实践中，反向扫描对工作表计划节点毫无用处，因为它不可能出现
	 * 在可滚动游标计划树中足以暴露于反向扫描需求的高层位置。因此不值得
	 * 为支持它花费精力。
	 *
	 * 注意：我们还假定此节点是工作表的唯一读取者。因此，我们不需要为
	 * tuplestore 准备私有的读指针，也不需要让 tuplestore_gettupleslot 复制元组。
	 */
	Assert(ScanDirectionIsForward(node->ss.ps.state->es_direction));

	tuplestorestate = node->rustate->working_table;

	/*
	 * 从 tuplestore 获取下一个元组。如果没有更多元组则返回 NULL。
	 */
	slot = node->ss.ss_ScanTupleSlot;
	(void) tuplestore_gettupleslot(tuplestorestate, true, false, slot);
	return slot;
}

/*
 * WorkTableScanRecheck -- 在 EvalPlanQual 中重新检查元组的访问方法例程
 */
static bool
WorkTableScanRecheck(WorkTableScanState *node, TupleTableSlot *slot)
{
	/* 无需检查 */
	return true;
}

/* ----------------------------------------------------------------
 * 		ExecWorkTableScan(node)
 *
 * 		按顺序扫描工作表并返回下一个满足条件的元组。
 * 		我们调用 ExecScan() 例程并向其传递适当的访问方法函数。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecWorkTableScan(PlanState *pstate)
{
	WorkTableScanState *node = castNode(WorkTableScanState, pstate);

	/*
	 * 在首次调用时，通过为其预留的 Param 槽找到祖先 RecursiveUnion 的状态。
	 * （我们无法在节点初始化期间完成此操作，因为存在一些边界情况，
	 * 我们会先于 RecursiveUnion 收到初始化调用。）
	 */
	if (node->rustate == NULL)
	{
		WorkTableScan *plan = (WorkTableScan *) node->ss.ps.plan;
		EState	   *estate = node->ss.ps.state;
		ParamExecData *param;

		param = &(estate->es_param_exec_vals[plan->wtParam]);
		Assert(param->execPlan == NULL);
		Assert(!param->isnull);
		node->rustate = castNode(RecursiveUnionState, DatumGetPointer(param->value));
		Assert(node->rustate);

		/*
		 * 扫描元组类型（即我们预期在工作表中找到的行类型）与祖先
		 * RecursiveUnion 节点的结果行类型相同。注意，这依赖于
		 * RecursiveUnion 不允许投影的假设。
		 */
		ExecAssignScanType(&node->ss,
						   ExecGetResultType(&node->rustate->ps));

		/*
		 * 现在我们可以初始化投影信息。这必须在调用 ExecScan() 之前完成。
		 */
		ExecAssignScanProjectionInfo(&node->ss);
	}

	return ExecScan(&node->ss,
					(ExecScanAccessMtd) WorkTableScanNext,
					(ExecScanRecheckMtd) WorkTableScanRecheck);
}


/* ----------------------------------------------------------------
 * 		ExecInitWorkTableScan
 * ----------------------------------------------------------------
 */
WorkTableScanState *
ExecInitWorkTableScan(WorkTableScan *node, EState *estate, int eflags)
{
	WorkTableScanState *scanstate;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * WorkTableScan 不应有任何子节点。
	 */
	Assert(outerPlan(node) == NULL);
	Assert(innerPlan(node) == NULL);

	/*
	 * 为节点创建新的 WorkTableScanState
	 */
	scanstate = makeNode(WorkTableScanState);
	scanstate->ss.ps.plan = (Plan *) node;
	scanstate->ss.ps.state = estate;
	scanstate->ss.ps.ExecProcNode = ExecWorkTableScan;
	scanstate->rustate = NULL;	/* 我们稍后设置此项 */

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &scanstate->ss.ps);

	/*
	 * 元组表初始化
	 */
	ExecInitResultTypeTL(&scanstate->ss.ps);

	/* 指示返回类型尚未知晓 */
	scanstate->ss.ps.resultopsset = true;
	scanstate->ss.ps.resultopsfixed = false;

	ExecInitScanTupleSlot(estate, &scanstate->ss, NULL, &TTSOpsMinimalTuple, 0);

	/*
	 * 初始化子表达式
	 */
	scanstate->ss.ps.qual =
		ExecInitQual(node->scan.plan.qual, (PlanState *) scanstate);

	/*
	 * 暂不初始化投影信息，详见 ExecWorkTableScan()。
	 */

	return scanstate;
}

/* ----------------------------------------------------------------
 * 		ExecReScanWorkTableScan
 *
 * 		重新扫描关系。
 * ----------------------------------------------------------------
 */
void
ExecReScanWorkTableScan(WorkTableScanState *node)
{
	if (node->ss.ps.ps_ResultTupleSlot)
		ExecClearTuple(node->ss.ps.ps_ResultTupleSlot);

	ExecScanReScan(&node->ss);

	/* 如果尚未调用 ExecWorkTableScan，则无需（也无法）重新扫描 */
	if (node->rustate)
		tuplestore_rescan(node->rustate->working_table);
}
