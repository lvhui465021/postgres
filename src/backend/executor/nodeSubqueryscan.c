/*-------------------------------------------------------------------------
 *
 * nodeSubqueryscan.c
 * 	  用于扫描子查询（范围表中的子选择）的支持例程。
 *
 * 这与子链接（nodeSubplan.c）的差异恰好大到需要两套代码。应该考虑尝试
 * 统一这两种情况。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeSubqueryscan.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecSubqueryScan			扫描子查询。
 * 		ExecSubqueryNext			按顺序获取下一个元组。
 * 		ExecInitSubqueryScan		创建并初始化子查询扫描节点。
 * 		ExecEndSubqueryScan			释放已分配的任何存储空间。
 * 		ExecReScanSubqueryScan		重新扫描关系
 */
#include "postgres.h"

#include "executor/executor.h"
#include "executor/nodeSubqueryscan.h"

static TupleTableSlot *SubqueryNext(SubqueryScanState *node);

/* ----------------------------------------------------------------
 * 						扫描支持
 * ----------------------------------------------------------------
 */
/* ----------------------------------------------------------------
 * 		SubqueryNext
 *
 * 		这是 ExecSubqueryScan 的核心工作函数
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
SubqueryNext(SubqueryScanState *node)
{
	TupleTableSlot *slot;

	/*
	 * 从子查询中获取下一个元组。
	 */
	slot = ExecProcNode(node->subplan);

	/*
	 * 我们直接返回子计划的结果槽，而不是耗费额外的 CPU 周期去调用
	 * ExecCopySlot()。（我们自己的 ScanTupleSlot 仅用于 EvalPlanQual 复检。）
	 */
	return slot;
}

/*
 * SubqueryRecheck -- 在 EvalPlanQual 中复检元组的访问方法例程
 */
static bool
SubqueryRecheck(SubqueryScanState *node, TupleTableSlot *slot)
{
	/* 无需检查 */
	return true;
}

/* ----------------------------------------------------------------
 * 		ExecSubqueryScan(node)
 *
 * 		顺序扫描子查询并返回下一个符合条件的元组。我们调用 ExecScan() 例程，
 * 		并向其传入合适的访问方法函数。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecSubqueryScan(PlanState *pstate)
{
	SubqueryScanState *node = castNode(SubqueryScanState, pstate);

	return ExecScan(&node->ss,
					(ExecScanAccessMtd) SubqueryNext,
					(ExecScanRecheckMtd) SubqueryRecheck);
}

/* ----------------------------------------------------------------
 * 		ExecInitSubqueryScan
 * ----------------------------------------------------------------
 */
SubqueryScanState *
ExecInitSubqueryScan(SubqueryScan *node, EState *estate, int eflags)
{
	SubqueryScanState *subquerystate;

	/* 检查不支持的标志 */
	Assert(!(eflags & EXEC_FLAG_MARK));

	/* SubqueryScan 不应当有任何"普通"子节点 */
	Assert(outerPlan(node) == NULL);
	Assert(innerPlan(node) == NULL);

	/*
	 * 创建状态结构
	 */
	subquerystate = makeNode(SubqueryScanState);
	subquerystate->ss.ps.plan = (Plan *) node;
	subquerystate->ss.ps.state = estate;
	subquerystate->ss.ps.ExecProcNode = ExecSubqueryScan;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &subquerystate->ss.ps);

	/*
	 * 初始化子查询
	 */
	subquerystate->subplan = ExecInitNode(node->subplan, estate, eflags);

	/*
	 * 初始化扫描槽和类型（ExecAssignScanProjectionInfo 需要）
	 */
	ExecInitScanTupleSlot(estate, &subquerystate->ss,
						  ExecGetResultType(subquerystate->subplan),
						  ExecGetResultSlotOps(subquerystate->subplan, NULL),
						  0);

	/*
	 * 用作扫描元组的槽不是上面的槽（在 EPQ 之外），而是来自下方节点的槽。
	 */
	subquerystate->ss.ps.scanopsset = true;
	subquerystate->ss.ps.scanops = ExecGetResultSlotOps(subquerystate->subplan,
														&subquerystate->ss.ps.scanopsfixed);
	subquerystate->ss.ps.resultopsset = true;
	subquerystate->ss.ps.resultops = subquerystate->ss.ps.scanops;
	subquerystate->ss.ps.resultopsfixed = subquerystate->ss.ps.scanopsfixed;

	/*
	 * 初始化结果类型和投影。
	 */
	ExecInitResultTypeTL(&subquerystate->ss.ps);
	ExecAssignScanProjectionInfo(&subquerystate->ss);

	/*
	 * 初始化子表达式
	 */
	subquerystate->ss.ps.qual =
		ExecInitQual(node->scan.plan.qual, (PlanState *) subquerystate);

	return subquerystate;
}

/* ----------------------------------------------------------------
 * 		ExecEndSubqueryScan
 *
 * 		释放通过 C 例程分配的任何存储空间。
 * ----------------------------------------------------------------
 */
void
ExecEndSubqueryScan(SubqueryScanState *node)
{
	/*
	 * 关闭子查询
	 */
	ExecEndNode(node->subplan);
}

/* ----------------------------------------------------------------
 * 		ExecReScanSubqueryScan
 *
 * 		重新扫描关系。
 * ----------------------------------------------------------------
 */
void
ExecReScanSubqueryScan(SubqueryScanState *node)
{
	ExecScanReScan(&node->ss);

	/*
	 * ExecReScan 不了解我的子计划，因此我必须自己发出参数变更信号。这样也
	 * 正好，因为子计划有自己的内存上下文，其 chgParam 状态位于该上下文中。
	 */
	if (node->ss.ps.chgParam != NULL)
		UpdateChangedParamSet(node->subplan, node->ss.ps.chgParam);

	/*
	 * 如果子节点的 chgParam 不为空，则首次 ExecProcNode 会重新扫描该计划。
	 */
	if (node->subplan->chgParam == NULL)
		ExecReScan(node->subplan);
}
