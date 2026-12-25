/*-------------------------------------------------------------------------
 *
 * nodeUnique.c
 * 	  在适当时处理查询去重的例程
 *
 * Unique 是一种非常简单的节点类型，仅从子计划产生的已排序元组流中
 * 过滤掉重复元组。它本质上是简化版的 Group：去重功能完全相同。
 * 但 Unique 不执行投影，也不进行过滤条件（qual）检查，因此在两者都
 * 不需要的情况下效率略高。（不过，这点节省是否值得维护两种计划节点
 * 类型，仍有待商榷。）
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeUnique.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecUnique		- 生成去重后的临时关系
 * 		ExecInitUnique	- 初始化节点及子节点
 * 		ExecEndUnique	- 关闭节点及子节点
 *
 * 说明
 * 		假定从子计划返回的元组按排序顺序到达。
 */

#include "postgres.h"

#include "executor/executor.h"
#include "executor/nodeUnique.h"
#include "miscadmin.h"


/* ----------------------------------------------------------------
 * 		ExecUnique
 * ----------------------------------------------------------------
 */
static TupleTableSlot *			/* 返回：一个元组或 NULL */
ExecUnique(PlanState *pstate)
{
	UniqueState *node = castNode(UniqueState, pstate);
	ExprContext *econtext = node->ps.ps_ExprContext;
	TupleTableSlot *resultTupleSlot;
	TupleTableSlot *slot;
	PlanState  *outerPlan;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 从节点获取信息
	 */
	outerPlan = outerPlanState(node);
	resultTupleSlot = node->ps.ps_ResultTupleSlot;

	/*
	 * 现在循环执行，仅返回不重复的元组。我们假定元组按排序顺序到达，
	 * 因此可以轻松检测重复项。每组只返回第一个元组。
	 */
	for (;;)
	{
		/*
		 * 从外层子计划获取一个元组
		 */
		slot = ExecProcNode(outerPlan);
		if (TupIsNull(slot))
		{
			/* 子计划已结束，因此我们完成处理 */
			ExecClearTuple(resultTupleSlot);
			return NULL;
		}

		/*
		 * 始终返回子计划的第一个元组。
		 */
		if (TupIsNull(resultTupleSlot))
			break;

		/*
		 * 否则测试新元组是否与上一个已返回的元组匹配。
		 * 如果匹配，则循环回去并从子计划获取另一个新元组。
		 */
		econtext->ecxt_innertuple = slot;
		econtext->ecxt_outertuple = resultTupleSlot;
		if (!ExecQualAndReset(node->eqfunction, econtext))
			break;
	}

	/*
	 * 我们得到了一个与先前保存的元组（如果有）不同的新元组。
	 * 将其保存并返回。我们必须复制它，因为源子计划不保证在获取
	 * 下一个源元组之后该源元组仍然可访问。
	 */
	return ExecCopySlot(resultTupleSlot, slot);
}

/* ----------------------------------------------------------------
 * 		ExecInitUnique
 *
 * 		初始化 Unique 节点状态结构及该节点的子计划。
 * ----------------------------------------------------------------
 */
UniqueState *
ExecInitUnique(Unique *node, EState *estate, int eflags)
{
	UniqueState *uniquestate;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 创建状态结构
	 */
	uniquestate = makeNode(UniqueState);
	uniquestate->ps.plan = (Plan *) node;
	uniquestate->ps.state = estate;
	uniquestate->ps.ExecProcNode = ExecUnique;

	/*
	 * 创建表达式上下文
	 */
	ExecAssignExprContext(estate, &uniquestate->ps);

	/*
	 * 然后初始化外层计划
	 */
	outerPlanState(uniquestate) = ExecInitNode(outerPlan(node), estate, eflags);

	/*
	 * 初始化结果槽和类型。Unique 节点不执行投影，因此按相应方式
	 * 初始化该节点的投影信息。
	 */
	ExecInitResultTupleSlotTL(&uniquestate->ps, &TTSOpsMinimalTuple);
	uniquestate->ps.ps_ProjInfo = NULL;

	/*
	 * 为内层循环预计算 fmgr 查找数据
	 */
	uniquestate->eqfunction =
		execTuplesMatchPrepare(ExecGetResultType(outerPlanState(uniquestate)),
							   node->numCols,
							   node->uniqColIdx,
							   node->uniqOperators,
							   node->uniqCollations,
							   &uniquestate->ps);

	return uniquestate;
}

/* ----------------------------------------------------------------
 * 		ExecEndUnique
 *
 * 		关闭子计划并释放为该节点分配的资源。
 * ----------------------------------------------------------------
 */
void
ExecEndUnique(UniqueState *node)
{
	ExecEndNode(outerPlanState(node));
}


void
ExecReScanUnique(UniqueState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	/* 必须清除结果元组，以便返回第一个输入元组 */
	ExecClearTuple(node->ps.ps_ResultTupleSlot);

	/*
	 * 如果子节点的 chgParam 不为 NULL，则计划会在首次调用
	 * ExecProcNode 时重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}
