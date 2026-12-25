/*-------------------------------------------------------------------------
 *
 * nodeResult.c
 * 	  对需要特殊代码的常量节点的支持。
 *
 * 描述
 *
 * 		Result 节点用于不扫描任何关系的查询。此类查询的示例包括：
 *
 * 				select 1 * 2
 *
 * 				insert into emp values ('mike', 15000)
 *
 * 		（请记住，在 INSERT 或 UPDATE 中，我们需要一棵用于生成新行的计划树。）
 *
 * 		Result 节点也用于优化带有常量过滤条件（即不依赖于扫描数据的 qual）的查询，例如：
 *
 * 				select * from emp where 2 > 1
 *
 * 		在这种情况下，生成的计划为：
 *
 * 						Result	(带 2 > 1 过滤条件)
 * 						/
 * 				   SeqScan (emp.*)
 *
 * 		在运行期，Result 节点仅对常量过滤条件求值一次，在 EXPLAIN 中显示为 One-Time Filter。如果结果为 false，就可以在不运行受控计划的情况下直接返回空结果集。如果为 true，则正常运行受控计划并返回结果。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeResult.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "executor/executor.h"
#include "executor/nodeResult.h"
#include "miscadmin.h"


/* ----------------------------------------------------------------
 * 		ExecResult(node)
 *
 * 		从外层计划返回满足限定条件子句的元组。由于绝不会规划带有右子树的 Result 节点，我们（暂时）完全忽略右子树。-cim 10/7/89
 *
 * 		仅包含常量子句的限定条件会在进行任何处理之前首先检查。如果不满足常量限定条件，则始终返回 'nil'。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecResult(PlanState *pstate)
{
	ResultState *node = castNode(ResultState, pstate);
	TupleTableSlot *outerTupleSlot;
	PlanState  *outerPlan;
	ExprContext *econtext;

	CHECK_FOR_INTERRUPTS();

	econtext = node->ps.ps_ExprContext;

	/*
	 * 如果尚未检查，则检查诸如 (2 > 1) 之类的常量限定条件
	 */
	if (node->rs_checkqual)
	{
		bool		qualResult = ExecQual(node->resconstantqual, econtext);

		node->rs_checkqual = false;
		if (!qualResult)
		{
			node->rs_done = true;
			return NULL;
		}
	}

	/*
	 * 重置每元组内存上下文，以释放在上一个元组周期中分配的所有表达式求值存储。
	 */
	ResetExprContext(econtext);

	/*
	 * 如果 rs_done 为 true，说明我们被要求返回一个常量元组且在上次调用 ExecResult() 时已经返回过了，或者我们未能通过常量过滤条件检查。无论哪种情况，现在都已完成。
	 */
	if (!node->rs_done)
	{
		outerPlan = outerPlanState(node);

		if (outerPlan != NULL)
		{
			/*
			 * 从外层计划检索元组，直到没有更多元组。
			 */
			outerTupleSlot = ExecProcNode(outerPlan);

			if (TupIsNull(outerTupleSlot))
				return NULL;

			/*
			 * 准备计算投影表达式，它们将期望以 varno OUTER 的形式访问输入元组。
			 */
			econtext->ecxt_outertuple = outerTupleSlot;
		}
		else
		{
			/*
			 * 如果没有外层计划，那么我们只是从常量目标列表生成结果。仅执行一次。
			 */
			node->rs_done = true;
		}

		/* 使用 ExecProject() 构建结果元组并返回 */
		return ExecProject(node->ps.ps_ProjInfo);
	}

	return NULL;
}

/* ----------------------------------------------------------------
 * 		ExecResultMarkPos
 * ----------------------------------------------------------------
 */
void
ExecResultMarkPos(ResultState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	if (outerPlan != NULL)
		ExecMarkPos(outerPlan);
	else
		elog(DEBUG2, "Result nodes do not support mark/restore");
}

/* ----------------------------------------------------------------
 * 		ExecResultRestrPos
 * ----------------------------------------------------------------
 */
void
ExecResultRestrPos(ResultState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	if (outerPlan != NULL)
		ExecRestrPos(outerPlan);
	else
		elog(ERROR, "Result nodes do not support mark/restore");
}

/* ----------------------------------------------------------------
 * 		ExecInitResult
 *
 * 		为规划器生成的 Result 节点创建运行期状态信息，并初始化外层关系（子节点）。
 * ----------------------------------------------------------------
 */
ResultState *
ExecInitResult(Result *node, EState *estate, int eflags)
{
	ResultState *resstate;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_MARK | EXEC_FLAG_BACKWARD)) ||
		   outerPlan(node) != NULL);

	/*
	 * 创建状态结构体
	 */
	resstate = makeNode(ResultState);
	resstate->ps.plan = (Plan *) node;
	resstate->ps.state = estate;
	resstate->ps.ExecProcNode = ExecResult;

	resstate->rs_done = false;
	resstate->rs_checkqual = (node->resconstantqual != NULL);

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &resstate->ps);

	/*
	 * 初始化子节点
	 */
	outerPlanState(resstate) = ExecInitNode(outerPlan(node), estate, eflags);

	/*
	 * 我们不使用内层计划
	 */
	Assert(innerPlan(node) == NULL);

	/*
	 * 初始化结果槽、类型和投影。
	 */
	ExecInitResultTupleSlotTL(&resstate->ps, &TTSOpsVirtual);
	ExecAssignProjectionInfo(&resstate->ps, NULL);

	/*
	 * 初始化子表达式
	 */
	resstate->ps.qual =
		ExecInitQual(node->plan.qual, (PlanState *) resstate);
	resstate->resconstantqual =
		ExecInitQual((List *) node->resconstantqual, (PlanState *) resstate);

	return resstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndResult
 *
 * 		释放通过 C 例程分配的存储
 * ----------------------------------------------------------------
 */
void
ExecEndResult(ResultState *node)
{
	/*
	 * 关闭子计划
	 */
	ExecEndNode(outerPlanState(node));
}

void
ExecReScanResult(ResultState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	node->rs_done = false;
	node->rs_checkqual = (node->resconstantqual != NULL);

	/*
	 * 如果子节点的 chgParam 非空，则该计划将在首次 ExecProcNode 时重新扫描。
	 */
	if (outerPlan && outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}
