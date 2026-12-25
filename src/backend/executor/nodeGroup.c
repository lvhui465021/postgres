/*-------------------------------------------------------------------------
 *
 * nodeGroup.c
 * 	  处理 group 节点（用于带 GROUP BY 子句的查询）的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * DESCRIPTION
 *	  The Group node is designed for handling queries with a GROUP BY clause.
 *	  Its outer plan must deliver tuples that are sorted in the order
 *	  specified by the grouping columns (ie. tuples from the same group are
 *	  consecutive).  That way, we just have to compare adjacent tuples to
 *	  locate group boundaries.
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeGroup.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeGroup.h"
#include "miscadmin.h"


/*
 * 	 ExecGroup -
 *
 * 		为每一组匹配的输入元组返回一个元组。
 */
static TupleTableSlot *
ExecGroup(PlanState *pstate)
{
	GroupState *node = castNode(GroupState, pstate);
	ExprContext *econtext;
	TupleTableSlot *firsttupleslot;
	TupleTableSlot *outerslot;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 从节点获取状态信息
	 */
	if (node->grp_done)
		return NULL;
	econtext = node->ss.ps.ps_ExprContext;

	/*
	 * ScanTupleSlot 保存每个分组（复制的）第一个元组。
	 */
	firsttupleslot = node->ss.ss_ScanTupleSlot;

	/*
	 * 这里不需要调用 ResetExprContext，因为 ExecQualAndReset() 会为每个
	 * 输入元组重置一次每元组内存上下文。
	 */

	/*
	 * 如果是首次执行，获取第一个输入元组并确定是否返回它。
	 */
	if (TupIsNull(firsttupleslot))
	{
		outerslot = ExecProcNode(outerPlanState(node));
		if (TupIsNull(outerslot))
		{
			/* 输入为空，因此不返回任何内容 */
			node->grp_done = true;
			return NULL;
		}
		/* 将元组复制到 firsttupleslot */
		ExecCopySlot(firsttupleslot, outerslot);

		/*
		 * 将其设置为 qual 测试与投影的输入。表达式将以 varno OUTER 访问该
		 * 输入元组。
		 */
		econtext->ecxt_outertuple = firsttupleslot;

		/*
		 * 检查 qual（HAVING 子句）；如果该分组不匹配，则忽略它并落入扫描循环。
		 */
		if (ExecQual(node->ss.ps.qual, econtext))
		{
			/*
			 * 使用第一个输入元组构造并返回投影元组。
			 */
			return ExecProject(node->ss.ps.ps_ProjInfo);
		}
		else
			InstrCountFiltered1(node, 1);
	}

	/*
	 * 此循环针对每个输入元组分组迭代一次。在循环开头，我们已处理完该分组
	 * 的第一个元组，现在需要扫描该分组的所有其余成员。
	 */
	for (;;)
	{
		/*
		 * 扫描属于该分组的所有剩余元组
		 */
		for (;;)
		{
			outerslot = ExecProcNode(outerPlanState(node));
			if (TupIsNull(outerslot))
			{
				/* 没有更多分组，因此我们已完成 */
				node->grp_done = true;
				return NULL;
			}

			/*
			 * 与第一个元组比较，查看此元组是否属于同一分组。若是，则忽略它并继续
			 * 扫描。
			 */
			econtext->ecxt_innertuple = firsttupleslot;
			econtext->ecxt_outertuple = outerslot;
			if (!ExecQualAndReset(node->eqfunction, econtext))
				break;
		}

		/*
		 * 我们已获得下一个输入分组的第一个元组。查看是否要返回它。
		 */
		/* 复制元组，将其设置为 qual 测试与投影的输入 */
		ExecCopySlot(firsttupleslot, outerslot);
		econtext->ecxt_outertuple = firsttupleslot;

		/*
		 * 检查 qual（HAVING 子句）；如果该分组不匹配，则忽略它并循环回去扫描
		 * 该分组的其余部分。
		 */
		if (ExecQual(node->ss.ps.qual, econtext))
		{
			/*
			 * 使用第一个输入元组构造并返回投影元组。
			 */
			return ExecProject(node->ss.ps.ps_ProjInfo);
		}
		else
			InstrCountFiltered1(node, 1);
	}
}

/* -----------------
 * ExecInitGroup
 *
 * 	为规划器生成的 group 节点创建运行时信息，并初始化其外层子树
 * -----------------
 */
GroupState *
ExecInitGroup(Group *node, EState *estate, int eflags)
{
	GroupState *grpstate;
	const TupleTableSlotOps *tts_ops;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 创建状态结构体
	 */
	grpstate = makeNode(GroupState);
	grpstate->ss.ps.plan = (Plan *) node;
	grpstate->ss.ps.state = estate;
	grpstate->ss.ps.ExecProcNode = ExecGroup;
	grpstate->grp_done = false;

	/*
	 * 创建表达式上下文
	 */
	ExecAssignExprContext(estate, &grpstate->ss.ps);

	/*
	 * 初始化子节点
	 */
	outerPlanState(grpstate) = ExecInitNode(outerPlan(node), estate, eflags);

	/*
	 * 初始化扫描槽和类型。
	 */
	tts_ops = ExecGetResultSlotOps(outerPlanState(&grpstate->ss), NULL);
	ExecCreateScanSlotFromOuterPlan(estate, &grpstate->ss, tts_ops);

	/*
	 * 初始化结果槽、类型和投影。
	 */
	ExecInitResultTupleSlotTL(&grpstate->ss.ps, &TTSOpsVirtual);
	ExecAssignProjectionInfo(&grpstate->ss.ps, NULL);

	/*
	 * 初始化子表达式
	 */
	grpstate->ss.ps.qual =
		ExecInitQual(node->plan.qual, (PlanState *) grpstate);

	/*
	 * 为内层循环预计算 fmgr 查找数据
	 */
	grpstate->eqfunction =
		execTuplesMatchPrepare(ExecGetResultType(outerPlanState(grpstate)),
							   node->numCols,
							   node->grpColIdx,
							   node->grpOperators,
							   node->grpCollations,
							   &grpstate->ss.ps);

	return grpstate;
}

/* ------------------------
 * 		ExecEndGroup(node)
 *
 * -----------------------
 */
void
ExecEndGroup(GroupState *node)
{
	PlanState  *outerPlan;

	outerPlan = outerPlanState(node);
	ExecEndNode(outerPlan);
}

void
ExecReScanGroup(GroupState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	node->grp_done = false;
	/* 必须清除第一个元组 */
	ExecClearTuple(node->ss.ss_ScanTupleSlot);

	/*
	 * 如果子节点的 chgParam 不为 NULL，则计划会在首次调用
	 * ExecProcNode 时重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}
