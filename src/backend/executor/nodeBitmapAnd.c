/*-------------------------------------------------------------------------
 *
 * nodeBitmapAnd.c
 * 	  处理 BitmapAnd 节点的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeBitmapAnd.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecInitBitmapAnd	- 初始化 BitmapAnd 节点
 * 		MultiExecBitmapAnd	- 从节点检索结果位图
 * 		ExecEndBitmapAnd	- 关闭 BitmapAnd 节点
 * 		ExecReScanBitmapAnd - 重新扫描 BitmapAnd 节点
 *
 * 	 说明
 * 		BitmapAnd 节点不使用其左右子树，而是维护一个子计划列表，与 Append 节点非常相似。不过，其逻辑比 Append 简单得多，因为我们无需处理正向/反向执行。
 */

#include "postgres.h"

#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeBitmapAnd.h"
#include "nodes/tidbitmap.h"


/* ----------------------------------------------------------------
 * 		ExecBitmapAnd
 *
 * 		用于形式合规的存根函数
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecBitmapAnd(PlanState *pstate)
{
	elog(ERROR, "BitmapAnd node does not support ExecProcNode call convention");
	return NULL;
}

/* ----------------------------------------------------------------
 * 		ExecInitBitmapAnd
 *
 * 		启动 BitmapAnd 节点的所有子扫描。
 * ----------------------------------------------------------------
 */
BitmapAndState *
ExecInitBitmapAnd(BitmapAnd *node, EState *estate, int eflags)
{
	BitmapAndState *bitmapandstate = makeNode(BitmapAndState);
	PlanState **bitmapplanstates;
	int			nplans;
	int			i;
	ListCell   *l;
	Plan	   *initNode;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 初始化空的子计划状态向量
	 */
	nplans = list_length(node->bitmapplans);

	bitmapplanstates = (PlanState **) palloc0(nplans * sizeof(PlanState *));

	/*
	 * 为我们的 BitmapAnd 节点创建新的 BitmapAndState
	 */
	bitmapandstate->ps.plan = (Plan *) node;
	bitmapandstate->ps.state = estate;
	bitmapandstate->ps.ExecProcNode = ExecBitmapAnd;
	bitmapandstate->bitmapplans = bitmapplanstates;
	bitmapandstate->nplans = nplans;

	/*
	 * 对每个待执行的计划调用 ExecInitNode，并将结果保存到 "bitmapplanstates" 数组中。
	 */
	i = 0;
	foreach(l, node->bitmapplans)
	{
		initNode = (Plan *) lfirst(l);
		bitmapplanstates[i] = ExecInitNode(initNode, estate, eflags);
		i++;
	}

	/*
	 * 杂项初始化
	 *
	 * BitmapAnd 计划没有表达式上下文，因为它们从不调用 ExecQual 或 ExecProject。它们也不需要任何元组槽。
	 */

	return bitmapandstate;
}

/* ----------------------------------------------------------------
 * 	   MultiExecBitmapAnd
 * ----------------------------------------------------------------
 */
Node *
MultiExecBitmapAnd(BitmapAndState *node)
{
	PlanState **bitmapplans;
	int			nplans;
	int			i;
	TIDBitmap  *result = NULL;

	/* 必须提供我们自己的性能插桩支持 */
	if (node->ps.instrument)
		InstrStartNode(node->ps.instrument);

	/*
	 * 从节点获取信息
	 */
	bitmapplans = node->bitmapplans;
	nplans = node->nplans;

	/*
	 * 扫描所有子计划并对它们的结果位图执行按位与（AND）
	 */
	for (i = 0; i < nplans; i++)
	{
		PlanState  *subnode = bitmapplans[i];
		TIDBitmap  *subresult;

		subresult = (TIDBitmap *) MultiExecProcNode(subnode);

		if (!subresult || !IsA(subresult, TIDBitmap))
			elog(ERROR, "unrecognized result from subplan");

		if (result == NULL)
			result = subresult; /* 第一个子计划 */
		else
		{
			tbm_intersect(result, subresult);
			tbm_free(subresult);
		}

		/*
		 * 如果在任何阶段得到了完全为空的位图，就可以直接退出而无需评估其余子计划，因为继续执行 AND 不可能再改变结果。（注意：indxpath.c 按选择率对子计划排序这一事实应使这种情况更有可能发生。）
		 */
		if (tbm_is_empty(result))
			break;
	}

	if (result == NULL)
		elog(ERROR, "BitmapAnd doesn't support zero inputs");

	/* 必须提供我们自己的性能插桩支持 */
	if (node->ps.instrument)
		InstrStopNode(node->ps.instrument, 0 /* XXX */ );

	return (Node *) result;
}

/* ----------------------------------------------------------------
 * 		ExecEndBitmapAnd
 *
 * 		关闭 BitmapAnd 节点的子扫描。
 *
 * 		不返回任何有意义的值。
 * ----------------------------------------------------------------
 */
void
ExecEndBitmapAnd(BitmapAndState *node)
{
	PlanState **bitmapplans;
	int			nplans;
	int			i;

	/*
	 * 从节点获取信息
	 */
	bitmapplans = node->bitmapplans;
	nplans = node->nplans;

	/*
	 * 关闭每一个（已初始化的）子扫描
	 */
	for (i = 0; i < nplans; i++)
	{
		if (bitmapplans[i])
			ExecEndNode(bitmapplans[i]);
	}
}

void
ExecReScanBitmapAnd(BitmapAndState *node)
{
	int			i;

	for (i = 0; i < node->nplans; i++)
	{
		PlanState  *subnode = node->bitmapplans[i];

		/*
		 * ExecReScan 不了解我的子计划，因此我必须自己发送参数变更信号。
		 */
		if (node->ps.chgParam != NULL)
			UpdateChangedParamSet(subnode, node->ps.chgParam);

		/*
		 * 如果子节点的 chgParam 非空，则该计划将在首次 ExecProcNode 时重新扫描。
		 */
		if (subnode->chgParam == NULL)
			ExecReScan(subnode);
	}
}
