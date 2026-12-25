/*-------------------------------------------------------------------------
 *
 * nodeBitmapOr.c
 * 	  用于处理 BitmapOr 节点的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeBitmapOr.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecInitBitmapOr	- 初始化 BitmapOr 节点
 * 		MultiExecBitmapOr	- 从节点检索结果位图
 * 		ExecEndBitmapOr		- 关闭 BitmapOr 节点
 * 		ExecReScanBitmapOr	- 重新扫描 BitmapOr 节点
 *
 * 	 说明
 * 		BitmapOr 节点不使用其左子树和右子树，而是维护一个子计划列表，
 * 		非常类似 Append 节点。不过，由于无需处理正向/反向执行，其逻辑比
 * 		Append 简单得多。
 */

#include "postgres.h"

#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeBitmapOr.h"
#include "nodes/tidbitmap.h"
#include "miscadmin.h"


/* ----------------------------------------------------------------
 * 		ExecBitmapOr
 *
 * 		用于形式合规的桩函数
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecBitmapOr(PlanState *pstate)
{
	elog(ERROR, "BitmapOr node does not support ExecProcNode call convention");
	return NULL;
}

/* ----------------------------------------------------------------
 * 		ExecInitBitmapOr
 *
 * 		启动 BitmapOr 节点的所有子扫描。
 * ----------------------------------------------------------------
 */
BitmapOrState *
ExecInitBitmapOr(BitmapOr *node, EState *estate, int eflags)
{
	BitmapOrState *bitmaporstate = makeNode(BitmapOrState);
	PlanState **bitmapplanstates;
	int			nplans;
	int			i;
	ListCell   *l;
	Plan	   *initNode;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 设置空的子计划状态向量
	 */
	nplans = list_length(node->bitmapplans);

	bitmapplanstates = (PlanState **) palloc0(nplans * sizeof(PlanState *));

	/*
	 * 为我们的 BitmapOr 节点创建新的 BitmapOrState
	 */
	bitmaporstate->ps.plan = (Plan *) node;
	bitmaporstate->ps.state = estate;
	bitmaporstate->ps.ExecProcNode = ExecBitmapOr;
	bitmaporstate->bitmapplans = bitmapplanstates;
	bitmaporstate->nplans = nplans;

	/*
	 * 对要执行的每个计划调用 ExecInitNode，并将结果保存到数组
	 * "bitmapplanstates" 中。
	 */
	i = 0;
	foreach(l, node->bitmapplans)
	{
		initNode = (Plan *) lfirst(l);
		bitmapplanstates[i] = ExecInitNode(initNode, estate, eflags);
		i++;
	}

	/*
	 * 其他初始化
	 *
	 * BitmapOr 计划没有表达式上下文，因为它们从不调用 ExecQual 或
	 * ExecProject。它们也不需要任何元组槽。
	 */

	return bitmaporstate;
}

/* ----------------------------------------------------------------
 * 	   MultiExecBitmapOr
 * ----------------------------------------------------------------
 */
Node *
MultiExecBitmapOr(BitmapOrState *node)
{
	PlanState **bitmapplans;
	int			nplans;
	int			i;
	TIDBitmap  *result = NULL;

	/* 必须提供我们自己的插桩支持 */
	if (node->ps.instrument)
		InstrStartNode(node->ps.instrument);

	/*
	 * 从节点获取信息
	 */
	bitmapplans = node->bitmapplans;
	nplans = node->nplans;

	/*
	 * 扫描所有子计划并对它们的结果位图执行 OR 运算
	 */
	for (i = 0; i < nplans; i++)
	{
		PlanState  *subnode = bitmapplans[i];
		TIDBitmap  *subresult;

		/*
		 * 我们可以对 BitmapIndexScan 子节点进行特殊处理，以避免为每个子节点执行
		 * 显式的 tbm_union 步骤：只需向下传递当前结果位图，让子节点直接将结果
		 * OR 到其中。
		 */
		if (IsA(subnode, BitmapIndexScanState))
		{
			if (result == NULL) /* 第一个子计划 */
			{
				/* XXX 我们是否应该为此使用少于 work_mem 的内存？ */
				result = tbm_create(work_mem * (Size) 1024,
									((BitmapOr *) node->ps.plan)->isshared ?
									node->ps.state->es_query_dsa : NULL);
			}

			((BitmapIndexScanState *) subnode)->biss_result = result;

			subresult = (TIDBitmap *) MultiExecProcNode(subnode);

			if (subresult != result)
				elog(ERROR, "unrecognized result from subplan");
		}
		else
		{
			/* 标准实现 */
			subresult = (TIDBitmap *) MultiExecProcNode(subnode);

			if (!subresult || !IsA(subresult, TIDBitmap))
				elog(ERROR, "unrecognized result from subplan");

			if (result == NULL)
				result = subresult; /* 第一个子计划 */
			else
			{
				tbm_union(result, subresult);
				tbm_free(subresult);
			}
		}
	}

	/* 我们可以在这里返回一个空的结果集？ */
	if (result == NULL)
		elog(ERROR, "BitmapOr doesn't support zero inputs");

	/* 必须提供我们自己的插桩支持 */
	if (node->ps.instrument)
		InstrStopNode(node->ps.instrument, 0 /* XXX */ );

	return (Node *) result;
}

/* ----------------------------------------------------------------
 * 		ExecEndBitmapOr
 *
 * 		关闭 BitmapOr 节点的子扫描。
 *
 * 		不返回有意义的值。
 * ----------------------------------------------------------------
 */
void
ExecEndBitmapOr(BitmapOrState *node)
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
	 * 关闭每个（我们已初始化的）子扫描
	 */
	for (i = 0; i < nplans; i++)
	{
		if (bitmapplans[i])
			ExecEndNode(bitmapplans[i]);
	}
}

void
ExecReScanBitmapOr(BitmapOrState *node)
{
	int			i;

	for (i = 0; i < node->nplans; i++)
	{
		PlanState  *subnode = node->bitmapplans[i];

		/*
		 * ExecReScan 不知道我的子计划，因此我必须自己执行参数变更通知。
		 */
		if (node->ps.chgParam != NULL)
			UpdateChangedParamSet(subnode, node->ps.chgParam);

		/*
		 * 如果子节点的 chgParam 非 NULL，那么该计划将在首次 ExecProcNode 时被
		 * 重新扫描。
		 */
		if (subnode->chgParam == NULL)
			ExecReScan(subnode);
	}
}
