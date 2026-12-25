/*-------------------------------------------------------------------------
 *
 * nodeTidrangescan.c
 * 	  用于支持关系的 TID 范围扫描的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeTidrangescan.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/relscan.h"
#include "access/sysattr.h"
#include "access/tableam.h"
#include "catalog/pg_operator.h"
#include "executor/execParallel.h"
#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeTidrangescan.h"
#include "nodes/nodeFuncs.h"
#include "utils/rel.h"


/*
 * 只需检查 varattno 即可识别 CTID 变量，因为关系扫描过滤条件中的任何 Var
 * 都必然属于我们的表。（即使它是引用其他表 CTID 的参数化扫描，到此处时
 * 另一张表的 Var 也已经变成了 Param。）
 */
#define IsCTIDVar(node)  \
	((node) != NULL && \
	 IsA((node), Var) && \
	 ((Var *) (node))->varattno == SelfItemPointerAttributeNumber)

typedef enum
{
	TIDEXPR_UPPER_BOUND,
	TIDEXPR_LOWER_BOUND,
} TidExprType;

/* 扫描的范围上界或下界 */
typedef struct TidOpExpr
{
	TidExprType exprtype;		/* 操作类型；下界或上界 */
	ExprState  *exprstate;		/* 生成 TID 的子表达式对应的 ExprState */
	bool		inclusive;		/* 操作是否包含边界 */
} TidOpExpr;

/*
 * 对于给定的 'expr'，结合该表达式的操作符和操作数顺序，构建并返回一个
 * 合适的 TidOpExpr。
 */
static TidOpExpr *
MakeTidOpExpr(OpExpr *expr, TidRangeScanState *tidstate)
{
	Node	   *arg1 = get_leftop((Expr *) expr);
	Node	   *arg2 = get_rightop((Expr *) expr);
	ExprState  *exprstate = NULL;
	bool		invert = false;
	TidOpExpr  *tidopexpr;

	if (IsCTIDVar(arg1))
		exprstate = ExecInitExpr((Expr *) arg2, &tidstate->ss.ps);
	else if (IsCTIDVar(arg2))
	{
		exprstate = ExecInitExpr((Expr *) arg1, &tidstate->ss.ps);
		invert = true;
	}
	else
		elog(ERROR, "could not identify CTID variable");

	tidopexpr = palloc_object(TidOpExpr);
	tidopexpr->inclusive = false;	/* 目前如此 */

	switch (expr->opno)
	{
		case TIDLessEqOperator:
			tidopexpr->inclusive = true;
			pg_fallthrough;
		case TIDLessOperator:
			tidopexpr->exprtype = invert ? TIDEXPR_LOWER_BOUND : TIDEXPR_UPPER_BOUND;
			break;
		case TIDGreaterEqOperator:
			tidopexpr->inclusive = true;
			pg_fallthrough;
		case TIDGreaterOperator:
			tidopexpr->exprtype = invert ? TIDEXPR_UPPER_BOUND : TIDEXPR_LOWER_BOUND;
			break;
		default:
			elog(ERROR, "could not identify CTID operator");
	}

	tidopexpr->exprstate = exprstate;

	return tidopexpr;
}

/*
 * 提取生成待搜索 TID 的过滤子表达式，如果它们是普通表达式，则将其编译为
 * ExprState。
 */
static void
TidExprListCreate(TidRangeScanState *tidrangestate)
{
	TidRangeScan *node = (TidRangeScan *) tidrangestate->ss.ps.plan;
	List	   *tidexprs = NIL;
	ListCell   *l;

	foreach(l, node->tidrangequals)
	{
		OpExpr	   *opexpr = lfirst(l);
		TidOpExpr  *tidopexpr;

		if (!IsA(opexpr, OpExpr))
			elog(ERROR, "could not identify CTID expression");

		tidopexpr = MakeTidOpExpr(opexpr, tidrangestate);
		tidexprs = lappend(tidexprs, tidopexpr);
	}

	tidrangestate->trss_tidexprs = tidexprs;
}

/* ----------------------------------------------------------------
 * 		TidRangeEval
 *
 * 		通过求值 node->trss_tidexprs 来计算并设置节点要扫描的块和偏移量范围。
 * 		如果检测到该范围不可能包含任何元组，则返回 false。如果该范围可能
 * 		包含元组，则返回 true。我们不费心验证 trss_mintid 是否小于或等于
 * 		trss_maxtid，因为 scan_set_tidrange() 表访问方法函数会处理这一点。
 * ----------------------------------------------------------------
 */
static bool
TidRangeEval(TidRangeScanState *node)
{
	ExprContext *econtext = node->ss.ps.ps_ExprContext;
	ItemPointerData lowerBound;
	ItemPointerData upperBound;
	ListCell   *l;

	/*
	 * 将上下界设为 ItemPointer 类型取值范围的绝对极限。下面我们将通过检查
	 * TidOpExpr 来尝试缩小任一侧的范围。
	 */
	ItemPointerSet(&lowerBound, 0, 0);
	ItemPointerSet(&upperBound, InvalidBlockNumber, PG_UINT16_MAX);

	foreach(l, node->trss_tidexprs)
	{
		TidOpExpr  *tidopexpr = (TidOpExpr *) lfirst(l);
		ItemPointer itemptr;
		bool		isNull;

		/* 求值此边界。 */
		itemptr = (ItemPointer)
			DatumGetPointer(ExecEvalExprSwitchContext(tidopexpr->exprstate,
													  econtext,
													  &isNull));

		/* 如果边界为 NULL，则*没有任何东西*匹配该过滤条件。 */
		if (isNull)
			return false;

		if (tidopexpr->exprtype == TIDEXPR_LOWER_BOUND)
		{
			ItemPointerData lb;

			ItemPointerCopy(itemptr, &lb);

			/*
			 * 将非闭区间边界规范化为闭区间边界。这里得到的 ItemPointer 可能不是有效
			 * 的项指针。
			 */
			if (!tidopexpr->inclusive)
				ItemPointerInc(&lb);

			/* 检查我们是否可以使用此过滤条件缩小范围 */
			if (ItemPointerCompare(&lb, &lowerBound) > 0)
				ItemPointerCopy(&lb, &lowerBound);
		}

		else if (tidopexpr->exprtype == TIDEXPR_UPPER_BOUND)
		{
			ItemPointerData ub;

			ItemPointerCopy(itemptr, &ub);

			/*
			 * 将非闭区间边界规范化为闭区间边界。这里得到的 ItemPointer 可能不是有效
			 * 的项指针。
			 */
			if (!tidopexpr->inclusive)
				ItemPointerDec(&ub);

			/* 检查我们是否可以使用此过滤条件缩小范围 */
			if (ItemPointerCompare(&ub, &upperBound) < 0)
				ItemPointerCopy(&ub, &upperBound);
		}
	}

	ItemPointerCopy(&lowerBound, &node->trss_mintid);
	ItemPointerCopy(&upperBound, &node->trss_maxtid);

	return true;
}

/* ----------------------------------------------------------------
 * 		TidRangeNext
 *
 * 		使用 TidRangeScanState 信息中的 TID，从 TidRangeScan 节点的
 * 		currentRelation 中获取一个元组。
 *
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
TidRangeNext(TidRangeScanState *node)
{
	TableScanDesc scandesc;
	EState	   *estate;
	ScanDirection direction;
	TupleTableSlot *slot;

	/*
	 * 从 TID 扫描节点提取必要信息
	 */
	scandesc = node->ss.ss_currentScanDesc;
	estate = node->ss.ps.state;
	slot = node->ss.ss_ScanTupleSlot;
	direction = estate->es_direction;

	if (!node->trss_inScan)
	{
		/* 首次进入，计算要扫描的 TID 范围 */
		if (!TidRangeEval(node))
			return NULL;

		if (scandesc == NULL)
		{
			uint32		flags = SO_NONE;

			if (ScanRelIsReadOnly(&node->ss))
				flags |= SO_HINT_REL_READ_ONLY;

			if (estate->es_instrument & INSTRUMENT_IO)
				flags |= SO_SCAN_INSTRUMENT;

			scandesc = table_beginscan_tidrange(node->ss.ss_currentRelation,
												estate->es_snapshot,
												&node->trss_mintid,
												&node->trss_maxtid,
												flags);
			node->ss.ss_currentScanDesc = scandesc;
		}
		else
		{
			/* 使用更新后的 TID 范围重新扫描 */
			table_rescan_tidrange(scandesc, &node->trss_mintid,
								  &node->trss_maxtid);
		}

		node->trss_inScan = true;
	}

	/* 获取下一个元组。 */
	if (!table_scan_getnextslot_tidrange(scandesc, direction, slot))
	{
		node->trss_inScan = false;
		ExecClearTuple(slot);
	}

	return slot;
}

/*
 * TidRangeRecheck -- 在 EvalPlanQual 中复检元组的访问方法例程
 */
static bool
TidRangeRecheck(TidRangeScanState *node, TupleTableSlot *slot)
{
	if (!TidRangeEval(node))
		return false;

	Assert(ItemPointerIsValid(&slot->tts_tid));

	/* 复检 ctid 是否仍在范围内 */
	if (ItemPointerCompare(&slot->tts_tid, &node->trss_mintid) < 0 ||
		ItemPointerCompare(&slot->tts_tid, &node->trss_maxtid) > 0)
		return false;

	return true;
}

/* ----------------------------------------------------------------
 * 		ExecTidRangeScan(node)
 *
 * 		使用 TID 扫描关系并返回下一个符合条件的元组。我们调用 ExecScan()
 * 		例程，并向其传入合适的访问方法函数。
 *
 * 		前提条件：
 * 		  -- AMI 维护的"游标"停留在先前返回的元组上。
 *
 * 		初始状态：
 * 		  -- 指定的表关系已打开用于 TID 范围扫描。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecTidRangeScan(PlanState *pstate)
{
	TidRangeScanState *node = castNode(TidRangeScanState, pstate);

	return ExecScan(&node->ss,
					(ExecScanAccessMtd) TidRangeNext,
					(ExecScanRecheckMtd) TidRangeRecheck);
}

/* ----------------------------------------------------------------
 * 		ExecReScanTidRangeScan(node) —— 重新扫描 TID 范围扫描节点
 * ----------------------------------------------------------------
 */
void
ExecReScanTidRangeScan(TidRangeScanState *node)
{
	/* 将扫描标记为未在进行中，并将 TID 范围列表标记为尚未计算 */
	node->trss_inScan = false;

	/*
	 * 我们必须等到 TidRangeNext 时再调用 table_rescan_tidrange。
	 */
	ExecScanReScan(&node->ss);
}

/* ----------------------------------------------------------------
 * 		ExecEndTidRangeScan
 *
 * 		释放通过 C 例程分配的任何存储空间。
 * 		不返回任何内容。
 * ----------------------------------------------------------------
 */
void
ExecEndTidRangeScan(TidRangeScanState *node)
{
	TableScanDesc scan = node->ss.ss_currentScanDesc;

	/* 将本进程的 IO 统计信息收集到共享统计信息中 */
	if (node->trss_sinstrument != NULL && IsParallelWorker())
	{
		TidRangeScanInstrumentation *si;

		Assert(ParallelWorkerNumber < node->trss_sinstrument->num_workers);
		si = &node->trss_sinstrument->sinstrument[ParallelWorkerNumber];

		if (scan && scan->rs_instrument)
		{
			AccumulateIOStats(&si->stats.io, &scan->rs_instrument->io);
		}
	}

	if (scan != NULL)
		table_endscan(scan);
}

/* ----------------------------------------------------------------
 * 		ExecInitTidRangeScan
 *
 * 		初始化 TID 范围扫描的状态信息、创建扫描键，并打开扫描关系。
 *
 * 		参数：
 * 		  node：规划器生成的 TidRangeScan 节点。
 * 		  estate：在 InitPlan 中初始化的执行状态。
 * ----------------------------------------------------------------
 */
TidRangeScanState *
ExecInitTidRangeScan(TidRangeScan *node, EState *estate, int eflags)
{
	TidRangeScanState *tidrangestate;
	Relation	currentRelation;

	/*
	 * 创建状态结构
	 */
	tidrangestate = makeNode(TidRangeScanState);
	tidrangestate->ss.ps.plan = (Plan *) node;
	tidrangestate->ss.ps.state = estate;
	tidrangestate->ss.ps.ExecProcNode = ExecTidRangeScan;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &tidrangestate->ss.ps);

	/*
	 * 将扫描标记为未在进行中，并将 TID 范围标记为尚未计算
	 */
	tidrangestate->trss_inScan = false;

	/*
	 * 打开扫描关系
	 */
	currentRelation = ExecOpenScanRelation(estate, node->scan.scanrelid, eflags);

	tidrangestate->ss.ss_currentRelation = currentRelation;
	tidrangestate->ss.ss_currentScanDesc = NULL;	/* 此处不做表扫描 */

	/*
	 * 从关系描述符中获取扫描类型。
	 */
	ExecInitScanTupleSlot(estate, &tidrangestate->ss,
						  RelationGetDescr(currentRelation),
						  table_slot_callbacks(currentRelation),
						  TTS_FLAG_OBEYS_NOT_NULL_CONSTRAINTS);

	/*
	 * 初始化结果类型和投影。
	 */
	ExecInitResultTypeTL(&tidrangestate->ss.ps);
	ExecAssignScanProjectionInfo(&tidrangestate->ss);

	/*
	 * 初始化子表达式
	 */
	tidrangestate->ss.ps.qual =
		ExecInitQual(node->scan.plan.qual, (PlanState *) tidrangestate);

	TidExprListCreate(tidrangestate);

	/*
	 * 全部完成。
	 */
	return tidrangestate;
}

/* ----------------------------------------------------------------
 * 						并行扫描支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		ExecTidRangeScanEstimate
 *
 * 		计算我们在并行查询 DSM 中所需的空间大小，并将我们的需求告知
 * 		pcxt->estimator。
 * ----------------------------------------------------------------
 */
void
ExecTidRangeScanEstimate(TidRangeScanState *node, ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;

	node->trss_pscanlen =
		table_parallelscan_estimate(node->ss.ss_currentRelation,
									estate->es_snapshot);
	shm_toc_estimate_chunk(&pcxt->estimator, node->trss_pscanlen);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/* ----------------------------------------------------------------
 * 		ExecTidRangeScanInitializeDSM
 *
 * 		设置并行 TID 范围扫描描述符。
 * ----------------------------------------------------------------
 */
void
ExecTidRangeScanInitializeDSM(TidRangeScanState *node, ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;
	ParallelTableScanDesc pscan;
	uint32		flags = SO_NONE;

	if (ScanRelIsReadOnly(&node->ss))
		flags |= SO_HINT_REL_READ_ONLY;

	if (estate->es_instrument & INSTRUMENT_IO)
		flags |= SO_SCAN_INSTRUMENT;

	pscan = shm_toc_allocate(pcxt->toc, node->trss_pscanlen);
	table_parallelscan_initialize(node->ss.ss_currentRelation,
								  pscan,
								  estate->es_snapshot);
	shm_toc_insert(pcxt->toc, node->ss.ps.plan->plan_node_id, pscan);
	node->ss.ss_currentScanDesc =
		table_beginscan_parallel_tidrange(node->ss.ss_currentRelation,
										  pscan, flags);
}

/* ----------------------------------------------------------------
 * 		ExecTidRangeScanReInitializeDSM
 *
 * 		在开始新一轮扫描之前重置共享状态。
 * ----------------------------------------------------------------
 */
void
ExecTidRangeScanReInitializeDSM(TidRangeScanState *node,
								ParallelContext *pcxt)
{
	ParallelTableScanDesc pscan;

	pscan = node->ss.ss_currentScanDesc->rs_parallel;
	table_parallelscan_reinitialize(node->ss.ss_currentRelation, pscan);
}

/* ----------------------------------------------------------------
 * 		ExecTidRangeScanInitializeWorker
 *
 * 		从 TOC 中将相关信息复制到 planstate。
 * ----------------------------------------------------------------
 */
void
ExecTidRangeScanInitializeWorker(TidRangeScanState *node,
								 ParallelWorkerContext *pwcxt)
{
	ParallelTableScanDesc pscan;
	uint32		flags = SO_NONE;

	if (ScanRelIsReadOnly(&node->ss))
		flags |= SO_HINT_REL_READ_ONLY;

	if (node->ss.ps.state->es_instrument & INSTRUMENT_IO)
		flags |= SO_SCAN_INSTRUMENT;

	pscan = shm_toc_lookup(pwcxt->toc, node->ss.ps.plan->plan_node_id, false);
	node->ss.ss_currentScanDesc =
		table_beginscan_parallel_tidrange(node->ss.ss_currentRelation,
										  pscan, flags);
}

/*
 * 计算共享统计信息所需的空间大小，并告知 pcxt->estimator。
 */
void
ExecTidRangeScanInstrumentEstimate(TidRangeScanState *node,
								   ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;
	Size		size;

	if ((estate->es_instrument & INSTRUMENT_IO) == 0 || pcxt->nworkers == 0)
		return;

	size = add_size(offsetof(SharedTidRangeScanInstrumentation, sinstrument),
					mul_size(pcxt->nworkers, sizeof(TidRangeScanInstrumentation)));

	shm_toc_estimate_chunk(&pcxt->estimator, size);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/*
 * 设置并行扫描统计信息。
 */
void
ExecTidRangeScanInstrumentInitDSM(TidRangeScanState *node,
								  ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;
	SharedTidRangeScanInstrumentation *sinstrument;
	Size		size;

	if ((estate->es_instrument & INSTRUMENT_IO) == 0 || pcxt->nworkers == 0)
		return;

	size = add_size(offsetof(SharedTidRangeScanInstrumentation, sinstrument),
					mul_size(pcxt->nworkers, sizeof(TidRangeScanInstrumentation)));
	sinstrument = shm_toc_allocate(pcxt->toc, size);
	memset(sinstrument, 0, size);
	sinstrument->num_workers = pcxt->nworkers;
	shm_toc_insert(pcxt->toc,
				   node->ss.ps.plan->plan_node_id +
				   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
				   sinstrument);
	node->trss_sinstrument = sinstrument;
}

/*
 * 查找并保存共享统计信息的位置。
 */
void
ExecTidRangeScanInstrumentInitWorker(TidRangeScanState *node,
									 ParallelWorkerContext *pwcxt)
{
	EState	   *estate = node->ss.ps.state;

	if ((estate->es_instrument & INSTRUMENT_IO) == 0)
		return;

	node->trss_sinstrument = shm_toc_lookup(pwcxt->toc,
											node->ss.ps.plan->plan_node_id +
											PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
											false);
}

/*
 * 将扫描统计信息从 DSM 传输到私有内存。
 */
void
ExecTidRangeScanRetrieveInstrumentation(TidRangeScanState *node)
{
	SharedTidRangeScanInstrumentation *sinstrument = node->trss_sinstrument;
	Size		size;

	if (sinstrument == NULL)
		return;

	size = offsetof(SharedTidRangeScanInstrumentation, sinstrument)
		+ sinstrument->num_workers * sizeof(TidRangeScanInstrumentation);

	node->trss_sinstrument = palloc(size);
	memcpy(node->trss_sinstrument, sinstrument, size);
}
