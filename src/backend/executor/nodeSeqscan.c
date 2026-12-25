/*-------------------------------------------------------------------------
 *
 * nodeSeqscan.c
 * 	  用于关系顺序扫描的支持例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeSeqscan.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecSeqScan				顺序扫描关系。
 * 		ExecSeqNext				按顺序检索下一个元组。
 * 		ExecInitSeqScan			创建并初始化 seqscan 节点。
 * 		ExecEndSeqScan			释放所有已分配的存储空间。
 * 		ExecReScanSeqScan		重新扫描关系
 *
 * 		ExecSeqScanEstimate		估算并行扫描所需的 DSM 空间
 * 		ExecSeqScanInitializeDSM 初始化并行扫描的 DSM
 * 		ExecSeqScanReInitializeDSM 为新一轮并行扫描重新初始化 DSM
 * 		ExecSeqScanInitializeWorker 在并行工作进程中附着到 DSM 信息
 */
#include "postgres.h"

#include "access/relscan.h"
#include "access/tableam.h"
#include "executor/execParallel.h"
#include "executor/execScan.h"
#include "executor/executor.h"
#include "executor/nodeSeqscan.h"
#include "utils/rel.h"

static TupleTableSlot *SeqNext(SeqScanState *node);

/* ----------------------------------------------------------------
 * 						扫描支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		SeqNext
 *
 * 		这是 ExecSeqScan 的主力函数
 * ----------------------------------------------------------------
 */
static pg_always_inline TupleTableSlot *
SeqNext(SeqScanState *node)
{
	TableScanDesc scandesc;
	EState	   *estate;
	ScanDirection direction;
	TupleTableSlot *slot;

	/*
	 * 从 estate 和扫描状态获取信息
	 */
	scandesc = node->ss.ss_currentScanDesc;
	estate = node->ss.ps.state;
	direction = estate->es_direction;
	slot = node->ss.ss_ScanTupleSlot;

	if (scandesc == NULL)
	{
		uint32		flags = SO_NONE;

		if (ScanRelIsReadOnly(&node->ss))
			flags |= SO_HINT_REL_READ_ONLY;

		if (estate->es_instrument & INSTRUMENT_IO)
			flags |= SO_SCAN_INSTRUMENT;

		/*
		 * 如果扫描不是并行的，或者我们正在串行执行原本规划为并行的扫描，
		 * 就会到达这里。
		 */
		scandesc = table_beginscan(node->ss.ss_currentRelation,
								   estate->es_snapshot,
								   0, NULL, flags);
		node->ss.ss_currentScanDesc = scandesc;
	}

	/*
	 * 从表中获取下一个元组
	 */
	if (table_scan_getnextslot(scandesc, direction, slot))
		return slot;
	return NULL;
}

/*
 * SeqRecheck -- 用于在 EvalPlanQual 中重新检查元组的访问方法例程
 */
static pg_always_inline bool
SeqRecheck(SeqScanState *node, TupleTableSlot *slot)
{
	/*
	 * 注意，与 IndexScan 不同，SeqScan 从不在 heap_beginscan 中使用键
	 * （这非常糟糕） - 因此这里我们不检查键是否正常。
	 */
	return true;
}

/* ----------------------------------------------------------------
 * 		ExecSeqScan(node)
 *
 * 		顺序扫描关系并返回下一个符合条件的元组。当没有 es_epq_active、
 * 		没有 qual 且没有投影时使用此变体。将这些参数作为 const-NULL 传递给
 * 		ExecScanExtended，可使编译器消除通常对它们求值所需的额外代码。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecSeqScan(PlanState *pstate)
{
	SeqScanState *node = castNode(SeqScanState, pstate);

	Assert(pstate->state->es_epq_active == NULL);
	Assert(pstate->qual == NULL);
	Assert(pstate->ps_ProjInfo == NULL);

	return ExecScanExtended(&node->ss,
							(ExecScanAccessMtd) SeqNext,
							(ExecScanRecheckMtd) SeqRecheck,
							NULL,
							NULL,
							NULL);
}

/*
 * 需要求值 qual 时的 ExecSeqScan() 变体。
 */
static TupleTableSlot *
ExecSeqScanWithQual(PlanState *pstate)
{
	SeqScanState *node = castNode(SeqScanState, pstate);

	/*
	 * 对 != NULL 测试使用 pg_assume()，以使编译器意识到在 ExecScanExtended()
	 * 中无需对该字段执行运行时检查。
	 */
	Assert(pstate->state->es_epq_active == NULL);
	pg_assume(pstate->qual != NULL);
	Assert(pstate->ps_ProjInfo == NULL);

	return ExecScanExtended(&node->ss,
							(ExecScanAccessMtd) SeqNext,
							(ExecScanRecheckMtd) SeqRecheck,
							NULL,
							pstate->qual,
							NULL);
}

/*
 * 需要投影时的 ExecSeqScan() 变体。
 */
static TupleTableSlot *
ExecSeqScanWithProject(PlanState *pstate)
{
	SeqScanState *node = castNode(SeqScanState, pstate);

	Assert(pstate->state->es_epq_active == NULL);
	Assert(pstate->qual == NULL);
	pg_assume(pstate->ps_ProjInfo != NULL);

	return ExecScanExtended(&node->ss,
							(ExecScanAccessMtd) SeqNext,
							(ExecScanRecheckMtd) SeqRecheck,
							NULL,
							NULL,
							pstate->ps_ProjInfo);
}

/*
 * 同时需要求值 qual 和投影时的 ExecSeqScan() 变体。
 */
static TupleTableSlot *
ExecSeqScanWithQualProject(PlanState *pstate)
{
	SeqScanState *node = castNode(SeqScanState, pstate);

	Assert(pstate->state->es_epq_active == NULL);
	pg_assume(pstate->qual != NULL);
	pg_assume(pstate->ps_ProjInfo != NULL);

	return ExecScanExtended(&node->ss,
							(ExecScanAccessMtd) SeqNext,
							(ExecScanRecheckMtd) SeqRecheck,
							NULL,
							pstate->qual,
							pstate->ps_ProjInfo);
}

/*
 * 需要执行 EPQ 求值时的 ExecSeqScan 变体。我们不费心为此添加带/不带
 * qual 和投影的变体，因为 EPQ 似乎不是那么值得针对性优化的情况。
 */
static TupleTableSlot *
ExecSeqScanEPQ(PlanState *pstate)
{
	SeqScanState *node = castNode(SeqScanState, pstate);

	return ExecScan(&node->ss,
					(ExecScanAccessMtd) SeqNext,
					(ExecScanRecheckMtd) SeqRecheck);
}

/* ----------------------------------------------------------------
 * 		ExecInitSeqScan
 * ----------------------------------------------------------------
 */
SeqScanState *
ExecInitSeqScan(SeqScan *node, EState *estate, int eflags)
{
	SeqScanState *scanstate;

	/*
	 * 很久以前 SeqScan 可以有 outerPlan，但现在不再允许了。
	 */
	Assert(outerPlan(node) == NULL);
	Assert(innerPlan(node) == NULL);

	/*
	 * 创建状态结构
	 */
	scanstate = makeNode(SeqScanState);
	scanstate->ss.ps.plan = (Plan *) node;
	scanstate->ss.ps.state = estate;

	/*
	 * 其他初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &scanstate->ss.ps);

	/*
	 * 打开扫描关系
	 */
	scanstate->ss.ss_currentRelation =
		ExecOpenScanRelation(estate,
							 node->scan.scanrelid,
							 eflags);

	/* 并创建具有适当行类型的槽 */
	ExecInitScanTupleSlot(estate, &scanstate->ss,
						  RelationGetDescr(scanstate->ss.ss_currentRelation),
						  table_slot_callbacks(scanstate->ss.ss_currentRelation),
						  TTS_FLAG_OBEYS_NOT_NULL_CONSTRAINTS);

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
	 * 当不使用 EvalPlanQual() 时，根据是否存在 qual 和投影为此节点分配
	 * ExecProcNode。每个 ExecSeqScan*() 变体都针对这些条件的特定组合进行了
	 * 优化。
	 */
	if (scanstate->ss.ps.state->es_epq_active != NULL)
		scanstate->ss.ps.ExecProcNode = ExecSeqScanEPQ;
	else if (scanstate->ss.ps.qual == NULL)
	{
		if (scanstate->ss.ps.ps_ProjInfo == NULL)
			scanstate->ss.ps.ExecProcNode = ExecSeqScan;
		else
			scanstate->ss.ps.ExecProcNode = ExecSeqScanWithProject;
	}
	else
	{
		if (scanstate->ss.ps.ps_ProjInfo == NULL)
			scanstate->ss.ps.ExecProcNode = ExecSeqScanWithQual;
		else
			scanstate->ss.ps.ExecProcNode = ExecSeqScanWithQualProject;
	}

	return scanstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndSeqScan
 *
 * 		释放通过 C 例程分配的所有存储空间。
 * ----------------------------------------------------------------
 */
void
ExecEndSeqScan(SeqScanState *node)
{
	TableScanDesc scanDesc;

	/*
	 * 从节点获取信息
	 */
	scanDesc = node->ss.ss_currentScanDesc;

	/*
	 * 将此进程的 I/O 统计信息收集到共享插桩中。
	 */
	if (node->sinstrument != NULL && IsParallelWorker())
	{
		SeqScanInstrumentation *si;

		Assert(ParallelWorkerNumber < node->sinstrument->num_workers);
		si = &node->sinstrument->sinstrument[ParallelWorkerNumber];

		if (scanDesc && scanDesc->rs_instrument)
		{
			AccumulateIOStats(&si->stats.io, &scanDesc->rs_instrument->io);
		}
	}

	/*
	 * 关闭堆扫描
	 */
	if (scanDesc != NULL)
		table_endscan(scanDesc);
}

/* ----------------------------------------------------------------
 * 						连接支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		ExecReScanSeqScan
 *
 * 		重新扫描关系。
 * ----------------------------------------------------------------
 */
void
ExecReScanSeqScan(SeqScanState *node)
{
	TableScanDesc scan;

	scan = node->ss.ss_currentScanDesc;

	if (scan != NULL)
		table_rescan(scan,		/* 扫描描述符 */
					 NULL);		/* 新的扫描键 */

	ExecScanReScan((ScanState *) node);
}

/* ----------------------------------------------------------------
 * 						并行扫描支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		ExecSeqScanEstimate
 *
 * 		计算并行查询 DSM 中所需的空间量，并通知 pcxt->estimator 我们的需求。
 * ----------------------------------------------------------------
 */
void
ExecSeqScanEstimate(SeqScanState *node,
					ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;

	node->pscan_len = table_parallelscan_estimate(node->ss.ss_currentRelation,
												  estate->es_snapshot);
	shm_toc_estimate_chunk(&pcxt->estimator, node->pscan_len);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/* ----------------------------------------------------------------
 * 		ExecSeqScanInitializeDSM
 *
 * 		设置并行堆扫描描述符。
 * ----------------------------------------------------------------
 */
void
ExecSeqScanInitializeDSM(SeqScanState *node,
						 ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;
	ParallelTableScanDesc pscan;
	uint32		flags = SO_NONE;

	if (ScanRelIsReadOnly(&node->ss))
		flags |= SO_HINT_REL_READ_ONLY;

	if (estate->es_instrument & INSTRUMENT_IO)
		flags |= SO_SCAN_INSTRUMENT;

	pscan = shm_toc_allocate(pcxt->toc, node->pscan_len);
	table_parallelscan_initialize(node->ss.ss_currentRelation,
								  pscan,
								  estate->es_snapshot);
	shm_toc_insert(pcxt->toc, node->ss.ps.plan->plan_node_id, pscan);

	node->ss.ss_currentScanDesc =
		table_beginscan_parallel(node->ss.ss_currentRelation, pscan, flags);
}

/* ----------------------------------------------------------------
 * 		ExecSeqScanReInitializeDSM
 *
 * 		在开始新一轮扫描前重置共享状态。
 * ----------------------------------------------------------------
 */
void
ExecSeqScanReInitializeDSM(SeqScanState *node,
						   ParallelContext *pcxt)
{
	ParallelTableScanDesc pscan;

	pscan = node->ss.ss_currentScanDesc->rs_parallel;
	table_parallelscan_reinitialize(node->ss.ss_currentRelation, pscan);
}

/* ----------------------------------------------------------------
 * 		ExecSeqScanInitializeWorker
 *
 * 		从 TOC 中将相关信息拷贝到 planstate。
 * ----------------------------------------------------------------
 */
void
ExecSeqScanInitializeWorker(SeqScanState *node,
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
		table_beginscan_parallel(node->ss.ss_currentRelation, pscan, flags);
}

/*
 * 计算共享插桩所需的空间量，并通知 pcxt->estimator。
 */
void
ExecSeqScanInstrumentEstimate(SeqScanState *node, ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;
	Size		size;

	if ((estate->es_instrument & INSTRUMENT_IO) == 0 || pcxt->nworkers == 0)
		return;

	size = add_size(offsetof(SharedSeqScanInstrumentation, sinstrument),
					mul_size(pcxt->nworkers, sizeof(SeqScanInstrumentation)));

	shm_toc_estimate_chunk(&pcxt->estimator, size);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/*
 * 设置并行顺序扫描插桩。
 */
void
ExecSeqScanInstrumentInitDSM(SeqScanState *node, ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;
	SharedSeqScanInstrumentation *sinstrument;
	Size		size;

	if ((estate->es_instrument & INSTRUMENT_IO) == 0 || pcxt->nworkers == 0)
		return;

	size = add_size(offsetof(SharedSeqScanInstrumentation, sinstrument),
					mul_size(pcxt->nworkers, sizeof(SeqScanInstrumentation)));
	sinstrument = shm_toc_allocate(pcxt->toc, size);
	memset(sinstrument, 0, size);
	sinstrument->num_workers = pcxt->nworkers;
	shm_toc_insert(pcxt->toc,
				   node->ss.ps.plan->plan_node_id +
				   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
				   sinstrument);
	node->sinstrument = sinstrument;
}

/*
 * 查找并保存共享插桩的位置。
 */
void
ExecSeqScanInstrumentInitWorker(SeqScanState *node,
								ParallelWorkerContext *pwcxt)
{
	EState	   *estate = node->ss.ps.state;

	if ((estate->es_instrument & INSTRUMENT_IO) == 0)
		return;

	node->sinstrument = shm_toc_lookup(pwcxt->toc,
									   node->ss.ps.plan->plan_node_id +
									   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
									   false);
}

/*
 * 将顺序扫描插桩从 DSM 传输到私有内存。
 */
void
ExecSeqScanRetrieveInstrumentation(SeqScanState *node)
{
	SharedSeqScanInstrumentation *sinstrument = node->sinstrument;
	Size		size;

	if (sinstrument == NULL)
		return;

	size = offsetof(SharedSeqScanInstrumentation, sinstrument)
		+ sinstrument->num_workers * sizeof(SeqScanInstrumentation);

	node->sinstrument = palloc(size);
	memcpy(node->sinstrument, sinstrument, size);
}
