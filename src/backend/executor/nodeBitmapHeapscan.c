/*-------------------------------------------------------------------------
 *
 * nodeBitmapHeapscan.c
 * 	  支持对关系进行位图扫描的例程
 *
 * 注意：极其重要的是，此计划类型只能与兼容 MVCC 的快照一起使用
 * （即常规快照，而不是 SnapshotAny 或其他特殊快照）。原因在于索引扫描
 * 与堆扫描是解耦的，无法保证促使访问某个堆 TID 的索引元组在实际访问时
 * 仍然存在。因此，该堆元组也可能已不存在（这没关系，因为 heap_fetch
 * 能够应付）--- 但更糟的是，该元组槽位可能已被重用于更新的元组。使用
 * MVCC 快照时，更新的元组肯定无法通过时间限定条件检查，因而不会被错误
 * 返回；但若使用其他快照，我们可能会返回不满足所需索引限定条件的元组。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeBitmapHeapscan.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecBitmapHeapScan			使用位图信息扫描关系
 * 		ExecBitmapHeapNext			上述函数的核心执行逻辑
 * 		ExecInitBitmapHeapScan		创建并初始化状态信息。
 * 		ExecReScanBitmapHeapScan	准备重新扫描该计划。
 * 		ExecEndBitmapHeapScan		释放所有存储空间。
 */
#include "postgres.h"

#include "access/relscan.h"
#include "access/tableam.h"
#include "access/visibilitymap.h"
#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeBitmapHeapscan.h"
#include "miscadmin.h"
#include "pgstat.h"
#include "storage/bufmgr.h"
#include "storage/condition_variable.h"
#include "utils/dsa.h"
#include "utils/rel.h"
#include "utils/spccache.h"
#include "utils/wait_event.h"

static void BitmapTableScanSetup(BitmapHeapScanState *node);
static TupleTableSlot *BitmapHeapNext(BitmapHeapScanState *node);
static inline void BitmapDoneInitializingSharedState(ParallelBitmapHeapState *pstate);
static bool BitmapShouldInitializeSharedState(ParallelBitmapHeapState *pstate);


/* ----------------
 * 	 SharedBitmapState 信息
 *
 * 		BM_INITIAL		TIDBitmap 创建尚未开始，因此第一个看到该状态的
 * 						工作进程会将其设为 BM_INPROGRESS，并负责创建
 * 						TIDBitmap。
 * 		BM_INPROGRESS	TIDBitmap 创建正在进行中；工作进程需要睡眠等待其完成。
 * 		BM_FINISHED		TIDBitmap 创建已完成，现在所有工作进程都可以继续遍历
 * 						TIDBitmap。
 * ----------------
 */
typedef enum
{
	BM_INITIAL,
	BM_INPROGRESS,
	BM_FINISHED,
} SharedBitmapState;

/* ----------------
 * 	 ParallelBitmapHeapState 信息
 * 		tbmiterator				用于扫描当前页的迭代器
 * 		mutex					用于 state 的互斥锁
 * 		state					TIDBitmap 的当前状态
 * 		cv						条件等待变量
 * ----------------
 */
typedef struct ParallelBitmapHeapState
{
	dsa_pointer tbmiterator;
	slock_t		mutex;
	SharedBitmapState state;
	ConditionVariable cv;
} ParallelBitmapHeapState;


/*
 * 执行底层索引扫描，构建位图，设置并行工作进程遍历位图所需的并行状态，
 * 并设置底层表扫描描述符。
 */
static void
BitmapTableScanSetup(BitmapHeapScanState *node)
{
	TBMIterator tbmiterator = {0};
	ParallelBitmapHeapState *pstate = node->pstate;
	dsa_area   *dsa = node->ss.ps.state->es_query_dsa;

	if (!pstate)
	{
		node->tbm = (TIDBitmap *) MultiExecProcNode(outerPlanState(node));

		if (!node->tbm || !IsA(node->tbm, TIDBitmap))
			elog(ERROR, "unrecognized result from subplan");
	}
	else if (BitmapShouldInitializeSharedState(pstate))
	{
		/*
		 * 领导进程将立即从该函数返回，但其他工作进程会阻塞，直到领导进程填充
		 * TBM 并唤醒它们。
		 */
		node->tbm = (TIDBitmap *) MultiExecProcNode(outerPlanState(node));
		if (!node->tbm || !IsA(node->tbm, TIDBitmap))
			elog(ERROR, "unrecognized result from subplan");

		/*
		 * 准备遍历 TBM。这将返回迭代器状态的 dsa_pointer，供多个进程联合遍历。
		 */
		pstate->tbmiterator = tbm_prepare_shared_iterate(node->tbm);

		/* 我们已初始化共享状态，因此唤醒其他进程。 */
		BitmapDoneInitializingSharedState(pstate);
	}

	tbmiterator = tbm_begin_iterate(node->tbm, dsa,
									pstate ?
									pstate->tbmiterator :
									InvalidDsaPointer);

	/*
	 * 如果这是底层表的首次扫描，则创建表扫描描述符并开始扫描。
	 */
	if (!node->ss.ss_currentScanDesc)
	{
		uint32		flags = SO_NONE;

		if (ScanRelIsReadOnly(&node->ss))
			flags |= SO_HINT_REL_READ_ONLY;

		if (node->ss.ps.state->es_instrument & INSTRUMENT_IO)
			flags |= SO_SCAN_INSTRUMENT;

		node->ss.ss_currentScanDesc =
			table_beginscan_bm(node->ss.ss_currentRelation,
							   node->ss.ps.state->es_snapshot,
							   0,
							   NULL,
							   flags);
	}

	node->ss.ss_currentScanDesc->st.rs_tbmiterator = tbmiterator;
	node->initialized = true;
}

/* ----------------------------------------------------------------
 * 		BitmapHeapNext
 *
 * 		从 BitmapHeapScan 节点的 currentRelation 中检索下一个元组
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
BitmapHeapNext(BitmapHeapScanState *node)
{
	ExprContext *econtext = node->ss.ps.ps_ExprContext;
	TupleTableSlot *slot = node->ss.ss_ScanTupleSlot;

	/*
	 * 如果我们尚未执行底层索引扫描，则执行之，并开始遍历位图。
	 */
	if (!node->initialized)
		BitmapTableScanSetup(node);

	while (table_scan_bitmap_next_tuple(node->ss.ss_currentScanDesc,
										slot, &node->recheck,
										&node->stats.lossy_pages,
										&node->stats.exact_pages))
	{
		/*
		 * 在先前获取的页中继续扫描。
		 */
		CHECK_FOR_INTERRUPTS();

		/*
		 * 如果正在使用有损（lossy）位图信息，我们必须对每个元组重新检查限定条件（qual）。
		 */
		if (node->recheck)
		{
			econtext->ecxt_scantuple = slot;
			if (!ExecQualAndReset(node->bitmapqualorig, econtext))
			{
				/* 未通过重检，丢弃并循环获取下一个元组 */
				InstrCountFiltered2(node, 1);
				ExecClearTuple(slot);
				continue;
			}
		}

		/* 可以返回此元组 */
		return slot;
	}

	/*
	 * 如果执行到这里，说明已到达扫描末尾...
	 */
	return ExecClearTuple(slot);
}

/*
 * 	BitmapDoneInitializingSharedState - 共享状态已初始化
 *
 * 	此时领导进程已填充 TBM 并初始化共享状态，因此唤醒其他进程。
 */
static inline void
BitmapDoneInitializingSharedState(ParallelBitmapHeapState *pstate)
{
	SpinLockAcquire(&pstate->mutex);
	pstate->state = BM_FINISHED;
	SpinLockRelease(&pstate->mutex);
	ConditionVariableBroadcast(&pstate->cv);
}

/*
 * BitmapHeapRecheck -- 用于在 EvalPlanQual 中重新检查元组的访问方法例程
 */
static bool
BitmapHeapRecheck(BitmapHeapScanState *node, TupleTableSlot *slot)
{
	ExprContext *econtext;

	/*
	 * 从索引扫描节点提取必要信息
	 */
	econtext = node->ss.ps.ps_ExprContext;

	/* 该元组是否满足原始限定条件（qual）？ */
	econtext->ecxt_scantuple = slot;
	return ExecQualAndReset(node->bitmapqualorig, econtext);
}

/* ----------------------------------------------------------------
 * 		ExecBitmapHeapScan(node) -- 执行位图堆扫描
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecBitmapHeapScan(PlanState *pstate)
{
	BitmapHeapScanState *node = castNode(BitmapHeapScanState, pstate);

	return ExecScan(&node->ss,
					(ExecScanAccessMtd) BitmapHeapNext,
					(ExecScanRecheckMtd) BitmapHeapRecheck);
}

/* ----------------------------------------------------------------
 * 		ExecReScanBitmapHeapScan(node) -- 重新扫描位图堆扫描节点
 * ----------------------------------------------------------------
 */
void
ExecReScanBitmapHeapScan(BitmapHeapScanState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	TableScanDesc scan = node->ss.ss_currentScanDesc;

	if (scan)
	{
		/*
		 * 如果保存在扫描描述符中的迭代器尚未被清理，则结束对它们的遍历。
		 */
		if (!tbm_exhausted(&scan->st.rs_tbmiterator))
			tbm_end_iterate(&scan->st.rs_tbmiterator);

		/* 重新扫描以释放任何页钉住（pin） */
		table_rescan(node->ss.ss_currentScanDesc, NULL);
	}

	/* 释放位图和缓冲区（如果有） */
	if (node->tbm)
		tbm_free(node->tbm);
	node->tbm = NULL;
	node->initialized = false;
	node->recheck = true;

	ExecScanReScan(&node->ss);

	/*
	 * 如果子节点的 chgParam 不为 NULL，那么计划将在首次 ExecProcNode 时被重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}

/* ----------------------------------------------------------------
 * 		ExecEndBitmapHeapScan -- 结束位图堆扫描
 * ----------------------------------------------------------------
 */
void
ExecEndBitmapHeapScan(BitmapHeapScanState *node)
{
	TableScanDesc scanDesc;

	/*
	 * 结束并行工作进程时，将该工作进程收集的统计信息拷贝回共享内存，
	 * 以便主进程提取并在 EXPLAIN ANALYZE 中报告。
	 */
	if (node->sinstrument != NULL && IsParallelWorker())
	{
		BitmapHeapScanInstrumentation *si;

		Assert(ParallelWorkerNumber < node->sinstrument->num_workers);
		si = &node->sinstrument->sinstrument[ParallelWorkerNumber];

		/*
		 * 这里我们累加统计信息，而不是将 node->stats 通过 memcpy 覆盖到 si 中。
		 * 当 Gather/GatherMerge 节点完成时，它会关闭工作进程上的规划器状态。
		 * 在重新扫描时，它会启动新的工作进程，这些新进程会有全新的
		 * BitmapHeapScanState 和清零的统计信息。
		 */
		si->exact_pages += node->stats.exact_pages;
		si->lossy_pages += node->stats.lossy_pages;

		/* 收集本进程的 I/O 仪表监控信息 */
		if (node->ss.ss_currentScanDesc &&
			node->ss.ss_currentScanDesc->rs_instrument)
		{
			AccumulateIOStats(&si->stats.io,
							  &node->ss.ss_currentScanDesc->rs_instrument->io);
		}
	}

	/*
	 * 从节点提取信息
	 */
	scanDesc = node->ss.ss_currentScanDesc;

	/*
	 * 关闭子计划
	 */
	ExecEndNode(outerPlanState(node));

	if (scanDesc)
	{
		/*
		 * 如果保存在扫描描述符中的迭代器尚未被清理，则结束对它们的遍历。
		 */
		if (!tbm_exhausted(&scanDesc->st.rs_tbmiterator))
			tbm_end_iterate(&scanDesc->st.rs_tbmiterator);

		/*
		 * 关闭表扫描
		 */
		table_endscan(scanDesc);
	}

	/*
	 * 释放位图和缓冲区（如果有）
	 */
	if (node->tbm)
		tbm_free(node->tbm);
}

/* ----------------------------------------------------------------
 * 		ExecInitBitmapHeapScan
 *
 * 		初始化扫描的状态信息。
 * ----------------------------------------------------------------
 */
BitmapHeapScanState *
ExecInitBitmapHeapScan(BitmapHeapScan *node, EState *estate, int eflags)
{
	BitmapHeapScanState *scanstate;
	Relation	currentRelation;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 断言调用方没有请求不安全的快照 --- 参见文件头部的注释。
	 */
	Assert(IsMVCCSnapshot(estate->es_snapshot));

	/*
	 * 创建状态结构体
	 */
	scanstate = makeNode(BitmapHeapScanState);
	scanstate->ss.ps.plan = (Plan *) node;
	scanstate->ss.ps.state = estate;
	scanstate->ss.ps.ExecProcNode = ExecBitmapHeapScan;

	scanstate->tbm = NULL;

	/* 将统计计数器清零 */
	memset(&scanstate->stats, 0, sizeof(BitmapHeapScanInstrumentation));

	scanstate->initialized = false;
	scanstate->pstate = NULL;
	scanstate->recheck = true;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &scanstate->ss.ps);

	/*
	 * 打开要扫描的关系
	 */
	currentRelation = ExecOpenScanRelation(estate, node->scan.scanrelid, eflags);

	/*
	 * 初始化子节点
	 */
	outerPlanState(scanstate) = ExecInitNode(outerPlan(node), estate, eflags);

	/*
	 * 从关系描述符获取扫描元组类型。
	 */
	ExecInitScanTupleSlot(estate, &scanstate->ss,
						  RelationGetDescr(currentRelation),
						  table_slot_callbacks(currentRelation),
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
	scanstate->bitmapqualorig =
		ExecInitQual(node->bitmapqualorig, (PlanState *) scanstate);

	scanstate->ss.ss_currentRelation = currentRelation;

	/*
	 * 全部完成。
	 */
	return scanstate;
}

/*----------------
 * 		BitmapShouldInitializeSharedState
 *
 * 		第一个来到这里并看到状态为 BM_INITIAL 的进程将成为并行位图扫描的
 * 		领导进程，并负责填充 TIDBitmap。其他进程将被条件变量阻塞，
 * 		直到领导进程唤醒它们。
 * ---------------
 */
static bool
BitmapShouldInitializeSharedState(ParallelBitmapHeapState *pstate)
{
	SharedBitmapState state;

	while (1)
	{
		SpinLockAcquire(&pstate->mutex);
		state = pstate->state;
		if (pstate->state == BM_INITIAL)
			pstate->state = BM_INPROGRESS;
		SpinLockRelease(&pstate->mutex);

		/* 如果位图已完成，或者我们就是领导进程，则退出。 */
		if (state != BM_INPROGRESS)
			break;

		/* 等待领导进程唤醒我们。 */
		ConditionVariableSleep(&pstate->cv, WAIT_EVENT_PARALLEL_BITMAP_SCAN);
	}

	ConditionVariableCancelSleep();

	return (state == BM_INITIAL);
}

/* ----------------------------------------------------------------
 * 		ExecBitmapHeapEstimate
 *
 * 		计算我们在并行查询 DSM 中所需的空间大小，并将需求通知 pcxt->estimator。
 * ----------------------------------------------------------------
 */
void
ExecBitmapHeapEstimate(BitmapHeapScanState *node,
					   ParallelContext *pcxt)
{
	shm_toc_estimate_chunk(&pcxt->estimator,
						   MAXALIGN(sizeof(ParallelBitmapHeapState)));
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/* ----------------------------------------------------------------
 * 		ExecBitmapHeapInitializeDSM
 *
 * 		设置并行位图堆扫描描述符。
 * ----------------------------------------------------------------
 */
void
ExecBitmapHeapInitializeDSM(BitmapHeapScanState *node,
							ParallelContext *pcxt)
{
	ParallelBitmapHeapState *pstate;
	dsa_area   *dsa = node->ss.ps.state->es_query_dsa;

	/* 如果没有 DSA，就没有工作进程；不初始化任何内容。 */
	if (dsa == NULL)
		return;

	pstate = (ParallelBitmapHeapState *)
		shm_toc_allocate(pcxt->toc,
						 MAXALIGN(sizeof(ParallelBitmapHeapState)));

	pstate->tbmiterator = 0;

	/* 初始化互斥锁 */
	SpinLockInit(&pstate->mutex);
	pstate->state = BM_INITIAL;

	ConditionVariableInit(&pstate->cv);

	shm_toc_insert(pcxt->toc, node->ss.ps.plan->plan_node_id, pstate);
	node->pstate = pstate;
}

/* ----------------------------------------------------------------
 * 		ExecBitmapHeapReInitializeDSM
 *
 * 		在开始新一轮扫描之前重置共享状态。
 * ----------------------------------------------------------------
 */
void
ExecBitmapHeapReInitializeDSM(BitmapHeapScanState *node,
							  ParallelContext *pcxt)
{
	ParallelBitmapHeapState *pstate = node->pstate;
	dsa_area   *dsa = node->ss.ps.state->es_query_dsa;

	/* 如果没有 DSA，就没有工作进程；什么也不做。 */
	if (dsa == NULL)
		return;

	pstate->state = BM_INITIAL;

	if (DsaPointerIsValid(pstate->tbmiterator))
		tbm_free_shared_area(dsa, pstate->tbmiterator);

	pstate->tbmiterator = InvalidDsaPointer;
}

/* ----------------------------------------------------------------
 * 		ExecBitmapHeapInitializeWorker
 *
 * 		将相关信息从 TOC 拷贝到 planstate。
 * ----------------------------------------------------------------
 */
void
ExecBitmapHeapInitializeWorker(BitmapHeapScanState *node,
							   ParallelWorkerContext *pwcxt)
{
	Assert(node->ss.ps.state->es_query_dsa != NULL);

	node->pstate = (ParallelBitmapHeapState *)
		shm_toc_lookup(pwcxt->toc, node->ss.ps.plan->plan_node_id, false);
}

/*
 * 计算共享仪表监控信息所需的空间大小，并通知 pcxt->estimator。
 */
void
ExecBitmapHeapInstrumentEstimate(BitmapHeapScanState *node,
								 ParallelContext *pcxt)
{
	Size		size;

	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = add_size(offsetof(SharedBitmapHeapInstrumentation, sinstrument),
					mul_size(pcxt->nworkers, sizeof(BitmapHeapScanInstrumentation)));
	shm_toc_estimate_chunk(&pcxt->estimator, size);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/*
 * 设置并行位图堆扫描的仪表监控信息。
 */
void
ExecBitmapHeapInstrumentInitDSM(BitmapHeapScanState *node,
								ParallelContext *pcxt)
{
	Size		size;

	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = add_size(offsetof(SharedBitmapHeapInstrumentation, sinstrument),
					mul_size(pcxt->nworkers, sizeof(BitmapHeapScanInstrumentation)));
	node->sinstrument =
		(SharedBitmapHeapInstrumentation *) shm_toc_allocate(pcxt->toc, size);

	/* 每个工作进程的区域必须从全零开始 */
	memset(node->sinstrument, 0, size);
	node->sinstrument->num_workers = pcxt->nworkers;
	shm_toc_insert(pcxt->toc,
				   node->ss.ps.plan->plan_node_id +
				   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
				   node->sinstrument);
}

/*
 * 查找并保存共享仪表监控信息的位置。
 */
void
ExecBitmapHeapInstrumentInitWorker(BitmapHeapScanState *node,
								   ParallelWorkerContext *pwcxt)
{
	if (!node->ss.ps.instrument)
		return;

	node->sinstrument = (SharedBitmapHeapInstrumentation *)
		shm_toc_lookup(pwcxt->toc,
					   node->ss.ps.plan->plan_node_id +
					   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
					   false);
}

/* ----------------------------------------------------------------
 * 		ExecBitmapHeapRetrieveInstrumentation
 *
 * 		将位图堆扫描统计信息从 DSM 传输到私有内存。
 * ----------------------------------------------------------------
 */
void
ExecBitmapHeapRetrieveInstrumentation(BitmapHeapScanState *node)
{
	SharedBitmapHeapInstrumentation *sinstrument = node->sinstrument;
	Size		size;

	if (sinstrument == NULL)
		return;

	size = offsetof(SharedBitmapHeapInstrumentation, sinstrument)
		+ sinstrument->num_workers * sizeof(BitmapHeapScanInstrumentation);

	node->sinstrument = palloc(size);
	memcpy(node->sinstrument, sinstrument, size);
}
