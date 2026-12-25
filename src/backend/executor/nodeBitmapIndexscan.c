/*-------------------------------------------------------------------------
 *
 * nodeBitmapIndexscan.c
 * 	  支持对关系进行位图索引扫描的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeBitmapIndexscan.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		MultiExecBitmapIndexScan	使用索引扫描关系。
 * 		ExecInitBitmapIndexScan		创建并初始化状态信息。
 * 		ExecReScanBitmapIndexScan	准备重新扫描计划。
 * 		ExecEndBitmapIndexScan		释放所有存储。
 */
#include "postgres.h"

#include "access/genam.h"
#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeBitmapIndexscan.h"
#include "executor/nodeIndexscan.h"
#include "miscadmin.h"
#include "nodes/tidbitmap.h"


/* ----------------------------------------------------------------
 * 		ExecBitmapIndexScan
 *
 * 		用于形式合规的存根函数
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecBitmapIndexScan(PlanState *pstate)
{
	elog(ERROR, "BitmapIndexScan node does not support ExecProcNode call convention");
	return NULL;
}

/* ----------------------------------------------------------------
 * 		函数：MultiExecBitmapIndexScan(node)
 * ----------------------------------------------------------------
 */
Node *
MultiExecBitmapIndexScan(BitmapIndexScanState *node)
{
	TIDBitmap  *tbm;
	IndexScanDesc scandesc;
	double		nTuples = 0;
	bool		doscan;

	/* 必须提供我们自己的性能插桩支持 */
	if (node->ss.ps.instrument)
		InstrStartNode(node->ss.ps.instrument);

	/*
	 * 从索引扫描节点提取必要信息
	 */
	scandesc = node->biss_ScanDesc;

	/*
	 * 如果有运行期键且尚未设置，则现在设置。数组键也被视为运行期键；注意如果 ExecReScan 返回时 biss_RuntimeKeysReady 仍为 false，则说明存在空数组键，因此我们不应做任何事。
	 */
	if (!node->biss_RuntimeKeysReady &&
		(node->biss_NumRuntimeKeys != 0 || node->biss_NumArrayKeys != 0))
	{
		ExecReScan((PlanState *) node);
		doscan = node->biss_RuntimeKeysReady;
	}
	else
		doscan = true;

	/*
	 * 准备结果位图。通常我们只是创建一个新的传回；不过，允许父节点将预先创建的位图存入 node->biss_result，此时我们只需将元组 ID 按位或（OR）合并到现有位图中。（这省去了显式的 UNION 步骤。）
	 */
	if (node->biss_result)
	{
		tbm = node->biss_result;
		node->biss_result = NULL;	/* 重置以备下次使用 */
	}
	else
	{
		/* XXX 这里是否应该使用小于 work_mem 的值？ */
		tbm = tbm_create(work_mem * (Size) 1024,
						 ((BitmapIndexScan *) node->ss.ps.plan)->isshared ?
						 node->ss.ps.state->es_query_dsa : NULL);
	}

	/*
	 * 从索引获取 TID 并插入位图
	 */
	while (doscan)
	{
		nTuples += (double) index_getbitmap(scandesc, tbm);

		CHECK_FOR_INTERRUPTS();

		doscan = ExecIndexAdvanceArrayKeys(node->biss_ArrayKeys,
										   node->biss_NumArrayKeys);
		if (doscan)				/* 重置索引扫描 */
			index_rescan(node->biss_ScanDesc,
						 node->biss_ScanKeys, node->biss_NumScanKeys,
						 NULL, 0);
	}

	/* 必须提供我们自己的性能插桩支持 */
	if (node->ss.ps.instrument)
		InstrStopNode(node->ss.ps.instrument, nTuples);

	return (Node *) tbm;
}

/* ----------------------------------------------------------------
 * 		ExecReScanBitmapIndexScan(node)
 *
 * 		重新计算任何其值依赖于运行期信息的扫描键的值，然后重新扫描被索引的关系。
 * ----------------------------------------------------------------
 */
void
ExecReScanBitmapIndexScan(BitmapIndexScanState *node)
{
	ExprContext *econtext = node->biss_RuntimeContext;

	/*
	 * 重置运行期键上下文，以免在扫描每个外层元组时泄漏内存。注意：这假定我们在每次调用时都会重新计算*所有*运行期键。
	 */
	if (econtext)
		ResetExprContext(econtext);

	/*
	 * 如果正在执行运行期键计算（即任何索引键值不是简单的 Const），则计算新的键值。
	 *
	 * 数组键也被视为运行期键；注意如果返回时 biss_RuntimeKeysReady 仍为 false，则说明存在空数组键，因此不需要索引扫描。
	 */
	if (node->biss_NumRuntimeKeys != 0)
		ExecIndexEvalRuntimeKeys(econtext,
								 node->biss_RuntimeKeys,
								 node->biss_NumRuntimeKeys);
	if (node->biss_NumArrayKeys != 0)
		node->biss_RuntimeKeysReady =
			ExecIndexEvalArrayKeys(econtext,
								   node->biss_ArrayKeys,
								   node->biss_NumArrayKeys);
	else
		node->biss_RuntimeKeysReady = true;

	/* 重置索引扫描 */
	if (node->biss_RuntimeKeysReady)
		index_rescan(node->biss_ScanDesc,
					 node->biss_ScanKeys, node->biss_NumScanKeys,
					 NULL, 0);
}

/* ----------------------------------------------------------------
 * 		ExecEndBitmapIndexScan
 * ----------------------------------------------------------------
 */
void
ExecEndBitmapIndexScan(BitmapIndexScanState *node)
{
	Relation	indexRelationDesc;
	IndexScanDesc indexScanDesc;

	/*
	 * 从节点提取信息
	 */
	indexRelationDesc = node->biss_RelationDesc;
	indexScanDesc = node->biss_ScanDesc;

	/*
	 * 在结束并行工作进程时，将工作进程收集的统计信息复制回共享内存，以便主进程拾取并在 EXPLAIN ANALYZE 中报告
	 */
	if (node->biss_SharedInfo != NULL && IsParallelWorker())
	{
		IndexScanInstrumentation *winstrument;

		Assert(ParallelWorkerNumber < node->biss_SharedInfo->num_workers);
		winstrument = &node->biss_SharedInfo->winstrument[ParallelWorkerNumber];

		/*
		 * 我们必须累加统计信息，而不是执行 memcpy。当 Gather/GatherMerge 节点完成时，它会关闭工作进程。在重新扫描时，它会启动新的工作进程，这些进程将拥有全新的 BitmapIndexScanState 和归零的统计信息。
		 */
		winstrument->nsearches += node->biss_Instrument->nsearches;
	}

	/*
	 * 关闭索引关系（若未打开则为空操作）
	 */
	if (indexScanDesc)
		index_endscan(indexScanDesc);
	if (indexRelationDesc)
		index_close(indexRelationDesc, NoLock);
}

/* ----------------------------------------------------------------
 * 		ExecInitBitmapIndexScan
 *
 * 		初始化索引扫描的状态信息。
 * ----------------------------------------------------------------
 */
BitmapIndexScanState *
ExecInitBitmapIndexScan(BitmapIndexScan *node, EState *estate, int eflags)
{
	BitmapIndexScanState *indexstate;
	LOCKMODE	lockmode;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 创建状态结构体
	 */
	indexstate = makeNode(BitmapIndexScanState);
	indexstate->ss.ps.plan = (Plan *) node;
	indexstate->ss.ps.state = estate;
	indexstate->ss.ps.ExecProcNode = ExecBitmapIndexScan;

	/* 通常直到运行期才创建结果位图 */
	indexstate->biss_result = NULL;

	/*
	 * 我们不在这里打开或锁定基关系。我们假定某个祖先 BitmapHeapScan 节点在整个计划树执行期间都在堆关系上持有 AccessShareLock（或更强的锁）。
	 */

	indexstate->ss.ss_currentRelation = NULL;
	indexstate->ss.ss_currentScanDesc = NULL;

	/*
	 * 杂项初始化
	 *
	 * 此节点不需要标准的 exprcontext，不过我们可能会在下方决定创建一个运行期键 exprcontext
	 */

	/*
	 * 初始化子表达式
	 *
	 * 无需初始化 targetlist 或 qual，因为两者都不会被使用。
	 *
	 * 注意：我们不会初始化全部 indexqual 表达式，仅初始化对应于运行期键的子部分（见下文）。
	 */

	/*
	 * 如果只是执行 EXPLAIN（即不打算运行该计划），则在此停止。这允许索引顾问插件对包含不存在索引引用的计划执行 EXPLAIN。
	 */
	if (eflags & EXEC_FLAG_EXPLAIN_ONLY)
		return indexstate;

	/* 如有请求，设置位图索引扫描的性能插桩 */
	if (estate->es_instrument)
		indexstate->biss_Instrument = palloc0_object(IndexScanInstrumentation);

	/* 打开索引关系。 */
	lockmode = exec_rt_fetch(node->scan.scanrelid, estate)->rellockmode;
	indexstate->biss_RelationDesc = index_open(node->indexid, lockmode);

	/*
	 * 初始化索引特定的扫描状态
	 */
	indexstate->biss_RuntimeKeysReady = false;
	indexstate->biss_RuntimeKeys = NULL;
	indexstate->biss_NumRuntimeKeys = 0;

	/*
	 * 根据索引过滤条件构建索引扫描键
	 */
	ExecIndexBuildScanKeys((PlanState *) indexstate,
						   indexstate->biss_RelationDesc,
						   node->indexqual,
						   false,
						   &indexstate->biss_ScanKeys,
						   &indexstate->biss_NumScanKeys,
						   &indexstate->biss_RuntimeKeys,
						   &indexstate->biss_NumRuntimeKeys,
						   &indexstate->biss_ArrayKeys,
						   &indexstate->biss_NumArrayKeys);

	/*
	 * 如果存在运行期键或数组键，我们需要一个 ExprContext 来求值它们。我们本可以创建一个 "标准" 计划节点 exprcontext，但为了使代码与 nodeIndexscan.c 保持相似，似乎最好坚持使用单独 ExprContext 的方法。
	 */
	if (indexstate->biss_NumRuntimeKeys != 0 ||
		indexstate->biss_NumArrayKeys != 0)
	{
		ExprContext *stdecontext = indexstate->ss.ps.ps_ExprContext;

		ExecAssignExprContext(estate, &indexstate->ss.ps);
		indexstate->biss_RuntimeContext = indexstate->ss.ps.ps_ExprContext;
		indexstate->ss.ps.ps_ExprContext = stdecontext;
	}
	else
	{
		indexstate->biss_RuntimeContext = NULL;
	}

	/*
	 * 初始化扫描描述符。
	 */
	indexstate->biss_ScanDesc =
		index_beginscan_bitmap(indexstate->biss_RelationDesc,
							   estate->es_snapshot,
							   indexstate->biss_Instrument,
							   indexstate->biss_NumScanKeys);

	/*
	 * 如果没有需要计算的运行期键，就直接将扫描键传递给索引访问方法（AM）。
	 */
	if (indexstate->biss_NumRuntimeKeys == 0 &&
		indexstate->biss_NumArrayKeys == 0)
		index_rescan(indexstate->biss_ScanDesc,
					 indexstate->biss_ScanKeys, indexstate->biss_NumScanKeys,
					 NULL, 0);

	/*
	 * 全部完成。
	 */
	return indexstate;
}

/* ----------------------------------------------------------------
 * 		ExecBitmapIndexScanEstimate
 *
 * 		计算我们在并行查询 DSM 中所需的空间大小，并将需求通知 pcxt->estimator。
 * ----------------------------------------------------------------
 */
void
ExecBitmapIndexScanEstimate(BitmapIndexScanState *node, ParallelContext *pcxt)
{
	Size		size;

	/*
	 * 不支持并行位图索引扫描，但我们仍需在并行查询期间将扫描的性能插桩信息存储在 DSM 中
	 */
	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = offsetof(SharedIndexScanInstrumentation, winstrument) +
		pcxt->nworkers * sizeof(IndexScanInstrumentation);
	shm_toc_estimate_chunk(&pcxt->estimator, size);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/* ----------------------------------------------------------------
 * 		ExecBitmapIndexScanInitializeDSM
 *
 * 		设置位图索引扫描的共享性能插桩信息。
 * ----------------------------------------------------------------
 */
void
ExecBitmapIndexScanInitializeDSM(BitmapIndexScanState *node,
								 ParallelContext *pcxt)
{
	Size		size;

	/* 如果没有插桩或没有工作进程则不需要此项 */
	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = offsetof(SharedIndexScanInstrumentation, winstrument) +
		pcxt->nworkers * sizeof(IndexScanInstrumentation);
	node->biss_SharedInfo =
		(SharedIndexScanInstrumentation *) shm_toc_allocate(pcxt->toc,
															size);
	shm_toc_insert(pcxt->toc,
				   node->ss.ps.plan->plan_node_id +
				   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
				   node->biss_SharedInfo);

	/* 每个工作进程区域初始必须全为零 */
	memset(node->biss_SharedInfo, 0, size);
	node->biss_SharedInfo->num_workers = pcxt->nworkers;
}

/* ----------------------------------------------------------------
 * 		ExecBitmapIndexScanInitializeWorker
 *
 * 		将相关信息从 TOC 复制到 planstate。
 * ----------------------------------------------------------------
 */
void
ExecBitmapIndexScanInitializeWorker(BitmapIndexScanState *node,
									ParallelWorkerContext *pwcxt)
{
	/* 如果没有插桩则不需要此项 */
	if (!node->ss.ps.instrument)
		return;

	node->biss_SharedInfo = (SharedIndexScanInstrumentation *)
		shm_toc_lookup(pwcxt->toc,
					   node->ss.ps.plan->plan_node_id +
					   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
					   false);
}

/* ----------------------------------------------------------------
 * ExecBitmapIndexScanRetrieveInstrumentation
 *
 * 		将位图索引扫描的统计信息从 DSM 传输到私有内存。
 * ----------------------------------------------------------------
 */
void
ExecBitmapIndexScanRetrieveInstrumentation(BitmapIndexScanState *node)
{
	SharedIndexScanInstrumentation *SharedInfo = node->biss_SharedInfo;
	size_t		size;

	if (SharedInfo == NULL)
		return;

	/* 在后端本地内存中创建 SharedInfo 的副本 */
	size = offsetof(SharedIndexScanInstrumentation, winstrument) +
		SharedInfo->num_workers * sizeof(IndexScanInstrumentation);
	node->biss_SharedInfo = palloc(size);
	memcpy(node->biss_SharedInfo, SharedInfo, size);
}
