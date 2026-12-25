/*-------------------------------------------------------------------------
 *
 * execParallel.c
 * 	  并行执行支持例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * This file contains routines that are intended to support setting up,
 * using, and tearing down a ParallelContext from within the PostgreSQL
 * executor.  The ParallelContext machinery will handle starting the
 * workers and ensuring that their state generally matches that of the
 * leader; see src/backend/access/transam/README.parallel for details.
 * However, we must save and restore relevant executor state, such as
 * any ParamListInfo associated with the query, buffer/WAL usage info, and
 * the actual plan to be passed down to the worker.
 *
 * IDENTIFICATION
 *	  src/backend/executor/execParallel.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "executor/execParallel.h"
#include "executor/executor.h"
#include "executor/nodeAgg.h"
#include "executor/nodeAppend.h"
#include "executor/nodeBitmapHeapscan.h"
#include "executor/nodeBitmapIndexscan.h"
#include "executor/nodeCustom.h"
#include "executor/nodeForeignscan.h"
#include "executor/nodeHash.h"
#include "executor/nodeHashjoin.h"
#include "executor/nodeIncrementalSort.h"
#include "executor/nodeIndexonlyscan.h"
#include "executor/nodeIndexscan.h"
#include "executor/nodeMemoize.h"
#include "executor/nodeSeqscan.h"
#include "executor/nodeSort.h"
#include "executor/nodeSubplan.h"
#include "executor/nodeTidrangescan.h"
#include "executor/tqueue.h"
#include "jit/jit.h"
#include "nodes/nodeFuncs.h"
#include "pgstat.h"
#include "storage/proc.h"
#include "tcop/tcopprot.h"
#include "utils/datum.h"
#include "utils/dsa.h"
#include "utils/lsyscache.h"
#include "utils/snapmgr.h"

/*
 * 用于并行执行器通信的魔数。这里我们使用大于任何 32 位整数的常量，
 * 以便各个并行节点可以使用小于 2^32 的值来存储各自的状态。
 */
#define PARALLEL_KEY_EXECUTOR_FIXED		UINT64CONST(0xE000000000000001)
#define PARALLEL_KEY_PLANNEDSTMT		UINT64CONST(0xE000000000000002)
#define PARALLEL_KEY_PARAMLISTINFO		UINT64CONST(0xE000000000000003)
#define PARALLEL_KEY_BUFFER_USAGE		UINT64CONST(0xE000000000000004)
#define PARALLEL_KEY_TUPLE_QUEUE		UINT64CONST(0xE000000000000005)
#define PARALLEL_KEY_INSTRUMENTATION	UINT64CONST(0xE000000000000006)
#define PARALLEL_KEY_DSA				UINT64CONST(0xE000000000000007)
#define PARALLEL_KEY_QUERY_TEXT		UINT64CONST(0xE000000000000008)
#define PARALLEL_KEY_JIT_INSTRUMENTATION UINT64CONST(0xE000000000000009)
#define PARALLEL_KEY_WAL_USAGE			UINT64CONST(0xE00000000000000A)

#define PARALLEL_TUPLE_QUEUE_SIZE		65536

/*
 * 需要传递给并行工作进程的固定大小杂项信息。
 */
typedef struct FixedParallelExecutorState
{
	int64		tuples_needed;	/* 元组上限，参见 ExecSetTupleBound */
	dsa_pointer param_exec;
	int			eflags;
	int			jit_flags;
} FixedParallelExecutorState;

/*
 * 用于累积每个 PlanState 统计信息的 DSM 结构。
 *
 * instrument_options：与 instrument.c 中的含义相同。
 *
 * instrument_offset：首个 NodeInstrumentation 对象相对于本结构起始位置的
 * 偏移量。这将取决于 plan_node_id 数组的长度。
 *
 * num_workers：工作进程数量。
 *
 * num_plan_nodes：计划节点数量。
 *
 * plan_node_id：我们正从中收集并行工作进程统计信息的计划节点数组。
 * 该数组的长度由 num_plan_nodes 给出。
 */
struct SharedExecutorInstrumentation
{
	int			instrument_options;
	int			instrument_offset;
	int			num_workers;
	int			num_plan_nodes;
	int			plan_node_id[FLEXIBLE_ARRAY_MEMBER];

	/*
	 * 其后紧跟 num_plan_nodes * num_workers 个 NodeInstrumentation 对象的数组。
	 */
};
#define GetInstrumentationArray(sei) \
	(StaticAssertVariableIsOfTypeMacro(sei, SharedExecutorInstrumentation *), \
	 (NodeInstrumentation *) (((char *) sei) + sei->instrument_offset))

/* ExecParallelEstimate 的上下文对象。 */
typedef struct ExecParallelEstimateContext
{
	ParallelContext *pcxt;
	int			nnodes;
} ExecParallelEstimateContext;

/* ExecParallelInitializeDSM 的上下文对象。 */
typedef struct ExecParallelInitializeDSMContext
{
	ParallelContext *pcxt;
	SharedExecutorInstrumentation *instrumentation;
	int			nnodes;
} ExecParallelInitializeDSMContext;

/* 在并行主进程中运行的辅助函数。 */
static char *ExecSerializePlan(Plan *plan, EState *estate);
static bool ExecParallelEstimate(PlanState *planstate,
								 ExecParallelEstimateContext *e);
static bool ExecParallelInitializeDSM(PlanState *planstate,
									  ExecParallelInitializeDSMContext *d);
static shm_mq_handle **ExecParallelSetupTupleQueues(ParallelContext *pcxt,
													bool reinitialize);
static bool ExecParallelReInitializeDSM(PlanState *planstate,
										ParallelContext *pcxt);
static bool ExecParallelRetrieveInstrumentation(PlanState *planstate,
												SharedExecutorInstrumentation *instrumentation);

/* 在并行工作进程中运行的辅助函数。 */
static DestReceiver *ExecParallelGetReceiver(dsm_segment *seg, shm_toc *toc);

/*
 * 创建计划的序列化表示，以便发送给每个工作进程。
 */
static char *
ExecSerializePlan(Plan *plan, EState *estate)
{
	PlannedStmt *pstmt;
	ListCell   *lc;

	/* 我们不能直接修改原始计划，因此先制作一份副本。 */
	plan = copyObject(plan);

	/*
	 * 工作进程将启动自己的执行器副本，如果顶层节点有任何 resjunk 项，该副本会
	 * 插入一个垃圾过滤器（junk filter）。我们不希望发生这种情况，因为虽然
	 * resjunk 列不应发回给用户，但在这里元组是发回给另一个后端进程的，而该
	 * 进程很可能需要它们。因此相应地修改目标列表。这算是一种权宜之计；也许
	 * 有更好的办法来实现这一点...
	 */
	foreach(lc, plan->targetlist)
	{
		TargetEntry *tle = lfirst_node(TargetEntry, lc);

		tle->resjunk = false;
	}

	/*
	 * 创建一个虚拟的 PlannedStmt。就我们的目的而言，大多数字段不需要有效，
	 * 但工作进程至少需要一个最小的 PlannedStmt 才能启动执行器。
	 */
	pstmt = makeNode(PlannedStmt);
	pstmt->commandType = CMD_SELECT;
	pstmt->queryId = pgstat_get_my_query_id();
	pstmt->planId = pgstat_get_my_plan_id();
	pstmt->hasReturning = false;
	pstmt->hasModifyingCTE = false;
	pstmt->canSetTag = true;
	pstmt->transientPlan = false;
	pstmt->dependsOnRole = false;
	pstmt->parallelModeNeeded = false;
	pstmt->planTree = plan;
	pstmt->partPruneInfos = estate->es_part_prune_infos;
	pstmt->rtable = estate->es_range_table;
	pstmt->unprunableRelids = estate->es_unpruned_relids;
	pstmt->permInfos = estate->es_rteperminfos;
	pstmt->appendRelations = NIL;
	pstmt->planOrigin = PLAN_STMT_INTERNAL;

	/*
	 * 仅传输并行安全的子计划，为不安全的子计划在列表中留下一个 NULL "空洞"
	 * （以便保留安全子计划的列表索引）。这明确确保工作进程不会尝试运行不安全
	 * 的子计划，甚至不会对其执行 ExecInitNode。这对于保护诸如非并行感知的
	 * FDW 免于陷入麻烦非常重要。
	 */
	pstmt->subplans = NIL;
	foreach(lc, estate->es_plannedstmt->subplans)
	{
		Plan	   *subplan = (Plan *) lfirst(lc);

		if (subplan && !subplan->parallel_safe)
			subplan = NULL;
		pstmt->subplans = lappend(pstmt->subplans, subplan);
	}

	pstmt->rewindPlanIDs = NULL;
	pstmt->rowMarks = NIL;

	/*
	 * 将行标记和结果关系的 relids 传递给并行工作进程。它们可能需要检查这些
	 * 信息以辅助启发式决策。
	 */
	pstmt->rowMarkRelids = estate->es_plannedstmt->rowMarkRelids;
	pstmt->resultRelationRelids = estate->es_plannedstmt->resultRelationRelids;
	pstmt->relationOids = NIL;
	pstmt->invalItems = NIL;	/* 反正工作进程也无法重新规划... */
	pstmt->paramExecTypes = estate->es_plannedstmt->paramExecTypes;
	pstmt->utilityStmt = NULL;
	pstmt->stmt_location = -1;
	pstmt->stmt_len = -1;

	/* 返回虚拟 PlannedStmt 的序列化副本。 */
	return nodeToString(pstmt);
}

/*
 * 并行感知计划节点（偶尔也包括其他节点）可能需要一些在所有并行工作进程
 * 之间共享的状态。在确定 DSM 大小之前，先给它们一次机会在
 * &pcxt->estimator 上调用 shm_toc_estimate_chunk 或 shm_toc_estimate_keys。
 *
 * 顺便统计树中 PlanState 节点的数量，以便知道需要多少个 Instrumentation 结构。
 */
static bool
ExecParallelEstimate(PlanState *planstate, ExecParallelEstimateContext *e)
{
	if (planstate == NULL)
		return false;

	/* 统计此节点。 */
	e->nnodes++;

	switch (nodeTag(planstate))
	{
		case T_SeqScanState:
			if (planstate->plan->parallel_aware)
				ExecSeqScanEstimate((SeqScanState *) planstate,
									e->pcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecSeqScanInstrumentEstimate((SeqScanState *) planstate,
										  e->pcxt);
			break;
		case T_IndexScanState:
			if (planstate->plan->parallel_aware)
				ExecIndexScanEstimate((IndexScanState *) planstate,
									  e->pcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecIndexScanInstrumentEstimate((IndexScanState *) planstate,
											e->pcxt);
			break;
		case T_IndexOnlyScanState:
			if (planstate->plan->parallel_aware)
				ExecIndexOnlyScanEstimate((IndexOnlyScanState *) planstate,
										  e->pcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecIndexOnlyScanInstrumentEstimate((IndexOnlyScanState *) planstate,
												e->pcxt);
			break;
		case T_BitmapIndexScanState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecBitmapIndexScanEstimate((BitmapIndexScanState *) planstate,
										e->pcxt);
			break;
		case T_ForeignScanState:
			if (planstate->plan->parallel_aware)
				ExecForeignScanEstimate((ForeignScanState *) planstate,
										e->pcxt);
			break;
		case T_TidRangeScanState:
			if (planstate->plan->parallel_aware)
				ExecTidRangeScanEstimate((TidRangeScanState *) planstate,
										 e->pcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecTidRangeScanInstrumentEstimate((TidRangeScanState *) planstate,
											   e->pcxt);
			break;
		case T_AppendState:
			if (planstate->plan->parallel_aware)
				ExecAppendEstimate((AppendState *) planstate,
								   e->pcxt);
			break;
		case T_CustomScanState:
			if (planstate->plan->parallel_aware)
				ExecCustomScanEstimate((CustomScanState *) planstate,
									   e->pcxt);
			break;
		case T_BitmapHeapScanState:
			if (planstate->plan->parallel_aware)
				ExecBitmapHeapEstimate((BitmapHeapScanState *) planstate,
									   e->pcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecBitmapHeapInstrumentEstimate((BitmapHeapScanState *) planstate,
											 e->pcxt);
			break;
		case T_HashJoinState:
			if (planstate->plan->parallel_aware)
				ExecHashJoinEstimate((HashJoinState *) planstate,
									 e->pcxt);
			break;
		case T_HashState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecHashEstimate((HashState *) planstate, e->pcxt);
			break;
		case T_SortState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecSortEstimate((SortState *) planstate, e->pcxt);
			break;
		case T_IncrementalSortState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecIncrementalSortEstimate((IncrementalSortState *) planstate, e->pcxt);
			break;
		case T_AggState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecAggEstimate((AggState *) planstate, e->pcxt);
			break;
		case T_MemoizeState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecMemoizeEstimate((MemoizeState *) planstate, e->pcxt);
			break;
		default:
			break;
	}

	return planstate_tree_walker(planstate, ExecParallelEstimate, e);
}

/*
 * 估算序列化指定参数所需的空间大小。
 */
static Size
EstimateParamExecSpace(EState *estate, Bitmapset *params)
{
	int			paramid;
	Size		sz = sizeof(int);

	paramid = -1;
	while ((paramid = bms_next_member(params, paramid)) >= 0)
	{
		Oid			typeOid;
		int16		typLen;
		bool		typByVal;
		ParamExecData *prm;

		prm = &(estate->es_param_exec_vals[paramid]);
		typeOid = list_nth_oid(estate->es_plannedstmt->paramExecTypes,
							   paramid);

		sz = add_size(sz, sizeof(int)); /* paramid 的空间 */

		/* datum/isnull 的空间 */
		if (OidIsValid(typeOid))
			get_typlenbyval(typeOid, &typLen, &typByVal);
		else
		{
			/* 如果没有类型 OID，则像 copyParamList 那样假定按值传递。 */
			typLen = sizeof(Datum);
			typByVal = true;
		}
		sz = add_size(sz,
					  datumEstimateSpace(prm->value, prm->isnull,
										 typByVal, typLen));
	}
	return sz;
}

/*
 * 序列化指定的 PARAM_EXEC 参数。
 *
 * 我们先以 4 字节整数写入参数个数，然后依次写入每个参数的详细信息。
 * 每个参数的详细信息由一个 4 字节的 paramid（参数在执行期内部参数数组
 * 中的位置）以及由 datumSerialize() 序列化的 datum 组成。
 */
static dsa_pointer
SerializeParamExecParams(EState *estate, Bitmapset *params, dsa_area *area)
{
	Size		size;
	int			nparams;
	int			paramid;
	ParamExecData *prm;
	dsa_pointer handle;
	char	   *start_address;

	/* 为当前参数值分配足够的空间。 */
	size = EstimateParamExecSpace(estate, params);
	handle = dsa_allocate(area, size);
	start_address = dsa_get_address(area, handle);

	/* 首先以 4 字节整数写入参数个数。 */
	nparams = bms_num_members(params);
	memcpy(start_address, &nparams, sizeof(int));
	start_address += sizeof(int);

	/* 依次写入每个参数的详细信息。 */
	paramid = -1;
	while ((paramid = bms_next_member(params, paramid)) >= 0)
	{
		Oid			typeOid;
		int16		typLen;
		bool		typByVal;

		prm = &(estate->es_param_exec_vals[paramid]);
		typeOid = list_nth_oid(estate->es_plannedstmt->paramExecTypes,
							   paramid);

		/* 写入 paramid。 */
		memcpy(start_address, &paramid, sizeof(int));
		start_address += sizeof(int);

		/* 写入 datum/isnull */
		if (OidIsValid(typeOid))
			get_typlenbyval(typeOid, &typLen, &typByVal);
		else
		{
			/* 如果没有类型 OID，则像 copyParamList 那样假定按值传递。 */
			typLen = sizeof(Datum);
			typByVal = true;
		}
		datumSerialize(prm->value, prm->isnull, typByVal, typLen,
					   &start_address);
	}

	return handle;
}

/*
 * 恢复指定的 PARAM_EXEC 参数。
 */
static void
RestoreParamExecParams(char *start_address, EState *estate)
{
	int			nparams;
	int			i;
	int			paramid;

	memcpy(&nparams, start_address, sizeof(int));
	start_address += sizeof(int);

	for (i = 0; i < nparams; i++)
	{
		ParamExecData *prm;

		/* 读取 paramid */
		memcpy(&paramid, start_address, sizeof(int));
		start_address += sizeof(int);
		prm = &(estate->es_param_exec_vals[paramid]);

		/* 读取 datum/isnull。 */
		prm->value = datumRestore(&start_address, &prm->isnull);
		prm->execPlan = NULL;
	}
}

/*
 * 初始化用于控制并行执行的动态共享内存段。
 */
static bool
ExecParallelInitializeDSM(PlanState *planstate,
						  ExecParallelInitializeDSMContext *d)
{
	if (planstate == NULL)
		return false;

	/* 如果启用了统计信息收集，则为该节点初始化槽。 */
	if (d->instrumentation != NULL)
		d->instrumentation->plan_node_id[d->nnodes] =
			planstate->plan->plan_node_id;

	/* 统计此节点。 */
	d->nnodes++;

	/*
	 * 调用使用 DSM 的计划节点的初始化函数。
	 *
	 * 大多数计划节点在此不会做任何事情，但分配了 DSM 的计划节点可能需要在
	 * 启动并行工作进程之前初始化 DSM 中的共享状态。它们可以使用
	 * shm_toc_allocate 分配之前估算的空间，并使用 shm_toc_insert 添加之前
	 * 估算的键，这两种操作的目标均为 pcxt->toc。
	 */
	switch (nodeTag(planstate))
	{
		case T_SeqScanState:
			if (planstate->plan->parallel_aware)
				ExecSeqScanInitializeDSM((SeqScanState *) planstate,
										 d->pcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecSeqScanInstrumentInitDSM((SeqScanState *) planstate,
										 d->pcxt);
			break;
		case T_IndexScanState:
			if (planstate->plan->parallel_aware)
				ExecIndexScanInitializeDSM((IndexScanState *) planstate,
										   d->pcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecIndexScanInstrumentInitDSM((IndexScanState *) planstate,
										   d->pcxt);
			break;
		case T_IndexOnlyScanState:
			if (planstate->plan->parallel_aware)
				ExecIndexOnlyScanInitializeDSM((IndexOnlyScanState *) planstate,
											   d->pcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecIndexOnlyScanInstrumentInitDSM((IndexOnlyScanState *) planstate,
											   d->pcxt);
			break;
		case T_BitmapIndexScanState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecBitmapIndexScanInitializeDSM((BitmapIndexScanState *) planstate, d->pcxt);
			break;
		case T_ForeignScanState:
			if (planstate->plan->parallel_aware)
				ExecForeignScanInitializeDSM((ForeignScanState *) planstate,
											 d->pcxt);
			break;
		case T_TidRangeScanState:
			if (planstate->plan->parallel_aware)
				ExecTidRangeScanInitializeDSM((TidRangeScanState *) planstate,
											  d->pcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecTidRangeScanInstrumentInitDSM((TidRangeScanState *) planstate,
											  d->pcxt);
			break;
		case T_AppendState:
			if (planstate->plan->parallel_aware)
				ExecAppendInitializeDSM((AppendState *) planstate,
										d->pcxt);
			break;
		case T_CustomScanState:
			if (planstate->plan->parallel_aware)
				ExecCustomScanInitializeDSM((CustomScanState *) planstate,
											d->pcxt);
			break;
		case T_BitmapHeapScanState:
			if (planstate->plan->parallel_aware)
				ExecBitmapHeapInitializeDSM((BitmapHeapScanState *) planstate,
											d->pcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecBitmapHeapInstrumentInitDSM((BitmapHeapScanState *) planstate,
											d->pcxt);
			break;
		case T_HashJoinState:
			if (planstate->plan->parallel_aware)
				ExecHashJoinInitializeDSM((HashJoinState *) planstate,
										  d->pcxt);
			break;
		case T_HashState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecHashInitializeDSM((HashState *) planstate, d->pcxt);
			break;
		case T_SortState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecSortInitializeDSM((SortState *) planstate, d->pcxt);
			break;
		case T_IncrementalSortState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecIncrementalSortInitializeDSM((IncrementalSortState *) planstate, d->pcxt);
			break;
		case T_AggState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecAggInitializeDSM((AggState *) planstate, d->pcxt);
			break;
		case T_MemoizeState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecMemoizeInitializeDSM((MemoizeState *) planstate, d->pcxt);
			break;
		default:
			break;
	}

	return planstate_tree_walker(planstate, ExecParallelInitializeDSM, d);
}

/*
 * 为后台工作进程设置用于向主后端进程返回元组的响应队列，并启动工作进程。
 */
static shm_mq_handle **
ExecParallelSetupTupleQueues(ParallelContext *pcxt, bool reinitialize)
{
	shm_mq_handle **responseq;
	char	   *tqueuespace;
	int			i;

	/* 如果没有工作进程，则跳过。 */
	if (pcxt->nworkers == 0)
		return NULL;

	/* 为共享内存队列句柄分配内存。 */
	responseq = (shm_mq_handle **)
		palloc(pcxt->nworkers * sizeof(shm_mq_handle *));

	/*
	 * 如果不是重新初始化，则从 DSM 中为队列分配空间；否则，查找已经分配的
	 * 空间。
	 */
	if (!reinitialize)
		tqueuespace =
			shm_toc_allocate(pcxt->toc,
							 mul_size(PARALLEL_TUPLE_QUEUE_SIZE,
									  pcxt->nworkers));
	else
		tqueuespace = shm_toc_lookup(pcxt->toc, PARALLEL_KEY_TUPLE_QUEUE, false);

	/* 创建队列，并成为每个队列的接收方。 */
	for (i = 0; i < pcxt->nworkers; ++i)
	{
		shm_mq	   *mq;

		mq = shm_mq_create(tqueuespace +
						   ((Size) i) * PARALLEL_TUPLE_QUEUE_SIZE,
						   (Size) PARALLEL_TUPLE_QUEUE_SIZE);

		shm_mq_set_receiver(mq, MyProc);
		responseq[i] = shm_mq_attach(mq, pcxt->seg, NULL);
	}

	/* 将队列数组添加到 shm_toc，以便其他进程能够找到它。 */
	if (!reinitialize)
		shm_toc_insert(pcxt->toc, PARALLEL_KEY_TUPLE_QUEUE, tqueuespace);

	/* 返回句柄数组。 */
	return responseq;
}

/*
 * 为后台工作进程执行并返回结果给主后端进程建立所需的基础设施。
 */
ParallelExecutorInfo *
ExecInitParallelPlan(PlanState *planstate, EState *estate,
					 Bitmapset *sendParams, int nworkers,
					 int64 tuples_needed)
{
	ParallelExecutorInfo *pei;
	ParallelContext *pcxt;
	ExecParallelEstimateContext e;
	ExecParallelInitializeDSMContext d;
	FixedParallelExecutorState *fpes;
	char	   *pstmt_data;
	char	   *pstmt_space;
	char	   *paramlistinfo_space;
	BufferUsage *bufusage_space;
	WalUsage   *walusage_space;
	SharedExecutorInstrumentation *instrumentation = NULL;
	SharedJitInstrumentation *jit_instrumentation = NULL;
	int			pstmt_len;
	int			paramlistinfo_len;
	int			instrumentation_len = 0;
	int			jit_instrumentation_len = 0;
	int			instrument_offset = 0;
	Size		dsa_minsize = dsa_minimum_size();
	char	   *query_string;
	int			query_len;

	/*
	 * 如果我们要传递给工作进程的任何 initplan 输出尚未求值，则强制对其求值。
	 *
	 * 为简单起见，这里我们使用 EState 的每输出元组 ExprContext。这存在查询内
	 * 内存泄漏的风险，因为在该 ExprContext 重置之前我们可能会多次经过这里；
	 * 但 ExecSetParamPlan 通常不会在该上下文中泄漏任何内存（见其注释），
	 * 因此似乎不值得为了传入生命周期更短的 ExprContext 而使本函数的 API
	 * 复杂化。将来某天可能需要修改这一点。
	 */
	ExecSetParamPlanMulti(sendParams, GetPerTupleExprContext(estate));

	/* 为返回值分配对象。 */
	pei = palloc0_object(ParallelExecutorInfo);
	pei->finished = false;
	pei->planstate = planstate;

	/* 修正并序列化将要发送给工作进程的计划。 */
	pstmt_data = ExecSerializePlan(planstate->plan, estate);

	/* 创建并行上下文。 */
	pcxt = CreateParallelContext("postgres", "ParallelQueryMain", nworkers);
	pei->pcxt = pcxt;

	/*
	 * 在通知并行上下文创建动态共享内存段之前，我们需要计算它应该有多大。
	 * 估算需要存储的各项数据的空间。
	 */

	/* 估算固定大小状态的空间。 */
	shm_toc_estimate_chunk(&pcxt->estimator,
						   sizeof(FixedParallelExecutorState));
	shm_toc_estimate_keys(&pcxt->estimator, 1);

	/* 估算查询文本的空间。 */
	query_len = strlen(estate->es_sourceText);
	shm_toc_estimate_chunk(&pcxt->estimator, query_len + 1);
	shm_toc_estimate_keys(&pcxt->estimator, 1);

	/* 估算序列化后的 PlannedStmt 的空间。 */
	pstmt_len = strlen(pstmt_data) + 1;
	shm_toc_estimate_chunk(&pcxt->estimator, pstmt_len);
	shm_toc_estimate_keys(&pcxt->estimator, 1);

	/* 估算序列化后的 ParamListInfo 的空间。 */
	paramlistinfo_len = EstimateParamListSpace(estate->es_param_list_info);
	shm_toc_estimate_chunk(&pcxt->estimator, paramlistinfo_len);
	shm_toc_estimate_keys(&pcxt->estimator, 1);

	/*
	 * 估算 BufferUsage 的空间。
	 *
	 * 如果未使用 EXPLAIN 且没有加载关心它的扩展，我们本可以跳过此项。
	 * 但我们无法知道是否有人在查看 pgBufferUsage，因此无条件执行估算。
	 */
	shm_toc_estimate_chunk(&pcxt->estimator,
						   mul_size(sizeof(BufferUsage), pcxt->nworkers));
	shm_toc_estimate_keys(&pcxt->estimator, 1);

	/*
	 * WalUsage 同理。
	 */
	shm_toc_estimate_chunk(&pcxt->estimator,
						   mul_size(sizeof(WalUsage), pcxt->nworkers));
	shm_toc_estimate_keys(&pcxt->estimator, 1);

	/* 估算元组队列的空间。 */
	shm_toc_estimate_chunk(&pcxt->estimator,
						   mul_size(PARALLEL_TUPLE_QUEUE_SIZE, pcxt->nworkers));
	shm_toc_estimate_keys(&pcxt->estimator, 1);

	/*
	 * 给并行感知节点机会追加空间估算，并统计 PlanState 节点的数量。
	 */
	e.pcxt = pcxt;
	e.nnodes = 0;
	ExecParallelEstimate(planstate, &e);

	/* 如果需要，估算统计信息收集所需的空间。 */
	if (estate->es_instrument)
	{
		instrumentation_len =
			offsetof(SharedExecutorInstrumentation, plan_node_id) +
			sizeof(int) * e.nnodes;
		instrumentation_len = MAXALIGN(instrumentation_len);
		instrument_offset = instrumentation_len;
		instrumentation_len +=
			mul_size(sizeof(NodeInstrumentation),
					 mul_size(e.nnodes, nworkers));
		shm_toc_estimate_chunk(&pcxt->estimator, instrumentation_len);
		shm_toc_estimate_keys(&pcxt->estimator, 1);

		/* 如果需要，估算 JIT 统计信息收集所需的空间。 */
		if (estate->es_jit_flags != PGJIT_NONE)
		{
			jit_instrumentation_len =
				offsetof(SharedJitInstrumentation, jit_instr) +
				sizeof(JitInstrumentation) * nworkers;
			shm_toc_estimate_chunk(&pcxt->estimator, jit_instrumentation_len);
			shm_toc_estimate_keys(&pcxt->estimator, 1);
		}
	}

	/* 估算 DSA 区域的空间。 */
	shm_toc_estimate_chunk(&pcxt->estimator, dsa_minsize);
	shm_toc_estimate_keys(&pcxt->estimator, 1);

	/*
	 * InitializeParallelDSM() 会将当前活跃快照传递给并行工作进程，后者用它来
	 * 设置 es_snapshot。确保我们没有在子节点中将 es_snapshot 设置为不同的值。
	 */
	Assert(GetActiveSnapshot() == estate->es_snapshot);

	/* 各方都已经有机会申请空间，现在创建 DSM。 */
	InitializeParallelDSM(pcxt);

	/*
	 * 好了，现在我们有了一个动态共享内存段，它应该足够大，能够存放我们估算
	 * 要放入其中的所有数据，加上 ParallelContext 自身需要存放的其他通用数据
	 * （与执行器无特定关系）。不过，我们申请的空间尚未分配或初始化，因此
	 * 现在完成这一步。
	 */

	/* 存储固定大小的状态。 */
	fpes = shm_toc_allocate(pcxt->toc, sizeof(FixedParallelExecutorState));
	fpes->tuples_needed = tuples_needed;
	fpes->param_exec = InvalidDsaPointer;
	fpes->eflags = estate->es_top_eflags;
	fpes->jit_flags = estate->es_jit_flags;
	shm_toc_insert(pcxt->toc, PARALLEL_KEY_EXECUTOR_FIXED, fpes);

	/* 存储查询字符串 */
	query_string = shm_toc_allocate(pcxt->toc, query_len + 1);
	memcpy(query_string, estate->es_sourceText, query_len + 1);
	shm_toc_insert(pcxt->toc, PARALLEL_KEY_QUERY_TEXT, query_string);

	/* 存储序列化后的 PlannedStmt。 */
	pstmt_space = shm_toc_allocate(pcxt->toc, pstmt_len);
	memcpy(pstmt_space, pstmt_data, pstmt_len);
	shm_toc_insert(pcxt->toc, PARALLEL_KEY_PLANNEDSTMT, pstmt_space);

	/* 存储序列化后的 ParamListInfo。 */
	paramlistinfo_space = shm_toc_allocate(pcxt->toc, paramlistinfo_len);
	shm_toc_insert(pcxt->toc, PARALLEL_KEY_PARAMLISTINFO, paramlistinfo_space);
	SerializeParamList(estate->es_param_list_info, &paramlistinfo_space);

	/* 为每个工作进程的 BufferUsage 分配空间；无需初始化。 */
	bufusage_space = shm_toc_allocate(pcxt->toc,
									  mul_size(sizeof(BufferUsage), pcxt->nworkers));
	shm_toc_insert(pcxt->toc, PARALLEL_KEY_BUFFER_USAGE, bufusage_space);
	pei->buffer_usage = bufusage_space;

	/* WalUsage 同理。 */
	walusage_space = shm_toc_allocate(pcxt->toc,
									  mul_size(sizeof(WalUsage), pcxt->nworkers));
	shm_toc_insert(pcxt->toc, PARALLEL_KEY_WAL_USAGE, walusage_space);
	pei->wal_usage = walusage_space;

	/* 设置工作进程将要写入的元组队列。 */
	pei->tqueue = ExecParallelSetupTupleQueues(pcxt, false);

	/* 不过，我们还不需要 TupleQueueReaders。 */
	pei->reader = NULL;

	/*
	 * 如果提供了统计信息收集选项，则为数据分配空间。这里只进行部分初始化；
	 * 其余部分在 ExecParallelInitializeDSM 期间完成。
	 */
	if (estate->es_instrument)
	{
		NodeInstrumentation *instrument;
		int			i;

		instrumentation = shm_toc_allocate(pcxt->toc, instrumentation_len);
		instrumentation->instrument_options = estate->es_instrument;
		instrumentation->instrument_offset = instrument_offset;
		instrumentation->num_workers = nworkers;
		instrumentation->num_plan_nodes = e.nnodes;
		instrument = GetInstrumentationArray(instrumentation);
		for (i = 0; i < nworkers * e.nnodes; ++i)
			InstrInitNode(&instrument[i], estate->es_instrument, false);
		shm_toc_insert(pcxt->toc, PARALLEL_KEY_INSTRUMENTATION,
					   instrumentation);
		pei->instrumentation = instrumentation;

		if (estate->es_jit_flags != PGJIT_NONE)
		{
			jit_instrumentation = shm_toc_allocate(pcxt->toc,
												   jit_instrumentation_len);
			jit_instrumentation->num_workers = nworkers;
			memset(jit_instrumentation->jit_instr, 0,
				   sizeof(JitInstrumentation) * nworkers);
			shm_toc_insert(pcxt->toc, PARALLEL_KEY_JIT_INSTRUMENTATION,
						   jit_instrumentation);
			pei->jit_instrumentation = jit_instrumentation;
		}
	}

	/*
	 * 创建一个可供主进程和所有工作进程使用的 DSA 区域。（不过，如果创建 DSM
	 * 失败而改用私有内存，则跳过此步。）
	 */
	if (pcxt->seg != NULL)
	{
		char	   *area_space;

		area_space = shm_toc_allocate(pcxt->toc, dsa_minsize);
		shm_toc_insert(pcxt->toc, PARALLEL_KEY_DSA, area_space);
		pei->area = dsa_create_in_place(area_space, dsa_minsize,
										LWTRANCHE_PARALLEL_QUERY_DSA,
										pcxt->seg);

		/*
		 * 如果有参数，则使用 DSA 存储对其进行序列化。我们不敢为此使用主并行查询
		 * DSM，因为参数值发生变化后（从而所需存储空间也发生变化）可能会重新启动
		 * 工作进程。
		 */
		if (!bms_is_empty(sendParams))
		{
			pei->param_exec = SerializeParamExecParams(estate, sendParams,
													   pei->area);
			fpes->param_exec = pei->param_exec;
		}
	}

	/*
	 * 给并行感知节点机会初始化其共享数据。如果 instrumentation->ps_instrument
	 * 存在，此步也会初始化其中的元素。
	 */
	d.pcxt = pcxt;
	d.instrumentation = instrumentation;
	d.nnodes = 0;

	/* 在初始化计划期间安装我们的 DSA 区域。 */
	estate->es_query_dsa = pei->area;
	ExecParallelInitializeDSM(planstate, &d);
	estate->es_query_dsa = NULL;

	/*
	 * 确保情况在我们脚下没有发生变化。这里大概用个 Assert() 就够了，但目前
	 * 还是保守处理。
	 */
	if (e.nnodes != d.nnodes)
		elog(ERROR, "inconsistent count of PlanState nodes");

	/* 好了，一切准备就绪。 */
	return pei;
}

/*
 * 设置用于读取并行子计划结果的元组队列读取器。
 *
 * 之所以将其与 ExecInitParallelPlan() 分开，是因为我们可以在执行此步之前
 * 就启动工作进程，让它们先开始干活。
 */
void
ExecParallelCreateReaders(ParallelExecutorInfo *pei)
{
	int			nworkers = pei->pcxt->nworkers_launched;
	int			i;

	Assert(pei->reader == NULL);

	if (nworkers > 0)
	{
		pei->reader = (TupleQueueReader **)
			palloc(nworkers * sizeof(TupleQueueReader *));

		for (i = 0; i < nworkers; i++)
		{
			shm_mq_set_handle(pei->tqueue[i],
							  pei->pcxt->worker[i].bgwhandle);
			pei->reader[i] = CreateTupleQueueReader(pei->tqueue[i]);
		}
	}
}

/*
 * 在启动一批新的工作进程之前，重新初始化并行执行器共享内存状态。
 */
void
ExecParallelReinitialize(PlanState *planstate,
						 ParallelExecutorInfo *pei,
						 Bitmapset *sendParams)
{
	EState	   *estate = planstate->state;
	FixedParallelExecutorState *fpes;

	/* 旧的工作进程必须已经关闭 */
	Assert(pei->finished);

	/*
	 * 如果我们要传递给工作进程的任何 initplan 输出尚未求值，则强制对其求值
	 * （参见 ExecInitParallelPlan 中的注释）。
	 */
	ExecSetParamPlanMulti(sendParams, GetPerTupleExprContext(estate));

	ReinitializeParallelDSM(pei->pcxt);
	pei->tqueue = ExecParallelSetupTupleQueues(pei->pcxt, true);
	pei->reader = NULL;
	pei->finished = false;

	fpes = shm_toc_lookup(pei->pcxt->toc, PARALLEL_KEY_EXECUTOR_FIXED, false);

	/* 释放上一轮中所有已序列化的参数。 */
	if (DsaPointerIsValid(fpes->param_exec))
	{
		dsa_free(pei->area, fpes->param_exec);
		fpes->param_exec = InvalidDsaPointer;
	}

	/* 如果需要，序列化当前参数值。 */
	if (!bms_is_empty(sendParams))
	{
		pei->param_exec = SerializeParamExecParams(estate, sendParams,
												   pei->area);
		fpes->param_exec = pei->param_exec;
	}

	/* 遍历计划树，让每个子节点重置关联状态。 */
	estate->es_query_dsa = pei->area;
	ExecParallelReInitializeDSM(planstate, pei->pcxt);
	estate->es_query_dsa = NULL;
}

/*
 * 遍历计划树，以重新初始化每个节点的动态共享内存状态
 */
static bool
ExecParallelReInitializeDSM(PlanState *planstate,
							ParallelContext *pcxt)
{
	if (planstate == NULL)
		return false;

	/*
	 * 调用使用 DSM 的计划节点的重新初始化函数。
	 */
	switch (nodeTag(planstate))
	{
		case T_SeqScanState:
			if (planstate->plan->parallel_aware)
				ExecSeqScanReInitializeDSM((SeqScanState *) planstate,
										   pcxt);
			break;
		case T_IndexScanState:
			if (planstate->plan->parallel_aware)
				ExecIndexScanReInitializeDSM((IndexScanState *) planstate,
											 pcxt);
			break;
		case T_IndexOnlyScanState:
			if (planstate->plan->parallel_aware)
				ExecIndexOnlyScanReInitializeDSM((IndexOnlyScanState *) planstate,
												 pcxt);
			break;
		case T_ForeignScanState:
			if (planstate->plan->parallel_aware)
				ExecForeignScanReInitializeDSM((ForeignScanState *) planstate,
											   pcxt);
			break;
		case T_TidRangeScanState:
			if (planstate->plan->parallel_aware)
				ExecTidRangeScanReInitializeDSM((TidRangeScanState *) planstate,
												pcxt);
			break;
		case T_AppendState:
			if (planstate->plan->parallel_aware)
				ExecAppendReInitializeDSM((AppendState *) planstate, pcxt);
			break;
		case T_CustomScanState:
			if (planstate->plan->parallel_aware)
				ExecCustomScanReInitializeDSM((CustomScanState *) planstate,
											  pcxt);
			break;
		case T_BitmapHeapScanState:
			if (planstate->plan->parallel_aware)
				ExecBitmapHeapReInitializeDSM((BitmapHeapScanState *) planstate,
											  pcxt);
			break;
		case T_HashJoinState:
			if (planstate->plan->parallel_aware)
				ExecHashJoinReInitializeDSM((HashJoinState *) planstate,
											pcxt);
			break;
		case T_BitmapIndexScanState:
		case T_HashState:
		case T_SortState:
		case T_IncrementalSortState:
		case T_MemoizeState:
			/* 这些节点有 DSM 状态，但无需重新初始化 */
			break;

		default:
			break;
	}

	return planstate_tree_walker(planstate, ExecParallelReInitializeDSM, pcxt);
}

/*
 * 从动态共享内存中复制有关此节点及其后代节点的统计信息。
 */
static bool
ExecParallelRetrieveInstrumentation(PlanState *planstate,
									SharedExecutorInstrumentation *instrumentation)
{
	NodeInstrumentation *instrument;
	int			i;
	int			n;
	int			ibytes;
	int			plan_node_id = planstate->plan->plan_node_id;
	MemoryContext oldcontext;

	/* 查找此节点对应的统计信息。 */
	for (i = 0; i < instrumentation->num_plan_nodes; ++i)
		if (instrumentation->plan_node_id[i] == plan_node_id)
			break;
	if (i >= instrumentation->num_plan_nodes)
		elog(ERROR, "plan node %d not found", plan_node_id);

	/* 累积所有工作进程的统计数据。 */
	instrument = GetInstrumentationArray(instrumentation);
	instrument += i * instrumentation->num_workers;
	for (n = 0; n < instrumentation->num_workers; ++n)
		InstrAggNode(planstate->instrument, &instrument[n]);

	/*
	 * 同时存储每个工作进程的明细信息。
	 *
	 * 工作进程的统计信息应当与常规统计信息在同一个内存上下文中分配，即每查询
	 * 上下文。切换到每查询内存上下文。
	 */
	oldcontext = MemoryContextSwitchTo(planstate->state->es_query_cxt);
	ibytes = mul_size(instrumentation->num_workers, sizeof(NodeInstrumentation));
	planstate->worker_instrument =
		palloc(ibytes + offsetof(WorkerNodeInstrumentation, instrument));
	MemoryContextSwitchTo(oldcontext);

	planstate->worker_instrument->num_workers = instrumentation->num_workers;
	memcpy(&planstate->worker_instrument->instrument, instrument, ibytes);

	/* 执行任何需要按节点类型完成的工作。 */
	switch (nodeTag(planstate))
	{
		case T_IndexScanState:
			ExecIndexScanRetrieveInstrumentation((IndexScanState *) planstate);
			break;
		case T_IndexOnlyScanState:
			ExecIndexOnlyScanRetrieveInstrumentation((IndexOnlyScanState *) planstate);
			break;
		case T_BitmapIndexScanState:
			ExecBitmapIndexScanRetrieveInstrumentation((BitmapIndexScanState *) planstate);
			break;
		case T_SortState:
			ExecSortRetrieveInstrumentation((SortState *) planstate);
			break;
		case T_IncrementalSortState:
			ExecIncrementalSortRetrieveInstrumentation((IncrementalSortState *) planstate);
			break;
		case T_HashState:
			ExecHashRetrieveInstrumentation((HashState *) planstate);
			break;
		case T_AggState:
			ExecAggRetrieveInstrumentation((AggState *) planstate);
			break;
		case T_MemoizeState:
			ExecMemoizeRetrieveInstrumentation((MemoizeState *) planstate);
			break;
		case T_BitmapHeapScanState:
			ExecBitmapHeapRetrieveInstrumentation((BitmapHeapScanState *) planstate);
			break;
		case T_SeqScanState:
			ExecSeqScanRetrieveInstrumentation((SeqScanState *) planstate);
			break;
		case T_TidRangeScanState:
			ExecTidRangeScanRetrieveInstrumentation((TidRangeScanState *) planstate);
			break;
		default:
			break;
	}

	return planstate_tree_walker(planstate, ExecParallelRetrieveInstrumentation,
								 instrumentation);
}

/*
 * 累加来自工作进程的动态共享内存 JIT 统计信息。
 */
static void
ExecParallelRetrieveJitInstrumentation(PlanState *planstate,
									   SharedJitInstrumentation *shared_jit)
{
	JitInstrumentation *combined;
	int			ibytes;

	int			n;

	/*
	 * 将工作进程的 JIT 统计信息累积到汇总的 JIT 统计信息中，如果需要则分配它。
	 */
	if (!planstate->state->es_jit_worker_instr)
		planstate->state->es_jit_worker_instr =
			MemoryContextAllocZero(planstate->state->es_query_cxt, sizeof(JitInstrumentation));
	combined = planstate->state->es_jit_worker_instr;

	/* 累积所有工作进程的统计信息。 */
	for (n = 0; n < shared_jit->num_workers; ++n)
		InstrJitAgg(combined, &shared_jit->jit_instr[n]);

	/*
	 * 存储每个工作进程的明细信息。
	 *
	 * 与 ExecParallelRetrieveInstrumentation() 类似，在每查询内存上下文中分配
	 * 该统计信息。
	 */
	ibytes = offsetof(SharedJitInstrumentation, jit_instr)
		+ mul_size(shared_jit->num_workers, sizeof(JitInstrumentation));
	planstate->worker_jit_instrument =
		MemoryContextAlloc(planstate->state->es_query_cxt, ibytes);

	memcpy(planstate->worker_jit_instrument, shared_jit, ibytes);
}

/*
 * 结束并行执行。等待并行工作进程完成，并累积其缓冲区/WAL 使用情况。
 */
void
ExecParallelFinish(ParallelExecutorInfo *pei)
{
	int			nworkers = pei->pcxt->nworkers_launched;
	int			i;

	/* 如果连续调用两次，使其成为空操作。 */
	if (pei->finished)
		return;

	/*
	 * 尽快分离元组队列，以便任何仍在运行的工作进程能注意到不再需要更多结果。
	 */
	if (pei->tqueue != NULL)
	{
		for (i = 0; i < nworkers; i++)
			shm_mq_detach(pei->tqueue[i]);
		pfree(pei->tqueue);
		pei->tqueue = NULL;
	}

	/*
	 * 在等待工作进程完成的同时，清理元组队列读取器。（任何其他本地清理也可以
	 * 在这里完成。）
	 */
	if (pei->reader != NULL)
	{
		for (i = 0; i < nworkers; i++)
			DestroyTupleQueueReader(pei->reader[i]);
		pfree(pei->reader);
		pei->reader = NULL;
	}

	/* 现在等待工作进程完成。 */
	WaitForParallelWorkersToFinish(pei->pcxt);

	/*
	 * 接下来累积缓冲区/WAL 使用情况。（这必须等待工作进程完成，否则可能会
	 * 得到不完整的数据。）
	 */
	for (i = 0; i < nworkers; i++)
		InstrAccumParallelQuery(&pei->buffer_usage[i], &pei->wal_usage[i]);

	pei->finished = true;
}

/*
 * 累积统计信息，然后清理在 ExecParallelFinish 之后仍然存在的任何
 * ParallelExecutorInfo 资源。我们之所以将这些例程分开，是因为调用方可能
 * 希望在 ExecParallelFinish 之后、调用本例程之前检查 DSM 的内容。
 */
void
ExecParallelCleanup(ParallelExecutorInfo *pei)
{
	/* 如有统计信息，则予以累积。 */
	if (pei->instrumentation)
		ExecParallelRetrieveInstrumentation(pei->planstate,
											pei->instrumentation);

	/* 如有 JIT 统计信息，则予以累积。 */
	if (pei->jit_instrumentation)
		ExecParallelRetrieveJitInstrumentation(pei->planstate,
											   pei->jit_instrumentation);

	/* 释放所有已序列化的参数。 */
	if (DsaPointerIsValid(pei->param_exec))
	{
		dsa_free(pei->area, pei->param_exec);
		pei->param_exec = InvalidDsaPointer;
	}
	if (pei->area != NULL)
	{
		dsa_detach(pei->area);
		pei->area = NULL;
	}
	if (pei->pcxt != NULL)
	{
		DestroyParallelContext(pei->pcxt);
		pei->pcxt = NULL;
	}
	pfree(pei);
}

/*
 * 创建一个 DestReceiver，用于将我们产生的元组写入为此目的指定的 shm_mq。
 */
static DestReceiver *
ExecParallelGetReceiver(dsm_segment *seg, shm_toc *toc)
{
	char	   *mqspace;
	shm_mq	   *mq;

	mqspace = shm_toc_lookup(toc, PARALLEL_KEY_TUPLE_QUEUE, false);
	mqspace += ParallelWorkerNumber * PARALLEL_TUPLE_QUEUE_SIZE;
	mq = (shm_mq *) mqspace;
	shm_mq_set_sender(mq, MyProc);
	return CreateTupleQueueDestReceiver(shm_mq_attach(mq, seg, NULL));
}

/*
 * 为待执行的 PlannedStmt 创建一个 QueryDesc 并返回它。
 */
static QueryDesc *
ExecParallelGetQueryDesc(shm_toc *toc, DestReceiver *receiver,
						 int instrument_options)
{
	char	   *pstmtspace;
	char	   *paramspace;
	PlannedStmt *pstmt;
	ParamListInfo paramLI;
	char	   *queryString;

	/* 从共享内存获取查询字符串 */
	queryString = shm_toc_lookup(toc, PARALLEL_KEY_QUERY_TEXT, false);

	/* 重建主进程提供的 PlannedStmt。 */
	pstmtspace = shm_toc_lookup(toc, PARALLEL_KEY_PLANNEDSTMT, false);
	pstmt = (PlannedStmt *) stringToNode(pstmtspace);

	/* 重建 ParamListInfo。 */
	paramspace = shm_toc_lookup(toc, PARALLEL_KEY_PARAMLISTINFO, false);
	paramLI = RestoreParamList(&paramspace);

	/* 为该查询创建 QueryDesc。 */
	return CreateQueryDesc(pstmt,
						   queryString,
						   GetActiveSnapshot(), InvalidSnapshot,
						   receiver, paramLI, NULL, instrument_options);
}

/*
 * 将此节点及其后代节点的统计信息复制到动态共享内存中，以便并行主进程
 * 能够读取。
 */
static bool
ExecParallelReportInstrumentation(PlanState *planstate,
								  SharedExecutorInstrumentation *instrumentation)
{
	int			i;
	int			plan_node_id = planstate->plan->plan_node_id;
	NodeInstrumentation *instrument;

	InstrEndLoop(planstate->instrument);

	/*
	 * 如果我们把 ps_instrument 中的 plan_node_id 值排好序，这里就可以使用
	 * 二分查找。将来如果要下推足够大的计划树，这可能会很重要。目前先用简单
	 * 粗暴的线性方式。
	 */
	for (i = 0; i < instrumentation->num_plan_nodes; ++i)
		if (instrumentation->plan_node_id[i] == plan_node_id)
			break;
	if (i >= instrumentation->num_plan_nodes)
		elog(ERROR, "plan node %d not found", plan_node_id);

	/*
	 * 将我们的统计数据累加到每节点、每工作进程的总计中。如果我们重新启动了
	 * 工作进程，这里可能会执行不止一次。
	 */
	instrument = GetInstrumentationArray(instrumentation);
	instrument += i * instrumentation->num_workers;
	Assert(IsParallelWorker());
	Assert(ParallelWorkerNumber < instrumentation->num_workers);
	InstrAggNode(&instrument[ParallelWorkerNumber], planstate->instrument);

	return planstate_tree_walker(planstate, ExecParallelReportInstrumentation,
								 instrumentation);
}

/*
 * 使用从共享内存中获取的信息初始化 PlanState 及其后代节点。这必须在执行器
 * 分配并初始化 PlanState 之后完成，即在 ExecutorStart() 之后。
 */
static bool
ExecParallelInitializeWorker(PlanState *planstate, ParallelWorkerContext *pwcxt)
{
	if (planstate == NULL)
		return false;

	switch (nodeTag(planstate))
	{
		case T_SeqScanState:
			if (planstate->plan->parallel_aware)
				ExecSeqScanInitializeWorker((SeqScanState *) planstate, pwcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecSeqScanInstrumentInitWorker((SeqScanState *) planstate, pwcxt);
			break;
		case T_IndexScanState:
			if (planstate->plan->parallel_aware)
				ExecIndexScanInitializeWorker((IndexScanState *) planstate,
											  pwcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecIndexScanInstrumentInitWorker((IndexScanState *) planstate,
											  pwcxt);
			break;
		case T_IndexOnlyScanState:
			if (planstate->plan->parallel_aware)
				ExecIndexOnlyScanInitializeWorker((IndexOnlyScanState *) planstate,
												  pwcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecIndexOnlyScanInstrumentInitWorker((IndexOnlyScanState *) planstate,
												  pwcxt);
			break;
		case T_BitmapIndexScanState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecBitmapIndexScanInitializeWorker((BitmapIndexScanState *) planstate,
												pwcxt);
			break;
		case T_ForeignScanState:
			if (planstate->plan->parallel_aware)
				ExecForeignScanInitializeWorker((ForeignScanState *) planstate,
												pwcxt);
			break;
		case T_TidRangeScanState:
			if (planstate->plan->parallel_aware)
				ExecTidRangeScanInitializeWorker((TidRangeScanState *) planstate,
												 pwcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecTidRangeScanInstrumentInitWorker((TidRangeScanState *) planstate,
												 pwcxt);
			break;
		case T_AppendState:
			if (planstate->plan->parallel_aware)
				ExecAppendInitializeWorker((AppendState *) planstate, pwcxt);
			break;
		case T_CustomScanState:
			if (planstate->plan->parallel_aware)
				ExecCustomScanInitializeWorker((CustomScanState *) planstate,
											   pwcxt);
			break;
		case T_BitmapHeapScanState:
			if (planstate->plan->parallel_aware)
				ExecBitmapHeapInitializeWorker((BitmapHeapScanState *) planstate,
											   pwcxt);
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecBitmapHeapInstrumentInitWorker((BitmapHeapScanState *) planstate,
											   pwcxt);
			break;
		case T_HashJoinState:
			if (planstate->plan->parallel_aware)
				ExecHashJoinInitializeWorker((HashJoinState *) planstate,
											 pwcxt);
			break;
		case T_HashState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecHashInitializeWorker((HashState *) planstate, pwcxt);
			break;
		case T_SortState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecSortInitializeWorker((SortState *) planstate, pwcxt);
			break;
		case T_IncrementalSortState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecIncrementalSortInitializeWorker((IncrementalSortState *) planstate,
												pwcxt);
			break;
		case T_AggState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecAggInitializeWorker((AggState *) planstate, pwcxt);
			break;
		case T_MemoizeState:
			/* 即使不是并行感知的，也用于 EXPLAIN ANALYZE */
			ExecMemoizeInitializeWorker((MemoizeState *) planstate, pwcxt);
			break;
		default:
			break;
	}

	return planstate_tree_walker(planstate, ExecParallelInitializeWorker,
								 pwcxt);
}

/*
 * 并行查询工作进程的主入口点。
 *
 * 我们从 ParallelWorkerMain 进入此函数，因此创建合理并行环境所需的设置
 * 已经完成；ParallelWorkerMain 会处理事务状态、组合 CID 映射以及 GUC 值等
 * 事务，所以我们在此无需关心这些内容。
 *
 * 我们的任务是处理执行器特有的事务。并行组主进程会存入一个序列化后的
 * PlannedStmt，我们的工作就是执行该计划并将结果元组写入相应的元组队列。
 * 完成此任务所需的各种辅助信息也存储在 dsm_segment 中，可通过 shm_toc
 * 访问。
 */
void
ParallelQueryMain(dsm_segment *seg, shm_toc *toc)
{
	FixedParallelExecutorState *fpes;
	BufferUsage *buffer_usage;
	WalUsage   *wal_usage;
	DestReceiver *receiver;
	QueryDesc  *queryDesc;
	SharedExecutorInstrumentation *instrumentation;
	SharedJitInstrumentation *jit_instrumentation;
	int			instrument_options = 0;
	void	   *area_space;
	dsa_area   *area;
	ParallelWorkerContext pwcxt;

	/* 获取固定大小状态。 */
	fpes = shm_toc_lookup(toc, PARALLEL_KEY_EXECUTOR_FIXED, false);

	/* 设置 DestReceiver、SharedExecutorInstrumentation 和 QueryDesc。 */
	receiver = ExecParallelGetReceiver(seg, toc);
	instrumentation = shm_toc_lookup(toc, PARALLEL_KEY_INSTRUMENTATION, true);
	if (instrumentation != NULL)
		instrument_options = instrumentation->instrument_options;
	jit_instrumentation = shm_toc_lookup(toc, PARALLEL_KEY_JIT_INSTRUMENTATION,
										 true);
	queryDesc = ExecParallelGetQueryDesc(toc, receiver, instrument_options);

	/* 为各个工作进程设置 debug_query_string */
	debug_query_string = queryDesc->sourceText;

	/* 上报工作进程的查询，以便监控 */
	pgstat_report_activity(STATE_RUNNING, debug_query_string);

	/* 附加到动态共享内存区域。 */
	area_space = shm_toc_lookup(toc, PARALLEL_KEY_DSA, false);
	area = dsa_attach_in_place(area_space, seg);

	/* 启动执行器 */
	queryDesc->plannedstmt->jitFlags = fpes->jit_flags;
	ExecutorStart(queryDesc, fpes->eflags);

	/* 并行工作进程的特殊执行器初始化步骤 */
	queryDesc->planstate->state->es_query_dsa = area;
	if (DsaPointerIsValid(fpes->param_exec))
	{
		char	   *paramexec_space;

		paramexec_space = dsa_get_address(area, fpes->param_exec);
		RestoreParamExecParams(paramexec_space, queryDesc->estate);
	}
	pwcxt.toc = toc;
	pwcxt.seg = seg;
	ExecParallelInitializeWorker(queryDesc->planstate, &pwcxt);

	/* 向下传递元组上限（如有） */
	ExecSetTupleBound(fpes->tuples_needed, queryDesc->planstate);

	/*
	 * 准备在查询执行期间跟踪缓冲区/WAL 使用情况。
	 *
	 * 我们在启动执行器之后执行此步，以与主进程保持一致；主进程同样不统计
	 * 执行器启动期间发生的缓冲区访问和 WAL 活动。
	 */
	InstrStartParallelQuery();

	/*
	 * 运行计划。如果我们指定了元组上限，注意不要请求超过该数量的元组。
	 */
	ExecutorRun(queryDesc,
				ForwardScanDirection,
				fpes->tuples_needed < 0 ? (int64) 0 : fpes->tuples_needed);

	/* 关闭执行器 */
	ExecutorFinish(queryDesc);

	/* 上报并行执行期间的缓冲区/WAL 使用情况。 */
	buffer_usage = shm_toc_lookup(toc, PARALLEL_KEY_BUFFER_USAGE, false);
	wal_usage = shm_toc_lookup(toc, PARALLEL_KEY_WAL_USAGE, false);
	InstrEndParallelQuery(&buffer_usage[ParallelWorkerNumber],
						  &wal_usage[ParallelWorkerNumber]);

	/* 如果设置了任何统计信息收集选项，则上报统计数据。 */
	if (instrumentation != NULL)
		ExecParallelReportInstrumentation(queryDesc->planstate,
										  instrumentation);

	/* 如有 JIT 统计数据，则予以上报 */
	if (queryDesc->estate->es_jit && jit_instrumentation != NULL)
	{
		Assert(ParallelWorkerNumber < jit_instrumentation->num_workers);
		jit_instrumentation->jit_instr[ParallelWorkerNumber] =
			queryDesc->estate->es_jit->instr;
	}

	/* 必须在捕获统计信息之后执行此步。 */
	ExecutorEnd(queryDesc);

	/* Cleanup. */
	dsa_detach(area);
	FreeQueryDesc(queryDesc);
	receiver->rDestroy(receiver);
}
