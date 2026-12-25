/*-------------------------------------------------------------------------
 *
 * nodeHash.c
 * 	  用于为哈希连接对关系执行哈希的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeHash.c
 *
 * See note on parallelism in nodeHashjoin.c.
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		MultiExecHash	- 生成关系的内存哈希表
 * 		ExecInitHash	- 初始化节点和子节点
 * 		ExecEndHash		- 关闭节点和子节点
 */

#include "postgres.h"

#include <math.h>
#include <limits.h>

#include "access/htup_details.h"
#include "access/parallel.h"
#include "catalog/pg_statistic.h"
#include "commands/tablespace.h"
#include "executor/executor.h"
#include "executor/hashjoin.h"
#include "executor/instrument.h"
#include "executor/nodeHash.h"
#include "executor/nodeHashjoin.h"
#include "miscadmin.h"
#include "port/pg_bitutils.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"
#include "utils/syscache.h"
#include "utils/tuplestore.h"
#include "utils/wait_event.h"

static void ExecHashIncreaseNumBatches(HashJoinTable hashtable);
static void ExecHashIncreaseNumBuckets(HashJoinTable hashtable);
static void ExecParallelHashIncreaseNumBatches(HashJoinTable hashtable);
static void ExecParallelHashIncreaseNumBuckets(HashJoinTable hashtable);
static void ExecHashBuildSkewHash(HashState *hashstate,
								  HashJoinTable hashtable, Hash *node,
								  int mcvsToUse);
static void ExecHashSkewTableInsert(HashJoinTable hashtable,
									TupleTableSlot *slot,
									uint32 hashvalue,
									int bucketNumber);
static void ExecHashRemoveNextSkewBucket(HashJoinTable hashtable);

static void *dense_alloc(HashJoinTable hashtable, Size size);
static HashJoinTuple ExecParallelHashTupleAlloc(HashJoinTable hashtable,
												size_t size,
												dsa_pointer *shared);
static void MultiExecPrivateHash(HashState *node);
static void MultiExecParallelHash(HashState *node);
static inline HashJoinTuple ExecParallelHashFirstTuple(HashJoinTable hashtable,
													   int bucketno);
static inline HashJoinTuple ExecParallelHashNextTuple(HashJoinTable hashtable,
													  HashJoinTuple tuple);
static inline void ExecParallelHashPushTuple(dsa_pointer_atomic *head,
											 HashJoinTuple tuple,
											 dsa_pointer tuple_shared);
static void ExecParallelHashJoinSetUpBatches(HashJoinTable hashtable, int nbatch);
static void ExecParallelHashEnsureBatchAccessors(HashJoinTable hashtable);
static void ExecParallelHashRepartitionFirst(HashJoinTable hashtable);
static void ExecParallelHashRepartitionRest(HashJoinTable hashtable);
static HashMemoryChunk ExecParallelHashPopChunkQueue(HashJoinTable hashtable,
													 dsa_pointer *shared);
static bool ExecParallelHashTuplePrealloc(HashJoinTable hashtable,
										  int batchno,
										  size_t size);
static void ExecParallelHashMergeCounters(HashJoinTable hashtable);
static void ExecParallelHashCloseBatchAccessors(HashJoinTable hashtable);


/* ----------------------------------------------------------------
 * 		ExecHash
 *
 * 		用于形式合规的桩函数
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecHash(PlanState *pstate)
{
	elog(ERROR, "Hash node does not support ExecProcNode call convention");
	return NULL;
}

/* ----------------------------------------------------------------
 * 		MultiExecHash
 *
 * 		为哈希连接构建哈希表，如果需要多个批次则执行分区。
 * ----------------------------------------------------------------
 */
Node *
MultiExecHash(HashState *node)
{
	/* 必须提供我们自己的插桩支持 */
	if (node->ps.instrument)
		InstrStartNode(node->ps.instrument);

	if (node->parallel_state != NULL)
		MultiExecParallelHash(node);
	else
		MultiExecPrivateHash(node);

	/* 必须提供我们自己的插桩支持 */
	if (node->ps.instrument)
		InstrStopNode(node->ps.instrument, node->hashtable->reportTuples);

	/*
	 * 我们不直接返回哈希表，因为它不是 Node 的子类型，直接返回会违反
	 * MultiExecProcNode API。相反，我们的父 Hashjoin 节点预期知道如何从我们
	 * 的节点状态中取出它。这不太美观，但不太值得清理，因为除此之外 Hashjoin
	 * 还了解 Hash 的许多内部细节。
	 */
	return NULL;
}

/* ----------------------------------------------------------------
 * 		MultiExecPrivateHash
 *
 * 		并行无感知（parallel-oblivious）版本，构建后端私有的哈希表和
 * 		（如有必要）批次文件。
 * ----------------------------------------------------------------
 */
static void
MultiExecPrivateHash(HashState *node)
{
	PlanState  *outerNode;
	HashJoinTable hashtable;
	TupleTableSlot *slot;
	ExprContext *econtext;
	double		nullTuples = 0;

	/*
	 * 从节点获取状态信息
	 */
	outerNode = outerPlanState(node);
	hashtable = node->hashtable;

	/*
	 * 设置表达式上下文
	 */
	econtext = node->ps.ps_ExprContext;

	/*
	 * 从 Hash 节点下方的节点获取所有元组，并将可能匹配的元组插入哈希表
	 * （或临时文件）。对于因为连接键为 NULL 而不可能匹配的元组，将其转储到
	 * 单独的 tuplestore 中；如果不需要以空值扩展形式输出它们，则直接丢弃。
	 */
	for (;;)
	{
		bool		isnull;
		Datum		hashdatum;

		slot = ExecProcNode(outerNode);
		if (TupIsNull(slot))
			break;
		/* 我们必须计算哈希值 */
		econtext->ecxt_outertuple = slot;

		ResetExprContext(econtext);

		hashdatum = ExecEvalExprSwitchContext(node->hash_expr, econtext,
											  &isnull);

		if (!isnull)
		{
			/* 连接键非 NULL 的正常情况 */
			uint32		hashvalue = DatumGetUInt32(hashdatum);
			int			bucketNumber;

			bucketNumber = ExecHashGetSkewBucket(hashtable, hashvalue);
			if (bucketNumber != INVALID_SKEW_BUCKET_NO)
			{
				/* 它是倾斜元组，因此放入倾斜哈希表中 */
				ExecHashSkewTableInsert(hashtable, slot, hashvalue,
										bucketNumber);
			}
			else
			{
				/* 不适用倾斜优化，因此正常插入 */
				ExecHashTableInsert(hashtable, slot, hashvalue);
			}
			hashtable->totalTuples += 1;
		}
		else if (node->keep_null_tuples)
		{
			/* 连接键为 NULL，但必须保存该元组以便稍后输出 */
			if (node->null_tuple_store == NULL)
				node->null_tuple_store = ExecHashBuildNullTupleStore(hashtable);
			tuplestore_puttupleslot(node->null_tuple_store, slot);
			nullTuples += 1;
		}
		/* 否则我们可以立即丢弃该元组 */
	}

	/* 必要时调整哈希表大小（超过了 NTUP_PER_BUCKET） */
	if (hashtable->nbuckets != hashtable->nbuckets_optimal)
		ExecHashIncreaseNumBuckets(hashtable);

	/* 将桶计入 spaceUsed（会在 EXPLAIN ANALYZE 中报告） */
	hashtable->spaceUsed += hashtable->nbuckets * sizeof(HashJoinTuple);
	if (hashtable->spaceUsed > hashtable->spacePeak)
		hashtable->spacePeak = hashtable->spaceUsed;

	/* 报告输出的元组总数（不包括被丢弃的元组） */
	hashtable->reportTuples = hashtable->totalTuples + nullTuples;
}

/* ----------------------------------------------------------------
 * 		MultiExecParallelHash
 *
 * 		并行感知（parallel-aware）版本，由一组协作后端共同构建共享哈希表
 * 		和（如有必要）批次文件。
 * ----------------------------------------------------------------
 */
static void
MultiExecParallelHash(HashState *node)
{
	ParallelHashJoinState *pstate;
	PlanState  *outerNode;
	HashJoinTable hashtable;
	TupleTableSlot *slot;
	ExprContext *econtext;
	Barrier    *build_barrier;
	int			i;

	/*
	 * 从节点获取状态信息
	 */
	outerNode = outerPlanState(node);
	hashtable = node->hashtable;

	/*
	 * 设置表达式上下文
	 */
	econtext = node->ps.ps_ExprContext;

	/*
	 * 同步并行哈希表构建。在此阶段，我们知道共享哈希表已由或正在由
	 * ExecHashTableCreate() 设置，但不知道对等进程是否已从那里返回，或是否
	 * 已到达 MultiExecParallelHash()，若已到达又进行到了哪一步。为此，我们
	 * 检查 build_barrier 阶段，然后跳转到构建算法中的正确步骤。
	 */
	pstate = hashtable->parallel_state;
	build_barrier = &pstate->build_barrier;
	Assert(BarrierPhase(build_barrier) >= PHJ_BUILD_ALLOCATE);
	switch (BarrierPhase(build_barrier))
	{
		case PHJ_BUILD_ALLOCATE:

			/*
			 * 要么是我刚在 ExecHashTableCreate() 中分配了初始哈希表，要么是其他
			 * 进程正在这样做。无论哪种情况，都等待所有人到达此处以便继续。
			 */
			BarrierArriveAndWait(build_barrier, WAIT_EVENT_HASH_BUILD_ALLOCATE);
			pg_fallthrough;

		case PHJ_BUILD_HASH_INNER:

			/*
			 * 现在可以开始哈希了，或者如果我们刚到达这里，哈希已在进行中，因此加入
			 * 该工作。在哈希期间，我们必须随时准备帮助增加批次或桶的数量；如果在
			 * 我们到达时增加操作已在进行中，则必须立即协助完成该工作，以便下面
			 * 安全地访问批次和桶。
			 */
			if (PHJ_GROW_BATCHES_PHASE(BarrierAttach(&pstate->grow_batches_barrier)) !=
				PHJ_GROW_BATCHES_ELECT)
				ExecParallelHashIncreaseNumBatches(hashtable);
			if (PHJ_GROW_BUCKETS_PHASE(BarrierAttach(&pstate->grow_buckets_barrier)) !=
				PHJ_GROW_BUCKETS_ELECT)
				ExecParallelHashIncreaseNumBuckets(hashtable);
			ExecParallelHashEnsureBatchAccessors(hashtable);
			ExecParallelHashTableSetCurrentBatch(hashtable, 0);
			for (;;)
			{
				bool		isnull;
				uint32		hashvalue;

				slot = ExecProcNode(outerNode);
				if (TupIsNull(slot))
					break;
				econtext->ecxt_outertuple = slot;

				ResetExprContext(econtext);

				hashvalue = DatumGetUInt32(ExecEvalExprSwitchContext(node->hash_expr,
																	 econtext,
																	 &isnull));

				if (!isnull)
				{
					/* 连接键非 NULL 的正常情况 */
					ExecParallelHashTableInsert(hashtable, slot, hashvalue);
					hashtable->reportTuples++;
				}
				else if (node->keep_null_tuples)
				{
					/* 连接键为 NULL，但保存该元组以便稍后输出 */
					if (node->null_tuple_store == NULL)
						node->null_tuple_store = ExecHashBuildNullTupleStore(hashtable);
					tuplestore_puttupleslot(node->null_tuple_store, slot);
					hashtable->reportTuples++;
				}
				/* 否则我们可以立即丢弃该元组 */
			}

			/*
			 * 确保我们写入磁盘的所有元组在任何人尝试加载它们之前对其他进程可见。
			 */
			for (i = 0; i < hashtable->nbatch; ++i)
				sts_end_write(hashtable->batches[i].inner_tuples);

			/*
			 * 更新共享计数器。我们需要准确的元组总数来控制空表优化。
			 */
			ExecParallelHashMergeCounters(hashtable);

			BarrierDetach(&pstate->grow_buckets_barrier);
			BarrierDetach(&pstate->grow_batches_barrier);

			/*
			 * 等待所有人完成构建以及刷盘文件和计数器。
			 */
			if (BarrierArriveAndWait(build_barrier,
									 WAIT_EVENT_HASH_BUILD_HASH_INNER))
			{
				/*
				 * 选举一个后端来禁用任何进一步的增长。现在批次已固定。在构建它们时，
				 * 我们已确保它们稍后重新加载时能装入内存预算（或者我们尝试这样做但因
				 * 检测到极端倾斜而放弃）。
				 */
				pstate->growth = PHJ_GROWTH_DISABLED;
			}
	}

	/*
	 * 我们尚未附着到任何批次。我们对维度和内表元组数量已达成一致。
	 * （在并行模式下，本模块中不使用 totalTuples，但我们必须报告它以供
	 * nodeHashjoin.c 的空表优化使用。）
	 */
	hashtable->curbatch = -1;
	hashtable->nbuckets = pstate->nbuckets;
	hashtable->log2_nbuckets = pg_ceil_log2_32(hashtable->nbuckets);
	hashtable->totalTuples = pstate->total_tuples;

	/*
	 * 除非我们已完全完成且批次状态已释放，否则确保我们拥有访问器（accessor）。
	 */
	if (BarrierPhase(build_barrier) < PHJ_BUILD_FREE)
		ExecParallelHashEnsureBatchAccessors(hashtable);

	/*
	 * 下一个同步点在 ExecHashJoin 的 HJ_BUILD_HASHTABLE 情况中，它将把构建
	 * 阶段推进到 PHJ_BUILD_RUN（如果尚未处于该阶段）。
	 */
	Assert(BarrierPhase(build_barrier) == PHJ_BUILD_HASH_OUTER ||
		   BarrierPhase(build_barrier) == PHJ_BUILD_RUN ||
		   BarrierPhase(build_barrier) == PHJ_BUILD_FREE);
}

/* ----------------------------------------------------------------
 * 		ExecInitHash
 *
 * 		Hash 节点的初始化例程
 * ----------------------------------------------------------------
 */
HashState *
ExecInitHash(Hash *node, EState *estate, int eflags)
{
	HashState  *hashstate;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 创建状态结构
	 */
	hashstate = makeNode(HashState);
	hashstate->ps.plan = (Plan *) node;
	hashstate->ps.state = estate;
	hashstate->ps.ExecProcNode = ExecHash;
	/* 将哈希表构建推迟到执行器运行时的 ExecHashTableCreate() */
	hashstate->hashtable = NULL;

	/*
	 * 其他初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &hashstate->ps);

	/*
	 * 初始化子节点
	 */
	outerPlanState(hashstate) = ExecInitNode(outerPlan(node), estate, eflags);

	/*
	 * 初始化我们的结果槽和类型。无需构建投影，因为此节点不执行投影。
	 */
	ExecInitResultTupleSlotTL(&hashstate->ps, &TTSOpsMinimalTuple);
	hashstate->ps.ps_ProjInfo = NULL;

	Assert(node->plan.qual == NIL);

	/* 这些字段将由 ExecInitHashJoin() 填充 */
	hashstate->hash_expr = NULL;
	hashstate->null_tuple_store = NULL;
	hashstate->keep_null_tuples = false;

	return hashstate;
}

/* ---------------------------------------------------------------
 * 		ExecEndHash
 *
 * 		Hash 节点的清理例程
 * ----------------------------------------------------------------
 */
void
ExecEndHash(HashState *node)
{
	PlanState  *outerPlan;

	/*
	 * 关闭子计划
	 */
	outerPlan = outerPlanState(node);
	ExecEndNode(outerPlan);
}


/* ----------------------------------------------------------------
 * 		ExecHashTableCreate
 *
 * 		为哈希连接创建一个空的哈希表数据结构。
 * ----------------------------------------------------------------
 */
HashJoinTable
ExecHashTableCreate(HashState *state)
{
	Hash	   *node;
	HashJoinTable hashtable;
	Plan	   *outerNode;
	size_t		space_allowed;
	int			nbuckets;
	int			nbatch;
	double		rows;
	int			num_skew_mcvs;
	int			log2_nbuckets;
	MemoryContext oldcxt;

	/*
	 * 获取待哈希关系的大小信息（它是此节点的 "外层" 子树，但却是哈希连接的
	 * 内关系）。计算哈希表的合适大小。
	 */
	node = (Hash *) state->ps.plan;
	outerNode = outerPlan(node);

	/*
	 * 如果这是一个带部分计划的共享哈希表，我们不能使用 outerNode->plan_rows
	 * 来估算其大小。我们需要对所有部分计划副本的总行数进行估算。
	 */
	rows = node->plan.parallel_aware ? node->rows_total : outerNode->plan_rows;

	ExecChooseHashTableSize(rows, outerNode->plan_width,
							OidIsValid(node->skewTable),
							state->parallel_state != NULL,
							state->parallel_state != NULL ?
							state->parallel_state->nparticipants - 1 : 0,
							&space_allowed,
							&nbuckets, &nbatch, &num_skew_mcvs);

	/* nbuckets 必须是 2 的幂 */
	log2_nbuckets = pg_ceil_log2_32(nbuckets);
	Assert(nbuckets == (1 << log2_nbuckets));

	/*
	 * 初始化哈希表控制块。
	 *
	 * hashtable 控制块直接从执行器的每查询内存上下文中 palloc 分配。
	 * 其余所有内容都应保留在附属的 hashCxt、batchCxt 或 spillCxt 内。
	 */
	hashtable = palloc_object(HashJoinTableData);
	hashtable->nbuckets = nbuckets;
	hashtable->nbuckets_original = nbuckets;
	hashtable->nbuckets_optimal = nbuckets;
	hashtable->log2_nbuckets = log2_nbuckets;
	hashtable->log2_nbuckets_optimal = log2_nbuckets;
	hashtable->buckets.unshared = NULL;
	hashtable->skewEnabled = false;
	hashtable->skewBucket = NULL;
	hashtable->skewBucketLen = 0;
	hashtable->nSkewBuckets = 0;
	hashtable->skewBucketNums = NULL;
	hashtable->nbatch = nbatch;
	hashtable->curbatch = 0;
	hashtable->nbatch_original = nbatch;
	hashtable->nbatch_outstart = nbatch;
	hashtable->growEnabled = true;
	hashtable->totalTuples = 0;
	hashtable->reportTuples = 0;
	hashtable->skewTuples = 0;
	hashtable->innerBatchFile = NULL;
	hashtable->outerBatchFile = NULL;
	hashtable->spaceUsed = 0;
	hashtable->spacePeak = 0;
	hashtable->spaceAllowed = space_allowed;
	hashtable->spaceUsedSkew = 0;
	hashtable->spaceAllowedSkew =
		hashtable->spaceAllowed * SKEW_HASH_MEM_PERCENT / 100;
	hashtable->chunks = NULL;
	hashtable->current_chunk = NULL;
	hashtable->parallel_state = state->parallel_state;
	hashtable->area = state->ps.state->es_query_dsa;
	hashtable->batches = NULL;

#ifdef HJDEBUG
	printf("Hashjoin %p: initial nbatch = %d, nbuckets = %d\n",
		   hashtable, nbatch, nbuckets);
#endif

	/*
	 * 创建用于保存哈希表工作存储的临时内存上下文。参见 executor/hashjoin.h
	 * 中的说明。
	 */
	hashtable->hashCxt = AllocSetContextCreate(CurrentMemoryContext,
											   "HashTableContext",
											   ALLOCSET_DEFAULT_SIZES);

	hashtable->batchCxt = AllocSetContextCreate(hashtable->hashCxt,
												"HashBatchContext",
												ALLOCSET_DEFAULT_SIZES);

	hashtable->spillCxt = AllocSetContextCreate(hashtable->hashCxt,
												"HashSpillContext",
												ALLOCSET_DEFAULT_SIZES);

	/* 分配在哈希连接生命周期内始终存活的数据 */

	oldcxt = MemoryContextSwitchTo(hashtable->hashCxt);

	if (nbatch > 1 && hashtable->parallel_state == NULL)
	{
		MemoryContext oldctx;

		/*
		 * 在 hashCxt 中分配并初始化文件数组（并行情况不需要，它使用共享
		 * tuplestore 而非原始文件）
		 */
		oldctx = MemoryContextSwitchTo(hashtable->spillCxt);

		hashtable->innerBatchFile = palloc0_array(BufFile *, nbatch);
		hashtable->outerBatchFile = palloc0_array(BufFile *, nbatch);

		MemoryContextSwitchTo(oldctx);

		/* 这些文件在需要时才会被打开... */
		/* ... 但要确保我们已经为它们建立好了临时表空间 */
		PrepareTempTablespaces();
	}

	MemoryContextSwitchTo(oldcxt);

	if (hashtable->parallel_state)
	{
		ParallelHashJoinState *pstate = hashtable->parallel_state;
		Barrier    *build_barrier;

		/*
		 * 附着到构建屏障（build_barrier）。对应的分离操作在 ExecHashTableDetach
		 * 中。注意，我们此时暂不附着到批次 0 的 batch_barrier。我们会稍后附着，
		 * 并让它从 PHJ_BATCH_PROBE 阶段开始，因为批次 0 会预先分配，然后在哈希
		 * 期间加载（标准混合哈希连接算法），且我们将使用 build_barrier 来协调
		 * 这一过程。
		 */
		build_barrier = &pstate->build_barrier;
		BarrierAttach(build_barrier);

		/*
		 * 目前我们还不知道是否存在其他参与者；如果存在，也不知道它们正处于哪个
		 * 阶段。此时我们唯一关心的是，是否已有人创建了 SharedHashJoinBatch 对象
		 * 以及批次 0 的哈希表。如有必要，现在将选举一个后端来执行这项工作。
		 */
		if (BarrierPhase(build_barrier) == PHJ_BUILD_ELECT &&
			BarrierArriveAndWait(build_barrier, WAIT_EVENT_HASH_BUILD_ELECT))
		{
			pstate->nbatch = nbatch;
			pstate->space_allowed = space_allowed;
			pstate->growth = PHJ_GROWTH_OK;

			/* 设置用于协调批次的共享状态。 */
			ExecParallelHashJoinSetUpBatches(hashtable, nbatch);

			/*
			 * 预先分配批次 0 的哈希表，以便我们在哈希期间直接加载它。
			 */
			pstate->nbuckets = nbuckets;
			ExecParallelHashTableAlloc(hashtable, 0);
		}

		/*
		 * 下一个并行哈希同步点在 MultiExecParallelHash() 中，它会将阶段一直推进
		 * 到 PHJ_BUILD_RUN。从现在到那时为止，调用者不得从此执行器节点交出控制权。
		 */
	}
	else
	{
		/*
		 * 为首次扫描的空间分配准备上下文；在其中分配哈希桶数组，并将每个桶设为
		 * "空"。
		 */
		MemoryContextSwitchTo(hashtable->batchCxt);

		hashtable->buckets.unshared = palloc0_array(HashJoinTuple, nbuckets);

		/*
		 * 如果可能且需要多个批次，则设置倾斜优化。（在单批次连接中，倾斜优化
		 * 没有意义。）
		 */
		if (nbatch > 1)
			ExecHashBuildSkewHash(state, hashtable, node, num_skew_mcvs);

		MemoryContextSwitchTo(oldcxt);
	}

	return hashtable;
}


/*
 * 在给定待哈希关系估算大小（行数和平均行宽）的情况下，计算哈希表的合适
 * 大小。
 *
 * 此函数被导出，以便规划器的 costsize.c 可以使用它。
 */

/* 目标桶负载（每桶元组数） */
#define NTUP_PER_BUCKET			1

void
ExecChooseHashTableSize(double ntuples, int tupwidth, bool useskew,
						bool try_combined_hash_mem,
						int parallel_workers,
						size_t *space_allowed,
						int *numbuckets,
						int *numbatches,
						int *num_skew_mcvs)
{
	int			tupsize;
	double		inner_rel_bytes;
	size_t		hash_table_bytes;
	size_t		bucket_bytes;
	size_t		max_pointers;
	int			nbatch = 1;
	int			nbuckets;
	double		dbuckets;

	/* 如果没有信息，强制设定一个合理的关系大小 */
	if (ntuples <= 0.0)
		ntuples = 1000.0;

	/*
	 * 根据元组在哈希表中的占用空间估算 tupsize... 注意这不计入任何 palloc
	 * 开销。对 spaceUsed 的操作同样不计入 palloc 开销。
	 */
	tupsize = HJTUPLE_OVERHEAD +
		MAXALIGN(SizeofMinimalTupleHeader) +
		MAXALIGN(tupwidth);
	inner_rel_bytes = ntuples * tupsize;

	/*
	 * 根据 GUC 计算内存哈希表大小上限。
	 */
	hash_table_bytes = get_hash_memory_limit();

	/*
	 * 并行哈希尝试使用所有工作进程的合并 hash_mem 来避免分批。如果这样
	 * 行不通，它就回退到每个工作进程各自的 hash_mem，并尝试并行处理批次。
	 */
	if (try_combined_hash_mem)
	{
		/* 小心，这里可能会溢出 size_t */
		double		newlimit;

		newlimit = (double) hash_table_bytes * (double) (parallel_workers + 1);
		newlimit = Min(newlimit, (double) SIZE_MAX);
		hash_table_bytes = (size_t) newlimit;
	}

	*space_allowed = hash_table_bytes;

	/*
	 * 如果可以执行倾斜优化，估算允许的内存中能容纳的倾斜桶数量，并相应扣减
	 * 假定可用于主哈希表的空间。
	 *
	 * 我们做一个乐观假设：每个倾斜桶只包含一个内关系元组。如果结果偏低，
	 * 我们将在运行时通过减少倾斜桶数量来恢复。
	 *
	 * hashtable->skewBucket 中 HashSkewBucket 指针的数量最多是我们允许的
	 * MCV 数量的 8 倍，因为 ExecHashBuildSkewHash 会向上取整到下一个 2 的幂，
	 * 再乘以 4 以减少冲突。
	 */
	if (useskew)
	{
		size_t		bytes_per_mcv;
		size_t		skew_mcvs;

		/*----------
		 * 计算 hash_table_bytes 中能容纳的 MCV 数量
		 *
		 * 除数为：
		 * 一个哈希元组的大小 +
		 * 每个 MCV 的 skewBucket[] 最坏情况大小 +
		 * skewBucketNums[] 条目的大小 +
		 * 倾斜桶结构体本身的大小
		 * ----------
		 */
		bytes_per_mcv = tupsize +
			(8 * sizeof(HashSkewBucket *)) +
			sizeof(int) +
			SKEW_BUCKET_OVERHEAD;
		skew_mcvs = hash_table_bytes / bytes_per_mcv;

		/*
		 * 现在按 SKEW_HASH_MEM_PERCENT 缩放（我们按此顺序计算，以免担心乘法中的
		 * size_t 溢出）
		 */
		skew_mcvs = (skew_mcvs * SKEW_HASH_MEM_PERCENT) / 100;

		/* 现在裁剪到整数范围 */
		skew_mcvs = Min(skew_mcvs, INT_MAX);

		*num_skew_mcvs = (int) skew_mcvs;

		/* 从 hash_table_bytes 中扣减倾斜表所需的空间 */
		if (skew_mcvs > 0)
			hash_table_bytes -= skew_mcvs * bytes_per_mcv;
	}
	else
		*num_skew_mcvs = 0;

	/*
	 * 设置 nbuckets，以便在假设单批次且内存填满时达到 NTUP_PER_BUCKET 的平均
	 * 桶负载；但限制该值，使我们将尝试分配的指针数组不超过 hash_table_bytes
	 * 或 MaxAllocSize。
	 *
	 * 注意，nbuckets 和 nbatch 都必须是 2 的幂，以使
	 * ExecHashGetBucketAndBatch 保持快速。
	 */
	max_pointers = hash_table_bytes / sizeof(HashJoinTuple);
	max_pointers = Min(max_pointers, MaxAllocSize / sizeof(HashJoinTuple));
	/* 如果 max_pointers 不是 2 的幂，必须向下取整为 2 的幂 */
	max_pointers = pg_prevpower2_size_t(max_pointers);

	/* 同时确保避免 nbatch 和 nbuckets 中的整数溢出 */
	/* （鉴于当前 MaxAllocSize 的值，此步骤是多余的） */
	max_pointers = Min(max_pointers, INT_MAX / 2 + 1);

	dbuckets = ceil(ntuples / NTUP_PER_BUCKET);
	dbuckets = Min(dbuckets, max_pointers);
	nbuckets = (int) dbuckets;
	/* 不过别让 nbuckets 变得太小 ... */
	nbuckets = Max(nbuckets, 1024);
	/* ... 并强制其为 2 的幂。 */
	nbuckets = pg_nextpower2_32(nbuckets);

	/*
	 * 如果没有足够空间存储预期数量的元组和所需的桶头，我们将需要多个批次。
	 */
	bucket_bytes = sizeof(HashJoinTuple) * nbuckets;
	if (inner_rel_bytes + bucket_bytes > hash_table_bytes)
	{
		/* 我们将需要多个批次 */
		size_t		sbuckets;
		double		dbatch;
		int			minbatch;
		size_t		bucket_size;

		/*
		 * 如果使用合并 hash_mem 的并行哈希仍需要多个批次，我们将不得不回退到常规
		 * hash_mem 预算。
		 */
		if (try_combined_hash_mem)
		{
			ExecChooseHashTableSize(ntuples, tupwidth, useskew,
									false, parallel_workers,
									space_allowed,
									numbuckets,
									numbatches,
									num_skew_mcvs);
			return;
		}

		/*
		 * 估算当 hash_mem 完全填满时我们希望拥有的桶数。每个桶将包含一个桶指针
		 * 加上 NTUP_PER_BUCKET 个元组，其预期大小已经包括哈希码、指向下一个元组
		 * 的指针等开销。
		 */
		bucket_size = (tupsize * NTUP_PER_BUCKET + sizeof(HashJoinTuple));
		if (hash_table_bytes <= bucket_size)
			sbuckets = 1;		/* 避免调用 pg_nextpower2_size_t(0) */
		else
			sbuckets = pg_nextpower2_size_t(hash_table_bytes / bucket_size);
		sbuckets = Min(sbuckets, max_pointers);
		nbuckets = (int) sbuckets;
		nbuckets = pg_nextpower2_32(nbuckets);
		bucket_bytes = nbuckets * sizeof(HashJoinTuple);

		/*
		 * 桶只是指向 hashjoin 元组的简单指针，而 tupsize 包含指针、哈希码和
		 * MinimalTupleData。因此桶绝不应超过 hash_mem 的 25%（即使对于
		 * NTUP_PER_BUCKET=1 也是如此）；除非 hash_mem 的值不是 2^N 字节，这时由于
		 * 翻倍可能会略高。因此我们在这里检查 50%。
		 */
		Assert(bucket_bytes <= hash_table_bytes / 2);

		/* 计算所需的批次数。 */
		dbatch = ceil(inner_rel_bytes / (hash_table_bytes - bucket_bytes));
		dbatch = Min(dbatch, max_pointers);
		minbatch = (int) dbatch;
		nbatch = pg_nextpower2_32(Max(2, minbatch));
	}

	/*
	 * 优化哈希节点消耗的总内存量。
	 *
	 * 上述 nbatch 计算聚焦于内存哈希表，假定没有每批次开销。但每个批次可能
	 * 有两个文件，每个文件都有一个 BLCKSZ 缓冲区。对于较大的 nbatch 值，
	 * 这些缓冲区使用的内存可能显著超过哈希表本身。
	 *
	 * 总内存使用量可以用以下公式表示：
	 *
	 * (inner_rel_bytes / nbatch) + (2 * nbatch * BLCKSZ)
	 *
	 * 其中 (inner_rel_bytes / nbatch) 是内存哈希表的大小，
	 * (2 * nbatch * BLCKSZ) 是文件缓冲区使用的内存量。
	 *
	 * 然而上述 nbatch 计算忽略了第二部分。而且对于非常大的 inner_rel_bytes，
	 * 可能不存在能将总内存使用量控制在预算（work_mem * hash_mem_multiplier）
	 * 以内的 nbatch。为解决这一问题，我们将调整 nbatch 以最小化哈希表和文件
	 * 缓冲区两者的总内存消耗。
	 *
	 * 随着我们增大哈希表大小，批次数会减少，总内存使用量呈 U 形曲线。我们通过
	 * "回退" 来寻找最小 nbatch -- 检查将 nbatch 减半是否能降低总内存使用量。
	 * 当不再有帮助时停止。
	 *
	 * 我们只减少批次数。增加批次数仅在大部分内存被哈希表占用、且总内存使用量
	 * 在上限内或相距不远时才会降低内存使用。我们不想在不需要时启动分批，即使
	 * 那样能降低内存使用。
	 *
	 * 在扩大哈希表的同时，我们还会调整桶数，以便在将元组从批次挤回哈希表时
	 * 保持 NTUP_PER_BUCKET 的负载因子。
	 *
	 * 注意，我们只能在初始确定哈希表大小期间更改 nbuckets。一旦开始构建哈希表，
	 * nbuckets 就固定了（但我们仍可能扩大哈希表）。
	 *
	 * 我们将多个参数翻倍（space_allowed, nbuckets, num_skew_mcvs），这引入了
	 * 溢出风险。我们通过退出循环来避免这种情况。我们本可以做得更聪明一些
	 * （例如封顶 nbuckets 并继续），但这种复杂度不值得。此类情况极其罕见，
	 * 而且这只是为降低内存使用量所做的尽力尝试。
	 */
	while (nbatch > 1)
	{
		/* 检查桶不会溢出 MaxAllocSize */
		if (nbuckets > (MaxAllocSize / sizeof(HashJoinTuple) / 2))
			break;

		/* num_skew_mcvs 应小于 nbuckets */
		Assert((*num_skew_mcvs) < (INT_MAX / 2));

		/*
		 * 检查 space_allowed 不会溢出 SIZE_MAX。
		 *
		 * 这里我们不使用 hash_table_bytes，因为它不包含倾斜桶，而我们希望限制
		 * 整体内存上限。
		 */
		if ((*space_allowed) > (SIZE_MAX / 2))
			break;

		/*
		 * 将批次数减半并将哈希表大小翻倍，是否能降低总体内存使用量？
		 *
		 * 这等价于（S = space_allowed）：
		 *
		 * (S + 2 * nbatch * BLCKSZ) < (S * 2 + nbatch * BLCKSZ)
		 *
		 * 但避免了中间计算溢出。
		 */
		if (nbatch < (*space_allowed) / BLCKSZ)
			break;

		/*
		 * MaxAllocSize 足够小，因此我们不必担心 nbuckets 溢出。
		 */
		nbuckets *= 2;

		*num_skew_mcvs = (*num_skew_mcvs) * 2;
		*space_allowed = (*space_allowed) * 2;

		nbatch /= 2;
	}

	Assert(nbuckets > 0);
	Assert(nbatch > 0);

	*numbuckets = nbuckets;
	*numbatches = nbatch;
}


/* ----------------------------------------------------------------
 * 		ExecHashTableDestroy
 *
 * 		销毁哈希表
 * ----------------------------------------------------------------
 */
void
ExecHashTableDestroy(HashJoinTable hashtable)
{
	int			i;

	/*
	 * 确保所有临时文件都已关闭。我们跳过批次 0，因为它不可能有任何临时文件
	 * （而且如果 nbatch 仅为 1，数组甚至可能不存在）。并行哈希连接不使用
	 * 这些文件。
	 */
	if (hashtable->innerBatchFile != NULL)
	{
		for (i = 1; i < hashtable->nbatch; i++)
		{
			if (hashtable->innerBatchFile[i])
				BufFileClose(hashtable->innerBatchFile[i]);
			if (hashtable->outerBatchFile[i])
				BufFileClose(hashtable->outerBatchFile[i]);
		}
	}

	/* 释放工作内存（batchCxt 是子上下文，因此也会一并销毁） */
	MemoryContextDelete(hashtable->hashCxt);

	/* 并丢弃控制块 */
	pfree(hashtable);
}

/*
 * 考虑根据批次数调整允许的哈希表大小，以最小化总体内存使用量（包括
 * 哈希表和批次文件）。
 *
 * 我们调整的是哈希表的大小，而不是（最优）桶数。由于 ExecHashGetBucketAndBatch
 * 根据哈希值计算 batchno/bucketno 的方式，一旦开始构建哈希表就无法再更改
 * 桶数。这意味着负载因子可能不是最优的，但我们正处于止损状态，因此接受
 * 较慢的查找。这仍然比批次爆炸好得多。
 *
 * 如果我们选择增大批次大小（因此不需要增加批次），则返回 true；如果应该
 * 增加 nbatch，则返回 false。
 */
static bool
ExecHashIncreaseBatchSize(HashJoinTable hashtable)
{
	/*
	 * 将 nbatch 翻倍会额外使用多少内存？每个批次可能需要两个带缓冲的文件
	 * （内表/外表），各带一个 BLCKSZ 缓冲区。
	 */
	size_t		batchSpace = (hashtable->nbatch * 2 * (size_t) BLCKSZ);

	/*
	 * 比较将 nbatch 翻倍和扩大内存哈希表所需的新增空间。如果将哈希表翻倍
	 * 所需内存更少，就直接那样做；否则继续将 nbatch 翻倍。
	 *
	 * 我们要么将 spaceAllowed 翻倍，要么将 batchSpace 翻倍，因此判断哪个使
	 * 内存使用量增加最少等价于直接比较两者的值。
	 */
	if (hashtable->spaceAllowed <= batchSpace)
	{
		hashtable->spaceAllowed *= 2;
		return true;
	}

	return false;
}

/*
 * ExecHashIncreaseNumBatches
 * 		增加原始批次数以减少当前内存消耗
 */
static void
ExecHashIncreaseNumBatches(HashJoinTable hashtable)
{
	int			oldnbatch = hashtable->nbatch;
	int			curbatch = hashtable->curbatch;
	int			nbatch;
	long		ninmemory;
	long		nfreed;
	HashMemoryChunk oldchunks;

	/* 如果我们已决定停止增长，则不做任何操作 */
	if (!hashtable->growEnabled)
		return;

	/* 避免溢出的安全检查 */
	if (oldnbatch > Min(INT_MAX / 2, MaxAllocSize / (sizeof(void *) * 2)))
		return;

	/* 考虑转而增大内存哈希表的大小 */
	if (ExecHashIncreaseBatchSize(hashtable))
		return;

	nbatch = oldnbatch * 2;
	Assert(nbatch > 1);

#ifdef HJDEBUG
	printf("Hashjoin %p: increasing nbatch to %d because space = %zu\n",
		   hashtable, nbatch, hashtable->spaceUsed);
#endif

	if (hashtable->innerBatchFile == NULL)
	{
		MemoryContext oldcxt = MemoryContextSwitchTo(hashtable->spillCxt);

		/* 我们以前没有文件数组 */
		hashtable->innerBatchFile = palloc0_array(BufFile *, nbatch);
		hashtable->outerBatchFile = palloc0_array(BufFile *, nbatch);

		MemoryContextSwitchTo(oldcxt);

		/* 也是时候建立临时表空间了 */
		PrepareTempTablespaces();
	}
	else
	{
		/* 扩大数组并将新增条目清零 */
		hashtable->innerBatchFile = repalloc0_array(hashtable->innerBatchFile, BufFile *, oldnbatch, nbatch);
		hashtable->outerBatchFile = repalloc0_array(hashtable->outerBatchFile, BufFile *, oldnbatch, nbatch);
	}

	hashtable->nbatch = nbatch;

	/*
	 * 扫描现有的哈希表条目，并转储所有不再属于当前批次的条目。
	 */
	ninmemory = nfreed = 0;

	/* 如果知道需要调整 nbuckets 大小，可以在重新分批的同时完成。 */
	if (hashtable->nbuckets_optimal != hashtable->nbuckets)
	{
		/* 我们绝不减少桶数 */
		Assert(hashtable->nbuckets_optimal > hashtable->nbuckets);

		hashtable->nbuckets = hashtable->nbuckets_optimal;
		hashtable->log2_nbuckets = hashtable->log2_nbuckets_optimal;

		hashtable->buckets.unshared =
			repalloc_array(hashtable->buckets.unshared,
						   HashJoinTuple, hashtable->nbuckets);
	}

	/*
	 * 我们将直接扫描各个 chunk，以便现在就能重置桶，而无需跟踪桶中的哪些
	 * 元组已被处理。我们会边扫描边释放旧 chunk。
	 */
	memset(hashtable->buckets.unshared, 0,
		   sizeof(HashJoinTuple) * hashtable->nbuckets);
	oldchunks = hashtable->chunks;
	hashtable->chunks = NULL;

	/* 因此，让我们扫描所有旧 chunk 以及每个 chunk 中的所有元组 */
	while (oldchunks != NULL)
	{
		HashMemoryChunk nextchunk = oldchunks->next.unshared;

		/* 缓冲区内的位置（直至 oldchunks->used） */
		size_t		idx = 0;

		/* 处理存储在此 chunk 中的所有元组（然后释放该 chunk） */
		while (idx < oldchunks->used)
		{
			HashJoinTuple hashTuple = (HashJoinTuple) (HASH_CHUNK_DATA(oldchunks) + idx);
			MinimalTuple tuple = HJTUPLE_MINTUPLE(hashTuple);
			int			hashTupleSize = (HJTUPLE_OVERHEAD + tuple->t_len);
			int			bucketno;
			int			batchno;

			ninmemory++;
			ExecHashGetBucketAndBatch(hashtable, hashTuple->hashvalue,
									  &bucketno, &batchno);

			if (batchno == curbatch)
			{
				/* 将元组保留在内存中 - 将其拷贝到新的 chunk */
				HashJoinTuple copyTuple;

				copyTuple = (HashJoinTuple) dense_alloc(hashtable, hashTupleSize);
				memcpy(copyTuple, hashTuple, hashTupleSize);

				/* 并将其加回合适的桶 */
				copyTuple->next.unshared = hashtable->buckets.unshared[bucketno];
				hashtable->buckets.unshared[bucketno] = copyTuple;
			}
			else
			{
				/* 将其转储出去 */
				Assert(batchno > curbatch);
				ExecHashJoinSaveTuple(HJTUPLE_MINTUPLE(hashTuple),
									  hashTuple->hashvalue,
									  &hashtable->innerBatchFile[batchno],
									  hashtable);

				hashtable->spaceUsed -= hashTupleSize;
				nfreed++;
			}

			/* 此 chunk 中的下一个元组 */
			idx += MAXALIGN(hashTupleSize);

			/* 允许此循环可被取消 */
			CHECK_FOR_INTERRUPTS();
		}

		/* 此 chunk 已处理完毕 - 释放它并继续下一个 */
		pfree(oldchunks);
		oldchunks = nextchunk;
	}

#ifdef HJDEBUG
	printf("Hashjoin %p: freed %ld of %ld tuples, space now %zu\n",
		   hashtable, nfreed, ninmemory, hashtable->spaceUsed);
#endif

	/*
	 * 如果我们转储了表中的全部元组或一个都没转储，就禁用 nbatch 的进一步
	 * 扩展。这种情况意味着我们有足够多具有相同哈希值的元组，从而溢出了
	 * spaceAllowed。增加 nbatch 无法解决此问题，因为无法更精细地细分该组。
	 * 我们只能硬撑下去，并希望服务器拥有足够的内存。
	 */
	if (nfreed == 0 || nfreed == ninmemory)
	{
		hashtable->growEnabled = false;
#ifdef HJDEBUG
		printf("Hashjoin %p: disabling further increase of nbatch\n",
			   hashtable);
#endif
	}
}

/*
 * ExecParallelHashIncreaseNumBatches
 * 		附着到 grow_batches_barrier 的每个参与者在观察到
 * 		growth == PHJ_GROWTH_NEED_MORE_BATCHES 时都必须运行此函数。
 */
static void
ExecParallelHashIncreaseNumBatches(HashJoinTable hashtable)
{
	ParallelHashJoinState *pstate = hashtable->parallel_state;

	Assert(BarrierPhase(&pstate->build_barrier) == PHJ_BUILD_HASH_INNER);

	/*
	 * 虽然不太可能，但我们需要做好在操作进行中途出现新参与者的准备，
	 * 因此需要在这里根据屏障阶段进行 switch 分支。
	 */
	switch (PHJ_GROW_BATCHES_PHASE(BarrierPhase(&pstate->grow_batches_barrier)))
	{
		case PHJ_GROW_BATCHES_ELECT:

			/*
			 * 选举一个参与者来准备增加批次数。这涉及重新分配或重置批次 0 的桶，
			 * 以准备让所有参与者开始对元组重新分区。
			 */
			if (BarrierArriveAndWait(&pstate->grow_batches_barrier,
									 WAIT_EVENT_HASH_GROW_BATCHES_ELECT))
			{
				dsa_pointer_atomic *buckets;
				ParallelHashJoinBatch *old_batch0;
				int			new_nbatch;
				int			i;

				/* 将旧批次挪开。 */
				old_batch0 = hashtable->batches[0].shared;
				pstate->old_batches = pstate->batches;
				pstate->old_nbatch = hashtable->nbatch;
				pstate->batches = InvalidDsaPointer;

				/* 释放此后端的旧访问器。 */
				ExecParallelHashCloseBatchAccessors(hashtable);

				/* 计算出要使用的批次数。 */
				if (hashtable->nbatch == 1)
				{
					/*
					 * 我们正从单批次转为多批次。我们需要从一个大的合并内存预算切换到
					 * 常规的 hash_mem 预算。
					 */
					pstate->space_allowed = get_hash_memory_limit();

					/*
					 * 所有参与者的合并 hash_mem 仍不足够。因此每个参与者一个批次大概等价，
					 * 很可能同样不够。所以尝试每个参与者两个批次，向上取整到 2 的幂。
					 */
					new_nbatch = pg_nextpower2_32(pstate->nparticipants * 2);
				}
				else
				{
					/*
					 * 我们已经是多批次了。尝试将批次数翻倍。
					 */
					new_nbatch = hashtable->nbatch * 2;
				}

				/* 分配更大的一代新批次。 */
				Assert(hashtable->nbatch == pstate->nbatch);
				ExecParallelHashJoinSetUpBatches(hashtable, new_nbatch);
				Assert(hashtable->nbatch == pstate->nbatch);

				/* 替换或回收批次 0 的桶数组。 */
				if (pstate->old_nbatch == 1)
				{
					double		dtuples;
					double		dbuckets;
					int			new_nbuckets;
					uint32		max_buckets;

					/*
					 * 我们可能还需要一个更小的桶数组。假设目前只看到了其中一半元组，
					 * 每个批次预期会有多少个元组？通常我们无需更改桶数组的大小，因为
					 * 随着我们增加更多批次，每个批次的大小保持不变；但在这个特殊情况中，
					 * 我们从单个大批次转为许多小批次，保留大数组会很浪费。
					 */
					dtuples = (old_batch0->ntuples * 2.0) / new_nbatch;

					/*
					 * 我们需要计算最大桶数以保持在 MaxAllocSize 边界内。鉴于稍后会将该数
					 * 向上取整到下一个 2 的幂，这里将最大值向下取整到前一个 2 的幂。
					 */
					max_buckets = pg_prevpower2_32((uint32)
												   (MaxAllocSize / sizeof(dsa_pointer_atomic)));
					dbuckets = ceil(dtuples / NTUP_PER_BUCKET);
					dbuckets = Min(dbuckets, max_buckets);
					new_nbuckets = (int) dbuckets;
					new_nbuckets = Max(new_nbuckets, 1024);
					new_nbuckets = pg_nextpower2_32(new_nbuckets);
					dsa_free(hashtable->area, old_batch0->buckets);
					hashtable->batches[0].shared->buckets =
						dsa_allocate(hashtable->area,
									 sizeof(dsa_pointer_atomic) * new_nbuckets);
					buckets = (dsa_pointer_atomic *)
						dsa_get_address(hashtable->area,
										hashtable->batches[0].shared->buckets);
					for (i = 0; i < new_nbuckets; ++i)
						dsa_pointer_atomic_init(&buckets[i], InvalidDsaPointer);
					pstate->nbuckets = new_nbuckets;
				}
				else
				{
					/* 回收现有的桶数组。 */
					hashtable->batches[0].shared->buckets = old_batch0->buckets;
					buckets = (dsa_pointer_atomic *)
						dsa_get_address(hashtable->area, old_batch0->buckets);
					for (i = 0; i < hashtable->nbuckets; ++i)
						dsa_pointer_atomic_write(&buckets[i], InvalidDsaPointer);
				}

				/* 将所有 chunk 移入工作队列以便并行处理。 */
				pstate->chunk_work_queue = old_batch0->chunks;

				/* 在增长期间暂时禁用进一步增长。 */
				pstate->growth = PHJ_GROWTH_DISABLED;
			}
			else
			{
				/* 所有其他参与者只需将其元组刷盘到磁盘。 */
				ExecParallelHashCloseBatchAccessors(hashtable);
			}
			pg_fallthrough;

		case PHJ_GROW_BATCHES_REALLOCATE:
			/* 等待上述操作完成。 */
			BarrierArriveAndWait(&pstate->grow_batches_barrier,
								 WAIT_EVENT_HASH_GROW_BATCHES_REALLOCATE);
			pg_fallthrough;

		case PHJ_GROW_BATCHES_REPARTITION:
			/* 确保我们拥有当前的维度和桶。 */
			ExecParallelHashEnsureBatchAccessors(hashtable);
			ExecParallelHashTableSetCurrentBatch(hashtable, 0);
			/* 然后分区并刷新计数器。 */
			ExecParallelHashRepartitionFirst(hashtable);
			ExecParallelHashRepartitionRest(hashtable);
			ExecParallelHashMergeCounters(hashtable);
			/* 等待上述操作完成。 */
			BarrierArriveAndWait(&pstate->grow_batches_barrier,
								 WAIT_EVENT_HASH_GROW_BATCHES_REPARTITION);
			pg_fallthrough;

		case PHJ_GROW_BATCHES_DECIDE:

			/*
			 * 选举一个参与者来清理，并决定是否需要进一步重新分区，还是因为没有
			 * 效果而应将其禁用。
			 */
			if (BarrierArriveAndWait(&pstate->grow_batches_barrier,
									 WAIT_EVENT_HASH_GROW_BATCHES_DECIDE))
			{
				ParallelHashJoinBatch *old_batches;
				bool		space_exhausted = false;
				bool		extreme_skew_detected = false;

				/* 确保我们拥有当前的维度和桶。 */
				ExecParallelHashEnsureBatchAccessors(hashtable);
				ExecParallelHashTableSetCurrentBatch(hashtable, 0);

				old_batches = dsa_get_address(hashtable->area, pstate->old_batches);

				/* 新一代批次中有没有已经耗尽（exhausted）的？ */
				for (int i = 0; i < hashtable->nbatch; ++i)
				{
					ParallelHashJoinBatch *batch;
					ParallelHashJoinBatch *old_batch;
					int			parent;

					batch = hashtable->batches[i].shared;
					if (batch->space_exhausted ||
						batch->estimated_size > pstate->space_allowed)
						space_exhausted = true;

					parent = i % pstate->old_nbatch;
					old_batch = NthParallelHashJoinBatch(old_batches, parent);
					if (old_batch->space_exhausted ||
						batch->estimated_size > pstate->space_allowed)
					{
						/*
						 * 此批次是否接收了来自其父批次的 *全部* 元组？这将表明进一步的重新分区
						 * 不会有任何帮助（哈希值可能全都相同）。
						 */
						if (batch->ntuples == hashtable->batches[parent].shared->old_ntuples)
							extreme_skew_detected = true;
					}
				}

				/* 如果无济于事或将发生溢出，则不要继续增长。 */
				if (extreme_skew_detected || hashtable->nbatch >= INT_MAX / 2)
					pstate->growth = PHJ_GROWTH_DISABLED;
				else if (space_exhausted)
					pstate->growth = PHJ_GROWTH_NEED_MORE_BATCHES;
				else
					pstate->growth = PHJ_GROWTH_OK;

				/* 释放共享内存中的旧批次。 */
				dsa_free(hashtable->area, pstate->old_batches);
				pstate->old_batches = InvalidDsaPointer;
			}
			pg_fallthrough;

		case PHJ_GROW_BATCHES_FINISH:
			/* 等待上述操作完成。 */
			BarrierArriveAndWait(&pstate->grow_batches_barrier,
								 WAIT_EVENT_HASH_GROW_BATCHES_FINISH);
	}
}

/*
 * 由于批次数增加，对当前已加载到内存中的内表批次 0 的元组重新分区。
 * 一部分元组保留在内存中，另一部分写入后续批次。
 */
static void
ExecParallelHashRepartitionFirst(HashJoinTable hashtable)
{
	dsa_pointer chunk_shared;
	HashMemoryChunk chunk;

	Assert(hashtable->nbatch == hashtable->parallel_state->nbatch);

	while ((chunk = ExecParallelHashPopChunkQueue(hashtable, &chunk_shared)))
	{
		size_t		idx = 0;

		/* 对该 chunk 中的所有元组重新分区。 */
		while (idx < chunk->used)
		{
			HashJoinTuple hashTuple = (HashJoinTuple) (HASH_CHUNK_DATA(chunk) + idx);
			MinimalTuple tuple = HJTUPLE_MINTUPLE(hashTuple);
			HashJoinTuple copyTuple;
			dsa_pointer shared;
			int			bucketno;
			int			batchno;

			ExecHashGetBucketAndBatch(hashtable, hashTuple->hashvalue,
									  &bucketno, &batchno);

			Assert(batchno < hashtable->nbatch);
			if (batchno == 0)
			{
				/* 它仍属于批次 0。拷贝到新的 chunk 中。 */
				copyTuple =
					ExecParallelHashTupleAlloc(hashtable,
											   HJTUPLE_OVERHEAD + tuple->t_len,
											   &shared);
				copyTuple->hashvalue = hashTuple->hashvalue;
				memcpy(HJTUPLE_MINTUPLE(copyTuple), tuple, tuple->t_len);
				ExecParallelHashPushTuple(&hashtable->buckets.shared[bucketno],
										  copyTuple, shared);
			}
			else
			{
				size_t		tuple_size =
					MAXALIGN(HJTUPLE_OVERHEAD + tuple->t_len);

				/* 它属于后续批次。 */
				hashtable->batches[batchno].estimated_size += tuple_size;
				sts_puttuple(hashtable->batches[batchno].inner_tuples,
							 &hashTuple->hashvalue, tuple);
			}

			/* 计入此元组。 */
			++hashtable->batches[0].old_ntuples;
			++hashtable->batches[batchno].ntuples;

			idx += MAXALIGN(HJTUPLE_OVERHEAD +
							HJTUPLE_MINTUPLE(hashTuple)->t_len);
		}

		/* 释放此 chunk。 */
		dsa_free(hashtable->area, chunk_shared);

		CHECK_FOR_INTERRUPTS();
	}
}

/*
 * 协助对内表批次 1..n 重新分区。
 */
static void
ExecParallelHashRepartitionRest(HashJoinTable hashtable)
{
	ParallelHashJoinState *pstate = hashtable->parallel_state;
	int			old_nbatch = pstate->old_nbatch;
	SharedTuplestoreAccessor **old_inner_tuples;
	ParallelHashJoinBatch *old_batches;
	int			i;

	/* 获取上一代批次的引用。 */
	old_batches = (ParallelHashJoinBatch *)
		dsa_get_address(hashtable->area, pstate->old_batches);
	old_inner_tuples = palloc0_array(SharedTuplestoreAccessor *, old_nbatch);
	for (i = 1; i < old_nbatch; ++i)
	{
		ParallelHashJoinBatch *shared =
			NthParallelHashJoinBatch(old_batches, i);

		old_inner_tuples[i] = sts_attach(ParallelHashJoinBatchInner(shared),
										 ParallelWorkerNumber + 1,
										 &pstate->fileset);
	}

	/* 加入对其重新分区的工作。 */
	for (i = 1; i < old_nbatch; ++i)
	{
		MinimalTuple tuple;
		uint32		hashvalue;

		/* 扫描上一代中的一个分区。 */
		sts_begin_parallel_scan(old_inner_tuples[i]);
		while ((tuple = sts_parallel_scan_next(old_inner_tuples[i], &hashvalue)))
		{
			size_t		tuple_size = MAXALIGN(HJTUPLE_OVERHEAD + tuple->t_len);
			int			bucketno;
			int			batchno;

			/* 决定它进入新一代中的哪个分区。 */
			ExecHashGetBucketAndBatch(hashtable, hashvalue, &bucketno,
									  &batchno);

			hashtable->batches[batchno].estimated_size += tuple_size;
			++hashtable->batches[batchno].ntuples;
			++hashtable->batches[i].old_ntuples;

			/* 将该元组存入其新批次。 */
			sts_puttuple(hashtable->batches[batchno].inner_tuples,
						 &hashvalue, tuple);

			CHECK_FOR_INTERRUPTS();
		}
		sts_end_parallel_scan(old_inner_tuples[i]);
	}

	pfree(old_inner_tuples);
}

/*
 * 将后端本地的每批次计数器传输到共享总计中。
 */
static void
ExecParallelHashMergeCounters(HashJoinTable hashtable)
{
	ParallelHashJoinState *pstate = hashtable->parallel_state;
	int			i;

	LWLockAcquire(&pstate->lock, LW_EXCLUSIVE);
	pstate->total_tuples = 0;
	for (i = 0; i < hashtable->nbatch; ++i)
	{
		ParallelHashJoinBatchAccessor *batch = &hashtable->batches[i];

		batch->shared->size += batch->size;
		batch->shared->estimated_size += batch->estimated_size;
		batch->shared->ntuples += batch->ntuples;
		batch->shared->old_ntuples += batch->old_ntuples;
		batch->size = 0;
		batch->estimated_size = 0;
		batch->ntuples = 0;
		batch->old_ntuples = 0;
		pstate->total_tuples += batch->shared->ntuples;
	}
	LWLockRelease(&pstate->lock);
}

/*
 * ExecHashIncreaseNumBuckets
 * 		增加原始桶数以减少每个桶中的元组数量
 */
static void
ExecHashIncreaseNumBuckets(HashJoinTable hashtable)
{
	HashMemoryChunk chunk;

	/* 如果不是增加则不做任何操作（它叫 increase 是有原因的） */
	if (hashtable->nbuckets >= hashtable->nbuckets_optimal)
		return;

#ifdef HJDEBUG
	printf("Hashjoin %p: increasing nbuckets %d => %d\n",
		   hashtable, hashtable->nbuckets, hashtable->nbuckets_optimal);
#endif

	hashtable->nbuckets = hashtable->nbuckets_optimal;
	hashtable->log2_nbuckets = hashtable->log2_nbuckets_optimal;

	Assert(hashtable->nbuckets > 1);
	Assert(hashtable->nbuckets <= (INT_MAX / 2));
	Assert(hashtable->nbuckets == (1 << hashtable->log2_nbuckets));

	/*
	 * 只需重新分配适当数量的桶 - 无需遍历这些桶 - 我们可以遍历密集分配的
	 * chunk（就像在 ExecHashIncreaseNumBatches 中一样，但不必执行拷贝到新
	 * chunk 的操作）
	 */
	hashtable->buckets.unshared =
		repalloc_array(hashtable->buckets.unshared,
					   HashJoinTuple, hashtable->nbuckets);

	memset(hashtable->buckets.unshared, 0,
		   hashtable->nbuckets * sizeof(HashJoinTuple));

	/* 扫描所有 chunk 中的所有元组以重建哈希表 */
	for (chunk = hashtable->chunks; chunk != NULL; chunk = chunk->next.unshared)
	{
		/* 处理存储在此 chunk 中的所有元组 */
		size_t		idx = 0;

		while (idx < chunk->used)
		{
			HashJoinTuple hashTuple = (HashJoinTuple) (HASH_CHUNK_DATA(chunk) + idx);
			int			bucketno;
			int			batchno;

			ExecHashGetBucketAndBatch(hashtable, hashTuple->hashvalue,
									  &bucketno, &batchno);

			/* 将元组添加到合适的桶 */
			hashTuple->next.unshared = hashtable->buckets.unshared[bucketno];
			hashtable->buckets.unshared[bucketno] = hashTuple;

			/* 将下标推进到该元组之后 */
			idx += MAXALIGN(HJTUPLE_OVERHEAD +
							HJTUPLE_MINTUPLE(hashTuple)->t_len);
		}

		/* 允许此循环可被取消 */
		CHECK_FOR_INTERRUPTS();
	}
}

static void
ExecParallelHashIncreaseNumBuckets(HashJoinTable hashtable)
{
	ParallelHashJoinState *pstate = hashtable->parallel_state;
	int			i;
	HashMemoryChunk chunk;
	dsa_pointer chunk_s;

	Assert(BarrierPhase(&pstate->build_barrier) == PHJ_BUILD_HASH_INNER);

	/*
	 * 虽然不太可能，但我们需要做好在操作进行中途出现新参与者的准备，
	 * 因此需要在这里根据屏障阶段进行 switch 分支。
	 */
	switch (PHJ_GROW_BUCKETS_PHASE(BarrierPhase(&pstate->grow_buckets_barrier)))
	{
		case PHJ_GROW_BUCKETS_ELECT:
			/* 选举一个参与者来准备增加 nbuckets。 */
			if (BarrierArriveAndWait(&pstate->grow_buckets_barrier,
									 WAIT_EVENT_HASH_GROW_BUCKETS_ELECT))
			{
				size_t		size;
				dsa_pointer_atomic *buckets;

				/* 将桶数组大小翻倍。 */
				pstate->nbuckets *= 2;
				size = pstate->nbuckets * sizeof(dsa_pointer_atomic);
				hashtable->batches[0].shared->size += size / 2;
				dsa_free(hashtable->area, hashtable->batches[0].shared->buckets);
				hashtable->batches[0].shared->buckets =
					dsa_allocate(hashtable->area, size);
				buckets = (dsa_pointer_atomic *)
					dsa_get_address(hashtable->area,
									hashtable->batches[0].shared->buckets);
				for (i = 0; i < pstate->nbuckets; ++i)
					dsa_pointer_atomic_init(&buckets[i], InvalidDsaPointer);

				/* 将 chunk 列表放入工作队列。 */
				pstate->chunk_work_queue = hashtable->batches[0].shared->chunks;

				/* 清除标志。 */
				pstate->growth = PHJ_GROWTH_OK;
			}
			pg_fallthrough;

		case PHJ_GROW_BUCKETS_REALLOCATE:
			/* 等待上述操作完成。 */
			BarrierArriveAndWait(&pstate->grow_buckets_barrier,
								 WAIT_EVENT_HASH_GROW_BUCKETS_REALLOCATE);
			pg_fallthrough;

		case PHJ_GROW_BUCKETS_REINSERT:
			/* 将所有元组重新插入哈希表。 */
			ExecParallelHashEnsureBatchAccessors(hashtable);
			ExecParallelHashTableSetCurrentBatch(hashtable, 0);
			while ((chunk = ExecParallelHashPopChunkQueue(hashtable, &chunk_s)))
			{
				size_t		idx = 0;

				while (idx < chunk->used)
				{
					HashJoinTuple hashTuple = (HashJoinTuple) (HASH_CHUNK_DATA(chunk) + idx);
					dsa_pointer shared = chunk_s + HASH_CHUNK_HEADER_SIZE + idx;
					int			bucketno;
					int			batchno;

					ExecHashGetBucketAndBatch(hashtable, hashTuple->hashvalue,
											  &bucketno, &batchno);
					Assert(batchno == 0);

					/* 将元组添加到合适的桶 */
					ExecParallelHashPushTuple(&hashtable->buckets.shared[bucketno],
											  hashTuple, shared);

					/* 将下标推进到该元组之后 */
					idx += MAXALIGN(HJTUPLE_OVERHEAD +
									HJTUPLE_MINTUPLE(hashTuple)->t_len);
				}

				/* 允许此循环可被取消 */
				CHECK_FOR_INTERRUPTS();
			}
			BarrierArriveAndWait(&pstate->grow_buckets_barrier,
								 WAIT_EVENT_HASH_GROW_BUCKETS_REINSERT);
	}
}

/*
 * ExecHashTableInsert
 * 		根据哈希值将元组插入哈希表，或者将其写入后续批次的临时文件
 *
 * 注意：传入的 TupleTableSlot 可能包含常规元组、最小元组（minimal）或
 * 虚拟元组；特别是从批次文件重新加载元组时一定会遇到最小元组的情况。
 * 对于常规元组的情况，如果不强制将槽内容转换为最小形式可以节省一些周期；
 * 目前尚不清楚是否值得为此引入混乱代码。
 */
void
ExecHashTableInsert(HashJoinTable hashtable,
					TupleTableSlot *slot,
					uint32 hashvalue)
{
	bool		shouldFree;
	MinimalTuple tuple = ExecFetchSlotMinimalTuple(slot, &shouldFree);
	int			bucketno;
	int			batchno;

	ExecHashGetBucketAndBatch(hashtable, hashvalue,
							  &bucketno, &batchno);

	/*
	 * 决定是将元组放入哈希表还是临时文件
	 */
	if (batchno == hashtable->curbatch)
	{
		/*
		 * 将元组放入哈希表
		 */
		HashJoinTuple hashTuple;
		int			hashTupleSize;

		/* 创建 HashJoinTuple */
		hashTupleSize = HJTUPLE_OVERHEAD + tuple->t_len;
		hashTuple = (HashJoinTuple) dense_alloc(hashtable, hashTupleSize);

		hashTuple->hashvalue = hashvalue;
		memcpy(HJTUPLE_MINTUPLE(hashTuple), tuple, tuple->t_len);

		/*
		 * 我们总是在插入时重置元组已匹配标志。即使是从批次文件重新加载元组时
		 * 这样做也是可以的，因为元组在进入批次文件之前不可能已经与外层元组匹配过。
		 */
		HeapTupleHeaderClearMatch(HJTUPLE_MINTUPLE(hashTuple));

		/* 将其压入桶链表头部 */
		hashTuple->next.unshared = hashtable->buckets.unshared[bucketno];
		hashtable->buckets.unshared[bucketno] = hashTuple;

		/*
		 * 如果我们刚刚超过 NTUP_PER_BUCKET 阈值，就增加（最优）桶数，但这仅在
		 * 仍然只有单个批次时进行。注意，只要仍为单批次，totalTuples -
		 * skewTuples 才是哈希表大小的可靠指标。
		 */
		if (hashtable->nbatch == 1 &&
			(hashtable->totalTuples - hashtable->skewTuples) >
			(hashtable->nbuckets_optimal * NTUP_PER_BUCKET))
		{
			/* 防止整数溢出和分配大小溢出 */
			if (hashtable->nbuckets_optimal <= INT_MAX / 2 &&
				hashtable->nbuckets_optimal * 2 <= MaxAllocSize / sizeof(HashJoinTuple))
			{
				hashtable->nbuckets_optimal *= 2;
				hashtable->log2_nbuckets_optimal += 1;
			}
		}

		/* 计入已用空间；如果用得过多则退避 */
		hashtable->spaceUsed += hashTupleSize;
		if (hashtable->spaceUsed > hashtable->spacePeak)
			hashtable->spacePeak = hashtable->spaceUsed;
		if (hashtable->spaceUsed +
			hashtable->nbuckets_optimal * sizeof(HashJoinTuple)
			> hashtable->spaceAllowed)
			ExecHashIncreaseNumBatches(hashtable);
	}
	else
	{
		/*
		 * 将该元组放入后续批次的临时文件中
		 */
		Assert(batchno > hashtable->curbatch);
		ExecHashJoinSaveTuple(tuple,
							  hashvalue,
							  &hashtable->innerBatchFile[batchno],
							  hashtable);
	}

	if (shouldFree)
		heap_free_minimal_tuple(tuple);
}

/*
 * ExecParallelHashTableInsert
 * 		将元组插入共享哈希表或共享批次 tuplestore
 */
void
ExecParallelHashTableInsert(HashJoinTable hashtable,
							TupleTableSlot *slot,
							uint32 hashvalue)
{
	bool		shouldFree;
	MinimalTuple tuple = ExecFetchSlotMinimalTuple(slot, &shouldFree);
	dsa_pointer shared;
	int			bucketno;
	int			batchno;

retry:
	ExecHashGetBucketAndBatch(hashtable, hashvalue, &bucketno, &batchno);

	if (batchno == 0)
	{
		HashJoinTuple hashTuple;

		/* 尝试将其加载到内存中。 */
		Assert(BarrierPhase(&hashtable->parallel_state->build_barrier) ==
			   PHJ_BUILD_HASH_INNER);
		hashTuple = ExecParallelHashTupleAlloc(hashtable,
											   HJTUPLE_OVERHEAD + tuple->t_len,
											   &shared);
		if (hashTuple == NULL)
			goto retry;

		/* 将哈希值存储在 HashJoinTuple 头部。 */
		hashTuple->hashvalue = hashvalue;
		memcpy(HJTUPLE_MINTUPLE(hashTuple), tuple, tuple->t_len);
		HeapTupleHeaderClearMatch(HJTUPLE_MINTUPLE(hashTuple));

		/* 将其压入桶链表头部 */
		ExecParallelHashPushTuple(&hashtable->buckets.shared[bucketno],
								  hashTuple, shared);
	}
	else
	{
		size_t		tuple_size = MAXALIGN(HJTUPLE_OVERHEAD + tuple->t_len);

		Assert(batchno > 0);

		/* 如有必要，尝试在批次中预分配空间。 */
		if (hashtable->batches[batchno].preallocated < tuple_size)
		{
			if (!ExecParallelHashTuplePrealloc(hashtable, batchno, tuple_size))
				goto retry;
		}

		Assert(hashtable->batches[batchno].preallocated >= tuple_size);
		hashtable->batches[batchno].preallocated -= tuple_size;
		sts_puttuple(hashtable->batches[batchno].inner_tuples, &hashvalue,
					 tuple);
	}
	++hashtable->batches[batchno].ntuples;

	if (shouldFree)
		heap_free_minimal_tuple(tuple);
}

/*
 * 将元组插入当前哈希表。与 ExecParallelHashTableInsert 不同，此版本
 * 不准备将元组发送到其他批次或处理内存不足情况，且仅应在禁用增长后用于
 * 属于当前批次的元组。
 */
void
ExecParallelHashTableInsertCurrentBatch(HashJoinTable hashtable,
										TupleTableSlot *slot,
										uint32 hashvalue)
{
	bool		shouldFree;
	MinimalTuple tuple = ExecFetchSlotMinimalTuple(slot, &shouldFree);
	HashJoinTuple hashTuple;
	dsa_pointer shared;
	int			batchno;
	int			bucketno;

	ExecHashGetBucketAndBatch(hashtable, hashvalue, &bucketno, &batchno);
	Assert(batchno == hashtable->curbatch);
	hashTuple = ExecParallelHashTupleAlloc(hashtable,
										   HJTUPLE_OVERHEAD + tuple->t_len,
										   &shared);
	hashTuple->hashvalue = hashvalue;
	memcpy(HJTUPLE_MINTUPLE(hashTuple), tuple, tuple->t_len);
	HeapTupleHeaderClearMatch(HJTUPLE_MINTUPLE(hashTuple));
	ExecParallelHashPushTuple(&hashtable->buckets.shared[bucketno],
							  hashTuple, shared);

	if (shouldFree)
		heap_free_minimal_tuple(tuple);
}


/*
 * ExecHashGetBucketAndBatch
 * 		确定给定哈希值的桶号和批次号
 *
 * 注意：运行期间动态增加 nbatch 不得改变给定哈希码的桶号（因为我们不会
 * 将元组移动到不同的哈希链），并且只能使批次号保持不变或增大。我们的
 * 算法是：
 * 		bucketno = hashvalue MOD nbuckets
 * 		batchno = ROR(hashvalue, log2_nbuckets) MOD nbatch
 * 其中 nbuckets 和 nbatch 预期都是 2 的幂，因此我们可以通过移位和掩码
 * 完成计算。（这假定所有哈希函数都能很好地随机化其所有输出位，否则桶或
 * 批次的占用率可能会严重倾斜。）
 *
 * 当 nbatch == 1 时，由于动态增加桶数，nbuckets 和 log2_nbuckets 可能
 * 会变化。一旦开始分批，该值便固定下来，在整个连接过程中不再改变
 * （这使得按这里的方式计算批次号成为可能）。
 *
 * nbatch 始终是 2 的幂；我们只通过翻倍来增加它。这实际上是在 batchno
 * 的高位再增加一位。在非常大的连接中，我们可能会耗尽可增加的位，因此
 * 我们通过循环右移哈希值来实现。当虚拟桶的数量超过 2^32 时，这会导致
 * batchno 从 bucketno 借位。拥有更长的桶链总比失去划分批次的能力要好。
 */
void
ExecHashGetBucketAndBatch(HashJoinTable hashtable,
						  uint32 hashvalue,
						  int *bucketno,
						  int *batchno)
{
	uint32		nbuckets = (uint32) hashtable->nbuckets;
	uint32		nbatch = (uint32) hashtable->nbatch;

	if (nbatch > 1)
	{
		*bucketno = hashvalue & (nbuckets - 1);
		*batchno = pg_rotate_right32(hashvalue,
									 hashtable->log2_nbuckets) & (nbatch - 1);
	}
	else
	{
		*bucketno = hashvalue & (nbuckets - 1);
		*batchno = 0;
	}
}

/*
 * ExecScanHashBucket
 * 		扫描哈希桶以查找与当前外层元组匹配的元组
 *
 * 当前外层元组必须存储在 econtext->ecxt_outertuple 中。
 *
 * 成功时，内层元组会被存入 hjstate->hj_CurTuple 和
 * econtext->ecxt_innertuple（后者使用 hjstate->hj_HashTupleSlot 作为槽）。
 */
bool
ExecScanHashBucket(HashJoinState *hjstate,
				   ExprContext *econtext)
{
	ExprState  *hjclauses = hjstate->hashclauses;
	HashJoinTable hashtable = hjstate->hj_HashTable;
	HashJoinTuple hashTuple = hjstate->hj_CurTuple;
	uint32		hashvalue = hjstate->hj_CurHashValue;

	/*
	 * hj_CurTuple 是从当前桶上次返回的元组的地址；如果该开始扫描新桶，则为
	 * NULL。
	 *
	 * 如果元组哈希到倾斜桶，则扫描倾斜桶；否则扫描标准哈希表桶。
	 */
	if (hashTuple != NULL)
		hashTuple = hashTuple->next.unshared;
	else if (hjstate->hj_CurSkewBucketNo != INVALID_SKEW_BUCKET_NO)
		hashTuple = hashtable->skewBucket[hjstate->hj_CurSkewBucketNo]->tuples;
	else
		hashTuple = hashtable->buckets.unshared[hjstate->hj_CurBucketNo];

	while (hashTuple != NULL)
	{
		if (hashTuple->hashvalue == hashvalue)
		{
			TupleTableSlot *inntuple;

			/* 将哈希表的元组插入执行槽以便 ExecQual 看到它 */
			inntuple = ExecStoreMinimalTuple(HJTUPLE_MINTUPLE(hashTuple),
											 hjstate->hj_HashTupleSlot,
											 false);	/* 不要 pfree */
			econtext->ecxt_innertuple = inntuple;

			if (ExecQualAndReset(hjclauses, econtext))
			{
				hjstate->hj_CurTuple = hashTuple;
				return true;
			}
		}

		hashTuple = hashTuple->next.unshared;
	}

	/*
	 * 无匹配
	 */
	return false;
}

/*
 * ExecParallelScanHashBucket
 * 		扫描哈希桶以查找与当前外层元组匹配的元组
 *
 * 当前外层元组必须存储在 econtext->ecxt_outertuple 中。
 *
 * 成功时，内层元组会被存入 hjstate->hj_CurTuple 和
 * econtext->ecxt_innertuple（后者使用 hjstate->hj_HashTupleSlot 作为槽）。
 */
bool
ExecParallelScanHashBucket(HashJoinState *hjstate,
						   ExprContext *econtext)
{
	ExprState  *hjclauses = hjstate->hashclauses;
	HashJoinTable hashtable = hjstate->hj_HashTable;
	HashJoinTuple hashTuple = hjstate->hj_CurTuple;
	uint32		hashvalue = hjstate->hj_CurHashValue;

	/*
	 * hj_CurTuple 是从当前桶上次返回的元组的地址；如果该开始扫描新桶，则为
	 * NULL。
	 */
	if (hashTuple != NULL)
		hashTuple = ExecParallelHashNextTuple(hashtable, hashTuple);
	else
		hashTuple = ExecParallelHashFirstTuple(hashtable,
											   hjstate->hj_CurBucketNo);

	while (hashTuple != NULL)
	{
		if (hashTuple->hashvalue == hashvalue)
		{
			TupleTableSlot *inntuple;

			/* 将哈希表的元组插入执行槽以便 ExecQual 看到它 */
			inntuple = ExecStoreMinimalTuple(HJTUPLE_MINTUPLE(hashTuple),
											 hjstate->hj_HashTupleSlot,
											 false);	/* 不要 pfree */
			econtext->ecxt_innertuple = inntuple;

			if (ExecQualAndReset(hjclauses, econtext))
			{
				hjstate->hj_CurTuple = hashTuple;
				return true;
			}
		}

		hashTuple = ExecParallelHashNextTuple(hashtable, hashTuple);
	}

	/*
	 * 无匹配
	 */
	return false;
}

/*
 * ExecPrepHashTableForUnmatched
 * 		为一系列 ExecScanHashTableForUnmatched 调用做准备
 */
void
ExecPrepHashTableForUnmatched(HashJoinState *hjstate)
{
	/*----------
	 * 在此扫描期间，我们按如下方式使用 HashJoinState 字段：
	 *
	 * hj_CurBucketNo：下一个要扫描的常规桶
	 * hj_CurSkewBucketNo：下一个倾斜桶（skewBucketNums 中的下标）
	 * hj_CurTuple：上次返回的元组，或 NULL 以开始下一个桶
	 * ----------
	 */
	hjstate->hj_CurBucketNo = 0;
	hjstate->hj_CurSkewBucketNo = 0;
	hjstate->hj_CurTuple = NULL;
}

/*
 * 判断此进程是否允许运行未匹配扫描。如果允许，将批次屏障推进到
 * PHJ_BATCH_SCAN 并返回 true。否则分离该批次并返回 false。
 */
bool
ExecParallelPrepHashTableForUnmatched(HashJoinState *hjstate)
{
	HashJoinTable hashtable = hjstate->hj_HashTable;
	int			curbatch = hashtable->curbatch;
	ParallelHashJoinBatch *batch = hashtable->batches[curbatch].shared;

	Assert(BarrierPhase(&batch->batch_barrier) == PHJ_BATCH_PROBE);

	/*
	 * 在批次屏障上等待并非无死锁的，因为它处于 PHJ_BATCH_PROBE 阶段，因此
	 * 附着到它的进程已经输出了元组。因此，我们将举行一次无等待选举
	 * （wait-free election）：只有一个进程可以继续进入下一阶段，其余所有
	 * 进程都从该批次分离。如果还有其他批次，它们仍可以继续处理其他批次。
	 */
	if (!BarrierArriveAndDetachExceptLast(&batch->batch_barrier))
	{
		/* 此进程认为该批次已完成。 */
		hashtable->batches[hashtable->curbatch].done = true;

		/* 确保所有临时文件已关闭。 */
		sts_end_parallel_scan(hashtable->batches[curbatch].inner_tuples);
		sts_end_parallel_scan(hashtable->batches[curbatch].outer_tuples);

		/*
		 * 跟踪我们见过的最大批次，这通常在 ExecHashTableDetachBatch() 中完成。
		 */
		hashtable->spacePeak =
			Max(hashtable->spacePeak,
				batch->size + sizeof(dsa_pointer_atomic) * hashtable->nbuckets);
		hashtable->curbatch = -1;
		return false;
	}

	/* 现在只有我们自己独占此批次。 */
	Assert(BarrierPhase(&batch->batch_barrier) == PHJ_BATCH_SCAN);

	/*
	 * 是否有另一个进程决定提前放弃，并命令所有进程跳过未匹配扫描？
	 */
	if (batch->skip_unmatched)
	{
		hashtable->batches[hashtable->curbatch].done = true;
		ExecHashTableDetachBatch(hashtable);
		return false;
	}

	/* 现在准备进程本地状态，与非并行连接一样。 */
	ExecPrepHashTableForUnmatched(hjstate);

	return true;
}

/*
 * ExecScanHashTableForUnmatched
 * 		扫描哈希表以查找未匹配的内层元组
 *
 * 成功时，内层元组会被存入 hjstate->hj_CurTuple 和
 * econtext->ecxt_innertuple（后者使用 hjstate->hj_HashTupleSlot 作为槽）。
 */
bool
ExecScanHashTableForUnmatched(HashJoinState *hjstate, ExprContext *econtext)
{
	HashJoinTable hashtable = hjstate->hj_HashTable;
	HashJoinTuple hashTuple = hjstate->hj_CurTuple;

	for (;;)
	{
		/*
		 * hj_CurTuple 是从当前桶上次返回的元组的地址；如果该开始扫描新桶，则为
		 * NULL。
		 */
		if (hashTuple != NULL)
			hashTuple = hashTuple->next.unshared;
		else if (hjstate->hj_CurBucketNo < hashtable->nbuckets)
		{
			hashTuple = hashtable->buckets.unshared[hjstate->hj_CurBucketNo];
			hjstate->hj_CurBucketNo++;
		}
		else if (hjstate->hj_CurSkewBucketNo < hashtable->nSkewBuckets)
		{
			int			j = hashtable->skewBucketNums[hjstate->hj_CurSkewBucketNo];

			hashTuple = hashtable->skewBucket[j]->tuples;
			hjstate->hj_CurSkewBucketNo++;
		}
		else
			break;				/* 已完成所有桶 */

		while (hashTuple != NULL)
		{
			if (!HeapTupleHeaderHasMatch(HJTUPLE_MINTUPLE(hashTuple)))
			{
				TupleTableSlot *inntuple;

				/* 将哈希表的元组插入执行槽 */
				inntuple = ExecStoreMinimalTuple(HJTUPLE_MINTUPLE(hashTuple),
												 hjstate->hj_HashTupleSlot,
												 false);	/* 不要 pfree */
				econtext->ecxt_innertuple = inntuple;

				/*
				 * 每次重置临时内存；虽然此函数不执行任何过滤条件求值，但调用者会执行，
				 * 因此让它与 ExecScanHashBucket 保持一致。
				 */
				ResetExprContext(econtext);

				hjstate->hj_CurTuple = hashTuple;
				return true;
			}

			hashTuple = hashTuple->next.unshared;
		}

		/* 允许此循环可被取消 */
		CHECK_FOR_INTERRUPTS();
	}

	/*
	 * 没有更多未匹配的元组
	 */
	return false;
}

/*
 * ExecParallelScanHashTableForUnmatched
 * 		在并行连接中扫描哈希表以查找未匹配的内层元组
 *
 * 成功时，内层元组会被存入 hjstate->hj_CurTuple 和
 * econtext->ecxt_innertuple（后者使用 hjstate->hj_HashTupleSlot 作为槽）。
 */
bool
ExecParallelScanHashTableForUnmatched(HashJoinState *hjstate,
									  ExprContext *econtext)
{
	HashJoinTable hashtable = hjstate->hj_HashTable;
	HashJoinTuple hashTuple = hjstate->hj_CurTuple;

	for (;;)
	{
		/*
		 * hj_CurTuple 是从当前桶上次返回的元组的地址；如果该开始扫描新桶，则为
		 * NULL。
		 */
		if (hashTuple != NULL)
			hashTuple = ExecParallelHashNextTuple(hashtable, hashTuple);
		else if (hjstate->hj_CurBucketNo < hashtable->nbuckets)
			hashTuple = ExecParallelHashFirstTuple(hashtable,
												   hjstate->hj_CurBucketNo++);
		else
			break;				/* 已完成所有桶 */

		while (hashTuple != NULL)
		{
			if (!HeapTupleHeaderHasMatch(HJTUPLE_MINTUPLE(hashTuple)))
			{
				TupleTableSlot *inntuple;

				/* 将哈希表的元组插入执行槽 */
				inntuple = ExecStoreMinimalTuple(HJTUPLE_MINTUPLE(hashTuple),
												 hjstate->hj_HashTupleSlot,
												 false);	/* 不要 pfree */
				econtext->ecxt_innertuple = inntuple;

				/*
				 * 每次重置临时内存；虽然此函数不执行任何过滤条件求值，但调用者会执行，
				 * 因此让它与 ExecScanHashBucket 保持一致。
				 */
				ResetExprContext(econtext);

				hjstate->hj_CurTuple = hashTuple;
				return true;
			}

			hashTuple = ExecParallelHashNextTuple(hashtable, hashTuple);
		}

		/* 允许此循环可被取消 */
		CHECK_FOR_INTERRUPTS();
	}

	/*
	 * 没有更多未匹配的元组
	 */
	return false;
}

/*
 * ExecHashTableReset
 *
 * 		为新批次重置哈希表头
 */
void
ExecHashTableReset(HashJoinTable hashtable)
{
	MemoryContext oldcxt;
	int			nbuckets = hashtable->nbuckets;

	/*
	 * 释放上一轮中获取的所有哈希桶和元组，并为新一轮重新初始化上下文。
	 */
	MemoryContextReset(hashtable->batchCxt);
	oldcxt = MemoryContextSwitchTo(hashtable->batchCxt);

	/* 重新分配并重新初始化哈希桶头。 */
	hashtable->buckets.unshared = palloc0_array(HashJoinTuple, nbuckets);

	hashtable->spaceUsed = 0;

	MemoryContextSwitchTo(oldcxt);

	/* 忘记 chunk（其内存已在上面的上下文重置中释放）。 */
	hashtable->chunks = NULL;
}

/*
 * ExecHashTableResetMatchFlags
 * 		清除表中所有的 HeapTupleHeaderHasMatch 标志
 */
void
ExecHashTableResetMatchFlags(HashJoinTable hashtable)
{
	HashJoinTuple tuple;
	int			i;

	/* 重置主表中的所有标志 ... */
	for (i = 0; i < hashtable->nbuckets; i++)
	{
		for (tuple = hashtable->buckets.unshared[i]; tuple != NULL;
			 tuple = tuple->next.unshared)
			HeapTupleHeaderClearMatch(HJTUPLE_MINTUPLE(tuple));
	}

	/* ... 倾斜桶（如果有）也执行相同操作 */
	for (i = 0; i < hashtable->nSkewBuckets; i++)
	{
		int			j = hashtable->skewBucketNums[i];
		HashSkewBucket *skewBucket = hashtable->skewBucket[j];

		for (tuple = skewBucket->tuples; tuple != NULL; tuple = tuple->next.unshared)
			HeapTupleHeaderClearMatch(HJTUPLE_MINTUPLE(tuple));
	}
}


void
ExecReScanHash(HashState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	/*
	 * 如果子节点的 chgParam 非 NULL，那么该计划将在首次 ExecProcNode 时被
	 * 重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}


/*
 * ExecHashBuildSkewHash
 *
 * 		如果我们能识别出外关系连接键的高频值（MCV），则设置倾斜优化。
 * 		我们根据可用内存所允许的槽数，为每个 MCV 的哈希值创建一个倾斜
 * 		哈希桶。
 */
static void
ExecHashBuildSkewHash(HashState *hashstate, HashJoinTable hashtable,
					  Hash *node, int mcvsToUse)
{
	HeapTupleData *statsTuple;
	AttStatsSlot sslot;

	/* 如果规划器未识别出外关系的连接键，则不做任何操作 */
	if (!OidIsValid(node->skewTable))
		return;
	/* 此外，如果没有足够空间容纳至少一个倾斜桶，也不做任何操作 */
	if (mcvsToUse <= 0)
		return;

	/*
	 * 尝试查找外关系连接键的 MCV 统计信息。
	 */
	statsTuple = SearchSysCache3(STATRELATTINH,
								 ObjectIdGetDatum(node->skewTable),
								 Int16GetDatum(node->skewColumn),
								 BoolGetDatum(node->skewInherit));
	if (!HeapTupleIsValid(statsTuple))
		return;

	if (get_attstatsslot(&sslot, statsTuple,
						 STATISTIC_KIND_MCV, InvalidOid,
						 ATTSTATSSLOT_VALUES | ATTSTATSSLOT_NUMBERS))
	{
		double		frac;
		int			nbuckets;
		int			i;

		if (mcvsToUse > sslot.nvalues)
			mcvsToUse = sslot.nvalues;

		/*
		 * 计算外关系中将参与倾斜优化的预期比例。如果低于
		 * SKEW_MIN_OUTER_FRACTION，则不使用倾斜优化。
		 */
		frac = 0;
		for (i = 0; i < mcvsToUse; i++)
			frac += sslot.numbers[i];
		if (frac < SKEW_MIN_OUTER_FRACTION)
		{
			free_attstatsslot(&sslot);
			ReleaseSysCache(statsTuple);
			return;
		}

		/*
		 * 好了，设置倾斜哈希表。
		 *
		 * skewBucket[] 是一个开放寻址哈希表，其大小为大于 MCV 数量的 2 的幂。
		 * （这确保至少有一个空条目，因此搜索总是会终止。）
		 *
		 * 注意：如果 mcvsToUse 超过 INT_MAX/8 或 MaxAllocSize/sizeof(void *)/8，
		 * 此代码可能会失败；但目前不可能出现这种情况，因为我们将 pg_statistic
		 * 条目限制在远小于该值的范围内。
		 */
		nbuckets = pg_nextpower2_32(mcvsToUse + 1);
		/* 多用两位以帮助避免冲突 */
		nbuckets <<= 2;

		hashtable->skewEnabled = true;
		hashtable->skewBucketLen = nbuckets;

		/*
		 * 我们在哈希表的批次上下文中分配桶内存。它仅在第一个批次期间需要，
		 * 这确保在第一个批次结束后它会被自动移除。
		 */
		hashtable->skewBucket = (HashSkewBucket **)
			MemoryContextAllocZero(hashtable->batchCxt,
								   nbuckets * sizeof(HashSkewBucket *));
		hashtable->skewBucketNums = (int *)
			MemoryContextAllocZero(hashtable->batchCxt,
								   mcvsToUse * sizeof(int));

		hashtable->spaceUsed += nbuckets * sizeof(HashSkewBucket *)
			+ mcvsToUse * sizeof(int);
		hashtable->spaceUsedSkew += nbuckets * sizeof(HashSkewBucket *)
			+ mcvsToUse * sizeof(int);
		if (hashtable->spaceUsed > hashtable->spacePeak)
			hashtable->spacePeak = hashtable->spaceUsed;

		/*
		 * 为每个 MCV 哈希值创建一个倾斜桶。
		 *
		 * 注意：按 MCV 频率递减的顺序创建桶非常重要。如果我们不得不移除部分
		 * 桶，必须按创建的相反顺序移除（参见 ExecHashRemoveNextSkewBucket 中的
		 * 说明），而我们希望最不常见的 MCV 最先被移除。
		 */

		for (i = 0; i < mcvsToUse; i++)
		{
			uint32		hashvalue;
			int			bucket;

			hashvalue = DatumGetUInt32(FunctionCall1Coll(hashstate->skew_hashfunction,
														 hashstate->skew_collation,
														 sslot.values[i]));

			/*
			 * 只要我们还没有遇到哈希表中的空洞且还没有命中目标桶，就说明与某个
			 * 先前的哈希值发生了冲突，因此尝试下一个桶位置。注：此代码必须与
			 * ExecHashGetSkewBucket 保持一致。
			 */
			bucket = hashvalue & (nbuckets - 1);
			while (hashtable->skewBucket[bucket] != NULL &&
				   hashtable->skewBucket[bucket]->hashvalue != hashvalue)
				bucket = (bucket + 1) & (nbuckets - 1);

			/*
			 * 如果我们发现一个具有相同哈希值的现有桶，则保留不动。允许两个 MCV
			 * 共享同一个哈希值。
			 */
			if (hashtable->skewBucket[bucket] != NULL)
				continue;

			/* 好了，为此哈希值创建一个新的倾斜桶。 */
			hashtable->skewBucket[bucket] = (HashSkewBucket *)
				MemoryContextAlloc(hashtable->batchCxt,
								   sizeof(HashSkewBucket));
			hashtable->skewBucket[bucket]->hashvalue = hashvalue;
			hashtable->skewBucket[bucket]->tuples = NULL;
			hashtable->skewBucketNums[hashtable->nSkewBuckets] = bucket;
			hashtable->nSkewBuckets++;
			hashtable->spaceUsed += SKEW_BUCKET_OVERHEAD;
			hashtable->spaceUsedSkew += SKEW_BUCKET_OVERHEAD;
			if (hashtable->spaceUsed > hashtable->spacePeak)
				hashtable->spacePeak = hashtable->spaceUsed;
		}

		free_attstatsslot(&sslot);
	}

	ReleaseSysCache(statsTuple);
}

/*
 * ExecHashGetSkewBucket
 *
 * 		返回此哈希值对应的倾斜桶下标；如果该哈希值未与任何活动倾斜桶
 * 		关联，则返回 INVALID_SKEW_BUCKET_NO。
 */
int
ExecHashGetSkewBucket(HashJoinTable hashtable, uint32 hashvalue)
{
	int			bucket;

	/*
	 * 如果不执行倾斜优化（特别是初始批次完成后），总是返回
	 * INVALID_SKEW_BUCKET_NO。
	 */
	if (!hashtable->skewEnabled)
		return INVALID_SKEW_BUCKET_NO;

	/*
	 * 由于 skewBucketLen 是 2 的幂，我们可以通过按位与运算来取模。
	 */
	bucket = hashvalue & (hashtable->skewBucketLen - 1);

	/*
	 * 只要我们还没有遇到哈希表中的空洞且还没有命中目标桶，就说明与某个
	 * 其他哈希值发生了冲突，因此尝试下一个桶位置。
	 */
	while (hashtable->skewBucket[bucket] != NULL &&
		   hashtable->skewBucket[bucket]->hashvalue != hashvalue)
		bucket = (bucket + 1) & (hashtable->skewBucketLen - 1);

	/*
	 * 找到了目标桶吗？
	 */
	if (hashtable->skewBucket[bucket] != NULL)
		return bucket;

	/*
	 * 此哈希值肯定不存在哈希表条目。
	 */
	return INVALID_SKEW_BUCKET_NO;
}

/*
 * ExecHashSkewTableInsert
 *
 * 		将元组插入倾斜哈希表。
 *
 * 这通常应与 ExecHashTableInsert 中的当前批次情况相对应。
 */
static void
ExecHashSkewTableInsert(HashJoinTable hashtable,
						TupleTableSlot *slot,
						uint32 hashvalue,
						int bucketNumber)
{
	bool		shouldFree;
	MinimalTuple tuple = ExecFetchSlotMinimalTuple(slot, &shouldFree);
	HashJoinTuple hashTuple;
	int			hashTupleSize;

	/* 创建 HashJoinTuple */
	hashTupleSize = HJTUPLE_OVERHEAD + tuple->t_len;
	hashTuple = (HashJoinTuple) MemoryContextAlloc(hashtable->batchCxt,
												   hashTupleSize);
	hashTuple->hashvalue = hashvalue;
	memcpy(HJTUPLE_MINTUPLE(hashTuple), tuple, tuple->t_len);
	HeapTupleHeaderClearMatch(HJTUPLE_MINTUPLE(hashTuple));

	/* 将其压入倾斜桶链表头部 */
	hashTuple->next.unshared = hashtable->skewBucket[bucketNumber]->tuples;
	hashtable->skewBucket[bucketNumber]->tuples = hashTuple;
	Assert(hashTuple != hashTuple->next.unshared);

	/* 计入已用空间；如果用得过多则退避 */
	hashtable->skewTuples += 1;
	hashtable->spaceUsed += hashTupleSize;
	hashtable->spaceUsedSkew += hashTupleSize;
	if (hashtable->spaceUsed > hashtable->spacePeak)
		hashtable->spacePeak = hashtable->spaceUsed;
	while (hashtable->spaceUsedSkew > hashtable->spaceAllowedSkew)
		ExecHashRemoveNextSkewBucket(hashtable);

	/* 也检查我们没有超过总 spaceAllowed */
	if (hashtable->spaceUsed > hashtable->spaceAllowed)
		ExecHashIncreaseNumBatches(hashtable);

	if (shouldFree)
		heap_free_minimal_tuple(tuple);
}

/*
 * 		ExecHashRemoveNextSkewBucket
 *
 * 		通过将其元组推入主哈希表来移除价值最低的倾斜桶。
 */
static void
ExecHashRemoveNextSkewBucket(HashJoinTable hashtable)
{
	int			bucketToRemove;
	HashSkewBucket *bucket;
	uint32		hashvalue;
	int			bucketno;
	int			batchno;
	HashJoinTuple hashTuple;

	/* 定位要移除的桶 */
	bucketToRemove = hashtable->skewBucketNums[hashtable->nSkewBuckets - 1];
	bucket = hashtable->skewBucket[bucketToRemove];

	/*
	 * 计算这些元组在主哈希表中属于哪个桶和批次。它们都具有相同的哈希值，
	 * 因此对所有元组结果相同。另注意，我们在处理这些元组期间 nbatch 不可能
	 * 增加。
	 */
	hashvalue = bucket->hashvalue;
	ExecHashGetBucketAndBatch(hashtable, hashvalue, &bucketno, &batchno);

	/* 处理桶中的所有元组 */
	hashTuple = bucket->tuples;
	while (hashTuple != NULL)
	{
		HashJoinTuple nextHashTuple = hashTuple->next.unshared;
		MinimalTuple tuple;
		Size		tupleSize;

		/*
		 * 此代码必须与 ExecHashTableInsert 保持一致。我们不直接使用
		 * ExecHashTableInsert，因为它预期 TupleTableSlot，而我们已经有
		 * HashJoinTuple。
		 */
		tuple = HJTUPLE_MINTUPLE(hashTuple);
		tupleSize = HJTUPLE_OVERHEAD + tuple->t_len;

		/* 决定是将元组放入哈希表还是临时文件 */
		if (batchno == hashtable->curbatch)
		{
			/* 将元组移至主哈希表 */
			HashJoinTuple copyTuple;

			/*
			 * 我们必须将元组拷贝到密集存储中，否则它不会被 ExecHashIncreaseNumBatches
			 * 等函数找到。
			 */
			copyTuple = (HashJoinTuple) dense_alloc(hashtable, tupleSize);
			memcpy(copyTuple, hashTuple, tupleSize);
			pfree(hashTuple);

			copyTuple->next.unshared = hashtable->buckets.unshared[bucketno];
			hashtable->buckets.unshared[bucketno] = copyTuple;

			/* 我们减少了倾斜空间，但总空间没有变化 */
			hashtable->spaceUsedSkew -= tupleSize;
		}
		else
		{
			/* 将该元组放入后续批次的临时文件中 */
			Assert(batchno > hashtable->curbatch);
			ExecHashJoinSaveTuple(tuple, hashvalue,
								  &hashtable->innerBatchFile[batchno],
								  hashtable);
			pfree(hashTuple);
			hashtable->spaceUsed -= tupleSize;
			hashtable->spaceUsedSkew -= tupleSize;
		}

		/*
		 * 我们必须减少 skewTuples，但 totalTuples 不变，因为它同时统计主表和
		 * 倾斜元组。
		 */
		hashtable->skewTuples -= 1;

		hashTuple = nextHashTuple;

		/* 允许此循环可被取消 */
		CHECK_FOR_INTERRUPTS();
	}

	/*
	 * 释放桶结构体本身并将哈希表条目重置为 NULL。
	 *
	 * 注意：这远没有表面看起来那么简单，因为哈希表中可能发生冲突。假设
	 * 哈希值 A 和 B 在某个哈希表条目上冲突，且 A 先插入，因此 B 被移到了
	 * 另一个表条目。如果我们先移除 A，那么 ExecHashGetSkewBucket 就会错误地
	 * 开始报告 B 不在哈希表中，因为它在找到 B 之前会先遇到 NULL。不过，我们
	 * 总是按创建的相反顺序移除条目，因此不会发生这种失败。
	 */
	hashtable->skewBucket[bucketToRemove] = NULL;
	hashtable->nSkewBuckets--;
	pfree(bucket);
	hashtable->spaceUsed -= SKEW_BUCKET_OVERHEAD;
	hashtable->spaceUsedSkew -= SKEW_BUCKET_OVERHEAD;

	/*
	 * 如果我们已经移除了所有倾斜桶，则放弃倾斜优化。释放数组，因为它们
	 * 不再有用。
	 */
	if (hashtable->nSkewBuckets == 0)
	{
		hashtable->skewEnabled = false;
		pfree(hashtable->skewBucket);
		pfree(hashtable->skewBucketNums);
		hashtable->skewBucket = NULL;
		hashtable->skewBucketNums = NULL;
		hashtable->spaceUsed -= hashtable->spaceUsedSkew;
		hashtable->spaceUsedSkew = 0;
	}
}

/*
 * 构建一个适合保存空键输入元组的 tuplestore。（此函数不关心它用于外层
 * 元组还是内层元组。）
 *
 * 注意，在并行哈希连接中，每个工作进程都有自己的 tuplestore 用于存放
 * 这些元组。无需与其他工作进程交互即可决定如何处理它们。因此它们始终
 * 位于私有存储中。
 */
Tuplestorestate *
ExecHashBuildNullTupleStore(HashJoinTable hashtable)
{
	Tuplestorestate *tstore;
	MemoryContext oldcxt;

	/*
	 * 我们将 tuplestore 保存在 hashCxt 中以确保它不会过早消失。将其大小
	 * 设为 work_mem/16，以免过多增加节点的空间消耗。
	 */
	oldcxt = MemoryContextSwitchTo(hashtable->hashCxt);
	tstore = tuplestore_begin_heap(false, false, work_mem / 16);
	MemoryContextSwitchTo(oldcxt);
	return tstore;
}

/*
 * 在 DSM 段中为插桩数据预留空间。
 */
void
ExecHashEstimate(HashState *node, ParallelContext *pcxt)
{
	size_t		size;

	/* 如果没有插桩或没有工作进程，则不需要此项 */
	if (!node->ps.instrument || pcxt->nworkers == 0)
		return;

	size = mul_size(pcxt->nworkers, sizeof(HashInstrumentation));
	size = add_size(size, offsetof(SharedHashInfo, hinstrument));
	shm_toc_estimate_chunk(&pcxt->estimator, size);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/*
 * 在 DSM 中设置空间，供所有工作进程记录有关其哈希表的插桩数据。
 */
void
ExecHashInitializeDSM(HashState *node, ParallelContext *pcxt)
{
	size_t		size;

	/* 如果没有插桩或没有工作进程，则不需要此项 */
	if (!node->ps.instrument || pcxt->nworkers == 0)
		return;

	size = offsetof(SharedHashInfo, hinstrument) +
		pcxt->nworkers * sizeof(HashInstrumentation);
	node->shared_info = (SharedHashInfo *) shm_toc_allocate(pcxt->toc, size);

	/* 每个每工作进程区域必须以零值初始化。 */
	memset(node->shared_info, 0, size);

	node->shared_info->num_workers = pcxt->nworkers;
	shm_toc_insert(pcxt->toc, node->ps.plan->plan_node_id,
				   node->shared_info);
}

/*
 * 定位 DSM 中用于哈希表插桩数据的空间，我们将在关闭时写入该空间。
 */
void
ExecHashInitializeWorker(HashState *node, ParallelWorkerContext *pwcxt)
{
	SharedHashInfo *shared_info;

	/* 如果没有插桩，则不需要此项 */
	if (!node->ps.instrument)
		return;

	/*
	 * 在共享区域中找到我们的条目，并设置指向它的指针，以便我们在关闭或重建
	 * 哈希表时在那里累积统计信息。
	 */
	shared_info = (SharedHashInfo *)
		shm_toc_lookup(pwcxt->toc, node->ps.plan->plan_node_id, false);
	node->hinstrument = &shared_info->hinstrument[ParallelWorkerNumber];
}

/*
 * 如果需要则收集 EXPLAIN 统计信息；如果调用了 ExecHashInitializeWorker，
 * 则将其保存到 DSM 内存中，否则保存到本地存储中。在并行情况下，这必须
 * 在 ExecShutdownHash() 而非 ExecEndHash() 中完成，因为后者在我们已从
 * DSM 段分离之后才会运行。
 */
void
ExecShutdownHash(HashState *node)
{
	/* 如果正在执行 EXPLAIN 且我们尚未分配保存空间，则分配之 */
	if (node->ps.instrument && !node->hinstrument)
		node->hinstrument = palloc0_object(HashInstrumentation);
	/* 现在累积当前（最终）哈希表的数据 */
	if (node->hinstrument && node->hashtable)
		ExecHashAccumInstrumentation(node->hinstrument, node->hashtable);
}

/*
 * 在 DSM 段分离之前从工作进程检索插桩数据，以便 EXPLAIN 可以访问它。
 */
void
ExecHashRetrieveInstrumentation(HashState *node)
{
	SharedHashInfo *shared_info = node->shared_info;
	size_t		size;

	if (shared_info == NULL)
		return;

	/* 用后端本地内存中的副本替换 node->shared_info。 */
	size = offsetof(SharedHashInfo, hinstrument) +
		shared_info->num_workers * sizeof(HashInstrumentation);
	node->shared_info = palloc(size);
	memcpy(node->shared_info, shared_info, size);
}

/*
 * 将 'hashtable' 中的插桩数据累积到一个初始清零的 HashInstrumentation
 * 结构体中。
 *
 * 这用于在单个计划节点内的连续哈希表实例之间合并信息。我们取每个关注
 * 数值的最大值。最大的 nbuckets 和最大的 nbatch 值可能出现在不同的实例
 * 中，因此报告不相关的数值存在一定混淆风险；但如果我们不报告最大值，
 * 误诊性能问题的风险更大。类似地，我们希望报告最大的 spacePeak，无论它
 * 是否与最大的 nbuckets 或 nbatch 出现在同一实例中。所有实例都应具有
 * 相同的 nbuckets_original 和 nbatch_original；但在这里依赖这一点意义
 * 不大，因此采用同样方式处理它们。
 */
void
ExecHashAccumInstrumentation(HashInstrumentation *instrument,
							 HashJoinTable hashtable)
{
	instrument->nbuckets = Max(instrument->nbuckets,
							   hashtable->nbuckets);
	instrument->nbuckets_original = Max(instrument->nbuckets_original,
										hashtable->nbuckets_original);
	instrument->nbatch = Max(instrument->nbatch,
							 hashtable->nbatch);
	instrument->nbatch_original = Max(instrument->nbatch_original,
									  hashtable->nbatch_original);
	instrument->space_peak = Max(instrument->space_peak,
								 hashtable->spacePeak);
}

/*
 * 从当前活动的 HashMemoryChunk 中分配 'size' 字节
 */
static void *
dense_alloc(HashJoinTable hashtable, Size size)
{
	HashMemoryChunk newChunk;
	char	   *ptr;

	/* 以防大小尚未正确对齐 */
	size = MAXALIGN(size);

	/*
	 * 如果元组大小大于阈值，则分配一个单独的 chunk。
	 */
	if (size > HASH_CHUNK_THRESHOLD)
	{
		/* 分配新 chunk 并将其置于链表开头 */
		newChunk = (HashMemoryChunk) MemoryContextAlloc(hashtable->batchCxt,
														HASH_CHUNK_HEADER_SIZE + size);
		newChunk->maxlen = size;
		newChunk->used = size;
		newChunk->ntuples = 1;

		/*
		 * 将此 chunk 添加到链表中第一个现有 chunk 之后，以免损失 "当前" chunk
		 * 中剩余的空间。
		 */
		if (hashtable->chunks != NULL)
		{
			newChunk->next = hashtable->chunks->next;
			hashtable->chunks->next.unshared = newChunk;
		}
		else
		{
			newChunk->next.unshared = hashtable->chunks;
			hashtable->chunks = newChunk;
		}

		return HASH_CHUNK_DATA(newChunk);
	}

	/*
	 * 查看当前 chunk（如果有）中是否有足够空间容纳它。如果没有，则分配一个
	 * 全新的 chunk。
	 */
	if ((hashtable->chunks == NULL) ||
		(hashtable->chunks->maxlen - hashtable->chunks->used) < size)
	{
		/* 分配新 chunk 并将其置于链表开头 */
		newChunk = (HashMemoryChunk) MemoryContextAlloc(hashtable->batchCxt,
														HASH_CHUNK_HEADER_SIZE + HASH_CHUNK_SIZE);

		newChunk->maxlen = HASH_CHUNK_SIZE;
		newChunk->used = size;
		newChunk->ntuples = 1;

		newChunk->next.unshared = hashtable->chunks;
		hashtable->chunks = newChunk;

		return HASH_CHUNK_DATA(newChunk);
	}

	/* 当前 chunk 中有足够空间，添加该元组 */
	ptr = HASH_CHUNK_DATA(hashtable->chunks) + hashtable->chunks->used;
	hashtable->chunks->used += size;
	hashtable->chunks->ntuples += 1;

	/* 返回指向元组内存起始处的指针 */
	return ptr;
}

/*
 * 在共享密集存储中为元组分配空间。这等价于 dense_alloc，但用于使用共享
 * 内存的并行哈希。
 *
 * 在将元组加载到共享内存时，我们可能会耗尽内存并决定重新分区，或者
 * 确定负载因子过高并决定扩展桶数组，或者发现另一个参与者已命令我们
 * 协助执行上述操作。如果桶数或批次数已更改，则返回 NULL，表示调用者
 * 必须重试（并考虑该元组可能不再属于同一批次）。
 */
static HashJoinTuple
ExecParallelHashTupleAlloc(HashJoinTable hashtable, size_t size,
						   dsa_pointer *shared)
{
	ParallelHashJoinState *pstate = hashtable->parallel_state;
	dsa_pointer chunk_shared;
	HashMemoryChunk chunk;
	Size		chunk_size;
	HashJoinTuple result;
	int			curbatch = hashtable->curbatch;

	size = MAXALIGN(size);

	/*
	 * 快速路径：如果此后端的当前 chunk 中有足够空间，我们可以在不加任何锁
	 * 的情况下分配。
	 */
	chunk = hashtable->current_chunk;
	if (chunk != NULL &&
		size <= HASH_CHUNK_THRESHOLD &&
		chunk->maxlen - chunk->used >= size)
	{

		chunk_shared = hashtable->current_chunk_shared;
		Assert(chunk == dsa_get_address(hashtable->area, chunk_shared));
		*shared = chunk_shared + HASH_CHUNK_HEADER_SIZE + chunk->used;
		result = (HashJoinTuple) (HASH_CHUNK_DATA(chunk) + chunk->used);
		chunk->used += size;

		Assert(chunk->used <= chunk->maxlen);
		Assert(result == dsa_get_address(hashtable->area, *shared));

		return result;
	}

	/* 慢速路径：尝试分配一个新的 chunk。 */
	LWLockAcquire(&pstate->lock, LW_EXCLUSIVE);

	/*
	 * 检查我们是否需要协助增加桶数或批次数。
	 */
	if (pstate->growth == PHJ_GROWTH_NEED_MORE_BATCHES ||
		pstate->growth == PHJ_GROWTH_NEED_MORE_BUCKETS)
	{
		ParallelHashGrowth growth = pstate->growth;

		hashtable->current_chunk = NULL;
		LWLockRelease(&pstate->lock);

		/* 另一个参与者已命令我们协助增长。 */
		if (growth == PHJ_GROWTH_NEED_MORE_BATCHES)
			ExecParallelHashIncreaseNumBatches(hashtable);
		else if (growth == PHJ_GROWTH_NEED_MORE_BUCKETS)
			ExecParallelHashIncreaseNumBuckets(hashtable);

		/* 调用者必须重试。 */
		return NULL;
	}

	/* 超大元组拥有自己的 chunk。 */
	if (size > HASH_CHUNK_THRESHOLD)
		chunk_size = size + HASH_CHUNK_HEADER_SIZE;
	else
		chunk_size = HASH_CHUNK_SIZE;

	/* 检查是否到了增加批次或桶的时候。 */
	if (pstate->growth != PHJ_GROWTH_DISABLED)
	{
		Assert(curbatch == 0);
		Assert(BarrierPhase(&pstate->build_barrier) == PHJ_BUILD_HASH_INNER);

		/*
		 * 检查是否会超出我们的空间限制。为避免被非常大的元组或非常低的
		 * hash_mem 设置卡死，我们总是允许每个后端至少分配一个 chunk。
		 */
		if (hashtable->batches[0].at_least_one_chunk &&
			hashtable->batches[0].shared->size +
			chunk_size > pstate->space_allowed)
		{
			pstate->growth = PHJ_GROWTH_NEED_MORE_BATCHES;
			hashtable->batches[0].shared->space_exhausted = true;
			LWLockRelease(&pstate->lock);

			return NULL;
		}

		/* 检查是否会超出我们的负载因子限制。 */
		if (hashtable->nbatch == 1)
		{
			hashtable->batches[0].shared->ntuples += hashtable->batches[0].ntuples;
			hashtable->batches[0].ntuples = 0;
			/* 防止整数溢出和分配大小溢出 */
			if (hashtable->batches[0].shared->ntuples + 1 >
				hashtable->nbuckets * NTUP_PER_BUCKET &&
				hashtable->nbuckets < (INT_MAX / 2) &&
				hashtable->nbuckets * 2 <=
				MaxAllocSize / sizeof(dsa_pointer_atomic))
			{
				pstate->growth = PHJ_GROWTH_NEED_MORE_BUCKETS;
				LWLockRelease(&pstate->lock);

				return NULL;
			}
		}
	}

	/* 已获准分配新 chunk。 */
	chunk_shared = dsa_allocate(hashtable->area, chunk_size);
	hashtable->batches[curbatch].shared->size += chunk_size;
	hashtable->batches[curbatch].at_least_one_chunk = true;

	/* 设置 chunk。 */
	chunk = (HashMemoryChunk) dsa_get_address(hashtable->area, chunk_shared);
	*shared = chunk_shared + HASH_CHUNK_HEADER_SIZE;
	chunk->maxlen = chunk_size - HASH_CHUNK_HEADER_SIZE;
	chunk->used = size;

	/*
	 * 将其压入 chunk 链表，以便在需要增加桶数或批次数时（仅批次 0）以及
	 * 稍后释放内存时（所有批次）能够找到它。
	 */
	chunk->next.shared = hashtable->batches[curbatch].shared->chunks;
	hashtable->batches[curbatch].shared->chunks = chunk_shared;

	if (size <= HASH_CHUNK_THRESHOLD)
	{
		/*
		 * 将其设为当前 chunk，以便我们在未来的调用中使用快速路径填满其余部分。
		 */
		hashtable->current_chunk = chunk;
		hashtable->current_chunk_shared = chunk_shared;
	}
	LWLockRelease(&pstate->lock);

	Assert(HASH_CHUNK_DATA(chunk) == dsa_get_address(hashtable->area, *shared));
	result = (HashJoinTuple) HASH_CHUNK_DATA(chunk);

	return result;
}

/*
 * 需要由一个后端来设置包含 tuplestore 的共享批次状态。其他后端将通过
 * 调用 ExecParallelHashEnsureBatchAccessors() 确保它们拥有正确配置的
 * 访问器。
 */
static void
ExecParallelHashJoinSetUpBatches(HashJoinTable hashtable, int nbatch)
{
	ParallelHashJoinState *pstate = hashtable->parallel_state;
	ParallelHashJoinBatch *batches;
	MemoryContext oldcxt;
	int			i;

	Assert(hashtable->batches == NULL);

	/* 分配空间。 */
	pstate->batches =
		dsa_allocate0(hashtable->area,
					  EstimateParallelHashJoinBatch(hashtable) * nbatch);
	pstate->nbatch = nbatch;
	batches = dsa_get_address(hashtable->area, pstate->batches);

	/*
	 * 使用哈希连接溢出内存上下文（spillCxt）来分配访问器，包括临时文件的
	 * 缓冲区。
	 */
	oldcxt = MemoryContextSwitchTo(hashtable->spillCxt);

	/* 分配此后端的访问器数组。 */
	hashtable->nbatch = nbatch;
	hashtable->batches =
		palloc0_array(ParallelHashJoinBatchAccessor, hashtable->nbatch);

	/* 设置共享状态、tuplestore 和后端本地访问器。 */
	for (i = 0; i < hashtable->nbatch; ++i)
	{
		ParallelHashJoinBatchAccessor *accessor = &hashtable->batches[i];
		ParallelHashJoinBatch *shared = NthParallelHashJoinBatch(batches, i);
		char		name[MAXPGPATH];

		/*
		 * shared 的所有成员都已零初始化。我们只需设置 Barrier。
		 */
		BarrierInit(&shared->batch_barrier, 0);
		if (i == 0)
		{
			/* 批次 0 无需加载。 */
			BarrierAttach(&shared->batch_barrier);
			while (BarrierPhase(&shared->batch_barrier) < PHJ_BATCH_PROBE)
				BarrierArriveAndWait(&shared->batch_barrier, 0);
			BarrierDetach(&shared->batch_barrier);
		}

		/* 初始化访问器状态。所有成员都已零初始化。 */
		accessor->shared = shared;

		/* 初始化共享 tuplestore。 */
		snprintf(name, sizeof(name), "i%dof%d", i, hashtable->nbatch);
		accessor->inner_tuples =
			sts_initialize(ParallelHashJoinBatchInner(shared),
						   pstate->nparticipants,
						   ParallelWorkerNumber + 1,
						   sizeof(uint32),
						   SHARED_TUPLESTORE_SINGLE_PASS,
						   &pstate->fileset,
						   name);
		snprintf(name, sizeof(name), "o%dof%d", i, hashtable->nbatch);
		accessor->outer_tuples =
			sts_initialize(ParallelHashJoinBatchOuter(shared,
													  pstate->nparticipants),
						   pstate->nparticipants,
						   ParallelWorkerNumber + 1,
						   sizeof(uint32),
						   SHARED_TUPLESTORE_SINGLE_PASS,
						   &pstate->fileset,
						   name);
	}

	MemoryContextSwitchTo(oldcxt);
}

/*
 * 释放当前的 ParallelHashJoinBatchAccessor 对象集合。
 */
static void
ExecParallelHashCloseBatchAccessors(HashJoinTable hashtable)
{
	int			i;

	for (i = 0; i < hashtable->nbatch; ++i)
	{
		/* 确保没有文件保持打开状态。 */
		sts_end_write(hashtable->batches[i].inner_tuples);
		sts_end_write(hashtable->batches[i].outer_tuples);
		sts_end_parallel_scan(hashtable->batches[i].inner_tuples);
		sts_end_parallel_scan(hashtable->batches[i].outer_tuples);
	}
	pfree(hashtable->batches);
	hashtable->batches = NULL;
}

/*
 * 确保此后端拥有针对当前批次集合的最新访问器。
 */
static void
ExecParallelHashEnsureBatchAccessors(HashJoinTable hashtable)
{
	ParallelHashJoinState *pstate = hashtable->parallel_state;
	ParallelHashJoinBatch *batches;
	MemoryContext oldcxt;
	int			i;

	if (hashtable->batches != NULL)
	{
		if (hashtable->nbatch == pstate->nbatch)
			return;
		ExecParallelHashCloseBatchAccessors(hashtable);
	}

	/*
	 * 我们绝不应看到批次跟踪数组被释放的状态，因为如果我们在构建屏障已达到
	 * PHJ_BUILD_FREE 阶段时加入，我们本应更早放弃。
	 */
	Assert(DsaPointerIsValid(pstate->batches));

	/*
	 * 使用哈希连接溢出内存上下文（spillCxt）来分配访问器，包括临时文件的
	 * 缓冲区。
	 */
	oldcxt = MemoryContextSwitchTo(hashtable->spillCxt);

	/* 分配此后端的访问器数组。 */
	hashtable->nbatch = pstate->nbatch;
	hashtable->batches =
		palloc0_array(ParallelHashJoinBatchAccessor, hashtable->nbatch);

	/* 查找 ParallelHashJoinBatch 对象伪数组的基址。 */
	batches = (ParallelHashJoinBatch *)
		dsa_get_address(hashtable->area, pstate->batches);

	/* 设置访问器数组并附着到 tuplestore。 */
	for (i = 0; i < hashtable->nbatch; ++i)
	{
		ParallelHashJoinBatchAccessor *accessor = &hashtable->batches[i];
		ParallelHashJoinBatch *shared = NthParallelHashJoinBatch(batches, i);

		accessor->shared = shared;
		accessor->preallocated = 0;
		accessor->done = false;
		accessor->outer_eof = false;
		accessor->inner_tuples =
			sts_attach(ParallelHashJoinBatchInner(shared),
					   ParallelWorkerNumber + 1,
					   &pstate->fileset);
		accessor->outer_tuples =
			sts_attach(ParallelHashJoinBatchOuter(shared,
												  pstate->nparticipants),
					   ParallelWorkerNumber + 1,
					   &pstate->fileset);
	}

	MemoryContextSwitchTo(oldcxt);
}

/*
 * 为给定批次分配一个空的共享内存哈希表。
 */
void
ExecParallelHashTableAlloc(HashJoinTable hashtable, int batchno)
{
	ParallelHashJoinBatch *batch = hashtable->batches[batchno].shared;
	dsa_pointer_atomic *buckets;
	int			nbuckets = hashtable->parallel_state->nbuckets;
	int			i;

	batch->buckets =
		dsa_allocate(hashtable->area, sizeof(dsa_pointer_atomic) * nbuckets);
	buckets = (dsa_pointer_atomic *)
		dsa_get_address(hashtable->area, batch->buckets);
	for (i = 0; i < nbuckets; ++i)
		dsa_pointer_atomic_init(&buckets[i], InvalidDsaPointer);
}

/*
 * 如果我们当前已附着到某个共享哈希连接批次，则分离之。如果我们是最后
 * 一个分离的，则进行清理。
 */
void
ExecHashTableDetachBatch(HashJoinTable hashtable)
{
	if (hashtable->parallel_state != NULL &&
		hashtable->curbatch >= 0)
	{
		int			curbatch = hashtable->curbatch;
		ParallelHashJoinBatch *batch = hashtable->batches[curbatch].shared;
		bool		attached = true;

		/* 确保所有临时文件已关闭。 */
		sts_end_parallel_scan(hashtable->batches[curbatch].inner_tuples);
		sts_end_parallel_scan(hashtable->batches[curbatch].outer_tuples);

		/* 附着后我们总是至少能到达 PHJ_BATCH_PROBE。 */
		Assert(BarrierPhase(&batch->batch_barrier) == PHJ_BATCH_PROBE ||
			   BarrierPhase(&batch->batch_barrier) == PHJ_BATCH_SCAN);

		/*
		 * 如果我们未到达末尾就提前放弃 PHJ_BATCH_PROBE 阶段，意味着计划不再
		 * 需要任何元组，并且乐意放弃此进程子计划中缓冲的所有元组。为保证
		 * 正确性，我们不能允许任何进程执行 PHJ_BATCH_SCAN 阶段，因为我们永远
		 * 不会拥有完整的匹配位集合。因此，我们在所有后端中跳过输出未匹配元组
		 * （如果这是全连接/右连接），就好像这些元组原本都应由此进程输出，而它
		 * 也放弃了它们一样。
		 */
		if (BarrierPhase(&batch->batch_barrier) == PHJ_BATCH_PROBE &&
			!hashtable->batches[curbatch].outer_eof)
		{
			/*
			 * 在 PHJ_BATCH_PROBE 阶段多个后端可能写入此标志，但它只会在
			 * PHJ_BATCH_SCAN 阶段被读取，因此无需额外加锁。
			 */
			batch->skip_unmatched = true;
		}

		/*
		 * 即使我们没有执行全外连接/右外连接，我们仍会步进通过 PHJ_BATCH_SCAN 阶段，
		 * 只是为了维护释放在 PHJ_BATCH_FREE 中发生的不变式，但那将是无等待的。
		 */
		if (BarrierPhase(&batch->batch_barrier) == PHJ_BATCH_PROBE)
			attached = BarrierArriveAndDetachExceptLast(&batch->batch_barrier);
		if (attached && BarrierArriveAndDetach(&batch->batch_barrier))
		{
			/*
			 * 我们不再附着于批次屏障，但我们是被选中释放资源的进程，因此断言当前阶段
			 * 是安全的。只要我们还附着于构建屏障，ParallelHashJoinBatch 就不会在我们
			 * 脚下消失，这使得此访问是安全的。
			 */
			Assert(BarrierPhase(&batch->batch_barrier) == PHJ_BATCH_FREE);

			/* 释放共享 chunk 和桶。 */
			while (DsaPointerIsValid(batch->chunks))
			{
				HashMemoryChunk chunk =
					dsa_get_address(hashtable->area, batch->chunks);
				dsa_pointer next = chunk->next.shared;

				dsa_free(hashtable->area, batch->chunks);
				batch->chunks = next;
			}
			if (DsaPointerIsValid(batch->buckets))
			{
				dsa_free(hashtable->area, batch->buckets);
				batch->buckets = InvalidDsaPointer;
			}
		}

		/*
		 * 跟踪我们附着过的最大批次。尽管每个后端可能看到不同的批次子集，
		 * explain.c 会扫描所有后端的结果以找出最大值。
		 */
		hashtable->spacePeak =
			Max(hashtable->spacePeak,
				batch->size + sizeof(dsa_pointer_atomic) * hashtable->nbuckets);

		/* 记住我们未附着于任何批次。 */
		hashtable->curbatch = -1;
	}
}

/*
 * 从所有共享资源分离。如果我们是最后一个分离的，则进行清理。
 */
void
ExecHashTableDetach(HashJoinTable hashtable)
{
	ParallelHashJoinState *pstate = hashtable->parallel_state;

	/*
	 * 如果我们参与了并行查询，我们必须要么已经一直推进到 PHJ_BUILD_RUN，
	 * 要么加入过晚而处于 PHJ_BUILD_FREE。
	 */
	Assert(!pstate ||
		   BarrierPhase(&pstate->build_barrier) >= PHJ_BUILD_RUN);

	if (pstate && BarrierPhase(&pstate->build_barrier) == PHJ_BUILD_RUN)
	{
		int			i;

		/* 确保所有临时文件已关闭。 */
		if (hashtable->batches)
		{
			for (i = 0; i < hashtable->nbatch; ++i)
			{
				sts_end_write(hashtable->batches[i].inner_tuples);
				sts_end_write(hashtable->batches[i].outer_tuples);
				sts_end_parallel_scan(hashtable->batches[i].inner_tuples);
				sts_end_parallel_scan(hashtable->batches[i].outer_tuples);
			}
		}

		/* 如果我们是最后一个分离的，则清理共享内存。 */
		if (BarrierArriveAndDetach(&pstate->build_barrier))
		{
			/*
			 * 晚加入的进程会看到此状态并立即放弃。
			 */
			Assert(BarrierPhase(&pstate->build_barrier) == PHJ_BUILD_FREE);

			if (DsaPointerIsValid(pstate->batches))
			{
				dsa_free(hashtable->area, pstate->batches);
				pstate->batches = InvalidDsaPointer;
			}
		}
	}
	hashtable->parallel_state = NULL;
}

/*
 * 获取由编号标识的给定桶中的第一个元组。
 */
static inline HashJoinTuple
ExecParallelHashFirstTuple(HashJoinTable hashtable, int bucketno)
{
	HashJoinTuple tuple;
	dsa_pointer p;

	Assert(hashtable->parallel_state);
	p = dsa_pointer_atomic_read(&hashtable->buckets.shared[bucketno]);
	tuple = (HashJoinTuple) dsa_get_address(hashtable->area, p);

	return tuple;
}

/*
 * 获取与 'tuple' 位于同一桶中的下一个元组。
 */
static inline HashJoinTuple
ExecParallelHashNextTuple(HashJoinTable hashtable, HashJoinTuple tuple)
{
	HashJoinTuple next;

	Assert(hashtable->parallel_state);
	next = (HashJoinTuple) dsa_get_address(hashtable->area, tuple->next.shared);

	return next;
}

/*
 * 以原子方式将元组插入 DSA 内存中元组链的头部。
 */
static inline void
ExecParallelHashPushTuple(dsa_pointer_atomic *head,
						  HashJoinTuple tuple,
						  dsa_pointer tuple_shared)
{
	for (;;)
	{
		tuple->next.shared = dsa_pointer_atomic_read(head);
		if (dsa_pointer_atomic_compare_exchange(head,
												&tuple->next.shared,
												tuple_shared))
			break;
	}
}

/*
 * 准备处理给定批次。
 */
void
ExecParallelHashTableSetCurrentBatch(HashJoinTable hashtable, int batchno)
{
	Assert(hashtable->batches[batchno].shared->buckets != InvalidDsaPointer);

	hashtable->curbatch = batchno;
	hashtable->buckets.shared = (dsa_pointer_atomic *)
		dsa_get_address(hashtable->area,
						hashtable->batches[batchno].shared->buckets);
	hashtable->nbuckets = hashtable->parallel_state->nbuckets;
	hashtable->log2_nbuckets = pg_ceil_log2_32(hashtable->nbuckets);
	hashtable->current_chunk = NULL;
	hashtable->current_chunk_shared = InvalidDsaPointer;
	hashtable->batches[batchno].at_least_one_chunk = false;
}

/*
 * 从正在并行处理的 chunk 队列中取出下一个可用 chunk。如果已无剩余，
 * 则返回 NULL。否则返回指向该 chunk 的指针，并将 *shared 设置为该
 * chunk 的 DSA 指针。
 */
static HashMemoryChunk
ExecParallelHashPopChunkQueue(HashJoinTable hashtable, dsa_pointer *shared)
{
	ParallelHashJoinState *pstate = hashtable->parallel_state;
	HashMemoryChunk chunk;

	LWLockAcquire(&pstate->lock, LW_EXCLUSIVE);
	if (DsaPointerIsValid(pstate->chunk_work_queue))
	{
		*shared = pstate->chunk_work_queue;
		chunk = (HashMemoryChunk)
			dsa_get_address(hashtable->area, *shared);
		pstate->chunk_work_queue = chunk->next.shared;
	}
	else
		chunk = NULL;
	LWLockRelease(&pstate->lock);

	return chunk;
}

/*
 * 将此后端中为给定内表批次预分配的空间至少增加指定数量。这使我们能够
 * 跟踪某个给定批次在重新加载回内存时是否能装入内存。必要时还会增加
 * 批次数或桶数。
 *
 * 此函数通过模拟向工作进程分发 chunk 的方式，持续维护对批次重新加载回
 * 内存时将占用多少空间的估算。这并不完全精确，因为元组会被
 * ExecParallelHashTupleAlloc() 以不同方式打包到内存 chunk 中，但应该
 * 相当接近。由于所有工作进程在哈希期间会一起预分配，而如果批次足够多，
 * 工作进程往往会独自重新加载批次从而留下更少未填满的 chunk，因此估算
 * 往往会针对每个工作进程高估不到一个 chunk。这一影响以 nparticipants
 * 为上界。
 *
 * 如果批次数或桶数发生了变化，则返回 false，调用者应重新考虑给定元组
 * 现在属于哪个批次并再次调用。
 */
static bool
ExecParallelHashTuplePrealloc(HashJoinTable hashtable, int batchno, size_t size)
{
	ParallelHashJoinState *pstate = hashtable->parallel_state;
	ParallelHashJoinBatchAccessor *batch = &hashtable->batches[batchno];
	size_t		want = Max(size, HASH_CHUNK_SIZE - HASH_CHUNK_HEADER_SIZE);

	Assert(batchno > 0);
	Assert(batchno < hashtable->nbatch);
	Assert(size == MAXALIGN(size));

	LWLockAcquire(&pstate->lock, LW_EXCLUSIVE);

	/* 是否有另一个参与者命令我们协助增长？ */
	if (pstate->growth == PHJ_GROWTH_NEED_MORE_BATCHES ||
		pstate->growth == PHJ_GROWTH_NEED_MORE_BUCKETS)
	{
		ParallelHashGrowth growth = pstate->growth;

		LWLockRelease(&pstate->lock);
		if (growth == PHJ_GROWTH_NEED_MORE_BATCHES)
			ExecParallelHashIncreaseNumBatches(hashtable);
		else if (growth == PHJ_GROWTH_NEED_MORE_BUCKETS)
			ExecParallelHashIncreaseNumBuckets(hashtable);

		return false;
	}

	if (pstate->growth != PHJ_GROWTH_DISABLED &&
		batch->at_least_one_chunk &&
		(batch->shared->estimated_size + want + HASH_CHUNK_HEADER_SIZE
		 > pstate->space_allowed))
	{
		/*
		 * 我们已确定，如果将此批次加载到内存中，它将超出空间预算。命令所有
		 * 参与者协助重新分区。
		 */
		batch->shared->space_exhausted = true;
		pstate->growth = PHJ_GROWTH_NEED_MORE_BATCHES;
		LWLockRelease(&pstate->lock);

		return false;
	}

	batch->at_least_one_chunk = true;
	batch->shared->estimated_size += want + HASH_CHUNK_HEADER_SIZE;
	batch->preallocated = want;
	LWLockRelease(&pstate->lock);

	return true;
}

/*
 * 计算 Hash 及类似计划类型可使用的内存上限。该值等于 work_mem 乘以
 * hash_mem_multiplier，单位为字节。
 *
 * 导出以供规划器及其他类似哈希的执行器节点使用。放在这里相当随意，
 * 但没有更好的位置。
 */
size_t
get_hash_memory_limit(void)
{
	double		mem_limit;

	/* 使用 double 算术执行初始计算 */
	mem_limit = (double) work_mem * hash_mem_multiplier * 1024.0;

	/* 裁剪以防无法装入 size_t */
	mem_limit = Min(mem_limit, (double) SIZE_MAX);

	return (size_t) mem_limit;
}
