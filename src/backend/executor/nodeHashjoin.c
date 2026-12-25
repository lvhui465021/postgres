/*-------------------------------------------------------------------------
 *
 * nodeHashjoin.c
 * 	  处理哈希连接节点的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeHashjoin.c
 *
 * HASH JOIN
 *
 * This is based on the "hybrid hash join" algorithm described shortly in the
 * following page
 *
 *   https://en.wikipedia.org/wiki/Hash_join#Hybrid_hash_join
 *
 * and in detail in the referenced paper:
 *
 *   "An Adaptive Hash Join Algorithm for Multiuser Environments"
 *   Hansjörg Zeller; Jim Gray (1990). Proceedings of the 16th VLDB conference.
 *   Brisbane: 186–197.
 *
 * If the inner side tuples of a hash join do not fit in memory, the hash join
 * can be executed in multiple batches.
 *
 * If the statistics on the inner side relation are accurate, planner chooses a
 * multi-batch strategy and estimates the number of batches.
 *
 * The query executor measures the real size of the hashtable and increases the
 * number of batches if the hashtable grows too large.
 *
 * The number of batches is always a power of two, so an increase in the number
 * of batches doubles it.
 *
 * Serial hash join measures batch size lazily -- waiting until it is loading a
 * batch to determine if it will fit in memory. While inserting tuples into the
 * hashtable, serial hash join will, if that tuple were to exceed work_mem,
 * dump out the hashtable and reassign them either to other batch files or the
 * current batch resident in the hashtable.
 *
 * Parallel hash join, on the other hand, completes all changes to the number
 * of batches during the build phase. If it increases the number of batches, it
 * dumps out all the tuples from all batches and reassigns them to entirely new
 * batch files. Then it checks every batch to ensure it will fit in the space
 * budget for the query.
 *
 * In both parallel and serial hash join, the executor currently makes a best
 * effort. If a particular batch will not fit in memory, it tries doubling the
 * number of batches. If after a batch increase, there is a batch which
 * retained all or none of its tuples, the executor disables growth in the
 * number of batches globally. After growth is disabled, all batches that would
 * have previously triggered an increase in the number of batches instead
 * exceed the space allowed.
 *
 * PARALLELISM
 *
 * Hash joins can participate in parallel query execution in several ways.  A
 * parallel-oblivious hash join is one where the node is unaware that it is
 * part of a parallel plan.  In this case, a copy of the inner plan is used to
 * build a copy of the hash table in every backend, and the outer plan could
 * either be built from a partial or complete path, so that the results of the
 * hash join are correspondingly either partial or complete.  A parallel-aware
 * hash join is one that behaves differently, coordinating work between
 * backends, and appears as Parallel Hash Join in EXPLAIN output.  A Parallel
 * Hash Join always appears with a Parallel Hash node.
 *
 * Parallel-aware hash joins use the same per-backend state machine to track
 * progress through the hash join algorithm as parallel-oblivious hash joins.
 * In a parallel-aware hash join, there is also a shared state machine that
 * co-operating backends use to synchronize their local state machines and
 * program counters.  The shared state machine is managed with a Barrier IPC
 * primitive.  When all attached participants arrive at a barrier, the phase
 * advances and all waiting participants are released.
 *
 * When a participant begins working on a parallel hash join, it must first
 * figure out how much progress has already been made, because participants
 * don't wait for each other to begin.  For this reason there are switch
 * statements at key points in the code where we have to synchronize our local
 * state machine with the phase, and then jump to the correct part of the
 * algorithm so that we can get started.
 *
 * One barrier called build_barrier is used to coordinate the hashing phases.
 * The phase is represented by an integer which begins at zero and increments
 * one by one, but in the code it is referred to by symbolic names as follows.
 * An asterisk indicates a phase that is performed by a single arbitrarily
 * chosen process.
 *
 *   PHJ_BUILD_ELECT                 -- initial state
 *   PHJ_BUILD_ALLOCATE*             -- one sets up the batches and table 0
 *   PHJ_BUILD_HASH_INNER            -- all hash the inner rel
 *   PHJ_BUILD_HASH_OUTER            -- (multi-batch only) all hash the outer
 *   PHJ_BUILD_RUN                   -- building done, probing can begin
 *   PHJ_BUILD_FREE*                 -- all work complete, one frees batches
 *
 * While in the phase PHJ_BUILD_HASH_INNER a separate pair of barriers may
 * be used repeatedly as required to coordinate expansions in the number of
 * batches or buckets.  Their phases are as follows:
 *
 *   PHJ_GROW_BATCHES_ELECT          -- initial state
 *   PHJ_GROW_BATCHES_REALLOCATE*    -- one allocates new batches
 *   PHJ_GROW_BATCHES_REPARTITION    -- all repartition
 *   PHJ_GROW_BATCHES_DECIDE*        -- one detects skew and cleans up
 *   PHJ_GROW_BATCHES_FINISH         -- finished one growth cycle
 *
 *   PHJ_GROW_BUCKETS_ELECT          -- initial state
 *   PHJ_GROW_BUCKETS_REALLOCATE*    -- one allocates new buckets
 *   PHJ_GROW_BUCKETS_REINSERT       -- all insert tuples
 *
 * If the planner got the number of batches and buckets right, those won't be
 * necessary, but on the other hand we might finish up needing to expand the
 * buckets or batches multiple times while hashing the inner relation to stay
 * within our memory budget and load factor target.  For that reason it's a
 * separate pair of barriers using circular phases.
 *
 * The PHJ_BUILD_HASH_OUTER phase is required only for multi-batch joins,
 * because we need to divide the outer relation into batches up front in order
 * to be able to process batches entirely independently.  In contrast, the
 * parallel-oblivious algorithm simply throws tuples 'forward' to 'later'
 * batches whenever it encounters them while scanning and probing, which it
 * can do because it processes batches in serial order.
 *
 * Once PHJ_BUILD_RUN is reached, backends then split up and process
 * different batches, or gang up and work together on probing batches if there
 * aren't enough to go around.  For each batch there is a separate barrier
 * with the following phases:
 *
 *  PHJ_BATCH_ELECT          -- initial state
 *  PHJ_BATCH_ALLOCATE*      -- one allocates buckets
 *  PHJ_BATCH_LOAD           -- all load the hash table from disk
 *  PHJ_BATCH_PROBE          -- all probe
 *  PHJ_BATCH_SCAN*          -- one does right/right-anti/full unmatched scan
 *  PHJ_BATCH_FREE*          -- one frees memory
 *
 * Batch 0 is a special case, because it starts out in phase
 * PHJ_BATCH_PROBE; populating batch 0's hash table is done during
 * PHJ_BUILD_HASH_INNER so we can skip loading.
 *
 * Initially we try to plan for a single-batch hash join using the combined
 * hash_mem of all participants to create a large shared hash table.  If that
 * turns out either at planning or execution time to be impossible then we
 * fall back to regular hash_mem sized hash tables.
 *
 * To avoid deadlocks, we never wait for any barrier unless it is known that
 * all other backends attached to it are actively executing the node or have
 * finished.  Practically, that means that we never emit a tuple while attached
 * to a barrier, unless the barrier has reached a phase that means that no
 * process will wait on it again.  We emit tuples while attached to the build
 * barrier in phase PHJ_BUILD_RUN, and to a per-batch barrier in phase
 * PHJ_BATCH_PROBE.  These are advanced to PHJ_BUILD_FREE and PHJ_BATCH_SCAN
 * respectively without waiting, using BarrierArriveAndDetach() and
 * BarrierArriveAndDetachExceptLast() respectively.  The last to detach
 * receives a different return value so that it knows that it's safe to
 * clean up.  Any straggler process that attaches after that phase is reached
 * will see that it's too late to participate or access the relevant shared
 * memory objects.
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/htup_details.h"
#include "access/parallel.h"
#include "executor/executor.h"
#include "executor/hashjoin.h"
#include "executor/instrument.h"
#include "executor/nodeHash.h"
#include "executor/nodeHashjoin.h"
#include "miscadmin.h"
#include "utils/lsyscache.h"
#include "utils/sharedtuplestore.h"
#include "utils/tuplestore.h"
#include "utils/wait_event.h"


/*
 * ExecHashJoin 状态机的各个状态
 */
#define HJ_BUILD_HASHTABLE		1
#define HJ_NEED_NEW_OUTER		2
#define HJ_SCAN_BUCKET			3
#define HJ_FILL_OUTER_TUPLE		4
#define HJ_FILL_INNER_TUPLES	5
#define HJ_FILL_OUTER_NULL_TUPLES	6
#define HJ_FILL_INNER_NULL_TUPLES	7
#define HJ_NEED_NEW_BATCH		8

/* 如果正在对外表关系执行 NULL 填充，则返回 true */
#define HJ_FILL_OUTER(hjstate)	((hjstate)->hj_NullInnerTupleSlot != NULL)
/* 如果正在对内表关系执行 NULL 填充，则返回 true */
#define HJ_FILL_INNER(hjstate)	((hjstate)->hj_NullOuterTupleSlot != NULL)

static TupleTableSlot *ExecHashJoinOuterGetTuple(PlanState *outerNode,
												 HashJoinState *hjstate,
												 uint32 *hashvalue);
static TupleTableSlot *ExecParallelHashJoinOuterGetTuple(PlanState *outerNode,
														 HashJoinState *hjstate,
														 uint32 *hashvalue);
static TupleTableSlot *ExecHashJoinGetSavedTuple(HashJoinState *hjstate,
												 BufFile *file,
												 uint32 *hashvalue,
												 TupleTableSlot *tupleSlot);
static bool ExecHashJoinNewBatch(HashJoinState *hjstate);
static bool ExecParallelHashJoinNewBatch(HashJoinState *hjstate);
static void ExecParallelHashJoinPartitionOuter(HashJoinState *hjstate);


/* ----------------------------------------------------------------
 * 		ExecHashJoinImpl
 *
 * 		本函数实现混合哈希连接算法。它标记有 always-inline 属性，以便
 * 		ExecHashJoin() 和 ExecParallelHashJoin() 可以内联它。尊重该属性的
 * 		编译器应该会生成针对 parallel == true 和 parallel == false 特化、
 * 		并移除了不必要分支的版本。
 *
 * 		注意：在其上构建哈希表的关系是 "inner"（内表），
 * 			  另一个关系是 "outer"（外表）。
 * ----------------------------------------------------------------
 */
static pg_always_inline TupleTableSlot *
ExecHashJoinImpl(PlanState *pstate, bool parallel)
{
	HashJoinState *node = castNode(HashJoinState, pstate);
	PlanState  *outerNode;
	HashState  *hashNode;
	ExprState  *joinqual;
	ExprState  *otherqual;
	ExprContext *econtext;
	HashJoinTable hashtable;
	TupleTableSlot *outerTupleSlot;
	uint32		hashvalue;
	int			batchno;
	ParallelHashJoinState *parallel_state;

	/*
	 * 从 HashJoin 节点获取信息
	 */
	joinqual = node->js.joinqual;
	otherqual = node->js.ps.qual;
	hashNode = (HashState *) innerPlanState(node);
	outerNode = outerPlanState(node);
	hashtable = node->hj_HashTable;
	econtext = node->js.ps.ps_ExprContext;
	parallel_state = hashNode->parallel_state;

	/*
	 * 重置每元组内存上下文，以释放上一个元组周期中分配的任何表达式求值存储空间。
	 */
	ResetExprContext(econtext);

	/*
	 * 运行哈希连接状态机
	 */
	for (;;)
	{
		/*
		 * 在某些病态情况下（例如需要将当前批次的大部分数据移动到后续批次），
		 * 在返回元组之前可能会多次迭代该循环。因此每次循环都检查中断。
		 */
		CHECK_FOR_INTERRUPTS();

		switch (node->hj_JoinState)
		{
			case HJ_BUILD_HASHTABLE:

				/*
				 * 第一次进入：为内表关系构建哈希表。
				 */
				Assert(hashtable == NULL);

				/*
				 * 如果外表关系完全为空，并且这不是右连接/右反连接/全连接，我们就可以直接
				 * 退出而不构建哈希表。不过，对于内连接，仅当外表关系的启动代价低于构建
				 * 哈希表的预期代价时，做此检查才划算。否则最好先构建哈希表，看看内表关系
				 * 是否为空。（如果是左连接，我们应当始终做此检查，因为无论如何我们都无法
				 * 仅凭内表关系为空就跳过连接。）
				 *
				 * 如果正在重新扫描该连接，我们利用上一次扫描获得的信息：如果上一次扫描
				 * 发现外表关系非空，就不要费心尝试预取。这并非 100% 可靠，因为使用新参数
				 * 时外表关系可能产生不同结果，但这仍是一个不错的启发式策略。
				 *
				 * 执行此检查的唯一办法是尝试从外表计划节点获取一个元组。如果成功，我们
				 * 必须将其暂存起来，以便稍后由 ExecHashJoinOuterGetTuple 消费。
				 */
				if (HJ_FILL_INNER(node))
				{
					/* 没有机会跳过构建哈希表 */
					node->hj_FirstOuterTupleSlot = NULL;
				}
				else if (parallel)
				{
					/*
					 * 空外表优化未在共享哈希表上实现，因为没有任何单个参与者能够确定不存在
					 * 外表元组，而且目前尚不清楚为了达成共识而付出的同步开销是否值得。因此
					 * 我们必须构建哈希表。
					 */
					node->hj_FirstOuterTupleSlot = NULL;
				}
				else if (HJ_FILL_OUTER(node) ||
						 (outerNode->plan->startup_cost < hashNode->ps.plan->total_cost &&
						  !node->hj_OuterNotEmpty))
				{
					node->hj_FirstOuterTupleSlot = ExecProcNode(outerNode);
					if (TupIsNull(node->hj_FirstOuterTupleSlot))
					{
						node->hj_OuterNotEmpty = false;
						return NULL;
					}
					else
						node->hj_OuterNotEmpty = true;
				}
				else
					node->hj_FirstOuterTupleSlot = NULL;

				/*
				 * 创建哈希表。如果使用并行哈希，则最先到达这里的进程将创建哈希表，任何
				 * 后到的进程只会附加到它上面。
				 */
				hashtable = ExecHashTableCreate(hashNode);
				node->hj_HashTable = hashtable;

				/*
				 * 执行 Hash 节点以构建哈希表。如果使用并行哈希，除非我们来得太晚，否则
				 * 我们将尝试协助执行哈希构建。
				 */
				hashNode->hashtable = hashtable;
				(void) MultiExecProcNode((PlanState *) hashNode);

				/*
				 * 如果内表关系完全为空，且我们不是在执行左外连接，我们就可以直接退出而
				 * 不扫描外表关系。（如果内表关系仅包含我们需要发出的空键元组，我们会继续
				 * 执行并扫描外表关系。原则上我们可以先发出这些元组然后退出，但那会使状态
				 * 机逻辑复杂化。这种情况似乎很少见，不值得优化。）
				 */
				if (hashtable->totalTuples == 0 &&
					hashNode->null_tuple_store == NULL &&
					!HJ_FILL_OUTER(node))
				{
					if (parallel)
					{
						/*
						 * 在继续之前将构建屏障推进到 PHJ_BUILD_RUN，以便我们能够协商资源清理。
						 */
						Barrier    *build_barrier = &parallel_state->build_barrier;

						while (BarrierPhase(build_barrier) < PHJ_BUILD_RUN)
							BarrierArriveAndWait(build_barrier, 0);
					}
					return NULL;
				}

				/*
				 * 需要记住自开始扫描外表关系以来 nbatch 是否有所增加
				 */
				hashtable->nbatch_outstart = hashtable->nbatch;

				/*
				 * 为扫描重置 OuterNotEmpty。（即使我们上面预取了一个元组也没关系，因为
				 * ExecHashJoinOuterGetTuple 会立即再次将其置位。）
				 */
				node->hj_OuterNotEmpty = false;

				if (parallel)
				{
					Barrier    *build_barrier;

					build_barrier = &parallel_state->build_barrier;
					Assert(BarrierPhase(build_barrier) == PHJ_BUILD_HASH_OUTER ||
						   BarrierPhase(build_barrier) == PHJ_BUILD_RUN ||
						   BarrierPhase(build_barrier) == PHJ_BUILD_FREE);
					if (BarrierPhase(build_barrier) == PHJ_BUILD_HASH_OUTER)
					{
						/*
						 * 如果是多批次，我们需要预先对外表关系进行哈希分批。
						 */
						if (hashtable->nbatch > 1)
							ExecParallelHashJoinPartitionOuter(node);
						BarrierArriveAndWait(build_barrier,
											 WAIT_EVENT_HASH_BUILD_HASH_OUTER);
						Assert(BarrierPhase(build_barrier) == PHJ_BUILD_RUN);
					}

					/*
					 * 现在每个后端进程都应当选择一个批次来处理。不过，如果我们已经收集了一些
					 * 空键元组，则先将它们吐出。（当我们到达太晚导致没有更多可用批次时，这
					 * 至关重要；否则我们就根本无法吐出这些元组。）
					 */
					hashtable->curbatch = -1;

					if (node->hj_NullOuterTupleStore)
						node->hj_JoinState = HJ_FILL_OUTER_NULL_TUPLES;
					else if (hashNode->null_tuple_store)
						node->hj_JoinState = HJ_FILL_INNER_NULL_TUPLES;
					else
						node->hj_JoinState = HJ_NEED_NEW_BATCH;

					continue;
				}
				else
					node->hj_JoinState = HJ_NEED_NEW_OUTER;

				pg_fallthrough;

			case HJ_NEED_NEW_OUTER:

				/*
				 * 我们没有外表元组，尝试获取下一个
				 */
				if (parallel)
					outerTupleSlot =
						ExecParallelHashJoinOuterGetTuple(outerNode, node,
														  &hashvalue);
				else
					outerTupleSlot =
						ExecHashJoinOuterGetTuple(outerNode, node, &hashvalue);

				if (TupIsNull(outerTupleSlot))
				{
					/* 批次结束，或者可能是整个连接结束 */
					if (HJ_FILL_INNER(node))
					{
						/* 设置为扫描未匹配的内表元组 */
						if (parallel)
						{
							/*
							 * 在并行连接中，目前每个批次的未匹配元组只允许一个进程来处理。不过，
							 * 每个进程都必须处理它自己发现的任何空键元组。
							 */
							if (ExecParallelPrepHashTableForUnmatched(node))
								node->hj_JoinState = HJ_FILL_INNER_TUPLES;
							else if (node->hj_NullOuterTupleStore)
								node->hj_JoinState = HJ_FILL_OUTER_NULL_TUPLES;
							else if (hashNode->null_tuple_store)
								node->hj_JoinState = HJ_FILL_INNER_NULL_TUPLES;
							else
								node->hj_JoinState = HJ_NEED_NEW_BATCH;
						}
						else
						{
							ExecPrepHashTableForUnmatched(node);
							node->hj_JoinState = HJ_FILL_INNER_TUPLES;
						}
					}
					else
					{
						/* 可能有需要填充的外表空键元组 */
						Assert(hashNode->null_tuple_store == NULL);
						if (node->hj_NullOuterTupleStore)
							node->hj_JoinState = HJ_FILL_OUTER_NULL_TUPLES;
						else
							node->hj_JoinState = HJ_NEED_NEW_BATCH;
					}
					continue;
				}

				econtext->ecxt_outertuple = outerTupleSlot;
				node->hj_MatchedOuter = false;

				/*
				 * 在主哈希表或倾斜哈希表（skew hash table）中查找此元组对应的桶。
				 */
				node->hj_CurHashValue = hashvalue;
				ExecHashGetBucketAndBatch(hashtable, hashvalue,
										  &node->hj_CurBucketNo, &batchno);
				node->hj_CurSkewBucketNo = ExecHashGetSkewBucket(hashtable,
																 hashvalue);
				node->hj_CurTuple = NULL;

				/*
				 * 此元组可能不属于当前批次（其中"当前批次"包括倾斜桶，如果有的话）。
				 */
				if (batchno != hashtable->curbatch &&
					node->hj_CurSkewBucketNo == INVALID_SKEW_BUCKET_NO)
				{
					bool		shouldFree;
					MinimalTuple mintuple = ExecFetchSlotMinimalTuple(outerTupleSlot,
																	  &shouldFree);

					/*
					 * 需要将该外表元组推迟到后续批次。将其保存到对应的外表批次文件中。
					 */
					Assert(parallel_state == NULL);
					Assert(batchno > hashtable->curbatch);
					ExecHashJoinSaveTuple(mintuple, hashvalue,
										  &hashtable->outerBatchFile[batchno],
										  hashtable);

					if (shouldFree)
						heap_free_minimal_tuple(mintuple);

					/* 继续循环，保持在 HJ_NEED_NEW_OUTER 状态 */
					continue;
				}

				/* 好了，开始扫描该桶以寻找匹配项 */
				node->hj_JoinState = HJ_SCAN_BUCKET;

				pg_fallthrough;

			case HJ_SCAN_BUCKET:

				/*
				 * 扫描所选哈希桶以查找与当前外表元组匹配的项
				 */
				if (parallel)
				{
					if (!ExecParallelScanHashBucket(node, econtext))
					{
						/* 没有更多匹配项；检查是否可能执行外连接填充 */
						node->hj_JoinState = HJ_FILL_OUTER_TUPLE;
						continue;
					}
				}
				else
				{
					if (!ExecScanHashBucket(node, econtext))
					{
						/* 没有更多匹配项；检查是否可能执行外连接填充 */
						node->hj_JoinState = HJ_FILL_OUTER_TUPLE;
						continue;
					}
				}

				/*
				 * 在右半连接中，对于每个内表元组我们只需要第一个匹配项。
				 */
				if (node->js.jointype == JOIN_RIGHT_SEMI &&
					HeapTupleHeaderHasMatch(HJTUPLE_MINTUPLE(node->hj_CurTuple)))
					continue;

				/*
				 * 我们找到了匹配项，但仍需测试非哈希过滤条件。ExecScanHashBucket 已经
				 * 设置好了调用 ExecQual 所需的全部状态。
				 *
				 * 如果通过了过滤条件，则保存状态以备下次调用，并让 ExecProject 生成投影，
				 * 将其存入元组表并返回该槽。
				 *
				 * 只有 joinqual 决定元组的匹配状态，但必须通过所有过滤条件才能实际返回
				 * 该元组。
				 */
				if (joinqual == NULL || ExecQual(joinqual, econtext))
				{
					node->hj_MatchedOuter = true;

					/*
					 * 实际上仅当 HJ_FILL_INNER(node) 为真或处于右半连接时才需要这样做，但我们
					 * 为避免分支开销而总是设置它。
					 */
					if (!HeapTupleHeaderHasMatch(HJTUPLE_MINTUPLE(node->hj_CurTuple)))
						HeapTupleHeaderSetMatch(HJTUPLE_MINTUPLE(node->hj_CurTuple));

					/* 在反连接中，我们从不返回已匹配的元组 */
					if (node->js.jointype == JOIN_ANTI)
					{
						node->hj_JoinState = HJ_NEED_NEW_OUTER;
						continue;
					}

					/*
					 * 如果只需考虑第一个匹配的内表元组，那么在处理完当前元组后就推进到下一个
					 * 外表元组。
					 */
					if (node->js.single_match)
						node->hj_JoinState = HJ_NEED_NEW_OUTER;

					/*
					 * 在右反连接中，我们从不返回已匹配的元组。如果它不是 inner_unique 连接，
					 * 我们需要停留在当前外表元组上，继续扫描内表一侧以查找匹配项。
					 */
					if (node->js.jointype == JOIN_RIGHT_ANTI)
						continue;

					if (otherqual == NULL || ExecQual(otherqual, econtext))
						return ExecProject(node->js.ps.ps_ProjInfo);
					else
						InstrCountFiltered2(node, 1);
				}
				else
					InstrCountFiltered1(node, 1);
				break;

			case HJ_FILL_OUTER_TUPLE:

				/*
				 * 当前外表元组已无更多匹配项，因此检查是否要发出虚拟的外连接元组。无论
				 * 是否发出，下一个状态都是 NEED_NEW_OUTER。
				 */
				node->hj_JoinState = HJ_NEED_NEW_OUTER;

				if (!node->hj_MatchedOuter &&
					HJ_FILL_OUTER(node))
				{
					/*
					 * 生成一个内表元组为 NULL 的虚拟连接元组，如果它通过了非连接过滤条件，
					 * 则返回它。
					 */
					econtext->ecxt_innertuple = node->hj_NullInnerTupleSlot;

					if (otherqual == NULL || ExecQual(otherqual, econtext))
						return ExecProject(node->js.ps.ps_ProjInfo);
					else
						InstrCountFiltered2(node, 1);
				}
				break;

			case HJ_FILL_INNER_TUPLES:

				/*
				 * 我们已经完成了一个批次，但由于正在执行右连接/右反连接/全连接，因此在
				 * 继续下一批次之前，必须先发出哈希表中所有未匹配的内表元组。
				 */
				if (!(parallel ? ExecParallelScanHashTableForUnmatched(node, econtext)
					  : ExecScanHashTableForUnmatched(node, econtext)))
				{
					/* 没有更多未匹配元组了，但也许有空键元组 */
					if (node->hj_NullOuterTupleStore)
						node->hj_JoinState = HJ_FILL_OUTER_NULL_TUPLES;
					else if (hashNode->null_tuple_store)
						node->hj_JoinState = HJ_FILL_INNER_NULL_TUPLES;
					else
						node->hj_JoinState = HJ_NEED_NEW_BATCH;
					continue;
				}

				/*
				 * 生成一个外表元组为 NULL 的虚拟连接元组，如果它通过了非连接过滤条件，
				 * 则返回它。
				 */
				econtext->ecxt_outertuple = node->hj_NullOuterTupleSlot;

				if (otherqual == NULL || ExecQual(otherqual, econtext))
					return ExecProject(node->js.ps.ps_ProjInfo);
				else
					InstrCountFiltered2(node, 1);
				break;

			case HJ_FILL_OUTER_NULL_TUPLES:

				/*
				 * 我们已经完成了一个批次，但由于正在执行左连接/全连接，因此在继续下一
				 * 批次之前，必须先发出所有具有空连接键的外表元组。
				 *
				 * （我们本可以将此推迟到连接结束，但似乎没什么好处。）
				 *
				 * 我们必须使用 tuplestore_gettupleslot_force，因为 hj_OuterTupleSlot
				 * 可能无法存储 MinimalTuple。
				 */
				while (tuplestore_gettupleslot_force(node->hj_NullOuterTupleStore,
													 true, false,
													 node->hj_OuterTupleSlot))
				{
					/*
					 * 生成一个内表元组为 NULL 的虚拟连接元组，如果它通过了非连接过滤条件，
					 * 则返回它。
					 */
					econtext->ecxt_outertuple = node->hj_OuterTupleSlot;
					econtext->ecxt_innertuple = node->hj_NullInnerTupleSlot;

					if (otherqual == NULL || ExecQual(otherqual, econtext))
						return ExecProject(node->js.ps.ps_ProjInfo);
					else
						InstrCountFiltered2(node, 1);

					ResetExprContext(econtext);

					/* 允许此循环可被取消 */
					CHECK_FOR_INTERRUPTS();
				}

				/* 我们不再需要该 tuplestore，因此将其丢弃。 */
				tuplestore_end(node->hj_NullOuterTupleStore);
				node->hj_NullOuterTupleStore = NULL;

				/* 如果是全连接，也填充内表元组，否则继续推进。 */
				if (hashNode->null_tuple_store)
					node->hj_JoinState = HJ_FILL_INNER_NULL_TUPLES;
				else
					node->hj_JoinState = HJ_NEED_NEW_BATCH;
				break;

			case HJ_FILL_INNER_NULL_TUPLES:

				/*
				 * 我们已经完成了一个批次，但由于正在执行右连接/右反连接/全连接，因此在
				 * 继续下一批次之前，必须先发出所有具有空连接键的内表元组。
				 *
				 * （我们本可以将此推迟到连接结束，但似乎没什么好处。）
				 */
				while (tuplestore_gettupleslot(hashNode->null_tuple_store,
											   true, false,
											   node->hj_HashTupleSlot))
				{
					/*
					 * 生成一个外表元组为 NULL 的虚拟连接元组，如果它通过了非连接过滤条件，
					 * 则返回它。
					 */
					econtext->ecxt_outertuple = node->hj_NullOuterTupleSlot;
					econtext->ecxt_innertuple = node->hj_HashTupleSlot;

					if (otherqual == NULL || ExecQual(otherqual, econtext))
						return ExecProject(node->js.ps.ps_ProjInfo);
					else
						InstrCountFiltered2(node, 1);

					ResetExprContext(econtext);

					/* 允许此循环可被取消 */
					CHECK_FOR_INTERRUPTS();
				}

				/*
				 * 理想情况下我们现在就丢弃该 tuplestore，但不能这样做，因为重新扫描时
				 * 可能会需要它。
				 */

				/* 现在可以推进到下一批次。 */
				node->hj_JoinState = HJ_NEED_NEW_BATCH;
				break;

			case HJ_NEED_NEW_BATCH:

				/*
				 * 尝试推进到下一批次。如果没有更多批次，则完成。
				 */
				if (parallel)
				{
					if (!ExecParallelHashJoinNewBatch(node))
						return NULL;	/* 并行感知连接结束 */
				}
				else
				{
					if (!ExecHashJoinNewBatch(node))
						return NULL;	/* 非并行感知连接结束 */
				}
				node->hj_JoinState = HJ_NEED_NEW_OUTER;
				break;

			default:
				elog(ERROR, "unrecognized hashjoin state: %d",
					 (int) node->hj_JoinState);
		}
	}
}

/* ----------------------------------------------------------------
 * 		ExecHashJoin
 *
 * 		非并行感知版本。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *			/* 返回：元组或 NULL */
ExecHashJoin(PlanState *pstate)
{
	/*
	 * 在足够智能的编译器上，此调用应被内联，且并行感知分支会被移除。
	 */
	return ExecHashJoinImpl(pstate, false);
}

/* ----------------------------------------------------------------
 * 		ExecParallelHashJoin
 *
 * 		并行感知版本。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *			/* 返回：元组或 NULL */
ExecParallelHashJoin(PlanState *pstate)
{
	/*
	 * 在足够智能的编译器上，此调用应被内联，且非并行感知分支会被移除。
	 */
	return ExecHashJoinImpl(pstate, true);
}

/* ----------------------------------------------------------------
 * 		ExecInitHashJoin
 *
 * 		HashJoin 节点的初始化例程。
 * ----------------------------------------------------------------
 */
HashJoinState *
ExecInitHashJoin(HashJoin *node, EState *estate, int eflags)
{
	HashJoinState *hjstate;
	Plan	   *outerNode;
	Hash	   *hashNode;
	TupleDesc	outerDesc,
				innerDesc;
	const TupleTableSlotOps *ops;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 创建状态结构
	 */
	hjstate = makeNode(HashJoinState);
	hjstate->js.ps.plan = (Plan *) node;
	hjstate->js.ps.state = estate;

	/*
	 * 参见 ExecHashJoinInitializeDSM() 和 ExecHashJoinInitializeWorker()，
	 * 如果我们成功启动了并行查询，该函数可能会在那里被替换为并行版本。
	 */
	hjstate->js.ps.ExecProcNode = ExecHashJoin;
	hjstate->js.jointype = node->join.jointype;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &hjstate->js.ps);

	/*
	 * 初始化子节点
	 *
	 * 注意：我们本可以抑制内表输入的 REWIND 标志，这相当于赌哈希表将是单批次。
	 * 目前不清楚这是否会带来收益。
	 */
	outerNode = outerPlan(node);
	hashNode = (Hash *) innerPlan(node);

	outerPlanState(hjstate) = ExecInitNode(outerNode, estate, eflags);
	outerDesc = ExecGetResultType(outerPlanState(hjstate));
	innerPlanState(hjstate) = ExecInitNode((Plan *) hashNode, estate, eflags);
	innerDesc = ExecGetResultType(innerPlanState(hjstate));

	/*
	 * 初始化结果槽、类型和投影。
	 */
	ExecInitResultTupleSlotTL(&hjstate->js.ps, &TTSOpsVirtual);
	ExecAssignProjectionInfo(&hjstate->js.ps, NULL);

	/*
	 * 元组表初始化
	 */
	ops = ExecGetResultSlotOps(outerPlanState(hjstate), NULL);
	hjstate->hj_OuterTupleSlot = ExecInitExtraTupleSlot(estate, outerDesc,
														ops);

	/*
	 * 检测是否只需考虑第一个匹配的内表元组
	 */
	hjstate->js.single_match = (node->join.inner_unique ||
								node->join.jointype == JOIN_SEMI);

	/* 如果需要，为外连接设置空元组 */
	switch (node->join.jointype)
	{
		case JOIN_INNER:
		case JOIN_SEMI:
		case JOIN_RIGHT_SEMI:
			break;
		case JOIN_LEFT:
		case JOIN_ANTI:
			hjstate->hj_NullInnerTupleSlot =
				ExecInitNullTupleSlot(estate, innerDesc, &TTSOpsVirtual);
			break;
		case JOIN_RIGHT:
		case JOIN_RIGHT_ANTI:
			hjstate->hj_NullOuterTupleSlot =
				ExecInitNullTupleSlot(estate, outerDesc, &TTSOpsVirtual);
			break;
		case JOIN_FULL:
			hjstate->hj_NullOuterTupleSlot =
				ExecInitNullTupleSlot(estate, outerDesc, &TTSOpsVirtual);
			hjstate->hj_NullInnerTupleSlot =
				ExecInitNullTupleSlot(estate, innerDesc, &TTSOpsVirtual);
			break;
		default:
			elog(ERROR, "unrecognized join type: %d",
				 (int) node->join.jointype);
	}

	/*
	 * 现在来点黑魔法。我们的临时元组槽实际上就是 Hash 节点（即我们的内表计划）
	 * 的结果元组槽。我们之所以能这样做，是因为 Hash 节点不通过 ExecProcNode()
	 * 返回元组——相反，哈希连接节点使用 ExecScanHashBucket() 来访问哈希表的内容。
	 * -cim 6/9/91
	 */
	{
		HashState  *hashstate = (HashState *) innerPlanState(hjstate);
		Hash	   *hash = (Hash *) hashstate->ps.plan;
		TupleTableSlot *slot = hashstate->ps.ps_ResultTupleSlot;
		Oid		   *outer_hashfuncid;
		Oid		   *inner_hashfuncid;
		bool	   *hash_strict;
		ListCell   *lc;
		int			nkeys;


		hjstate->hj_HashTupleSlot = slot;

		/*
		 * 构建 ExprState 以获取连接两侧的哈希值。注意：必须在 ExecHashTableCreate()
		 * 之前构建 ExprState，以便将哈希表达式中存在的任何 SubPlan 正确归属到对应
		 * 的 PlanState。
		 */
		nkeys = list_length(node->hashoperators);

		outer_hashfuncid = palloc_array(Oid, nkeys);
		inner_hashfuncid = palloc_array(Oid, nkeys);
		hash_strict = palloc_array(bool, nkeys);

		/*
		 * 为给定的连接操作符确定连接每一侧的哈希函数，并检测该连接操作符是否是
		 * 严格的。
		 */
		foreach(lc, node->hashoperators)
		{
			Oid			hashop = lfirst_oid(lc);
			int			i = foreach_current_index(lc);

			if (!get_op_hash_functions(hashop,
									   &outer_hashfuncid[i],
									   &inner_hashfuncid[i]))
				elog(ERROR,
					 "could not find hash function for hash operator %u",
					 hashop);
			hash_strict[i] = op_strict(hashop);
		}

		/*
		 * 构建一个 ExprState，用于为连接外表一侧的表达式生成哈希值。
		 */
		hjstate->hj_OuterHash =
			ExecBuildHash32Expr(hjstate->js.ps.ps_ResultTupleDesc,
								hjstate->js.ps.resultops,
								outer_hashfuncid,
								node->hashcollations,
								node->hashkeys,
								hash_strict,
								&hjstate->js.ps,
								0);

		/* 同上，但针对连接的内表一侧 */
		hashstate->hash_expr =
			ExecBuildHash32Expr(hashstate->ps.ps_ResultTupleDesc,
								hashstate->ps.resultops,
								inner_hashfuncid,
								node->hashcollations,
								hash->hashkeys,
								hash_strict,
								&hashstate->ps,
								0);

		/* 记住是否需要保存连接键为空的元组 */
		hjstate->hj_KeepNullTuples = HJ_FILL_OUTER(hjstate);
		hashstate->keep_null_tuples = HJ_FILL_INNER(hjstate);

		/*
		 * 趁着我们还有第一个键的哈希函数 Oid 的记录，设置倾斜表哈希函数。
		 */
		if (OidIsValid(hash->skewTable))
		{
			hashstate->skew_hashfunction = palloc0_object(FmgrInfo);
			hashstate->skew_collation = linitial_oid(node->hashcollations);
			fmgr_info(outer_hashfuncid[0], hashstate->skew_hashfunction);
		}

		/* 无需保留这些 */
		pfree(outer_hashfuncid);
		pfree(inner_hashfuncid);
		pfree(hash_strict);
	}

	/*
	 * 初始化子表达式
	 */
	hjstate->js.ps.qual =
		ExecInitQual(node->join.plan.qual, (PlanState *) hjstate);
	hjstate->js.joinqual =
		ExecInitQual(node->join.joinqual, (PlanState *) hjstate);
	hjstate->hashclauses =
		ExecInitQual(node->hashclauses, (PlanState *) hjstate);

	/*
	 * 初始化哈希特有信息
	 */
	hjstate->hj_HashTable = NULL;
	hjstate->hj_NullOuterTupleStore = NULL;
	hjstate->hj_FirstOuterTupleSlot = NULL;

	hjstate->hj_CurHashValue = 0;
	hjstate->hj_CurBucketNo = 0;
	hjstate->hj_CurSkewBucketNo = INVALID_SKEW_BUCKET_NO;
	hjstate->hj_CurTuple = NULL;

	hjstate->hj_JoinState = HJ_BUILD_HASHTABLE;
	hjstate->hj_MatchedOuter = false;
	hjstate->hj_OuterNotEmpty = false;

	return hjstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndHashJoin
 *
 * 		HashJoin 节点的清理例程
 * ----------------------------------------------------------------
 */
void
ExecEndHashJoin(HashJoinState *node)
{
	HashState  *hashNode = castNode(HashState, innerPlanState(node));

	/*
	 * 如果我们创建了 tuplestore，则将其释放（必须在 ExecHashTableDestroy 删除
	 * hashCxt 之前执行）
	 */
	if (node->hj_NullOuterTupleStore)
	{
		tuplestore_end(node->hj_NullOuterTupleStore);
		node->hj_NullOuterTupleStore = NULL;
	}
	if (hashNode->null_tuple_store)
	{
		tuplestore_end(hashNode->null_tuple_store);
		hashNode->null_tuple_store = NULL;
	}

	/*
	 * 释放哈希表
	 */
	if (node->hj_HashTable)
	{
		ExecHashTableDestroy(node->hj_HashTable);
		node->hj_HashTable = NULL;
	}

	/*
	 * 清理子树
	 */
	ExecEndNode(outerPlanState(node));
	ExecEndNode(innerPlanState(node));
}

/*
 * ExecHashJoinOuterGetTuple
 *
 * 		获取非并行感知哈希连接的下一个外表元组：第一遍通过执行外表计划节点
 * 		获取，后续批次则从哈希连接批次的临时文件中读取。
 *
 * 如果没有更多外表元组（在当前批次内），则返回空槽。
 *
 * 成功时，元组的哈希值存储在 *hashvalue 中——它要么是最初计算的，要么是
 * 从临时文件中重新读取的。
 */
static TupleTableSlot *
ExecHashJoinOuterGetTuple(PlanState *outerNode,
						  HashJoinState *hjstate,
						  uint32 *hashvalue)
{
	HashJoinTable hashtable = hjstate->hj_HashTable;
	int			curbatch = hashtable->curbatch;
	TupleTableSlot *slot;

	if (curbatch == 0)			/* 如果是第一遍 */
	{
		/*
		 * 检查第一个外表元组是否已经被 ExecHashJoin() 获取且尚未使用。
		 */
		slot = hjstate->hj_FirstOuterTupleSlot;
		if (!TupIsNull(slot))
			hjstate->hj_FirstOuterTupleSlot = NULL;
		else
			slot = ExecProcNode(outerNode);

		while (!TupIsNull(slot))
		{
			bool		isnull;

			/*
			 * 我们必须计算该元组的哈希值。
			 */
			ExprContext *econtext = hjstate->js.ps.ps_ExprContext;

			econtext->ecxt_outertuple = slot;

			ResetExprContext(econtext);

			*hashvalue = DatumGetUInt32(ExecEvalExprSwitchContext(hjstate->hj_OuterHash,
																  econtext,
																  &isnull));

			if (!isnull)
			{
				/* 具有非空连接键的正常情况 */
				/* 记住外表关系非空，以备可能的重新扫描 */
				hjstate->hj_OuterNotEmpty = true;

				return slot;
			}
			else if (hjstate->hj_KeepNullTuples)
			{
				/* 连接键为空，但我们必须保存元组以便稍后发出 */
				if (hjstate->hj_NullOuterTupleStore == NULL)
					hjstate->hj_NullOuterTupleStore = ExecHashBuildNullTupleStore(hashtable);
				tuplestore_puttupleslot(hjstate->hj_NullOuterTupleStore, slot);
			}

			/*
			 * 由于存在 NULL，该元组不可能匹配，因此丢弃它并继续处理下一个。
			 */
			slot = ExecProcNode(outerNode);
		}
	}
	else if (curbatch < hashtable->nbatch)
	{
		BufFile    *file = hashtable->outerBatchFile[curbatch];

		/*
		 * 在外连接情况下，即使批次文件为空，我们也可能到达这里。
		 */
		if (file == NULL)
			return NULL;

		slot = ExecHashJoinGetSavedTuple(hjstate,
										 file,
										 hashvalue,
										 hjstate->hj_OuterTupleSlot);
		if (!TupIsNull(slot))
			return slot;
	}

	/* 本批次结束 */
	return NULL;
}

/*
 * 并行场景下的 ExecHashJoinOuterGetTuple 变体。
 */
static TupleTableSlot *
ExecParallelHashJoinOuterGetTuple(PlanState *outerNode,
								  HashJoinState *hjstate,
								  uint32 *hashvalue)
{
	HashJoinTable hashtable = hjstate->hj_HashTable;
	int			curbatch = hashtable->curbatch;
	TupleTableSlot *slot;

	/*
	 * 在并行哈希情况下，我们仅对单批次哈希连接直接运行外表计划。否则，即使是
	 * 批次 0，我们也必须使用批次文件。
	 */
	if (curbatch == 0 && hashtable->nbatch == 1)
	{
		slot = ExecProcNode(outerNode);

		while (!TupIsNull(slot))
		{
			bool		isnull;

			ExprContext *econtext = hjstate->js.ps.ps_ExprContext;

			econtext->ecxt_outertuple = slot;

			ResetExprContext(econtext);

			*hashvalue = DatumGetUInt32(ExecEvalExprSwitchContext(hjstate->hj_OuterHash,
																  econtext,
																  &isnull));

			if (!isnull)
			{
				/* 具有非空连接键的正常情况 */
				return slot;
			}
			else if (hjstate->hj_KeepNullTuples)
			{
				/* 连接键为空，但我们必须保存元组以便稍后发出 */
				if (hjstate->hj_NullOuterTupleStore == NULL)
					hjstate->hj_NullOuterTupleStore = ExecHashBuildNullTupleStore(hashtable);
				tuplestore_puttupleslot(hjstate->hj_NullOuterTupleStore, slot);
			}

			/*
			 * 由于存在 NULL，该元组不可能匹配，因此丢弃它并继续处理下一个。
			 */
			slot = ExecProcNode(outerNode);
		}
	}
	else if (curbatch < hashtable->nbatch)
	{
		MinimalTuple tuple;

		tuple = sts_parallel_scan_next(hashtable->batches[curbatch].outer_tuples,
									   hashvalue);
		if (tuple != NULL)
		{
			ExecForceStoreMinimalTuple(tuple,
									   hjstate->hj_OuterTupleSlot,
									   false);
			slot = hjstate->hj_OuterTupleSlot;
			return slot;
		}
		else
			ExecClearTuple(hjstate->hj_OuterTupleSlot);
	}

	/* 本批次结束 */
	hashtable->batches[curbatch].outer_eof = true;

	return NULL;
}

/*
 * ExecHashJoinNewBatch
 * 		切换到新的哈希连接批次
 *
 * 如果成功则返回 true，如果没有更多批次则返回 false。
 */
static bool
ExecHashJoinNewBatch(HashJoinState *hjstate)
{
	HashJoinTable hashtable = hjstate->hj_HashTable;
	int			nbatch;
	int			curbatch;
	BufFile    *innerFile;
	TupleTableSlot *slot;
	uint32		hashvalue;

	nbatch = hashtable->nbatch;
	curbatch = hashtable->curbatch;

	if (curbatch > 0)
	{
		/*
		 * 我们不再需要上一个外表批次文件；立即关闭它以释放磁盘空间。
		 */
		if (hashtable->outerBatchFile[curbatch])
			BufFileClose(hashtable->outerBatchFile[curbatch]);
		hashtable->outerBatchFile[curbatch] = NULL;
	}
	else						/* 我们刚刚完成第一个批次 */
	{
		/*
		 * 重置部分倾斜优化状态变量，因为在第一批次之后我们不再需要考虑倾斜元组。
		 * 即将执行的内存上下文重置将释放倾斜哈希表本身。
		 */
		hashtable->skewEnabled = false;
		hashtable->skewBucket = NULL;
		hashtable->skewBucketNums = NULL;
		hashtable->nSkewBuckets = 0;
		hashtable->spaceUsedSkew = 0;
	}

	/*
	 * 我们总是可以跳过两侧都完全为空的任何批次。有时我们也可以跳过仅有一侧
	 * 为空的批次，但存在以下例外：
	 *
	 * 1. 在左外连接/全外连接中，即使内表批次为空，我们也必须处理外表批次。
	 * 同样，在右外连接/右反连接/全外连接中，即使外表批次为空，我们也必须处理
	 * 内表批次。
	 *
	 * 2. 如果自初始估算以来我们增加了 nbatch，就必须扫描内表批次，因为它们
	 * 可能包含需要重新分配到后续内表批次的元组。
	 *
	 * 3. 同样，如果自开始扫描外表以来我们增加了 nbatch，就必须重新扫描外表
	 * 批次，以防它们包含需要重新分配的元组。
	 */
	curbatch++;
	while (curbatch < nbatch &&
		   (hashtable->outerBatchFile[curbatch] == NULL ||
			hashtable->innerBatchFile[curbatch] == NULL))
	{
		if (hashtable->outerBatchFile[curbatch] &&
			HJ_FILL_OUTER(hjstate))
			break;				/* 由于规则 1 必须处理 */
		if (hashtable->innerBatchFile[curbatch] &&
			HJ_FILL_INNER(hjstate))
			break;				/* 由于规则 1 必须处理 */
		if (hashtable->innerBatchFile[curbatch] &&
			nbatch != hashtable->nbatch_original)
			break;				/* 由于规则 2 必须处理 */
		if (hashtable->outerBatchFile[curbatch] &&
			nbatch != hashtable->nbatch_outstart)
			break;				/* 由于规则 3 必须处理 */
		/* 我们可以忽略此批次。 */
		/* 立即释放关联的临时文件。 */
		if (hashtable->innerBatchFile[curbatch])
			BufFileClose(hashtable->innerBatchFile[curbatch]);
		hashtable->innerBatchFile[curbatch] = NULL;
		if (hashtable->outerBatchFile[curbatch])
			BufFileClose(hashtable->outerBatchFile[curbatch]);
		hashtable->outerBatchFile[curbatch] = NULL;
		curbatch++;
	}

	if (curbatch >= nbatch)
		return false;			/* 没有更多批次了 */

	hashtable->curbatch = curbatch;

	/*
	 * 用新的内表批次重新加载哈希表（可能为空）
	 */
	ExecHashTableReset(hashtable);

	innerFile = hashtable->innerBatchFile[curbatch];

	if (innerFile != NULL)
	{
		if (BufFileSeek(innerFile, 0, 0, SEEK_SET))
			ereport(ERROR,
					(errcode_for_file_access(),
					 errmsg("could not rewind hash-join temporary file")));

		while ((slot = ExecHashJoinGetSavedTuple(hjstate,
												 innerFile,
												 &hashvalue,
												 hjstate->hj_HashTupleSlot)))
		{
			/*
			 * 注意：某些元组可能会被发送到未来的批次。此外，这里还有可能增加
			 * hashtable->nbatch！
			 */
			ExecHashTableInsert(hashtable, slot, hashvalue);
		}

		/*
		 * 在构建好哈希表之后，就不再需要内表批次文件了
		 */
		BufFileClose(innerFile);
		hashtable->innerBatchFile[curbatch] = NULL;
	}

	/*
	 * 倒回外表批次文件（如果存在），以便开始读取。
	 */
	if (hashtable->outerBatchFile[curbatch] != NULL)
	{
		if (BufFileSeek(hashtable->outerBatchFile[curbatch], 0, 0, SEEK_SET))
			ereport(ERROR,
					(errcode_for_file_access(),
					 errmsg("could not rewind hash-join temporary file")));
	}

	return true;
}

/*
 * 选择一个批次来处理并附加到它。如果成功则返回 true，如果没有更多批次
 * 则返回 false。
 */
static bool
ExecParallelHashJoinNewBatch(HashJoinState *hjstate)
{
	HashJoinTable hashtable = hjstate->hj_HashTable;
	int			start_batchno;
	int			batchno;

	/*
	 * 如果我们是一个非常慢的工作进程，MultiExecParallelHash 可能已经观察到
	 * build_barrier 处于 PHJ_BUILD_FREE 阶段而没有费心设置批次访问器。在那种
	 * 情况下，我们一定已经完成了。
	 */
	if (hashtable->batches == NULL)
		return false;

	/*
	 * 如果我们已经附加到某个批次，记住不要再去检查它，并与其分离（如果我们是
	 * 最后一个分离的，可能会释放哈希表）。
	 */
	if (hashtable->curbatch >= 0)
	{
		hashtable->batches[hashtable->curbatch].done = true;
		ExecHashTableDetachBatch(hashtable);
	}

	/*
	 * 搜索尚未完成的批次。当批次数量多于参与者数量时，我们使用原子计数器让
	 * 每个参与者从不同的批次开始搜索。
	 */
	batchno = start_batchno =
		pg_atomic_fetch_add_u32(&hashtable->parallel_state->distributor, 1) %
		hashtable->nbatch;
	do
	{
		uint32		hashvalue;
		MinimalTuple tuple;
		TupleTableSlot *slot;

		if (!hashtable->batches[batchno].done)
		{
			SharedTuplestoreAccessor *inner_tuples;
			Barrier    *batch_barrier =
				&hashtable->batches[batchno].shared->batch_barrier;

			switch (BarrierAttach(batch_barrier))
			{
				case PHJ_BATCH_ELECT:

					/* 由一个后端进程分配哈希表。 */
					if (BarrierArriveAndWait(batch_barrier,
											 WAIT_EVENT_HASH_BATCH_ELECT))
						ExecParallelHashTableAlloc(hashtable, batchno);
					pg_fallthrough;

				case PHJ_BATCH_ALLOCATE:
					/* 等待分配完成。 */
					BarrierArriveAndWait(batch_barrier,
										 WAIT_EVENT_HASH_BATCH_ALLOCATE);
					pg_fallthrough;

				case PHJ_BATCH_LOAD:
					/* 开始（或加入）加载元组。 */
					ExecParallelHashTableSetCurrentBatch(hashtable, batchno);
					inner_tuples = hashtable->batches[batchno].inner_tuples;
					sts_begin_parallel_scan(inner_tuples);
					while ((tuple = sts_parallel_scan_next(inner_tuples,
														   &hashvalue)))
					{
						ExecForceStoreMinimalTuple(tuple,
												   hjstate->hj_HashTupleSlot,
												   false);
						slot = hjstate->hj_HashTupleSlot;
						ExecParallelHashTableInsertCurrentBatch(hashtable, slot,
																hashvalue);
					}
					sts_end_parallel_scan(inner_tuples);
					BarrierArriveAndWait(batch_barrier,
										 WAIT_EVENT_HASH_BATCH_LOAD);
					pg_fallthrough;

				case PHJ_BATCH_PROBE:

					/*
					 * 此批次已准备好探测。将控制权返回给调用方。我们保持附加到 batch_barrier，
					 * 以便哈希表在所有人都完成探测之前保持存活，但不允许任何参与者再次在此
					 * 屏障上等待（否则可能发生死锁）。所有已附加的参与者最终都必须从该屏障
					 * 分离，并且必须有一个工作进程推进阶段以达到最终阶段。
					 */
					ExecParallelHashTableSetCurrentBatch(hashtable, batchno);
					sts_begin_parallel_scan(hashtable->batches[batchno].outer_tuples);

					return true;
				case PHJ_BATCH_SCAN:

					/*
					 * 原则上，我们可以协助扫描未匹配的元组，因为该阶段已经在进行中（按照
					 * 当前的死锁避免规则，我们不能做的是等待其他进程到达 PHJ_BATCH_SCAN，
					 * 因为 PHJ_BATCH_PROBE 会发出元组，但在这种情况下我们无需等待就到了这里）。
					 * 目前尚未实现这一点。现在我们只是分离并继续下一轮循环。我们必须使用
					 * ExecHashTableDetachBatch()，因为有很小的概率我们会是最后一个分离的
					 * 进程，到那时我们将负责释放内存。
					 */
					ExecParallelHashTableSetCurrentBatch(hashtable, batchno);
					hashtable->batches[batchno].done = true;
					ExecHashTableDetachBatch(hashtable);
					break;

				case PHJ_BATCH_FREE:

					/*
					 * 已完成。分离并继续下一轮循环（如果还有剩余批次）。
					 */
					BarrierDetach(batch_barrier);
					hashtable->batches[batchno].done = true;
					hashtable->curbatch = -1;
					break;

				default:
					elog(ERROR, "unexpected batch phase %d",
						 BarrierPhase(batch_barrier));
			}
		}
		batchno = (batchno + 1) % hashtable->nbatch;
	} while (batchno != start_batchno);

	return false;
}

/*
 * ExecHashJoinSaveTuple
 * 		将元组保存到批次文件中。
 *
 * 每个元组在文件中记录的数据先是其哈希值，然后是 MinimalTuple 格式的元组。
 *
 * fileptr 指向其中一个哈希表数组中的批次文件。
 *
 * 批次文件（及其缓冲区）在为哈希表创建的溢出上下文（spill context）中分配。
 */
void
ExecHashJoinSaveTuple(MinimalTuple tuple, uint32 hashvalue,
					  BufFile **fileptr, HashJoinTable hashtable)
{
	BufFile    *file = *fileptr;

	/*
	 * 批次文件是延迟创建的。如果这是写入此批次的第一个元组，则创建批次文件
	 * 并在 spillCxt 上下文中（而不是 batchCxt 中）分配其缓冲区。
	 *
	 * 在构建阶段，会为内表批次创建缓冲文件。每个批次的缓冲文件在扫描外表一侧
	 * 期间将该批次加载到内存后就会关闭（并释放其缓冲区）。因此，有必要在比
	 * 批次本身生命周期更长的内存上下文中分配批次文件缓冲区。
	 *
	 * 此外，我们使用 spillCxt 而不是 hashCxt，以便更好地统计溢出内存消耗。
	 */
	if (file == NULL)
	{
		MemoryContext oldctx = MemoryContextSwitchTo(hashtable->spillCxt);

		file = BufFileCreateTemp(false);
		*fileptr = file;

		MemoryContextSwitchTo(oldctx);
	}

	BufFileWrite(file, &hashvalue, sizeof(uint32));
	BufFileWrite(file, tuple, tuple->t_len);
}

/*
 * ExecHashJoinGetSavedTuple
 * 		从批次文件中读取下一个元组。如果没有更多元组，则返回 NULL。
 *
 * 成功时，*hashvalue 被设为该元组的哈希值，元组本身被存入指定的槽中。
 */
static TupleTableSlot *
ExecHashJoinGetSavedTuple(HashJoinState *hjstate,
						  BufFile *file,
						  uint32 *hashvalue,
						  TupleTableSlot *tupleSlot)
{
	uint32		header[2];
	size_t		nread;
	MinimalTuple tuple;

	/*
	 * 我们在此检查中断，因为这通常是 ExecProcNode() 调用的替代代码路径，而
	 * 后者会包含此类检查。
	 */
	CHECK_FOR_INTERRUPTS();

	/*
	 * 由于哈希值和 MinimalTuple 长度字都是 uint32，我们可以用一次
	 * BufFileRead() 调用同时读取两者，无需任何类型技巧。
	 */
	nread = BufFileReadMaybeEOF(file, header, sizeof(header), true);
	if (nread == 0)				/* 文件末尾 */
	{
		ExecClearTuple(tupleSlot);
		return NULL;
	}
	*hashvalue = header[0];
	tuple = (MinimalTuple) palloc(header[1]);
	tuple->t_len = header[1];
	BufFileReadExact(file,
					 (char *) tuple + sizeof(uint32),
					 header[1] - sizeof(uint32));
	ExecForceStoreMinimalTuple(tuple, tupleSlot, true);
	return tupleSlot;
}


void
ExecReScanHashJoin(HashJoinState *node)
{
	PlanState  *outerPlan = outerPlanState(node);
	PlanState  *innerPlan = innerPlanState(node);

	/*
	 * 我们总是要重新扫描外表关系，因此丢弃关联的空键 tuplestore；我们将在
	 * 重新扫描期间重建它。（必须在 ExecHashTableDestroy 删除 hashCxt 之前
	 * 执行此操作。）
	 */
	if (node->hj_NullOuterTupleStore)
	{
		tuplestore_end(node->hj_NullOuterTupleStore);
		node->hj_NullOuterTupleStore = NULL;
	}

	/*
	 * 在多批次连接中，目前我们必须以常规方式执行重新扫描，主要是因为批次临时
	 * 文件可能已经被释放。但如果它是单批次连接，且内表子节点没有参数变化，
	 * 那么我们就可以直接复用现有的哈希表，而无需重建它。
	 */
	if (node->hj_HashTable != NULL)
	{
		HashState  *hashNode = castNode(HashState, innerPlan);

		Assert(hashNode->hashtable == node->hj_HashTable);

		if (node->hj_HashTable->nbatch == 1 &&
			innerPlan->chgParam == NULL)
		{
			/*
			 * 可以复用哈希表；也不需要重新扫描内表。
			 *
			 * 不过，如果它是右连接/右反连接/右半连接/全连接，我们最好重置表中包含的
			 * 内表元组匹配标志。
			 */
			if (HJ_FILL_INNER(node) || node->js.jointype == JOIN_RIGHT_SEMI)
				ExecHashTableResetMatchFlags(node->hj_HashTable);

			/*
			 * 此外，我们需要重置关于外表关系是否为空的状态，以便对外部的新扫描在这次
			 * 发现为空时能够正确更新它。（现在清除它没有害处，因为 ExecHashJoin
			 * 不需要该信息。在哈希表不存在或我们正在销毁它的其他情况下，我们保留该
			 * 状态不变，因为 ExecHashJoin 在第一次进入时需要它。）
			 */
			node->hj_OuterNotEmpty = false;

			/*
			 * 此外，倒回内表空键 tuplestore，以便我们能够再次返回那些元组。
			 */
			if (hashNode->null_tuple_store)
				tuplestore_rescan(hashNode->null_tuple_store);

			/* ExecHashJoin 可以跳过 BUILD_HASHTABLE 步骤 */
			node->hj_JoinState = HJ_NEED_NEW_OUTER;
		}
		else
		{
			/* 必须销毁并重建哈希表 */

			/* 如果需要，从旧哈希表累积统计信息 */
			/* （这应当与 ExecShutdownHash 一致） */
			if (hashNode->ps.instrument && !hashNode->hinstrument)
				hashNode->hinstrument = palloc0_object(HashInstrumentation);
			if (hashNode->hinstrument)
				ExecHashAccumInstrumentation(hashNode->hinstrument,
											 hashNode->hashtable);

			/* 在 ExecHashTableDestroy 之前释放内表空键 tuplestore */
			if (hashNode->null_tuple_store)
			{
				tuplestore_end(hashNode->null_tuple_store);
				hashNode->null_tuple_store = NULL;
			}

			/* 为安全起见，务必也清空子计划节点的指针 */
			hashNode->hashtable = NULL;

			ExecHashTableDestroy(node->hj_HashTable);
			node->hj_HashTable = NULL;
			node->hj_JoinState = HJ_BUILD_HASHTABLE;

			/*
			 * 如果子节点的 chgParam 不为空，则首次 ExecProcNode 会重新扫描该计划。
			 */
			if (innerPlan->chgParam == NULL)
				ExecReScan(innerPlan);
		}
	}

	/* 始终重置元组内状态 */
	node->hj_CurHashValue = 0;
	node->hj_CurBucketNo = 0;
	node->hj_CurSkewBucketNo = INVALID_SKEW_BUCKET_NO;
	node->hj_CurTuple = NULL;

	node->hj_MatchedOuter = false;
	node->hj_FirstOuterTupleSlot = NULL;

	/*
	 * 如果子节点的 chgParam 不为空，则首次 ExecProcNode 会重新扫描该计划。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}

void
ExecShutdownHashJoin(HashJoinState *node)
{
	if (node->hj_HashTable)
	{
		/*
		 * 在 DSM 内存消失之前与共享状态分离。这确保在 ExecEndHashJoin 运行时，
		 * 我们不再持有任何指向 DSM 内存的指针。
		 */
		ExecHashTableDetachBatch(node->hj_HashTable);
		ExecHashTableDetach(node->hj_HashTable);
	}
}

static void
ExecParallelHashJoinPartitionOuter(HashJoinState *hjstate)
{
	PlanState  *outerState = outerPlanState(hjstate);
	ExprContext *econtext = hjstate->js.ps.ps_ExprContext;
	HashJoinTable hashtable = hjstate->hj_HashTable;
	TupleTableSlot *slot;
	int			i;

	Assert(hjstate->hj_FirstOuterTupleSlot == NULL);

	/* 执行外表计划，将所有元组写入共享 tuplestore。 */
	for (;;)
	{
		bool		isnull;
		uint32		hashvalue;

		slot = ExecProcNode(outerState);
		if (TupIsNull(slot))
			break;
		econtext->ecxt_outertuple = slot;

		ResetExprContext(econtext);

		hashvalue = DatumGetUInt32(ExecEvalExprSwitchContext(hjstate->hj_OuterHash,
															 econtext,
															 &isnull));

		if (!isnull)
		{
			/* 具有非空连接键的正常情况 */
			int			batchno;
			int			bucketno;
			bool		shouldFree;
			MinimalTuple mintup = ExecFetchSlotMinimalTuple(slot, &shouldFree);

			ExecHashGetBucketAndBatch(hashtable, hashvalue, &bucketno,
									  &batchno);
			sts_puttuple(hashtable->batches[batchno].outer_tuples,
						 &hashvalue, mintup);

			if (shouldFree)
				heap_free_minimal_tuple(mintup);
		}
		else if (hjstate->hj_KeepNullTuples)
		{
			/* 连接键为空，但我们必须保存元组以便稍后发出 */
			if (hjstate->hj_NullOuterTupleStore == NULL)
				hjstate->hj_NullOuterTupleStore = ExecHashBuildNullTupleStore(hashtable);
			tuplestore_puttupleslot(hjstate->hj_NullOuterTupleStore, slot);
		}
		/* 否则我们可以直接立即丢弃该元组 */

		CHECK_FOR_INTERRUPTS();
	}

	/* 确保所有外表分区都可由任意后端进程读取。 */
	for (i = 0; i < hashtable->nbatch; ++i)
		sts_end_write(hashtable->batches[i].outer_tuples);
}

void
ExecHashJoinEstimate(HashJoinState *state, ParallelContext *pcxt)
{
	shm_toc_estimate_chunk(&pcxt->estimator, sizeof(ParallelHashJoinState));
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

void
ExecHashJoinInitializeDSM(HashJoinState *state, ParallelContext *pcxt)
{
	int			plan_node_id = state->js.ps.plan->plan_node_id;
	HashState  *hashNode;
	ParallelHashJoinState *pstate;

	/*
	 * 如果无法创建真正的 DSM 段，则禁用共享哈希表模式，因为那意味着我们没有
	 * 可用的 DSA 区域。
	 */
	if (pcxt->seg == NULL)
		return;

	ExecSetExecProcNode(&state->js.ps, ExecParallelHashJoin);

	/*
	 * 使用计划节点 ID 作为 toc 键，设置协调访问共享哈希表所需的状态。
	 */
	pstate = shm_toc_allocate(pcxt->toc, sizeof(ParallelHashJoinState));
	shm_toc_insert(pcxt->toc, plan_node_id, pstate);

	/*
	 * 将共享哈希连接状态初始化为最初没有批次。ExecHashTableCreate() 稍后会
	 * 至少准备一个批次，并设置 nbatch 和 space_allowed。
	 */
	pstate->nbatch = 0;
	pstate->space_allowed = 0;
	pstate->batches = InvalidDsaPointer;
	pstate->old_batches = InvalidDsaPointer;
	pstate->nbuckets = 0;
	pstate->growth = PHJ_GROWTH_OK;
	pstate->chunk_work_queue = InvalidDsaPointer;
	pg_atomic_init_u32(&pstate->distributor, 0);
	pstate->nparticipants = pcxt->nworkers + 1;
	pstate->total_tuples = 0;
	LWLockInitialize(&pstate->lock,
					 LWTRANCHE_PARALLEL_HASH_JOIN);
	BarrierInit(&pstate->build_barrier, 0);
	BarrierInit(&pstate->grow_batches_barrier, 0);
	BarrierInit(&pstate->grow_buckets_barrier, 0);

	/* 设置用于共享临时文件的空间。 */
	SharedFileSetInit(&pstate->fileset, pcxt->seg);

	/* 初始化 Hash 节点中的共享状态。 */
	hashNode = (HashState *) innerPlanState(state);
	hashNode->parallel_state = pstate;
}

/* ----------------------------------------------------------------
 * 		ExecHashJoinReInitializeDSM
 *
 * 		在开始新一轮扫描之前重置共享状态。
 * ----------------------------------------------------------------
 */
void
ExecHashJoinReInitializeDSM(HashJoinState *state, ParallelContext *pcxt)
{
	int			plan_node_id = state->js.ps.plan->plan_node_id;
	ParallelHashJoinState *pstate;
	HashState  *hashNode;

	/* 如果无法创建 DSM 段，则无事可做。 */
	if (pcxt->seg == NULL)
		return;

	pstate = shm_toc_lookup(pcxt->toc, plan_node_id, false);

	/*
	 * 在单批次情况下，通过重置并快进 build_barrier 到 PHJ_BUILD_FREE、快进
	 * 批次 0 的 batch_barrier 到 PHJ_BATCH_PROBE，是有可能复用共享哈希表的，
	 * 但目前共享哈希表到现在已经被释放了（由最后一个从该批次分离的参与者释放）。
	 * 我们可以考虑在单批次连接中保留它。我们还需要调整 finalize_plan()，使其
	 * 不要为并行 Hash 节点记录虚拟依赖项，以免阻止重新扫描优化。目前我们暂不
	 * 尝试。
	 */

	/* 分离，释放任何剩余的共享内存。 */
	if (state->hj_HashTable != NULL)
	{
		ExecHashTableDetachBatch(state->hj_HashTable);
		ExecHashTableDetach(state->hj_HashTable);
	}

	/* 清除任何共享批次文件。 */
	SharedFileSetDeleteAll(&pstate->fileset);

	/* 我们最好也清除本地的空键 tuplestore。 */
	if (state->hj_NullOuterTupleStore)
	{
		tuplestore_end(state->hj_NullOuterTupleStore);
		state->hj_NullOuterTupleStore = NULL;
	}
	hashNode = (HashState *) innerPlanState(state);
	if (hashNode->null_tuple_store)
	{
		tuplestore_end(hashNode->null_tuple_store);
		hashNode->null_tuple_store = NULL;
	}


	/* 将 build_barrier 重置为 PHJ_BUILD_ELECT，以便我们可以重新开始。 */
	BarrierInit(&pstate->build_barrier, 0);
}

void
ExecHashJoinInitializeWorker(HashJoinState *state,
							 ParallelWorkerContext *pwcxt)
{
	HashState  *hashNode;
	int			plan_node_id = state->js.ps.plan->plan_node_id;
	ParallelHashJoinState *pstate =
		shm_toc_lookup(pwcxt->toc, plan_node_id, false);

	/* 附加到共享临时文件的空间。 */
	SharedFileSetAttach(&pstate->fileset, pwcxt->seg);

	/* 附加到 Hash 节点中的共享状态。 */
	hashNode = (HashState *) innerPlanState(state);
	hashNode->parallel_state = pstate;

	ExecSetExecProcNode(&state->js.ps, ExecParallelHashJoin);
}
