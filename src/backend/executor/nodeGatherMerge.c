/*-------------------------------------------------------------------------
 *
 * nodeGatherMerge.c
 * 		在多个工作进程中扫描计划，并执行保序归并。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeGatherMerge.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/htup_details.h"
#include "executor/executor.h"
#include "executor/execParallel.h"
#include "executor/nodeGatherMerge.h"
#include "executor/tqueue.h"
#include "lib/binaryheap.h"
#include "miscadmin.h"
#include "optimizer/optimizer.h"
#include "utils/sortsupport.h"

/*
 * 当我们从工作进程读取元组时，尽可能一次读取多条有利于提高效率：这可以
 * 最小化上下文切换开销。但一次读取过多会在不提升性能的情况下浪费内存。
 * 我们最多读取 MAX_TUPLE_STORE 条元组（除第一条之外）。
 */
#define MAX_TUPLE_STORE 10

/*
 * 每个工作进程的待处理元组数组。它保存我们已从工作进程获取但尚不能处理
 * 的额外元组。此外，该结构体还保存 "done" 标志，指示已知该工作进程不再
 * 有更多元组。（我们不为领导进程使用此结构体；我们不为领导进程保留任何
 * 待处理元组，need_to_scan_locally 标志充当其 "done" 指示器。）
 */
typedef struct GMReaderTupleBuffer
{
	MinimalTuple *tuple;		/* 长度为 MAX_TUPLE_STORE 的数组 */
	int			nTuples;		/* 当前存储的元组数量 */
	int			readCounter;	/* 下一个待提取元组的索引 */
	bool		done;			/* 如果已知读取器已耗尽，则为 true */
} GMReaderTupleBuffer;

static TupleTableSlot *ExecGatherMerge(PlanState *pstate);
static int32 heap_compare_slots(Datum a, Datum b, void *arg);
static TupleTableSlot *gather_merge_getnext(GatherMergeState *gm_state);
static MinimalTuple gm_readnext_tuple(GatherMergeState *gm_state, int nreader,
									  bool nowait, bool *done);
static void ExecShutdownGatherMergeWorkers(GatherMergeState *node);
static void gather_merge_setup(GatherMergeState *gm_state);
static void gather_merge_init(GatherMergeState *gm_state);
static void gather_merge_clear_tuples(GatherMergeState *gm_state);
static bool gather_merge_readnext(GatherMergeState *gm_state, int reader,
								  bool nowait);
static void load_tuple_array(GatherMergeState *gm_state, int reader);

/* ----------------------------------------------------------------
 * 		ExecInitGather
 * ----------------------------------------------------------------
 */
GatherMergeState *
ExecInitGatherMerge(GatherMerge *node, EState *estate, int eflags)
{
	GatherMergeState *gm_state;
	Plan	   *outerNode;
	TupleDesc	tupDesc;

	/* GatherMerge 节点没有 innerPlan 节点。 */
	Assert(innerPlan(node) == NULL);

	/*
	 * 创建状态结构体
	 */
	gm_state = makeNode(GatherMergeState);
	gm_state->ps.plan = (Plan *) node;
	gm_state->ps.state = estate;
	gm_state->ps.ExecProcNode = ExecGatherMerge;

	gm_state->initialized = false;
	gm_state->gm_initialized = false;
	gm_state->tuples_needed = -1;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &gm_state->ps);

	/*
	 * GatherMerge 不支持检查 qual（在子节点中执行总是更高效）。
	 */
	Assert(!node->plan.qual);

	/*
	 * 现在初始化 outer 计划
	 */
	outerNode = outerPlan(node);
	outerPlanState(gm_state) = ExecInitNode(outerNode, estate, eflags);

	/*
	 * 领导进程可能直接访问 ExecProcNode 结果（如果 need_to_scan_locally），
	 * 或者通过元组队列从工作进程获取。因此，对于此节点内求值的表达式，我们
	 * 不能轻易依赖槽类型是固定的。
	 */
	gm_state->ps.outeropsset = true;
	gm_state->ps.outeropsfixed = false;

	/*
	 * 将元组描述符存入 GatherMerge 状态，以便我们在初始化 GatherMerge 槽时
	 * 使用它。
	 */
	tupDesc = ExecGetResultType(outerPlanState(gm_state));
	gm_state->tupDesc = tupDesc;

	/*
	 * 初始化结果类型和投影。
	 */
	ExecInitResultTypeTL(&gm_state->ps);
	ExecConditionalAssignProjectionInfo(&gm_state->ps, tupDesc, OUTER_VAR);

	/*
	 * 没有投影时，结果槽类型不是轻易可知的，参见上面的注释。
	 */
	if (gm_state->ps.ps_ProjInfo == NULL)
	{
		gm_state->ps.resultopsset = true;
		gm_state->ps.resultopsfixed = false;
	}

	/*
	 * 初始化排序键信息
	 */
	if (node->numCols)
	{
		int			i;

		gm_state->gm_nkeys = node->numCols;
		gm_state->gm_sortkeys = palloc0_array(SortSupportData, node->numCols);

		for (i = 0; i < node->numCols; i++)
		{
			SortSupport sortKey = gm_state->gm_sortkeys + i;

			sortKey->ssup_cxt = CurrentMemoryContext;
			sortKey->ssup_collation = node->collations[i];
			sortKey->ssup_nulls_first = node->nullsFirst[i];
			sortKey->ssup_attno = node->sortColIdx[i];

			/*
			 * 出于与 MergeAppend 中不使用缩写键转换相同的原因，我们在此处不执行缩写键
			 * 转换
			 */
			sortKey->abbreviate = false;

			PrepareSortSupportFromOrderingOp(node->sortOperators[i], sortKey);
		}
	}

	/* 现在为 GatherMerge 分配工作区 */
	gather_merge_setup(gm_state);

	return gm_state;
}

/* ----------------------------------------------------------------
 * 		ExecGatherMerge(node)
 *
 * 		通过多个工作进程扫描关系并返回下一个满足条件的元组。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecGatherMerge(PlanState *pstate)
{
	GatherMergeState *node = castNode(GatherMergeState, pstate);
	TupleTableSlot *slot;
	ExprContext *econtext;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 与 Gather 一样，在真正执行此节点之前我们不会启动工作进程。
	 */
	if (!node->initialized)
	{
		EState	   *estate = node->ps.state;
		GatherMerge *gm = castNode(GatherMerge, node->ps.plan);

		/*
		 * 有时我们可能不得不在非并行模式下运行；但如果并行模式处于活动状态，则
		 * 可以尝试启动一些工作进程。
		 */
		if (gm->num_workers > 0 && estate->es_use_parallel_mode)
		{
			ParallelContext *pcxt;

			/* 初始化或重新初始化工作进程所需的共享状态。 */
			if (!node->pei)
				node->pei = ExecInitParallelPlan(outerPlanState(node),
												 estate,
												 gm->initParam,
												 gm->num_workers,
												 node->tuples_needed);
			else
				ExecParallelReinitialize(outerPlanState(node),
										 node->pei,
										 gm->initParam);

			/* 尝试启动工作进程。 */
			pcxt = node->pei->pcxt;
			LaunchParallelWorkers(pcxt);
			/* 为 EXPLAIN 保存已启动的工作进程数 */
			node->nworkers_launched = pcxt->nworkers_launched;

			/*
			 * 统计最初想要启动和实际启动的工作进程数。
			 */
			estate->es_parallel_workers_to_launch += pcxt->nworkers_to_launch;
			estate->es_parallel_workers_launched += pcxt->nworkers_launched;

			/* 设置元组队列读取器以读取结果。 */
			if (pcxt->nworkers_launched > 0)
			{
				ExecParallelCreateReaders(node->pei);
				/* 创建指示活动读取器的工作数组 */
				node->nreaders = pcxt->nworkers_launched;
				node->reader = (TupleQueueReader **)
					palloc(node->nreaders * sizeof(TupleQueueReader *));
				memcpy(node->reader, node->pei->reader,
					   node->nreaders * sizeof(TupleQueueReader *));
			}
			else
			{
				/* 没有工作进程？那就不用管了。 */
				node->nreaders = 0;
				node->reader = NULL;
			}
		}

		/* 如果已启用或别无选择，允许领导进程参与 */
		if (parallel_leader_participation || node->nreaders == 0)
			node->need_to_scan_locally = true;
		node->initialized = true;
	}

	/*
	 * 重置每元组内存上下文，以释放上一个元组周期中分配的任何表达式求值存储。
	 */
	econtext = node->ps.ps_ExprContext;
	ResetExprContext(econtext);

	/*
	 * 从某个工作进程获取下一个元组，或者通过自己运行计划来获取。
	 */
	slot = gather_merge_getnext(node);
	if (TupIsNull(slot))
		return NULL;

	/* 如果不需要投影，我们就完成了。 */
	if (node->ps.ps_ProjInfo == NULL)
		return slot;

	/*
	 * 使用 ExecProject() 构造结果元组并返回。
	 */
	econtext->ecxt_outertuple = slot;
	return ExecProject(node->ps.ps_ProjInfo);
}

/* ----------------------------------------------------------------
 * 		ExecEndGatherMerge
 *
 * 		释放通过 C 例程分配的任何存储。
 * ----------------------------------------------------------------
 */
void
ExecEndGatherMerge(GatherMergeState *node)
{
	ExecEndNode(outerPlanState(node));	/* 让子节点先清理 */
	ExecShutdownGatherMerge(node);
}

/* ----------------------------------------------------------------
 * 		ExecShutdownGatherMerge
 *
 * 		销毁并行工作进程的设置，包括并行上下文。
 * ----------------------------------------------------------------
 */
void
ExecShutdownGatherMerge(GatherMergeState *node)
{
	ExecShutdownGatherMergeWorkers(node);

	/* 现在销毁并行上下文。 */
	if (node->pei != NULL)
	{
		ExecParallelCleanup(node->pei);
		node->pei = NULL;
	}
}

/* ----------------------------------------------------------------
 * 		ExecShutdownGatherMergeWorkers
 *
 * 		停止所有并行工作进程。
 * ----------------------------------------------------------------
 */
static void
ExecShutdownGatherMergeWorkers(GatherMergeState *node)
{
	if (node->pei != NULL)
		ExecParallelFinish(node->pei);

	/* 清除读取器数组的本地副本 */
	if (node->reader)
		pfree(node->reader);
	node->reader = NULL;
}

/* ----------------------------------------------------------------
 * 		ExecReScanGatherMerge
 *
 * 		准备重新扫描 GatherMerge 的结果。
 * ----------------------------------------------------------------
 */
void
ExecReScanGatherMerge(GatherMergeState *node)
{
	GatherMerge *gm = (GatherMerge *) node->ps.plan;
	PlanState  *outerPlan = outerPlanState(node);

	/* 确保任何现有工作进程都优雅关闭 */
	ExecShutdownGatherMergeWorkers(node);

	/* 释放所有未使用的元组，以免在多次重新扫描之间泄漏内存 */
	gather_merge_clear_tuples(node);

	/* 标记节点，以便在下次调用时重建共享状态 */
	node->initialized = false;
	node->gm_initialized = false;

	/*
	 * 设置子节点的 chgParam，以告知它下次扫描在领导进程内可能会返回不同的
	 * 行集。（整体行集不应改变，但领导进程的子集可能会改变；因此位于此处与
	 * 并行表扫描节点之间的节点不得基于行集不变的假设进行优化。）
	 */
	if (gm->rescan_param >= 0)
		outerPlan->chgParam = bms_add_member(outerPlan->chgParam,
											 gm->rescan_param);

	/*
	 * 如果子节点的 chgParam 不为 NULL，则计划将由第一次 ExecProcNode 重新
	 * 扫描。注意：由于在有 rescan_param 时这里什么也不做，目前保证并行感知
	 * 子节点在收到 ReInitializeDSM 调用之前不会收到 ReScan 调用。不过，这种
	 * 顺序可能不值得依赖。一个好的经验法则是：ReInitializeDSM 应仅重置共享
	 * 状态，ReScan 应仅重置本地状态，而任何依赖这两步都已完成的操作都必须
	 * 等到第一次 ExecProcNode 调用。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}

/*
 * 设置 GatherMerge 所需的数据结构。
 *
 * 我们根据 gm->num_workers（这是我们实际拥有的工作进程数的上界）一次性
 * 分配这些结构。在重新扫描期间，我们将这些结构重置为空。这种方法简化
 * 了防止跨重新扫描内存泄漏的工作。
 *
 * 在 gm_slots[] 数组中，索引 0 用于领导进程，索引 1 到 n 用于工作进程。
 * 放入 gm_heap 的值对应于 gm_slots[] 中的索引。不过，gm_tuple_buffers[]
 * 数组的索引范围是 0 到 n-1；它没有领导进程的条目。
 */
static void
gather_merge_setup(GatherMergeState *gm_state)
{
	GatherMerge *gm = castNode(GatherMerge, gm_state->ps.plan);
	int			nreaders = gm->num_workers;
	int			i;

	/*
	 * 按工作进程数加领导进程一个额外槽来分配 gm_slots。槽 0 始终用于领导
	 * 进程。领导进程始终调用 ExecProcNode() 读取元组，然后将其直接存入其
	 * gm_slots 条目中。对于其他槽，下面的代码将调用 ExecInitExtraTupleSlot()
	 * 为工作进程的结果创建槽。注意，在任何单次扫描中，可用的工作进程数可能
	 * 少于 num_workers，此时多余的数组条目不会被使用。
	 */
	gm_state->gm_slots = (TupleTableSlot **)
		palloc0((nreaders + 1) * sizeof(TupleTableSlot *));

	/* 为每个工作进程分配元组槽和元组数组 */
	gm_state->gm_tuple_buffers = (GMReaderTupleBuffer *)
		palloc0(nreaders * sizeof(GMReaderTupleBuffer));

	for (i = 0; i < nreaders; i++)
	{
		/* 分配长度为 MAX_TUPLE_STORE 的元组数组 */
		gm_state->gm_tuple_buffers[i].tuple = palloc0_array(MinimalTuple, MAX_TUPLE_STORE);

		/* 为工作进程初始化元组槽 */
		gm_state->gm_slots[i + 1] =
			ExecInitExtraTupleSlot(gm_state->ps.state, gm_state->tupDesc,
								   &TTSOpsMinimalTuple);
	}

	/* 分配用于归并的资源 */
	gm_state->gm_heap = binaryheap_allocate(nreaders + 1,
											heap_compare_slots,
											gm_state);
}

/*
 * 初始化 GatherMerge。
 *
 * 重置数据结构以确保它们为空。然后从领导进程和每个工作进程至少拉取一个
 * 元组（或设置其 "done" 指示器），并建立堆。
 */
static void
gather_merge_init(GatherMergeState *gm_state)
{
	int			nreaders = gm_state->nreaders;
	bool		nowait = true;
	int			i;

	/* 断言 gather_merge_setup 分配了足够的空间 */
	Assert(nreaders <= castNode(GatherMerge, gm_state->ps.plan)->num_workers);

	/* 将领导进程的元组槽重置为空 */
	gm_state->gm_slots[0] = NULL;

	/* 重置每个工作进程的元组槽和元组数组 */
	for (i = 0; i < nreaders; i++)
	{
		/* 将元组数组重置为空 */
		gm_state->gm_tuple_buffers[i].nTuples = 0;
		gm_state->gm_tuple_buffers[i].readCounter = 0;
		/* 将 done 标志重置为未完成 */
		gm_state->gm_tuple_buffers[i].done = false;
		/* 确保输出槽为空 */
		ExecClearTuple(gm_state->gm_slots[i + 1]);
	}

	/* 将二叉堆重置为空 */
	binaryheap_reset(gm_state->gm_heap);

	/*
	 * 首先，尝试以 nowait 模式从每个工作进程（包括领导进程）读取一个元组。
	 * 之后，如果并非所有工作进程都能产生元组（或 "done" 指示），则重新从
	 * 剩余的工作进程读取，这次使用 wait 模式。将所有存活的读取器（那些至少
	 * 产生了一个元组的读取器）加入堆中。
	 */
reread:
	for (i = 0; i <= nreaders; i++)
	{
		CHECK_FOR_INTERRUPTS();

		/* 如果已知该数据源已完成，则跳过 */
		if ((i == 0) ? gm_state->need_to_scan_locally :
			!gm_state->gm_tuple_buffers[i - 1].done)
		{
			if (TupIsNull(gm_state->gm_slots[i]))
			{
				/* 尚未获取到元组，尝试获取一个 */
				if (gather_merge_readnext(gm_state, i, nowait))
					binaryheap_add_unordered(gm_state->gm_heap,
											 Int32GetDatum(i));
			}
			else
			{
				/*
				 * 我们已经从此工作进程获得了至少一个元组，但不妨看看它现在是否还有更多
				 * 已就绪的元组。
				 */
				load_tuple_array(gm_state, i);
			}
		}
	}

	/* 无需重新检查领导进程，因为 nowait 对它没有影响 */
	for (i = 1; i <= nreaders; i++)
	{
		if (!gm_state->gm_tuple_buffers[i - 1].done &&
			TupIsNull(gm_state->gm_slots[i]))
		{
			nowait = false;
			goto reread;
		}
	}

	/* 现在对堆执行堆化。 */
	binaryheap_build(gm_state->gm_heap);

	gm_state->gm_initialized = true;
}

/*
 * 清除每个 GatherMerge 输入的元组表槽以及任何未使用的待处理元组。
 */
static void
gather_merge_clear_tuples(GatherMergeState *gm_state)
{
	int			i;

	for (i = 0; i < gm_state->nreaders; i++)
	{
		GMReaderTupleBuffer *tuple_buffer = &gm_state->gm_tuple_buffers[i];

		while (tuple_buffer->readCounter < tuple_buffer->nTuples)
			pfree(tuple_buffer->tuple[tuple_buffer->readCounter++]);

		ExecClearTuple(gm_state->gm_slots[i + 1]);
	}
}

/*
 * 读取 GatherMerge 的下一个元组。
 *
 * 从堆中取出已排序的元组。
 */
static TupleTableSlot *
gather_merge_getnext(GatherMergeState *gm_state)
{
	int			i;

	if (!gm_state->gm_initialized)
	{
		/*
		 * 首次经过时：从每个参与者拉取第一个元组，并建立堆。
		 */
		gather_merge_init(gm_state);
	}
	else
	{
		/*
		 * 否则，从上一次返回元组所来自的参与者拉取下一个元组，并将该参与者的索引
		 * 重新插入堆中，因为它现在与其他堆元素的比较结果可能已不同。
		 */
		i = DatumGetInt32(binaryheap_first(gm_state->gm_heap));

		if (gather_merge_readnext(gm_state, i, false))
			binaryheap_replace_first(gm_state->gm_heap, Int32GetDatum(i));
		else
		{
			/* 读取器已耗尽，将其从堆中移除 */
			(void) binaryheap_remove_first(gm_state->gm_heap);
		}
	}

	if (binaryheap_empty(gm_state->gm_heap))
	{
		/* 所有队列都已耗尽，堆也已空 */
		gather_merge_clear_tuples(gm_state);
		return NULL;
	}
	else
	{
		/* 从持有最前元组的参与者返回下一个元组 */
		i = DatumGetInt32(binaryheap_first(gm_state->gm_heap));
		return gm_state->gm_slots[i];
	}
}

/*
 * 以 nowait 模式为给定读取器读取元组，并加载到其元组数组中，直到凑满
 * MAX_TUPLE_STORE 个或必须阻塞为止。
 */
static void
load_tuple_array(GatherMergeState *gm_state, int reader)
{
	GMReaderTupleBuffer *tuple_buffer;
	int			i;

	/* 如果这是领导进程，则什么也不做。 */
	if (reader == 0)
		return;

	tuple_buffer = &gm_state->gm_tuple_buffers[reader - 1];

	/* 如果数组中没有任何内容，则将计数器重置为零。 */
	if (tuple_buffer->nTuples == tuple_buffer->readCounter)
		tuple_buffer->nTuples = tuple_buffer->readCounter = 0;

	/* 尝试填充数组中的更多槽。 */
	for (i = tuple_buffer->nTuples; i < MAX_TUPLE_STORE; i++)
	{
		MinimalTuple tuple;

		tuple = gm_readnext_tuple(gm_state,
								  reader,
								  true,
								  &tuple_buffer->done);
		if (!tuple)
			break;
		tuple_buffer->tuple[i] = tuple;
		tuple_buffer->nTuples++;
	}
}

/*
 * 将给定读取器的下一个元组存入相应的槽中。
 *
 * 如果成功则返回 true，否则返回 false（读取器已耗尽，或者我们不想等待
 * 元组）。如果发现读取器已耗尽，则设置 done 标志。
 */
static bool
gather_merge_readnext(GatherMergeState *gm_state, int reader, bool nowait)
{
	GMReaderTupleBuffer *tuple_buffer;
	MinimalTuple tup;

	/*
	 * 如果要求我们从领导进程生成元组，只需按常规调用 ExecProcNode 来产生一个。
	 */
	if (reader == 0)
	{
		if (gm_state->need_to_scan_locally)
		{
			PlanState  *outerPlan = outerPlanState(gm_state);
			TupleTableSlot *outerTupleSlot;
			EState	   *estate = gm_state->ps.state;

			/* 执行计划期间安装我们的 DSA 区域。 */
			estate->es_query_dsa = gm_state->pei ? gm_state->pei->area : NULL;
			outerTupleSlot = ExecProcNode(outerPlan);
			estate->es_query_dsa = NULL;

			if (!TupIsNull(outerTupleSlot))
			{
				gm_state->gm_slots[0] = outerTupleSlot;
				return true;
			}
			/* need_to_scan_locally 充当领导进程的 "done" 标志 */
			gm_state->need_to_scan_locally = false;
		}
		return false;
	}

	/* 否则，检查相关元组缓冲区的状态。 */
	tuple_buffer = &gm_state->gm_tuple_buffers[reader - 1];

	if (tuple_buffer->nTuples > tuple_buffer->readCounter)
	{
		/* 返回先前读取且仍在缓冲中的元组。 */
		tup = tuple_buffer->tuple[tuple_buffer->readCounter++];
	}
	else if (tuple_buffer->done)
	{
		/* 已知读取器已耗尽。 */
		return false;
	}
	else
	{
		/* 读取并缓冲下一个元组。 */
		tup = gm_readnext_tuple(gm_state,
								reader,
								nowait,
								&tuple_buffer->done);
		if (!tup)
			return false;

		/*
		 * 尝试以 nowait 模式读取更多元组，并将其存入该读取器的待处理元组数组中。
		 */
		load_tuple_array(gm_state, reader);
	}

	Assert(tup);

	/* 为给定元组构建 TupleTableSlot */
	ExecStoreMinimalTuple(tup,	/* 要存储的元组 */
						  gm_state->gm_slots[reader],	/* 用于存储该元组的槽 */
						  true);	/* 使用完毕后 pfree 该元组 */

	return true;
}

/*
 * 尝试从给定工作进程读取一个元组。
 */
static MinimalTuple
gm_readnext_tuple(GatherMergeState *gm_state, int nreader, bool nowait,
				  bool *done)
{
	TupleQueueReader *reader;
	MinimalTuple tup;

	/* 检查异步事件，特别是来自工作进程的消息。 */
	CHECK_FOR_INTERRUPTS();

	/*
	 * 尝试读取一个元组。
	 *
	 * 注意，对于初始化失败的工作进程，TupleQueueReaderNext 只会返回 NULL。
	 * 我们会将该工作进程视为没有产生元组；WaitForParallelWorkersToFinish
	 * 会在执行到那里时报错退出。
	 */
	reader = gm_state->reader[nreader - 1];
	tup = TupleQueueReaderNext(reader, nowait, done);

	/*
	 * 由于我们要跨多次调用缓冲这些元组，因此需要制作一份副本。
	 */
	return tup ? heap_copy_minimal_tuple(tup, 0) : NULL;
}

/*
 * 我们为堆数组中的每个项维护一个槽。我们使用 SlotNumber 来存储槽索引。
 * 这实际上并不提供任何形式上的类型安全，但它使代码更具自文档性。
 */
typedef int32 SlotNumber;

/*
 * 比较两个给定槽中的元组。
 */
static int32
heap_compare_slots(Datum a, Datum b, void *arg)
{
	GatherMergeState *node = (GatherMergeState *) arg;
	SlotNumber	slot1 = DatumGetInt32(a);
	SlotNumber	slot2 = DatumGetInt32(b);

	TupleTableSlot *s1 = node->gm_slots[slot1];
	TupleTableSlot *s2 = node->gm_slots[slot2];
	int			nkey;

	Assert(!TupIsNull(s1));
	Assert(!TupIsNull(s2));

	for (nkey = 0; nkey < node->gm_nkeys; nkey++)
	{
		SortSupport sortKey = node->gm_sortkeys + nkey;
		AttrNumber	attno = sortKey->ssup_attno;
		Datum		datum1,
					datum2;
		bool		isNull1,
					isNull2;
		int			compare;

		datum1 = slot_getattr(s1, attno, &isNull1);
		datum2 = slot_getattr(s2, attno, &isNull2);

		compare = ApplySortComparator(datum1, isNull1,
									  datum2, isNull2,
									  sortKey);
		if (compare != 0)
		{
			INVERT_COMPARE_RESULT(compare);
			return compare;
		}
	}
	return 0;
}
