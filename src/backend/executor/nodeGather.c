/*-------------------------------------------------------------------------
 *
 * nodeGather.c
 * 	  通过多个工作进程扫描计划的支持例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * A Gather executor launches parallel workers to run multiple copies of a
 * plan.  It can also run the plan itself, if the workers are not available
 * or have not started up yet.  It then merges all of the results it produces
 * and the results from the workers into a single output stream.  Therefore,
 * it will normally be used with a plan where running multiple copies of the
 * same plan does not produce duplicate output, such as parallel-aware
 * SeqScan.
 *
 * Alternatively, a Gather node can be configured to use just one worker
 * and the single-copy flag can be set.  In this case, the Gather node will
 * run the plan in one worker and will not execute the plan itself.  In
 * this case, it simply returns whatever tuples were returned by the worker.
 * If a worker cannot be obtained, then it will run the plan itself and
 * return the results.  Therefore, a plan used with a single-copy Gather
 * node need not be parallel-aware.
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeGather.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "executor/execParallel.h"
#include "executor/executor.h"
#include "executor/nodeGather.h"
#include "executor/tqueue.h"
#include "miscadmin.h"
#include "optimizer/optimizer.h"
#include "storage/latch.h"
#include "utils/wait_event.h"


static TupleTableSlot *ExecGather(PlanState *pstate);
static TupleTableSlot *gather_getnext(GatherState *gatherstate);
static MinimalTuple gather_readnext(GatherState *gatherstate);
static void ExecShutdownGatherWorkers(GatherState *node);


/* ----------------------------------------------------------------
 * 		ExecInitGather
 * ----------------------------------------------------------------
 */
GatherState *
ExecInitGather(Gather *node, EState *estate, int eflags)
{
	GatherState *gatherstate;
	Plan	   *outerNode;
	TupleDesc	tupDesc;

	/* Gather 节点没有 innerPlan 节点。 */
	Assert(innerPlan(node) == NULL);

	/*
	 * 创建状态结构体
	 */
	gatherstate = makeNode(GatherState);
	gatherstate->ps.plan = (Plan *) node;
	gatherstate->ps.state = estate;
	gatherstate->ps.ExecProcNode = ExecGather;

	gatherstate->initialized = false;
	gatherstate->need_to_scan_locally =
		!node->single_copy && parallel_leader_participation;
	gatherstate->tuples_needed = -1;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &gatherstate->ps);

	/*
	 * 现在初始化外层计划
	 */
	outerNode = outerPlan(node);
	outerPlanState(gatherstate) = ExecInitNode(outerNode, estate, eflags);
	tupDesc = ExecGetResultType(outerPlanState(gatherstate));

	/*
	 * 主进程可能直接访问 ExecProcNode 的结果（如果 need_to_scan_locally
	 * 为真），也可能通过元组队列从工作进程获取。因此，我们无法简单地依赖
	 * 槽类型在该节点内求值的表达式中保持固定。
	 */
	gatherstate->ps.outeropsset = true;
	gatherstate->ps.outeropsfixed = false;

	/*
	 * 初始化结果类型与投影。
	 */
	ExecInitResultTypeTL(&gatherstate->ps);
	ExecConditionalAssignProjectionInfo(&gatherstate->ps, tupDesc, OUTER_VAR);

	/*
	 * 没有投影时，结果槽类型无法简单得知，参见上方注释。
	 */
	if (gatherstate->ps.ps_ProjInfo == NULL)
	{
		gatherstate->ps.resultopsset = true;
		gatherstate->ps.resultopsfixed = false;
	}

	/*
	 * 将 funnel 槽初始化为与外层计划相同的元组描述符。
	 */
	gatherstate->funnel_slot = ExecInitExtraTupleSlot(estate, tupDesc,
													  &TTSOpsMinimalTuple);

	/*
	 * Gather 不支持检查 qual（放在子节点中执行总是更高效）。
	 */
	Assert(!node->plan.qual);

	return gatherstate;
}

/* ----------------------------------------------------------------
 * 		ExecGather(node)
 *
 * 		通过多个工作进程扫描关系并返回下一个符合条件的元组。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecGather(PlanState *pstate)
{
	GatherState *node = castNode(GatherState, pstate);
	TupleTableSlot *slot;
	ExprContext *econtext;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 在首次执行时初始化并行上下文和工作进程。之所以放到首次执行而非
	 * 节点初始化期间，是因为它需要分配较大的动态段，最好仅在确实需要时
	 * 才执行。
	 */
	if (!node->initialized)
	{
		EState	   *estate = node->ps.state;
		Gather	   *gather = (Gather *) node->ps.plan;

		/*
		 * 有时我们可能不得不以非并行方式运行；但如果并行模式已启用，就可以
		 * 尝试启动一些工作进程。
		 */
		if (gather->num_workers > 0 && estate->es_use_parallel_mode)
		{
			ParallelContext *pcxt;

			/* 初始化或重新初始化工作进程所需的共享状态。 */
			if (!node->pei)
				node->pei = ExecInitParallelPlan(outerPlanState(node),
												 estate,
												 gather->initParam,
												 gather->num_workers,
												 node->tuples_needed);
			else
				ExecParallelReinitialize(outerPlanState(node),
										 node->pei,
										 gather->initParam);

			/*
			 * 注册后端工作进程。我们可能无法获得请求数量的全部工作进程，甚至可能
			 * 一个都得不到。
			 */
			pcxt = node->pei->pcxt;
			LaunchParallelWorkers(pcxt);
			/* 保存已启动工作进程数，供 EXPLAIN 使用 */
			node->nworkers_launched = pcxt->nworkers_launched;

			/*
			 * 统计最初期望启动和实际已启动的工作进程数。
			 */
			estate->es_parallel_workers_to_launch += pcxt->nworkers_to_launch;
			estate->es_parallel_workers_launched += pcxt->nworkers_launched;

			/* 建立元组队列读取器以读取结果。 */
			if (pcxt->nworkers_launched > 0)
			{
				ExecParallelCreateReaders(node->pei);
				/* 创建记录活跃读取器的工作数组 */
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
			node->nextreader = 0;
		}

		/* 如果没有工作进程，或已启用本地扫描且非 single-copy，则在本地运行计划。 */
		node->need_to_scan_locally = (node->nreaders == 0)
			|| (!gather->single_copy && parallel_leader_participation);
		node->initialized = true;
	}

	/*
	 * 重置每元组内存上下文，以释放上一元组周期中分配的所有表达式求值
	 * 存储空间。
	 */
	econtext = node->ps.ps_ExprContext;
	ResetExprContext(econtext);

	/*
	 * 获取下一个元组，来源可以是某个工作进程，也可以是我们在本地运行计划。
	 */
	slot = gather_getnext(node);
	if (TupIsNull(slot))
		return NULL;

	/* 如果不需要投影，则完成。 */
	if (node->ps.ps_ProjInfo == NULL)
		return slot;

	/*
	 * 使用 ExecProject() 构造结果元组并返回。
	 */
	econtext->ecxt_outertuple = slot;
	return ExecProject(node->ps.ps_ProjInfo);
}

/* ----------------------------------------------------------------
 * 		ExecEndGather
 *
 * 		释放通过 C 例程分配的所有存储空间。
 * ----------------------------------------------------------------
 */
void
ExecEndGather(GatherState *node)
{
	ExecEndNode(outerPlanState(node));	/* 先让子节点完成清理 */
	ExecShutdownGather(node);
}

/*
 * 读取下一个元组。我们可能通过 gather_readnext 从某个元组队列中获取
 * 元组，或者在没有元组队列包含元组且未设置 single_copy 标志时，改为
 * 在本地生成一个元组。
 */
static TupleTableSlot *
gather_getnext(GatherState *gatherstate)
{
	PlanState  *outerPlan = outerPlanState(gatherstate);
	TupleTableSlot *outerTupleSlot;
	TupleTableSlot *fslot = gatherstate->funnel_slot;
	MinimalTuple tup;

	while (gatherstate->nreaders > 0 || gatherstate->need_to_scan_locally)
	{
		CHECK_FOR_INTERRUPTS();

		if (gatherstate->nreaders > 0)
		{
			tup = gather_readnext(gatherstate);

			if (HeapTupleIsValid(tup))
			{
				ExecStoreMinimalTuple(tup,	/* 要存储的元组 */
									  fslot,	/* 用于存储元组的槽 */
									  false);	/* 不要 pfree 元组 */
				return fslot;
			}
		}

		if (gatherstate->need_to_scan_locally)
		{
			EState	   *estate = gatherstate->ps.state;

			/* 在执行计划期间挂载我们的 DSA 区域。 */
			estate->es_query_dsa =
				gatherstate->pei ? gatherstate->pei->area : NULL;
			outerTupleSlot = ExecProcNode(outerPlan);
			estate->es_query_dsa = NULL;

			if (!TupIsNull(outerTupleSlot))
				return outerTupleSlot;

			gatherstate->need_to_scan_locally = false;
		}
	}

	return ExecClearTuple(fslot);
}

/*
 * 尝试从某个并行工作进程读取一个元组。
 */
static MinimalTuple
gather_readnext(GatherState *gatherstate)
{
	int			nvisited = 0;

	for (;;)
	{
		TupleQueueReader *reader;
		MinimalTuple tup;
		bool		readerdone;

		/* 检查异步事件，尤其是来自工作进程的消息。 */
		CHECK_FOR_INTERRUPTS();

		/*
		 * 尝试读取一个元组，但如果无可用元组则不阻塞。
		 *
		 * 注意，对于初始化失败的工作进程，TupleQueueReaderNext 只会返回 NULL。
		 * 我们会将该工作进程视为未产生任何元组；等我们执行到
		 * WaitForParallelWorkersToFinish 时再报错退出。
		 */
		Assert(gatherstate->nextreader < gatherstate->nreaders);
		reader = gatherstate->reader[gatherstate->nextreader];
		tup = TupleQueueReaderNext(reader, true, &readerdone);

		/*
		 * 如果此读取器已完成，则将其从活跃读取器工作数组中移除。如果所有
		 * 读取器均已完成，我们就退出。
		 */
		if (readerdone)
		{
			Assert(!tup);
			--gatherstate->nreaders;
			if (gatherstate->nreaders == 0)
			{
				ExecShutdownGatherWorkers(gatherstate);
				return NULL;
			}
			memmove(&gatherstate->reader[gatherstate->nextreader],
					&gatherstate->reader[gatherstate->nextreader + 1],
					sizeof(TupleQueueReader *)
					* (gatherstate->nreaders - gatherstate->nextreader));
			if (gatherstate->nextreader >= gatherstate->nreaders)
				gatherstate->nextreader = 0;
			continue;
		}

		/* 如果获取到了元组，则返回它。 */
		if (tup)
			return tup;

		/*
		 * 以轮询（round-robin）方式推进 nextreader 指针。注意，只有在无法从
		 * 当前工作进程获取元组时，才会执行到此代码。我们过去在每个元组之后
		 * 都会推进 nextreader 指针，但事实证明，持续从同一队列读取直到需要
		 * 阻塞为止要高效得多。
		 */
		gatherstate->nextreader++;
		if (gatherstate->nextreader >= gatherstate->nreaders)
			gatherstate->nextreader = 0;

		/* 是否已访问过每一个（存活的）TupleQueueReader？ */
		nvisited++;
		if (nvisited >= gatherstate->nreaders)
		{
			/*
			 * 如果（仍）在本地运行计划，则返回 NULL，以便调用方可以从本地计划
			 * 副本再生成一个元组。
			 */
			if (gatherstate->need_to_scan_locally)
				return NULL;

			/* 除了等待进展之外无事可做。 */
			(void) WaitLatch(MyLatch, WL_LATCH_SET | WL_EXIT_ON_PM_DEATH, 0,
							 WAIT_EVENT_EXECUTE_GATHER);
			ResetLatch(MyLatch);
			nvisited = 0;
		}
	}
}

/* ----------------------------------------------------------------
 * 		ExecShutdownGatherWorkers
 *
 * 		停止所有并行工作进程。
 * ----------------------------------------------------------------
 */
static void
ExecShutdownGatherWorkers(GatherState *node)
{
	if (node->pei != NULL)
		ExecParallelFinish(node->pei);

	/* 刷新读取器数组的本地副本 */
	if (node->reader)
		pfree(node->reader);
	node->reader = NULL;
}

/* ----------------------------------------------------------------
 * 		ExecShutdownGather
 *
 * 		销毁并行工作进程相关设置，包括并行上下文。
 * ----------------------------------------------------------------
 */
void
ExecShutdownGather(GatherState *node)
{
	ExecShutdownGatherWorkers(node);

	/* 现在销毁并行上下文。 */
	if (node->pei != NULL)
	{
		ExecParallelCleanup(node->pei);
		node->pei = NULL;
	}
}

/* ----------------------------------------------------------------
 * 						连接支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		ExecReScanGather
 *
 * 		准备重新扫描 Gather 的结果。
 * ----------------------------------------------------------------
 */
void
ExecReScanGather(GatherState *node)
{
	Gather	   *gather = (Gather *) node->ps.plan;
	PlanState  *outerPlan = outerPlanState(node);

	/* 确保所有现有工作进程均已优雅关闭 */
	ExecShutdownGatherWorkers(node);

	/* 标记节点，以便在下次调用时重建共享状态 */
	node->initialized = false;

	/*
	 * 设置子节点的 chgParam，以通知它下次扫描在主进程内可能交付不同的
	 * 行集。（整体行集不应变化，但主进程负责的子集可能不同；因此位于此处
	 * 与并行表扫描节点之间的节点不得基于行集不变的假设进行优化。）
	 */
	if (gather->rescan_param >= 0)
		outerPlan->chgParam = bms_add_member(outerPlan->chgParam,
											 gather->rescan_param);

	/*
	 * 如果子节点的 chgParam 非 NULL，则计划会在第一次调用 ExecProcNode
	 * 时重新扫描。注意：由于在存在 rescan_param 时此处不执行任何操作，
	 * 目前可以保证并行感知（parallel-aware）子节点在收到 ReInitializeDSM
	 * 调用之前不会收到 ReScan 调用。不过，这种顺序或许不应作为依赖依据。
	 * 一个好的经验法则是：ReInitializeDSM 应仅重置共享状态，ReScan 应仅
	 * 重置本地状态，而任何依赖这两步均已完成的操作必须等到第一次调用
	 * ExecProcNode 时再执行。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}
