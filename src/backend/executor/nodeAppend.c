/*-------------------------------------------------------------------------
 *
 * nodeAppend.c
 * 	  处理 Append 节点的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeAppend.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecInitAppend	- 初始化 Append 节点
 * 		ExecAppend		- 从该节点检索下一个元组
 * 		ExecEndAppend	- 关闭 Append 节点
 * 		ExecReScanAppend - 重新扫描 Append 节点
 *
 * 	 说明
 * 		每个 Append 节点包含一个或多个子计划的列表，必须迭代处理这些子计划（正向或反向）。通过执行第 'whichplan' 个子计划来检索元组，直到该子计划停止返回元组，此时关闭该计划并启动下一个计划。
 *
 * 		Append 节点不使用其左右子树，而是维护一个子计划列表，因此典型的 Append 节点在计划树中如下所示：
 *
 * 				   ...
 * 				   /
 * 				Append -------+------+------+--- nil
 * 				/	\		  |		 |		|
 * 			  nil	nil		 ...    ...    ...
 * 								 子计划
 *
 * 		Append 节点目前用于 UNION，以及支持需要扫描多个关系的继承查询。例如，在标准的 person/student/employee/student-emp 示例中，student 和 employee 继承自 person，student-emp 继承自 student 和 employee，查询：
 *
 * 				SELECT name FROM person
 *
 * 		会生成如下计划：
 *
 * 				  |
 * 				Append -------+-------+--------+--------+
 * 				/	\		  |		  |		   |		|
 * 			  nil	nil		 Scan	 Scan	  Scan	   Scan
 * 							  |		  |		   |		|
 * 							person employee student student-emp
 */

#include "postgres.h"

#include "executor/execAsync.h"
#include "executor/execPartition.h"
#include "executor/executor.h"
#include "executor/nodeAppend.h"
#include "miscadmin.h"
#include "pgstat.h"
#include "storage/latch.h"
#include "storage/lwlock.h"
#include "utils/wait_event.h"

/* 并行感知 Append 的共享状态。 */
struct ParallelAppendState
{
	LWLock		pa_lock;		/* 用于选择下一个子计划的互斥锁 */
	int			pa_next_plan;	/* 任意工作进程待选择的下一个计划 */

	/*
	 * 如果不应再有更多工作进程选择子计划 i，则 pa_finished[i] 应为 true。对于非部分（non-partial）计划，一旦有工作进程选择了该计划就应将其设为 true；对于部分（partial）计划，它保持为 false，直到某个工作进程将该计划执行完成。
	 */
	bool		pa_finished[FLEXIBLE_ARRAY_MEMBER];
};

#define INVALID_SUBPLAN_INDEX		-1
#define EVENT_BUFFER_SIZE			16

static TupleTableSlot *ExecAppend(PlanState *pstate);
static bool choose_next_subplan_locally(AppendState *node);
static bool choose_next_subplan_for_leader(AppendState *node);
static bool choose_next_subplan_for_worker(AppendState *node);
static void mark_invalid_subplans_as_finished(AppendState *node);
static void ExecAppendAsyncBegin(AppendState *node);
static bool ExecAppendAsyncGetNext(AppendState *node, TupleTableSlot **result);
static bool ExecAppendAsyncRequest(AppendState *node, TupleTableSlot **result);
static void ExecAppendAsyncEventWait(AppendState *node);
static void ExecAppendAsyncReset(AppendState *node);
static void classify_matching_subplans(AppendState *node);

/* ----------------------------------------------------------------
 * 		ExecInitAppend
 *
 * 		启动 Append 节点的所有子扫描。
 *
 * 	   （这可能造成浪费，因为 Append 节点的整个结果可能不会被扫描完，但这样一来所有结构都会在执行器的顶层内存块中分配，而不是在调用 ExecAppend 的内存上下文中分配。）
 * ----------------------------------------------------------------
 */
AppendState *
ExecInitAppend(Append *node, EState *estate, int eflags)
{
	AppendState *appendstate = makeNode(AppendState);
	PlanState **appendplanstates;
	const TupleTableSlotOps *appendops;
	Bitmapset  *validsubplans;
	Bitmapset  *asyncplans;
	int			nplans;
	int			nasyncplans;
	int			firstvalid;
	int			i,
				j;

	/* 检查不支持的标志 */
	Assert(!(eflags & EXEC_FLAG_MARK));

	/*
	 * 为我们的 Append 节点创建新的 AppendState
	 */
	appendstate->ps.plan = (Plan *) node;
	appendstate->ps.state = estate;
	appendstate->ps.ExecProcNode = ExecAppend;

	/* 由 choose_next_subplan_* 函数负责设置第一个子计划 */
	appendstate->as_whichplan = INVALID_SUBPLAN_INDEX;
	appendstate->as_syncdone = false;
	appendstate->as_begun = false;

	/* 如果启用了运行期分区剪枝，则现在进行设置 */
	if (node->part_prune_index >= 0)
	{
		PartitionPruneState *prunestate;

		/*
		 * 设置剪枝数据结构。这也会结合初始剪枝结果（如有），初始化待初始化的子计划集合（validsubplans）。
		 */
		prunestate = ExecInitPartitionExecPruning(&appendstate->ps,
												  list_length(node->appendplans),
												  node->part_prune_index,
												  node->apprelids,
												  &validsubplans);
		appendstate->as_prune_state = prunestate;
		nplans = bms_num_members(validsubplans);

		/*
		 * 当不需要运行期剪枝且至少有一个子计划时，可以立即填充 as_valid_subplans，避免后续调用 ExecFindMatchingSubPlans。
		 */
		if (!prunestate->do_exec_prune && nplans > 0)
		{
			appendstate->as_valid_subplans = bms_add_range(NULL, 0, nplans - 1);
			appendstate->as_valid_subplans_identified = true;
		}
	}
	else
	{
		nplans = list_length(node->appendplans);

		/*
		 * 当未启用运行期分区剪枝时，可以直接将所有子计划标记为有效；它们也都必须被初始化。
		 */
		Assert(nplans > 0);
		appendstate->as_valid_subplans = validsubplans =
			bms_add_range(NULL, 0, nplans - 1);
		appendstate->as_valid_subplans_identified = true;
		appendstate->as_prune_state = NULL;
	}

	appendplanstates = (PlanState **) palloc(nplans *
											 sizeof(PlanState *));

	/*
	 * 对每个待执行的有效计划调用 ExecInitNode，并将结果保存到 appendplanstates 数组中。
	 *
	 * 在此期间，找出第一个有效的部分计划。
	 */
	j = 0;
	asyncplans = NULL;
	nasyncplans = 0;
	firstvalid = nplans;
	i = -1;
	while ((i = bms_next_member(validsubplans, i)) >= 0)
	{
		Plan	   *initNode = (Plan *) list_nth(node->appendplans, i);

		/*
		 * 记录异步子计划。执行 EvalPlanQual 时，我们将其当作同步子计划处理；初始化 EvalPlanQual 计划树时不要执行此操作。
		 */
		if (initNode->async_capable && estate->es_epq_active == NULL)
		{
			asyncplans = bms_add_member(asyncplans, j);
			nasyncplans++;
		}

		/*
		 * 记录作为有效部分计划的最小 appendplans 索引。
		 */
		if (i >= node->first_partial_plan && j < firstvalid)
			firstvalid = j;

		appendplanstates[j++] = ExecInitNode(initNode, estate, eflags);
	}

	appendstate->as_first_partial_plan = firstvalid;
	appendstate->appendplans = appendplanstates;
	appendstate->as_nplans = nplans;

	/*
	 * 初始化 Append 的结果元组类型和槽。如果所有子计划都产生相同的固定槽类型，我们可以使用该槽类型；否则创建一个虚拟槽。（注意：结果槽本身仅用于在执行结束时返回空元组；真正的元组通过子计划各自的结果槽返回给调用方。我们这里所做的是允许父计划节点在 Append 仅返回一种槽类型时进行优化。）
	 */
	appendops = ExecGetCommonSlotOps(appendplanstates, j);
	if (appendops != NULL)
	{
		ExecInitResultTupleSlotTL(&appendstate->ps, appendops);
	}
	else
	{
		ExecInitResultTupleSlotTL(&appendstate->ps, &TTSOpsVirtual);
		/* 表明输出槽类型不固定 */
		appendstate->ps.resultopsset = true;
		appendstate->ps.resultopsfixed = false;
	}

	/* 初始化异步状态 */
	appendstate->as_asyncplans = asyncplans;
	appendstate->as_nasyncplans = nasyncplans;
	appendstate->as_asyncrequests = NULL;
	appendstate->as_asyncresults = NULL;
	appendstate->as_nasyncresults = 0;
	appendstate->as_nasyncremain = 0;
	appendstate->as_needrequest = NULL;
	appendstate->as_eventset = NULL;
	appendstate->as_valid_asyncplans = NULL;

	if (nasyncplans > 0)
	{
		appendstate->as_asyncrequests = (AsyncRequest **)
			palloc0(nplans * sizeof(AsyncRequest *));

		i = -1;
		while ((i = bms_next_member(asyncplans, i)) >= 0)
		{
			AsyncRequest *areq;

			areq = palloc_object(AsyncRequest);
			areq->requestor = (PlanState *) appendstate;
			areq->requestee = appendplanstates[i];
			areq->request_index = i;
			areq->callback_pending = false;
			areq->request_complete = false;
			areq->result = NULL;

			appendstate->as_asyncrequests[i] = areq;
		}

		appendstate->as_asyncresults = (TupleTableSlot **)
			palloc0(nasyncplans * sizeof(TupleTableSlot *));

		if (appendstate->as_valid_subplans_identified)
			classify_matching_subplans(appendstate);
	}

	/*
	 * 杂项初始化
	 */

	appendstate->ps.ps_ProjInfo = NULL;

	/* 对于并行查询，这将在稍后被覆盖。 */
	appendstate->choose_next_subplan = choose_next_subplan_locally;

	return appendstate;
}

/* ----------------------------------------------------------------
 * 	   ExecAppend
 *
 * 		处理在多个子计划上的迭代。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecAppend(PlanState *pstate)
{
	AppendState *node = castNode(AppendState, pstate);
	TupleTableSlot *result;

	/*
	 * 如果这是 Init 或 ReScan 后的首次调用，我们需要执行初始化工作。
	 */
	if (!node->as_begun)
	{
		Assert(node->as_whichplan == INVALID_SUBPLAN_INDEX);
		Assert(!node->as_syncdone);

		/* 如果没有子计划则无需做任何事 */
		if (node->as_nplans == 0)
			return ExecClearTuple(node->ps.ps_ResultTupleSlot);

		/* 如果有任何异步子计划，则开始执行它们。 */
		if (node->as_nasyncplans > 0)
			ExecAppendAsyncBegin(node);

		/*
		 * 如果尚未选择同步子计划，则必须在继续之前选择一个。
		 */
		if (!node->choose_next_subplan(node) && node->as_nasyncremain == 0)
			return ExecClearTuple(node->ps.ps_ResultTupleSlot);

		Assert(node->as_syncdone ||
			   (node->as_whichplan >= 0 &&
				node->as_whichplan < node->as_nplans));

		/* 现在已完成初始化。 */
		node->as_begun = true;
	}

	for (;;)
	{
		PlanState  *subnode;

		CHECK_FOR_INTERRUPTS();

		/*
		 * 尝试从异步子计划获取一个元组（如有）
		 */
		if (node->as_syncdone || !bms_is_empty(node->as_needrequest))
		{
			if (ExecAppendAsyncGetNext(node, &result))
				return result;
			Assert(!node->as_syncdone);
			Assert(bms_is_empty(node->as_needrequest));
		}

		/*
		 * 确定当前正在处理哪个同步子计划
		 */
		Assert(node->as_whichplan >= 0 && node->as_whichplan < node->as_nplans);
		subnode = node->appendplans[node->as_whichplan];

		/*
		 * 从子计划获取一个元组
		 */
		result = ExecProcNode(subnode);

		if (!TupIsNull(result))
		{
			/*
			 * 如果子计划返回了内容，则原样返回。我们*不*使用在 ExecInitAppend 中设置的结果槽；没有这个必要。
			 */
			return result;
		}

		/*
		 * 等待或轮询异步事件（如有）。我们在检查迭代是否结束之前执行此操作，因为它可能会排空剩余的异步子计划。
		 */
		if (node->as_nasyncremain > 0)
			ExecAppendAsyncEventWait(node);

		/* 选择新的同步子计划；如果没有同步/异步子计划，则完成 */
		if (!node->choose_next_subplan(node) && node->as_nasyncremain == 0)
			return ExecClearTuple(node->ps.ps_ResultTupleSlot);
	}
}

/* ----------------------------------------------------------------
 * 		ExecEndAppend
 *
 * 		关闭 Append 节点的子扫描。
 *
 * 		不返回任何有意义的值。
 * ----------------------------------------------------------------
 */
void
ExecEndAppend(AppendState *node)
{
	PlanState **appendplans;
	int			nplans;
	int			i;

	/*
	 * 从节点获取信息
	 */
	appendplans = node->appendplans;
	nplans = node->as_nplans;

	/*
	 * 关闭每一个子扫描
	 */
	for (i = 0; i < nplans; i++)
		ExecEndNode(appendplans[i]);
}

void
ExecReScanAppend(AppendState *node)
{
	int			nasyncplans = node->as_nasyncplans;
	int			i;

	/* 如果有任何异步子计划，则重置为它们发出的异步请求。 */
	if (nasyncplans > 0)
		ExecAppendAsyncReset(node);

	/*
	 * 如果剪枝表达式中使用的任何 PARAM_EXEC 参数发生了变化，那么我们最好重置有效子计划集合，以便按新参数值重新选择。
	 */
	if (node->as_prune_state &&
		bms_overlap(node->ps.chgParam,
					node->as_prune_state->execparamids))
	{
		node->as_valid_subplans_identified = false;
		bms_free(node->as_valid_subplans);
		node->as_valid_subplans = NULL;
		bms_free(node->as_valid_asyncplans);
		node->as_valid_asyncplans = NULL;
	}

	for (i = 0; i < node->as_nplans; i++)
	{
		PlanState  *subnode = node->appendplans[i];

		/*
		 * ExecReScan 不了解我的子计划，因此我必须自己发送参数变更信号。
		 */
		if (node->ps.chgParam != NULL)
			UpdateChangedParamSet(subnode, node->ps.chgParam);

		/*
		 * 如果子节点的 chgParam 非空，则该计划将在首次 ExecProcNode 或首次 ExecAsyncRequest 时重新扫描。
		 */
		if (subnode->chgParam == NULL)
			ExecReScan(subnode);
	}

	/* 由 choose_next_subplan_* 函数负责设置第一个子计划 */
	node->as_whichplan = INVALID_SUBPLAN_INDEX;
	node->as_syncdone = false;
	node->as_begun = false;
}

/* ----------------------------------------------------------------
 * 						并行 Append 支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		ExecAppendEstimate
 *
 * 		计算我们在并行查询 DSM 中所需的空间大小，并将需求通知 pcxt->estimator。
 * ----------------------------------------------------------------
 */
void
ExecAppendEstimate(AppendState *node,
				   ParallelContext *pcxt)
{
	node->pstate_len =
		add_size(offsetof(ParallelAppendState, pa_finished),
				 sizeof(bool) * node->as_nplans);

	shm_toc_estimate_chunk(&pcxt->estimator, node->pstate_len);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}


/* ----------------------------------------------------------------
 * 		ExecAppendInitializeDSM
 *
 * 		为并行 Append 设置共享状态。
 * ----------------------------------------------------------------
 */
void
ExecAppendInitializeDSM(AppendState *node,
						ParallelContext *pcxt)
{
	ParallelAppendState *pstate;

	pstate = shm_toc_allocate(pcxt->toc, node->pstate_len);
	memset(pstate, 0, node->pstate_len);
	LWLockInitialize(&pstate->pa_lock, LWTRANCHE_PARALLEL_APPEND);
	shm_toc_insert(pcxt->toc, node->ps.plan->plan_node_id, pstate);

	node->as_pstate = pstate;
	node->choose_next_subplan = choose_next_subplan_for_leader;
}

/* ----------------------------------------------------------------
 * 		ExecAppendReInitializeDSM
 *
 * 		在开始新一轮扫描前重置共享状态。
 * ----------------------------------------------------------------
 */
void
ExecAppendReInitializeDSM(AppendState *node, ParallelContext *pcxt)
{
	ParallelAppendState *pstate = node->as_pstate;

	pstate->pa_next_plan = 0;
	memset(pstate->pa_finished, 0, sizeof(bool) * node->as_nplans);
}

/* ----------------------------------------------------------------
 * 		ExecAppendInitializeWorker
 *
 * 		将相关信息从 TOC 复制到 planstate，并初始化选择和执行最优子计划所需的一切内容。
 * ----------------------------------------------------------------
 */
void
ExecAppendInitializeWorker(AppendState *node, ParallelWorkerContext *pwcxt)
{
	node->as_pstate = shm_toc_lookup(pwcxt->toc, node->ps.plan->plan_node_id, false);
	node->choose_next_subplan = choose_next_subplan_for_worker;
}

/* ----------------------------------------------------------------
 * 		choose_next_subplan_locally
 *
 * 		为非并行感知的 Append 选择下一个同步子计划；如果没有更多子计划则返回 false。
 * ----------------------------------------------------------------
 */
static bool
choose_next_subplan_locally(AppendState *node)
{
	int			whichplan = node->as_whichplan;
	int			nextplan;

	/* 在没有子计划时绝不应调用我们 */
	Assert(node->as_nplans > 0);

	/* 如果 syncdone 则无需做任何事 */
	if (node->as_syncdone)
		return false;

	/*
	 * 如果是首次调用，则将 whichplan 初始化为 -1，让 bms 成员函数选择第一个有效的同步子计划。如果恰好没有有效的同步子计划，bms 成员函数会通过返回负数来处理该情况，从而使我们能够返回 false 退出。
	 */
	if (whichplan == INVALID_SUBPLAN_INDEX)
	{
		if (node->as_nasyncplans > 0)
		{
			/* 此时我们应该已经填充了 as_valid_subplans */
			Assert(node->as_valid_subplans_identified);
		}
		else if (!node->as_valid_subplans_identified)
		{
			node->as_valid_subplans =
				ExecFindMatchingSubPlans(node->as_prune_state, false, NULL);
			node->as_valid_subplans_identified = true;
		}

		whichplan = -1;
	}

	/* 确保 whichplan 处于预期范围内 */
	Assert(whichplan >= -1 && whichplan <= node->as_nplans);

	if (ScanDirectionIsForward(node->ps.state->es_direction))
		nextplan = bms_next_member(node->as_valid_subplans, whichplan);
	else
		nextplan = bms_prev_member(node->as_valid_subplans, whichplan);

	if (nextplan < 0)
	{
		/* 如果处于异步模式，则设置 as_syncdone */
		if (node->as_nasyncplans > 0)
			node->as_syncdone = true;
		return false;
	}

	node->as_whichplan = nextplan;

	return true;
}

/* ----------------------------------------------------------------
 * 		choose_next_subplan_for_leader
 *
 *      尽量挑选一个无需在本地承担过多工作的计划，以便尽可能多的工作由工作进程完成。代价最低的子计划位于末尾。
 * ----------------------------------------------------------------
 */
static bool
choose_next_subplan_for_leader(AppendState *node)
{
	ParallelAppendState *pstate = node->as_pstate;

	/* 并行感知计划不支持反向扫描 */
	Assert(ScanDirectionIsForward(node->ps.state->es_direction));

	/* 在没有子计划时绝不应调用我们 */
	Assert(node->as_nplans > 0);

	LWLockAcquire(&pstate->pa_lock, LW_EXCLUSIVE);

	if (node->as_whichplan != INVALID_SUBPLAN_INDEX)
	{
		/* 将刚完成的子计划标记为已完成。 */
		node->as_pstate->pa_finished[node->as_whichplan] = true;
	}
	else
	{
		/* 从最后一个子计划开始。 */
		node->as_whichplan = node->as_nplans - 1;

		/*
		 * 如果尚未确定有效子计划，则现在确定。如果禁用了运行期剪枝，有效子计划将始终设为所有子计划。
		 */
		if (!node->as_valid_subplans_identified)
		{
			node->as_valid_subplans =
				ExecFindMatchingSubPlans(node->as_prune_state, false, NULL);
			node->as_valid_subplans_identified = true;

			/*
			 * 将每个无效计划标记为已完成，以允许下方循环选择第一个有效子计划。
			 */
			mark_invalid_subplans_as_finished(node);
		}
	}

	/* 循环直到找到一个要执行的子计划。 */
	while (pstate->pa_finished[node->as_whichplan])
	{
		if (node->as_whichplan == 0)
		{
			pstate->pa_next_plan = INVALID_SUBPLAN_INDEX;
			node->as_whichplan = INVALID_SUBPLAN_INDEX;
			LWLockRelease(&pstate->pa_lock);
			return false;
		}

		/*
		 * 这里无需关注 as_valid_subplans，因为所有无效计划都已被标记为已完成。
		 */
		node->as_whichplan--;
	}

	/* 若为非部分计划，立即标记为已完成。 */
	if (node->as_whichplan < node->as_first_partial_plan)
		node->as_pstate->pa_finished[node->as_whichplan] = true;

	LWLockRelease(&pstate->pa_lock);

	return true;
}

/* ----------------------------------------------------------------
 * 		choose_next_subplan_for_worker
 *
 * 		为并行感知的 Append 选择下一个子计划；如果没有更多子计划则返回 false。
 *
 * 		我们从第一个计划开始并沿列表前进；到达末尾时，绕回第一个部分计划。这会先按代价降序分配非部分计划，然后将工作进程尽可能均匀地分散到其余部分计划上。
 * ----------------------------------------------------------------
 */
static bool
choose_next_subplan_for_worker(AppendState *node)
{
	ParallelAppendState *pstate = node->as_pstate;

	/* 并行感知计划不支持反向扫描 */
	Assert(ScanDirectionIsForward(node->ps.state->es_direction));

	/* 在没有子计划时绝不应调用我们 */
	Assert(node->as_nplans > 0);

	LWLockAcquire(&pstate->pa_lock, LW_EXCLUSIVE);

	/* 将刚完成的子计划标记为已完成。 */
	if (node->as_whichplan != INVALID_SUBPLAN_INDEX)
		node->as_pstate->pa_finished[node->as_whichplan] = true;

	/*
	 * 如果尚未确定有效子计划，则现在确定。如果禁用了运行期剪枝，有效子计划将始终设为所有子计划。
	 */
	else if (!node->as_valid_subplans_identified)
	{
		node->as_valid_subplans =
			ExecFindMatchingSubPlans(node->as_prune_state, false, NULL);
		node->as_valid_subplans_identified = true;

		mark_invalid_subplans_as_finished(node);
	}

	/* 如果所有计划都已经完成，我们无事可做 */
	if (pstate->pa_next_plan == INVALID_SUBPLAN_INDEX)
	{
		LWLockRelease(&pstate->pa_lock);
		return false;
	}

	/* 保存开始搜索时的计划。 */
	node->as_whichplan = pstate->pa_next_plan;

	/* 循环直到找到一个待执行的有效子计划。 */
	while (pstate->pa_finished[pstate->pa_next_plan])
	{
		int			nextplan;

		nextplan = bms_next_member(node->as_valid_subplans,
								   pstate->pa_next_plan);
		if (nextplan >= 0)
		{
			/* 前进到下一个有效计划。 */
			pstate->pa_next_plan = nextplan;
		}
		else if (node->as_whichplan > node->as_first_partial_plan)
		{
			/*
			 * 如果存在有效部分计划，则尝试绕回第一个有效部分计划。如果不存在，则安排在下方退出。
			 */
			nextplan = bms_next_member(node->as_valid_subplans,
									   node->as_first_partial_plan - 1);
			pstate->pa_next_plan =
				nextplan < 0 ? node->as_whichplan : nextplan;
		}
		else
		{
			/*
			 * 已到达最后一个计划，且要么没有部分计划，要么我们已尝试了全部部分计划。安排退出。
			 */
			pstate->pa_next_plan = node->as_whichplan;
		}

		if (pstate->pa_next_plan == node->as_whichplan)
		{
			/* 我们已经尝试了一切！ */
			pstate->pa_next_plan = INVALID_SUBPLAN_INDEX;
			LWLockRelease(&pstate->pa_lock);
			return false;
		}
	}

	/* 选取找到的计划，并将 pa_next_plan 再前进一次。 */
	node->as_whichplan = pstate->pa_next_plan;
	pstate->pa_next_plan = bms_next_member(node->as_valid_subplans,
										   pstate->pa_next_plan);

	/*
	 * 如果没有更多有效计划，则尝试将下一个计划设为第一个有效部分计划。
	 */
	if (pstate->pa_next_plan < 0)
	{
		int			nextplan = bms_next_member(node->as_valid_subplans,
											   node->as_first_partial_plan - 1);

		if (nextplan >= 0)
			pstate->pa_next_plan = nextplan;
		else
		{
			/*
			 * 没有有效的部分计划了，且我们已选择了最后一个非部分计划；因此标记其他工作进程已无事可做。
			 */
			pstate->pa_next_plan = INVALID_SUBPLAN_INDEX;
		}
	}

	/* 若为非部分计划，立即标记为已完成。 */
	if (node->as_whichplan < node->as_first_partial_plan)
		node->as_pstate->pa_finished[node->as_whichplan] = true;

	LWLockRelease(&pstate->pa_lock);

	return true;
}

/*
 * mark_invalid_subplans_as_finished
 * 		将每个无效子计划对应的 ParallelAppendState->pa_finished 标记为 true。
 *
 * 仅当启用了运行期剪枝的并行 Append 模式下才应调用此函数。
 */
static void
mark_invalid_subplans_as_finished(AppendState *node)
{
	int			i;

	/* 仅在并行 Append 模式下调用此函数才有效 */
	Assert(node->as_pstate);

	/* 未启用运行期剪枝时不应调用 */
	Assert(node->as_prune_state);

	/* 如果所有计划都有效则无需做任何事 */
	if (bms_num_members(node->as_valid_subplans) == node->as_nplans)
		return;

	/* 将所有无效计划标记为已完成 */
	for (i = 0; i < node->as_nplans; i++)
	{
		if (!bms_is_member(i, node->as_valid_subplans))
			node->as_pstate->pa_finished[i] = true;
	}
}

/* ----------------------------------------------------------------
 * 						异步 Append 支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		ExecAppendAsyncBegin
 *
 * 		开始执行指定的支持异步操作的子计划。
 * ----------------------------------------------------------------
 */
static void
ExecAppendAsyncBegin(AppendState *node)
{
	int			i;

	/* 异步感知 Append 不支持反向扫描。 */
	Assert(ScanDirectionIsForward(node->ps.state->es_direction));

	/* 在没有子计划时绝不应调用我们 */
	Assert(node->as_nplans > 0);

	/* 在没有异步子计划时绝不应调用我们。 */
	Assert(node->as_nasyncplans > 0);

	/* 如果尚未确定有效子计划，则现在确定。 */
	if (!node->as_valid_subplans_identified)
	{
		node->as_valid_subplans =
			ExecFindMatchingSubPlans(node->as_prune_state, false, NULL);
		node->as_valid_subplans_identified = true;

		classify_matching_subplans(node);
	}

	/* 初始化状态变量。 */
	node->as_syncdone = bms_is_empty(node->as_valid_subplans);
	node->as_nasyncremain = bms_num_members(node->as_valid_asyncplans);

	/* 如果没有有效的异步子计划则无需做任何事。 */
	if (node->as_nasyncremain == 0)
		return;

	/* 为每个有效的异步子计划发起一次请求。 */
	i = -1;
	while ((i = bms_next_member(node->as_valid_asyncplans, i)) >= 0)
	{
		AsyncRequest *areq = node->as_asyncrequests[i];

		Assert(areq->request_index == i);
		Assert(!areq->callback_pending);

		/* 执行实际工作。 */
		ExecAsyncRequest(areq);
	}
}

/* ----------------------------------------------------------------
 * 		ExecAppendAsyncGetNext
 *
 * 		从任意一个异步子计划获取下一个元组。
 * ----------------------------------------------------------------
 */
static bool
ExecAppendAsyncGetNext(AppendState *node, TupleTableSlot **result)
{
	*result = NULL;

	/* 在没有有效异步子计划时绝不应调用我们。 */
	Assert(node->as_nasyncremain > 0);

	/* 异步请求一个元组。 */
	if (ExecAppendAsyncRequest(node, result))
		return true;

	while (node->as_nasyncremain > 0)
	{
		CHECK_FOR_INTERRUPTS();

		/* 等待或轮询异步事件。 */
		ExecAppendAsyncEventWait(node);

		/* 异步请求一个元组。 */
		if (ExecAppendAsyncRequest(node, result))
			return true;

		/* 如果有任何同步子计划尚未完成，则跳出循环。 */
		if (!node->as_syncdone)
			break;
	}

	/*
	 * 如果所有同步子计划都已完成，则我们彻底完成了对给定节点的扫描。否则，我们结束了异步部分的工作，但必须继续扫描同步子计划。
	 */
	if (node->as_syncdone)
	{
		Assert(node->as_nasyncremain == 0);
		*result = ExecClearTuple(node->ps.ps_ResultTupleSlot);
		return true;
	}

	return false;
}

/* ----------------------------------------------------------------
 * 		ExecAppendAsyncRequest
 *
 * 		异步请求一个元组。
 * ----------------------------------------------------------------
 */
static bool
ExecAppendAsyncRequest(AppendState *node, TupleTableSlot **result)
{
	Bitmapset  *needrequest;
	int			i;

	/* 如果没有需要发起新请求的异步子计划，则无需做任何事。 */
	if (bms_is_empty(node->as_needrequest))
	{
		Assert(node->as_nasyncresults == 0);
		return false;
	}

	/*
	 * 如果存在尚未返回的异步生成结果，我们无需做任何事；直接返回其中之一即可。
	 */
	if (node->as_nasyncresults > 0)
	{
		--node->as_nasyncresults;
		*result = node->as_asyncresults[node->as_nasyncresults];
		return true;
	}

	/* 为每个需要新请求的异步子计划发起新请求。 */
	needrequest = node->as_needrequest;
	node->as_needrequest = NULL;
	i = -1;
	while ((i = bms_next_member(needrequest, i)) >= 0)
	{
		AsyncRequest *areq = node->as_asyncrequests[i];

		/* 执行实际工作。 */
		ExecAsyncRequest(areq);
	}
	bms_free(needrequest);

	/* 如果有异步生成的结果，则返回其中之一。 */
	if (node->as_nasyncresults > 0)
	{
		--node->as_nasyncresults;
		*result = node->as_asyncresults[node->as_nasyncresults];
		return true;
	}

	return false;
}

/* ----------------------------------------------------------------
 * 		ExecAppendAsyncEventWait
 *
 * 		等待或轮询文件描述符事件并触发回调。
 * ----------------------------------------------------------------
 */
static void
ExecAppendAsyncEventWait(AppendState *node)
{
	int			nevents = node->as_nasyncplans + 2;
	long		timeout = node->as_syncdone ? -1 : 0;
	WaitEvent	occurred_event[EVENT_BUFFER_SIZE];
	int			noccurred;
	int			i;

	/* 在没有有效异步子计划时绝不应调用我们。 */
	Assert(node->as_nasyncremain > 0);

	Assert(node->as_eventset == NULL);
	node->as_eventset = CreateWaitEventSet(CurrentResourceOwner, nevents);
	AddWaitEventToSet(node->as_eventset, WL_EXIT_ON_PM_DEATH, PGINVALID_SOCKET,
					  NULL, NULL);

	/* 给每个等待中的子计划一个添加事件的机会。 */
	i = -1;
	while ((i = bms_next_member(node->as_asyncplans, i)) >= 0)
	{
		AsyncRequest *areq = node->as_asyncrequests[i];

		if (areq->callback_pending)
			ExecAsyncConfigureWait(areq);
	}

	/*
	 * 如果没有任何子计划配置任何事件，则无需进一步处理。
	 */
	if (GetNumRegisteredWaitEvents(node->as_eventset) == 1)
	{
		FreeWaitEventSet(node->as_eventset);
		node->as_eventset = NULL;
		return;
	}

	/*
	 * 将进程锁存器添加到集合中，以便唤醒我们通过 CHECK_FOR_INTERRUPTS() 处理标准中断。
	 *
	 * 注意：出于历史原因，必须在 ExecAsyncConfigureWait() 调用之后才将其添加到 WaitEventSet 中。具体来说，postgres_fdw 会调用 "GetNumRegisteredWaitEvents(set) == 1" 来检查集合中是否还有其他事件。这是一个糟糕的设计，postgres_fdw 最初就不该这样做，但我们现在无法更改它。这种模式可能也已被复制到其他扩展中。
	 */
	AddWaitEventToSet(node->as_eventset, WL_LATCH_SET, PGINVALID_SOCKET,
					  MyLatch, NULL);

	/* 单次调用最多返回 EVENT_BUFFER_SIZE 个事件。 */
	if (nevents > EVENT_BUFFER_SIZE)
		nevents = EVENT_BUFFER_SIZE;

	/*
	 * 如果 timeout 为 -1，则等待直到至少发生一个事件。如果 timeout 为 0，则轮询事件，但完全不等待。
	 */
	noccurred = WaitEventSetWait(node->as_eventset, timeout, occurred_event,
								 nevents, WAIT_EVENT_APPEND_READY);
	FreeWaitEventSet(node->as_eventset);
	node->as_eventset = NULL;
	if (noccurred == 0)
		return;

	/* 投递通知。 */
	for (i = 0; i < noccurred; i++)
	{
		WaitEvent  *w = &occurred_event[i];

		/*
		 * 每个等待中的子计划都应已将其等待事件的 user_data 设为指回其 AsyncRequest。
		 */
		if ((w->events & WL_SOCKET_READABLE) != 0)
		{
			AsyncRequest *areq = (AsyncRequest *) w->user_data;

			if (areq->callback_pending)
			{
				/*
				 * 将其标记为不再需要回调。必须在分派回调之前执行此操作，以防回调重新设置该标志。
				 */
				areq->callback_pending = false;

				/* 执行实际工作。 */
				ExecAsyncNotify(areq);
			}
		}

		/* 处理标准中断 */
		if ((w->events & WL_LATCH_SET) != 0)
		{
			ResetLatch(MyLatch);
			CHECK_FOR_INTERRUPTS();
		}
	}
}

/* ----------------------------------------------------------------
 * 		ExecAppendAsyncReset
 *
 * 		重置为支持异步操作的子计划发起的异步请求。
 * ----------------------------------------------------------------
 */
static void
ExecAppendAsyncReset(AppendState *node)
{
	int			i;

	/* 在没有异步子计划时绝不应调用我们。 */
	Assert(node->as_nasyncplans > 0);

	/*
	 * 排空待处理的异步请求（如有）。我们强制将 as_syncdone 标志设为 true，以便 ExecAppendAsyncEventWait() 一直等待直到至少发生一个事件。
	 */
	node->as_syncdone = true;
	for (;;)
	{
		bool		found = false;

		/*
		 * 从 ExecAppendAsyncEventWait() 调用时，若 as_needrequest 非空，postgres_fdw（以及其他可能的 FDW）在某些情况下会跳过为待处理请求配置事件。为避免这种情况，我们丢弃已有的结果。注意需要在每次迭代中都这样做，因为对该函数的调用可能会产生新结果。
		 */
		node->as_nasyncresults = 0;
		bms_free(node->as_needrequest);
		node->as_needrequest = NULL;

		i = -1;
		while ((i = bms_next_member(node->as_asyncplans, i)) >= 0)
		{
			AsyncRequest *areq = node->as_asyncrequests[i];

			if (areq->callback_pending)
			{
				found = true;
				break;
			}
		}
		if (!found)
			break;

		CHECK_FOR_INTERRUPTS();

		/* 等待或轮询异步事件。 */
		ExecAppendAsyncEventWait(node);
	}

	/* 重置异步请求。 */
	i = -1;
	while ((i = bms_next_member(node->as_asyncplans, i)) >= 0)
	{
		AsyncRequest *areq = node->as_asyncrequests[i];

		Assert(!areq->callback_pending);
		areq->request_complete = false;
		areq->result = NULL;
	}

	/* 重置状态变量。 */
	Assert(node->as_nasyncresults == 0);
	Assert(node->as_needrequest == NULL);
	node->as_nasyncremain = 0;
}

/* ----------------------------------------------------------------
 * 		ExecAsyncAppendResponse
 *
 * 		接收来自我们所发起异步请求的响应。
 * ----------------------------------------------------------------
 */
void
ExecAsyncAppendResponse(AsyncRequest *areq)
{
	AppendState *node = (AppendState *) areq->requestor;
	TupleTableSlot *slot = areq->result;

	/* 结果应为 TupleTableSlot 或 NULL。 */
	Assert(slot == NULL || IsA(slot, TupleTableSlot));

	/* 如果请求仍在挂起，则无需做任何事。 */
	if (!areq->request_complete)
	{
		/* 该请求此前应当正在等待回调。 */
		Assert(areq->callback_pending);
		return;
	}

	/* 如果结果为 NULL 或空槽，则无需再做任何事。 */
	if (TupIsNull(slot))
	{
		/* 已结束的子计划此前不应处于等待回调状态。 */
		Assert(!areq->callback_pending);
		--node->as_nasyncremain;
		return;
	}

	/* 保存结果以便我们返回它。 */
	Assert(node->as_nasyncresults < node->as_nasyncplans);
	node->as_asyncresults[node->as_nasyncresults++] = slot;

	/*
	 * 将返回了结果的子计划标记为准备好接收新请求。我们不在这里立即发起另一个请求，因为它可能会直接完成。
	 */
	node->as_needrequest = bms_add_member(node->as_needrequest,
										  areq->request_index);
}

/* ----------------------------------------------------------------
 * 		classify_matching_subplans
 *
 * 		将节点的 as_valid_subplans 分类为同步和异步子计划，调整 as_valid_subplans 使其仅包含同步子计划，并将异步子计划保存到节点的 as_valid_asyncplans 中。
 * ----------------------------------------------------------------
 */
static void
classify_matching_subplans(AppendState *node)
{
	Bitmapset  *valid_asyncplans;

	Assert(node->as_valid_subplans_identified);
	Assert(node->as_valid_asyncplans == NULL);

	/* 如果没有有效子计划则无需做任何事。 */
	if (bms_is_empty(node->as_valid_subplans))
	{
		node->as_syncdone = true;
		node->as_nasyncremain = 0;
		return;
	}

	/* 如果没有有效的异步子计划则无需做任何事。 */
	if (!bms_overlap(node->as_valid_subplans, node->as_asyncplans))
	{
		node->as_nasyncremain = 0;
		return;
	}

	/* 获取有效的异步子计划。 */
	valid_asyncplans = bms_intersect(node->as_asyncplans,
									 node->as_valid_subplans);

	/* 调整有效子计划，使其仅包含同步子计划。 */
	node->as_valid_subplans = bms_del_members(node->as_valid_subplans,
											  valid_asyncplans);

	/* 保存有效的异步子计划。 */
	node->as_valid_asyncplans = valid_asyncplans;
}
