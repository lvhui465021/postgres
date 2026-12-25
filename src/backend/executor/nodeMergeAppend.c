/*-------------------------------------------------------------------------
 *
 * nodeMergeAppend.c
 * 	  处理 MergeAppend 节点的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeMergeAppend.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecInitMergeAppend		- 初始化 MergeAppend 节点
 * 		ExecMergeAppend			- 从节点获取下一个元组
 * 		ExecEndMergeAppend		- 关闭 MergeAppend 节点
 * 		ExecReScanMergeAppend	- 重新扫描 MergeAppend 节点
 *
 * 	 说明
 * 		一个 MergeAppend 节点包含一个或多个子计划的列表。预期每个子计划都
 * 		按共同的排序键输出已排序的元组。MergeAppend 节点归并这些流，以生成
 * 		按相同方式排序的输出。
 *
 * 		MergeAppend 节点不使用其左子树和右子树，而是维护一个子计划列表，
 * 		因此典型的 MergeAppend 节点在计划树中看起来像这样：
 *
 * 				   ...
 * 				   /
 * 				MergeAppend---+------+------+--- nil
 * 				/	\		  |		 |		|
 * 			  nil	nil		 ...    ...    ...
 * 								 子计划
 */

#include "postgres.h"

#include "executor/executor.h"
#include "executor/execPartition.h"
#include "executor/nodeMergeAppend.h"
#include "lib/binaryheap.h"
#include "miscadmin.h"
#include "utils/sortsupport.h"

/*
 * 我们为堆数组中的每一项配备一个槽。我们使用 SlotNumber 来存储槽索引。
 * 这实际上并不提供任何形式上的类型安全，但它使代码更具自文档性。
 */
typedef int32 SlotNumber;

static TupleTableSlot *ExecMergeAppend(PlanState *pstate);
static int	heap_compare_slots(Datum a, Datum b, void *arg);


/* ----------------------------------------------------------------
 * 		ExecInitMergeAppend
 *
 * 		启动 MergeAppend 节点的所有子扫描。
 * ----------------------------------------------------------------
 */
MergeAppendState *
ExecInitMergeAppend(MergeAppend *node, EState *estate, int eflags)
{
	MergeAppendState *mergestate = makeNode(MergeAppendState);
	PlanState **mergeplanstates;
	const TupleTableSlotOps *mergeops;
	Bitmapset  *validsubplans;
	int			nplans;
	int			i,
				j;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 为我们的节点创建新的 MergeAppendState
	 */
	mergestate->ps.plan = (Plan *) node;
	mergestate->ps.state = estate;
	mergestate->ps.ExecProcNode = ExecMergeAppend;

	/* 如果启用了运行时分区剪枝，则现在进行设置 */
	if (node->part_prune_index >= 0)
	{
		PartitionPruneState *prunestate;

		/*
		 * 设置剪枝数据结构。这还会结合初始剪枝（如有）的结果，初始化待初始化的
		 * 子计划集合（validsubplans）。
		 */
		prunestate = ExecInitPartitionExecPruning(&mergestate->ps,
												  list_length(node->mergeplans),
												  node->part_prune_index,
												  node->apprelids,
												  &validsubplans);
		mergestate->ms_prune_state = prunestate;
		nplans = bms_num_members(validsubplans);

		/*
		 * 当不需要运行时剪枝且至少有一个子计划时，我们可以立即填充
		 * ms_valid_subplans，从而避免后续调用 ExecFindMatchingSubPlans。
		 */
		if (!prunestate->do_exec_prune && nplans > 0)
			mergestate->ms_valid_subplans = bms_add_range(NULL, 0, nplans - 1);
	}
	else
	{
		nplans = list_length(node->mergeplans);

		/*
		 * 当未启用运行时分区剪枝时，我们可以直接将所有子计划标记为有效；它们也
		 * 必须全部被初始化。
		 */
		Assert(nplans > 0);
		mergestate->ms_valid_subplans = validsubplans =
			bms_add_range(NULL, 0, nplans - 1);
		mergestate->ms_prune_state = NULL;
	}

	mergeplanstates = palloc_array(PlanState *, nplans);
	mergestate->mergeplans = mergeplanstates;
	mergestate->ms_nplans = nplans;

	mergestate->ms_slots = palloc0_array(TupleTableSlot *, nplans);
	mergestate->ms_heap = binaryheap_allocate(nplans, heap_compare_slots,
											  mergestate);

	/*
	 * 对每个要执行的有效计划调用 ExecInitNode，并将结果保存到
	 * mergeplanstates 数组中。
	 */
	j = 0;
	i = -1;
	while ((i = bms_next_member(validsubplans, i)) >= 0)
	{
		Plan	   *initNode = (Plan *) list_nth(node->mergeplans, i);

		mergeplanstates[j++] = ExecInitNode(initNode, estate, eflags);
	}

	/*
	 * 初始化 MergeAppend 的结果元组类型和槽。如果所有子计划都产生相同的固定
	 * 槽类型，我们可以使用该槽类型；否则创建一个虚拟槽。（注意，结果槽本身
	 * 仅用于在执行结束时返回空元组；真正的元组通过子节点自己的结果槽返回给
	 * 调用方。我们这里所做的是：如果 MergeAppend 只返回一种槽，则允许父计划
	 * 节点据此进行优化。）
	 */
	mergeops = ExecGetCommonSlotOps(mergeplanstates, j);
	if (mergeops != NULL)
	{
		ExecInitResultTupleSlotTL(&mergestate->ps, mergeops);
	}
	else
	{
		ExecInitResultTupleSlotTL(&mergestate->ps, &TTSOpsVirtual);
		/* 表明输出槽类型不是固定的 */
		mergestate->ps.resultopsset = true;
		mergestate->ps.resultopsfixed = false;
	}

	/*
	 * 杂项初始化
	 */
	mergestate->ps.ps_ProjInfo = NULL;

	/*
	 * 初始化排序键信息
	 */
	mergestate->ms_nkeys = node->numCols;
	mergestate->ms_sortkeys = palloc0_array(SortSupportData, node->numCols);

	for (i = 0; i < node->numCols; i++)
	{
		SortSupport sortKey = mergestate->ms_sortkeys + i;

		sortKey->ssup_cxt = CurrentMemoryContext;
		sortKey->ssup_collation = node->collations[i];
		sortKey->ssup_nulls_first = node->nullsFirst[i];
		sortKey->ssup_attno = node->sortColIdx[i];

		/*
		 * 执行缩写键（abbreviated key）转换并不可行，因为元组是按需拉入
		 * mergestate 的二叉堆中的。在元组被向上拉取时将其转换为缩写表示很可能会
		 * 适得其反，因此完全放弃这一额外优化。
		 */
		sortKey->abbreviate = false;

		PrepareSortSupportFromOrderingOp(node->sortOperators[i], sortKey);
	}

	/*
	 * 初始化以表明我们尚未运行子计划
	 */
	mergestate->ms_initialized = false;

	return mergestate;
}

/* ----------------------------------------------------------------
 * 	   ExecMergeAppend
 *
 * 		处理对多个子计划的迭代。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecMergeAppend(PlanState *pstate)
{
	MergeAppendState *node = castNode(MergeAppendState, pstate);
	TupleTableSlot *result;
	SlotNumber	i;

	CHECK_FOR_INTERRUPTS();

	if (!node->ms_initialized)
	{
		/* 如果所有子计划都已被剪枝，则无事可做 */
		if (node->ms_nplans == 0)
			return ExecClearTuple(node->ps.ps_ResultTupleSlot);

		/*
		 * 如果我们尚未确定有效子计划，则现在确定。如果禁用了运行时剪枝，有效
		 * 子计划将始终设为全部子计划。
		 */
		if (node->ms_valid_subplans == NULL)
			node->ms_valid_subplans =
				ExecFindMatchingSubPlans(node->ms_prune_state, false, NULL);

		/*
		 * 首次进入：从每个有效子计划中拉取第一个元组，并建立堆。
		 */
		i = -1;
		while ((i = bms_next_member(node->ms_valid_subplans, i)) >= 0)
		{
			node->ms_slots[i] = ExecProcNode(node->mergeplans[i]);
			if (!TupIsNull(node->ms_slots[i]))
				binaryheap_add_unordered(node->ms_heap, Int32GetDatum(i));
		}
		binaryheap_build(node->ms_heap);
		node->ms_initialized = true;
	}
	else
	{
		/*
		 * 否则，从上次返回元组的子计划中拉取下一个元组，并将该子计划索引重新
		 * 插入堆中，因为它现在与堆中现有元素的比较结果可能不同了。（我们也许
		 * 可以通过在上一次调用返回前做这件事来稍微简化逻辑，但最好在需要之前
		 * 不要提前拉取元组。）
		 */
		i = DatumGetInt32(binaryheap_first(node->ms_heap));
		node->ms_slots[i] = ExecProcNode(node->mergeplans[i]);
		if (!TupIsNull(node->ms_slots[i]))
			binaryheap_replace_first(node->ms_heap, Int32GetDatum(i));
		else
			(void) binaryheap_remove_first(node->ms_heap);
	}

	if (binaryheap_empty(node->ms_heap))
	{
		/* 所有子计划都已耗尽，堆也已空 */
		result = ExecClearTuple(node->ps.ps_ResultTupleSlot);
	}
	else
	{
		i = DatumGetInt32(binaryheap_first(node->ms_heap));
		result = node->ms_slots[i];
	}

	return result;
}

/*
 * 比较两个给定槽中的元组。
 */
static int32
heap_compare_slots(Datum a, Datum b, void *arg)
{
	MergeAppendState *node = (MergeAppendState *) arg;
	SlotNumber	slot1 = DatumGetInt32(a);
	SlotNumber	slot2 = DatumGetInt32(b);

	TupleTableSlot *s1 = node->ms_slots[slot1];
	TupleTableSlot *s2 = node->ms_slots[slot2];
	int			nkey;

	Assert(!TupIsNull(s1));
	Assert(!TupIsNull(s2));

	for (nkey = 0; nkey < node->ms_nkeys; nkey++)
	{
		SortSupport sortKey = node->ms_sortkeys + nkey;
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

/* ----------------------------------------------------------------
 * 		ExecEndMergeAppend
 *
 * 		关闭 MergeAppend 节点的子扫描。
 *
 * 		不返回任何有意义的值。
 * ----------------------------------------------------------------
 */
void
ExecEndMergeAppend(MergeAppendState *node)
{
	PlanState **mergeplans;
	int			nplans;
	int			i;

	/*
	 * 从节点获取信息
	 */
	mergeplans = node->mergeplans;
	nplans = node->ms_nplans;

	/*
	 * 关闭每一个子扫描
	 */
	for (i = 0; i < nplans; i++)
		ExecEndNode(mergeplans[i]);
}

void
ExecReScanMergeAppend(MergeAppendState *node)
{
	int			i;

	/*
	 * 如果剪枝表达式中使用的任何 PARAM_EXEC 参数发生了变化，那么我们最好
	 * 取消设置有效子计划，以便针对新的参数值重新选择它们。
	 */
	if (node->ms_prune_state &&
		bms_overlap(node->ps.chgParam,
					node->ms_prune_state->execparamids))
	{
		bms_free(node->ms_valid_subplans);
		node->ms_valid_subplans = NULL;
	}

	for (i = 0; i < node->ms_nplans; i++)
	{
		PlanState  *subnode = node->mergeplans[i];

		/*
		 * ExecReScan 不了解我的子计划，因此我必须自己发出参数变更信号。
		 */
		if (node->ps.chgParam != NULL)
			UpdateChangedParamSet(subnode, node->ps.chgParam);

		/*
		 * 如果子节点的 chgParam 不为空，则首次 ExecProcNode 会重新扫描该计划。
		 */
		if (subnode->chgParam == NULL)
			ExecReScan(subnode);
	}
	binaryheap_reset(node->ms_heap);
	node->ms_initialized = false;
}
