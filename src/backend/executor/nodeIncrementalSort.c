/*-------------------------------------------------------------------------
 *
 * nodeIncrementalSort.c
 * 	  处理关系增量排序的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeIncrementalSort.c
 *
 * DESCRIPTION
 *
 *	Incremental sort is an optimized variant of multikey sort for cases
 *	when the input is already sorted by a prefix of the sort keys.  For
 *	example when a sort by (key1, key2 ... keyN) is requested, and the
 *	input is already sorted by (key1, key2 ... keyM), M < N, we can
 *	divide the input into groups where keys (key1, ... keyM) are equal,
 *	and only sort on the remaining columns.
 *
 *	Consider the following example.  We have input tuples consisting of
 *	two integers (X, Y) already presorted by X, while it's required to
 *	sort them by both X and Y.  Let input tuples be following.
 *
 *	(1, 5)
 *	(1, 2)
 *	(2, 9)
 *	(2, 1)
 *	(2, 5)
 *	(3, 3)
 *	(3, 7)
 *
 *	An incremental sort algorithm would split the input into the following
 *	groups, which have equal X, and then sort them by Y individually:
 *
 *		(1, 5) (1, 2)
 *		(2, 9) (2, 1) (2, 5)
 *		(3, 3) (3, 7)
 *
 *	After sorting these groups and putting them altogether, we would get
 *	the following result which is sorted by X and Y, as requested:
 *
 *	(1, 2)
 *	(1, 5)
 *	(2, 1)
 *	(2, 5)
 *	(2, 9)
 *	(3, 3)
 *	(3, 7)
 *
 *	Incremental sort may be more efficient than plain sort, particularly
 *	on large datasets, as it reduces the amount of data to sort at once,
 *	making it more likely it fits into work_mem (eliminating the need to
 *	spill to disk).  But the main advantage of incremental sort is that
 *	it can start producing rows early, before sorting the whole dataset,
 *	which is a significant benefit especially for queries with LIMIT.
 *
 *	The algorithm we've implemented here is modified from the theoretical
 *	base described above by operating in two different modes:
 *	  - Fetching a minimum number of tuples without checking prefix key
 *	    group membership and sorting on all columns when safe.
 *	  - Fetching all tuples for a single prefix key group and sorting on
 *	    solely the unsorted columns.
 *	We always begin in the first mode, and employ a heuristic to switch
 *	into the second mode if we believe it's beneficial.
 *
 *	Sorting incrementally can potentially use less memory, avoid fetching
 *	and sorting all tuples in the dataset, and begin returning tuples before
 *	the entire result set is available.
 *
 *	The hybrid mode approach allows us to optimize for both very small
 *	groups (where the overhead of a new tuplesort is high) and very large
 *	groups (where we can lower cost by not having to sort on already sorted
 *	columns), albeit at some extra cost while switching between modes.
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "executor/execdebug.h"
#include "executor/nodeIncrementalSort.h"
#include "miscadmin.h"
#include "utils/lsyscache.h"
#include "utils/tuplesort.h"

/*
 * 我们需要将性能统计（instrumentation）信息存储在本地节点的排序信息中，
 * 或者对于并行工作进程，则存储在共享信息中（这避免了在每次性能统计调用
 * 时额外将信息从本地内存 memcpy 到共享内存）。此宏展开以选择正确的排序
 * 状态和分组信息。
 *
 * 参数：
 * - node：类型为 IncrementalSortState *
 * - groupName：词元 fullsort 或 prefixsort
 */
#define INSTRUMENT_SORT_GROUP(node, groupName) \
	do { \
		if ((node)->ss.ps.instrument != NULL) \
		{ \
			if ((node)->shared_info && (node)->am_worker) \
			{ \
				Assert(IsParallelWorker()); \
				Assert(ParallelWorkerNumber < (node)->shared_info->num_workers); \
				instrumentSortedGroup(&(node)->shared_info->sinfo[ParallelWorkerNumber].groupName##GroupInfo, \
									  (node)->groupName##_state); \
			} \
			else \
			{ \
				instrumentSortedGroup(&(node)->incsort_info.groupName##GroupInfo, \
									  (node)->groupName##_state); \
			} \
		} \
	} while (0)


/* ----------------------------------------------------------------
 * instrumentSortedGroup
 *
 * 由于增量排序处理（可能很多）排序批次，因此我们每次完成一个排序状态时
 * 都需要捕获 tuplesort 统计信息。这些汇总数据稍后用于 EXPLAIN ANALYZE
 * 输出。
 * ----------------------------------------------------------------
 */
static void
instrumentSortedGroup(IncrementalSortGroupInfo *groupInfo,
					  Tuplesortstate *sortState)
{
	TuplesortInstrumentation sort_instr;

	groupInfo->groupCount++;

	tuplesort_get_stats(sortState, &sort_instr);

	/* 计算使用过的总内存/磁盘空间以及最大内存/磁盘空间。 */
	switch (sort_instr.spaceType)
	{
		case SORT_SPACE_TYPE_DISK:
			groupInfo->totalDiskSpaceUsed += sort_instr.spaceUsed;
			if (sort_instr.spaceUsed > groupInfo->maxDiskSpaceUsed)
				groupInfo->maxDiskSpaceUsed = sort_instr.spaceUsed;

			break;
		case SORT_SPACE_TYPE_MEMORY:
			groupInfo->totalMemorySpaceUsed += sort_instr.spaceUsed;
			if (sort_instr.spaceUsed > groupInfo->maxMemorySpaceUsed)
				groupInfo->maxMemorySpaceUsed = sort_instr.spaceUsed;

			break;
	}

	/* 跟踪使用过的每种排序方法。 */
	groupInfo->sortMethods |= sort_instr.sortMethod;
}

/* ----------------------------------------------------------------
 * preparePresortedCols
 *
 * 准备 presorted_keys 比较所需的信息。
 * ----------------------------------------------------------------
 */
static void
preparePresortedCols(IncrementalSortState *node)
{
	IncrementalSort *plannode = castNode(IncrementalSort, node->ss.ps.plan);

	node->presorted_keys =
		(PresortedKeyData *) palloc(plannode->nPresortedCols *
									sizeof(PresortedKeyData));

	/* 预先缓存每个预排序键的比较函数。 */
	for (int i = 0; i < plannode->nPresortedCols; i++)
	{
		Oid			equalityOp,
					equalityFunc;
		PresortedKeyData *key;

		key = &node->presorted_keys[i];
		key->attno = plannode->sort.sortColIdx[i];

		equalityOp = get_equality_op_for_ordering_op(plannode->sort.sortOperators[i],
													 NULL);
		if (!OidIsValid(equalityOp))
			elog(ERROR, "missing equality operator for ordering operator %u",
				 plannode->sort.sortOperators[i]);

		equalityFunc = get_opcode(equalityOp);
		if (!OidIsValid(equalityFunc))
			elog(ERROR, "missing function for operator %u", equalityOp);

		/* 查找比较函数 */
		fmgr_info_cxt(equalityFunc, &key->flinfo, CurrentMemoryContext);

		/* 我们可以只初始化一次 callinfo 并复用它 */
		key->fcinfo = palloc0(SizeForFunctionCallInfo(2));
		InitFunctionCallInfoData(*key->fcinfo, &key->flinfo, 2,
								 plannode->sort.collations[i], NULL, NULL);
		key->fcinfo->args[0].isnull = false;
		key->fcinfo->args[1].isnull = false;
	}
}

/* ----------------------------------------------------------------
 * isCurrentGroup
 *
 * 通过将预排序列值与当前分组的枢轴（pivot）元组进行比较，检查给定元组
 * 是否属于当前排序分组。
 * ----------------------------------------------------------------
 */
static bool
isCurrentGroup(IncrementalSortState *node, TupleTableSlot *pivot, TupleTableSlot *tuple)
{
	int			nPresortedCols;

	nPresortedCols = castNode(IncrementalSort, node->ss.ps.plan)->nPresortedCols;

	/*
	 * 输入已按 (0, ... n) 键排序，这意味着尾部的键更有可能发生变化。因此
	 * 我们从最后一个预排序列开始比较，以便尽早检测到不相等并最小化函数调用
	 * 次数。
	 */
	for (int i = nPresortedCols - 1; i >= 0; i--)
	{
		Datum		datumA,
					datumB,
					result;
		bool		isnullA,
					isnullB;
		AttrNumber	attno = node->presorted_keys[i].attno;
		PresortedKeyData *key;

		datumA = slot_getattr(pivot, attno, &isnullA);
		datumB = slot_getattr(tuple, attno, &isnullB);

		/* 针对 NULL 与 NULL 比较的特殊情况，否则使用标准比较 */
		if (isnullA || isnullB)
		{
			if (isnullA == isnullB)
				continue;
			else
				return false;
		}

		key = &node->presorted_keys[i];

		key->fcinfo->args[0].value = datumA;
		key->fcinfo->args[1].value = datumB;

		/* 仅为谨慎起见，每次都重置 isnull */
		key->fcinfo->isnull = false;

		result = FunctionCallInvoke(key->fcinfo);

		/* 检查是否返回空值结果，因为调用方显然不期望空值 */
		if (key->fcinfo->isnull)
			elog(ERROR, "function %u returned NULL", key->flinfo.fn_oid);

		if (!DatumGetBool(result))
			return false;
	}
	return true;
}

/* ----------------------------------------------------------------
 * switchToPresortedPrefixMode
 *
 * 当我们确定可能遇到了所有元组都具有相同预排序前缀值的大批次时，希望通过
 * 仅按未排序的后缀键排序来优化 tuplesort。
 *
 * 问题是我们已经在另一个配置为按所有列排序的 tuplesort 中累积了若干元组
 * （假设可能存在不止一个前缀键分组）。因此，要切换到预排序前缀模式，我们
 * 必须回过头检查已经累积的所有元组，以验证它们是否都属于同一个前缀键分组，
 * 然后才能仅按未排序的后缀键对它们进行排序。
 *
 * 虽然已获取的所有元组很可能都属于同一个前缀分组，但我们还必须处理在大
 * 前缀键分组之前至少存在一个不同前缀键分组的可能性。
 * ----------------------------------------------------------------
 */
static void
switchToPresortedPrefixMode(PlanState *pstate)
{
	IncrementalSortState *node = castNode(IncrementalSortState, pstate);
	ScanDirection dir;
	int64		nTuples;
	TupleDesc	tupDesc;
	PlanState  *outerNode;
	IncrementalSort *plannode = castNode(IncrementalSort, node->ss.ps.plan);

	dir = node->ss.ps.state->es_direction;
	outerNode = outerPlanState(node);
	tupDesc = ExecGetResultType(outerNode);

	/* 首次经过时配置前缀排序状态。 */
	if (node->prefixsort_state == NULL)
	{
		Tuplesortstate *prefixsort_state;
		int			nPresortedCols = plannode->nPresortedCols;

		/*
		 * 假设前缀列全都相等，因此只需按剩余列排序，从而优化排序。
		 */
		prefixsort_state = tuplesort_begin_heap(tupDesc,
												plannode->sort.numCols - nPresortedCols,
												&(plannode->sort.sortColIdx[nPresortedCols]),
												&(plannode->sort.sortOperators[nPresortedCols]),
												&(plannode->sort.collations[nPresortedCols]),
												&(plannode->sort.nullsFirst[nPresortedCols]),
												work_mem,
												NULL,
												node->bounded ? TUPLESORT_ALLOWBOUNDED : TUPLESORT_NONE);
		node->prefixsort_state = prefixsort_state;
	}
	else
	{
		/* 下一组预排序数据 */
		tuplesort_reset(node->prefixsort_state);
	}

	/*
	 * 如果当前节点有界（bound），则大型前缀键分组很可能会受益于有界排序，
	 * 因此配置 tuplesort 以允许该优化。
	 */
	if (node->bounded)
	{
		SO1_printf("Setting bound on presorted prefix tuplesort to: " INT64_FORMAT "\n",
				   node->bound - node->bound_Done);
		tuplesort_set_bound(node->prefixsort_state,
							node->bound - node->bound_Done);
	}

	/*
	 * 将尽可能多的元组（即属于同一前缀键分组的元组）从全量排序状态复制到
	 * 前缀排序状态。
	 */
	for (nTuples = 0; nTuples < node->n_fullsort_remaining; nTuples++)
	{
		/*
		 * 当我们在全量排序 tuplesort 内部遇到多个前缀键分组时，必须将上一次读取
		 * 的元组结转到下一批。
		 */
		if (nTuples == 0 && !TupIsNull(node->transfer_tuple))
		{
			tuplesort_puttupleslot(node->prefixsort_state, node->transfer_tuple);
			/* 结转的元组是我们新的分组枢轴元组。 */
			ExecCopySlot(node->group_pivot, node->transfer_tuple);
		}
		else
		{
			tuplesort_gettupleslot(node->fullsort_state,
								   ScanDirectionIsForward(dir),
								   false, node->transfer_tuple, NULL);

			/*
			 * 如果这是我们第一次进入循环，就需要将获取的第一个元组保存为新的分组枢轴。
			 */
			if (TupIsNull(node->group_pivot))
				ExecCopySlot(node->group_pivot, node->transfer_tuple);

			if (isCurrentGroup(node, node->group_pivot, node->transfer_tuple))
			{
				tuplesort_puttupleslot(node->prefixsort_state, node->transfer_tuple);
			}
			else
			{
				/*
				 * 该元组不属于当前批次，因此需要将其结转到从全量排序 tuplesort 转入
				 * 预排序前缀 tuplesort 的下一批元组中。我们实际上不必做什么特殊操作来
				 * 保存该元组，因为我们已将其加载到 node->transfer_tuple 槽中；尽管该槽
				 * 指向全量排序 tuplesort 内部的内存，但无论如何，在将其中的元组完全转出
				 * 之前我们不能重置该 tuplesort，因此此引用是安全的。不过，由于我们已完成
				 * 当前前缀键分组，确实需要重置分组枢轴元组。
				 */
				ExecClearTuple(node->group_pivot);

				/* 提前跳出 for 循环 */
				break;
			}
		}
	}

	/*
	 * 跟踪全量排序批次中还剩多少元组，以便我们知道在处理我们认为遇到的单个
	 * 大型前缀键分组中的剩余元组之前，是否需要先排序多个前缀键分组。
	 */
	SO1_printf("Moving " INT64_FORMAT " tuples to presorted prefix tuplesort\n", nTuples);
	node->n_fullsort_remaining -= nTuples;
	SO1_printf("Setting n_fullsort_remaining to " INT64_FORMAT "\n", node->n_fullsort_remaining);

	if (node->n_fullsort_remaining == 0)
	{
		/*
		 * 我们发现全量排序批次中剩余的所有元组都属于同一个前缀键分组，并已将这些
		 * 元组全部移入预排序前缀 tuplesort。我们还不知道是否已找到当前前缀键
		 * 分组的最后一个元组，因此保存我们的枢轴比较元组，并继续从 outer 执行
		 * 节点获取元组以加载到预排序前缀 tuplesort 中。
		 */
		ExecCopySlot(node->group_pivot, node->transfer_tuple);
		SO_printf("Setting execution_status to INCSORT_LOADPREFIXSORT (switchToPresortedPrefixMode)\n");
		node->execution_status = INCSORT_LOADPREFIXSORT;

		/*
		 * 确保清空 transfer 元组槽，以免下次遇到大型前缀键分组时错误地认为我们
		 * 有从上一个分组结转过来的元组。
		 */
		ExecClearTuple(node->transfer_tuple);
	}
	else
	{
		/*
		 * 我们完成了一个分组，但尚未消耗完来自全量排序状态的所有元组，因此我们
		 * 将排序此批次，让 outer 节点读出所有这些元组，然后再回来查找下一批。
		 */
		SO1_printf("Sorting presorted prefix tuplesort with " INT64_FORMAT " tuples\n", nTuples);
		tuplesort_performsort(node->prefixsort_state);

		INSTRUMENT_SORT_GROUP(node, prefixsort);

		if (node->bounded)
		{
			/*
			 * 如果当前节点有界（bound），且我们已经排序了 n 个元组，那么剩余的有效
			 * 上界为（原始上界 - n），因此存储当前已处理元组数，以便在配置排序上界时
			 * 使用。
			 */
			SO2_printf("Changing bound_Done from " INT64_FORMAT " to " INT64_FORMAT "\n",
					   Min(node->bound, node->bound_Done + nTuples), node->bound_Done);
			node->bound_Done = Min(node->bound, node->bound_Done + nTuples);
		}

		SO_printf("Setting execution_status to INCSORT_READPREFIXSORT  (switchToPresortedPrefixMode)\n");
		node->execution_status = INCSORT_READPREFIXSORT;
	}
}

/*
 * 用 tuplesort 排序许多小分组是低效的。为了解决这个问题，直到当前分组
 * 至少包含 DEFAULT_MIN_GROUP_SIZE 个元组时我们才开始新分组（不幸的是，
 * 这也意味着我们不能假设小组元组全都具有相同的前缀键）。当我们有一个小于
 * DEFAULT_MIN_GROUP_SIZE 的上界时，一旦满足上界我们就开始寻找新分组，
 * 以避免获取超过绝对必要的元组。
 */
#define DEFAULT_MIN_GROUP_SIZE 32

/*
 * 虽然我们通过直到达到最少元组数才开始前缀键比较来优化了小前缀键分组，
 * 但我们不希望这种优化使我们失去 "能够假设一大组元组已按前缀键完全预
 * 排序" 的好处。因此，我们使用 DEFAULT_MAX_FULL_SORT_GROUP_SIZE 阈值
 * 作为启发式判定，以确定何时认为遇到了大分组；如果到达该阈值仍未发现新
 * 的前缀键分组，就转换到预排序前缀键模式。
 */
#define DEFAULT_MAX_FULL_SORT_GROUP_SIZE (2 * DEFAULT_MIN_GROUP_SIZE)

/* ----------------------------------------------------------------
 * 		ExecIncrementalSort
 *
 * 		假设 outer 子树返回的元组已按目标排序列的某个前缀预排序，执行
 * 		增量排序。
 *
 * 		前提条件：
 * 		  -- 无。
 *
 * 		初始状态：
 * 		  -- outer 子节点已准备好返回第一个元组。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecIncrementalSort(PlanState *pstate)
{
	IncrementalSortState *node = castNode(IncrementalSortState, pstate);
	EState	   *estate;
	ScanDirection dir;
	Tuplesortstate *read_sortstate;
	Tuplesortstate *fullsort_state;
	TupleTableSlot *slot;
	IncrementalSort *plannode = (IncrementalSort *) node->ss.ps.plan;
	PlanState  *outerNode;
	TupleDesc	tupDesc;
	int64		nTuples = 0;
	int64		minGroupSize;

	CHECK_FOR_INTERRUPTS();

	estate = node->ss.ps.state;
	dir = estate->es_direction;
	fullsort_state = node->fullsort_state;

	/*
	 * 如果之前的迭代已经排序了一个批次，那么在转入其他执行状态之前，我们
	 * 需要检查该批次中是否还有剩余元组可以返回。
	 */
	if (node->execution_status == INCSORT_READFULLSORT
		|| node->execution_status == INCSORT_READPREFIXSORT)
	{
		/*
		 * 如果可用，从当前已排序分组集合返回下一个元组。
		 */
		read_sortstate = node->execution_status == INCSORT_READFULLSORT ?
			fullsort_state : node->prefixsort_state;
		slot = node->ss.ps.ps_ResultTupleSlot;

		/*
		 * 我们必须在检查 outerNodeDone 之前从 tuplesort 填充该槽，因为如果没有
		 * 更多剩余元组，它会将槽设为 NULL。如果 tuplesort 为空，但我们也没有
		 * 更多可从 outer 节点获取用于排序的元组，则 outerNodeDone 会已被设置，
		 * 此时我们将向调用方返回那个现在为空的槽。
		 */
		if (tuplesort_gettupleslot(read_sortstate, ScanDirectionIsForward(dir),
								   false, slot, NULL) || node->outerNodeDone)

			/*
			 * 注意：虽然没有直接针对 node->outerNodeDone 检查的良好测试用例，但对
			 * 任何 "outer 节点在尝试获取过多元组时会失败" 的计划，我们都需要此检查。
			 */
			return slot;
		else if (node->n_fullsort_remaining > 0)
		{
			/*
			 * 当我们转换到预排序前缀模式时，可能已在全量排序 tuplesort 中累积了
			 * 至少一个额外的前缀键分组。首次调用 switchToPresortedPrefixMode() 会
			 * 拉出其中第一个分组，且我们已将这些元组返回给父节点；但如果此时全量
			 * 排序状态中仍有剩余元组（即 n_fullsort_remaining > 0），我们就需要
			 * 重新执行前缀模式转换函数以拉出下一个前缀键分组。
			 */
			SO1_printf("Re-calling switchToPresortedPrefixMode() because n_fullsort_remaining is > 0 (" INT64_FORMAT ")\n",
					   node->n_fullsort_remaining);
			switchToPresortedPrefixMode(pstate);
		}
		else
		{
			/*
			 * 如果我们没有任何已排序元组可供读取，且当前未正在转换到预排序前缀排序
			 * 模式，那么就该通过在全量排序状态中构建一个新分组来重新开始整个过程。
			 */
			SO_printf("Setting execution_status to INCSORT_LOADFULLSORT (n_fullsort_remaining > 0)\n");
			node->execution_status = INCSORT_LOADFULLSORT;
		}
	}

	/*
	 * 在创建已排序数据时，沿前向扫描子计划。
	 */
	estate->es_direction = ForwardScanDirection;

	outerNode = outerPlanState(node);
	tupDesc = ExecGetResultType(outerNode);

	/* 将元组加载到全量排序状态中。 */
	if (node->execution_status == INCSORT_LOADFULLSORT)
	{
		/*
		 * 初始化排序结构。
		 */
		if (fullsort_state == NULL)
		{
			/*
			 * 为 isCurrentGroup() 初始化预排序列支持结构。将此操作与全量排序状态的
			 * 初始初始化（而不是前缀排序状态）一起执行是正确的，因为我们总是先加载
			 * 全量排序状态。
			 */
			preparePresortedCols(node);

			/*
			 * 由于我们通过排序前累积最少数量的元组来优化小前缀键分组，因此无法假设
			 * 一组元组全都具有相同的前缀键值。故而我们将全量排序 tuplesort 设置为
			 * 按所有请求的排序键进行排序。
			 */
			fullsort_state = tuplesort_begin_heap(tupDesc,
												  plannode->sort.numCols,
												  plannode->sort.sortColIdx,
												  plannode->sort.sortOperators,
												  plannode->sort.collations,
												  plannode->sort.nullsFirst,
												  work_mem,
												  NULL,
												  node->bounded ?
												  TUPLESORT_ALLOWBOUNDED :
												  TUPLESORT_NONE);
			node->fullsort_state = fullsort_state;
		}
		else
		{
			/* 为下一批重置排序。 */
			tuplesort_reset(fullsort_state);
		}

		/*
		 * 如果有界，计算剩余元组数，并相应配置有界排序和最小分组大小。
		 */
		if (node->bounded)
		{
			int64		currentBound = node->bound - node->bound_Done;

			/*
			 * 有界排序对全量排序模式不太可能是有用的优化，因为我们将全量排序模式
			 * 限制在相对较少的元组数内，而且 tuplesort 除非达到 (2 * bound) 个元组，
			 * 否则本来也不会切换到 Top-N 堆排序。
			 */
			if (currentBound < DEFAULT_MIN_GROUP_SIZE)
				tuplesort_set_bound(fullsort_state, currentBound);

			minGroupSize = Min(DEFAULT_MIN_GROUP_SIZE, currentBound);
		}
		else
			minGroupSize = DEFAULT_MIN_GROUP_SIZE;

		/*
		 * 因为我们必须读取下一个元组才能发现已遇到新的前缀键分组，所以在后续
		 * 分组中，我们必须在从 outer 节点读取任何新元组之前，在此处结转那个额外
		 * 的元组并将其添加到新分组的排序中。
		 */
		if (!TupIsNull(node->group_pivot))
		{
			tuplesort_puttupleslot(fullsort_state, node->group_pivot);
			nTuples++;

			/*
			 * 我们正处于全量排序模式，正在累积最少数量的元组，尚未检查前缀键相等性，
			 * 因此不能假设分组枢轴元组保持不变——除非使用的最小分组大小为 1，那种
			 * 情况下枢轴显然仍然是枢轴。
			 */
			if (nTuples != minGroupSize)
				ExecClearTuple(node->group_pivot);
		}


		/*
		 * 在当前运行模式下，尽可能多地从 outer 节点拉取元组。
		 */
		for (;;)
		{
			slot = ExecProcNode(outerNode);

			/*
			 * 如果 outer 节点无法再提供任何元组，我们就可以对当前分组排序并返回这些
			 * 元组。
			 */
			if (TupIsNull(slot))
			{
				/*
				 * 我们稍后需要知道 outer 节点是否已完成，以便区分 "完成了一个批次" 和
				 * "完成了整个节点"。
				 */
				node->outerNodeDone = true;

				SO1_printf("Sorting fullsort with " INT64_FORMAT " tuples\n", nTuples);
				tuplesort_performsort(fullsort_state);

				INSTRUMENT_SORT_GROUP(node, fullsort);

				SO_printf("Setting execution_status to INCSORT_READFULLSORT (final tuple)\n");
				node->execution_status = INCSORT_READFULLSORT;
				break;
			}

			/* 累积下一组预排序元组。 */
			if (nTuples < minGroupSize)
			{
				/*
				 * 如果尚未达到目标最小分组大小，就无需费心检查是否属于当前前缀分组，
				 * 因为此时我们假设将对该批次进行全量排序，以避免大量非常小（从而低效）
				 * 的排序。
				 */
				tuplesort_puttupleslot(fullsort_state, slot);
				nTuples++;

				/*
				 * 如果已达到最小分组大小，就需要将最近读取的元组存为枢轴。
				 */
				if (nTuples == minGroupSize)
					ExecCopySlot(node->group_pivot, slot);
			}
			else
			{
				/*
				 * 如果已累积了足够多的元组以达到最小分组大小，我们就需要将任何额外元组
				 * 与枢轴元组进行比较，以查看是否到达了该前缀键分组的末尾。只有发现前缀
				 * 键发生变化后，我们才能保证已累积元组的排序稳定性。
				 */
				if (isCurrentGroup(node, node->group_pivot, slot))
				{
					/*
					 * 只要前缀键与枢轴元组匹配，就将元组加载到 tuplesort 中。
					 */
					tuplesort_puttupleslot(fullsort_state, slot);
					nTuples++;
				}
				else
				{
					/*
					 * 由于获取到的元组不属于当前前缀键分组，我们不想将其作为当前批次的一
					 * 部分进行排序。相反，我们使用 group_pivot 槽将其结转到下一批（尽管
					 * 实际上不会将其视为分组枢轴）。
					 */
					ExecCopySlot(node->group_pivot, slot);

					if (node->bounded)
					{
						/*
						 * 如果当前节点有界（bound），且我们已经排序了 n 个元组，那么剩余的有效
						 * 上界为（原始上界 - n），因此存储当前已处理元组数，供稍后配置排序状态
						 * 的上界时使用。
						 */
						SO2_printf("Changing bound_Done from " INT64_FORMAT " to " INT64_FORMAT "\n",
								   node->bound_Done,
								   Min(node->bound, node->bound_Done + nTuples));
						node->bound_Done = Min(node->bound, node->bound_Done + nTuples);
					}

					/*
					 * 一旦发现前缀键发生变化，我们就可以完成排序并切换模式以读出已排序的
					 * 元组。
					 */
					SO1_printf("Sorting fullsort tuplesort with " INT64_FORMAT " tuples\n",
							   nTuples);
					tuplesort_performsort(fullsort_state);

					INSTRUMENT_SORT_GROUP(node, fullsort);

					SO_printf("Setting execution_status to INCSORT_READFULLSORT (found end of group)\n");
					node->execution_status = INCSORT_READFULLSORT;
					break;
				}
			}

			/*
			 * 除非已经切换到从全量排序状态读取的模式，否则我们假设已读取至少
			 * DEFAULT_MAX_FULL_SORT_GROUP_SIZE 个元组意味着很可能正在处理一个所有
			 * 元组都具有相等前缀键的大分组（但尚未找到该前缀键分组的最后一个元组），
			 * 因此需要转换到预排序前缀模式。
			 */
			if (nTuples > DEFAULT_MAX_FULL_SORT_GROUP_SIZE &&
				node->execution_status != INCSORT_READFULLSORT)
			{
				/*
				 * 我们存储的分组枢轴已经被放入 tuplesort 中；我们不想将其结转。由于尚未
				 * 找到前缀键分组的末尾，似乎应该保留它，但实际上我们不知道全量排序状态
				 * 中可能包含多少个前缀键分组，因此我们将让模式转换函数替我们管理此状态。
				 */
				ExecClearTuple(node->group_pivot);

				/*
				 * 遗憾的是，tuplesort API 不提供在未执行排序的情况下取回元组的方法，
				 * 因此即使我们在将它们转入预排序前缀 tuplesort 时完全可以依赖 FIFO
				 * 取回语义，也仍然执行这次排序。
				 */
				SO1_printf("Sorting fullsort tuplesort with " INT64_FORMAT " tuples\n", nTuples);
				tuplesort_performsort(fullsort_state);

				INSTRUMENT_SORT_GROUP(node, fullsort);

				/*
				 * 如果全量排序 tuplesort 恰好切换到了 Top-N 堆排序模式，那么我们将只能
				 * 取回 currentBound 个元组（因为 tuplesort 只会保留前 n 个元组）。尽管
				 * 尚未完成当前前缀键分组的获取，这样做仍是安全的，因为 "丢失" 的元组
				 * 排序结果已经在保留元组的 "后面"，而且契约已经保证我们不需要超过
				 * currentBound 个元组。
				 */
				if (tuplesort_used_bound(node->fullsort_state))
				{
					int64		currentBound = node->bound - node->bound_Done;

					SO2_printf("Read " INT64_FORMAT " tuples, but setting to " INT64_FORMAT " because we used bounded sort\n",
							   nTuples, Min(currentBound, nTuples));
					nTuples = Min(currentBound, nTuples);
				}

				SO1_printf("Setting n_fullsort_remaining to " INT64_FORMAT " and calling switchToPresortedPrefixMode()\n",
						   nTuples);

				/*
				 * 全量排序状态中可能存在多个前缀键分组，因此模式转换函数需要知道它需要
				 * 从全量排序转移到预排序前缀排序。
				 */
				node->n_fullsort_remaining = nTuples;

				/* 将元组转移到预排序前缀 tuplesort。 */
				switchToPresortedPrefixMode(pstate);

				/*
				 * 既然我们知道有元组要移动到预排序前缀 tuplesort，我们就知道：除非该
				 * 转换已验证所有元组都属于同一个前缀键分组（那种情况下可以直接继续向
				 * 该 tuplesort 加载元组），否则此处应该有一个元组可供返回。
				 *
				 * 无论哪种情况，switchToPresortedPrefixMode() 都应已设置了适当的执行
				 * 状态，因此我们可以此处跳出循环，让对应的路径开始执行。
				 */
				break;
			}
		}
	}

	if (node->execution_status == INCSORT_LOADPREFIXSORT)
	{
		/*
		 * 只有在模式转换函数确认全量排序状态中的所有剩余元组都具有相同前缀并已
		 * 将这些元组移至前缀排序状态后，我们才会进入此状态。该函数还设置了分组
		 * 枢轴元组（它不需要结转；它已经被放入前缀排序状态中）。
		 */
		Assert(!TupIsNull(node->group_pivot));

		/*
		 * 从 outer 节点读取元组并加载到前缀排序状态中，直到遇到前缀键与当前
		 * group_pivot 元组不匹配的元组，因为在收集完匹配这些前缀键的全部元组
		 * 之前，我们无法保证排序稳定性。
		 */
		for (;;)
		{
			slot = ExecProcNode(outerNode);

			/*
			 * 如果已耗尽来自 outer 节点的元组，则前缀排序状态的加载已完成。
			 */
			if (TupIsNull(slot))
			{
				/*
				 * 我们稍后需要知道 outer 节点是否已完成，以便区分 "完成了一个批次" 和
				 * "完成了整个节点"。
				 */
				node->outerNodeDone = true;
				break;
			}

			/*
			 * 如果元组的前缀键与枢轴元组匹配，说明尚未结束，可以将其加载到前缀排序
			 * 状态中。如果不匹配，我们不想将其作为当前批次的一部分进行排序；相反，
			 * 我们使用 group_pivot 槽将其结转到下一批（尽管实际上不会将其视为分组
			 * 枢轴）。
			 */
			if (isCurrentGroup(node, node->group_pivot, slot))
			{
				tuplesort_puttupleslot(node->prefixsort_state, slot);
				nTuples++;
			}
			else
			{
				ExecCopySlot(node->group_pivot, slot);
				break;
			}
		}

		/*
		 * 执行排序，并开始将元组返回给父计划节点。
		 */
		SO1_printf("Sorting presorted prefix tuplesort with " INT64_FORMAT " tuples\n", nTuples);
		tuplesort_performsort(node->prefixsort_state);

		INSTRUMENT_SORT_GROUP(node, prefixsort);

		SO_printf("Setting execution_status to INCSORT_READPREFIXSORT (found end of group)\n");
		node->execution_status = INCSORT_READPREFIXSORT;

		if (node->bounded)
		{
			/*
			 * 如果当前节点有界（bound），且我们已经排序了 n 个元组，那么剩余的有效
			 * 上界为（原始上界 - n），因此存储当前已处理元组数，以便在配置排序上界时
			 * 使用。
			 */
			SO2_printf("Changing bound_Done from " INT64_FORMAT " to " INT64_FORMAT "\n",
					   node->bound_Done,
					   Min(node->bound, node->bound_Done + nTuples));
			node->bound_Done = Min(node->bound, node->bound_Done + nTuples);
		}
	}

	/* 恢复为用户指定的方向。 */
	estate->es_direction = dir;

	/*
	 * 从 tuplesort 获取第一个或下一个元组。如果没有更多元组则返回 NULL。
	 */
	read_sortstate = node->execution_status == INCSORT_READFULLSORT ?
		fullsort_state : node->prefixsort_state;
	slot = node->ss.ps.ps_ResultTupleSlot;
	(void) tuplesort_gettupleslot(read_sortstate, ScanDirectionIsForward(dir),
								  false, slot, NULL);
	return slot;
}

/* ----------------------------------------------------------------
 * 		ExecInitIncrementalSort
 *
 * 		为规划器生成的排序节点创建运行时状态信息，并初始化其 outer 子树。
 * ----------------------------------------------------------------
 */
IncrementalSortState *
ExecInitIncrementalSort(IncrementalSort *node, EState *estate, int eflags)
{
	IncrementalSortState *incrsortstate;

	SO_printf("ExecInitIncrementalSort: initializing sort node\n");

	/*
	 * 增量排序不能与 EXEC_FLAG_BACKWARD 或 EXEC_FLAG_MARK 一起使用，因为
	 * 当前排序状态仅包含一个排序批次，而不是完整结果集。
	 */
	Assert((eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)) == 0);

	/* 初始化状态结构体。 */
	incrsortstate = makeNode(IncrementalSortState);
	incrsortstate->ss.ps.plan = (Plan *) node;
	incrsortstate->ss.ps.state = estate;
	incrsortstate->ss.ps.ExecProcNode = ExecIncrementalSort;

	incrsortstate->execution_status = INCSORT_LOADFULLSORT;
	incrsortstate->bounded = false;
	incrsortstate->outerNodeDone = false;
	incrsortstate->bound_Done = 0;
	incrsortstate->fullsort_state = NULL;
	incrsortstate->prefixsort_state = NULL;
	incrsortstate->group_pivot = NULL;
	incrsortstate->transfer_tuple = NULL;
	incrsortstate->n_fullsort_remaining = 0;
	incrsortstate->presorted_keys = NULL;

	if (incrsortstate->ss.ps.instrument != NULL)
	{
		IncrementalSortGroupInfo *fullsortGroupInfo =
			&incrsortstate->incsort_info.fullsortGroupInfo;
		IncrementalSortGroupInfo *prefixsortGroupInfo =
			&incrsortstate->incsort_info.prefixsortGroupInfo;

		fullsortGroupInfo->groupCount = 0;
		fullsortGroupInfo->maxDiskSpaceUsed = 0;
		fullsortGroupInfo->totalDiskSpaceUsed = 0;
		fullsortGroupInfo->maxMemorySpaceUsed = 0;
		fullsortGroupInfo->totalMemorySpaceUsed = 0;
		fullsortGroupInfo->sortMethods = 0;
		prefixsortGroupInfo->groupCount = 0;
		prefixsortGroupInfo->maxDiskSpaceUsed = 0;
		prefixsortGroupInfo->totalDiskSpaceUsed = 0;
		prefixsortGroupInfo->maxMemorySpaceUsed = 0;
		prefixsortGroupInfo->totalMemorySpaceUsed = 0;
		prefixsortGroupInfo->sortMethods = 0;
	}

	/*
	 * 杂项初始化
	 *
	 * 排序节点不初始化它们的 ExprContext，因为它们从不调用 ExecQual 或
	 * ExecProject。
	 */

	/*
	 * 初始化子节点。
	 *
	 * 增量排序不支持反向扫描和 mark/restore，因此我们在此不费事从 eflags
	 * 中移除这些标志。我们允许传入 REWIND 标志，因为尽管增量排序无法使用它，
	 * 但子节点或许能做一些更有用的事情。
	 */
	outerPlanState(incrsortstate) = ExecInitNode(outerPlan(node), estate, eflags);

	/*
	 * 初始化扫描槽和类型。
	 */
	ExecCreateScanSlotFromOuterPlan(estate, &incrsortstate->ss, &TTSOpsMinimalTuple);

	/*
	 * 初始化返回槽和类型。无需初始化投影信息，因为我们不执行任何投影。
	 */
	ExecInitResultTupleSlotTL(&incrsortstate->ss.ps, &TTSOpsMinimalTuple);
	incrsortstate->ss.ps.ps_ProjInfo = NULL;

	/*
	 * 初始化独立的槽，用于存储前缀键枢轴元组以及将元组从一个批次结转到
	 * 下一批。
	 */
	incrsortstate->group_pivot =
		MakeSingleTupleTableSlot(ExecGetResultType(outerPlanState(incrsortstate)),
								 &TTSOpsMinimalTuple);
	incrsortstate->transfer_tuple =
		MakeSingleTupleTableSlot(ExecGetResultType(outerPlanState(incrsortstate)),
								 &TTSOpsMinimalTuple);

	SO_printf("ExecInitIncrementalSort: sort node initialized\n");

	return incrsortstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndIncrementalSort(node) —— 结束增量排序
 * ----------------------------------------------------------------
 */
void
ExecEndIncrementalSort(IncrementalSortState *node)
{
	SO_printf("ExecEndIncrementalSort: shutting down sort node\n");

	ExecDropSingleTupleTableSlot(node->group_pivot);
	ExecDropSingleTupleTableSlot(node->transfer_tuple);

	/*
	 * 释放 tuplesort 资源。
	 */
	if (node->fullsort_state != NULL)
	{
		tuplesort_end(node->fullsort_state);
		node->fullsort_state = NULL;
	}
	if (node->prefixsort_state != NULL)
	{
		tuplesort_end(node->prefixsort_state);
		node->prefixsort_state = NULL;
	}

	/*
	 * 关闭子计划。
	 */
	ExecEndNode(outerPlanState(node));

	SO_printf("ExecEndIncrementalSort: sort node shutdown\n");
}

void
ExecReScanIncrementalSort(IncrementalSortState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	/*
	 * 即使参数没有变化（例如回退），增量排序也不支持高效的重新扫描，因为与
	 * 常规排序不同，我们不会在全量排序中一次性存储所有元组。
	 *
	 * 因此，即使设置了 EXEC_FLAG_REWIND，我们也只是重置所有状态，并与子节点
	 * 一起重新执行排序。增量排序本身做不了更聪明的事，但也许子节点可以。
	 *
	 * 理论上，如果我们只在全量排序中填充了一个批次（且尚未为新批次重置它），
	 * 就可以高效地回退；但这种情况似乎过于狭窄，目前不值得特殊处理。
	 */

	/* 必须丢弃指向排序结果元组的指针 */
	ExecClearTuple(node->ss.ps.ps_ResultTupleSlot);

	if (node->group_pivot != NULL)
		ExecClearTuple(node->group_pivot);
	if (node->transfer_tuple != NULL)
		ExecClearTuple(node->transfer_tuple);

	node->outerNodeDone = false;
	node->n_fullsort_remaining = 0;
	node->bound_Done = 0;

	node->execution_status = INCSORT_LOADFULLSORT;

	/*
	 * 如果已设置了任一排序状态，就需要重置它们。我们可以结束它们并将指针
	 * 置空，但没有理由重新付出初始化开销；而且由于 ExecIncrementalSort 通过
	 * 检查全量排序状态是否已初始化来保护预排序列函数，此处将排序状态置为
	 * NULL 实际上可能会导致泄漏。
	 */
	if (node->fullsort_state != NULL)
		tuplesort_reset(node->fullsort_state);
	if (node->prefixsort_state != NULL)
		tuplesort_reset(node->prefixsort_state);

	/*
	 * 如果子节点的 chgParam 不为 NULL，则计划将由第一次 ExecProcNode 重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}

/* ----------------------------------------------------------------
 * 						并行查询支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		ExecSortEstimate
 *
 * 		估算传播排序统计信息所需的空间。
 * ----------------------------------------------------------------
 */
void
ExecIncrementalSortEstimate(IncrementalSortState *node, ParallelContext *pcxt)
{
	Size		size;

	/* 如果没有进行性能统计或没有工作进程，则不需要这个 */
	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = mul_size(pcxt->nworkers, sizeof(IncrementalSortInfo));
	size = add_size(size, offsetof(SharedIncrementalSortInfo, sinfo));
	shm_toc_estimate_chunk(&pcxt->estimator, size);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/* ----------------------------------------------------------------
 * 		ExecSortInitializeDSM
 *
 * 		为排序统计信息初始化 DSM 空间。
 * ----------------------------------------------------------------
 */
void
ExecIncrementalSortInitializeDSM(IncrementalSortState *node, ParallelContext *pcxt)
{
	Size		size;

	/* 如果没有进行性能统计或没有工作进程，则不需要这个 */
	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = offsetof(SharedIncrementalSortInfo, sinfo)
		+ pcxt->nworkers * sizeof(IncrementalSortInfo);
	node->shared_info = shm_toc_allocate(pcxt->toc, size);
	/* 确保任何未填充的槽都将包含零 */
	memset(node->shared_info, 0, size);
	node->shared_info->num_workers = pcxt->nworkers;
	shm_toc_insert(pcxt->toc, node->ss.ps.plan->plan_node_id,
				   node->shared_info);
}

/* ----------------------------------------------------------------
 * 		ExecSortInitializeWorker
 *
 * 		将工作进程附加到排序统计信息的 DSM 空间。
 * ----------------------------------------------------------------
 */
void
ExecIncrementalSortInitializeWorker(IncrementalSortState *node, ParallelWorkerContext *pwcxt)
{
	node->shared_info =
		shm_toc_lookup(pwcxt->toc, node->ss.ps.plan->plan_node_id, true);
	node->am_worker = true;
}

/* ----------------------------------------------------------------
 * 		ExecSortRetrieveInstrumentation
 *
 * 		将排序统计信息从 DSM 传输到私有内存。
 * ----------------------------------------------------------------
 */
void
ExecIncrementalSortRetrieveInstrumentation(IncrementalSortState *node)
{
	Size		size;
	SharedIncrementalSortInfo *si;

	if (node->shared_info == NULL)
		return;

	size = offsetof(SharedIncrementalSortInfo, sinfo)
		+ node->shared_info->num_workers * sizeof(IncrementalSortInfo);
	si = palloc(size);
	memcpy(si, node->shared_info, size);
	node->shared_info = si;
}
