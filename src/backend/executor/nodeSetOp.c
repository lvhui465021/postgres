/*-------------------------------------------------------------------------
 *
 * nodeSetOp.c
 * 	  用于处理 INTERSECT 和 EXCEPT 选择的例程
 *
 * SetOp 节点的输入由两个具有相同列集合的关系（外关系和内关系）组成。
 * 在 EXCEPT 查询中，外关系始终是左侧；而在 INTERSECT 情况中，规划器会
 * 尽量使外关系成为两个输入中较小的那个。
 *
 * 在 SETOP_SORTED 模式下，每个输入都已按所有分组列排序。SetOp 节点实质上
 * 在分组列上执行归并连接，只是它仅关心统计每个输入中有多少元组匹配。
 * 随后就能简单地输出 SQL 规范针对 INTERSECT、INTERSECT ALL、EXCEPT 或
 * EXCEPT ALL 所要求的结果。
 *
 * 在 SETOP_HASHED 模式下，输入不按特定顺序传递。我们读取外关系，并在内存
 * 中构建一个哈希表，每个相同元组的分组占一个条目，统计分组中的元组数量。
 * 然后读取内关系并统计与每个外层分组匹配的元组数量。（我们可以忽略仅出现
 * 在内关系中的任何元组，因为它们不可能产生任何输出。）看完所有输入后，
 * 我们扫描哈希表，并使用这些计数生成正确的输出。
 *
 * 此节点类型不用于 UNION 或 UNION ALL，因为它们可以用更廉价的方式实现
 * （无需统计匹配元组的数量）。
 *
 * 注意，SetOp 不执行过滤条件检查，也不执行投影。传递出的输出元组只是
 * 每个输入分组中最先到达的元组的副本。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeSetOp.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/htup_details.h"
#include "executor/executor.h"
#include "executor/nodeSetOp.h"
#include "miscadmin.h"
#include "utils/memutils.h"
#include "utils/sortsupport.h"


/*
 * SetOpStatePerGroupData - 每分组工作状态
 *
 * 在 SETOP_SORTED 模式下，我们只需一个这样的结构体，它是
 * setop_retrieve_sorted 中的局部变量。在 SETOP_HASHED 模式下，哈希表中
 * 每个元组分组都包含一个此结构体。
 */
typedef struct SetOpStatePerGroupData
{
	int64		numLeft;		/* 分组中左输入重复项的数量 */
	int64		numRight;		/* 分组中右输入重复项的数量 */
} SetOpStatePerGroupData;

typedef SetOpStatePerGroupData *SetOpStatePerGroup;


static TupleTableSlot *setop_retrieve_sorted(SetOpState *setopstate);
static void setop_load_group(SetOpStatePerInput *input, PlanState *inputPlan,
							 SetOpState *setopstate);
static int	setop_compare_slots(TupleTableSlot *s1, TupleTableSlot *s2,
								SetOpState *setopstate);
static void setop_fill_hash_table(SetOpState *setopstate);
static TupleTableSlot *setop_retrieve_hash_table(SetOpState *setopstate);


/*
 * 将哈希表初始化为空。
 */
static void
build_hash_table(SetOpState *setopstate)
{
	SetOp	   *node = (SetOp *) setopstate->ps.plan;
	ExprContext *econtext = setopstate->ps.ps_ExprContext;
	TupleDesc	desc = ExecGetResultType(outerPlanState(setopstate));

	Assert(node->strategy == SETOP_HASHED);

	/*
	 * 如果两个子计划都传递相同的固定元组槽类型，我们可以通知
	 * BuildTupleHashTable 预期该槽类型作为输入。否则，我们传入 NULL 表示
	 * 任何槽类型都有可能。
	 */
	setopstate->hashtable = BuildTupleHashTable(&setopstate->ps,
												desc,
												ExecGetCommonChildSlotOps(&setopstate->ps),
												node->numCols,
												node->cmpColIdx,
												setopstate->eqfuncoids,
												setopstate->hashfunctions,
												node->cmpCollations,
												node->numGroups,
												sizeof(SetOpStatePerGroupData),
												setopstate->ps.state->es_query_cxt,
												setopstate->tuplesContext,
												econtext->ecxt_per_tuple_memory,
												false);
}

/* 用于估算哈希表所需空间的规划器支持例程 */
Size
EstimateSetOpHashTableSpace(double nentries, Size tupleWidth)
{
	return EstimateTupleHashTableSpace(nentries,
									   tupleWidth,
									   sizeof(SetOpStatePerGroupData));
}

/*
 * 我们已经完成了对一个元组分组的处理。决定要输出其代表行的多少份副本
 * （如果有），并将计数存入 numOutput。此逻辑直接来自 SQL92 规范。
 */
static void
set_output_count(SetOpState *setopstate, SetOpStatePerGroup pergroup)
{
	SetOp	   *plannode = (SetOp *) setopstate->ps.plan;

	switch (plannode->cmd)
	{
		case SETOPCMD_INTERSECT:
			if (pergroup->numLeft > 0 && pergroup->numRight > 0)
				setopstate->numOutput = 1;
			else
				setopstate->numOutput = 0;
			break;
		case SETOPCMD_INTERSECT_ALL:
			setopstate->numOutput =
				(pergroup->numLeft < pergroup->numRight) ?
				pergroup->numLeft : pergroup->numRight;
			break;
		case SETOPCMD_EXCEPT:
			if (pergroup->numLeft > 0 && pergroup->numRight == 0)
				setopstate->numOutput = 1;
			else
				setopstate->numOutput = 0;
			break;
		case SETOPCMD_EXCEPT_ALL:
			setopstate->numOutput =
				(pergroup->numLeft < pergroup->numRight) ?
				0 : (pergroup->numLeft - pergroup->numRight);
			break;
		default:
			elog(ERROR, "unrecognized set op: %d", (int) plannode->cmd);
			break;
	}
}


/* ----------------------------------------------------------------
 * 		ExecSetOp
 * ----------------------------------------------------------------
 */
static TupleTableSlot *			/* 返回：一个元组或 NULL */
ExecSetOp(PlanState *pstate)
{
	SetOpState *node = castNode(SetOpState, pstate);
	SetOp	   *plannode = (SetOp *) node->ps.plan;
	TupleTableSlot *resultTupleSlot = node->ps.ps_ResultTupleSlot;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 如果之前返回的元组需要被返回不止一次，就继续返回它。
	 */
	if (node->numOutput > 0)
	{
		node->numOutput--;
		return resultTupleSlot;
	}

	/* 否则，如果分组已用尽，我们就完成了 */
	if (node->setop_done)
		return NULL;

	/* 根据正确的策略获取下一个元组分组 */
	if (plannode->strategy == SETOP_HASHED)
	{
		if (!node->table_filled)
			setop_fill_hash_table(node);
		return setop_retrieve_hash_table(node);
	}
	else
		return setop_retrieve_sorted(node);
}

/*
 * 非哈希情况的 ExecSetOp
 */
static TupleTableSlot *
setop_retrieve_sorted(SetOpState *setopstate)
{
	PlanState  *outerPlan;
	PlanState  *innerPlan;
	TupleTableSlot *resultTupleSlot;

	/*
	 * 从节点获取状态信息
	 */
	outerPlan = outerPlanState(setopstate);
	innerPlan = innerPlanState(setopstate);
	resultTupleSlot = setopstate->ps.ps_ResultTupleSlot;

	/*
	 * 如果是首次进入，建立 setop_load_group 预期保持的不变式：每一侧的
	 * nextTupleSlot 都是来自子计划的下一个输出；如果子计划已无更多输出，
	 * 则为空。
	 */
	if (setopstate->need_init)
	{
		setopstate->need_init = false;

		setopstate->leftInput.nextTupleSlot = ExecProcNode(outerPlan);

		/*
		 * 如果外关系为空，我们将不输出任何内容，也完全不需要读取内关系。
		 */
		if (TupIsNull(setopstate->leftInput.nextTupleSlot))
		{
			setopstate->setop_done = true;
			return NULL;
		}

		setopstate->rightInput.nextTupleSlot = ExecProcNode(innerPlan);

		/* 设置标志，表示我们尚未完成任一侧的分组 */
		setopstate->leftInput.needGroup = true;
		setopstate->rightInput.needGroup = true;
	}

	/*
	 * 我们循环检索分组，直到找到一个应该返回的分组
	 */
	while (!setopstate->setop_done)
	{
		int			cmpresult;
		SetOpStatePerGroupData pergroup;

		/*
		 * 如果尚未获取，则获取当前外层分组的其余部分。
		 */
		if (setopstate->leftInput.needGroup)
			setop_load_group(&setopstate->leftInput, outerPlan, setopstate);

		/*
		 * 如果没有更多外层分组，我们就完成了，无需再查看内关系的其余部分。
		 */
		if (setopstate->leftInput.numTuples == 0)
		{
			setopstate->setop_done = true;
			break;
		}

		/*
		 * 如果尚未获取，则获取当前内层分组的其余部分。
		 */
		if (setopstate->rightInput.needGroup)
			setop_load_group(&setopstate->rightInput, innerPlan, setopstate);

		/*
		 * 判断两侧是否有匹配的分组（这基本上类似于归并连接的核心逻辑）。
		 */
		if (setopstate->rightInput.numTuples == 0)
			cmpresult = -1;		/* 如同左输入更小 */
		else
			cmpresult = setop_compare_slots(setopstate->leftInput.firstTupleSlot,
											setopstate->rightInput.firstTupleSlot,
											setopstate);

		if (cmpresult < 0)
		{
			/* 左分组在前，且没有右匹配项 */
			pergroup.numLeft = setopstate->leftInput.numTuples;
			pergroup.numRight = 0;
			/* 下次我们需要另一个左分组 */
			setopstate->leftInput.needGroup = true;
		}
		else if (cmpresult == 0)
		{
			/* 我们有匹配的分组 */
			pergroup.numLeft = setopstate->leftInput.numTuples;
			pergroup.numRight = setopstate->rightInput.numTuples;
			/* 下次我们需要同时从两侧读取 */
			setopstate->leftInput.needGroup = true;
			setopstate->rightInput.needGroup = true;
		}
		else
		{
			/* 右分组没有左匹配项，因此我们可以忽略它 */
			setopstate->rightInput.needGroup = true;
			continue;
		}

		/*
		 * 完成对这些输入元组分组的扫描。查看是否应输出结果元组的任何副本，
		 * 如果是，则返回第一份副本。（注意，结果元组与左输入的 firstTuple 槽
		 * 相同。）
		 */
		set_output_count(setopstate, &pergroup);

		if (setopstate->numOutput > 0)
		{
			setopstate->numOutput--;
			return resultTupleSlot;
		}
	}

	/* 没有更多分组 */
	ExecClearTuple(resultTupleSlot);
	return NULL;
}

/*
 * 从某个子计划加载下一组元组。
 *
 * 进入时，我们已将下一组的第一个元组（如果有）读入 input->nextTupleSlot。
 * 退出时维持此不变式。
 */
static void
setop_load_group(SetOpStatePerInput *input, PlanState *inputPlan,
				 SetOpState *setopstate)
{
	input->needGroup = false;

	/* 如果已耗尽此子计划，则报告一个空分组 */
	if (TupIsNull(input->nextTupleSlot))
	{
		ExecClearTuple(input->firstTupleSlot);
		input->numTuples = 0;
		return;
	}

	/* 制作第一个元组的本地副本以便比较 */
	ExecStoreMinimalTuple(ExecCopySlotMinimalTuple(input->nextTupleSlot),
						  input->firstTupleSlot,
						  true);
	/* 并对其计数 */
	input->numTuples = 1;

	/* 扫描直到找到分组末尾 */
	for (;;)
	{
		int			cmpresult;

		/* 获取下一个输入元组（如果有） */
		input->nextTupleSlot = ExecProcNode(inputPlan);
		if (TupIsNull(input->nextTupleSlot))
			break;

		/* 存在元组；它与 firstTuple 属于同一分组吗？ */
		cmpresult = setop_compare_slots(input->firstTupleSlot,
										input->nextTupleSlot,
										setopstate);
		Assert(cmpresult <= 0); /* 否则输入未正确排序 */
		if (cmpresult != 0)
			break;

		/* 仍在同一分组内，因此计入此元组 */
		input->numTuples++;
	}
}

/*
 * 比较给定两个槽中的元组。
 */
static int
setop_compare_slots(TupleTableSlot *s1, TupleTableSlot *s2,
					SetOpState *setopstate)
{
	/* 我们经常需要获取所有列，因此直接获取 */
	slot_getallattrs(s1);
	slot_getallattrs(s2);
	for (int nkey = 0; nkey < setopstate->numCols; nkey++)
	{
		SortSupport sortKey = setopstate->sortKeys + nkey;
		AttrNumber	attno = sortKey->ssup_attno;
		Datum		datum1 = s1->tts_values[attno - 1],
					datum2 = s2->tts_values[attno - 1];
		bool		isNull1 = s1->tts_isnull[attno - 1],
					isNull2 = s2->tts_isnull[attno - 1];
		int			compare;

		compare = ApplySortComparator(datum1, isNull1,
									  datum2, isNull2,
									  sortKey);
		if (compare != 0)
			return compare;
	}
	return 0;
}

/*
 * 哈希情况的 ExecSetOp：阶段 1，读取输入并构建哈希表
 */
static void
setop_fill_hash_table(SetOpState *setopstate)
{
	PlanState  *outerPlan;
	PlanState  *innerPlan;
	ExprContext *econtext = setopstate->ps.ps_ExprContext;
	bool		have_tuples = false;

	/*
	 * 从节点获取状态信息
	 */
	outerPlan = outerPlanState(setopstate);
	innerPlan = innerPlanState(setopstate);

	/*
	 * 处理每个外层计划元组，然后获取下一个，直到耗尽外层计划。
	 */
	for (;;)
	{
		TupleTableSlot *outerslot;
		TupleHashTable hashtable = setopstate->hashtable;
		TupleHashEntryData *entry;
		SetOpStatePerGroup pergroup;
		bool		isnew;

		outerslot = ExecProcNode(outerPlan);
		if (TupIsNull(outerslot))
			break;
		have_tuples = true;

		/* 查找或构建此元组所在分组的哈希表条目 */
		entry = LookupTupleHashEntry(hashtable,
									 outerslot,
									 &isnew, NULL);

		pergroup = TupleHashEntryGetAdditional(hashtable, entry);
		/* 如果是新元组分组，将计数初始化为零 */
		if (isnew)
		{
			pergroup->numLeft = 0;
			pergroup->numRight = 0;
		}

		/* 递增计数 */
		pergroup->numLeft++;

		/* 每次哈希表查找后必须重置表达式上下文 */
		ResetExprContext(econtext);
	}

	/*
	 * 如果外关系为空，我们将不输出任何内容，也完全不需要读取内关系。
	 */
	if (have_tuples)
	{
		/*
		 * 处理每个内层计划元组，然后获取下一个，直到耗尽内层计划。
		 */
		for (;;)
		{
			TupleTableSlot *innerslot;
			TupleHashTable hashtable = setopstate->hashtable;
			TupleHashEntryData *entry;

			innerslot = ExecProcNode(innerPlan);
			if (TupIsNull(innerslot))
				break;

			/* 对于此前未见过的元组，不创建哈希表条目 */
			entry = LookupTupleHashEntry(hashtable,
										 innerslot,
										 NULL, NULL);

			/* 如果条目已存在则递增计数 */
			if (entry)
			{
				SetOpStatePerGroup pergroup = TupleHashEntryGetAdditional(hashtable, entry);

				pergroup->numRight++;
			}

			/* 每次哈希表查找后必须重置表达式上下文 */
			ResetExprContext(econtext);
		}
	}

	setopstate->table_filled = true;
	/* 初始化以遍历哈希表 */
	ResetTupleHashIterator(setopstate->hashtable, &setopstate->hashiter);
}

/*
 * 哈希情况的 ExecSetOp：阶段 2，从哈希表中检索分组
 */
static TupleTableSlot *
setop_retrieve_hash_table(SetOpState *setopstate)
{
	TupleHashEntry entry;
	TupleTableSlot *resultTupleSlot;

	/*
	 * 从节点获取状态信息
	 */
	resultTupleSlot = setopstate->ps.ps_ResultTupleSlot;

	/*
	 * 我们循环检索分组，直到找到一个应该返回的分组
	 */
	while (!setopstate->setop_done)
	{
		TupleHashTable hashtable = setopstate->hashtable;
		SetOpStatePerGroup pergroup;

		CHECK_FOR_INTERRUPTS();

		/*
		 * 查找哈希表中的下一个条目
		 */
		entry = ScanTupleHashTable(hashtable, &setopstate->hashiter);
		if (entry == NULL)
		{
			/* 哈希表中已无更多条目，因此完成 */
			setopstate->setop_done = true;
			return NULL;
		}

		/*
		 * 查看是否应输出此元组的任何副本，如果是，则返回第一份副本。
		 */
		pergroup = TupleHashEntryGetAdditional(hashtable, entry);
		set_output_count(setopstate, pergroup);

		if (setopstate->numOutput > 0)
		{
			setopstate->numOutput--;
			return ExecStoreMinimalTuple(TupleHashEntryGetTuple(entry),
										 resultTupleSlot,
										 false);
		}
	}

	/* 没有更多分组 */
	ExecClearTuple(resultTupleSlot);
	return NULL;
}

/* ----------------------------------------------------------------
 * 		ExecInitSetOp
 *
 * 		初始化 setop 节点状态结构及该节点的子计划。
 * ----------------------------------------------------------------
 */
SetOpState *
ExecInitSetOp(SetOp *node, EState *estate, int eflags)
{
	SetOpState *setopstate;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 创建状态结构
	 */
	setopstate = makeNode(SetOpState);
	setopstate->ps.plan = (Plan *) node;
	setopstate->ps.state = estate;
	setopstate->ps.ExecProcNode = ExecSetOp;

	setopstate->setop_done = false;
	setopstate->numOutput = 0;
	setopstate->numCols = node->numCols;
	setopstate->need_init = true;

	/*
	 * 创建表达式上下文
	 */
	ExecAssignExprContext(estate, &setopstate->ps);

	/*
	 * 如果执行哈希，我们还需要一个生命周期更长的上下文来存储哈希表。该表
	 * 不能直接保存在每查询上下文中，因为我们希望在 ExecReScanSetOp 中能够
	 * 丢弃它。我们可以使用 BumpContext 来节省存储空间，因为我们不需要删除
	 * 单个表条目。
	 */
	if (node->strategy == SETOP_HASHED)
		setopstate->tuplesContext =
			BumpContextCreate(CurrentMemoryContext,
							  "SetOp hashed tuples",
							  ALLOCSET_DEFAULT_SIZES);

	/*
	 * 初始化子节点
	 *
	 * 如果正在执行哈希，则子计划无需高效地支持 REWIND；参见
	 * ExecReScanSetOp。
	 */
	if (node->strategy == SETOP_HASHED)
		eflags &= ~EXEC_FLAG_REWIND;
	outerPlanState(setopstate) = ExecInitNode(outerPlan(node), estate, eflags);
	innerPlanState(setopstate) = ExecInitNode(innerPlan(node), estate, eflags);

	/*
	 * 初始化本地分配的槽。在哈希模式下，我们只需要一个结果槽。在排序模式
	 * 下，每个输入需要一个分组首元组槽；我们使用结果槽作为左输入的槽，并
	 * 为右输入创建另一个槽。（注意：nextTupleSlot 槽不属于我们，只是指向
	 * 输入计划节点上次返回的槽。）
	 */
	ExecInitResultTupleSlotTL(&setopstate->ps, &TTSOpsMinimalTuple);
	if (node->strategy != SETOP_HASHED)
	{
		setopstate->leftInput.firstTupleSlot =
			setopstate->ps.ps_ResultTupleSlot;
		setopstate->rightInput.firstTupleSlot =
			ExecInitExtraTupleSlot(estate,
								   setopstate->ps.ps_ResultTupleDesc,
								   &TTSOpsMinimalTuple);
	}

	/* Setop 节点不执行投影。 */
	setopstate->ps.ps_ProjInfo = NULL;

	/*
	 * 为内层循环预计算 fmgr 查找数据。通过哈希实现时我们需要相等性和哈希
	 * 函数，而排序实现时则需要 SortSupport 数据。
	 */
	if (node->strategy == SETOP_HASHED)
		execTuplesHashPrepare(node->numCols,
							  node->cmpOperators,
							  &setopstate->eqfuncoids,
							  &setopstate->hashfunctions);
	else
	{
		int			nkeys = node->numCols;

		setopstate->sortKeys = (SortSupport)
			palloc0(nkeys * sizeof(SortSupportData));
		for (int i = 0; i < nkeys; i++)
		{
			SortSupport sortKey = setopstate->sortKeys + i;

			sortKey->ssup_cxt = CurrentMemoryContext;
			sortKey->ssup_collation = node->cmpCollations[i];
			sortKey->ssup_nulls_first = node->cmpNullsFirst[i];
			sortKey->ssup_attno = node->cmpColIdx[i];
			/* 缩写键（abbreviated key）转换在这里没有用处 */
			sortKey->abbreviate = false;

			PrepareSortSupportFromOrderingOp(node->cmpOperators[i], sortKey);
		}
	}

	/* 如有需要则创建哈希表 */
	if (node->strategy == SETOP_HASHED)
	{
		build_hash_table(setopstate);
		setopstate->table_filled = false;
	}

	return setopstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndSetOp
 *
 * 		关闭子计划并释放分配给此节点的资源。
 * ----------------------------------------------------------------
 */
void
ExecEndSetOp(SetOpState *node)
{
	/* 释放附属内容（包括哈希表数据） */
	if (node->tuplesContext)
		MemoryContextDelete(node->tuplesContext);

	ExecEndNode(outerPlanState(node));
	ExecEndNode(innerPlanState(node));
}


void
ExecReScanSetOp(SetOpState *node)
{
	PlanState  *outerPlan = outerPlanState(node);
	PlanState  *innerPlan = innerPlanState(node);

	ExecClearTuple(node->ps.ps_ResultTupleSlot);
	node->setop_done = false;
	node->numOutput = 0;

	if (((SetOp *) node->ps.plan)->strategy == SETOP_HASHED)
	{
		/*
		 * 在哈希情况下，如果我们尚未构建哈希表，就可以直接返回；尚未做任何
		 * 事情，因此无需撤消。如果子节点的 chgParam 非 NULL，那么它将由
		 * ExecProcNode 重新扫描；否则完全没有理由重新扫描它。
		 */
		if (!node->table_filled)
			return;

		/*
		 * 如果我们确实有哈希表且子计划没有任何参数变更，那么我们只需重新扫描
		 * 现有哈希表；无需再次构建。
		 */
		if (outerPlan->chgParam == NULL && innerPlan->chgParam == NULL)
		{
			ResetTupleHashIterator(node->hashtable, &node->hashiter);
			return;
		}

		/* 否则，我们必须重建哈希表 */
		ResetTupleHashTable(node->hashtable);
		node->table_filled = false;
	}
	else
	{
		/* 需要从每一侧重新读取第一个输入 */
		node->need_init = true;
	}

	/*
	 * 如果子节点的 chgParam 非 NULL，那么该计划将在首次 ExecProcNode 时被
	 * 重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
	if (innerPlan->chgParam == NULL)
		ExecReScan(innerPlan);
}
