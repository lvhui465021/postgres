/*-------------------------------------------------------------------------
 *
 * nodeRecursiveunion.c
 * 	  用于处理 RecursiveUnion 节点的例程。
 *
 * 为了实现 UNION（不带 ALL），我们需要一个哈希表来存储已经见过的元组。
 * 哈希键是根据分组列计算的。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeRecursiveunion.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "executor/executor.h"
#include "executor/nodeRecursiveunion.h"
#include "miscadmin.h"
#include "utils/memutils.h"
#include "utils/tuplestore.h"



/*
 * 将哈希表初始化为空。
 */
static void
build_hash_table(RecursiveUnionState *rustate)
{
	RecursiveUnion *node = (RecursiveUnion *) rustate->ps.plan;
	TupleDesc	desc = ExecGetResultType(outerPlanState(rustate));

	Assert(node->numCols > 0);

	/*
	 * 如果两个子计划都传递相同的固定元组槽类型，我们可以通知
	 * BuildTupleHashTable 预期该槽类型作为输入。否则，我们传入 NULL 表示
	 * 任何槽类型都有可能。
	 */
	rustate->hashtable = BuildTupleHashTable(&rustate->ps,
											 desc,
											 ExecGetCommonChildSlotOps(&rustate->ps),
											 node->numCols,
											 node->dupColIdx,
											 rustate->eqfuncoids,
											 rustate->hashfunctions,
											 node->dupCollations,
											 node->numGroups,
											 0,
											 rustate->ps.state->es_query_cxt,
											 rustate->tuplesContext,
											 rustate->tempContext,
											 false);
}


/* ----------------------------------------------------------------
 * 		ExecRecursiveUnion(node)
 *
 * 		顺序扫描递归查询并返回下一个符合条件的元组。
 *
 * 1. 求值非递归项并将结果赋给 RT
 *
 * 2. 执行递归项
 *
 * 2.1 WT := RT
 * 2.2 当 WT 非空时重复 2.3 到 2.6。如果 WT 为空则返回 RT
 * 2.3 将递归项的名称替换为 WT
 * 2.4 求值递归项并存入 WT
 * 2.5 将 WT 追加到 RT
 * 2.6 跳回 2.2
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecRecursiveUnion(PlanState *pstate)
{
	RecursiveUnionState *node = castNode(RecursiveUnionState, pstate);
	PlanState  *outerPlan = outerPlanState(node);
	PlanState  *innerPlan = innerPlanState(node);
	RecursiveUnion *plan = (RecursiveUnion *) node->ps.plan;
	TupleTableSlot *slot;
	bool		isnew;

	CHECK_FOR_INTERRUPTS();

	/* 1. 求值非递归项 */
	if (!node->recursing)
	{
		for (;;)
		{
			slot = ExecProcNode(outerPlan);
			if (TupIsNull(slot))
				break;
			if (plan->numCols > 0)
			{
				/* 查找或构建此元组所在分组的哈希表条目 */
				LookupTupleHashEntry(node->hashtable, slot, &isnew, NULL);
				/* 每次哈希表查找后必须重置临时上下文 */
				MemoryContextReset(node->tempContext);
				/* 如果已见过该元组则忽略 */
				if (!isnew)
					continue;
			}
			/* 每个非重复元组进入工作表 ... */
			tuplestore_puttupleslot(node->working_table, slot);
			/* ... 并返回给调用者 */
			return slot;
		}
		node->recursing = true;
	}

	/* 2. 执行递归项 */
	for (;;)
	{
		slot = ExecProcNode(innerPlan);
		if (TupIsNull(slot))
		{
			Tuplestorestate *swaptemp;

			/* 如果中间表中没有任何内容则完成 */
			if (node->intermediate_empty)
				break;

			/*
			 * 现在我们让中间表成为工作表。我们需要一个新的中间表，因此删除当前
			 * 工作表中的元组并将其用作新的中间表。这省去了创建新 tuplestore 时
			 * 的一次 free/malloc 开销。
			 */
			tuplestore_clear(node->working_table);

			swaptemp = node->working_table;
			node->working_table = node->intermediate_table;
			node->intermediate_table = swaptemp;

			/* 将中间表标记为空 */
			node->intermediate_empty = true;

			/* 重置递归项 */
			innerPlan->chgParam = bms_add_member(innerPlan->chgParam,
												 plan->wtParam);

			/* 并继续从递归项获取 */
			continue;
		}

		if (plan->numCols > 0)
		{
			/* 查找或构建此元组所在分组的哈希表条目 */
			LookupTupleHashEntry(node->hashtable, slot, &isnew, NULL);
			/* 每次哈希表查找后必须重置临时上下文 */
			MemoryContextReset(node->tempContext);
			/* 如果已见过该元组则忽略 */
			if (!isnew)
				continue;
		}

		/* 否则，该元组有效；将其暂存到中间表 ... */
		node->intermediate_empty = false;
		tuplestore_puttupleslot(node->intermediate_table, slot);
		/* ... 并返回它 */
		return slot;
	}

	return NULL;
}

/* ----------------------------------------------------------------
 * 		ExecInitRecursiveUnion
 * ----------------------------------------------------------------
 */
RecursiveUnionState *
ExecInitRecursiveUnion(RecursiveUnion *node, EState *estate, int eflags)
{
	RecursiveUnionState *rustate;
	ParamExecData *prmdata;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 创建状态结构
	 */
	rustate = makeNode(RecursiveUnionState);
	rustate->ps.plan = (Plan *) node;
	rustate->ps.state = estate;
	rustate->ps.ExecProcNode = ExecRecursiveUnion;

	rustate->eqfuncoids = NULL;
	rustate->hashfunctions = NULL;
	rustate->hashtable = NULL;
	rustate->tempContext = NULL;
	rustate->tuplesContext = NULL;

	/* 初始化处理状态 */
	rustate->recursing = false;
	rustate->intermediate_empty = true;
	rustate->working_table = tuplestore_begin_heap(false, false, work_mem);
	rustate->intermediate_table = tuplestore_begin_heap(false, false, work_mem);

	/*
	 * 如果执行哈希，我们需要一个用于比较的每元组内存上下文，以及一个
	 * 生命周期更长用于存储哈希表的上下文。该表不能直接保存在每查询上下文中，
	 * 因为我们希望在重新扫描时能够丢弃它。我们可以使用 BumpContext 来节省
	 * 存储空间，因为我们不需要删除单个表条目。
	 */
	if (node->numCols > 0)
	{
		rustate->tempContext =
			AllocSetContextCreate(CurrentMemoryContext,
								  "RecursiveUnion",
								  ALLOCSET_DEFAULT_SIZES);
		rustate->tuplesContext =
			BumpContextCreate(CurrentMemoryContext,
							  "RecursiveUnion hashed tuples",
							  ALLOCSET_DEFAULT_SIZES);
	}

	/*
	 * 通过为其预留的 Param 槽，使状态结构对后代 WorkTableScan 节点可见。
	 */
	prmdata = &(estate->es_param_exec_vals[node->wtParam]);
	Assert(prmdata->execPlan == NULL);
	prmdata->value = PointerGetDatum(rustate);
	prmdata->isnull = false;

	/*
	 * 其他初始化
	 *
	 * RecursiveUnion 计划没有表达式上下文，因为它们从不调用 ExecQual 或
	 * ExecProject。
	 */
	Assert(node->plan.qual == NIL);

	/*
	 * RecursiveUnion 节点仍然有保存元组指针的 Result 槽，因此我们必须初始化
	 * 它们。
	 */
	ExecInitResultTypeTL(&rustate->ps);

	/*
	 * 初始化结果元组类型。（注意：我们必须在初始化子节点之前设置结果类型，
	 * 因为 nodeWorktablescan.c 预期它已经有效。）
	 */
	rustate->ps.ps_ProjInfo = NULL;

	/*
	 * 初始化子节点
	 */
	outerPlanState(rustate) = ExecInitNode(outerPlan(node), estate, eflags);
	innerPlanState(rustate) = ExecInitNode(innerPlan(node), estate, eflags);

	/*
	 * 如果执行哈希，为内层循环预计算 fmgr 查找数据，并创建哈希表。
	 */
	if (node->numCols > 0)
	{
		execTuplesHashPrepare(node->numCols,
							  node->dupOperators,
							  &rustate->eqfuncoids,
							  &rustate->hashfunctions);
		build_hash_table(rustate);
	}

	return rustate;
}

/* ----------------------------------------------------------------
 * 		ExecEndRecursiveUnion
 *
 * 		释放通过 C 例程分配的所有存储空间。
 * ----------------------------------------------------------------
 */
void
ExecEndRecursiveUnion(RecursiveUnionState *node)
{
	/* 释放 tuplestore */
	tuplestore_end(node->working_table);
	tuplestore_end(node->intermediate_table);

	/* 释放附属内容（包括哈希表数据） */
	if (node->tempContext)
		MemoryContextDelete(node->tempContext);
	if (node->tuplesContext)
		MemoryContextDelete(node->tuplesContext);

	/*
	 * 关闭子计划
	 */
	ExecEndNode(outerPlanState(node));
	ExecEndNode(innerPlanState(node));
}

/* ----------------------------------------------------------------
 * 		ExecReScanRecursiveUnion
 *
 * 		重新扫描关系。
 * ----------------------------------------------------------------
 */
void
ExecReScanRecursiveUnion(RecursiveUnionState *node)
{
	PlanState  *outerPlan = outerPlanState(node);
	PlanState  *innerPlan = innerPlanState(node);
	RecursiveUnion *plan = (RecursiveUnion *) node->ps.plan;

	/*
	 * 设置递归项的 chgParam，以通知它我们将修改工作表，因此它必须重新扫描。
	 */
	innerPlan->chgParam = bms_add_member(innerPlan->chgParam, plan->wtParam);

	/*
	 * 如果子节点的 chgParam 非 NULL，那么该计划将在首次 ExecProcNode 时被
	 * 重新扫描。由于上述原因，我们只需对非递归项执行此操作。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);

	/* 如有需要则清空哈希表 */
	if (plan->numCols > 0)
		ResetTupleHashTable(node->hashtable);

	/* 重置处理状态 */
	node->recursing = false;
	node->intermediate_empty = true;
	tuplestore_clear(node->working_table);
	tuplestore_clear(node->intermediate_table);
}
