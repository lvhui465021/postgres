/*-------------------------------------------------------------------------
 *
 * nodeCtescan.c
 * 	  处理 CteScan 节点的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeCtescan.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "executor/executor.h"
#include "executor/nodeCtescan.h"
#include "miscadmin.h"
#include "utils/tuplestore.h"

static TupleTableSlot *CteScanNext(CteScanState *node);

/* ----------------------------------------------------------------
 * 		CteScanNext
 *
 * 		这是 ExecCteScan 的主力函数
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
CteScanNext(CteScanState *node)
{
	EState	   *estate;
	ScanDirection dir;
	bool		forward;
	Tuplestorestate *tuplestorestate;
	bool		eof_tuplestore;
	TupleTableSlot *slot;

	/*
	 * 从节点获取状态信息
	 */
	estate = node->ss.ps.state;
	dir = estate->es_direction;
	forward = ScanDirectionIsForward(dir);
	tuplestorestate = node->leader->cte_table;
	tuplestore_select_read_pointer(tuplestorestate, node->readptr);
	slot = node->ss.ss_ScanTupleSlot;

	/*
	 * 如果尚未到达 tuplestore 末尾，或者正在反向扫描，则尝试从
	 * tuplestore 获取元组。
	 */
	eof_tuplestore = tuplestore_ateof(tuplestorestate);

	if (!forward && eof_tuplestore)
	{
		if (!node->leader->eof_cte)
		{
			/*
			 * 在 tuplestore EOF 处反转方向时，第一次 gettupleslot 调用会取到最后
			 * 添加的元组；但若可能，我们希望返回它之前的那个元组。因此多执行
			 * 一次获取。
			 */
			if (!tuplestore_advance(tuplestorestate, forward))
				return NULL;	/* tuplestore 必定为空 */
		}
		eof_tuplestore = false;
	}

	/*
	 * 如果能从 tuplestore 获取另一个元组，则返回它。
	 *
	 * 注意：在调用 tuplestore_gettupleslot 时必须使用 copy=true，因为我们
	 * 与其他节点共享该 tuplestore，而那些节点可能在我们再次被调用前写入
	 * tuplestore。
	 */
	if (!eof_tuplestore)
	{
		if (tuplestore_gettupleslot(tuplestorestate, forward, true, slot))
			return slot;
		if (forward)
			eof_tuplestore = true;
	}

	/*
	 * 如有必要，尝试从 CTE 查询获取另一行。
	 *
	 * 注意：eof_cte 状态变量用于短路对 CTE 计划的后续调用。遗憾的是，它
	 * 并非可选，因为某些计划节点类型在已返回 NULL 后再次被调用时不够健壮。
	 */
	if (eof_tuplestore && !node->leader->eof_cte)
	{
		TupleTableSlot *cteslot;

		/*
		 * 只有 forward==true 时才会到达这里，因此无需担心子计划的行进方向。
		 */
		cteslot = ExecProcNode(node->cteplanstate);
		if (TupIsNull(cteslot))
		{
			node->leader->eof_cte = true;
			return NULL;
		}

		/*
		 * 在少数边界情况下，子计划可能会改变哪个 tuplestore 读指针处于活动
		 * 状态，因此在存储刚得到的元组之前，务必重新选择我们的读指针。
		 */
		tuplestore_select_read_pointer(tuplestorestate, node->readptr);

		/*
		 * 将返回元组的副本追加到 tuplestore。注意：由于我们的读指针必然处于
		 * EOF 状态，其读取位置会越过新添加的元组向前移动，这正是我们期望的。
		 * 同时，其他任何读取方都*不会*越过新元组，这也正是它们期望的。
		 */
		tuplestore_puttupleslot(tuplestorestate, cteslot);

		/*
		 * 我们必须将 CTE 查询的输出元组复制到自己的槽中。这是因为其他
		 * CteScan 节点可能在我们再次被调用前推进 CTE 查询，而我们的输出元组
		 * 必须在此期间保持稳定。
		 */
		return ExecCopySlot(slot, cteslot);
	}

	/*
	 * 没有剩余元组了……
	 */
	return ExecClearTuple(slot);
}

/*
 * CteScanRecheck -- 在 EvalPlanQual 中重新检查元组的访问方法例程
 */
static bool
CteScanRecheck(CteScanState *node, TupleTableSlot *slot)
{
	/* 无需检查 */
	return true;
}

/* ----------------------------------------------------------------
 * 		ExecCteScan(node)
 *
 * 		顺序扫描 CTE 并返回下一个符合条件的元组。我们调用 ExecScan()
 * 		例程，并向其传入合适的访问方法函数。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecCteScan(PlanState *pstate)
{
	CteScanState *node = castNode(CteScanState, pstate);

	return ExecScan(&node->ss,
					(ExecScanAccessMtd) CteScanNext,
					(ExecScanRecheckMtd) CteScanRecheck);
}


/* ----------------------------------------------------------------
 * 		ExecInitCteScan
 * ----------------------------------------------------------------
 */
CteScanState *
ExecInitCteScan(CteScan *node, EState *estate, int eflags)
{
	CteScanState *scanstate;
	ParamExecData *prmdata;

	/* 检查不支持的标志 */
	Assert(!(eflags & EXEC_FLAG_MARK));

	/*
	 * 目前我们必须强制 tuplestore 允许 REWIND，因为即便上层未告知我们
	 * 要准备高效地执行此操作，我们仍可能被要求重新扫描 CTE。这很令人
	 * 烦恼，因为它阻止了对 tuplestore 的截断。XXX FIXME
	 *
	 * 注意：如果处于 EPQ 重新检查计划树中，很可能根本不需要访问
	 * tuplestore，这让情况更令人烦恼。只要所有读指针仍带着 REWIND，
	 * 改进这一点就不值得，但如果将来改进此逻辑，也应考虑这一方面。
	 */
	eflags |= EXEC_FLAG_REWIND;

	/*
	 * CteScan 不应当有任何子节点。
	 */
	Assert(outerPlan(node) == NULL);
	Assert(innerPlan(node) == NULL);

	/*
	 * 为节点创建新的 CteScanState
	 */
	scanstate = makeNode(CteScanState);
	scanstate->ss.ps.plan = (Plan *) node;
	scanstate->ss.ps.state = estate;
	scanstate->ss.ps.ExecProcNode = ExecCteScan;
	scanstate->eflags = eflags;
	scanstate->cte_table = NULL;
	scanstate->eof_cte = false;

	/*
	 * 查找 CTE 查询已初始化的计划。
	 */
	scanstate->cteplanstate = (PlanState *) list_nth(estate->es_subplanstates,
													 node->ctePlanId - 1);

	/*
	 * 与 CTE 查询关联的 Param 槽用于保存指向第一个为此 CTE 初始化的
	 * CteScan 节点的 CteState 的指针。该节点将持有供所有 CTE 共享的状态，
	 * 尤其是共享的 tuplestore。
	 */
	prmdata = &(estate->es_param_exec_vals[node->cteParam]);
	Assert(prmdata->execPlan == NULL);
	Assert(!prmdata->isnull);
	scanstate->leader = castNode(CteScanState, DatumGetPointer(prmdata->value));
	if (scanstate->leader == NULL)
	{
		/* 我是主导节点（leader） */
		prmdata->value = PointerGetDatum(scanstate);
		scanstate->leader = scanstate;
		scanstate->cte_table = tuplestore_begin_heap(true, false, work_mem);
		tuplestore_set_eflags(scanstate->cte_table, scanstate->eflags);
		scanstate->readptr = 0;
	}
	else
	{
		/* 不是主导节点 */
		/* 创建我自己的读指针，并确保它位于开头 */
		scanstate->readptr =
			tuplestore_alloc_read_pointer(scanstate->leader->cte_table,
										  scanstate->eflags);
		tuplestore_select_read_pointer(scanstate->leader->cte_table,
									   scanstate->readptr);
		tuplestore_rescan(scanstate->leader->cte_table);
	}

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &scanstate->ss.ps);

	/*
	 * 扫描元组类型（即我们预期在工作表中找到的行类型）与 CTE 查询的结果
	 * 行类型相同。
	 */
	ExecInitScanTupleSlot(estate, &scanstate->ss,
						  ExecGetResultType(scanstate->cteplanstate),
						  &TTSOpsMinimalTuple, 0);

	/*
	 * 初始化结果类型与投影。
	 */
	ExecInitResultTypeTL(&scanstate->ss.ps);
	ExecAssignScanProjectionInfo(&scanstate->ss);

	/*
	 * 初始化子表达式
	 */
	scanstate->ss.ps.qual =
		ExecInitQual(node->scan.plan.qual, (PlanState *) scanstate);

	return scanstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndCteScan
 *
 * 		释放通过 C 例程分配的所有存储空间。
 * ----------------------------------------------------------------
 */
void
ExecEndCteScan(CteScanState *node)
{
	/*
	 * 如果我是主导节点，则释放 tuplestore。
	 */
	if (node->leader == node)
	{
		tuplestore_end(node->cte_table);
		node->cte_table = NULL;
	}
}

/* ----------------------------------------------------------------
 * 		ExecReScanCteScan
 *
 * 		重新扫描该关系。
 * ----------------------------------------------------------------
 */
void
ExecReScanCteScan(CteScanState *node)
{
	Tuplestorestate *tuplestorestate = node->leader->cte_table;

	if (node->ss.ps.ps_ResultTupleSlot)
		ExecClearTuple(node->ss.ps.ps_ResultTupleSlot);

	ExecScanReScan(&node->ss);

	/*
	 * 如果需要对底层 CTE 执行新的扫描，则清空 tuplestore。这会隐式重置
	 * tuplestore 的所有读指针。注意，多个 CTE 节点可能会冗余地清空
	 * tuplestore；这没关系，开销也不算过高。一旦某个节点尝试从底层 CTE
	 * 读取内容（从而导致其 chgParam 被清除），我们就不再走这条路径。
	 */
	if (node->leader->cteplanstate->chgParam != NULL)
	{
		tuplestore_clear(tuplestorestate);
		node->leader->eof_cte = false;
	}
	else
	{
		/*
		 * 否则，仅重绕我自己的指针。要么底层 CTE 无需重新扫描（我们可以重新
		 * 读取 tuplestore 中现有内容），要么已有其他节点处理过了。
		 */
		tuplestore_select_read_pointer(tuplestorestate, node->readptr);
		tuplestore_rescan(tuplestorestate);
	}
}
