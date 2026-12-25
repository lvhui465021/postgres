/*-------------------------------------------------------------------------
 *
 * nodeMaterial.c
 * 	  处理物化节点的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeMaterial.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecMaterial			- 物化子计划的结果
 * 		ExecInitMaterial		- 初始化节点和子节点
 * 		ExecEndMaterial			- 关闭节点和子节点
 */
#include "postgres.h"

#include "executor/executor.h"
#include "executor/nodeMaterial.h"
#include "miscadmin.h"
#include "utils/tuplestore.h"

/* ----------------------------------------------------------------
 * 		ExecMaterial
 *
 * 		只要我们处于 tuplestore 中已收集数据的末尾，每次调用就从子计划收集
 * 		一个新行，并在返回它之前将其暂存到 tuplestore 中。仅当要求我们反向
 * 		扫描、重新扫描或 mark/restore 时，才会读取 tuplestore。
 *
 * ----------------------------------------------------------------
 */
static TupleTableSlot *			/* 来自子计划的结果元组 */
ExecMaterial(PlanState *pstate)
{
	MaterialState *node = castNode(MaterialState, pstate);
	EState	   *estate;
	ScanDirection dir;
	bool		forward;
	Tuplestorestate *tuplestorestate;
	bool		eof_tuplestore;
	TupleTableSlot *slot;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 从节点获取状态信息
	 */
	estate = node->ss.ps.state;
	dir = estate->es_direction;
	forward = ScanDirectionIsForward(dir);
	tuplestorestate = node->tuplestorestate;

	/*
	 * 如果是首次经过且需要 tuplestore，则初始化它。
	 */
	if (tuplestorestate == NULL && node->eflags != 0)
	{
		tuplestorestate = tuplestore_begin_heap(true, false, work_mem);
		tuplestore_set_eflags(tuplestorestate, node->eflags);
		if (node->eflags & EXEC_FLAG_MARK)
		{
			/*
			 * 分配第二个读指针作为标记。我们知道其索引必为 1，因此无需存储它。
			 */
			int			ptrno PG_USED_FOR_ASSERTS_ONLY;

			ptrno = tuplestore_alloc_read_pointer(tuplestorestate,
												  node->eflags);
			Assert(ptrno == 1);
		}
		node->tuplestorestate = tuplestorestate;
	}

	/*
	 * 如果不在 tuplestore 的末尾或正在向后扫描，则尝试从 tuplestore 获取
	 * 一个元组。
	 */
	eof_tuplestore = (tuplestorestate == NULL) ||
		tuplestore_ateof(tuplestorestate);

	if (!forward && eof_tuplestore)
	{
		if (!node->eof_underlying)
		{
			/*
			 * 在 tuplestore EOF 处反转方向时，第一次 gettupleslot 调用将获取最后
			 * 添加的元组；但如果可能，我们希望返回它之前的那个元组。因此再额外获取
			 * 一次。
			 */
			if (!tuplestore_advance(tuplestorestate, forward))
				return NULL;	/* tuplestore 必定为空 */
		}
		eof_tuplestore = false;
	}

	/*
	 * 如果能从 tuplestore 获取另一个元组，则返回它。
	 */
	slot = node->ss.ps.ps_ResultTupleSlot;
	if (!eof_tuplestore)
	{
		if (tuplestore_gettupleslot(tuplestorestate, forward, false, slot))
			return slot;
		if (forward)
			eof_tuplestore = true;
	}

	/*
	 * 如有必要，尝试从子计划获取另一行。
	 *
	 * 注意：eof_underlying 状态变量用于短路后续的子计划调用。不幸的是它
	 * 并非可选，因为某些计划节点类型在已返回 NULL 后再次被调用时不够健壮。
	 */
	if (eof_tuplestore && !node->eof_underlying)
	{
		PlanState  *outerNode;
		TupleTableSlot *outerslot;

		/*
		 * 只有在 forward==true 时我们才会到达此处，因此无需担心子计划的扫描方向。
		 */
		outerNode = outerPlanState(node);
		outerslot = ExecProcNode(outerNode);
		if (TupIsNull(outerslot))
		{
			node->eof_underlying = true;
			return NULL;
		}

		/*
		 * 将返回元组的副本追加到 tuplestore。注意：由于 tuplestore 肯定处于
		 * EOF 状态，其读位置将越过新添加的元组向前移动。这正是我们想要的。
		 */
		if (tuplestorestate)
			tuplestore_puttupleslot(tuplestorestate, outerslot);

		ExecCopySlot(slot, outerslot);
		return slot;
	}

	/*
	 * 没有剩余元组了 ...
	 */
	return ExecClearTuple(slot);
}

/* ----------------------------------------------------------------
 * 		ExecInitMaterial
 * ----------------------------------------------------------------
 */
MaterialState *
ExecInitMaterial(Material *node, EState *estate, int eflags)
{
	MaterialState *matstate;
	Plan	   *outerPlan;

	/*
	 * 创建状态结构体
	 */
	matstate = makeNode(MaterialState);
	matstate->ss.ps.plan = (Plan *) node;
	matstate->ss.ps.state = estate;
	matstate->ss.ps.ExecProcNode = ExecMaterial;

	/*
	 * 要执行反向扫描或 mark/restore，我们必须用 tuplestore 缓冲子计划输出。
	 * 如果我们可能会被要求多次回退并重放子计划输出，我们也更倾向于将其物化。
	 * 不过，如果上述情况均不适用，我们可以跳过存储数据。
	 */
	matstate->eflags = (eflags & (EXEC_FLAG_REWIND |
								  EXEC_FLAG_BACKWARD |
								  EXEC_FLAG_MARK));

	/*
	 * tuplestore 对标志位的解释与通用执行器含义存在细微差别：它不认为
	 * BACKWARD 必然意味着 "一路倒回开头"。如果被要求支持 BACKWARD，我们必须
	 * 在 tuplestore 的 eflags 中包含 REWIND，否则 tuplestore_trim 可能会丢弃
	 * 过多数据。
	 */
	if (eflags & EXEC_FLAG_BACKWARD)
		matstate->eflags |= EXEC_FLAG_REWIND;

	matstate->eof_underlying = false;
	matstate->tuplestorestate = NULL;

	/*
	 * 杂项初始化
	 *
	 * 物化节点不需要 ExprContext，因为它们从不调用 ExecQual 或 ExecProject。
	 */

	/*
	 * 初始化子节点
	 *
	 * 我们屏蔽掉子节点支持 REWIND、BACKWARD 或 MARK/RESTORE 的需求。
	 */
	eflags &= ~(EXEC_FLAG_REWIND | EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK);

	outerPlan = outerPlan(node);
	outerPlanState(matstate) = ExecInitNode(outerPlan, estate, eflags);

	/*
	 * 初始化结果类型和槽。无需初始化投影信息，因为此节点不执行投影。
	 *
	 * 物化节点仅返回其物化关系中的元组。
	 */
	ExecInitResultTupleSlotTL(&matstate->ss.ps, &TTSOpsMinimalTuple);
	matstate->ss.ps.ps_ProjInfo = NULL;

	/*
	 * 初始化元组类型。
	 */
	ExecCreateScanSlotFromOuterPlan(estate, &matstate->ss, &TTSOpsMinimalTuple);

	return matstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndMaterial
 * ----------------------------------------------------------------
 */
void
ExecEndMaterial(MaterialState *node)
{
	/*
	 * 释放 tuplestore 资源
	 */
	if (node->tuplestorestate != NULL)
		tuplestore_end(node->tuplestorestate);
	node->tuplestorestate = NULL;

	/*
	 * 关闭子计划
	 */
	ExecEndNode(outerPlanState(node));
}

/* ----------------------------------------------------------------
 * 		ExecMaterialMarkPos
 *
 * 		调用 tuplestore 保存所存储文件中的当前位置。
 * ----------------------------------------------------------------
 */
void
ExecMaterialMarkPos(MaterialState *node)
{
	Assert(node->eflags & EXEC_FLAG_MARK);

	/*
	 * 如果尚未物化，则直接返回。
	 */
	if (!node->tuplestorestate)
		return;

	/*
	 * 将活动读指针复制到标记。
	 */
	tuplestore_copy_read_pointer(node->tuplestorestate, 0, 1);

	/*
	 * 由于我们可能已推进标记，尝试截断 tuplestore。
	 */
	tuplestore_trim(node->tuplestorestate);
}

/* ----------------------------------------------------------------
 * 		ExecMaterialRestrPos
 *
 * 		调用 tuplestore 恢复上次保存的文件位置。
 * ----------------------------------------------------------------
 */
void
ExecMaterialRestrPos(MaterialState *node)
{
	Assert(node->eflags & EXEC_FLAG_MARK);

	/*
	 * 如果尚未物化，则直接返回。
	 */
	if (!node->tuplestorestate)
		return;

	/*
	 * 将标记复制到活动读指针。
	 */
	tuplestore_copy_read_pointer(node->tuplestorestate, 1, 0);
}

/* ----------------------------------------------------------------
 * 		ExecReScanMaterial
 *
 * 		重新扫描物化关系。
 * ----------------------------------------------------------------
 */
void
ExecReScanMaterial(MaterialState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	ExecClearTuple(node->ss.ps.ps_ResultTupleSlot);

	if (node->eflags != 0)
	{
		/*
		 * 如果尚未物化，则直接返回。如果 outerplan 的 chgParam 不为 NULL，则
		 * 它将由 ExecProcNode 重新扫描，否则根本没有理由重新扫描它。
		 */
		if (!node->tuplestorestate)
			return;

		/*
		 * 如果子节点要被重新扫描，我们就忘记之前存储的结果；必须重新读取子计划并
		 * 重新存储。此外，如果我们曾告知 tuplestore 不需要支持重新扫描，我们也会
		 * 丢失数据并必须重新读取。（在常见情况下这不应发生；否则调用方通过未向
		 * 我们传递 EXEC_FLAG_REWIND 撒了谎。）
		 *
		 * 否则我们可以直接回退并重新扫描已存储的输出。子节点的状态不发生改变。
		 */
		if (outerPlan->chgParam != NULL ||
			(node->eflags & EXEC_FLAG_REWIND) == 0)
		{
			tuplestore_end(node->tuplestorestate);
			node->tuplestorestate = NULL;
			if (outerPlan->chgParam == NULL)
				ExecReScan(outerPlan);
			node->eof_underlying = false;
		}
		else
			tuplestore_rescan(node->tuplestorestate);
	}
	else
	{
		/* 在这种情况下，我们只是透传子查询的输出 */

		/*
		 * 如果子节点的 chgParam 不为 NULL，则计划将由第一次 ExecProcNode 重新扫描。
		 */
		if (outerPlan->chgParam == NULL)
			ExecReScan(outerPlan);
		node->eof_underlying = false;
	}
}
