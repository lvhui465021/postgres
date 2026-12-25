/*-------------------------------------------------------------------------
 *
 * nodeLockRows.c
 * 	  处理 FOR UPDATE/FOR SHARE 行锁定的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeLockRows.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecLockRows		- 获取已锁定的行
 * 		ExecInitLockRows	- 初始化节点和子节点
 * 		ExecEndLockRows		- 关闭节点和子节点
 */

#include "postgres.h"

#include "access/tableam.h"
#include "access/xact.h"
#include "executor/executor.h"
#include "executor/nodeLockRows.h"
#include "foreign/fdwapi.h"
#include "miscadmin.h"
#include "utils/rel.h"


/* ----------------------------------------------------------------
 * 		ExecLockRows
 * ----------------------------------------------------------------
 */
static TupleTableSlot *			/* 返回：元组或 NULL */
ExecLockRows(PlanState *pstate)
{
	LockRowsState *node = castNode(LockRowsState, pstate);
	TupleTableSlot *slot;
	EState	   *estate;
	PlanState  *outerPlan;
	bool		epq_needed;
	ListCell   *lc;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 从节点获取信息
	 */
	estate = node->ps.state;
	outerPlan = outerPlanState(node);

	/*
	 * 如果存在，从子计划获取下一个元组。
	 */
lnext:
	slot = ExecProcNode(outerPlan);

	if (TupIsNull(slot))
	{
		/* 退出前释放 EPQ 机制持有的所有资源 */
		EvalPlanQualEnd(&node->lr_epqstate);
		return NULL;
	}

	/* 除非收到已更新的元组版本，否则不需要 EvalPlanQual */
	epq_needed = false;

	/*
	 * 尝试锁定源元组。（注意 lr_arowMarks 中仅包含加锁的行标记。）
	 */
	foreach(lc, node->lr_arowMarks)
	{
		ExecAuxRowMark *aerm = (ExecAuxRowMark *) lfirst(lc);
		ExecRowMark *erm = aerm->rowmark;
		Datum		datum;
		bool		isNull;
		ItemPointerData tid;
		TM_FailureData tmfd;
		LockTupleMode lockmode;
		int			lockflags = 0;
		TM_Result	test;
		TupleTableSlot *markSlot;

		/* 清除此关系残留的任何测试元组 */
		markSlot = EvalPlanQualSlot(&node->lr_epqstate, erm->relation, erm->rti);
		ExecClearTuple(markSlot);

		/* 如果是子关系，必须检查是否是它产生了该行 */
		if (erm->rti != erm->prti)
		{
			Oid			tableoid;

			datum = ExecGetJunkAttribute(slot,
										 aerm->toidAttNo,
										 &isNull);
			/* 永远不应该得到空值结果... */
			if (isNull)
				elog(ERROR, "tableoid is NULL");
			tableoid = DatumGetObjectId(datum);

			Assert(OidIsValid(erm->relid));
			if (tableoid != erm->relid)
			{
				/* 此子关系当前处于非活跃状态 */
				erm->ermActive = false;
				ItemPointerSetInvalid(&(erm->curCtid));
				continue;
			}
		}
		erm->ermActive = true;

		/* 获取元组的 ctid */
		datum = ExecGetJunkAttribute(slot,
									 aerm->ctidAttNo,
									 &isNull);
		/* 永远不应该得到空值结果... */
		if (isNull)
			elog(ERROR, "ctid is NULL");

		/* 外部表的请求必须传递给其 FDW */
		if (erm->relation->rd_rel->relkind == RELKIND_FOREIGN_TABLE)
		{
			FdwRoutine *fdwroutine;
			bool		updated = false;

			fdwroutine = GetFdwRoutineForRelation(erm->relation, false);
			/* 这应当已经检查过了，但为安全起见再检查一次 */
			if (fdwroutine->RefetchForeignRow == NULL)
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
						 errmsg("cannot lock rows in foreign table \"%s\"",
								RelationGetRelationName(erm->relation))));

			fdwroutine->RefetchForeignRow(estate,
										  erm,
										  datum,
										  markSlot,
										  &updated);
			if (TupIsNull(markSlot))
			{
				/* 无法获取锁，因此跳过此行 */
				goto lnext;
			}

			/*
			 * 如果 FDW 报告元组在加锁前已更新，我们需要执行 EPQ 测试以查看过滤条件
			 * 是否仍然满足
			 */
			if (updated)
				epq_needed = true;

			continue;
		}

		/* 好的，尝试锁定（并获取）该元组 */
		tid = *((ItemPointer) DatumGetPointer(datum));
		switch (erm->markType)
		{
			case ROW_MARK_EXCLUSIVE:
				lockmode = LockTupleExclusive;
				break;
			case ROW_MARK_NOKEYEXCLUSIVE:
				lockmode = LockTupleNoKeyExclusive;
				break;
			case ROW_MARK_SHARE:
				lockmode = LockTupleShare;
				break;
			case ROW_MARK_KEYSHARE:
				lockmode = LockTupleKeyShare;
				break;
			default:
				elog(ERROR, "unsupported rowmark type");
				lockmode = LockTupleNoKeyExclusive; /* 让编译器保持安静 */
				break;
		}

		lockflags = TUPLE_LOCK_FLAG_LOCK_UPDATE_IN_PROGRESS;
		if (!IsolationUsesXactSnapshot())
			lockflags |= TUPLE_LOCK_FLAG_FIND_LAST_VERSION;

		test = table_tuple_lock(erm->relation, &tid, estate->es_snapshot,
								markSlot, estate->es_output_cid,
								lockmode, erm->waitPolicy,
								lockflags,
								&tmfd);

		switch (test)
		{
			case TM_WouldBlock:
				/* 无法在 SKIP LOCKED 模式下锁定元组 */
				goto lnext;

			case TM_SelfModified:

				/*
				 * 目标元组已被当前命令或当前事务中更晚的命令更新或删除。在前一种情况下，
				 * 我们*必须*忽略该元组，以避免重复更新尝试的 "万圣节问题"（Halloween
				 * problem）。在后一种情况下，改而获取已更新的元组或许是合理的，但这样做
				 * 需要修改 heap_update 和 heap_delete，使它们不再抱怨更新"不可见"元组，
				 * 这看起来相当吓人（table_tuple_lock 不会抱怨，但很少有调用方预期
				 * TM_Invisible，我们也不是其中之一）。因此目前将该元组视为已删除而不予
				 * 处理。
				 */
				goto lnext;

			case TM_Ok:

				/*
				 * 成功获取锁，已锁定的元组保存在 markSlot 中，以便在需要时用于下面的
				 * EvalPlanQual 测试。
				 */
				if (tmfd.traversed)
					epq_needed = true;
				break;

			case TM_Updated:
				if (IsolationUsesXactSnapshot())
					ereport(ERROR,
							(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
							 errmsg("could not serialize access due to concurrent update")));
				elog(ERROR, "unexpected table_tuple_lock status: %u",
					 test);
				break;

			case TM_Deleted:
				if (IsolationUsesXactSnapshot())
					ereport(ERROR,
							(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
							 errmsg("could not serialize access due to concurrent delete")));
				/* 元组已删除，因此不要返回它 */
				goto lnext;

			case TM_Invisible:
				elog(ERROR, "attempted to lock invisible tuple");
				break;

			default:
				elog(ERROR, "unrecognized table_tuple_lock status: %u",
					 test);
		}

		/* 记住已锁定元组的 TID，以供 EPQ 测试和 WHERE CURRENT OF 使用 */
		erm->curCtid = tid;
	}

	/*
	 * 如果我们需要执行 EvalPlanQual 测试，则执行它。
	 */
	if (epq_needed)
	{
		/* 初始化 EPQ 机制 */
		EvalPlanQualBegin(&node->lr_epqstate);

		/*
		 * 为了获取未锁定的源行，EPQ 逻辑需要访问被测试元组中的垃圾列（junk column）。
		 */
		EvalPlanQualSetSlot(&node->lr_epqstate, slot);

		/*
		 * 最后，我们可以重新求值该元组。
		 */
		slot = EvalPlanQualNext(&node->lr_epqstate);
		if (TupIsNull(slot))
		{
			/* 已更新的元组未通过过滤条件，因此忽略它并继续 */
			goto lnext;
		}
	}

	/* 获取了全部锁，因此返回当前元组 */
	return slot;
}

/* ----------------------------------------------------------------
 * 		ExecInitLockRows
 *
 * 		这会初始化 LockRows 节点状态结构和该节点的子计划。
 * ----------------------------------------------------------------
 */
LockRowsState *
ExecInitLockRows(LockRows *node, EState *estate, int eflags)
{
	LockRowsState *lrstate;
	Plan	   *outerPlan = outerPlan(node);
	List	   *epq_arowmarks;
	ListCell   *lc;

	/* 检查不支持的标志 */
	Assert(!(eflags & EXEC_FLAG_MARK));

	/*
	 * 创建状态结构
	 */
	lrstate = makeNode(LockRowsState);
	lrstate->ps.plan = (Plan *) node;
	lrstate->ps.state = estate;
	lrstate->ps.ExecProcNode = ExecLockRows;

	/*
	 * 杂项初始化
	 *
	 * LockRows 节点从不调用 ExecQual 或 ExecProject，因此不需要 ExprContext。
	 */

	/*
	 * 初始化结果类型。
	 */
	ExecInitResultTypeTL(&lrstate->ps);

	/*
	 * 然后初始化外表计划
	 */
	outerPlanState(lrstate) = ExecInitNode(outerPlan, estate, eflags);

	/* 节点返回来自外表计划的未修改槽 */
	lrstate->ps.resultopsset = true;
	lrstate->ps.resultops = ExecGetResultSlotOps(outerPlanState(lrstate),
												 &lrstate->ps.resultopsfixed);

	/*
	 * LockRows 节点不执行投影，因此相应地初始化此节点的投影信息
	 */
	lrstate->ps.ps_ProjInfo = NULL;

	/*
	 * 定位此节点负责的 ExecRowMark，并为其构建 ExecAuxRowMark。（InitPlan
	 * 应该已经构建了 ExecRowMark 的全局列表。）
	 */
	lrstate->lr_arowMarks = NIL;
	epq_arowmarks = NIL;
	foreach(lc, node->rowMarks)
	{
		PlanRowMark *rc = lfirst_node(PlanRowMark, lc);
		RangeTblEntry *rte = exec_rt_fetch(rc->rti, estate);
		ExecRowMark *erm;
		ExecAuxRowMark *aerm;

		/* 忽略"父"行标记；它们在运行时无关紧要 */
		if (rc->isParent)
			continue;

		/*
		 * 同时忽略属于已在 ExecDoInitialPruning() 中剪枝的子表的行标记。
		 */
		if (rte->rtekind == RTE_RELATION &&
			!bms_is_member(rc->rti, estate->es_unpruned_relids))
			continue;

		/* 查找 ExecRowMark 并构建 ExecAuxRowMark */
		erm = ExecFindRowMark(estate, rc->rti, false);
		aerm = ExecBuildAuxRowMark(erm, outerPlan->targetlist);

		/*
		 * 只有加锁的行标记进入我们自己的列表。非加锁标记交给 EvalPlanQual 机制。
		 * 这是因为除非我们确实必须执行 EPQ 复检，否则不想费心获取未锁定的行。
		 */
		if (RowMarkRequiresRowShareLock(erm->markType))
			lrstate->lr_arowMarks = lappend(lrstate->lr_arowMarks, aerm);
		else
			epq_arowmarks = lappend(epq_arowmarks, aerm);
	}

	/* 现在我们有了设置 EPQ 状态所需的信息 */
	EvalPlanQualInit(&lrstate->lr_epqstate, estate,
					 outerPlan, epq_arowmarks, node->epqParam, NIL);

	return lrstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndLockRows
 *
 * 		这会关闭子计划并释放分配给此节点的资源。
 * ----------------------------------------------------------------
 */
void
ExecEndLockRows(LockRowsState *node)
{
	/* 我们可能已经关闭了 EPQ，但再调用一次也无妨 */
	EvalPlanQualEnd(&node->lr_epqstate);
	ExecEndNode(outerPlanState(node));
}


void
ExecReScanLockRows(LockRowsState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	/*
	 * 如果子节点的 chgParam 不为空，则首次 ExecProcNode 会重新扫描该计划。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}
