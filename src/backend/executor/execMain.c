/*-------------------------------------------------------------------------
 *
 * execMain.c
 * 	  顶层执行器接口例程
 *
 * 接口例程
 * 	ExecutorStart()
 * 	ExecutorRun()
 * 	ExecutorFinish()
 * 	ExecutorEnd()
 *
 * 	这四个过程是执行器的外部接口。每种情况下都需要查询描述符作为参数。
 *
 * 	ExecutorStart 必须在任何查询计划开始执行时调用，ExecutorEnd 必须始终在计划执行结束时调用（除非因错误而中止）。
 *
 * 	ExecutorRun 接受 direction 和 count 参数，指定计划是正向执行、反向执行，以及处理多少个元组。在某些情况下，可以多次调用 ExecutorRun 以处理计划的全部元组。也可以提前停止而不执行完整个计划（但仅限 SELECT）。
 *
 * 	ExecutorFinish 必须在最后一次 ExecutorRun 调用之后、ExecutorEnd 之前调用。仅在 EXPLAIN 情况下可以省略，且此时也应省略 ExecutorRun。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/execMain.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/sysattr.h"
#include "access/table.h"
#include "access/tableam.h"
#include "access/tupconvert.h"
#include "access/xact.h"
#include "catalog/namespace.h"
#include "catalog/partition.h"
#include "commands/matview.h"
#include "commands/trigger.h"
#include "executor/executor.h"
#include "executor/execPartition.h"
#include "executor/instrument.h"
#include "executor/nodeSubplan.h"
#include "foreign/fdwapi.h"
#include "mb/pg_wchar.h"
#include "miscadmin.h"
#include "nodes/queryjumble.h"
#include "parser/parse_relation.h"
#include "pgstat.h"
#include "rewrite/rewriteHandler.h"
#include "tcop/utility.h"
#include "utils/acl.h"
#include "utils/backend_status.h"
#include "utils/lsyscache.h"
#include "utils/partcache.h"
#include "utils/rls.h"
#include "utils/snapmgr.h"


/* 供插件在 ExecutorStart/Run/Finish/End 中获取控制权的钩子函数 */
ExecutorStart_hook_type ExecutorStart_hook = NULL;
ExecutorRun_hook_type ExecutorRun_hook = NULL;
ExecutorFinish_hook_type ExecutorFinish_hook = NULL;
ExecutorEnd_hook_type ExecutorEnd_hook = NULL;

/* 供插件在 ExecCheckPermissions() 中获取控制权的钩子函数 */
ExecutorCheckPerms_hook_type ExecutorCheckPerms_hook = NULL;

/* 仅在本模块内部使用的局部例程声明 */
static void InitPlan(QueryDesc *queryDesc, int eflags);
static void CheckValidRowMarkRel(Relation rel, RowMarkType markType);
static void ExecPostprocessPlan(EState *estate);
static void ExecEndPlan(PlanState *planstate, EState *estate);
static void ExecutePlan(QueryDesc *queryDesc,
						CmdType operation,
						bool sendTuples,
						uint64 numberTuples,
						ScanDirection direction,
						DestReceiver *dest);
static bool ExecCheckPermissionsModified(Oid relOid, Oid userid,
										 Bitmapset *modifiedCols,
										 AclMode requiredPerms);
static void ExecCheckXactReadOnly(PlannedStmt *plannedstmt);
static void EvalPlanQualStart(EPQState *epqstate, Plan *planTree);
static void ReportNotNullViolationError(ResultRelInfo *resultRelInfo,
										TupleTableSlot *slot,
										EState *estate, int attnum);

/* 局部声明结束 */


/* ----------------------------------------------------------------
 * 		ExecutorStart
 *
 * 		此例程必须在任何查询计划开始执行时调用
 *
 * 接收此前由 CreateQueryDesc 创建的 QueryDesc（之所以分离，只是因为有些地方将 QueryDesc 用于工具命令）。QueryDesc 的 tupDesc 字段会被填充以描述将要返回的元组，同时设置内部字段（estate 和 planstate）。
 *
 * eflags 包含如 executor.h 中所述的标志位。
 *
 * 注意：调用此函数时的 CurrentMemoryContext 将成为本次执行器调用所使用的每查询上下文的父上下文。
 *
 * 我们提供了一个函数钩子变量，允许可加载插件在调用 ExecutorStart 时获得控制权。此类插件通常会调用 standard_ExecutorStart()。
 *
 * ----------------------------------------------------------------
 */
void
ExecutorStart(QueryDesc *queryDesc, int eflags)
{
	/*
	 * 在某些情况下（例如 EXECUTE 语句或扩展查询协议中的 execute 消息），query_id 尚未上报，因此现在上报。
	 *
	 * 注意，多次上报 query_id 是无害的，因为如果顶层 query_id 已经上报，该调用会被忽略。
	 */
	pgstat_report_query_id(queryDesc->plannedstmt->queryId, false);

	if (ExecutorStart_hook)
		(*ExecutorStart_hook) (queryDesc, eflags);
	else
		standard_ExecutorStart(queryDesc, eflags);
}

void
standard_ExecutorStart(QueryDesc *queryDesc, int eflags)
{
	EState	   *estate;
	MemoryContext oldcontext;

	/* 合理性检查：queryDesc 必须尚未启动 */
	Assert(queryDesc != NULL);
	Assert(queryDesc->estate == NULL);

	/* 调用方必须确保查询的快照处于活动状态 */
	Assert(GetActiveSnapshot() == queryDesc->snapshot);

	/*
	 * 如果事务是只读的，需要检查是否计划对非临时表进行任何写入操作。EXPLAIN 被视为只读。
	 *
	 * 不允许在并行模式下写入。支持 UPDATE 和 DELETE 将需要：(a) 将 combo CID 哈希表存储在共享内存中，而不是仅在并行开始时同步一次；以及 (b) 找到替代方案来取代 heap_update() 对 xmax 实现互斥的依赖。INSERT 可能没有这些问题，但为简化检查我们也禁止了它。
	 *
	 * 在 CommandCounterIncrement 及其他地方，我们针对在并行模式下执行不安全操作有更底层的防御，但这里能提供更友好的错误消息。
	 */
	if ((XactReadOnly || IsInParallelMode()) &&
		!(eflags & EXEC_FLAG_EXPLAIN_ONLY))
		ExecCheckXactReadOnly(queryDesc->plannedstmt);

	/*
	 * 构建 EState，切换到每查询内存上下文以进行启动。
	 */
	estate = CreateExecutorState();
	queryDesc->estate = estate;

	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	/*
	 * 从 queryDesc 填入外部参数（如有）；并为内部参数分配工作空间
	 */
	estate->es_param_list_info = queryDesc->params;

	if (queryDesc->plannedstmt->paramExecTypes != NIL)
	{
		int			nParamExec;

		nParamExec = list_length(queryDesc->plannedstmt->paramExecTypes);
		estate->es_param_exec_vals = (ParamExecData *)
			palloc0_array(ParamExecData, nParamExec);
	}

	/* 我们现在要求所有调用方都提供 sourceText */
	Assert(queryDesc->sourceText != NULL);
	estate->es_sourceText = queryDesc->sourceText;

	/*
	 * 从 queryDesc 填入查询环境（如有）。
	 */
	estate->es_queryEnv = queryDesc->queryEnv;

	/*
	 * 如果是非只读查询，设置用于标记输出元组的命令标识符
	 */
	switch (queryDesc->operation)
	{
		case CMD_SELECT:

			/*
			 * SELECT FOR [KEY] UPDATE/SHARE 以及修改数据的 CTE 需要标记元组
			 */
			if (queryDesc->plannedstmt->rowMarks != NIL ||
				queryDesc->plannedstmt->hasModifyingCTE)
				estate->es_output_cid = GetCurrentCommandId(true);

			/*
			 * 不含修改数据 CTE 的 SELECT 不可能将触发器加入队列，因此强制使用跳过触发器模式。这只是一个边际效率优化，因为 AfterTriggerBeginQuery/AfterTriggerEndQuery 并不是很昂贵，但顺便做一下也无妨。
			 */
			if (!queryDesc->plannedstmt->hasModifyingCTE)
				eflags |= EXEC_FLAG_SKIP_TRIGGERS;
			break;

		case CMD_INSERT:
		case CMD_DELETE:
		case CMD_UPDATE:
		case CMD_MERGE:
			estate->es_output_cid = GetCurrentCommandId(true);
			break;

		default:
			elog(ERROR, "unrecognized operation code: %d",
				 (int) queryDesc->operation);
			break;
	}

	/*
	 * 将其余重要信息复制到 EState 中
	 */
	estate->es_snapshot = RegisterSnapshot(queryDesc->snapshot);
	estate->es_crosscheck_snapshot = RegisterSnapshot(queryDesc->crosscheck_snapshot);
	estate->es_top_eflags = eflags;
	estate->es_instrument = queryDesc->instrument_options;
	estate->es_jit_flags = queryDesc->plannedstmt->jitFlags;

	/*
	 * 如果扩展已通过 query_instr_options 请求了查询级性能插桩，则进行设置。确保扩展自身未分配 query_instr。
	 */
	Assert(queryDesc->query_instr == NULL);
	if (queryDesc->query_instr_options)
		queryDesc->query_instr = InstrAlloc(queryDesc->query_instr_options);

	/*
	 * 建立 AFTER 触发器语句上下文，除非被告知不要这样做，或处于仅 EXPLAIN 模式（此时不会调用 ExecutorFinish）。
	 */
	if (!(eflags & (EXEC_FLAG_SKIP_TRIGGERS | EXEC_FLAG_EXPLAIN_ONLY)))
		AfterTriggerBeginQuery();

	/*
	 * 初始化计划状态树
	 */
	InitPlan(queryDesc, eflags);

	MemoryContextSwitchTo(oldcontext);
}

/* ----------------------------------------------------------------
 * 		ExecutorRun
 *
 * 		这是执行器模块的主例程。它从 traffic cop 接收查询描述符并执行查询计划。
 *
 * 		必须已经调用过 ExecutorStart。
 *
 * 		如果 direction 为 NoMovementScanDirection，则除启动/关闭目标接收器外不做任何操作。否则，沿指定方向检索最多 'count' 个元组。
 *
 * 		注意：count = 0 被解释为无 portal 限制，即运行至完成。另请注意，count 限制仅适用于检索出的元组，而不适用于例如 ModifyTable 计划节点插入/更新/删除的元组。
 *
 * 		无返回值，但输出元组（如有）会发送到 QueryDesc 中指定的目标接收器；顶层处理的元组数可在 estate->es_processed 中找到。所有 ExecutorRun 调用中处理的元组总数可在 estate->es_total_processed 中找到。
 *
 * 		我们提供了一个函数钩子变量，允许可加载插件在调用 ExecutorRun 时获得控制权。此类插件通常会调用 standard_ExecutorRun()。
 *
 * ----------------------------------------------------------------
 */
void
ExecutorRun(QueryDesc *queryDesc,
			ScanDirection direction, uint64 count)
{
	if (ExecutorRun_hook)
		(*ExecutorRun_hook) (queryDesc, direction, count);
	else
		standard_ExecutorRun(queryDesc, direction, count);
}

void
standard_ExecutorRun(QueryDesc *queryDesc,
					 ScanDirection direction, uint64 count)
{
	EState	   *estate;
	CmdType		operation;
	DestReceiver *dest;
	bool		sendTuples;
	MemoryContext oldcontext;

	/* 合理性检查 */
	Assert(queryDesc != NULL);

	estate = queryDesc->estate;

	Assert(estate != NULL);
	Assert(!(estate->es_top_eflags & EXEC_FLAG_EXPLAIN_ONLY));

	/* 调用方必须确保查询的快照处于活动状态 */
	Assert(GetActiveSnapshot() == estate->es_snapshot);

	/*
	 * 切换到每查询内存上下文
	 */
	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	/* 允许对执行器整体运行时间进行性能插桩 */
	if (queryDesc->query_instr)
		InstrStart(queryDesc->query_instr);

	/*
	 * 从查询描述符和查询特性中提取信息。
	 */
	operation = queryDesc->operation;
	dest = queryDesc->dest;

	/*
	 * 如果将要发出元组，则启动元组接收器
	 */
	estate->es_processed = 0;

	sendTuples = (operation == CMD_SELECT ||
				  queryDesc->plannedstmt->hasReturning);

	if (sendTuples)
		dest->rStartup(dest, operation, queryDesc->tupDesc);

	/*
	 * 运行计划，除非方向为 NoMovement。
	 *
	 * 注意：如果之前的调用已在用户指定的获取方向上到达数据末尾，pquery.c 会选择 NoMovement。这很重要，因为执行器的多个部分在报告 EOF 后再次被调用时可能会行为异常。例如，heapam.c 实际上会重新启动堆扫描并重新返回其全部数据。此外，在完成并行执行后如果出现额外的（必然是非并行的）执行请求，并行计划是否能正常工作也存疑。（那种情况应该能工作，但尚未经过测试。）
	 */
	if (!ScanDirectionIsNoMovement(direction))
		ExecutePlan(queryDesc,
					operation,
					sendTuples,
					count,
					direction,
					dest);

	/*
	 * 更新 es_total_processed 以跟踪多次 ExecutorRun() 调用累计处理的元组数。
	 */
	estate->es_total_processed += estate->es_processed;

	/*
	 * 如果启动了元组接收器，则将其关闭
	 */
	if (sendTuples)
		dest->rShutdown(dest);

	if (queryDesc->query_instr)
		InstrStop(queryDesc->query_instr);

	MemoryContextSwitchTo(oldcontext);
}

/* ----------------------------------------------------------------
 * 		ExecutorFinish
 *
 * 		此例程必须在最后一次 ExecutorRun 调用之后调用。它执行诸如触发 AFTER 触发器之类的清理工作。它与 ExecutorEnd 分离是因为 EXPLAIN ANALYZE 需要将这些动作计入总运行时间。
 *
 * 		我们提供了一个函数钩子变量，允许可加载插件在调用 ExecutorFinish 时获得控制权。此类插件通常会调用 standard_ExecutorFinish()。
 *
 * ----------------------------------------------------------------
 */
void
ExecutorFinish(QueryDesc *queryDesc)
{
	if (ExecutorFinish_hook)
		(*ExecutorFinish_hook) (queryDesc);
	else
		standard_ExecutorFinish(queryDesc);
}

void
standard_ExecutorFinish(QueryDesc *queryDesc)
{
	EState	   *estate;
	MemoryContext oldcontext;

	/* 合理性检查 */
	Assert(queryDesc != NULL);

	estate = queryDesc->estate;

	Assert(estate != NULL);
	Assert(!(estate->es_top_eflags & EXEC_FLAG_EXPLAIN_ONLY));

	/* 每个执行器实例应运行且仅运行一次 */
	Assert(!estate->es_finished);

	/* 切换到每查询内存上下文 */
	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	/* 允许对执行器整体运行时间进行性能插桩 */
	if (queryDesc->query_instr)
		InstrStart(queryDesc->query_instr);

	/* 将 ModifyTable 节点运行至完成 */
	ExecPostprocessPlan(estate);

	/* 执行已入队的 AFTER 触发器，除非被告知不要这样做 */
	if (!(estate->es_top_eflags & EXEC_FLAG_SKIP_TRIGGERS))
		AfterTriggerEndQuery(estate);

	if (queryDesc->query_instr)
		InstrStop(queryDesc->query_instr);

	MemoryContextSwitchTo(oldcontext);

	estate->es_finished = true;
}

/* ----------------------------------------------------------------
 * 		ExecutorEnd
 *
 * 		此例程必须在任何查询计划执行结束时调用
 *
 * 		我们提供了一个函数钩子变量，允许可加载插件在调用 ExecutorEnd 时获得控制权。此类插件通常会调用 standard_ExecutorEnd()。
 *
 * ----------------------------------------------------------------
 */
void
ExecutorEnd(QueryDesc *queryDesc)
{
	if (ExecutorEnd_hook)
		(*ExecutorEnd_hook) (queryDesc);
	else
		standard_ExecutorEnd(queryDesc);
}

void
standard_ExecutorEnd(QueryDesc *queryDesc)
{
	EState	   *estate;
	MemoryContext oldcontext;

	/* 合理性检查 */
	Assert(queryDesc != NULL);

	estate = queryDesc->estate;

	Assert(estate != NULL);

	if (estate->es_parallel_workers_to_launch > 0)
		pgstat_update_parallel_workers_stats((PgStat_Counter) estate->es_parallel_workers_to_launch,
											 (PgStat_Counter) estate->es_parallel_workers_launched);

	/*
	 * 检查是否已调用过 ExecutorFinish（除非处于仅 EXPLAIN 模式）。此 Assert 是必需的，因为 ExecutorFinish 是 9.1 新增的，调用方可能会忘记调用它。
	 */
	Assert(estate->es_finished ||
		   (estate->es_top_eflags & EXEC_FLAG_EXPLAIN_ONLY));

	/*
	 * 切换到每查询内存上下文以运行 ExecEndPlan
	 */
	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	ExecEndPlan(queryDesc->planstate, estate);

	/* 释放我们的快照 */
	UnregisterSnapshot(estate->es_snapshot);
	UnregisterSnapshot(estate->es_crosscheck_snapshot);

	/*
	 * 销毁上下文之前必须先切出
	 */
	MemoryContextSwitchTo(oldcontext);

	/*
	 * 释放 EState 和每查询内存上下文。这应当释放执行器分配的一切资源。
	 */
	FreeExecutorState(estate);

	/* 重置不再指向任何有效对象的 queryDesc 字段 */
	queryDesc->tupDesc = NULL;
	queryDesc->estate = NULL;
	queryDesc->planstate = NULL;
	queryDesc->query_instr = NULL;
}

/* ----------------------------------------------------------------
 * 		ExecutorRewind
 *
 * 		可在已打开的 queryDesc 上调用此例程以将其倒回起始位置。
 * ----------------------------------------------------------------
 */
void
ExecutorRewind(QueryDesc *queryDesc)
{
	EState	   *estate;
	MemoryContext oldcontext;

	/* 合理性检查 */
	Assert(queryDesc != NULL);

	estate = queryDesc->estate;

	Assert(estate != NULL);

	/* 对更新查询执行重新扫描大概是不合理的 */
	Assert(queryDesc->operation == CMD_SELECT);

	/*
	 * 切换到每查询内存上下文
	 */
	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	/*
	 * 重新扫描计划
	 */
	ExecReScan(queryDesc->planstate);

	MemoryContextSwitchTo(oldcontext);
}


/*
 * ExecCheckPermissions
 * 		检查查询中所提及关系的访问权限
 *
 * 如果权限充足则返回 true。否则，若 ereport_on_violation 为 true 则抛出相应错误，若为 false 则仅返回 false。
 *
 * 注意：此函数*不*处理行级安全策略（即 RLS）。如果通过此权限检查后将向用户返回行，则还需要咨询 RLS（以及 check_enable_rls()）。
 *
 * 参见 rewrite/rowsecurity.c。
 *
 * 注意：rangeTable 不再由我们使用，但保留给可能仍希望查看 RTE 的钩子函数。
 */
bool
ExecCheckPermissions(List *rangeTable, List *rteperminfos,
					 bool ereport_on_violation)
{
	ListCell   *l;
	bool		result = true;

#ifdef USE_ASSERT_CHECKING
	Bitmapset  *indexset = NULL;

	/* 检查 rteperminfos 与 rangeTable 是否一致 */
	foreach(l, rangeTable)
	{
		RangeTblEntry *rte = lfirst_node(RangeTblEntry, l);

		if (rte->perminfoindex != 0)
		{
			/* 合理性检查 */

			/*
			 * 只有关系 RTE 以及曾经是关系 RTE 的子查询 RTE（视图）才会设置其 perminfoindex。
			 */
			Assert(rte->rtekind == RTE_RELATION ||
				   (rte->rtekind == RTE_SUBQUERY &&
					rte->relkind == RELKIND_VIEW));

			(void) getRTEPermissionInfo(rteperminfos, rte);
			/* 不允许一对多映射 */
			Assert(!bms_is_member(rte->perminfoindex, indexset));
			indexset = bms_add_member(indexset, rte->perminfoindex);
		}
	}

	/* 所有 rteperminfos 均被引用 */
	Assert(bms_num_members(indexset) == list_length(rteperminfos));
#endif

	foreach(l, rteperminfos)
	{
		RTEPermissionInfo *perminfo = lfirst_node(RTEPermissionInfo, l);

		Assert(OidIsValid(perminfo->relid));
		result = ExecCheckOneRelPerms(perminfo);
		if (!result)
		{
			if (ereport_on_violation)
				aclcheck_error(ACLCHECK_NO_PRIV,
							   get_relkind_objtype(get_rel_relkind(perminfo->relid)),
							   get_rel_name(perminfo->relid));
			return false;
		}
	}

	if (ExecutorCheckPerms_hook)
		result = (*ExecutorCheckPerms_hook) (rangeTable, rteperminfos,
											 ereport_on_violation);
	return result;
}

/*
 * ExecCheckOneRelPerms
 * 		检查单个关系的访问权限。
 */
bool
ExecCheckOneRelPerms(RTEPermissionInfo *perminfo)
{
	AclMode		requiredPerms;
	AclMode		relPerms;
	AclMode		remainingPerms;
	Oid			userid;
	Oid			relOid = perminfo->relid;

	requiredPerms = perminfo->requiredPerms;
	Assert(requiredPerms != 0);

	/*
	 * 用于检查权限的 userid：除非有 setuid 指示，否则使用当前用户。
	 *
	 * 注意：目前 GetUserId() 足够快，对每个关系单独调用一次并无害处。如果将来不再如此，可以在 ExecCheckPermissions 中调用一次并从那里向下传递 userid。不过目前无需引入额外的复杂性。
	 */
	userid = OidIsValid(perminfo->checkAsUser) ?
		perminfo->checkAsUser : GetUserId();

	/*
	 * 我们必须拥有 requiredPerms 中的*所有*位，但部分位可以由列级权限而非关系级权限满足。首先移除已由关系级权限满足的任何位。
	 */
	relPerms = pg_class_aclmask(relOid, userid, requiredPerms, ACLMASK_ALL);
	remainingPerms = requiredPerms & ~relPerms;
	if (remainingPerms != 0)
	{
		int			col = -1;

		/*
		 * 如果缺少仅存在于关系级的任何权限，则可以直接判定失败。
		 */
		if (remainingPerms & ~(ACL_SELECT | ACL_INSERT | ACL_UPDATE))
			return false;

		/*
		 * 检查是否拥有列级所需的权限。
		 *
		 * 注意：失败时仅报告表级错误；如果拥有部分而非全部列权限，若能报告列级错误会更好。
		 */
		if (remainingPerms & ACL_SELECT)
		{
			/*
			 * 当查询未显式引用任何列时（例如 SELECT COUNT(*) FROM table），按照 SQL 规范，只要我们对该关系的任一列拥有 SELECT 权限，就允许该查询。
			 */
			if (bms_is_empty(perminfo->selectedCols))
			{
				if (pg_attribute_aclcheck_all(relOid, userid, ACL_SELECT,
											  ACLMASK_ANY) != ACLCHECK_OK)
					return false;
			}

			while ((col = bms_next_member(perminfo->selectedCols, col)) >= 0)
			{
				/* 位编号偏移了 FirstLowInvalidHeapAttributeNumber */
				AttrNumber	attno = col + FirstLowInvalidHeapAttributeNumber;

				if (attno == InvalidAttrNumber)
				{
					/* 整行引用，必须拥有所有列的权限 */
					if (pg_attribute_aclcheck_all(relOid, userid, ACL_SELECT,
												  ACLMASK_ALL) != ACLCHECK_OK)
						return false;
				}
				else
				{
					if (pg_attribute_aclcheck(relOid, attno, userid,
											  ACL_SELECT) != ACLCHECK_OK)
						return false;
				}
			}
		}

		/*
		 * 对于 remainingPerms 指定的 INSERT 和 UPDATE 权限，对被修改列的处理基本相同。
		 */
		if (remainingPerms & ACL_INSERT &&
			!ExecCheckPermissionsModified(relOid,
										  userid,
										  perminfo->insertedCols,
										  ACL_INSERT))
			return false;

		if (remainingPerms & ACL_UPDATE &&
			!ExecCheckPermissionsModified(relOid,
										  userid,
										  perminfo->updatedCols,
										  ACL_UPDATE))
			return false;
	}
	return true;
}

/*
 * ExecCheckPermissionsModified
 * 		检查单个关系的 INSERT 或 UPDATE 访问权限（这两者统一处理）。
 */
static bool
ExecCheckPermissionsModified(Oid relOid, Oid userid, Bitmapset *modifiedCols,
							 AclMode requiredPerms)
{
	int			col = -1;

	/*
	 * 当查询未显式更新任何列时，只要对该关系的任一列拥有权限，就允许该查询。这是为了处理 SELECT FOR UPDATE 以及 UPDATE 中可能出现的边界情况。
	 */
	if (bms_is_empty(modifiedCols))
	{
		if (pg_attribute_aclcheck_all(relOid, userid, requiredPerms,
									  ACLMASK_ANY) != ACLCHECK_OK)
			return false;
	}

	while ((col = bms_next_member(modifiedCols, col)) >= 0)
	{
		/* 位编号偏移了 FirstLowInvalidHeapAttributeNumber */
		AttrNumber	attno = col + FirstLowInvalidHeapAttributeNumber;

		if (attno == InvalidAttrNumber)
		{
			/* 这里不可能出现整行引用 */
			elog(ERROR, "whole-row update is not implemented");
		}
		else
		{
			if (pg_attribute_aclcheck(relOid, attno, userid,
									  requiredPerms) != ACLCHECK_OK)
				return false;
		}
	}
	return true;
}

/*
 * 检查查询是否暗示对非临时表进行任何写入；除非处于并行模式，此时甚至不允许对临时表进行写入。
 *
 * 注意：在热备（Hot Standby）中，这需要像并行模式一样拒绝对临时表的写入；但热备从一开始就不可能创建任何临时表，因此无需检查这一点。
 */
static void
ExecCheckXactReadOnly(PlannedStmt *plannedstmt)
{
	ListCell   *l;

	/*
	 * 如果在并行模式下请求了对表（临时或非临时）的写权限，则报错；否则对任何非临时表报错。
	 */
	foreach(l, plannedstmt->permInfos)
	{
		RTEPermissionInfo *perminfo = lfirst_node(RTEPermissionInfo, l);

		if ((perminfo->requiredPerms & (~ACL_SELECT)) == 0)
			continue;

		if (isTempNamespace(get_rel_namespace(perminfo->relid)))
			continue;

		PreventCommandIfReadOnly(CreateCommandName((Node *) plannedstmt));
	}

	if (plannedstmt->commandType != CMD_SELECT || plannedstmt->hasModifyingCTE)
		PreventCommandIfParallelMode(CreateCommandName((Node *) plannedstmt));
}


/* ----------------------------------------------------------------
 * 		InitPlan
 *
 * 		初始化查询计划：打开文件、分配存储并启动规则管理器
 * ----------------------------------------------------------------
 */
static void
InitPlan(QueryDesc *queryDesc, int eflags)
{
	CmdType		operation = queryDesc->operation;
	PlannedStmt *plannedstmt = queryDesc->plannedstmt;
	Plan	   *plan = plannedstmt->planTree;
	List	   *rangeTable = plannedstmt->rtable;
	EState	   *estate = queryDesc->estate;
	PlanState  *planstate;
	TupleDesc	tupType;
	ListCell   *l;
	int			i;

	/*
	 * 执行权限检查
	 */
	ExecCheckPermissions(rangeTable, plannedstmt->permInfos, true);

	/*
	 * 初始化节点的执行状态
	 */
	ExecInitRangeTable(estate, rangeTable, plannedstmt->permInfos,
					   bms_copy(plannedstmt->unprunableRelids));

	estate->es_plannedstmt = plannedstmt;
	estate->es_part_prune_infos = plannedstmt->partPruneInfos;

	/*
	 * 执行运行期 "初始" 分区剪枝，以识别包含 PartitionPruneInfo 的计划节点（如 Append）下哪些子计划不会被执行。剪枝结果是待执行子计划索引的位图集合（bitmapset），保存在 es_part_prune_results 中。这些结果对应于每个 PartitionPruneInfo 条目，且 es_part_prune_results 列表与 es_part_prune_infos 一一对应。
	 */
	ExecDoInitialPruning(estate);

	/*
	 * 接下来，根据 PlanRowMark（如有）构建 ExecRowMark 数组。
	 */
	if (plannedstmt->rowMarks)
	{
		estate->es_rowmarks = (ExecRowMark **)
			palloc0_array(ExecRowMark *, estate->es_range_table_size);
		foreach(l, plannedstmt->rowMarks)
		{
			PlanRowMark *rc = (PlanRowMark *) lfirst(l);
			RangeTblEntry *rte = exec_rt_fetch(rc->rti, estate);
			Oid			relid;
			Relation	relation;
			ExecRowMark *erm;

			/* 忽略 "父" rowmark；它们在运行期无关紧要 */
			if (rc->isParent)
				continue;

			/*
			 * 同时忽略属于已在 ExecDoInitialPruning() 中被剪枝的子表的 rowmark。
			 */
			if (rte->rtekind == RTE_RELATION &&
				!bms_is_member(rc->rti, estate->es_unpruned_relids))
				continue;

			/* 获取关系的 OID（若是子查询则产生 InvalidOid） */
			relid = rte->relid;

			/* 如果此标记类型需要访问关系，则打开该关系 */
			switch (rc->markType)
			{
				case ROW_MARK_EXCLUSIVE:
				case ROW_MARK_NOKEYEXCLUSIVE:
				case ROW_MARK_SHARE:
				case ROW_MARK_KEYSHARE:
				case ROW_MARK_REFERENCE:
					relation = ExecGetRangeTableRelation(estate, rc->rti, false);
					break;
				case ROW_MARK_COPY:
					/* 无需访问物理表 */
					relation = NULL;
					break;
				default:
					elog(ERROR, "unrecognized markType: %d", rc->markType);
					relation = NULL;	/* 避免编译器警告 */
					break;
			}

			/* 检查该关系是否为合法的标记目标 */
			if (relation)
				CheckValidRowMarkRel(relation, rc->markType);

			erm = palloc_object(ExecRowMark);
			erm->relation = relation;
			erm->relid = relid;
			erm->rti = rc->rti;
			erm->prti = rc->prti;
			erm->rowmarkId = rc->rowmarkId;
			erm->markType = rc->markType;
			erm->strength = rc->strength;
			erm->waitPolicy = rc->waitPolicy;
			erm->ermActive = false;
			ItemPointerSetInvalid(&(erm->curCtid));
			erm->ermExtra = NULL;

			Assert(erm->rti > 0 && erm->rti <= estate->es_range_table_size &&
				   estate->es_rowmarks[erm->rti - 1] == NULL);

			estate->es_rowmarks[erm->rti - 1] = erm;
		}
	}

	/*
	 * 将执行器的元组表初始化为空。
	 */
	estate->es_tupleTable = NIL;

	/* 表明此 EState 不用于 EPQ */
	estate->es_epq_active = NULL;

	/*
	 * 为每个 SubPlan 初始化私有状态信息。必须在主查询树上运行 ExecInitNode 之前执行此操作，因为 ExecInitSubPlan 期望能够找到这些条目。
	 */
	Assert(estate->es_subplanstates == NIL);
	i = 1;						/* 子计划索引从 1 开始计数 */
	foreach(l, plannedstmt->subplans)
	{
		Plan	   *subplan = (Plan *) lfirst(l);
		PlanState  *subplanstate;
		int			sp_eflags;

		/*
		 * 子计划永远不需要执行 BACKWARD 扫描或 MARK/RESTORE。如果它是无参数子计划（非 initplan），我们建议它做好高效处理 REWIND 的准备；否则无需如此。
		 */
		sp_eflags = eflags
			& ~(EXEC_FLAG_REWIND | EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK);
		if (bms_is_member(i, plannedstmt->rewindPlanIDs))
			sp_eflags |= EXEC_FLAG_REWIND;

		subplanstate = ExecInitNode(subplan, estate, sp_eflags);

		estate->es_subplanstates = lappend(estate->es_subplanstates,
										   subplanstate);

		i++;
	}

	/*
	 * 为查询树中的所有节点初始化私有状态信息。这会打开文件、分配存储，使我们准备好开始处理元组。
	 */
	planstate = ExecInitNode(plan, estate, eflags);

	/*
	 * 获取描述待返回元组类型的元组描述符。
	 */
	tupType = ExecGetResultType(planstate);

	/*
	 * 如有需要，初始化 junk filter。如果顶层目标列表中存在任何垃圾属性（junk attr），SELECT 查询需要一个过滤器。
	 */
	if (operation == CMD_SELECT)
	{
		bool		junk_filter_needed = false;
		ListCell   *tlist;

		foreach(tlist, plan->targetlist)
		{
			TargetEntry *tle = (TargetEntry *) lfirst(tlist);

			if (tle->resjunk)
			{
				junk_filter_needed = true;
				break;
			}
		}

		if (junk_filter_needed)
		{
			JunkFilter *j;
			TupleTableSlot *slot;

			slot = ExecInitExtraTupleSlot(estate, NULL, &TTSOpsVirtual);
			j = ExecInitJunkFilter(planstate->plan->targetlist,
								   slot);
			estate->es_junkFilter = j;

			/* 希望返回清理后的元组类型 */
			tupType = j->jf_cleanTupType;
		}
	}

	queryDesc->tupDesc = tupType;
	queryDesc->planstate = planstate;
}

/*
 * 检查拟议的结果关系对于该操作是否为合法目标
 *
 * 通常解析器和/或规划器应该已经发现此类错误，但这里还是确认一下。
 *
 * 对于 INSERT ON CONFLICT，无论实际是否发生冲突，结果关系都必须支持 onConflictAction。
 *
 * 对于 MERGE，mergeActions 是可能执行的动作列表。无论是否所有动作都会被执行，结果关系都必须支持每一个动作。
 *
 * 注意：修改此函数时，可能也需要查看 CheckValidRowMarkRel。
 */
void
CheckValidResultRel(ResultRelInfo *resultRelInfo, CmdType operation,
					OnConflictAction onConflictAction, List *mergeActions)
{
	Relation	resultRel = resultRelInfo->ri_RelationDesc;
	FdwRoutine *fdwroutine;

	/* 期望获得由 InitResultRelInfo() 生成的完整 ResultRelInfo。 */
	Assert(resultRelInfo->ri_needLockTagTuple ==
		   IsInplaceUpdateRelation(resultRel));

	switch (resultRel->rd_rel->relkind)
	{
		case RELKIND_RELATION:
		case RELKIND_PARTITIONED_TABLE:

			/*
			 * 对于 MERGE，检查目标关系是否支持每个动作。对于其他操作，只需检查操作本身。
			 */
			if (operation == CMD_MERGE)
				foreach_node(MergeAction, action, mergeActions)
					CheckCmdReplicaIdentity(resultRel, action->commandType);
			else
				CheckCmdReplicaIdentity(resultRel, operation);

			/*
			 * 对于 INSERT ON CONFLICT DO UPDATE，还需额外检查目标关系是否支持 UPDATE。
			 */
			if (onConflictAction == ONCONFLICT_UPDATE)
				CheckCmdReplicaIdentity(resultRel, CMD_UPDATE);
			break;
		case RELKIND_SEQUENCE:
			ereport(ERROR,
					(errcode(ERRCODE_WRONG_OBJECT_TYPE),
					 errmsg("cannot change sequence \"%s\"",
							RelationGetRelationName(resultRel))));
			break;
		case RELKIND_TOASTVALUE:
			ereport(ERROR,
					(errcode(ERRCODE_WRONG_OBJECT_TYPE),
					 errmsg("cannot change TOAST relation \"%s\"",
							RelationGetRelationName(resultRel))));
			break;
		case RELKIND_VIEW:

			/*
			 * 仅当存在合适的 INSTEAD OF 触发器时才允许。否则报错，但省略 errdetail，因为手头没有相关现成信息（且考虑到这实在不应发生，不值得大费周章去获取）。
			 */
			if (!view_has_instead_trigger(resultRel, operation, mergeActions))
				error_view_not_updatable(resultRel, operation, mergeActions,
										 NULL);
			break;
		case RELKIND_MATVIEW:
			if (!MatViewIncrementalMaintenanceIsEnabled())
				ereport(ERROR,
						(errcode(ERRCODE_WRONG_OBJECT_TYPE),
						 errmsg("cannot change materialized view \"%s\"",
								RelationGetRelationName(resultRel))));
			break;
		case RELKIND_FOREIGN_TABLE:
			/* 仅当 FDW 支持时才允许 */
			fdwroutine = resultRelInfo->ri_FdwRoutine;
			switch (operation)
			{
				case CMD_INSERT:
					if (fdwroutine->ExecForeignInsert == NULL)
						ereport(ERROR,
								(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
								 errmsg("cannot insert into foreign table \"%s\"",
										RelationGetRelationName(resultRel))));
					if (fdwroutine->IsForeignRelUpdatable != NULL &&
						(fdwroutine->IsForeignRelUpdatable(resultRel) & (1 << CMD_INSERT)) == 0)
						ereport(ERROR,
								(errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
								 errmsg("foreign table \"%s\" does not allow inserts",
										RelationGetRelationName(resultRel))));
					break;
				case CMD_UPDATE:
					if (fdwroutine->ExecForeignUpdate == NULL)
						ereport(ERROR,
								(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
								 errmsg("cannot update foreign table \"%s\"",
										RelationGetRelationName(resultRel))));
					if (fdwroutine->IsForeignRelUpdatable != NULL &&
						(fdwroutine->IsForeignRelUpdatable(resultRel) & (1 << CMD_UPDATE)) == 0)
						ereport(ERROR,
								(errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
								 errmsg("foreign table \"%s\" does not allow updates",
										RelationGetRelationName(resultRel))));
					break;
				case CMD_DELETE:
					if (fdwroutine->ExecForeignDelete == NULL)
						ereport(ERROR,
								(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
								 errmsg("cannot delete from foreign table \"%s\"",
										RelationGetRelationName(resultRel))));
					if (fdwroutine->IsForeignRelUpdatable != NULL &&
						(fdwroutine->IsForeignRelUpdatable(resultRel) & (1 << CMD_DELETE)) == 0)
						ereport(ERROR,
								(errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
								 errmsg("foreign table \"%s\" does not allow deletes",
										RelationGetRelationName(resultRel))));
					break;
				default:
					elog(ERROR, "unrecognized CmdType: %d", (int) operation);
					break;
			}
			break;
		default:
			ereport(ERROR,
					(errcode(ERRCODE_WRONG_OBJECT_TYPE),
					 errmsg("cannot change relation \"%s\"",
							RelationGetRelationName(resultRel))));
			break;
	}
}

/*
 * 检查拟议的 rowmark 目标关系是否为合法目标
 *
 * 大多数情况下解析器和/或规划器应该已经发现了此类问题，但它们并未覆盖所有情况。
 */
static void
CheckValidRowMarkRel(Relation rel, RowMarkType markType)
{
	FdwRoutine *fdwroutine;

	switch (rel->rd_rel->relkind)
	{
		case RELKIND_RELATION:
		case RELKIND_PARTITIONED_TABLE:
			/* OK */
			break;
		case RELKIND_SEQUENCE:
			/* 必须禁止这样做，因为我们不对序列执行清理 */
			ereport(ERROR,
					(errcode(ERRCODE_WRONG_OBJECT_TYPE),
					 errmsg("cannot lock rows in sequence \"%s\"",
							RelationGetRelationName(rel))));
			break;
		case RELKIND_TOASTVALUE:
			/* 我们本可以允许这样做，但似乎没有充分理由 */
			ereport(ERROR,
					(errcode(ERRCODE_WRONG_OBJECT_TYPE),
					 errmsg("cannot lock rows in TOAST relation \"%s\"",
							RelationGetRelationName(rel))));
			break;
		case RELKIND_VIEW:
			/* 不应执行到这里；规划器应该已经展开了该视图 */
			ereport(ERROR,
					(errcode(ERRCODE_WRONG_OBJECT_TYPE),
					 errmsg("cannot lock rows in view \"%s\"",
							RelationGetRelationName(rel))));
			break;
		case RELKIND_MATVIEW:
			/* 允许引用物化视图，但不允许实际的锁定子句 */
			if (markType != ROW_MARK_REFERENCE)
				ereport(ERROR,
						(errcode(ERRCODE_WRONG_OBJECT_TYPE),
						 errmsg("cannot lock rows in materialized view \"%s\"",
								RelationGetRelationName(rel))));
			break;
		case RELKIND_FOREIGN_TABLE:
			/* 仅当 FDW 支持时才允许 */
			fdwroutine = GetFdwRoutineForRelation(rel, false);
			if (fdwroutine->RefetchForeignRow == NULL)
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
						 errmsg("cannot lock rows in foreign table \"%s\"",
								RelationGetRelationName(rel))));
			break;
		default:
			ereport(ERROR,
					(errcode(ERRCODE_WRONG_OBJECT_TYPE),
					 errmsg("cannot lock rows in relation \"%s\"",
							RelationGetRelationName(rel))));
			break;
	}
}

/*
 * 为单个结果关系初始化 ResultRelInfo 数据
 *
 * 注意：在 Postgres 9.1 之前，此函数包含了现在位于 CheckValidResultRel 中的 relkind 检查，且会在适当时候执行 ExecOpenIndices。请确保调用方覆盖了这些需求。
 */
void
InitResultRelInfo(ResultRelInfo *resultRelInfo,
				  Relation resultRelationDesc,
				  Index resultRelationIndex,
				  ResultRelInfo *partition_root_rri,
				  int instrument_options)
{
	MemSet(resultRelInfo, 0, sizeof(ResultRelInfo));
	resultRelInfo->type = T_ResultRelInfo;
	resultRelInfo->ri_RangeTableIndex = resultRelationIndex;
	resultRelInfo->ri_RelationDesc = resultRelationDesc;
	resultRelInfo->ri_NumIndices = 0;
	resultRelInfo->ri_IndexRelationDescs = NULL;
	resultRelInfo->ri_IndexRelationInfo = NULL;
	resultRelInfo->ri_needLockTagTuple =
		IsInplaceUpdateRelation(resultRelationDesc);
	/* 制作一份副本，以避免依赖 relcache 信息不发生变化... */
	resultRelInfo->ri_TrigDesc = CopyTriggerDesc(resultRelationDesc->trigdesc);
	if (resultRelInfo->ri_TrigDesc)
	{
		int			n = resultRelInfo->ri_TrigDesc->numtriggers;

		resultRelInfo->ri_TrigFunctions = (FmgrInfo *)
			palloc0_array(FmgrInfo, n);
		resultRelInfo->ri_TrigWhenExprs = (ExprState **)
			palloc0_array(ExprState *, n);
		if (instrument_options)
			resultRelInfo->ri_TrigInstrument = InstrAllocTrigger(n, instrument_options);
	}
	else
	{
		resultRelInfo->ri_TrigFunctions = NULL;
		resultRelInfo->ri_TrigWhenExprs = NULL;
		resultRelInfo->ri_TrigInstrument = NULL;
	}
	if (resultRelationDesc->rd_rel->relkind == RELKIND_FOREIGN_TABLE)
		resultRelInfo->ri_FdwRoutine = GetFdwRoutineForRelation(resultRelationDesc, true);
	else
		resultRelInfo->ri_FdwRoutine = NULL;

	/* 以下字段在需要时再进行设置 */
	resultRelInfo->ri_RowIdAttNo = 0;
	resultRelInfo->ri_extraUpdatedCols = NULL;
	resultRelInfo->ri_projectNew = NULL;
	resultRelInfo->ri_newTupleSlot = NULL;
	resultRelInfo->ri_oldTupleSlot = NULL;
	resultRelInfo->ri_projectNewInfoValid = false;
	resultRelInfo->ri_FdwState = NULL;
	resultRelInfo->ri_usesFdwDirectModify = false;
	resultRelInfo->ri_CheckConstraintExprs = NULL;
	resultRelInfo->ri_GenVirtualNotNullConstraintExprs = NULL;
	resultRelInfo->ri_GeneratedExprsI = NULL;
	resultRelInfo->ri_GeneratedExprsU = NULL;
	resultRelInfo->ri_projectReturning = NULL;
	resultRelInfo->ri_onConflictArbiterIndexes = NIL;
	resultRelInfo->ri_onConflict = NULL;
	resultRelInfo->ri_ReturningSlot = NULL;
	resultRelInfo->ri_TrigOldSlot = NULL;
	resultRelInfo->ri_TrigNewSlot = NULL;
	resultRelInfo->ri_AllNullSlot = NULL;
	resultRelInfo->ri_MergeActions[MERGE_WHEN_MATCHED] = NIL;
	resultRelInfo->ri_MergeActions[MERGE_WHEN_NOT_MATCHED_BY_SOURCE] = NIL;
	resultRelInfo->ri_MergeActions[MERGE_WHEN_NOT_MATCHED_BY_TARGET] = NIL;
	resultRelInfo->ri_MergeJoinCondition = NULL;

	/*
	 * 仅 ExecInitPartitionInfo() 和 ExecInitPartitionDispatchInfo() 传入非 NULL 的 partition_root_rri。对于属于初始查询而非由元组路由动态添加的子关系，此字段在 ExecInitModifyTable() 中填充。
	 */
	resultRelInfo->ri_RootResultRelInfo = partition_root_rri;
	/* 由 ExecGetRootToChildMap 设置 */
	resultRelInfo->ri_RootToChildMap = NULL;
	resultRelInfo->ri_RootToChildMapValid = false;
	/* 由 ExecInitRoutingInfo 设置 */
	resultRelInfo->ri_PartitionTupleSlot = NULL;
	resultRelInfo->ri_ChildToRootMap = NULL;
	resultRelInfo->ri_ChildToRootMapValid = false;
	resultRelInfo->ri_CopyMultiInsertBuffer = NULL;
}

/*
 * ExecGetTriggerResultRel
 * 		获取触发器目标关系的 ResultRelInfo。
 *
 * 大多数情况下，触发器会在查询的某个结果关系上触发，因此我们可以直接返回已在 es_opened_result_relations 或 es_tuple_routing_result_relations 列表中创建的合适 ResultRelInfo。
 *
 * 然而，有时需要在其他关系上触发触发器；这主要发生在 RI 更新触发器在其他关系上将额外触发器入队、且这些触发器将在外层查询上下文中处理时。为提高效率，我们也希望为这些触发器准备 ResultRelInfo，这可以避免重复打开关系。（这也为 EXPLAIN ANALYZE 报告此类触发器的运行时间提供了途径。）因此我们按需创建额外的 ResultRelInfo，并将它们保存在 es_trig_target_relations 中。
 */
ResultRelInfo *
ExecGetTriggerResultRel(EState *estate, Oid relid,
						ResultRelInfo *rootRelInfo)
{
	ResultRelInfo *rInfo;
	ListCell   *l;
	Relation	rel;
	MemoryContext oldcontext;

	/*
	 * 在创建新的 ResultRelInfo 之前，检查我们是否已为该关系创建并缓存了一个。我们必须确保给定的 'rootRelInfo' 与缓存在 ResultRelInfo 中的值匹配，因为对分区的触发器处理可能会对 ri_RootResultRelInfo 的设置提出混合要求。
	 */

	/* 在查询结果关系中搜索 */
	foreach(l, estate->es_opened_result_relations)
	{
		rInfo = lfirst(l);
		if (RelationGetRelid(rInfo->ri_RelationDesc) == relid &&
			rInfo->ri_RootResultRelInfo == rootRelInfo)
			return rInfo;
	}

	/*
	 * 在元组路由期间创建的结果关系中搜索（如有）。
	 */
	foreach(l, estate->es_tuple_routing_result_relations)
	{
		rInfo = (ResultRelInfo *) lfirst(l);
		if (RelationGetRelid(rInfo->ri_RelationDesc) == relid &&
			rInfo->ri_RootResultRelInfo == rootRelInfo)
			return rInfo;
	}

	/* 没有，但也许我们已经为它创建了额外的 ResultRelInfo */
	foreach(l, estate->es_trig_target_relations)
	{
		rInfo = (ResultRelInfo *) lfirst(l);
		if (RelationGetRelid(rInfo->ri_RelationDesc) == relid &&
			rInfo->ri_RootResultRelInfo == rootRelInfo)
			return rInfo;
	}
	/* 没有，因此我们需要创建一个新的 */

	/*
	 * 打开目标关系的 relcache 条目。我们假定从触发器事件入队以来后端进程仍持有适当的锁，因此此处无需获取新锁。此外，无需重新检查 relkind，所以无需调用 CheckValidResultRel。
	 */
	rel = table_open(relid, NoLock);

	/*
	 * 在正确的上下文中创建新条目。
	 */
	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);
	rInfo = makeNode(ResultRelInfo);
	InitResultRelInfo(rInfo,
					  rel,
					  0,		/* 哑（dummy）范围表索引 */
					  rootRelInfo,
					  estate->es_instrument);
	estate->es_trig_target_relations =
		lappend(estate->es_trig_target_relations, rInfo);
	MemoryContextSwitchTo(oldcontext);

	/*
	 * 目前，仅用于触发器的 ResultRelInfo 不需要任何索引信息，因此无需调用 ExecOpenIndices。
	 */

	return rInfo;
}

/*
 * 返回给定叶子分区结果关系的祖先关系，直至并包含查询的根目标关系。
 *
 * 这些关系的处理方式与 ExecGetTriggerResultRel 打开的关系基本相同，只是我们需要将它们保存在一个单独的列表中。
 *
 * 它们由 ExecCloseResultRelations 关闭。
 */
List *
ExecGetAncestorResultRels(EState *estate, ResultRelInfo *resultRelInfo)
{
	ResultRelInfo *rootRelInfo = resultRelInfo->ri_RootResultRelInfo;
	Relation	partRel = resultRelInfo->ri_RelationDesc;
	Oid			rootRelOid;

	if (!partRel->rd_rel->relispartition)
		elog(ERROR, "cannot find ancestors of a non-partition result relation");
	Assert(rootRelInfo != NULL);
	rootRelOid = RelationGetRelid(rootRelInfo->ri_RelationDesc);
	if (resultRelInfo->ri_ancestorResultRels == NIL)
	{
		ListCell   *lc;
		List	   *oids = get_partition_ancestors(RelationGetRelid(partRel));
		List	   *ancResultRels = NIL;

		foreach(lc, oids)
		{
			Oid			ancOid = lfirst_oid(lc);
			Relation	ancRel;
			ResultRelInfo *rInfo;

			/*
			 * 在此忽略根祖先，改为在下方对其使用 ri_RootResultRelInfo。此外，当遇到查询中提及的表时，我们停止沿层次结构向上爬升。
			 */
			if (ancOid == rootRelOid)
				break;

			/*
			 * 直至根目标关系的所有祖先都必须已被规划器或 AcquireExecutorLocks() 锁定。
			 */
			ancRel = table_open(ancOid, NoLock);
			rInfo = makeNode(ResultRelInfo);

			/* 哑（dummy）范围表索引 */
			InitResultRelInfo(rInfo, ancRel, 0, NULL,
							  estate->es_instrument);
			ancResultRels = lappend(ancResultRels, rInfo);
		}
		ancResultRels = lappend(ancResultRels, rootRelInfo);
		resultRelInfo->ri_ancestorResultRels = ancResultRels;
	}

	/* 我们必定已找到某个祖先 */
	Assert(resultRelInfo->ri_ancestorResultRels != NIL);

	return resultRelInfo->ri_ancestorResultRels;
}

/* ----------------------------------------------------------------
 * 		ExecPostprocessPlan
 *
 * 		在关闭前给计划节点最后一次执行机会
 * ----------------------------------------------------------------
 */
static void
ExecPostprocessPlan(EState *estate)
{
	ListCell   *lc;

	/*
	 * 确保节点正向运行。
	 */
	estate->es_direction = ForwardScanDirection;

	/*
	 * 将所有辅助 ModifyTable 节点运行至完成，以防主查询未从中获取全部行。（我们这样做是为了确保此类节点具有可预测的结果。）
	 */
	foreach(lc, estate->es_auxmodifytables)
	{
		PlanState  *ps = (PlanState *) lfirst(lc);

		for (;;)
		{
			TupleTableSlot *slot;

			/* 每次重置每输出元组的 exprcontext */
			ResetPerTupleExprContext(estate);

			slot = ExecProcNode(ps);

			if (TupIsNull(slot))
				break;
		}
	}
}

/* ----------------------------------------------------------------
 * 		ExecEndPlan
 *
 * 		清理查询计划 —— 关闭文件并释放存储
 *
 * 注意：在此代码中我们不再十分担心单纯释放存储本身；FreeExecutorState 应保证释放所有需要释放的内存。我们关心的是关闭关系并释放缓冲区钉住引用。因此，例如，必须清空或销毁元组表以确保释放钉住引用。
 * ----------------------------------------------------------------
 */
static void
ExecEndPlan(PlanState *planstate, EState *estate)
{
	ListCell   *l;

	/*
	 * 关闭各节点类型特定的查询处理
	 */
	ExecEndNode(planstate);

	/*
	 * 对子计划也同样处理
	 */
	foreach(l, estate->es_subplanstates)
	{
		PlanState  *subplanstate = (PlanState *) lfirst(l);

		ExecEndNode(subplanstate);
	}

	/*
	 * 销毁执行器的元组表。实际上我们只关心释放缓冲区钉住引用和 tupdesc 引用计数；无需 pfree TupleTableSlot，因为其所属内存上下文马上也要被销毁了。
	 */
	ExecResetTupleTable(estate->es_tupleTable, false);

	/*
	 * 关闭为范围表条目或结果关系打开的所有关系。
	 */
	ExecCloseResultRelations(estate);
	ExecCloseRangeTableRelations(estate);
}

/*
 * 关闭为 ResultRelInfo 打开的所有关系。
 */
void
ExecCloseResultRelations(EState *estate)
{
	ListCell   *l;

	/*
	 * 关闭结果关系的索引（如有）。（关系本身在 ExecCloseRangeTableRelations() 中关闭）
	 *
	 * 此外，关闭可能位于每个 resultrel 的 ri_ancestorResultRels 中的存根（stub）RT。
	 */
	foreach(l, estate->es_opened_result_relations)
	{
		ResultRelInfo *resultRelInfo = lfirst(l);
		ListCell   *lc;

		ExecCloseIndices(resultRelInfo);
		foreach(lc, resultRelInfo->ri_ancestorResultRels)
		{
			ResultRelInfo *rInfo = lfirst(lc);

			/*
			 * RTI > 0 的祖先（应该只有根祖先）由 ExecCloseRangeTableRelations 关闭。
			 */
			if (rInfo->ri_RangeTableIndex > 0)
				continue;

			table_close(rInfo->ri_RelationDesc, NoLock);
		}
	}

	/*
	 * 现在关闭为触发器目标 ResultRelInfo 打开的所有关系。
	 */
	ExecCloseTrigTargetRelations(estate);
}

/*
 * 关闭专门为触发器目标关系打开的 ResultRelInfo 所关联的所有关系。
 */
void
ExecCloseTrigTargetRelations(EState *estate)
{
	ListCell   *l;

	/* 关闭由 ExecGetTriggerResultRel() 打开的所有关系。 */
	foreach(l, estate->es_trig_target_relations)
	{
		ResultRelInfo *resultRelInfo = (ResultRelInfo *) lfirst(l);

		/*
		 * 断言这是一个 "哑" ResultRelInfo，见上文。否则我们可能会对由 ExecGetRangeTableRelation 打开的关系发出重复关闭。
		 */
		Assert(resultRelInfo->ri_RangeTableIndex == 0);

		/*
		 * 由于 ExecGetTriggerResultRel 不为这些关系调用 ExecOpenIndices，我们也不必调用 ExecCloseIndices。
		 */
		Assert(resultRelInfo->ri_NumIndices == 0);

		table_close(resultRelInfo->ri_RelationDesc, NoLock);
	}
}

/*
 * 关闭由 ExecGetRangeTableRelation() 打开的所有关系。
 *
 * 我们不释放可能在那些关系上持有的任何锁。
 */
void
ExecCloseRangeTableRelations(EState *estate)
{
	int			i;

	for (i = 0; i < estate->es_range_table_size; i++)
	{
		if (estate->es_relations[i])
			table_close(estate->es_relations[i], NoLock);
	}
}

/* ----------------------------------------------------------------
 * 		ExecutePlan
 *
 * 		沿指定方向处理查询计划，直到检索到 'numberTuples' 个元组。
 *
 * 		如果 numberTuples 为 0，则运行至完成
 * ----------------------------------------------------------------
 */
static void
ExecutePlan(QueryDesc *queryDesc,
			CmdType operation,
			bool sendTuples,
			uint64 numberTuples,
			ScanDirection direction,
			DestReceiver *dest)
{
	EState	   *estate = queryDesc->estate;
	PlanState  *planstate = queryDesc->planstate;
	bool		use_parallel_mode;
	TupleTableSlot *slot;
	uint64		current_tuple_count;

	/*
	 * 初始化局部变量
	 */
	current_tuple_count = 0;

	/*
	 * 设置方向。
	 */
	estate->es_direction = direction;

	/*
	 * 如果合适，设置并行模式。
	 *
	 * 并行模式仅支持完整执行计划。如果已经部分执行了该计划，或者调用方要求提前退出，我们必须强制计划以非并行方式运行。
	 */
	if (queryDesc->already_executed || numberTuples != 0)
		use_parallel_mode = false;
	else
		use_parallel_mode = queryDesc->plannedstmt->parallelModeNeeded;
	queryDesc->already_executed = true;

	estate->es_use_parallel_mode = use_parallel_mode;
	if (use_parallel_mode)
		EnterParallelMode();

	/*
	 * 循环直到已从计划中处理了正确数量的元组。
	 */
	for (;;)
	{
		/* 重置每输出元组的 exprcontext */
		ResetPerTupleExprContext(estate);

		/*
		 * 执行计划并获取一个元组
		 */
		slot = ExecProcNode(planstate);

		/*
		 * 如果元组为空，则假定没有更多内容可处理，于是直接结束循环...
		 */
		if (TupIsNull(slot))
			break;

		/*
		 * 如果存在 junk filter，则投影出一个已移除垃圾属性的新元组。
		 *
		 * 将这个新的 "干净" 元组存储在 junkfilter 的 resultSlot 中。（以前我们将其存回 "脏" 元组的位置，这是错误的，因为那个元组槽的描述符不对。）
		 */
		if (estate->es_junkFilter != NULL)
			slot = ExecFilterJunk(estate->es_junkFilter, slot);

		/*
		 * 如果应当把元组发送到某处，就这样做。（实践中此时大概总是这种情况。）
		 */
		if (sendTuples)
		{
			/*
			 * 如果无法发送该元组，则假定目标接收器已关闭且无法再发送更多元组。如果是这样，则结束循环。
			 */
			if (!dest->receiveSlot(slot, dest))
				break;
		}

		/*
		 * 如果是 SELECT，则统计已处理的元组。（对于其他操作类型，ModifyTable 计划节点必须统计相应的事件。）
		 */
		if (operation == CMD_SELECT)
			(estate->es_processed)++;

		/*
		 * 检查元组计数：如果已处理了正确数量则退出，否则继续循环处理更多元组。numberTuples 为零表示无限制。
		 */
		current_tuple_count++;
		if (numberTuples && numberTuples == current_tuple_count)
			break;
	}

	/*
	 * 如果知道不需要回退，此时可以释放资源。
	 */
	if (!(estate->es_top_eflags & EXEC_FLAG_BACKWARD))
		ExecShutdownNode(planstate);

	if (use_parallel_mode)
		ExitParallelMode();
}


/*
 * ExecRelCheck --- 检查元组是否满足结果关系的检查约束
 *
 * 如果满足则返回 NULL，否则返回失败的检查约束名称
 */
static const char *
ExecRelCheck(ResultRelInfo *resultRelInfo,
			 TupleTableSlot *slot, EState *estate)
{
	Relation	rel = resultRelInfo->ri_RelationDesc;
	int			ncheck = rel->rd_att->constr->num_check;
	ConstrCheck *check = rel->rd_att->constr->check;
	ExprContext *econtext;
	MemoryContext oldContext;

	/*
	 * CheckNNConstraintFetch 仅以警告放过了这种情况，但现在我们应当报错，而不是可能未能强制执行重要约束。
	 */
	if (ncheck != rel->rd_rel->relchecks)
		elog(ERROR, "%d pg_constraint record(s) missing for relation \"%s\"",
			 rel->rd_rel->relchecks - ncheck, RelationGetRelationName(rel));

	/*
	 * 如果是首次处理该结果关系，则为该关系的约束表达式构建表达式节点树。将它们保存在每查询内存上下文中，以便在整个查询期间保持有效。
	 */
	if (resultRelInfo->ri_CheckConstraintExprs == NULL)
	{
		oldContext = MemoryContextSwitchTo(estate->es_query_cxt);
		resultRelInfo->ri_CheckConstraintExprs = palloc0_array(ExprState *, ncheck);
		for (int i = 0; i < ncheck; i++)
		{
			Expr	   *checkconstr;

			/* 跳过未强制执行的约束 */
			if (!check[i].ccenforced)
				continue;

			checkconstr = stringToNode(check[i].ccbin);
			checkconstr = (Expr *) expand_generated_columns_in_expr((Node *) checkconstr, rel, 1);
			resultRelInfo->ri_CheckConstraintExprs[i] =
				ExecPrepareExpr(checkconstr, estate);
		}
		MemoryContextSwitchTo(oldContext);
	}

	/*
	 * 我们将使用 EState 的每元组上下文来求值约束表达式（如果尚不存在则创建之）。
	 */
	econtext = GetPerTupleExprContext(estate);

	/* 将 econtext 的扫描元组设置为待测试的元组 */
	econtext->ecxt_scantuple = slot;

	/* 并对约束求值 */
	for (int i = 0; i < ncheck; i++)
	{
		ExprState  *checkconstr = resultRelInfo->ri_CheckConstraintExprs[i];

		/*
		 * 注意：SQL 规范规定约束表达式返回 NULL 不应视为失败。因此，使用 ExecCheck 而非 ExecQual。
		 */
		if (checkconstr && !ExecCheck(checkconstr, econtext))
			return check[i].ccname;
	}

	/* NULL 结果表示无错误 */
	return NULL;
}

/*
 * ExecPartitionCheck --- 检查元组是否满足分区约束。
 *
 * 如果满足分区约束则返回 true。如果约束失败且要求我们发出错误，则报错且不返回；否则返回 false。
 */
bool
ExecPartitionCheck(ResultRelInfo *resultRelInfo, TupleTableSlot *slot,
				   EState *estate, bool emitError)
{
	ExprContext *econtext;
	bool		success;

	/*
	 * 如果是首次执行，则为分区检查表达式构建表达式状态树。（在分区检查表达式为空的边界情况下，即只有默认分区而无其他分区，我们每次都会误入这段代码。但那种情况下代价极低，因此无需担心。）
	 */
	if (resultRelInfo->ri_PartitionCheckExpr == NULL)
	{
		/*
		 * 确保过滤条件树和已准备的表达式位于查询生命周期上下文中。
		 */
		MemoryContext oldcxt = MemoryContextSwitchTo(estate->es_query_cxt);
		List	   *qual = RelationGetPartitionQual(resultRelInfo->ri_RelationDesc);

		resultRelInfo->ri_PartitionCheckExpr = ExecPrepareCheck(qual, estate);
		MemoryContextSwitchTo(oldcxt);
	}

	/*
	 * 我们将使用 EState 的每元组上下文来求值约束表达式（如果尚不存在则创建之）。
	 */
	econtext = GetPerTupleExprContext(estate);

	/* 将 econtext 的扫描元组设置为待测试的元组 */
	econtext->ecxt_scantuple = slot;

	/*
	 * 与目录中登记的约束一样，此处我们将 NULL 结果视为成功，而非失败。
	 */
	success = ExecCheck(resultRelInfo->ri_PartitionCheckExpr, econtext);

	/* 若要求发出错误，则在失败时不实际返回 */
	if (!success && emitError)
		ExecPartitionCheckEmitError(resultRelInfo, slot, estate);

	return success;
}

/*
 * ExecPartitionCheckEmitError - 在分区约束检查失败后构造并发出错误消息。
 */
void
ExecPartitionCheckEmitError(ResultRelInfo *resultRelInfo,
							TupleTableSlot *slot,
							EState *estate)
{
	Oid			root_relid;
	TupleDesc	tupdesc;
	char	   *val_desc;
	Bitmapset  *modifiedCols;

	/*
	 * 如果元组经过了路由，它已被转换为分区的行类型，而这可能与根表的行类型不同。我们必须将其转换回根表的行类型，以便错误消息中的 val_desc 与输入元组匹配。
	 */
	if (resultRelInfo->ri_RootResultRelInfo)
	{
		ResultRelInfo *rootrel = resultRelInfo->ri_RootResultRelInfo;
		TupleDesc	old_tupdesc;
		AttrMap    *map;

		root_relid = RelationGetRelid(rootrel->ri_RelationDesc);
		tupdesc = RelationGetDescr(rootrel->ri_RelationDesc);

		old_tupdesc = RelationGetDescr(resultRelInfo->ri_RelationDesc);
		/* 反向映射 */
		map = build_attrmap_by_name_if_req(old_tupdesc, tupdesc, false);

		/*
		 * 分区专用槽的 tupdesc 不能更改，因此分配一个新的。
		 */
		if (map != NULL)
			slot = execute_attr_map_slot(map, slot,
										 MakeTupleTableSlot(tupdesc, &TTSOpsVirtual, 0));
		modifiedCols = bms_union(ExecGetInsertedCols(rootrel, estate),
								 ExecGetUpdatedCols(rootrel, estate));
	}
	else
	{
		root_relid = RelationGetRelid(resultRelInfo->ri_RelationDesc);
		tupdesc = RelationGetDescr(resultRelInfo->ri_RelationDesc);
		modifiedCols = bms_union(ExecGetInsertedCols(resultRelInfo, estate),
								 ExecGetUpdatedCols(resultRelInfo, estate));
	}

	val_desc = ExecBuildSlotValueDescription(root_relid,
											 slot,
											 tupdesc,
											 modifiedCols,
											 64);
	ereport(ERROR,
			(errcode(ERRCODE_CHECK_VIOLATION),
			 errmsg("new row for relation \"%s\" violates partition constraint",
					RelationGetRelationName(resultRelInfo->ri_RelationDesc)),
			 val_desc ? errdetail("Failing row contains %s.", val_desc) : 0,
			 errtable(resultRelInfo->ri_RelationDesc)));
}

/*
 * ExecConstraints - 检查 'slot' 中元组的约束
 *
 * 这会检查传统的 NOT NULL 约束和检查约束。
 *
 * *不*检查分区约束。
 *
 * 注意：'slot' 包含待检查约束的元组，在元组路由后它可能已由原始输入元组转换而来。'resultRelInfo' 是元组路由后的最终结果关系。
 */
void
ExecConstraints(ResultRelInfo *resultRelInfo,
				TupleTableSlot *slot, EState *estate)
{
	Relation	rel = resultRelInfo->ri_RelationDesc;
	TupleDesc	tupdesc = RelationGetDescr(rel);
	TupleConstr *constr = tupdesc->constr;
	Bitmapset  *modifiedCols;
	List	   *notnull_virtual_attrs = NIL;

	Assert(constr);				/* 否则不应调用我们 */

	/*
	 * 验证非空约束。
	 *
	 * 虚拟生成列上的非空约束将在下方单独收集和检查。
	 */
	if (constr->has_not_null)
	{
		for (AttrNumber attnum = 1; attnum <= tupdesc->natts; attnum++)
		{
			Form_pg_attribute att = TupleDescAttr(tupdesc, attnum - 1);

			if (att->attnotnull && att->attgenerated == ATTRIBUTE_GENERATED_VIRTUAL)
				notnull_virtual_attrs = lappend_int(notnull_virtual_attrs, attnum);
			else if (att->attnotnull && slot_attisnull(slot, attnum))
				ReportNotNullViolationError(resultRelInfo, slot, estate, attnum);
		}
	}

	/*
	 * 验证虚拟生成列上的非空约束（如有）。
	 */
	if (notnull_virtual_attrs)
	{
		AttrNumber	attnum;

		attnum = ExecRelGenVirtualNotNull(resultRelInfo, slot, estate,
										  notnull_virtual_attrs);
		if (attnum != InvalidAttrNumber)
			ReportNotNullViolationError(resultRelInfo, slot, estate, attnum);
	}

	/*
	 * 验证检查约束。
	 */
	if (rel->rd_rel->relchecks > 0)
	{
		const char *failed;

		if ((failed = ExecRelCheck(resultRelInfo, slot, estate)) != NULL)
		{
			char	   *val_desc;
			Relation	orig_rel = rel;

			/*
			 * 如果元组经过了路由，它已被转换为分区的行类型，而这可能与根表的行类型不同。我们必须将其转换回根表的行类型，以便错误消息中显示的 val_desc 与输入元组匹配。
			 */
			if (resultRelInfo->ri_RootResultRelInfo)
			{
				ResultRelInfo *rootrel = resultRelInfo->ri_RootResultRelInfo;
				TupleDesc	old_tupdesc = RelationGetDescr(rel);
				AttrMap    *map;

				tupdesc = RelationGetDescr(rootrel->ri_RelationDesc);
				/* 反向映射 */
				map = build_attrmap_by_name_if_req(old_tupdesc,
												   tupdesc,
												   false);

				/*
				 * 分区专用槽的 tupdesc 不能更改，因此分配一个新的。
				 */
				if (map != NULL)
					slot = execute_attr_map_slot(map, slot,
												 MakeTupleTableSlot(tupdesc, &TTSOpsVirtual, 0));
				modifiedCols = bms_union(ExecGetInsertedCols(rootrel, estate),
										 ExecGetUpdatedCols(rootrel, estate));
				rel = rootrel->ri_RelationDesc;
			}
			else
				modifiedCols = bms_union(ExecGetInsertedCols(resultRelInfo, estate),
										 ExecGetUpdatedCols(resultRelInfo, estate));
			val_desc = ExecBuildSlotValueDescription(RelationGetRelid(rel),
													 slot,
													 tupdesc,
													 modifiedCols,
													 64);
			ereport(ERROR,
					(errcode(ERRCODE_CHECK_VIOLATION),
					 errmsg("new row for relation \"%s\" violates check constraint \"%s\"",
							RelationGetRelationName(orig_rel), failed),
					 val_desc ? errdetail("Failing row contains %s.", val_desc) : 0,
					 errtableconstraint(orig_rel, failed)));
		}
	}
}

/*
 * 验证给定元组槽中虚拟生成列上的非空约束。
 *
 * 返回 InvalidAttrNumber 表示虚拟生成列上的所有非空约束均已满足。返回值 > 0 表示该属性违反了非空约束。
 *
 * notnull_virtual_attrs 是带有非空约束的虚拟生成列的 attnum 列表。
 */
AttrNumber
ExecRelGenVirtualNotNull(ResultRelInfo *resultRelInfo, TupleTableSlot *slot,
						 EState *estate, List *notnull_virtual_attrs)
{
	Relation	rel = resultRelInfo->ri_RelationDesc;
	ExprContext *econtext;
	MemoryContext oldContext;

	/*
	 * 我们的实现方式是为每个虚拟生成列构建一个 NullTest 节点，将其缓存在 resultRelInfo 中，并通过 ExecCheck() 运行这些节点。
	 */
	if (resultRelInfo->ri_GenVirtualNotNullConstraintExprs == NULL)
	{
		oldContext = MemoryContextSwitchTo(estate->es_query_cxt);
		resultRelInfo->ri_GenVirtualNotNullConstraintExprs =
			palloc0_array(ExprState *, list_length(notnull_virtual_attrs));

		foreach_int(attnum, notnull_virtual_attrs)
		{
			int			i = foreach_current_index(attnum);
			NullTest   *nnulltest;

			/* "generated_expression IS NOT NULL" 检查。 */
			nnulltest = makeNode(NullTest);
			nnulltest->arg = (Expr *) build_generation_expression(rel, attnum);
			nnulltest->nulltesttype = IS_NOT_NULL;
			nnulltest->argisrow = false;
			nnulltest->location = -1;

			resultRelInfo->ri_GenVirtualNotNullConstraintExprs[i] =
				ExecPrepareExpr((Expr *) nnulltest, estate);
		}
		MemoryContextSwitchTo(oldContext);
	}

	/*
	 * 我们将使用 EState 的每元组上下文来求值虚拟生成列的非空约束表达式（如果尚不存在则创建之）。
	 */
	econtext = GetPerTupleExprContext(estate);

	/* 将 econtext 的扫描元组设置为待测试的元组 */
	econtext->ecxt_scantuple = slot;

	/* 并对虚拟生成列的检查约束求值 */
	foreach_int(attnum, notnull_virtual_attrs)
	{
		int			i = foreach_current_index(attnum);
		ExprState  *exprstate = resultRelInfo->ri_GenVirtualNotNullConstraintExprs[i];

		Assert(exprstate != NULL);
		if (!ExecCheck(exprstate, econtext))
			return attnum;
	}

	/* 返回 InvalidAttrNumber 表示无错误 */
	return InvalidAttrNumber;
}

/*
 * 报告已检测到的非空约束违例。
 */
static void
ReportNotNullViolationError(ResultRelInfo *resultRelInfo, TupleTableSlot *slot,
							EState *estate, int attnum)
{
	Bitmapset  *modifiedCols;
	char	   *val_desc;
	Relation	rel = resultRelInfo->ri_RelationDesc;
	Relation	orig_rel = rel;
	TupleDesc	tupdesc = RelationGetDescr(rel);
	TupleDesc	orig_tupdesc = RelationGetDescr(rel);
	Form_pg_attribute att = TupleDescAttr(tupdesc, attnum - 1);

	Assert(attnum > 0);

	/*
	 * 如果元组经过了路由，它已被转换为分区的行类型，而这可能与根表的行类型不同。我们必须将其转换回根表的行类型，以便错误消息中显示的 val_desc 与输入元组匹配。
	 */
	if (resultRelInfo->ri_RootResultRelInfo)
	{
		ResultRelInfo *rootrel = resultRelInfo->ri_RootResultRelInfo;
		AttrMap    *map;

		tupdesc = RelationGetDescr(rootrel->ri_RelationDesc);
		/* 反向映射 */
		map = build_attrmap_by_name_if_req(orig_tupdesc,
										   tupdesc,
										   false);

		/*
		 * 分区专用槽的 tupdesc 不能更改，因此分配一个新的。
		 */
		if (map != NULL)
			slot = execute_attr_map_slot(map, slot,
										 MakeTupleTableSlot(tupdesc, &TTSOpsVirtual, 0));
		modifiedCols = bms_union(ExecGetInsertedCols(rootrel, estate),
								 ExecGetUpdatedCols(rootrel, estate));
		rel = rootrel->ri_RelationDesc;
	}
	else
		modifiedCols = bms_union(ExecGetInsertedCols(resultRelInfo, estate),
								 ExecGetUpdatedCols(resultRelInfo, estate));

	val_desc = ExecBuildSlotValueDescription(RelationGetRelid(rel),
											 slot,
											 tupdesc,
											 modifiedCols,
											 64);
	ereport(ERROR,
			errcode(ERRCODE_NOT_NULL_VIOLATION),
			errmsg("null value in column \"%s\" of relation \"%s\" violates not-null constraint",
				   NameStr(att->attname),
				   RelationGetRelationName(orig_rel)),
			val_desc ? errdetail("Failing row contains %s.", val_desc) : 0,
			errtablecol(orig_rel, attnum));
}

/*
 * ExecWithCheckOptions -- 检查元组是否满足指定类型的所有 WITH CHECK OPTION。
 *
 * 注意：这需要多次调用，以确保处理所有类型的 WITH CHECK OPTION（既包括来自设置了 WITH CHECK OPTION 的视图的，也包括来自行级安全策略的）。参见 ExecInsert() 和 ExecUpdate()。
 */
void
ExecWithCheckOptions(WCOKind kind, ResultRelInfo *resultRelInfo,
					 TupleTableSlot *slot, EState *estate)
{
	Relation	rel = resultRelInfo->ri_RelationDesc;
	TupleDesc	tupdesc = RelationGetDescr(rel);
	ExprContext *econtext;
	ListCell   *l1,
			   *l2;

	/*
	 * 我们将使用 EState 的每元组上下文来求值约束表达式（如果尚不存在则创建之）。
	 */
	econtext = GetPerTupleExprContext(estate);

	/* 将 econtext 的扫描元组设置为待测试的元组 */
	econtext->ecxt_scantuple = slot;

	/* 检查每条约束 */
	forboth(l1, resultRelInfo->ri_WithCheckOptions,
			l2, resultRelInfo->ri_WithCheckOptionExprs)
	{
		WithCheckOption *wco = (WithCheckOption *) lfirst(l1);
		ExprState  *wcoExpr = (ExprState *) lfirst(l2);

		/*
		 * 跳过不是我们当前正在查找的类型的任何 WCO。
		 */
		if (wco->kind != kind)
			continue;

		/*
		 * WITH CHECK OPTION 检查旨在确保新元组可见（对于视图情况），或者通过 "with-check" 策略（对于行安全性情况）。如果过滤条件求值为 NULL 或 FALSE，则新元组不会被包含在视图中，或未通过该表的 "with-check" 策略。
		 */
		if (!ExecQual(wcoExpr, econtext))
		{
			char	   *val_desc;
			Bitmapset  *modifiedCols;

			switch (wco->kind)
			{
					/*
					 * 对于来自视图的 WITH CHECK OPTION，根据关系上的权限（即用户是否本就可以直接查看该行），我们或许能够提供该行的详细信息。对于 RLS 违例，我们不包含数据，因为不确定用户是否应该能够查看该元组 —— 这取决于 USING 策略。
					 */
				case WCO_VIEW_CHECK:
					/* 参见 ExecConstraints() 中的注释。 */
					if (resultRelInfo->ri_RootResultRelInfo)
					{
						ResultRelInfo *rootrel = resultRelInfo->ri_RootResultRelInfo;
						TupleDesc	old_tupdesc = RelationGetDescr(rel);
						AttrMap    *map;

						tupdesc = RelationGetDescr(rootrel->ri_RelationDesc);
						/* 反向映射 */
						map = build_attrmap_by_name_if_req(old_tupdesc,
														   tupdesc,
														   false);

						/*
						 * 分区专用槽的 tupdesc 不能更改，因此分配一个新的。
						 */
						if (map != NULL)
							slot = execute_attr_map_slot(map, slot,
														 MakeTupleTableSlot(tupdesc, &TTSOpsVirtual, 0));

						modifiedCols = bms_union(ExecGetInsertedCols(rootrel, estate),
												 ExecGetUpdatedCols(rootrel, estate));
						rel = rootrel->ri_RelationDesc;
					}
					else
						modifiedCols = bms_union(ExecGetInsertedCols(resultRelInfo, estate),
												 ExecGetUpdatedCols(resultRelInfo, estate));
					val_desc = ExecBuildSlotValueDescription(RelationGetRelid(rel),
															 slot,
															 tupdesc,
															 modifiedCols,
															 64);

					ereport(ERROR,
							(errcode(ERRCODE_WITH_CHECK_OPTION_VIOLATION),
							 errmsg("new row violates check option for view \"%s\"",
									wco->relname),
							 val_desc ? errdetail("Failing row contains %s.",
												  val_desc) : 0));
					break;
				case WCO_RLS_INSERT_CHECK:
				case WCO_RLS_UPDATE_CHECK:
					if (wco->polname != NULL)
						ereport(ERROR,
								(errcode(ERRCODE_INSUFFICIENT_PRIVILEGE),
								 errmsg("new row violates row-level security policy \"%s\" for table \"%s\"",
										wco->polname, wco->relname)));
					else
						ereport(ERROR,
								(errcode(ERRCODE_INSUFFICIENT_PRIVILEGE),
								 errmsg("new row violates row-level security policy for table \"%s\"",
										wco->relname)));
					break;
				case WCO_RLS_MERGE_UPDATE_CHECK:
				case WCO_RLS_MERGE_DELETE_CHECK:
					if (wco->polname != NULL)
						ereport(ERROR,
								(errcode(ERRCODE_INSUFFICIENT_PRIVILEGE),
								 errmsg("target row violates row-level security policy \"%s\" (USING expression) for table \"%s\"",
										wco->polname, wco->relname)));
					else
						ereport(ERROR,
								(errcode(ERRCODE_INSUFFICIENT_PRIVILEGE),
								 errmsg("target row violates row-level security policy (USING expression) for table \"%s\"",
										wco->relname)));
					break;
				case WCO_RLS_CONFLICT_CHECK:
					if (wco->polname != NULL)
						ereport(ERROR,
								(errcode(ERRCODE_INSUFFICIENT_PRIVILEGE),
								 errmsg("new row violates row-level security policy \"%s\" (USING expression) for table \"%s\"",
										wco->polname, wco->relname)));
					else
						ereport(ERROR,
								(errcode(ERRCODE_INSUFFICIENT_PRIVILEGE),
								 errmsg("new row violates row-level security policy (USING expression) for table \"%s\"",
										wco->relname)));
					break;
				default:
					elog(ERROR, "unrecognized WCO kind: %u", wco->kind);
					break;
			}
		}
	}
}

/*
 * ExecBuildSlotValueDescription -- 构造表示元组的字符串
 *
 * 此函数特意与 BuildIndexValueDescription 非常相似，但不同于后者，我们会将较长的字段值截断（最多 maxfieldlen 字节）。这里似乎有必要这样做，因为堆字段值可能非常长，而索引条目通常没有这么宽。
 *
 * 此外，与索引条目不同，我们必须准备好忽略已删除的列。过去我们使用槽的元组描述符来解码数据，但槽的描述符不会标识已删除的列，因此现在需要传入关系的描述符。
 *
 * 注意：与 BuildIndexValueDescription 一样，如果用户没有权限查看任何涉及的列，则返回 NULL。与 BuildIndexValueDescription 不同的是，如果用户有权查看所涉及列的一个子集，则会返回该子集，并带有标识这些列的键。
 */
char *
ExecBuildSlotValueDescription(Oid reloid,
							  TupleTableSlot *slot,
							  TupleDesc tupdesc,
							  Bitmapset *modifiedCols,
							  int maxfieldlen)
{
	StringInfoData buf;
	StringInfoData collist;
	bool		write_comma = false;
	bool		write_comma_collist = false;
	int			i;
	AclResult	aclresult;
	bool		table_perm = false;
	bool		any_perm = false;

	/*
	 * 检查该关系是否已启用 RLS 且应当生效；若是，则不返回任何内容。否则，走正常的权限检查流程。
	 */
	if (check_enable_rls(reloid, InvalidOid, true) == RLS_ENABLED)
		return NULL;

	initStringInfo(&buf);

	appendStringInfoChar(&buf, '(');

	/*
	 * 检查用户是否有权查看该行。表级 SELECT 允许访问所有列。如果用户没有表级 SELECT 权限，则检查每一列，并包含用户拥有 SELECT 权限的列。此外，我们始终包含用户为其提供数据的列。
	 */
	aclresult = pg_class_aclcheck(reloid, GetUserId(), ACL_SELECT);
	if (aclresult != ACLCHECK_OK)
	{
		/* 初始化列列表的缓冲区 */
		initStringInfo(&collist);
		appendStringInfoChar(&collist, '(');
	}
	else
		table_perm = any_perm = true;

	/* 确保元组已完全解构 */
	slot_getallattrs(slot);

	for (i = 0; i < tupdesc->natts; i++)
	{
		bool		column_perm = false;
		char	   *val;
		int			vallen;
		Form_pg_attribute att = TupleDescAttr(tupdesc, i);

		/* 忽略已删除的列 */
		if (att->attisdropped)
			continue;

		if (!table_perm)
		{
			/*
			 * 没有表级 SELECT 权限，因此需要确保用户要么对该列拥有 SELECT 权限，要么为该列提供了数据。若都没有，则在错误消息中省略该列。
			 */
			aclresult = pg_attribute_aclcheck(reloid, att->attnum,
											  GetUserId(), ACL_SELECT);
			if (bms_is_member(att->attnum - FirstLowInvalidHeapAttributeNumber,
							  modifiedCols) || aclresult == ACLCHECK_OK)
			{
				column_perm = any_perm = true;

				if (write_comma_collist)
					appendStringInfoString(&collist, ", ");
				else
					write_comma_collist = true;

				appendStringInfoString(&collist, NameStr(att->attname));
			}
		}

		if (table_perm || column_perm)
		{
			if (att->attgenerated == ATTRIBUTE_GENERATED_VIRTUAL)
				val = "virtual";
			else if (slot->tts_isnull[i])
				val = "null";
			else
			{
				Oid			foutoid;
				bool		typisvarlena;

				getTypeOutputInfo(att->atttypid,
								  &foutoid, &typisvarlena);
				val = OidOutputFunctionCall(foutoid, slot->tts_values[i]);
			}

			if (write_comma)
				appendStringInfoString(&buf, ", ");
			else
				write_comma = true;

			/* 如有需要则截断 */
			vallen = strlen(val);
			if (vallen <= maxfieldlen)
				appendBinaryStringInfo(&buf, val, vallen);
			else
			{
				vallen = pg_mbcliplen(val, vallen, maxfieldlen);
				appendBinaryStringInfo(&buf, val, vallen);
				appendStringInfoString(&buf, "...");
			}
		}
	}

	/* 如果最终没有任何列可返回，则返回 NULL。 */
	if (!any_perm)
		return NULL;

	appendStringInfoChar(&buf, ')');

	if (!table_perm)
	{
		appendStringInfoString(&collist, ") = ");
		appendBinaryStringInfo(&collist, buf.data, buf.len);

		return collist.data;
	}

	return buf.data;
}


/*
 * ExecUpdateLockMode -- 为给定 ResultRelInfo 查找合适的 UPDATE 元组锁模式
 */
LockTupleMode
ExecUpdateLockMode(EState *estate, ResultRelInfo *relinfo)
{
	Bitmapset  *keyCols;
	Bitmapset  *updatedCols;

	/*
	 * 计算要使用的锁模式。如果属于键的一部分的列未被修改，则可以使用更弱的锁，从而允许更高的并发度。
	 */
	updatedCols = ExecGetAllUpdatedCols(relinfo, estate);
	keyCols = RelationGetIndexAttrBitmap(relinfo->ri_RelationDesc,
										 INDEX_ATTR_BITMAP_KEY);

	if (bms_overlap(keyCols, updatedCols))
		return LockTupleExclusive;

	return LockTupleNoKeyExclusive;
}

/*
 * ExecFindRowMark -- 查找给定范围表索引对应的 ExecRowMark 结构体
 *
 * 如果不存在此类结构体，则根据 missing_ok 返回 NULL 或抛出错误
 */
ExecRowMark *
ExecFindRowMark(EState *estate, Index rti, bool missing_ok)
{
	if (rti > 0 && rti <= estate->es_range_table_size &&
		estate->es_rowmarks != NULL)
	{
		ExecRowMark *erm = estate->es_rowmarks[rti - 1];

		if (erm)
			return erm;
	}
	if (!missing_ok)
		elog(ERROR, "failed to find ExecRowMark for rangetable index %u", rti);
	return NULL;
}

/*
 * ExecBuildAuxRowMark -- 创建一个 ExecAuxRowMark 结构体
 *
 * 输入是底层的 ExecRowMark 结构体以及输入计划节点（不是计划状态节点！）的目标列表。我们需要后者来找出 resjunk 列的列号。
 */
ExecAuxRowMark *
ExecBuildAuxRowMark(ExecRowMark *erm, List *targetlist)
{
	ExecAuxRowMark *aerm = palloc0_object(ExecAuxRowMark);
	char		resname[32];

	aerm->rowmark = erm;

	/* 查找与此 rowmark 关联的 resjunk 列 */
	if (erm->markType != ROW_MARK_COPY)
	{
		/* 除 COPY 外的所有方法都需要 ctid */
		snprintf(resname, sizeof(resname), "ctid%u", erm->rowmarkId);
		aerm->ctidAttNo = ExecFindJunkAttributeInTlist(targetlist,
													   resname);
		if (!AttributeNumberIsValid(aerm->ctidAttNo))
			elog(ERROR, "could not find junk %s column", resname);
	}
	else
	{
		/* 如果是 COPY，则需要 wholerow */
		snprintf(resname, sizeof(resname), "wholerow%u", erm->rowmarkId);
		aerm->wholeAttNo = ExecFindJunkAttributeInTlist(targetlist,
														resname);
		if (!AttributeNumberIsValid(aerm->wholeAttNo))
			elog(ERROR, "could not find junk %s column", resname);
	}

	/* 如果是子关系，则需要 tableoid */
	if (erm->rti != erm->prti)
	{
		snprintf(resname, sizeof(resname), "tableoid%u", erm->rowmarkId);
		aerm->toidAttNo = ExecFindJunkAttributeInTlist(targetlist,
													   resname);
		if (!AttributeNumberIsValid(aerm->toidAttNo))
			elog(ERROR, "could not find junk %s column", resname);
	}

	return aerm;
}


/*
 * EvalPlanQual 逻辑 —— 重新检查被修改的元组，以确定是否需要在 READ COMMITTED 规则下处理更新后的版本。
 *
 * 关于其工作原理的部分信息，参见 backend/executor/README。
 */


/*
 * 检查元组的更新版本，以确定是否需要在 READ COMMITTED 规则下处理它。
 *
 * 	epqstate - 用于 EvalPlanQual 重新检查的状态
 * 	relation - 包含元组的表
 * 	rti - 包含元组的表的范围表索引
 * 	inputslot - 待处理的元组 —— 为提高效率，这可以是该关系的 EvalPlanQualSlot() 返回的槽。
 *
 * 此函数测试 inputslot 中的元组是否仍然匹配相关过滤条件。为了使该结果有意义，输入元组通常必须是最新行版本（否则结果没有多大用处）并且已加锁（否则结果可能已过时）。这通常通过使用带 TUPLE_LOCK_FLAG_FIND_LAST_VERSION 标志的 table_tuple_lock() 来实现。
 *
 * 返回包含新候选更新/删除元组的槽；如果确定不应处理该行，则返回 NULL。
 */
TupleTableSlot *
EvalPlanQual(EPQState *epqstate, Relation relation,
			 Index rti, TupleTableSlot *inputslot)
{
	TupleTableSlot *slot;
	TupleTableSlot *testslot;

	Assert(rti > 0);

	/*
	 * 需要运行重新检查子查询。初始化或重新初始化 EPQ 状态。
	 */
	EvalPlanQualBegin(epqstate);

	/*
	 * 调用方通常会使用 EvalPlanQualSlot 来存储元组，以避免不必要的复制。
	 */
	testslot = EvalPlanQualSlot(epqstate, relation, rti);
	if (testslot != inputslot)
		ExecCopySlot(testslot, inputslot);

	/*
	 * 标记该关系已有可用的 EPQ 元组。（如果存在多个结果关系，其余关系仍标记为无可用元组。）
	 */
	epqstate->relsubs_done[rti - 1] = false;
	epqstate->relsubs_blocked[rti - 1] = false;

	/*
	 * 运行 EPQ 查询。我们假定它最多返回一个元组。
	 */
	slot = EvalPlanQualNext(epqstate);

	/*
	 * 如果获得了元组，则强制槽物化该元组，使其不依赖 EPQ 查询中的任何局部状态（特别是，该槽极可能包含对 copyTuple 中可能存在的任何按引用传递 datum 的引用）。与下一步一样，这是为了防范 EPQ 查询被过早复用。
	 */
	if (!TupIsNull(slot))
		ExecMaterializeSlot(slot);

	/*
	 * 清空测试元组，并标记此处没有可用元组。如果 EPQ 状态被复用来测试另一目标关系的元组，这是必需的。
	 */
	ExecClearTuple(testslot);
	epqstate->relsubs_blocked[rti - 1] = true;

	return slot;
}

/*
 * EvalPlanQualInit -- 在创建可能需要调用 EPQ 处理的计划状态节点期间进行初始化。
 *
 * 如果调用方打算使用 EvalPlanQual()，resultRelations 应为 EvalPlanQual() 的潜在目标关系的 RT 索引列表，且我们会确保列出的其他关系在 EvalPlanQual() 调用期间不返回任何元组。否则 resultRelations 应为 NIL。
 *
 * 注意：如果稍后通过 EvalPlanQualSetPlan 设置，subplan/auxrowmarks 可以为 NULL/NIL。
 */
void
EvalPlanQualInit(EPQState *epqstate, EState *parentestate,
				 Plan *subplan, List *auxrowmarks,
				 int epqParam, List *resultRelations)
{
	Index		rtsize = parentestate->es_range_table_size;

	/* 初始化在 EPQState 生命周期内不会变化的数据 */
	epqstate->parentestate = parentestate;
	epqstate->epqParam = epqParam;
	epqstate->resultRelations = resultRelations;

	/*
	 * 为每个潜在 rti 分配用于引用槽的空间 —— 现在就分配，而不是像其他动态分配资源那样在 EvalPlanQualBegin() 中分配，这样 EvalPlanQualSlot() 就可以用来存放*可能*稍后需要 EPQ 的元组，而不会强加 EvalPlanQualBegin() 的开销。
	 */
	epqstate->tuple_table = NIL;
	epqstate->relsubs_slot = palloc0_array(TupleTableSlot *, rtsize);

	/* ... 并记录 EvalPlanQualBegin 将需要的数据 */
	epqstate->plan = subplan;
	epqstate->arowMarks = auxrowmarks;

	/* ... 并将 EPQ 状态标记为不活跃 */
	epqstate->origslot = NULL;
	epqstate->recheckestate = NULL;
	epqstate->recheckplanstate = NULL;
	epqstate->relsubs_rowmark = NULL;
	epqstate->relsubs_done = NULL;
	epqstate->relsubs_blocked = NULL;
}

/*
 * EvalPlanQualSetPlan -- 设置或更改 EPQState 的子计划。
 *
 * 我们过去需要此函数以便 ModifyTable 能处理多个子计划。现在可以将其重构移除。
 */
void
EvalPlanQualSetPlan(EPQState *epqstate, Plan *subplan, List *auxrowmarks)
{
	/* 如果存在活跃的 EPQ 查询，则将其关闭 */
	EvalPlanQualEnd(epqstate);
	/* 并设置/更改计划指针 */
	epqstate->plan = subplan;
	/* rowmark 也依赖于该计划 */
	epqstate->arowMarks = auxrowmarks;
}

/*
 * 返回（必要时创建）用于 EPQ 测试元组的槽。
 *
 * 注意：这仅要求已调用过 EvalPlanQualInit()，不要求调用 EvalPlanQualBegin()。
 */
TupleTableSlot *
EvalPlanQualSlot(EPQState *epqstate,
				 Relation relation, Index rti)
{
	TupleTableSlot **slot;

	Assert(relation);
	Assert(rti > 0 && rti <= epqstate->parentestate->es_range_table_size);
	slot = &epqstate->relsubs_slot[rti - 1];

	if (*slot == NULL)
	{
		MemoryContext oldcontext;

		oldcontext = MemoryContextSwitchTo(epqstate->parentestate->es_query_cxt);
		*slot = table_slot_create(relation, &epqstate->tuple_table);
		MemoryContextSwitchTo(oldcontext);
	}

	return *slot;
}

/*
 * 为由 rti 标识且需要由 EvalPlanQual 操作扫描的非锁定关系获取当前行值。origslot 必须已设置为包含我们需要重新检查的当前结果行（顶层行）。如果找到替换元组则返回 true，否则返回 false。
 */
bool
EvalPlanQualFetchRowMark(EPQState *epqstate, Index rti, TupleTableSlot *slot)
{
	ExecAuxRowMark *earm = epqstate->relsubs_rowmark[rti - 1];
	ExecRowMark *erm;
	Datum		datum;
	bool		isNull;

	Assert(earm != NULL);
	Assert(epqstate->origslot != NULL);

	erm = earm->rowmark;

	if (RowMarkRequiresRowShareLock(erm->markType))
		elog(ERROR, "EvalPlanQual doesn't support locking rowmarks");

	/* 如果是子关系，必须检查是否由它生成了该行 */
	if (erm->rti != erm->prti)
	{
		Oid			tableoid;

		datum = ExecGetJunkAttribute(epqstate->origslot,
									 earm->toidAttNo,
									 &isNull);
		/* 非锁定关系可能位于外连接的内侧 */
		if (isNull)
			return false;

		tableoid = DatumGetObjectId(datum);

		Assert(OidIsValid(erm->relid));
		if (tableoid != erm->relid)
		{
			/* 此子关系当前处于不活跃状态 */
			return false;
		}
	}

	if (erm->markType == ROW_MARK_REFERENCE)
	{
		Assert(erm->relation != NULL);

		/* 获取元组的 ctid */
		datum = ExecGetJunkAttribute(epqstate->origslot,
									 earm->ctidAttNo,
									 &isNull);
		/* 非锁定关系可能位于外连接的内侧 */
		if (isNull)
			return false;

		/* 外部表上的获取请求必须传递给其 FDW */
		if (erm->relation->rd_rel->relkind == RELKIND_FOREIGN_TABLE)
		{
			FdwRoutine *fdwroutine;
			bool		updated = false;

			fdwroutine = GetFdwRoutineForRelation(erm->relation, false);
			/* 这一点应该已经检查过了，但为安全起见再检查一次 */
			if (fdwroutine->RefetchForeignRow == NULL)
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
						 errmsg("cannot lock rows in foreign table \"%s\"",
								RelationGetRelationName(erm->relation))));

			fdwroutine->RefetchForeignRow(epqstate->recheckestate,
										  erm,
										  datum,
										  slot,
										  &updated);
			if (TupIsNull(slot))
				elog(ERROR, "failed to fetch tuple for EvalPlanQual recheck");

			/*
			 * 理想情况下这里我们会坚持要求 updated == false，但那假定 FDW 能够精确跟踪该信息，而它们可能做不到。因此直接忽略该标志。
			 */
			return true;
		}
		else
		{
			/* 普通表，获取该元组 */
			if (!table_tuple_fetch_row_version(erm->relation,
											   (ItemPointer) DatumGetPointer(datum),
											   SnapshotAny, slot))
				elog(ERROR, "failed to fetch tuple for EvalPlanQual recheck");
			return true;
		}
	}
	else
	{
		Assert(erm->markType == ROW_MARK_COPY);

		/* 获取该关系的整行 Var */
		datum = ExecGetJunkAttribute(epqstate->origslot,
									 earm->wholeAttNo,
									 &isNull);
		/* 非锁定关系可能位于外连接的内侧 */
		if (isNull)
			return false;

		ExecStoreHeapTupleDatum(datum, slot);
		return true;
	}
}

/*
 * 从 EvalPlanQual 测试中获取下一行（如有）
 *
 * （实践中，永远不应超过一行...）
 */
TupleTableSlot *
EvalPlanQualNext(EPQState *epqstate)
{
	MemoryContext oldcontext;
	TupleTableSlot *slot;

	oldcontext = MemoryContextSwitchTo(epqstate->recheckestate->es_query_cxt);
	slot = ExecProcNode(epqstate->recheckplanstate);
	MemoryContextSwitchTo(oldcontext);

	return slot;
}

/*
 * 初始化或重置 EvalPlanQual 状态树
 */
void
EvalPlanQualBegin(EPQState *epqstate)
{
	EState	   *parentestate = epqstate->parentestate;
	EState	   *recheckestate = epqstate->recheckestate;

	if (recheckestate == NULL)
	{
		/* 首次执行，因此创建一个子 EState */
		EvalPlanQualStart(epqstate, epqstate->plan);
	}
	else
	{
		/*
		 * 我们已有合适的子 EPQ 树，因此直接重置即可。
		 */
		Index		rtsize = parentestate->es_range_table_size;
		PlanState  *rcplanstate = epqstate->recheckplanstate;

		/*
		 * 将 relsubs_done[] 标志重置为等于 relsubs_blocked[]，以便 EPQ 运行永远不会尝试从受阻塞的目标关系获取元组。
		 */
		memcpy(epqstate->relsubs_done, epqstate->relsubs_blocked,
			   rtsize * sizeof(bool));

		/* 重新复制父参数的当前值 */
		if (parentestate->es_plannedstmt->paramExecTypes != NIL)
		{
			int			i;

			/*
			 * 强制求值子计划可能需要的任何 InitPlan 输出，以防它们自 EvalPlanQualStart 以来被重置（参见其中的注释）。
			 */
			ExecSetParamPlanMulti(rcplanstate->plan->extParam,
								  GetPerTupleExprContext(parentestate));

			i = list_length(parentestate->es_plannedstmt->paramExecTypes);

			while (--i >= 0)
			{
				/* 复制值（如有），但不复制 execPlan 链接 */
				recheckestate->es_param_exec_vals[i].value =
					parentestate->es_param_exec_vals[i].value;
				recheckestate->es_param_exec_vals[i].isnull =
					parentestate->es_param_exec_vals[i].isnull;
			}
		}

		/*
		 * 将子计划树标记为需要在所有扫描节点处重新扫描。首次 ExecProcNode 会负责实际执行重新扫描。
		 */
		rcplanstate->chgParam = bms_add_member(rcplanstate->chgParam,
											   epqstate->epqParam);
	}
}

/*
 * 启动 EvalPlanQual 计划树的执行。
 *
 * 这是 ExecutorStart() 的精简版本：我们从顶层 estate 复制部分状态，而不是全新初始化。
 */
static void
EvalPlanQualStart(EPQState *epqstate, Plan *planTree)
{
	EState	   *parentestate = epqstate->parentestate;
	Index		rtsize = parentestate->es_range_table_size;
	EState	   *rcestate;
	MemoryContext oldcontext;
	ListCell   *l;

	epqstate->recheckestate = rcestate = CreateExecutorState();

	oldcontext = MemoryContextSwitchTo(rcestate->es_query_cxt);

	/* 表明这是一个用于执行 EPQ 的 EState */
	rcestate->es_epq_active = epqstate;

	/*
	 * 子 EPQ EState 与父级共享不可变状态的副本，例如快照、范围表和外部 Param 信息。它们需要各自独立的局部状态副本，包括元组表、es_param_exec_vals、结果关系信息等。
	 */
	rcestate->es_direction = ForwardScanDirection;
	rcestate->es_snapshot = parentestate->es_snapshot;
	rcestate->es_crosscheck_snapshot = parentestate->es_crosscheck_snapshot;
	rcestate->es_range_table = parentestate->es_range_table;
	rcestate->es_range_table_size = parentestate->es_range_table_size;
	rcestate->es_relations = parentestate->es_relations;
	rcestate->es_rowmarks = parentestate->es_rowmarks;
	rcestate->es_rteperminfos = parentestate->es_rteperminfos;
	rcestate->es_plannedstmt = parentestate->es_plannedstmt;
	rcestate->es_junkFilter = parentestate->es_junkFilter;
	rcestate->es_output_cid = parentestate->es_output_cid;
	rcestate->es_queryEnv = parentestate->es_queryEnv;

	/*
	 * 子计划所需的 ResultRelInfo 在子计划自身初始化时从头初始化。
	 */
	rcestate->es_result_relations = NULL;
	/* 不得复制 es_trig_target_relations */
	rcestate->es_top_eflags = parentestate->es_top_eflags;
	rcestate->es_instrument = parentestate->es_instrument;
	/* 不得复制 es_auxmodifytables */

	/*
	 * 外部参数列表直接与父级共享。内部参数工作空间必须是局部状态，但我们从父级复制初始值，以便访问已由父级计划树其他部分设置的任何参数值。
	 */
	rcestate->es_param_list_info = parentestate->es_param_list_info;
	if (parentestate->es_plannedstmt->paramExecTypes != NIL)
	{
		int			i;

		/*
		 * 强制求值子计划可能需要的任何 InitPlan 输出。（通过增加复杂度，或许可以将此推迟到子计划实际需要它们时再执行，但这似乎不值得麻烦；这本来就是边界情况，因为通常 InitPlan 在到达 EvalPlanQual 之前就已求值。）
		 *
		 * 这不会触及位于子计划树内部某处的 InitPlan 的输出参数，而只会触及附加在 ModifyTable 节点或其上层、且在子计划内被引用的 InitPlan。不过这没关系，因为规划器只会将前者附着到更低层的 SubqueryScan 节点上，而 EPQ 执行不会下降到 SubqueryScan 内部。
		 *
		 * EState 的每输出元组 econtext 对此而言生命周期足够短，因为在再次可能执行 EvalPlanQual 之前它应当会被重置。
		 */
		ExecSetParamPlanMulti(planTree->extParam,
							  GetPerTupleExprContext(parentestate));

		/* 现在创建内部参数工作空间 ... */
		i = list_length(parentestate->es_plannedstmt->paramExecTypes);
		rcestate->es_param_exec_vals = palloc0_array(ParamExecData, i);
		/* ... 并复制所有值，无论是否真的需要 */
		while (--i >= 0)
		{
			/* 复制值（如有），但不复制 execPlan 链接 */
			rcestate->es_param_exec_vals[i].value =
				parentestate->es_param_exec_vals[i].value;
			rcestate->es_param_exec_vals[i].isnull =
				parentestate->es_param_exec_vals[i].isnull;
		}
	}

	/*
	 * 复制 es_unpruned_relids，以便 ExecInitLockRows() 和 ExecInitModifyTable() 在初始化下方计划树时忽略已被剪枝的关系。
	 */
	rcestate->es_unpruned_relids = parentestate->es_unpruned_relids;

	/*
	 * 同时使 PartitionPruneInfo 和剪枝结果可用。这些内容必须完全一致，以便我们初始化与父级完全相同的 Append 和 MergeAppend 子计划。
	 */
	rcestate->es_part_prune_infos = parentestate->es_part_prune_infos;
	rcestate->es_part_prune_states = parentestate->es_part_prune_states;
	rcestate->es_part_prune_results = parentestate->es_part_prune_results;

	/* 我们还将借用父状态的 es_partition_directory */
	rcestate->es_partition_directory = parentestate->es_partition_directory;

	/*
	 * 为每个 SubPlan 初始化私有状态信息。必须在主查询树上运行 ExecInitNode 之前执行此操作，因为 ExecInitSubPlan 期望能够找到这些条目。部分 SubPlan 可能不会在我们要运行的那部分计划树中使用，但鉴于不易区分哪些会用到，我们干脆全部初始化。
	 */
	Assert(rcestate->es_subplanstates == NIL);
	foreach(l, parentestate->es_plannedstmt->subplans)
	{
		Plan	   *subplan = (Plan *) lfirst(l);
		PlanState  *subplanstate;

		subplanstate = ExecInitNode(subplan, rcestate, 0);
		rcestate->es_subplanstates = lappend(rcestate->es_subplanstates,
											 subplanstate);
	}

	/*
	 * 构建以 RTI 为索引的 rowmark 数组，以便 EvalPlanQualFetchRowMark() 可以高效地访问待获取的 rowmark。
	 */
	epqstate->relsubs_rowmark = palloc0_array(ExecAuxRowMark *, rtsize);
	foreach(l, epqstate->arowMarks)
	{
		ExecAuxRowMark *earm = (ExecAuxRowMark *) lfirst(l);

		epqstate->relsubs_rowmark[earm->rowmark->rti - 1] = earm;
	}

	/*
	 * 初始化各关系的 EPQ 元组状态。结果关系（如有）标记为阻塞；其他关系标记为未获取。
	 */
	epqstate->relsubs_done = palloc_array(bool, rtsize);
	epqstate->relsubs_blocked = palloc0_array(bool, rtsize);

	foreach(l, epqstate->resultRelations)
	{
		int			rtindex = lfirst_int(l);

		Assert(rtindex > 0 && rtindex <= rtsize);
		epqstate->relsubs_blocked[rtindex - 1] = true;
	}

	memcpy(epqstate->relsubs_done, epqstate->relsubs_blocked,
		   rtsize * sizeof(bool));

	/*
	 * 为需要运行的那部分计划树中的所有节点初始化私有状态信息。这会打开文件、分配存储，使我们准备好开始处理元组。
	 */
	epqstate->recheckplanstate = ExecInitNode(planTree, rcestate, 0);

	MemoryContextSwitchTo(oldcontext);
}

/*
 * EvalPlanQualEnd -- 在父计划状态节点终止时，或处理完当前 EPQ 子节点时关闭。
 *
 * 这是 ExecutorEnd() 的精简版本；基本上我们希望执行大部分常规清理，但*不*关闭结果关系（我们只是与外层查询共享它们）。不过，我们确实必须关闭任何被打开的结果关系和触发器目标关系，因为它们并非共享。（后者大概不应存在，但以防万一...）
 */
void
EvalPlanQualEnd(EPQState *epqstate)
{
	EState	   *estate = epqstate->recheckestate;
	Index		rtsize;
	MemoryContext oldcontext;
	ListCell   *l;

	rtsize = epqstate->parentestate->es_range_table_size;

	/*
	 * 即使 EPQ 尚未启动，我们也可能拥有一个元组表，因为我们允许在不调用 EvalPlanQualBegin() 的情况下使用 EvalPlanQualSlot()。
	 */
	if (epqstate->tuple_table != NIL)
	{
		memset(epqstate->relsubs_slot, 0,
			   rtsize * sizeof(TupleTableSlot *));
		ExecResetTupleTable(epqstate->tuple_table, true);
		epqstate->tuple_table = NIL;
	}

	/* EPQ 尚未启动，无需进一步操作 */
	if (estate == NULL)
		return;

	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	ExecEndNode(epqstate->recheckplanstate);

	foreach(l, estate->es_subplanstates)
	{
		PlanState  *subplanstate = (PlanState *) lfirst(l);

		ExecEndNode(subplanstate);
	}

	/* 丢弃每 estate 元组表，某些节点可能使用了它 */
	ExecResetTupleTable(estate->es_tupleTable, false);

	/* 关闭附加到此 EState 的所有结果关系和触发器目标关系 */
	ExecCloseResultRelations(estate);

	MemoryContextSwitchTo(oldcontext);

	/*
	 * 在释放执行器状态之前将分区目录置为 NULL。由于 EvalPlanQualStart() 只是借用了父 EState 的目录，我们最好留给父级去删除它。
	 */
	estate->es_partition_directory = NULL;

	FreeExecutorState(estate);

	/* 将 EPQState 标记为空闲 */
	epqstate->origslot = NULL;
	epqstate->recheckestate = NULL;
	epqstate->recheckplanstate = NULL;
	epqstate->relsubs_rowmark = NULL;
	epqstate->relsubs_done = NULL;
	epqstate->relsubs_blocked = NULL;
}
