/*-------------------------------------------------------------------------
 *
 * execUtils.c
 * 	  杂项执行器实用工具例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/execUtils.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		CreateExecutorState		创建/删除执行器工作状态
 * 		FreeExecutorState
 * 		CreateExprContext
 * 		CreateStandaloneExprContext
 * 		FreeExprContext
 * 		ReScanExprContext
 *
 * 		ExecAssignExprContext	计划节点初始化例程的通用代码
 * 		等
 *
 * 		ExecOpenScanRelation	扫描节点初始化例程的通用代码
 *
 * 		ExecInitRangeTable		设置执行器的范围表相关数据
 *
 * 		ExecGetRangeTableRelation		获取范围表项对应的 Relation
 *
 * 		executor_errposition	报告错误的语法位置
 *
 * 		RegisterExprContextCallback    注册函数关闭回调
 * 		UnregisterExprContextCallback  注销函数关闭回调
 *
 * 		GetAttributeByName		运行时从元组中提取列
 * 		GetAttributeByNum
 *
 * 	 说明
 * 		传统上，此文件用于存放其他地方不太合适归类的杂项执行器
 * 		支持代码。
 */

#include "postgres.h"

#include "access/parallel.h"
#include "access/table.h"
#include "access/tableam.h"
#include "access/tupconvert.h"
#include "executor/executor.h"
#include "executor/nodeModifyTable.h"
#include "jit/jit.h"
#include "mb/pg_wchar.h"
#include "miscadmin.h"
#include "parser/parse_relation.h"
#include "partitioning/partdesc.h"
#include "port/pg_bitutils.h"
#include "storage/lmgr.h"
#include "utils/builtins.h"
#include "utils/memutils.h"
#include "utils/rel.h"
#include "utils/typcache.h"


static bool tlist_matches_tupdesc(PlanState *ps, List *tlist, int varno, TupleDesc tupdesc);
static void ShutdownExprContext(ExprContext *econtext, bool isCommit);
static RTEPermissionInfo *GetResultRTEPermissionInfo(ResultRelInfo *relinfo, EState *estate);


/* ----------------------------------------------------------------
 * 				 执行器状态与内存管理函数
 * ----------------------------------------------------------------
 */

/* ----------------
 * 		CreateExecutorState
 *
 * 		创建并初始化一个 EState 节点，它是整个执行器调用期间
 * 		工作存储空间的根。
 *
 * 主要职责是创建每查询（per-query）内存上下文，用于保存在整个查询
 * 生命周期内存在的所有工作数据。注意，该每查询上下文将成为调用者
 * CurrentMemoryContext 的子上下文。
 * ----------------
 */
EState *
CreateExecutorState(void)
{
	EState	   *estate;
	MemoryContext qcontext;
	MemoryContext oldcontext;

	/*
	 * 为本次执行器运行创建每查询内存上下文。
	 */
	qcontext = AllocSetContextCreate(CurrentMemoryContext,
									 "ExecutorState",
									 ALLOCSET_DEFAULT_SIZES);

	/*
	 * 在每查询上下文中分配 EState 节点。这样在关闭时就不需要为它单独调用
	 * pfree()。
	 */
	oldcontext = MemoryContextSwitchTo(qcontext);

	estate = makeNode(EState);

	/*
	 * 初始化执行器状态（EState）结构体的所有字段
	 */
	estate->es_direction = ForwardScanDirection;
	estate->es_snapshot = InvalidSnapshot;	/* 调用者必须初始化此字段 */
	estate->es_crosscheck_snapshot = InvalidSnapshot;	/* 无交叉检查 */
	estate->es_range_table = NIL;
	estate->es_range_table_size = 0;
	estate->es_relations = NULL;
	estate->es_rowmarks = NULL;
	estate->es_rteperminfos = NIL;
	estate->es_plannedstmt = NULL;
	estate->es_part_prune_infos = NIL;
	estate->es_part_prune_states = NIL;
	estate->es_part_prune_results = NIL;
	estate->es_unpruned_relids = NULL;

	estate->es_junkFilter = NULL;

	estate->es_output_cid = (CommandId) 0;

	estate->es_result_relations = NULL;
	estate->es_opened_result_relations = NIL;
	estate->es_tuple_routing_result_relations = NIL;
	estate->es_trig_target_relations = NIL;

	estate->es_insert_pending_result_relations = NIL;
	estate->es_insert_pending_modifytables = NIL;

	estate->es_param_list_info = NULL;
	estate->es_param_exec_vals = NULL;

	estate->es_queryEnv = NULL;

	estate->es_query_cxt = qcontext;

	estate->es_tupleTable = NIL;

	estate->es_processed = 0;
	estate->es_total_processed = 0;

	estate->es_top_eflags = 0;
	estate->es_instrument = 0;
	estate->es_finished = false;

	estate->es_exprcontexts = NIL;

	estate->es_subplanstates = NIL;

	estate->es_auxmodifytables = NIL;

	estate->es_per_tuple_exprcontext = NULL;

	estate->es_sourceText = NULL;

	estate->es_use_parallel_mode = false;
	estate->es_parallel_workers_to_launch = 0;
	estate->es_parallel_workers_launched = 0;

	estate->es_jit_flags = 0;
	estate->es_jit = NULL;

	/*
	 * 返回执行器状态结构体
	 */
	MemoryContextSwitchTo(oldcontext);

	return estate;
}

/* ----------------
 * 		FreeExecutorState
 *
 * 		释放 EState 及其所有剩余的工作存储空间。
 *
 * 注意：此函数不负责释放非内存资源，例如打开的关系或缓冲区钉住（pin）。
 * 但它会关闭 EState 内所有仍处于活动状态的 ExprContext，并释放关联的
 * 已 JIT 编译表达式。对于 EState 仅用于表达式求值而非运行完整 Plan 的
 * 情况，这样的清理已经足够。
 *
 * 此函数可在任何内存上下文中调用……只要它不是待释放的上下文之一即可。
 * ----------------
 */
void
FreeExecutorState(EState *estate)
{
	/*
	 * 关闭并释放所有剩余的 ExprContext。我们显式地这样做，以确保所有剩余的
	 * 关闭回调都会被调用（因为它们可能需要释放不只是位于每查询内存上下文中
	 * 的内存的资源）。
	 */
	while (estate->es_exprcontexts)
	{
		/*
		 * XXX：似乎应该有比重复调用 list_delete() 更快的实现方式，对吧？
		 */
		FreeExprContext((ExprContext *) linitial(estate->es_exprcontexts),
						true);
		/* FreeExprContext 已经为我们移除了链表节点 */
	}

	/* 如果已分配 JIT 上下文，则释放它 */
	if (estate->es_jit)
	{
		jit_release_context(estate->es_jit);
		estate->es_jit = NULL;
	}

	/* 如果已分配分区目录，则释放它 */
	if (estate->es_partition_directory)
	{
		DestroyPartitionDirectory(estate->es_partition_directory);
		estate->es_partition_directory = NULL;
	}

	/*
	 * 释放每查询内存上下文，从而释放包括 EState 节点本身在内的所有工作内存。
	 */
	MemoryContextDelete(estate->es_query_cxt);
}

/*
 * CreateExprContext() 和 CreateWorkExprContext() 的内部实现，允许控制
 * AllocSet 参数。
 */
static ExprContext *
CreateExprContextInternal(EState *estate, Size minContextSize,
						  Size initBlockSize, Size maxBlockSize)
{
	ExprContext *econtext;
	MemoryContext oldcontext;

	/* 在每查询内存上下文中创建 ExprContext 节点 */
	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	econtext = makeNode(ExprContext);

	/* 初始化 ExprContext 的字段 */
	econtext->ecxt_scantuple = NULL;
	econtext->ecxt_innertuple = NULL;
	econtext->ecxt_outertuple = NULL;

	econtext->ecxt_per_query_memory = estate->es_query_cxt;

	/*
	 * 在此上下文中创建用于表达式求值的工作内存。
	 */
	econtext->ecxt_per_tuple_memory =
		AllocSetContextCreate(estate->es_query_cxt,
							  "ExprContext",
							  minContextSize,
							  initBlockSize,
							  maxBlockSize);

	econtext->ecxt_param_exec_vals = estate->es_param_exec_vals;
	econtext->ecxt_param_list_info = estate->es_param_list_info;

	econtext->ecxt_aggvalues = NULL;
	econtext->ecxt_aggnulls = NULL;

	econtext->caseValue_datum = (Datum) 0;
	econtext->caseValue_isNull = true;

	econtext->domainValue_datum = (Datum) 0;
	econtext->domainValue_isNull = true;

	econtext->ecxt_estate = estate;

	econtext->ecxt_callbacks = NULL;

	/*
	 * 将 ExprContext 链入 EState，以确保在释放 EState 时将其关闭。由于我们
	 * 使用 lcons()，关闭顺序将与创建顺序相反；这虽未必至关重要，但绝无害处。
	 */
	estate->es_exprcontexts = lcons(econtext, estate->es_exprcontexts);

	MemoryContextSwitchTo(oldcontext);

	return econtext;
}

/* ----------------
 * 		CreateExprContext
 *
 * 		在 EState 内创建一个用于表达式求值的上下文。
 *
 * 一次执行器运行可能需要多个 ExprContext（我们通常为每个 Plan 节点创建
 * 一个，另外再为每输出元组处理如约束检查创建一个）。每个 ExprContext
 * 都有自己独立的"每元组"（per-tuple）内存上下文。
 *
 * 注意，我们对调用者的内存上下文不做任何假设。
 * ----------------
 */
ExprContext *
CreateExprContext(EState *estate)
{
	return CreateExprContextInternal(estate, ALLOCSET_DEFAULT_SIZES);
}


/* ----------------
 * 		CreateWorkExprContext
 *
 * 与 CreateExprContext 类似，但会根据 work_mem 将 AllocSet 的尺寸设置为
 * 合理的比例。如果最大块分配尺寸过大，单次分配就很容易直接超过 work_mem。
 * ----------------
 */
ExprContext *
CreateWorkExprContext(EState *estate)
{
	Size		maxBlockSize;

	maxBlockSize = pg_prevpower2_size_t(work_mem * (Size) 1024 / 16);

	/* 但不得大于 ALLOCSET_DEFAULT_MAXSIZE */
	maxBlockSize = Min(maxBlockSize, ALLOCSET_DEFAULT_MAXSIZE);

	/* 且不得小于 ALLOCSET_DEFAULT_INITSIZE */
	maxBlockSize = Max(maxBlockSize, ALLOCSET_DEFAULT_INITSIZE);

	return CreateExprContextInternal(estate, ALLOCSET_DEFAULT_MINSIZE,
									 ALLOCSET_DEFAULT_INITSIZE, maxBlockSize);
}

/* ----------------
 * 		CreateStandaloneExprContext
 *
 * 		创建一个用于独立表达式求值的上下文。
 *
 * 以这种方式创建的 ExprContext 可用于求值不包含 Param、子计划或 Var
 * 引用的表达式（将元组引用放入 scantuple 字段或许也能工作，但看起来
 * 并不明智）。
 *
 * ExprContext 结构体在调用者当前内存上下文中分配，后者同时也成为它的
 * "每查询"上下文。
 *
 * 调用者有责任在完成后释放该 ExprContext，或者至少确保所有关闭回调都已
 * 被调用（ReScanExprContext() 适用于此目的）。否则可能会泄漏非内存资源。
 * ----------------
 */
ExprContext *
CreateStandaloneExprContext(void)
{
	ExprContext *econtext;

	/* 在调用者的内存上下文中创建 ExprContext 节点 */
	econtext = makeNode(ExprContext);

	/* 初始化 ExprContext 的字段 */
	econtext->ecxt_scantuple = NULL;
	econtext->ecxt_innertuple = NULL;
	econtext->ecxt_outertuple = NULL;

	econtext->ecxt_per_query_memory = CurrentMemoryContext;

	/*
	 * 在此上下文中创建用于表达式求值的工作内存。
	 */
	econtext->ecxt_per_tuple_memory =
		AllocSetContextCreate(CurrentMemoryContext,
							  "ExprContext",
							  ALLOCSET_DEFAULT_SIZES);

	econtext->ecxt_param_exec_vals = NULL;
	econtext->ecxt_param_list_info = NULL;

	econtext->ecxt_aggvalues = NULL;
	econtext->ecxt_aggnulls = NULL;

	econtext->caseValue_datum = (Datum) 0;
	econtext->caseValue_isNull = true;

	econtext->domainValue_datum = (Datum) 0;
	econtext->domainValue_isNull = true;

	econtext->ecxt_estate = NULL;

	econtext->ecxt_callbacks = NULL;

	return econtext;
}

/* ----------------
 * 		FreeExprContext
 *
 * 		释放一个表达式上下文，包括调用所有剩余的关闭回调。
 *
 * 由于我们释放了用于表达式求值的临时上下文，之前计算出的任何按引用传递的
 * 表达式结果都会失效！
 *
 * 如果 isCommit 为 false，说明我们是在错误清理路径中被调用的，不应调用
 * 回调而只需释放内存。（也许更好的做法是调用回调并向其传递 isCommit 标志，
 * 但这需要更侵入式的代码改动，目前看来尚不值得。）
 *
 * 注意，我们对调用者的内存上下文不做任何假设。
 * ----------------
 */
void
FreeExprContext(ExprContext *econtext, bool isCommit)
{
	EState	   *estate;

	/* 调用所有已注册的回调 */
	ShutdownExprContext(econtext, isCommit);
	/* 并清理所使用的内存 */
	MemoryContextDelete(econtext->ecxt_per_tuple_memory);
	/* 将自身从所属的 EState（如有）中摘除 */
	estate = econtext->ecxt_estate;
	if (estate)
		estate->es_exprcontexts = list_delete_ptr(estate->es_exprcontexts,
												  econtext);
	/* 并删除 ExprContext 节点 */
	pfree(econtext);
}

/*
 * ReScanExprContext
 *
 * 		重置表达式上下文，为其所属计划节点的重新扫描做准备。这需要
 * 		调用所有已注册的关闭回调，因为任何部分完成的集合返回函数
 * 		都必须被取消。
 *
 * 注意，我们对调用者的内存上下文不做任何假设。
 */
void
ReScanExprContext(ExprContext *econtext)
{
	/* 调用所有已注册的回调 */
	ShutdownExprContext(econtext, true);
	/* 并清理所使用的内存 */
	MemoryContextReset(econtext->ecxt_per_tuple_memory);
}

/*
 * 为 EState 构建一个每输出元组（per-output-tuple）ExprContext。
 *
 * 此函数通常通过 GetPerTupleExprContext() 宏调用，而不是直接调用。
 */
ExprContext *
MakePerTupleExprContext(EState *estate)
{
	if (estate->es_per_tuple_exprcontext == NULL)
		estate->es_per_tuple_exprcontext = CreateExprContext(estate);

	return estate->es_per_tuple_exprcontext;
}


/* ----------------------------------------------------------------
 * 				 杂项节点初始化支持函数
 *
 * 注意：预期调用这些函数时 CurrentMemoryContext 均等于每查询内存上下文。
 * ----------------------------------------------------------------
 */

/* ----------------
 * 		ExecAssignExprContext
 *
 * 		此函数初始化 ps_ExprContext 字段。只有使用 ExecQual 或 ExecProject
 * 		的节点才需要这样做，因为这些例程需要 econtext。不需要求值表达式的
 * 		其他节点无需调用它。
 * ----------------
 */
void
ExecAssignExprContext(EState *estate, PlanState *planstate)
{
	planstate->ps_ExprContext = CreateExprContext(estate);
}

/* ----------------
 * 		ExecGetResultType
 * ----------------
 */
TupleDesc
ExecGetResultType(PlanState *planstate)
{
	return planstate->ps_ResultTupleDesc;
}

/*
 * ExecGetResultSlotOps - 关于节点结果槽类型的信息
 */
const TupleTableSlotOps *
ExecGetResultSlotOps(PlanState *planstate, bool *isfixed)
{
	if (planstate->resultopsset && planstate->resultops)
	{
		if (isfixed)
			*isfixed = planstate->resultopsfixed;
		return planstate->resultops;
	}

	if (isfixed)
	{
		if (planstate->resultopsset)
			*isfixed = planstate->resultopsfixed;
		else if (planstate->ps_ResultTupleSlot)
			*isfixed = TTS_FIXED(planstate->ps_ResultTupleSlot);
		else
			*isfixed = false;
	}

	if (!planstate->ps_ResultTupleSlot)
		return &TTSOpsVirtual;

	return planstate->ps_ResultTupleSlot->tts_ops;
}

/*
 * ExecGetCommonSlotOps - 识别共同的结果槽类型（如有）
 *
 * 如果所有给定的 PlanState 节点都返回相同的固定元组槽类型，则返回该槽类型
 * 对应的 slot ops 结构体；否则返回 NULL。
 */
const TupleTableSlotOps *
ExecGetCommonSlotOps(PlanState **planstates, int nplans)
{
	const TupleTableSlotOps *result;
	bool		isfixed;

	if (nplans <= 0)
		return NULL;
	result = ExecGetResultSlotOps(planstates[0], &isfixed);
	if (!isfixed)
		return NULL;
	for (int i = 1; i < nplans; i++)
	{
		const TupleTableSlotOps *thisops;

		thisops = ExecGetResultSlotOps(planstates[i], &isfixed);
		if (!isfixed)
			return NULL;
		if (result != thisops)
			return NULL;
	}
	return result;
}

/*
 * ExecGetCommonChildSlotOps - 同上，针对 PlanState 的标准子节点
 */
const TupleTableSlotOps *
ExecGetCommonChildSlotOps(PlanState *ps)
{
	PlanState  *planstates[2];

	planstates[0] = outerPlanState(ps);
	planstates[1] = innerPlanState(ps);
	return ExecGetCommonSlotOps(planstates, 2);
}


/* ----------------
 * 		ExecAssignProjectionInfo
 *
 * 根据节点的目标列表构建投影信息
 *
 * inputDesc 的注意事项与 ExecBuildProjectionInfo 相同：对于关系扫描节点
 * 需要提供它，对于上层节点可以传 NULL
 * ----------------
 */
void
ExecAssignProjectionInfo(PlanState *planstate,
						 TupleDesc inputDesc)
{
	planstate->ps_ProjInfo =
		ExecBuildProjectionInfo(planstate->plan->targetlist,
								planstate->ps_ExprContext,
								planstate->ps_ResultTupleSlot,
								planstate,
								inputDesc);
}


/* ----------------
 * 		ExecConditionalAssignProjectionInfo
 *
 * 与 ExecAssignProjectionInfo 类似，但如果不需要投影，则存储 NULL 而不是
 * 构建投影信息
 * ----------------
 */
void
ExecConditionalAssignProjectionInfo(PlanState *planstate, TupleDesc inputDesc,
									int varno)
{
	if (tlist_matches_tupdesc(planstate,
							  planstate->plan->targetlist,
							  varno,
							  inputDesc))
	{
		planstate->ps_ProjInfo = NULL;
		planstate->resultopsset = planstate->scanopsset;
		planstate->resultopsfixed = planstate->scanopsfixed;
		planstate->resultops = planstate->scanops;
	}
	else
	{
		if (!planstate->ps_ResultTupleSlot)
		{
			ExecInitResultSlot(planstate, &TTSOpsVirtual);
			planstate->resultops = &TTSOpsVirtual;
			planstate->resultopsfixed = true;
			planstate->resultopsset = true;
		}
		ExecAssignProjectionInfo(planstate, inputDesc);
	}
}

static bool
tlist_matches_tupdesc(PlanState *ps, List *tlist, int varno, TupleDesc tupdesc)
{
	int			numattrs = tupdesc->natts;
	int			attrno;
	ListCell   *tlist_item = list_head(tlist);

	/* 检查目标列表（tlist）的属性 */
	for (attrno = 1; attrno <= numattrs; attrno++)
	{
		Form_pg_attribute att_tup = TupleDescAttr(tupdesc, attrno - 1);
		Var		   *var;

		if (tlist_item == NULL)
			return false;		/* tlist 过短 */
		var = (Var *) ((TargetEntry *) lfirst(tlist_item))->expr;
		if (!var || !IsA(var, Var))
			return false;		/* tlist 项不是 Var */
		/* 如果这些 Assert 失败，说明规划器出错了 */
		Assert(var->varno == varno);
		Assert(var->varlevelsup == 0);
		if (var->varattno != attrno)
			return false;		/* 顺序错乱 */
		if (att_tup->attisdropped)
			return false;		/* 表包含已删除列 */
		if (att_tup->atthasmissing)
			return false;		/* 表包含带有缺失值（missing values）的列 */

		/*
		 * 注意：通常 Var 的类型应当与 tupdesc 完全匹配，但在涉及具有不同 typmod
		 * 的列进行 UNION 的情况下，Var 可能来自 UNION 之上，因而 typmod 为 -1。
		 * 这是合法情况，因为 Var 仍描述该列，只是不如 tupdesc 那样精确。我们可以
		 * 修改规划器来避免这一点，但那样它就会插入投影步骤，仅为了把特定的 typmod
		 * 转成 typmod -1，这相当愚蠢。
		 */
		if (var->vartype != att_tup->atttypid ||
			(var->vartypmod != att_tup->atttypmod &&
			 var->vartypmod != -1))
			return false;		/* 类型不匹配 */

		tlist_item = lnext(tlist, tlist_item);
	}

	if (tlist_item)
		return false;			/* tlist 过长 */

	return true;
}


/* ----------------------------------------------------------------
 * 				  扫描节点支持
 * ----------------------------------------------------------------
 */

/* ----------------
 * 		ExecAssignScanType
 * ----------------
 */
void
ExecAssignScanType(ScanState *scanstate, TupleDesc tupDesc)
{
	TupleTableSlot *slot = scanstate->ss_ScanTupleSlot;

	ExecSetSlotDescriptor(slot, tupDesc);
}

/* ----------------
 * 		ExecCreateScanSlotFromOuterPlan（从外层计划创建扫描槽）
 * ----------------
 */
void
ExecCreateScanSlotFromOuterPlan(EState *estate,
								ScanState *scanstate,
								const TupleTableSlotOps *tts_ops)
{
	PlanState  *outerPlan;
	TupleDesc	tupDesc;

	outerPlan = outerPlanState(scanstate);
	tupDesc = ExecGetResultType(outerPlan);

	ExecInitScanTupleSlot(estate, scanstate, tupDesc, tts_ops, 0);
}

/* ----------------------------------------------------------------
 * 		ExecRelationIsTargetRelation
 *
 * 		检测某个关系（由范围表索引标识）是否为查询的目标关系之一。
 *
 * 注意：目前核心代码已不再使用此函数。我们保留它是因为外部数据包装器
 * （FDW）可能希望用它来确定其外部表是否为目标关系。
 * ----------------------------------------------------------------
 */
bool
ExecRelationIsTargetRelation(EState *estate, Index scanrelid)
{
	return bms_is_member(scanrelid, estate->es_plannedstmt->resultRelationRelids);
}

/*
 * 如果扫描节点的关系未被该查询修改，则返回 true。
 *
 * 这并非完全精确。从同一张表执行 INSERT ... SELECT 时，不会将扫描关系
 * 加入 resultRelationRelids，因此即使查询会修改它，也会将其报告为只读。
 *
 * 反之，当查询中的任何关系具有修改型行标记（row mark）时，其他所有关系
 * 都会获得 ROW_MARK_REFERENCE，导致即使它们可能是只读的，也会被报告为
 * 非只读。
 */
bool
ScanRelIsReadOnly(ScanState *ss)
{
	Index		scanrelid = ((Scan *) ss->ps.plan)->scanrelid;
	PlannedStmt *pstmt = ss->ps.state->es_plannedstmt;

	return !bms_is_member(scanrelid, pstmt->resultRelationRelids) &&
		!bms_is_member(scanrelid, pstmt->rowMarkRelids);
}

/* ----------------------------------------------------------------
 * 		ExecOpenScanRelation
 *
 * 		打开将由底层扫描计划节点扫描的堆关系。
 * 		此函数应在节点的 ExecInit 例程期间调用。
 * ----------------------------------------------------------------
 */
Relation
ExecOpenScanRelation(EState *estate, Index scanrelid, int eflags)
{
	Relation	rel;

	/* 打开关系。 */
	rel = ExecGetRangeTableRelation(estate, scanrelid, false);

	/*
	 * 如果我们试图扫描一个不可扫描的关系，则报错，除非该查询实际上不会被运行。
	 * 在这里做检查或许有点权宜之计，但没有更好的位置了。
	 */
	if ((eflags & (EXEC_FLAG_EXPLAIN_ONLY | EXEC_FLAG_WITH_NO_DATA)) == 0 &&
		!RelationIsScannable(rel))
		ereport(ERROR,
				(errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
				 errmsg("materialized view \"%s\" has not been populated",
						RelationGetRelationName(rel)),
				 errhint("Use the REFRESH MATERIALIZED VIEW command.")));

	return rel;
}

/*
 * ExecInitRangeTable
 * 		设置执行器的范围表相关数据
 *
 * 除了范围表本身之外，还初始化按范围表索引下标访问的数组。
 */
void
ExecInitRangeTable(EState *estate, List *rangeTable, List *permInfos,
				   Bitmapset *unpruned_relids)
{
	/* 按原样记住范围表 List */
	estate->es_range_table = rangeTable;

	/* ……以及 RTEPermissionInfo List */
	estate->es_rteperminfos = permInfos;

	/* 设置关联数组的大小 */
	estate->es_range_table_size = list_length(rangeTable);

	/*
	 * 初始化由 RT 索引组成的位图集（es_unpruned_relids），用于表示在执行
	 * 期间将被扫描的关系。此集合最初由调用者填充，稍后可能会由
	 * ExecDoInitialPruning() 扩展，以包含未被剪枝的叶子分区的 RT 索引。
	 */
	estate->es_unpruned_relids = unpruned_relids;

	/*
	 * 分配一个数组，用于存储与每个范围表项对应的已打开 Relation，并将条目
	 * 初始化为 NULL。关系按需打开并存储在此处。
	 */
	estate->es_relations = (Relation *)
		palloc0(estate->es_range_table_size * sizeof(Relation));

	/*
	 * es_result_relations 和 es_rowmarks 也与 es_range_table 平行，但仅在
	 * 需要时分配。
	 */
	estate->es_result_relations = NULL;
	estate->es_rowmarks = NULL;
}

/*
 * ExecGetRangeTableRelation
 * 		打开范围表项对应的 Relation（如果尚未打开）
 *
 * 这些 Relation 将在 ExecEndPlan() 中关闭。
 *
 * 如果 isResultRel 为 true，则该关系被用作结果关系。这样的关系可能已被
 * 剪枝，这对结果关系是可以接受的，但对扫描关系不行；详情参见
 * ExecInitModifyTable() 中的说明。如果 isResultRel 为 false，调用者在
 * 调用此函数之前必须确保 'rti' 引用的是未被剪枝的关系（即它是
 * estate->es_unpruned_relids 的成员）。试图打开已被剪枝的关系进行扫描
 * 将导致错误。
 */
Relation
ExecGetRangeTableRelation(EState *estate, Index rti, bool isResultRel)
{
	Relation	rel;

	Assert(rti > 0 && rti <= estate->es_range_table_size);

	if (!isResultRel && !bms_is_member(rti, estate->es_unpruned_relids))
		elog(ERROR, "trying to open a pruned relation");

	rel = estate->es_relations[rti - 1];
	if (rel == NULL)
	{
		/* 首次经过，因此打开关系 */
		RangeTblEntry *rte = exec_rt_fetch(rti, estate);

		Assert(rte->rtekind == RTE_RELATION);

		if (!IsParallelWorker())
		{
			/*
			 * 在正常查询中，我们应该已经持有适当的锁，但仍通过 Assert 验证这一点。
			 * 由于 table_open 内部已经有一个坚持必须持有某种锁的 Assert，因此似乎只需
			 * 在 rellockmode 高于最低级别时检查这一点即可。
			 */
			rel = table_open(rte->relid, NoLock);
			Assert(rte->rellockmode == AccessShareLock ||
				   CheckRelationLockedByMe(rel, rte->rellockmode, false));
		}
		else
		{
			/*
			 * 如果我们是并行工作进程，就需要对该关系获取我们自己的本地锁。这可以
			 * 确保在父进程先于我们退出的情况下行为正常。
			 */
			rel = table_open(rte->relid, rte->rellockmode);
		}

		estate->es_relations[rti - 1] = rel;
	}

	return rel;
}

/*
 * ExecInitResultRelation
 * 		打开由传入的 RT 索引给定的关系，并填充其 ResultRelInfo 节点
 *
 * 在这里，我们还将 ResultRelInfo 保存到 estate->es_result_relations
 * 数组中，以便稍后可以通过 RT 索引访问它。
 */
void
ExecInitResultRelation(EState *estate, ResultRelInfo *resultRelInfo,
					   Index rti)
{
	Relation	resultRelationDesc;

	resultRelationDesc = ExecGetRangeTableRelation(estate, rti, true);
	InitResultRelInfo(resultRelInfo,
					  resultRelationDesc,
					  rti,
					  NULL,
					  estate->es_instrument);

	if (estate->es_result_relations == NULL)
		estate->es_result_relations = (ResultRelInfo **)
			palloc0(estate->es_range_table_size * sizeof(ResultRelInfo *));
	estate->es_result_relations[rti - 1] = resultRelInfo;

	/*
	 * 保存在列表中可以在只有少数条目可能为非 NULL 时，避免不必要地遍历整个数组。
	 */
	estate->es_opened_result_relations =
		lappend(estate->es_opened_result_relations, resultRelInfo);
}

/*
 * UpdateChangedParamSet
 * 		将变更的参数添加到计划节点的 chgParam 集合中
 */
void
UpdateChangedParamSet(PlanState *node, Bitmapset *newchg)
{
	Bitmapset  *parmset;

	/*
	 * 计划节点仅依赖于其 allParam 集合中列出的参数。不要将任何其他参数加入
	 * 其 chgParam 集合。
	 */
	parmset = bms_intersect(node->plan->allParam, newchg);
	node->chgParam = bms_join(node->chgParam, parmset);
}

/*
 * executor_errposition
 * 		尽可能报告执行期游标位置。
 *
 * 预期在 ereport() 调用中使用此函数。返回值是一个哑值（实际上始终为 0）。
 *
 * 语法解析树中存储的位置是源码字符串中的字节偏移量。我们必须将其转换为
 * 从 1 开始的字符索引以报告给客户端。（我们之所以采用这种方式，是为了避免
 * 在正常的无错误路径上产生不必要开销：计算字符索引比存储词元偏移量昂贵得多。）
 */
int
executor_errposition(EState *estate, int location)
{
	int			pos;

	/* 如果未提供位置，则为空操作 */
	if (location < 0)
		return 0;
	/* 如果源码文本不可用，则无法执行任何操作 */
	if (estate == NULL || estate->es_sourceText == NULL)
		return 0;
	/* 将偏移量转换为字符编号 */
	pos = pg_mbstrlen_with_len(estate->es_sourceText, location) + 1;
	/* 并将其传递给 ereport 机制 */
	return errposition(pos);
}

/*
 * 在 ExprContext 中注册一个关闭回调。
 *
 * 当 ExprContext 被删除或重新扫描时，关闭回调将（按注册的逆序）被调用。
 * 这为在该上下文中调用的函数提供了一个执行所需清理的钩子——对于返回集合
 * 的函数尤其有用。注意，如果执行因错误而中止，将不会调用该回调。
 */
void
RegisterExprContextCallback(ExprContext *econtext,
							ExprContextCallbackFunction function,
							Datum arg)
{
	ExprContext_CB *ecxt_callback;

	/* 将信息保存在适当的内存上下文中 */
	ecxt_callback = (ExprContext_CB *)
		MemoryContextAlloc(econtext->ecxt_per_query_memory,
						   sizeof(ExprContext_CB));

	ecxt_callback->function = function;
	ecxt_callback->arg = arg;

	/* 链接到链表头部以获得正确的执行顺序 */
	ecxt_callback->next = econtext->ecxt_callbacks;
	econtext->ecxt_callbacks = ecxt_callback;
}

/*
 * 在 ExprContext 中注销一个关闭回调。
 *
 * 任何与该函数和参数匹配的列表条目都将被移除。当不再需要调用该回调时，
 * 可以使用此函数。
 */
void
UnregisterExprContextCallback(ExprContext *econtext,
							  ExprContextCallbackFunction function,
							  Datum arg)
{
	ExprContext_CB **prev_callback;
	ExprContext_CB *ecxt_callback;

	prev_callback = &econtext->ecxt_callbacks;

	while ((ecxt_callback = *prev_callback) != NULL)
	{
		if (ecxt_callback->function == function && ecxt_callback->arg == arg)
		{
			*prev_callback = ecxt_callback->next;
			pfree(ecxt_callback);
		}
		else
			prev_callback = &ecxt_callback->next;
	}
}

/*
 * 调用在 ExprContext 中注册的所有关闭回调。
 *
 * 回调列表会被清空（如果这只是重新扫描重置，而不是删除 ExprContext，
 * 这一点很重要）。
 *
 * 如果 isCommit 为 false，则只清理回调列表而不调用它们。
 * （参见 FreeExprContext 的注释。）
 */
static void
ShutdownExprContext(ExprContext *econtext, bool isCommit)
{
	ExprContext_CB *ecxt_callback;
	MemoryContext oldcontext;

	/* 正常情况下无事可做的快速路径。 */
	if (econtext->ecxt_callbacks == NULL)
		return;

	/*
	 * 在 econtext 的每元组上下文中调用回调。这可以确保它们可能泄漏的任何
	 * 内存都会得到清理。
	 */
	oldcontext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	/*
	 * 按注册的逆序调用每个回调函数。
	 */
	while ((ecxt_callback = econtext->ecxt_callbacks) != NULL)
	{
		econtext->ecxt_callbacks = ecxt_callback->next;
		if (isCommit)
			ecxt_callback->function(ecxt_callback->arg);
		pfree(ecxt_callback);
	}

	MemoryContextSwitchTo(oldcontext);
}

/*
 * 		GetAttributeByName
 * 		GetAttributeByNum
 *
 * 		这些函数从给定的元组 Datum 中返回所请求属性的值。
 * 		接受元组作为参数的 C 函数预期使用这些函数。
 * 		例如：overpaid(EMP) 可能会调用 GetAttributeByNum()。
 * 		注意：它们实际上相当慢，因为每次调用都会执行一次 typcache 查找。
 */
Datum
GetAttributeByName(HeapTupleHeader tuple, const char *attname, bool *isNull)
{
	AttrNumber	attrno;
	Datum		result;
	Oid			tupType;
	int32		tupTypmod;
	TupleDesc	tupDesc;
	HeapTupleData tmptup;
	int			i;

	if (attname == NULL)
		elog(ERROR, "invalid attribute name");

	if (isNull == NULL)
		elog(ERROR, "a NULL isNull pointer was passed");

	if (tuple == NULL)
	{
		/* 有点不太合理，但为了兼容旧行为…… */
		*isNull = true;
		return (Datum) 0;
	}

	tupType = HeapTupleHeaderGetTypeId(tuple);
	tupTypmod = HeapTupleHeaderGetTypMod(tuple);
	tupDesc = lookup_rowtype_tupdesc(tupType, tupTypmod);

	attrno = InvalidAttrNumber;
	for (i = 0; i < tupDesc->natts; i++)
	{
		Form_pg_attribute att = TupleDescAttr(tupDesc, i);

		if (namestrcmp(&(att->attname), attname) == 0)
		{
			attrno = att->attnum;
			break;
		}
	}

	if (attrno == InvalidAttrNumber)
		elog(ERROR, "attribute \"%s\" does not exist", attname);

	/*
	 * heap_getattr 需要的是 HeapTuple 而不是裸 HeapTupleHeader。我们设置结构体
	 * 中的所有字段，以防用户试图检查系统列。
	 */
	tmptup.t_len = HeapTupleHeaderGetDatumLength(tuple);
	ItemPointerSetInvalid(&(tmptup.t_self));
	tmptup.t_tableOid = InvalidOid;
	tmptup.t_data = tuple;

	result = heap_getattr(&tmptup,
						  attrno,
						  tupDesc,
						  isNull);

	ReleaseTupleDesc(tupDesc);

	return result;
}

Datum
GetAttributeByNum(HeapTupleHeader tuple,
				  AttrNumber attrno,
				  bool *isNull)
{
	Datum		result;
	Oid			tupType;
	int32		tupTypmod;
	TupleDesc	tupDesc;
	HeapTupleData tmptup;

	if (!AttributeNumberIsValid(attrno))
		elog(ERROR, "invalid attribute number %d", attrno);

	if (isNull == NULL)
		elog(ERROR, "a NULL isNull pointer was passed");

	if (tuple == NULL)
	{
		/* 有点不太合理，但为了兼容旧行为…… */
		*isNull = true;
		return (Datum) 0;
	}

	tupType = HeapTupleHeaderGetTypeId(tuple);
	tupTypmod = HeapTupleHeaderGetTypMod(tuple);
	tupDesc = lookup_rowtype_tupdesc(tupType, tupTypmod);

	/*
	 * heap_getattr 需要的是 HeapTuple 而不是裸 HeapTupleHeader。我们设置结构体
	 * 中的所有字段，以防用户试图检查系统列。
	 */
	tmptup.t_len = HeapTupleHeaderGetDatumLength(tuple);
	ItemPointerSetInvalid(&(tmptup.t_self));
	tmptup.t_tableOid = InvalidOid;
	tmptup.t_data = tuple;

	result = heap_getattr(&tmptup,
						  attrno,
						  tupDesc,
						  isNull);

	ReleaseTupleDesc(tupDesc);

	return result;
}

/*
 * tlist 中的条目数（包括任何 resjunk 条目！）
 */
int
ExecTargetListLength(List *targetlist)
{
	/* 过去这里更复杂，但 fjoin 已经废弃 */
	return list_length(targetlist);
}

/*
 * tlist 中的条目数，不包括任何 resjunk 条目
 */
int
ExecCleanTargetListLength(List *targetlist)
{
	int			len = 0;
	ListCell   *tl;

	foreach(tl, targetlist)
	{
		TargetEntry *curTle = lfirst_node(TargetEntry, tl);

		if (!curTle->resjunk)
			len++;
	}
	return len;
}

/*
 * 返回 relInfo 中用于触发器 OLD 元组的元组槽。
 */
TupleTableSlot *
ExecGetTriggerOldSlot(EState *estate, ResultRelInfo *relInfo)
{
	if (relInfo->ri_TrigOldSlot == NULL)
	{
		Relation	rel = relInfo->ri_RelationDesc;
		MemoryContext oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

		relInfo->ri_TrigOldSlot =
			ExecInitExtraTupleSlot(estate,
								   RelationGetDescr(rel),
								   table_slot_callbacks(rel));

		MemoryContextSwitchTo(oldcontext);
	}

	return relInfo->ri_TrigOldSlot;
}

/*
 * 返回 relInfo 中用于触发器 NEW 元组的元组槽。
 */
TupleTableSlot *
ExecGetTriggerNewSlot(EState *estate, ResultRelInfo *relInfo)
{
	if (relInfo->ri_TrigNewSlot == NULL)
	{
		Relation	rel = relInfo->ri_RelationDesc;
		MemoryContext oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

		relInfo->ri_TrigNewSlot =
			ExecInitExtraTupleSlot(estate,
								   RelationGetDescr(rel),
								   table_slot_callbacks(rel));

		MemoryContextSwitchTo(oldcontext);
	}

	return relInfo->ri_TrigNewSlot;
}

/*
 * 返回 relInfo 中用于处理 returning 元组的元组槽。
 */
TupleTableSlot *
ExecGetReturningSlot(EState *estate, ResultRelInfo *relInfo)
{
	if (relInfo->ri_ReturningSlot == NULL)
	{
		Relation	rel = relInfo->ri_RelationDesc;
		MemoryContext oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

		relInfo->ri_ReturningSlot =
			ExecInitExtraTupleSlot(estate,
								   RelationGetDescr(rel),
								   table_slot_callbacks(rel));

		MemoryContextSwitchTo(oldcontext);
	}

	return relInfo->ri_ReturningSlot;
}

/*
 * 返回 relInfo 中用于处理 returning 元组的全 NULL 元组槽。
 *
 * 注意：此槽有意在每一列中都填充了 NULL，并且应被视为只读——调用者不得
 * 更新它。
 */
TupleTableSlot *
ExecGetAllNullSlot(EState *estate, ResultRelInfo *relInfo)
{
	if (relInfo->ri_AllNullSlot == NULL)
	{
		Relation	rel = relInfo->ri_RelationDesc;
		MemoryContext oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);
		TupleTableSlot *slot;

		slot = ExecInitExtraTupleSlot(estate,
									  RelationGetDescr(rel),
									  table_slot_callbacks(rel));
		ExecStoreAllNullTuple(slot);

		relInfo->ri_AllNullSlot = slot;

		MemoryContextSwitchTo(oldcontext);
	}

	return relInfo->ri_AllNullSlot;
}

/*
 * 返回将给定子结果关系的元组转换为查询主目标（"root"）关系行类型所需的映射。
 * 注意，NULL 结果是有效的，表示不需要转换。
 */
TupleConversionMap *
ExecGetChildToRootMap(ResultRelInfo *resultRelInfo)
{
	/* 如果我们尚未计算，则为此子关系计算映射。 */
	if (!resultRelInfo->ri_ChildToRootMapValid)
	{
		ResultRelInfo *rootRelInfo = resultRelInfo->ri_RootResultRelInfo;

		if (rootRelInfo)
			resultRelInfo->ri_ChildToRootMap =
				convert_tuples_by_name(RelationGetDescr(resultRelInfo->ri_RelationDesc),
									   RelationGetDescr(rootRelInfo->ri_RelationDesc));
		else					/* 这不是子结果关系 */
			resultRelInfo->ri_ChildToRootMap = NULL;

		resultRelInfo->ri_ChildToRootMapValid = true;
	}

	return resultRelInfo->ri_ChildToRootMap;
}

/*
 * 返回将给定根结果关系的元组转换为给定子关系行类型所需的映射。
 * 注意，NULL 结果是有效的，表示不需要转换。
 */
TupleConversionMap *
ExecGetRootToChildMap(ResultRelInfo *resultRelInfo, EState *estate)
{
	/* 不得对非子结果关系调用。 */
	Assert(resultRelInfo->ri_RootResultRelInfo);

	/* 如果我们尚未计算，则为此子关系计算映射。 */
	if (!resultRelInfo->ri_RootToChildMapValid)
	{
		ResultRelInfo *rootRelInfo = resultRelInfo->ri_RootResultRelInfo;
		TupleDesc	indesc = RelationGetDescr(rootRelInfo->ri_RelationDesc);
		TupleDesc	outdesc = RelationGetDescr(resultRelInfo->ri_RelationDesc);
		Relation	childrel = resultRelInfo->ri_RelationDesc;
		AttrMap    *attrMap;
		MemoryContext oldcontext;

		/*
		 * 当此子表不是分区（!relispartition）时，它可能包含根表中不存在的列，
		 * 我们通过将 missing_ok 设为 true 来请求忽略这些列。
		 */
		oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);
		attrMap = build_attrmap_by_name_if_req(indesc, outdesc,
											   !childrel->rd_rel->relispartition);
		if (attrMap)
			resultRelInfo->ri_RootToChildMap =
				convert_tuples_by_name_attrmap(indesc, outdesc, attrMap);
		MemoryContextSwitchTo(oldcontext);
		resultRelInfo->ri_RootToChildMapValid = true;
	}

	return resultRelInfo->ri_RootToChildMap;
}

/* 返回表示正在插入的列的位图 */
Bitmapset *
ExecGetInsertedCols(ResultRelInfo *relinfo, EState *estate)
{
	RTEPermissionInfo *perminfo = GetResultRTEPermissionInfo(relinfo, estate);

	if (perminfo == NULL)
		return NULL;

	/* 如有需要，将这些列映射为子关系的属性编号。 */
	if (relinfo->ri_RootResultRelInfo)
	{
		TupleConversionMap *map = ExecGetRootToChildMap(relinfo, estate);

		if (map)
			return execute_attr_map_cols(map->attrMap, perminfo->insertedCols);
	}

	return perminfo->insertedCols;
}

/* 返回表示正在更新的列的位图 */
Bitmapset *
ExecGetUpdatedCols(ResultRelInfo *relinfo, EState *estate)
{
	RTEPermissionInfo *perminfo = GetResultRTEPermissionInfo(relinfo, estate);

	if (perminfo == NULL)
		return NULL;

	/* 如有需要，将这些列映射为子关系的属性编号。 */
	if (relinfo->ri_RootResultRelInfo)
	{
		TupleConversionMap *map = ExecGetRootToChildMap(relinfo, estate);

		if (map)
			return execute_attr_map_cols(map->attrMap, perminfo->updatedCols);
	}

	return perminfo->updatedCols;
}

/* 返回表示正在更新的生成列的位图 */
Bitmapset *
ExecGetExtraUpdatedCols(ResultRelInfo *relinfo, EState *estate)
{
	/* 如果尚未计算该信息，则计算它 */
	if (!relinfo->ri_extraUpdatedCols_valid)
		ExecInitGenerated(relinfo, estate, CMD_UPDATE);
	return relinfo->ri_extraUpdatedCols;
}

/*
 * 返回正在更新的列（包括生成列）
 *
 * 该位图在每元组内存上下文中分配。如有需要，调用者应负责将其复制到具有
 * 适当生命周期的其他上下文中。
 */
Bitmapset *
ExecGetAllUpdatedCols(ResultRelInfo *relinfo, EState *estate)
{
	Bitmapset  *ret;
	MemoryContext oldcxt;

	oldcxt = MemoryContextSwitchTo(GetPerTupleMemoryContext(estate));

	ret = bms_union(ExecGetUpdatedCols(relinfo, estate),
					ExecGetExtraUpdatedCols(relinfo, estate));

	MemoryContextSwitchTo(oldcxt);

	return ret;
}

/*
 * GetResultRTEPermissionInfo
 * 		为 ExecGet*Cols() 例程查找 RTEPermissionInfo
 */
static RTEPermissionInfo *
GetResultRTEPermissionInfo(ResultRelInfo *relinfo, EState *estate)
{
	Index		rti;
	RangeTblEntry *rte;
	RTEPermissionInfo *perminfo = NULL;

	if (relinfo->ri_RootResultRelInfo)
	{
		/*
		 * 对于继承子结果关系（INSERT 的分区路由目标或子表 UPDATE 目标），
		 * 此函数返回根父表的 RTE 以获取 RTEPermissionInfo，因为只有根父表
		 * 才分配了 RTEPermissionInfo。
		 */
		rti = relinfo->ri_RootResultRelInfo->ri_RangeTableIndex;
	}
	else if (relinfo->ri_RangeTableIndex != 0)
	{
		/*
		 * 非子结果关系应当拥有自己的 RTEPermissionInfo。
		 */
		rti = relinfo->ri_RangeTableIndex;
	}
	else
	{
		/*
		 * 该关系既不在范围表中，也不是分区路由目标。此 ResultRelInfo 必定
		 * 仅用于触发触发器，且该关系未被插入数据。（参见 ExecGetTriggerResultRel。）
		 */
		rti = 0;
	}

	if (rti > 0)
	{
		rte = exec_rt_fetch(rti, estate);
		perminfo = getRTEPermissionInfo(estate->es_rteperminfos, rte);
	}

	return perminfo;
}

/*
 * ExecGetResultRelCheckAsUser
 * 		返回修改传入结果关系时所使用的身份用户
 *
 * 该用户通过查找该关系的 RTEPermissionInfo 来确定；如果是子表，则查找
 * 其根父表的 RTEPermissionInfo。
 */
Oid
ExecGetResultRelCheckAsUser(ResultRelInfo *relInfo, EState *estate)
{
	RTEPermissionInfo *perminfo = GetResultRTEPermissionInfo(relInfo, estate);

	/* XXX - 在这种情况下返回 GetUserId() 也许可以？ */
	if (perminfo == NULL)
		elog(ERROR, "no RTEPermissionInfo found for result relation with OID %u",
			 RelationGetRelid(relInfo->ri_RelationDesc));

	return perminfo->checkAsUser ? perminfo->checkAsUser : GetUserId();
}
