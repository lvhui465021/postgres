/*-------------------------------------------------------------------------
 *
 * nodeModifyTable.c
 * 	  用于处理 ModifyTable 节点的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeModifyTable.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecInitModifyTable - 初始化 ModifyTable 节点
 * 		ExecModifyTable		- 从节点检索下一个元组
 * 		ExecEndModifyTable	- 关闭 ModifyTable 节点
 * 		ExecReScanModifyTable - 重新扫描 ModifyTable 节点
 *
 * 	 说明
 * 		ModifyTable 节点从其 outerPlan 接收输入：对于 INSERT 情况，输入是
 * 		要插入的数据；对于 UPDATE 和 MERGE 情况，输入是已变更列的新值加上
 * 		行定位信息；对于 DELETE 情况，输入仅包含行定位信息。
 *
 * 		要修改的关系可以是普通表、外部表或视图。如果是视图，那么要么它具有
 * 		足够的 INSTEAD OF 触发器，要么此节点仅执行 MERGE ... DO NOTHING。
 * 		如果原始 MERGE 以不属于这两类的视图为目标，先前处理已将 ModifyTable
 * 		的结果关系指向该其他视图的底层关系。本节点确实会处理
 * 		ri_WithCheckOptions，其中可能包含来自那些其他可自动更新视图的表达式。
 *
 * 		MERGE 在源关系和目标表之间运行连接。如果存在任何
 * 		WHEN NOT MATCHED [BY TARGET] 子句，则该连接是外连接，可能会输出
 * 		没有匹配目标元组的元组。在这种情况下，任何未匹配的目标元组将具有
 * 		NULL 行定位信息，且只能运行 INSERT。而对于已匹配的目标元组，行定位
 * 		信息用于确定要 UPDATE 或 DELETE 的元组。当所有子句都是 WHEN MATCHED
 * 		或 WHEN NOT MATCHED BY SOURCE 时，连接生成的所有元组都将包含匹配的
 * 		目标元组，因此所有元组都包含行定位信息。
 *
 * 		如果查询指定了 RETURNING，那么 ModifyTable 在完成每一行插入、更新
 * 		或删除后会返回一个 RETURNING 元组，且必须再次调用它以继续操作。
 * 		如果没有 RETURNING，我们只需在节点内部循环直到所有工作完成，然后
 * 		返回 NULL。这避免了无用的调用/返回开销。
 */

#include "postgres.h"

#include "access/htup_details.h"
#include "access/tableam.h"
#include "access/tupconvert.h"
#include "access/xact.h"
#include "commands/trigger.h"
#include "executor/execPartition.h"
#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeModifyTable.h"
#include "foreign/fdwapi.h"
#include "miscadmin.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/optimizer.h"
#include "pgstat.h"
#include "rewrite/rewriteHandler.h"
#include "rewrite/rewriteManip.h"
#include "storage/lmgr.h"
#include "utils/builtins.h"
#include "utils/datum.h"
#include "utils/injection_point.h"
#include "utils/rel.h"
#include "utils/snapmgr.h"


typedef struct MTTargetRelLookup
{
	Oid			relationOid;	/* 哈希键，必须位于首位 */
	int			relationIndex;	/* 关系在 resultRelInfo[] 数组中的索引 */
} MTTargetRelLookup;

/*
 * ModifyTable 操作的上下文结构体，包含基本执行状态以及一些由
 * ExecUpdateAct() 和 ExecDeleteAct() 填充以向调用方报告操作结果的输出变量。
 */
typedef struct ModifyTableContext
{
	/* 操作状态 */
	ModifyTableState *mtstate;
	EPQState   *epqstate;
	EState	   *estate;

	/*
	 * 保存从 ModifyTable 子计划获取的元组的槽。用于访问不会存储到表中的
	 * "junk" 列。
	 */
	TupleTableSlot *planSlot;

	/*
	 * 关于对正在被更新或删除的元组所做的并发修改的信息
	 */
	TM_FailureData tmfd;

	/*
	 * 在执行带有引用 OLD 列的 RETURNING 子句的跨分区 UPDATE 时被删除的元组
	 * （已转换为根表的元组描述符）。
	 */
	TupleTableSlot *cpDeletedSlot;

	/*
	 * 在执行跨分区 UPDATE 时，由 INSERT 的 RETURNING 子句投影出的元组
	 */
	TupleTableSlot *cpUpdateReturningSlot;
} ModifyTableContext;

/*
 * 包含特定于 UPDATE 操作的输出数据的上下文结构体。
 */
typedef struct UpdateContext
{
	bool		crossPartUpdate;	/* 是否为跨分区更新？ */
	TU_UpdateIndexes updateIndexes; /* 需要哪些索引更新？ */

	/*
	 * 在对最新元组版本执行 EvalPlanQual 之前要获取的锁模式
	 */
	LockTupleMode lockmode;
} UpdateContext;


static void ExecBatchInsert(ModifyTableState *mtstate,
							ResultRelInfo *resultRelInfo,
							TupleTableSlot **slots,
							TupleTableSlot **planSlots,
							int numSlots,
							EState *estate,
							bool canSetTag);
static void ExecPendingInserts(EState *estate);
static void ExecCrossPartitionUpdateForeignKey(ModifyTableContext *context,
											   ResultRelInfo *sourcePartInfo,
											   ResultRelInfo *destPartInfo,
											   ItemPointer tupleid,
											   TupleTableSlot *oldslot,
											   TupleTableSlot *newslot);
static bool ExecOnConflictLockRow(ModifyTableContext *context,
								  TupleTableSlot *existing,
								  ItemPointer conflictTid,
								  Relation relation,
								  LockTupleMode lockmode,
								  bool isUpdate);
static bool ExecOnConflictUpdate(ModifyTableContext *context,
								 ResultRelInfo *resultRelInfo,
								 ItemPointer conflictTid,
								 TupleTableSlot *excludedSlot,
								 bool canSetTag,
								 TupleTableSlot **returning);
static bool ExecOnConflictSelect(ModifyTableContext *context,
								 ResultRelInfo *resultRelInfo,
								 ItemPointer conflictTid,
								 TupleTableSlot *excludedSlot,
								 bool canSetTag,
								 TupleTableSlot **returning);
static TupleTableSlot *ExecPrepareTupleRouting(ModifyTableState *mtstate,
											   EState *estate,
											   PartitionTupleRouting *proute,
											   ResultRelInfo *targetRelInfo,
											   TupleTableSlot *slot,
											   ResultRelInfo **partRelInfo);

static TupleTableSlot *ExecMerge(ModifyTableContext *context,
								 ResultRelInfo *resultRelInfo,
								 ItemPointer tupleid,
								 HeapTuple oldtuple,
								 bool canSetTag);
static void ExecInitMerge(ModifyTableState *mtstate, EState *estate);
static TupleTableSlot *ExecMergeMatched(ModifyTableContext *context,
										ResultRelInfo *resultRelInfo,
										ItemPointer tupleid,
										HeapTuple oldtuple,
										bool canSetTag,
										bool *matched);
static TupleTableSlot *ExecMergeNotMatched(ModifyTableContext *context,
										   ResultRelInfo *resultRelInfo,
										   bool canSetTag);


/*
 * 验证 INSERT 将要生成的元组是否匹配目标关系的行类型
 *
 * 我们这样做是为了防止陈旧的计划。如果计划失效机制工作正常，这里应当永远
 * 不会失败，但小心驶得万年船。请注意，该函数在我们已获取目标关系上的锁之后
 * 调用，因此行类型不可能在我们下方发生变化。
 *
 * 计划输出由其目标列表表示，因为这样更容易处理已删除列的情况。
 *
 * 以前我们也为 UPDATE 使用此函数，但现在等价检查在 ExecBuildUpdateProjection
 * 中完成。
 */
static void
ExecCheckPlanOutput(Relation resultRel, List *targetList)
{
	TupleDesc	resultDesc = RelationGetDescr(resultRel);
	int			attno = 0;
	ListCell   *lc;

	foreach(lc, targetList)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(lc);
		Form_pg_attribute attr;

		Assert(!tle->resjunk);	/* 调用方已移除了垃圾项 */

		if (attno >= resultDesc->natts)
			ereport(ERROR,
					(errcode(ERRCODE_DATATYPE_MISMATCH),
					 errmsg("table row type and query-specified row type do not match"),
					 errdetail("Query has too many columns.")));
		attr = TupleDescAttr(resultDesc, attno);
		attno++;

		/*
		 * 这里的特殊情况应与规划器的 expand_insert_targetlist 相匹配。
		 */
		if (attr->attisdropped)
		{
			/*
			 * 对于已删除的列，我们无法检查 atttypid（它很可能为 0）。无论如何，规划器
			 * 极有可能插入了一个 INT4 的 NULL。我们坚持要求它只是*某个* NULL 常量。
			 */
			if (!IsA(tle->expr, Const) ||
				!((Const *) tle->expr)->constisnull)
				ereport(ERROR,
						(errcode(ERRCODE_DATATYPE_MISMATCH),
						 errmsg("table row type and query-specified row type do not match"),
						 errdetail("Query provides a value for a dropped column at ordinal position %d.",
								   attno)));
		}
		else if (attr->attgenerated)
		{
			/*
			 * 对于生成列，规划器会插入一个该列基类型的 NULL（以避免可能在域的非空约束上
			 * 失败）。不过似乎没有必要坚持要求那个确切的类型，因为 NULL 值与类型无关。
			 * 同上，只需坚持要求是*某个* NULL 常量。
			 */
			if (!IsA(tle->expr, Const) ||
				!((Const *) tle->expr)->constisnull)
				ereport(ERROR,
						(errcode(ERRCODE_DATATYPE_MISMATCH),
						 errmsg("table row type and query-specified row type do not match"),
						 errdetail("Query provides a value for a generated column at ordinal position %d.",
								   attno)));
		}
		else
		{
			/* 正常情况：要求类型匹配 */
			if (exprType((Node *) tle->expr) != attr->atttypid)
				ereport(ERROR,
						(errcode(ERRCODE_DATATYPE_MISMATCH),
						 errmsg("table row type and query-specified row type do not match"),
						 errdetail("Table has type %s at ordinal position %d, but query expects %s.",
								   format_type_be(attr->atttypid),
								   attno,
								   format_type_be(exprType((Node *) tle->expr)))));
		}
	}
	if (attno != resultDesc->natts)
		ereport(ERROR,
				(errcode(ERRCODE_DATATYPE_MISMATCH),
				 errmsg("table row type and query-specified row type do not match"),
				 errdetail("Query has too few columns.")));
}

/*
 * ExecProcessReturning --- 对 RETURNING 列表求值
 *
 * context：ModifyTable 操作的上下文
 * resultRelInfo：当前结果关系
 * isDelete：如果操作/merge 动作是 DELETE，则为 true
 * oldSlot：保存被删除或被更新的旧元组的槽
 * newSlot：保存被插入或被更新的新元组的槽
 * planSlot：保存顶层子计划节点返回的元组的槽
 *
 * 注意：如果 oldSlot 和 newSlot 为 NULL，则 FDW 应已提供 econtext 的扫描元组，
 * 并且不需要其旧元组和新元组（如果 RETURNING 列表引用任何 OLD/NEW 值，
 * 则会禁用 FDW 直接修改）。
 *
 * 注意：对于 INSERT ... ON CONFLICT DO SELECT 的 SELECT 路径，oldSlot 和
 * newSlot 都是现有元组，因为它未被更改。
 *
 * 返回保存结果元组的槽
 */
static TupleTableSlot *
ExecProcessReturning(ModifyTableContext *context,
					 ResultRelInfo *resultRelInfo,
					 bool isDelete,
					 TupleTableSlot *oldSlot,
					 TupleTableSlot *newSlot,
					 TupleTableSlot *planSlot)
{
	EState	   *estate = context->estate;
	ProjectionInfo *projectReturning = resultRelInfo->ri_projectReturning;
	ExprContext *econtext = projectReturning->pi_exprContext;

	/* 使元组和任何所需的连接变量对 ExecProject 可用 */
	if (isDelete)
	{
		/* 默认返回旧元组 */
		if (oldSlot)
			econtext->ecxt_scantuple = oldSlot;
	}
	else
	{
		/* 默认返回新元组 */
		if (newSlot)
			econtext->ecxt_scantuple = newSlot;
	}
	econtext->ecxt_outertuple = planSlot;

	/* 如果需要，使旧/新元组对 ExecProject 可用 */
	if (oldSlot)
		econtext->ecxt_oldtuple = oldSlot;
	else if (projectReturning->pi_state.flags & EEO_FLAG_HAS_OLD)
		econtext->ecxt_oldtuple = ExecGetAllNullSlot(estate, resultRelInfo);
	else
		econtext->ecxt_oldtuple = NULL; /* 没有对 OLD 列的引用 */

	if (newSlot)
		econtext->ecxt_newtuple = newSlot;
	else if (projectReturning->pi_state.flags & EEO_FLAG_HAS_NEW)
		econtext->ecxt_newtuple = ExecGetAllNullSlot(estate, resultRelInfo);
	else
		econtext->ecxt_newtuple = NULL; /* 没有对 NEW 列的引用 */

	/*
	 * 告知 ExecProject OLD/NEW 行是否实际存在。求值 ReturningExpr 节点以及在
	 * ExecEvalSysVar() 和 ExecEvalWholeRowVar() 中都需要该信息。
	 */
	if (oldSlot == NULL)
		projectReturning->pi_state.flags |= EEO_FLAG_OLD_IS_NULL;
	else
		projectReturning->pi_state.flags &= ~EEO_FLAG_OLD_IS_NULL;

	if (newSlot == NULL)
		projectReturning->pi_state.flags |= EEO_FLAG_NEW_IS_NULL;
	else
		projectReturning->pi_state.flags &= ~EEO_FLAG_NEW_IS_NULL;

	/* 计算 RETURNING 表达式 */
	return ExecProject(projectReturning);
}

/*
 * ExecCheckTupleVisible -- 验证元组是否可见
 *
 * 根据对 MVCC 快照不可见的另一个元组而跳过插入（走推测性插入的替代路径），
 * 这与更高隔离级别的保证不一致。检查是否需要引发序列化失败，并在需要时引发。
 */
static void
ExecCheckTupleVisible(EState *estate,
					  Relation rel,
					  TupleTableSlot *slot)
{
	if (!IsolationUsesXactSnapshot())
		return;

	if (!table_tuple_satisfies_snapshot(rel, slot, estate->es_snapshot))
	{
		Datum		xminDatum;
		TransactionId xmin;
		bool		isnull;

		xminDatum = slot_getsysattr(slot, MinTransactionIdAttributeNumber, &isnull);
		Assert(!isnull);
		xmin = DatumGetTransactionId(xminDatum);

		/*
		 * 如果冲突针对的是我们自己事务插入的元组，即使它对我们的快照不可见，我们也不应
		 * 引发序列化失败。（例如，如果在单条命令中试图插入冲突的键，就会发生这种情况。）
		 */
		if (!TransactionIdIsCurrentTransactionId(xmin))
			ereport(ERROR,
					(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
					 errmsg("could not serialize access due to concurrent update")));
	}
}

/*
 * ExecCheckTIDVisible -- ExecCheckTupleVisible() 的便捷变体
 */
static void
ExecCheckTIDVisible(EState *estate,
					ResultRelInfo *relinfo,
					ItemPointer tid,
					TupleTableSlot *tempSlot)
{
	Relation	rel = relinfo->ri_RelationDesc;

	/* 冗余检查隔离级别 */
	if (!IsolationUsesXactSnapshot())
		return;

	if (!table_tuple_fetch_row_version(rel, tid, SnapshotAny, tempSlot))
		elog(ERROR, "failed to fetch conflicting tuple for ON CONFLICT");
	ExecCheckTupleVisible(estate, rel, tempSlot);
	ExecClearTuple(tempSlot);
}

/*
 * 为元组初始化生成列处理
 *
 * 这会根据 cmdtype 填充 resultRelInfo 的 ri_GeneratedExprsI/ri_NumGeneratedNeededI
 * 或 ri_GeneratedExprsU/ri_NumGeneratedNeededU 字段。这仅用于存储生成列。
 *
 * 如果 cmdType == CMD_UPDATE，还会填充 ri_extraUpdatedCols 字段。这同时用于
 * 存储生成列和虚拟生成列。
 *
 * 注意：通常，给定查询对每个结果关系只需要 ri_GeneratedExprsI 和
 * ri_GeneratedExprsU 之一；但 MERGE 可能同时需要两者，跨分区 UPDATE 也是如此，
 * 因为某个分区可能同时是 UPDATE 和 INSERT 动作的目标。
 */
void
ExecInitGenerated(ResultRelInfo *resultRelInfo,
				  EState *estate,
				  CmdType cmdtype)
{
	Relation	rel = resultRelInfo->ri_RelationDesc;
	TupleDesc	tupdesc = RelationGetDescr(rel);
	int			natts = tupdesc->natts;
	ExprState **ri_GeneratedExprs;
	int			ri_NumGeneratedNeeded;
	Bitmapset  *updatedCols;
	MemoryContext oldContext;

	/* 如果没有生成列，则无事可做 */
	if (!(tupdesc->constr && (tupdesc->constr->has_generated_stored || tupdesc->constr->has_generated_virtual)))
		return;

	/*
	 * 在 UPDATE 中，我们可以跳过计算任何不依赖任何 UPDATE 目标列的生成列。
	 * 但如果存在 BEFORE ROW UPDATE 触发器，我们不能跳过，因为触发器可能会更改
	 * 更多列。
	 */
	if (cmdtype == CMD_UPDATE &&
		!(rel->trigdesc && rel->trigdesc->trig_update_before_row))
		updatedCols = ExecGetUpdatedCols(resultRelInfo, estate);
	else
		updatedCols = NULL;

	/*
	 * 确保这些数据结构构建在每查询内存上下文中，以便它们在整个查询期间都存活。
	 */
	oldContext = MemoryContextSwitchTo(estate->es_query_cxt);

	ri_GeneratedExprs = (ExprState **) palloc0(natts * sizeof(ExprState *));
	ri_NumGeneratedNeeded = 0;

	for (int i = 0; i < natts; i++)
	{
		char		attgenerated = TupleDescAttr(tupdesc, i)->attgenerated;

		if (attgenerated)
		{
			Expr	   *expr;

			/* 获取 GENERATED AS 表达式树 */
			expr = (Expr *) build_column_default(rel, i + 1);
			if (expr == NULL)
				elog(ERROR, "no generation expression found for column number %d of table \"%s\"",
					 i + 1, RelationGetRelationName(rel));

			/*
			 * 如果这是目标更新列集已知的更新，查看是否可以跳过计算。
			 */
			if (updatedCols)
			{
				Bitmapset  *attrs_used = NULL;

				pull_varattnos((Node *) expr, 1, &attrs_used);

				if (!bms_overlap(updatedCols, attrs_used))
					continue;	/* 无需更新此列 */
			}

			/* 没那么走运，因此为执行准备该表达式 */
			if (attgenerated == ATTRIBUTE_GENERATED_STORED)
			{
				ri_GeneratedExprs[i] = ExecPrepareExpr(expr, estate);
				ri_NumGeneratedNeeded++;
			}

			/* 如果是 UPDATE，在 resultRelInfo->ri_extraUpdatedCols 中标记该列 */
			if (cmdtype == CMD_UPDATE)
				resultRelInfo->ri_extraUpdatedCols =
					bms_add_member(resultRelInfo->ri_extraUpdatedCols,
								   i + 1 - FirstLowInvalidHeapAttributeNumber);
		}
	}

	if (ri_NumGeneratedNeeded == 0)
	{
		/* 结果并不需要它 */
		pfree(ri_GeneratedExprs);
		ri_GeneratedExprs = NULL;
	}

	/* 保存到适当的字段集合中 */
	if (cmdtype == CMD_UPDATE)
	{
		/* 不要调用两次 */
		Assert(resultRelInfo->ri_GeneratedExprsU == NULL);

		resultRelInfo->ri_GeneratedExprsU = ri_GeneratedExprs;
		resultRelInfo->ri_NumGeneratedNeededU = ri_NumGeneratedNeeded;

		resultRelInfo->ri_extraUpdatedCols_valid = true;
	}
	else
	{
		/* 不要调用两次 */
		Assert(resultRelInfo->ri_GeneratedExprsI == NULL);

		resultRelInfo->ri_GeneratedExprsI = ri_GeneratedExprs;
		resultRelInfo->ri_NumGeneratedNeededI = ri_NumGeneratedNeeded;
	}

	MemoryContextSwitchTo(oldContext);
}

/*
 * 为元组计算存储生成列
 */
void
ExecComputeStoredGenerated(ResultRelInfo *resultRelInfo,
						   EState *estate, TupleTableSlot *slot,
						   CmdType cmdtype)
{
	Relation	rel = resultRelInfo->ri_RelationDesc;
	TupleDesc	tupdesc = RelationGetDescr(rel);
	int			natts = tupdesc->natts;
	ExprContext *econtext = GetPerTupleExprContext(estate);
	ExprState **ri_GeneratedExprs;
	MemoryContext oldContext;
	Datum	   *values;
	bool	   *nulls;

	/* 除非此条件为真，否则不应调用我们 */
	Assert(tupdesc->constr && tupdesc->constr->has_generated_stored);

	/*
	 * 如果尚未初始化表达式，则进行初始化，并检查是否因无需计算任何内容而可以
	 * 提前退出。
	 */
	if (cmdtype == CMD_UPDATE)
	{
		if (resultRelInfo->ri_GeneratedExprsU == NULL)
			ExecInitGenerated(resultRelInfo, estate, cmdtype);
		if (resultRelInfo->ri_NumGeneratedNeededU == 0)
			return;
		ri_GeneratedExprs = resultRelInfo->ri_GeneratedExprsU;
	}
	else
	{
		if (resultRelInfo->ri_GeneratedExprsI == NULL)
			ExecInitGenerated(resultRelInfo, estate, cmdtype);
		/* 鉴于先前的 Assert，不可能提前退出 */
		Assert(resultRelInfo->ri_NumGeneratedNeededI > 0);
		ri_GeneratedExprs = resultRelInfo->ri_GeneratedExprsI;
	}

	oldContext = MemoryContextSwitchTo(GetPerTupleMemoryContext(estate));

	values = palloc_array(Datum, natts);
	nulls = palloc_array(bool, natts);

	slot_getallattrs(slot);
	memcpy(nulls, slot->tts_isnull, sizeof(*nulls) * natts);

	for (int i = 0; i < natts; i++)
	{
		CompactAttribute *attr = TupleDescCompactAttr(tupdesc, i);

		if (ri_GeneratedExprs[i])
		{
			Datum		val;
			bool		isnull;

			Assert(TupleDescAttr(tupdesc, i)->attgenerated == ATTRIBUTE_GENERATED_STORED);

			econtext->ecxt_scantuple = slot;

			val = ExecEvalExpr(ri_GeneratedExprs[i], econtext, &isnull);

			/*
			 * 我们必须拷贝 val，因为我们无法保证按引用传递的 Datum 的内存位于何处。
			 */
			if (!isnull)
				val = datumCopy(val, attr->attbyval, attr->attlen);

			values[i] = val;
			nulls[i] = isnull;
		}
		else
		{
			if (!nulls[i])
				values[i] = datumCopy(slot->tts_values[i], attr->attbyval, attr->attlen);
		}
	}

	ExecClearTuple(slot);
	memcpy(slot->tts_values, values, sizeof(*values) * natts);
	memcpy(slot->tts_isnull, nulls, sizeof(*nulls) * natts);
	ExecStoreVirtualTuple(slot);
	ExecMaterializeSlot(slot);

	MemoryContextSwitchTo(oldContext);
}

/*
 * ExecInitInsertProjection
 * 		对 INSERT 元组的投影数据执行一次性初始化。
 *
 * INSERT 查询可能需要一个投影来过滤掉 tlist 中的垃圾属性。
 *
 * 这也是验证 INSERT 输出是否匹配目标表的方便位置。
 */
static void
ExecInitInsertProjection(ModifyTableState *mtstate,
						 ResultRelInfo *resultRelInfo)
{
	ModifyTable *node = (ModifyTable *) mtstate->ps.plan;
	Plan	   *subplan = outerPlan(node);
	EState	   *estate = mtstate->ps.state;
	List	   *insertTargetList = NIL;
	bool		need_projection = false;
	ListCell   *l;

	/* 提取子计划结果 tlist 中的非垃圾列。 */
	foreach(l, subplan->targetlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);

		if (!tle->resjunk)
			insertTargetList = lappend(insertTargetList, tle);
		else
			need_projection = true;
	}

	/*
	 * 移除垃圾项后的列表必须生成适合结果关系的元组。
	 */
	ExecCheckPlanOutput(resultRelInfo->ri_RelationDesc, insertTargetList);

	/* 我们需要一个与表格式匹配的槽。 */
	resultRelInfo->ri_newTupleSlot =
		table_slot_create(resultRelInfo->ri_RelationDesc,
						  &estate->es_tupleTable);

	/* 如果需要，构建 ProjectionInfo（很可能不需要）。 */
	if (need_projection)
	{
		TupleDesc	relDesc = RelationGetDescr(resultRelInfo->ri_RelationDesc);

		/* 需要一个表达式上下文来执行投影 */
		if (mtstate->ps.ps_ExprContext == NULL)
			ExecAssignExprContext(estate, &mtstate->ps);

		resultRelInfo->ri_projectNew =
			ExecBuildProjectionInfo(insertTargetList,
									mtstate->ps.ps_ExprContext,
									resultRelInfo->ri_newTupleSlot,
									&mtstate->ps,
									relDesc);
	}

	resultRelInfo->ri_projectNewInfoValid = true;
}

/*
 * ExecInitUpdateProjection
 * 		对 UPDATE 元组的投影数据执行一次性初始化。
 *
 * UPDATE 总是需要投影，因为：(1) 总是有一些垃圾属性；(2) 我们可能需要将
 * 旧元组中未更新列的值合并到最终元组中。在 UPDATE 中，来自子计划的元组仅包含
 * 已变更列的新值，加上垃圾属性中的行标识信息。
 *
 * 对于任何给定的结果关系，这是"一次性"的，但在继承 UPDATE 的过程中我们可能
 * 会接触不止一个结果关系，且由于列顺序可能存在差异，每个结果关系都需要自己的
 * 投影。
 *
 * 这也是验证 UPDATE 输出是否匹配目标表的方便位置（ExecBuildUpdateProjection
 * 会执行此检查）。
 */
static void
ExecInitUpdateProjection(ModifyTableState *mtstate,
						 ResultRelInfo *resultRelInfo)
{
	ModifyTable *node = (ModifyTable *) mtstate->ps.plan;
	Plan	   *subplan = outerPlan(node);
	EState	   *estate = mtstate->ps.state;
	TupleDesc	relDesc = RelationGetDescr(resultRelInfo->ri_RelationDesc);
	int			whichrel;
	List	   *updateColnos;

	/*
	 * 通常 mt_lastResultIndex 匹配目标关系。如果不巧不匹配，我们可以通过整数除法
	 * 用笨办法算出索引。
	 */
	whichrel = mtstate->mt_lastResultIndex;
	if (resultRelInfo != mtstate->resultRelInfo + whichrel)
	{
		whichrel = resultRelInfo - mtstate->resultRelInfo;
		Assert(whichrel >= 0 && whichrel < mtstate->mt_nrels);
	}

	updateColnos = (List *) list_nth(mtstate->mt_updateColnosLists, whichrel);

	/*
	 * 对于 UPDATE，我们使用旧元组来补齐子计划生成的元组中缺失的值以得到新元组。
	 * 我们需要两个槽，都匹配表的期望格式。
	 */
	resultRelInfo->ri_oldTupleSlot =
		table_slot_create(resultRelInfo->ri_RelationDesc,
						  &estate->es_tupleTable);
	resultRelInfo->ri_newTupleSlot =
		table_slot_create(resultRelInfo->ri_RelationDesc,
						  &estate->es_tupleTable);

	/* 需要一个表达式上下文来执行投影 */
	if (mtstate->ps.ps_ExprContext == NULL)
		ExecAssignExprContext(estate, &mtstate->ps);

	resultRelInfo->ri_projectNew =
		ExecBuildUpdateProjection(subplan->targetlist,
								  false,	/* 子计划已完成求值 */
								  updateColnos,
								  relDesc,
								  mtstate->ps.ps_ExprContext,
								  resultRelInfo->ri_newTupleSlot,
								  &mtstate->ps);

	resultRelInfo->ri_projectNewInfoValid = true;
}

/*
 * ExecGetInsertNewTuple
 * 		这通过移除计划输出元组的任何垃圾列以及（如有必要）将元组强制转换为
 * 		正确的元组格式，准备一个可插入到给定结果关系的"新"元组。
 */
static TupleTableSlot *
ExecGetInsertNewTuple(ResultRelInfo *relinfo,
					  TupleTableSlot *planSlot)
{
	ProjectionInfo *newProj = relinfo->ri_projectNew;
	ExprContext *econtext;

	/*
	 * 如果无需执行投影，只需确保该槽的类型对目标关系正确即可。如果 planSlot 的
	 * 类型正确，我们可以原样使用它，否则将数据拷贝到 ri_newTupleSlot 中。
	 */
	if (newProj == NULL)
	{
		if (relinfo->ri_newTupleSlot->tts_ops != planSlot->tts_ops)
		{
			ExecCopySlot(relinfo->ri_newTupleSlot, planSlot);
			return relinfo->ri_newTupleSlot;
		}
		else
			return planSlot;
	}

	/*
	 * 否则执行投影；由于投影输出槽是 ri_newTupleSlot，这也会解决任何槽类型问题。
	 *
	 * 注意：目前这是一段死代码，因为 INSERT 情况不会接收任何垃圾列，因此永远不
	 * 需要执行投影。
	 */
	econtext = newProj->pi_exprContext;
	econtext->ecxt_outertuple = planSlot;
	return ExecProject(newProj);
}

/*
 * ExecGetUpdateNewTuple
 * 		这通过将 UPDATE 子计划的输出元组（其中包含已变更列的值）与取自旧元组的
 * 		未变更列相结合，准备一个"新"元组。
 *
 * 子计划元组可能还包含垃圾列，这些列会被忽略。请注意，投影还确保我们得到一个
 * 类型正确的槽。
 */
TupleTableSlot *
ExecGetUpdateNewTuple(ResultRelInfo *relinfo,
					  TupleTableSlot *planSlot,
					  TupleTableSlot *oldSlot)
{
	ProjectionInfo *newProj = relinfo->ri_projectNew;
	ExprContext *econtext;

	/* 使用几个额外的 Assert 以防范外部调用方 */
	Assert(relinfo->ri_projectNewInfoValid);
	Assert(planSlot != NULL && !TTS_EMPTY(planSlot));
	Assert(oldSlot != NULL && !TTS_EMPTY(oldSlot));

	econtext = newProj->pi_exprContext;
	econtext->ecxt_outertuple = planSlot;
	econtext->ecxt_scantuple = oldSlot;
	return ExecProject(newProj);
}

/* ----------------------------------------------------------------
 * 		ExecInsert
 *
 * 		对于 INSERT，我们必须将元组插入到目标关系（或其分区）中，并将相应的
 * 		元组插入到索引关系中。
 *
 * 		slot 包含要存储的新元组值。
 *
 * 		如果有 RETURNING 结果则返回它，否则返回 NULL。
 * 		*inserted_tuple 是实际插入的元组；
 * 		*insert_destrel 是其被插入的关系。
 * 		这些仅在成功时设置。
 *
 * 		这可能会改变 mtstate->mt_transition_capture 中当前活动的元组转换映射，
 * 		因此调用方必须注意保存先前的值，以免丢失对其的跟踪。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecInsert(ModifyTableContext *context,
		   ResultRelInfo *resultRelInfo,
		   TupleTableSlot *slot,
		   bool canSetTag,
		   TupleTableSlot **inserted_tuple,
		   ResultRelInfo **insert_destrel)
{
	ModifyTableState *mtstate = context->mtstate;
	EState	   *estate = context->estate;
	Relation	resultRelationDesc;
	List	   *recheckIndexes = NIL;
	TupleTableSlot *planSlot = context->planSlot;
	TupleTableSlot *result = NULL;
	TransitionCaptureState *ar_insert_trig_tcs;
	ModifyTable *node = (ModifyTable *) mtstate->ps.plan;
	OnConflictAction onconflict = node->onConflictAction;
	PartitionTupleRouting *proute = mtstate->mt_partition_tuple_routing;
	MemoryContext oldContext;

	/*
	 * 如果输入结果关系是分区表，找到要插入该元组的叶分区。
	 */
	if (proute)
	{
		ResultRelInfo *partRelInfo;

		slot = ExecPrepareTupleRouting(mtstate, estate, proute,
									   resultRelInfo, slot,
									   &partRelInfo);
		resultRelInfo = partRelInfo;
	}

	ExecMaterializeSlot(slot);

	resultRelationDesc = resultRelInfo->ri_RelationDesc;

	/*
	 * 如果尚未打开表的索引，则打开它们，以便为插入的元组添加新的索引项。
	 */
	if (resultRelationDesc->rd_rel->relhasindex &&
		resultRelInfo->ri_IndexRelationDescs == NULL)
		ExecOpenIndices(resultRelInfo, onconflict != ONCONFLICT_NONE);

	/*
	 * BEFORE ROW INSERT 触发器。
	 *
	 * 注意：对于 INSERT ... ON CONFLICT 语句中的每次尝试插入，我们都会触发
	 * BEFORE ROW 触发器。我们无法在触发这些触发器之前检查约束冲突，因为它们
	 * 可能会更改要插入的值。此外，它们可能会运行任意具有副作用的用户定义代码，
	 * 这些副作用无法仅通过不插入元组来取消。
	 */
	if (resultRelInfo->ri_TrigDesc &&
		resultRelInfo->ri_TrigDesc->trig_insert_before_row)
	{
		/* 刷入所有待处理的插入，以便行对触发器可见 */
		if (estate->es_insert_pending_result_relations != NIL)
			ExecPendingInserts(estate);

		if (!ExecBRInsertTriggers(estate, resultRelInfo, slot))
			return NULL;		/* "什么也不做" */
	}

	/* INSTEAD OF ROW INSERT 触发器 */
	if (resultRelInfo->ri_TrigDesc &&
		resultRelInfo->ri_TrigDesc->trig_insert_instead_row)
	{
		if (!ExecIRInsertTriggers(estate, resultRelInfo, slot))
			return NULL;		/* "什么也不做" */
	}
	else if (resultRelInfo->ri_FdwRoutine)
	{
		/*
		 * GENERATED 表达式可能会引用 tableoid 列，因此在求值之前（重新）初始化
		 * tts_tableOid。
		 */
		slot->tts_tableOid = RelationGetRelid(resultRelInfo->ri_RelationDesc);

		/*
		 * 计算存储生成列
		 */
		if (resultRelationDesc->rd_att->constr &&
			resultRelationDesc->rd_att->constr->has_generated_stored)
			ExecComputeStoredGenerated(resultRelInfo, estate, slot,
									   CMD_INSERT);

		/*
		 * 如果 FDW 支持批处理且请求了批处理，则累积行并批量插入。否则使用逐行插入。
		 */
		if (resultRelInfo->ri_BatchSize > 1)
		{
			bool		flushed = false;

			/*
			 * 当达到期望的批大小时，执行插入。
			 */
			if (resultRelInfo->ri_NumSlots == resultRelInfo->ri_BatchSize)
			{
				ExecBatchInsert(mtstate, resultRelInfo,
								resultRelInfo->ri_Slots,
								resultRelInfo->ri_PlanSlots,
								resultRelInfo->ri_NumSlots,
								estate, canSetTag);
				flushed = true;
			}

			oldContext = MemoryContextSwitchTo(estate->es_query_cxt);

			if (resultRelInfo->ri_Slots == NULL)
			{
				resultRelInfo->ri_Slots = palloc_array(TupleTableSlot *, resultRelInfo->ri_BatchSize);
				resultRelInfo->ri_PlanSlots = palloc_array(TupleTableSlot *, resultRelInfo->ri_BatchSize);
			}

			/*
			 * 初始化批处理槽。我们不知道将需要多少槽，因此在批增长时按需初始化它们，
			 * 并在批次之间保留它们。为了缓解资源拥有者处理具有大量引用的对象时的低效
			 * 问题（例如许多槽都引用同一个元组描述符），我们为每个槽拷贝相应的元组
			 * 描述符。
			 */
			if (resultRelInfo->ri_NumSlots >= resultRelInfo->ri_NumSlotsInitialized)
			{
				TupleDesc	tdesc = CreateTupleDescCopy(slot->tts_tupleDescriptor);
				TupleDesc	plan_tdesc =
					CreateTupleDescCopy(planSlot->tts_tupleDescriptor);

				resultRelInfo->ri_Slots[resultRelInfo->ri_NumSlots] =
					MakeSingleTupleTableSlot(tdesc, slot->tts_ops);

				resultRelInfo->ri_PlanSlots[resultRelInfo->ri_NumSlots] =
					MakeSingleTupleTableSlot(plan_tdesc, planSlot->tts_ops);

				/* 记住我们初始化了多少批处理槽 */
				resultRelInfo->ri_NumSlotsInitialized++;
			}

			ExecCopySlot(resultRelInfo->ri_Slots[resultRelInfo->ri_NumSlots],
						 slot);

			ExecCopySlot(resultRelInfo->ri_PlanSlots[resultRelInfo->ri_NumSlots],
						 planSlot);

			/*
			 * 如果这些是存储在缓冲区中的首批元组，则将目标关系和 mtstate 分别添加到
			 * es_insert_pending_result_relations 和 es_insert_pending_modifytables
			 * 列表中，除非上面已经执行了刷新操作（在这种情况下它们已经被添加到列表中，
			 * 因此无需这样做）。
			 */
			if (resultRelInfo->ri_NumSlots == 0 && !flushed)
			{
				Assert(!list_member_ptr(estate->es_insert_pending_result_relations,
										resultRelInfo));
				estate->es_insert_pending_result_relations =
					lappend(estate->es_insert_pending_result_relations,
							resultRelInfo);
				estate->es_insert_pending_modifytables =
					lappend(estate->es_insert_pending_modifytables, mtstate);
			}
			Assert(list_member_ptr(estate->es_insert_pending_result_relations,
								   resultRelInfo));

			resultRelInfo->ri_NumSlots++;

			MemoryContextSwitchTo(oldContext);

			return NULL;
		}

		/*
		 * 插入外部表：交由 FDW 处理
		 */
		slot = resultRelInfo->ri_FdwRoutine->ExecForeignInsert(estate,
															   resultRelInfo,
															   slot,
															   planSlot);

		if (slot == NULL)		/* "什么也不做" */
			return NULL;

		/*
		 * AFTER ROW 触发器或 RETURNING 表达式可能会引用 tableoid 列，因此在求值之前
		 * （重新）初始化 tts_tableOid。（这涵盖了 FDW 替换了槽的情况。）
		 */
		slot->tts_tableOid = RelationGetRelid(resultRelInfo->ri_RelationDesc);
	}
	else
	{
		WCOKind		wco_kind;

		/*
		 * 约束和 GENERATED 表达式可能会引用 tableoid 列，因此在求值之前（重新）
		 * 初始化 tts_tableOid。
		 */
		slot->tts_tableOid = RelationGetRelid(resultRelationDesc);

		/*
		 * 计算存储生成列
		 */
		if (resultRelationDesc->rd_att->constr &&
			resultRelationDesc->rd_att->constr->has_generated_stored)
			ExecComputeStoredGenerated(resultRelInfo, estate, slot,
									   CMD_INSERT);

		/*
		 * 检查任何 RLS WITH CHECK 策略。
		 *
		 * 通常我们应当检查 INSERT 策略。但如果此次插入是分区键更新将元组移动到
		 * 新分区的结果，我们应改为检查 UPDATE 策略，因为我们正在执行定义在目标表
		 * 上的策略，而不是定义在子分区上的策略。
		 *
		 * 如果正在运行 MERGE，我们参照正在执行的动作来判断是在对分区表执行
		 * INSERT 还是 UPDATE。
		 */
		if (mtstate->operation == CMD_UPDATE)
			wco_kind = WCO_RLS_UPDATE_CHECK;
		else if (mtstate->operation == CMD_MERGE)
			wco_kind = (mtstate->mt_merge_action->mas_action->commandType == CMD_UPDATE) ?
				WCO_RLS_UPDATE_CHECK : WCO_RLS_INSERT_CHECK;
		else
			wco_kind = WCO_RLS_INSERT_CHECK;

		/*
		 * ExecWithCheckOptions() 会跳过任何不属于我们当前要查找类型的 WCO。
		 */
		if (resultRelInfo->ri_WithCheckOptions != NIL)
			ExecWithCheckOptions(wco_kind, resultRelInfo, slot, estate);

		/*
		 * 检查元组的约束。
		 */
		if (resultRelationDesc->rd_att->constr)
			ExecConstraints(resultRelInfo, slot, estate);

		/*
		 * 如果有分区约束，也检查该元组是否满足分区约束；不过如果我们是通过元组路由
		 * 来到这里的，且分区上未定义 BR（BEFORE ROW）触发器，则无需检查。
		 */
		if (resultRelationDesc->rd_rel->relispartition &&
			(resultRelInfo->ri_RootResultRelInfo == NULL ||
			 (resultRelInfo->ri_TrigDesc &&
			  resultRelInfo->ri_TrigDesc->trig_insert_before_row)))
			ExecPartitionCheck(resultRelInfo, slot, estate, true);

		if (onconflict != ONCONFLICT_NONE && resultRelInfo->ri_NumIndices > 0)
		{
			/* 执行推测性插入。 */
			uint32		specToken;
			ItemPointerData conflictTid;
			ItemPointerData invalidItemPtr;
			bool		specConflict;
			List	   *arbiterIndexes;

			ItemPointerSetInvalid(&invalidItemPtr);
			arbiterIndexes = resultRelInfo->ri_onConflictArbiterIndexes;

			/*
			 * 先对冲突做一次非决定性的预检查。
			 *
			 * 此时我们尚未持有任何锁，因此这不能保证随后的插入不会发生冲突。但是如果你
			 * 运行了大量确实发生冲突的 INSERT ON CONFLICT 语句，它可以避免留下大量
			 * 被取消的推测性插入。
			 *
			 * 如果我们在下面发现冲突（无论是在预检查期间，还是在推测性插入元组后重新
			 * 检查期间），都会循环回到这里。最好允许中断，以防某个缺陷使其变成死循环。
			 */
	vlock:
			CHECK_FOR_INTERRUPTS();
			specConflict = false;
			if (!ExecCheckIndexConstraints(resultRelInfo, slot, estate,
										   &conflictTid, &invalidItemPtr,
										   arbiterIndexes))
			{
				/* 发现已提交的冲突元组 */
				if (onconflict == ONCONFLICT_UPDATE)
				{
					/*
					 * 对于 ON CONFLICT DO UPDATE，执行 UPDATE 部分。如果因另一个并发的
					 * UPDATE/DELETE 修改了冲突元组而导致 UPDATE 失败，则做好重试准备。
					 */
					TupleTableSlot *returning = NULL;

					if (ExecOnConflictUpdate(context, resultRelInfo,
											 &conflictTid, slot, canSetTag,
											 &returning))
					{
						InstrCountTuples2(&mtstate->ps, 1);
						return returning;
					}
					else
						goto vlock;
				}
				else if (onconflict == ONCONFLICT_SELECT)
				{
					/*
					 * 对于 ON CONFLICT DO SELECT，可选地锁定冲突元组，获取它并对其投影
					 * RETURNING。如果因并发的 UPDATE/DELETE 修改了冲突元组而导致锁定失败，
					 * 则做好重试准备。
					 */
					TupleTableSlot *returning = NULL;

					if (ExecOnConflictSelect(context, resultRelInfo,
											 &conflictTid, slot, canSetTag,
											 &returning))
					{
						InstrCountTuples2(&mtstate->ps, 1);
						return returning;
					}
					else
						goto vlock;
				}
				else
				{
					/*
					 * 对于 ON CONFLICT DO NOTHING，什么也不做。不过，在更高的隔离级别下，
					 * 要验证该元组对执行器的 MVCC 快照可见。
					 *
					 * 使用 ExecGetReturningSlot() 来存储用于重新检查的元组不太美观，但我们
					 * 不能简单地使用输入槽，因为它的类型可能不兼容。鉴于在 DO NOTHING 情况下
					 * 对 ExecGetReturningSlot() 没有冲突使用...
					 */
					Assert(onconflict == ONCONFLICT_NOTHING);
					ExecCheckTIDVisible(estate, resultRelInfo, &conflictTid,
										ExecGetReturningSlot(estate, resultRelInfo));
					InstrCountTuples2(&mtstate->ps, 1);
					return NULL;
				}
			}

			/*
			 * 在正式开始插入之前，获取我们的"推测性插入锁"。其他进程可以用它来等待我们
			 * 决定是否继续执行插入，而不必等待整个事务完成。
			 */
			INJECTION_POINT("exec-insert-before-insert-speculative", NULL);
			specToken = SpeculativeInsertionLockAcquire(GetCurrentTransactionId());

			/* 携带推测性令牌插入元组 */
			table_tuple_insert_speculative(resultRelationDesc, slot,
										   estate->es_output_cid,
										   0,
										   NULL,
										   specToken);

			/* 为元组插入索引项 */
			recheckIndexes = ExecInsertIndexTuples(resultRelInfo,
												   estate, EIIT_NO_DUPE_ERROR,
												   slot, arbiterIndexes,
												   &specConflict);

			/* 相应地调整元组状态 */
			table_tuple_complete_speculative(resultRelationDesc, slot,
											 specToken, !specConflict);

			/*
			 * 唤醒所有等待我们决策的进程。它们会重新检查该元组，看到它不再是推测性的，
			 * 然后像对待一直以来的常规插入元组一样等待我们的 XID。或者如果我们终止了
			 * 该元组，它们会看到它已死，并像该元组从未存在过一样继续。
			 */
			SpeculativeInsertionLockRelease(GetCurrentTransactionId());

			/*
			 * 如果发生冲突，从头开始。我们将再次执行预检查，这次它会找到冲突元组
			 * （除非它在我们到达那里之前中止）。
			 */
			if (specConflict)
			{
				list_free(recheckIndexes);
				goto vlock;
			}

			/* 由于没有插入冲突，我们完成了 */
		}
		else
		{
			/* 正常插入元组 */
			table_tuple_insert(resultRelationDesc, slot,
							   estate->es_output_cid,
							   0, NULL);

			/* 为元组插入索引项 */
			if (resultRelInfo->ri_NumIndices > 0)
				recheckIndexes = ExecInsertIndexTuples(resultRelInfo, estate,
													   0, slot, NIL,
													   NULL);
		}
	}

	if (canSetTag)
		(estate->es_processed)++;

	/*
	 * 如果此次插入是分区键更新将元组移动到新分区的结果，则在存在过渡
	 * NEW TABLE 时将此行放入其中。我们需要对 DELETE 和 INSERT 分别执行此操作，
	 * 因为它们发生在不同的表上。
	 */
	ar_insert_trig_tcs = mtstate->mt_transition_capture;
	if (mtstate->operation == CMD_UPDATE && mtstate->mt_transition_capture
		&& mtstate->mt_transition_capture->tcs_update_new_table)
	{
		ExecARUpdateTriggers(estate, resultRelInfo,
							 NULL, NULL,
							 NULL,
							 NULL,
							 slot,
							 NULL,
							 mtstate->mt_transition_capture,
							 false);

		/*
		 * 我们已捕获了 NEW TABLE 行，因此确保下面触发的任何 AR INSERT 触发器
		 * 不会再次捕获它。
		 */
		ar_insert_trig_tcs = NULL;
	}

	/* AFTER ROW INSERT 触发器 */
	ExecARInsertTriggers(estate, resultRelInfo, slot, recheckIndexes,
						 ar_insert_trig_tcs);

	list_free(recheckIndexes);

	/*
	 * 检查来自父视图的任何 WITH CHECK OPTION 约束。根据 SQL 规范，我们必须
	 * 在测试完所有约束和唯一性冲突之后执行此操作，因此我们在将记录实际插入堆和
	 * 所有索引之后才进行检查。
	 *
	 * 如果发现违规，ExecWithCheckOptions 会调用 elog(ERROR)，因此如果元组
	 * 违反了 WITH CHECK OPTION，它永远不会被看到。
	 *
	 * ExecWithCheckOptions() 会跳过任何不属于我们当前要查找类型的 WCO。
	 */
	if (resultRelInfo->ri_WithCheckOptions != NIL)
		ExecWithCheckOptions(WCO_VIEW_CHECK, resultRelInfo, slot, estate);

	/* 如果存在 RETURNING，则处理之 */
	if (resultRelInfo->ri_projectReturning)
	{
		TupleTableSlot *oldSlot = NULL;

		/*
		 * 如果这是跨分区 UPDATE 的一部分，且 RETURNING 列表引用了任何 OLD 列，
		 * ExecDelete() 会保存从原始分区删除的元组，我们必须在这里用它来计算 OLD 列
		 * 的值。否则，所有 OLD 列值都将为 NULL。
		 */
		if (context->cpDeletedSlot)
		{
			TupleConversionMap *tupconv_map;

			/*
			 * 如果需要，将 OLD 元组转换为新分区的格式/槽。请注意 ExecDelete() 已经
			 * 将其转换为根分区的格式/槽。
			 */
			oldSlot = context->cpDeletedSlot;
			tupconv_map = ExecGetRootToChildMap(resultRelInfo, estate);
			if (tupconv_map != NULL)
			{
				oldSlot = execute_attr_map_slot(tupconv_map->attrMap,
												oldSlot,
												ExecGetReturningSlot(estate,
																	 resultRelInfo));

				oldSlot->tts_tableOid = context->cpDeletedSlot->tts_tableOid;
				ItemPointerCopy(&context->cpDeletedSlot->tts_tid, &oldSlot->tts_tid);
			}
		}

		result = ExecProcessReturning(context, resultRelInfo, false,
									  oldSlot, slot, planSlot);

		/*
		 * 对于跨分区 UPDATE，释放旧元组，先确保结果槽拥有任何按引用传递值的本地拷贝。
		 */
		if (context->cpDeletedSlot)
		{
			ExecMaterializeSlot(result);
			ExecClearTuple(oldSlot);
			if (context->cpDeletedSlot != oldSlot)
				ExecClearTuple(context->cpDeletedSlot);
			context->cpDeletedSlot = NULL;
		}
	}

	if (inserted_tuple)
		*inserted_tuple = slot;
	if (insert_destrel)
		*insert_destrel = resultRelInfo;

	return result;
}

/* ----------------------------------------------------------------
 * 		ExecBatchInsert
 *
 * 		以高效方式插入多个元组。
 * 		目前，这用于处理不带 RETURNING 子句的外部表插入。
 * ----------------------------------------------------------------
 */
static void
ExecBatchInsert(ModifyTableState *mtstate,
				ResultRelInfo *resultRelInfo,
				TupleTableSlot **slots,
				TupleTableSlot **planSlots,
				int numSlots,
				EState *estate,
				bool canSetTag)
{
	int			i;
	int			numInserted = numSlots;
	TupleTableSlot *slot = NULL;
	TupleTableSlot **rslots;

	/*
	 * 插入外部表：交由 FDW 处理
	 */
	rslots = resultRelInfo->ri_FdwRoutine->ExecForeignBatchInsert(estate,
																  resultRelInfo,
																  slots,
																  planSlots,
																  &numInserted);

	for (i = 0; i < numInserted; i++)
	{
		slot = rslots[i];

		/*
		 * AFTER ROW 触发器可能会引用 tableoid 列，因此在求值之前（重新）初始化
		 * tts_tableOid。
		 */
		slot->tts_tableOid = RelationGetRelid(resultRelInfo->ri_RelationDesc);

		/* AFTER ROW INSERT 触发器 */
		ExecARInsertTriggers(estate, resultRelInfo, slot, NIL,
							 mtstate->mt_transition_capture);

		/*
		 * 检查来自父视图的任何 WITH CHECK OPTION 约束。参见 ExecInsert 中的注释。
		 */
		if (resultRelInfo->ri_WithCheckOptions != NIL)
			ExecWithCheckOptions(WCO_VIEW_CHECK, resultRelInfo, slot, estate);
	}

	if (canSetTag && numInserted > 0)
		estate->es_processed += numInserted;

	/* 清理所有槽，为下一批做好准备 */
	for (i = 0; i < numSlots; i++)
	{
		ExecClearTuple(slots[i]);
		ExecClearTuple(planSlots[i]);
	}
	resultRelInfo->ri_NumSlots = 0;
}

/*
 * ExecPendingInserts -- 将所有待处理的插入刷入外部表
 */
static void
ExecPendingInserts(EState *estate)
{
	ListCell   *l1,
			   *l2;

	forboth(l1, estate->es_insert_pending_result_relations,
			l2, estate->es_insert_pending_modifytables)
	{
		ResultRelInfo *resultRelInfo = (ResultRelInfo *) lfirst(l1);
		ModifyTableState *mtstate = (ModifyTableState *) lfirst(l2);

		Assert(mtstate);
		ExecBatchInsert(mtstate, resultRelInfo,
						resultRelInfo->ri_Slots,
						resultRelInfo->ri_PlanSlots,
						resultRelInfo->ri_NumSlots,
						estate, mtstate->canSetTag);
	}

	list_free(estate->es_insert_pending_result_relations);
	list_free(estate->es_insert_pending_modifytables);
	estate->es_insert_pending_result_relations = NIL;
	estate->es_insert_pending_modifytables = NIL;
}

/*
 * ExecDeletePrologue -- ExecDelete 的子例程
 *
 * 为 DELETE 准备执行器状态。实际上，这里我们唯一需要做的就是执行
 * BEFORE ROW 触发器。如果其中某个触发器使删除变成空操作，则返回 false；
 * 否则返回 true。
 */
static bool
ExecDeletePrologue(ModifyTableContext *context, ResultRelInfo *resultRelInfo,
				   ItemPointer tupleid, HeapTuple oldtuple,
				   TupleTableSlot **epqreturnslot, TM_Result *result)
{
	if (result)
		*result = TM_Ok;

	/* BEFORE ROW DELETE 触发器 */
	if (resultRelInfo->ri_TrigDesc &&
		resultRelInfo->ri_TrigDesc->trig_delete_before_row)
	{
		/* 刷入所有待处理的插入，以便行对触发器可见 */
		if (context->estate->es_insert_pending_result_relations != NIL)
			ExecPendingInserts(context->estate);

		return ExecBRDeleteTriggers(context->estate, context->epqstate,
									resultRelInfo, tupleid, oldtuple,
									epqreturnslot, result, &context->tmfd,
									context->mtstate->operation == CMD_MERGE);
	}

	return true;
}

/*
 * ExecDeleteAct -- ExecDelete 的子例程
 *
 * 从普通表中实际删除元组。
 *
 * 调用方负责按需执行 EvalPlanQual
 */
static TM_Result
ExecDeleteAct(ModifyTableContext *context, ResultRelInfo *resultRelInfo,
			  ItemPointer tupleid, bool changingPart)
{
	EState	   *estate = context->estate;
	uint32		options = 0;

	if (changingPart)
		options |= TABLE_DELETE_CHANGING_PARTITION;

	return table_tuple_delete(resultRelInfo->ri_RelationDesc, tupleid,
							  estate->es_output_cid,
							  options,
							  estate->es_snapshot,
							  estate->es_crosscheck_snapshot,
							  true /* 等待提交 */ ,
							  &context->tmfd);
}

/*
 * ExecDeleteEpilogue -- ExecDelete 的子例程
 *
 * 元组删除的收尾步骤；此函数调用 AFTER FOR EACH ROW 触发器，包括在删除
 * 作为跨分区元组移动的一部分执行时的 UPDATE 触发器。
 */
static void
ExecDeleteEpilogue(ModifyTableContext *context, ResultRelInfo *resultRelInfo,
				   ItemPointer tupleid, HeapTuple oldtuple, bool changingPart)
{
	ModifyTableState *mtstate = context->mtstate;
	EState	   *estate = context->estate;
	TransitionCaptureState *ar_delete_trig_tcs;

	/*
	 * 如果此次删除是分区键更新将元组移动到新分区的结果，则在存在过渡
	 * OLD TABLE 时将此行放入其中。我们需要对 DELETE 和 INSERT 分别执行此操作，
	 * 因为它们发生在不同的表上。
	 */
	ar_delete_trig_tcs = mtstate->mt_transition_capture;
	if (mtstate->operation == CMD_UPDATE && mtstate->mt_transition_capture &&
		mtstate->mt_transition_capture->tcs_update_old_table)
	{
		ExecARUpdateTriggers(estate, resultRelInfo,
							 NULL, NULL,
							 tupleid, oldtuple,
							 NULL, NULL, mtstate->mt_transition_capture,
							 false);

		/*
		 * 我们已捕获了 OLD TABLE 行，因此确保下面触发的任何 AR DELETE 触发器
		 * 不会再次捕获它。
		 */
		ar_delete_trig_tcs = NULL;
	}

	/* AFTER ROW DELETE 触发器 */
	ExecARDeleteTriggers(estate, resultRelInfo, tupleid, oldtuple,
						 ar_delete_trig_tcs, changingPart);
}

/* ----------------------------------------------------------------
 * 		ExecDelete
 *
 * 		DELETE 与 UPDATE 类似，区别在于我们删除元组且无需修改索引。
 *
 * 		从表删除时，tupleid 标识要删除的元组且 oldtuple 为 NULL。通过视图的
 * 		INSTEAD OF 触发器删除时，oldtuple 传给触发器并标识要删除的对象，且
 * 		tupleid 无效。从外部表删除时，tupleid 无效；FDW 必须使用 planSlot
 * 		中的数据弄清楚要删除哪一行。oldtuple 会传给外部表触发器；当外部表
 * 		没有相关触发器时为 NULL。我们使用 tupleDeleted 指示元组是否确实被删除，
 * 		调用方可用它来决定是否继续操作。当此 DELETE 是分区键 UPDATE 的一部分
 * 		时，EvalPlanQual() 返回的槽会通过输出参数 epqreturnslot 传回。
 *
 * 		如果有 RETURNING 结果则返回它，否则返回 NULL。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecDelete(ModifyTableContext *context,
		   ResultRelInfo *resultRelInfo,
		   ItemPointer tupleid,
		   HeapTuple oldtuple,
		   bool processReturning,
		   bool changingPart,
		   bool canSetTag,
		   TM_Result *tmresult,
		   bool *tupleDeleted,
		   TupleTableSlot **epqreturnslot)
{
	EState	   *estate = context->estate;
	Relation	resultRelationDesc = resultRelInfo->ri_RelationDesc;
	TupleTableSlot *slot = NULL;
	TM_Result	result;
	bool		saveOld;

	if (tupleDeleted)
		*tupleDeleted = false;

	/*
	 * 为删除做准备。这包括 BEFORE ROW 触发器，因此如果它表示已完成，我们就结束了。
	 */
	if (!ExecDeletePrologue(context, resultRelInfo, tupleid, oldtuple,
							epqreturnslot, tmresult))
		return NULL;

	/* INSTEAD OF ROW DELETE 触发器 */
	if (resultRelInfo->ri_TrigDesc &&
		resultRelInfo->ri_TrigDesc->trig_delete_instead_row)
	{
		bool		dodelete;

		Assert(oldtuple != NULL);
		dodelete = ExecIRDeleteTriggers(estate, resultRelInfo, oldtuple);

		if (!dodelete)			/* "什么也不做" */
			return NULL;
	}
	else if (resultRelInfo->ri_FdwRoutine)
	{
		/*
		 * 从外部表删除：交由 FDW 处理
		 *
		 * 我们提供 returning 槽作为存储 RETURNING 数据的位置，不过如果 FDW 愿意，
		 * 它也可以返回其他槽。
		 */
		slot = ExecGetReturningSlot(estate, resultRelInfo);
		slot = resultRelInfo->ri_FdwRoutine->ExecForeignDelete(estate,
															   resultRelInfo,
															   slot,
															   context->planSlot);

		if (slot == NULL)		/* "什么也不做" */
			return NULL;

		/*
		 * RETURNING 表达式可能会引用 tableoid 列，因此在求值之前（重新）初始化
		 * tts_tableOid。
		 */
		if (TTS_EMPTY(slot))
			ExecStoreAllNullTuple(slot);

		slot->tts_tableOid = RelationGetRelid(resultRelationDesc);
	}
	else
	{
		/*
		 * 删除元组
		 *
		 * 注意：如果 context->estate->es_crosscheck_snapshot 不是 InvalidSnapshot，
		 * 我们会检查要删除的行对该快照是否可见，如果不可见则抛出无法序列化错误。
		 * 这是事务快照模式事务中引用完整性更新所需的特殊行为。
		 */
ldelete:
		result = ExecDeleteAct(context, resultRelInfo, tupleid, changingPart);

		if (tmresult)
			*tmresult = result;

		switch (result)
		{
			case TM_SelfModified:

				/*
				 * 目标元组已被当前命令或当前事务中更晚的命令更新或删除。前一种情况可能
				 * 出现在连接 DELETE 中，其中多个元组连接到同一个目标元组。这多少有点
				 * 可疑，但 Postgres 一向允许这样做：我们只需忽略额外的删除尝试。
				 *
				 * 后一种情况出现在元组被 BEFORE 触发器中的命令、或者可能被查询中使用的
				 * 易失函数中的命令修改时。在这种情况下，我们不应该忽略删除，但继续执行
				 * 同样不安全。我们既不想在保留基于其删除的触发动作的同时丢弃原始 DELETE，
				 * 也不想在丢弃其触发的更新的同时允许原始 DELETE。根据业务规则，行更新
				 * 承载着可能很重要的信息；因此抛出错误是唯一安全的做法。
				 *
				 * 如果触发器确实打算进行此类交互，它可以重新执行 DELETE，然后返回 NULL
				 * 以取消外层删除。
				 */
				if (context->tmfd.cmax != estate->es_output_cid)
					ereport(ERROR,
							(errcode(ERRCODE_TRIGGERED_DATA_CHANGE_VIOLATION),
							 errmsg("tuple to be deleted was already modified by an operation triggered by the current command"),
							 errhint("Consider using an AFTER trigger instead of a BEFORE trigger to propagate changes to other rows.")));

				/* 否则，已被自身删除；无事可做 */
				return NULL;

			case TM_Ok:
				break;

			case TM_Updated:
				{
					TupleTableSlot *inputslot;
					TupleTableSlot *epqslot;

					if (IsolationUsesXactSnapshot())
						ereport(ERROR,
								(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
								 errmsg("could not serialize access due to concurrent update")));

					/*
					 * 已知我们将需要执行 EPQ，因此直接将元组获取到正确的槽中。
					 */
					EvalPlanQualBegin(context->epqstate);
					inputslot = EvalPlanQualSlot(context->epqstate, resultRelationDesc,
												 resultRelInfo->ri_RangeTableIndex);

					result = table_tuple_lock(resultRelationDesc, tupleid,
											  estate->es_snapshot,
											  inputslot, estate->es_output_cid,
											  LockTupleExclusive, LockWaitBlock,
											  TUPLE_LOCK_FLAG_FIND_LAST_VERSION,
											  &context->tmfd);

					switch (result)
					{
						case TM_Ok:
							Assert(context->tmfd.traversed);
							epqslot = EvalPlanQual(context->epqstate,
												   resultRelationDesc,
												   resultRelInfo->ri_RangeTableIndex,
												   inputslot);
							if (TupIsNull(epqslot))
								/* 元组不再通过限定条件（qual），正在退出... */
								return NULL;

							/*
							 * 如果请求了，跳过删除并传回更新后的行。
							 */
							if (epqreturnslot)
							{
								*epqreturnslot = epqslot;
								return NULL;
							}
							else
								goto ldelete;

						case TM_SelfModified:

							/*
							 * 当沿着另一会话更新的元组的更新链追踪，并到达本事务中已更新过的元组时，
							 * 可能会执行到这里。如果先前是被本命令更新的，则忽略该删除，否则报错。
							 *
							 * 另请参见上面对 table_tuple_delete() 的 TM_SelfModified 响应。
							 */
							if (context->tmfd.cmax != estate->es_output_cid)
								ereport(ERROR,
										(errcode(ERRCODE_TRIGGERED_DATA_CHANGE_VIOLATION),
										 errmsg("tuple to be deleted was already modified by an operation triggered by the current command"),
										 errhint("Consider using an AFTER trigger instead of a BEFORE trigger to propagate changes to other rows.")));
							return NULL;

						case TM_Deleted:
							/* 元组已被删除；无事可做 */
							return NULL;

						default:

							/*
							 * TM_Invisible 应该是不可能的，因为我们正在等待更新后的行版本，而且如果
							 * 第一个版本不可见，我们早就报错了。
							 *
							 * TM_Updated 应该是不可能的，因为我们正通过
							 * TUPLE_LOCK_FLAG_FIND_LAST_VERSION 锁定最新版本。
							 */
							elog(ERROR, "unexpected table_tuple_lock status: %u",
								 result);
							return NULL;
					}

					Assert(false);
					break;
				}

			case TM_Deleted:
				if (IsolationUsesXactSnapshot())
					ereport(ERROR,
							(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
							 errmsg("could not serialize access due to concurrent delete")));
				/* 元组已被删除；无事可做 */
				return NULL;

			default:
				elog(ERROR, "unrecognized table_tuple_delete status: %u",
					 result);
				return NULL;
		}

		/*
		 * 注意：通常人们会认为我们现在必须删除与该堆元组关联的索引元组...
		 *
		 * ...但在 POSTGRES 中，我们无需这样做，因为 VACUUM 稍后会处理它。
		 * 无论如何我们都不能立即删除索引元组，因为该元组对其他事务仍然可见。
		 */
	}

	if (canSetTag)
		(estate->es_processed)++;

	/* 告知调用方删除确实发生了。 */
	if (tupleDeleted)
		*tupleDeleted = true;

	ExecDeleteEpilogue(context, resultRelInfo, tupleid, oldtuple, changingPart);

	/*
	 * 如果存在且被请求，则处理 RETURNING。
	 *
	 * 如果这是跨分区 UPDATE 的一部分，且 RETURNING 列表引用了任何 OLD 列值，
	 * 则将旧元组保存在这里，供 ExecInsert() 稍后处理 RETURNING 列表使用。
	 */
	saveOld = changingPart && resultRelInfo->ri_projectReturning &&
		resultRelInfo->ri_projectReturning->pi_state.flags & EEO_FLAG_HAS_OLD;

	if (resultRelInfo->ri_projectReturning && (processReturning || saveOld))
	{
		/*
		 * 我们必须将目标元组放入一个槽中，这意味着首先必须获取它。我们可以使用
		 * 触发器元组槽。
		 */
		TupleTableSlot *rslot;

		if (resultRelInfo->ri_FdwRoutine)
		{
			/* FDW 必须提供了一个包含被删除行的槽 */
			Assert(!TupIsNull(slot));
		}
		else
		{
			slot = ExecGetReturningSlot(estate, resultRelInfo);
			if (oldtuple != NULL)
			{
				ExecForceStoreHeapTuple(oldtuple, slot, false);
			}
			else
			{
				if (!table_tuple_fetch_row_version(resultRelationDesc, tupleid,
												   SnapshotAny, slot))
					elog(ERROR, "failed to fetch deleted tuple for DELETE RETURNING");
			}
		}

		/*
		 * 如果需要，保存旧元组以供 ExecInsert() 稍后处理 RETURNING 列表。
		 */
		if (saveOld)
		{
			TupleConversionMap *tupconv_map;

			/*
			 * 如果需要，将元组转换为根分区的格式/槽。ExecInsert() 随后会在必要时
			 * 将其转换为新分区的格式/槽。
			 */
			tupconv_map = ExecGetChildToRootMap(resultRelInfo);
			if (tupconv_map != NULL)
			{
				ResultRelInfo *rootRelInfo = context->mtstate->rootResultRelInfo;
				TupleTableSlot *oldSlot = slot;

				slot = execute_attr_map_slot(tupconv_map->attrMap,
											 slot,
											 ExecGetReturningSlot(estate,
																  rootRelInfo));

				slot->tts_tableOid = oldSlot->tts_tableOid;
				ItemPointerCopy(&oldSlot->tts_tid, &slot->tts_tid);
			}

			context->cpDeletedSlot = slot;

			return NULL;
		}

		rslot = ExecProcessReturning(context, resultRelInfo, true,
									 slot, NULL, context->planSlot);

		/*
		 * 在再次释放目标元组之前，确保 rslot 拥有任何按引用传递值的本地拷贝。
		 */
		ExecMaterializeSlot(rslot);

		ExecClearTuple(slot);

		return rslot;
	}

	return NULL;
}

/*
 * ExecCrossPartitionUpdate --- 将已更新的元组移动到另一个分区。
 *
 * 这通过先从当前分区删除旧元组，再将新元组插入根父表（即
 * mtstate->rootResultRelInfo）来工作。新元组将从那里被重新路由到正确的分区。
 *
 * 如果元组已成功移动，或者发现该元组已被并发删除因而调用方无需再做任何事，
 * 则返回 true。
 *
 * 如果发现我们试图移动的元组已被并发更新，则返回 false。在这种情况下，
 * 调用方必须检查 *retry_slot 中返回的更新后元组是否仍需要重新路由，并据此
 * 再次调用本函数或执行常规更新。对于 MERGE，更新后的元组不会在 *retry_slot
 * 中返回；它有自己的重试逻辑。
 */
static bool
ExecCrossPartitionUpdate(ModifyTableContext *context,
						 ResultRelInfo *resultRelInfo,
						 ItemPointer tupleid, HeapTuple oldtuple,
						 TupleTableSlot *slot,
						 bool canSetTag,
						 UpdateContext *updateCxt,
						 TM_Result *tmresult,
						 TupleTableSlot **retry_slot,
						 TupleTableSlot **inserted_tuple,
						 ResultRelInfo **insert_destrel)
{
	ModifyTableState *mtstate = context->mtstate;
	EState	   *estate = mtstate->ps.state;
	TupleConversionMap *tupconv_map;
	bool		tuple_deleted;
	TupleTableSlot *epqslot = NULL;

	context->cpDeletedSlot = NULL;
	context->cpUpdateReturningSlot = NULL;
	*retry_slot = NULL;

	/*
	 * 禁止导致原始行迁移到不同分区的 INSERT ON CONFLICT DO UPDATE。也许某天
	 * 可以实现此功能，但它似乎是一个没什么可取之处的边缘特性。
	 */
	if (((ModifyTable *) mtstate->ps.plan)->onConflictAction == ONCONFLICT_UPDATE)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("invalid ON UPDATE specification"),
				 errdetail("The result tuple would appear in a different partition than the original tuple.")));

	/*
	 * 当直接在叶分区上运行 UPDATE 时，直接以违反分区约束错误失败。
	 */
	if (resultRelInfo == mtstate->rootResultRelInfo)
		ExecPartitionCheckEmitError(resultRelInfo, slot, estate);

	/* 如果尚未完成，初始化元组路由信息。 */
	if (mtstate->mt_partition_tuple_routing == NULL)
	{
		Relation	rootRel = mtstate->rootResultRelInfo->ri_RelationDesc;
		MemoryContext oldcxt;

		/* 这里构建的对象必须在整个查询期间存活。 */
		oldcxt = MemoryContextSwitchTo(estate->es_query_cxt);

		mtstate->mt_partition_tuple_routing =
			ExecSetupPartitionTupleRouting(estate, rootRel);

		/*
		 * 在分区的元组能够被重新路由之前，它必须先转换为根表的格式，因此我们
		 * 需要一个槽来存储这类元组。
		 */
		Assert(mtstate->mt_root_tuple_slot == NULL);
		mtstate->mt_root_tuple_slot = table_slot_create(rootRel, NULL);

		MemoryContextSwitchTo(oldcxt);
	}

	/*
	 * 行移动第 1 部分：删除元组，但跳过 RETURNING 处理。我们希望从 INSERT
	 * 返回行。
	 */
	ExecDelete(context, resultRelInfo,
			   tupleid, oldtuple,
			   false,			/* processReturning */
			   true,			/* changingPart */
			   false,			/* canSetTag */
			   tmresult, &tuple_deleted, &epqslot);

	/*
	 * 如果出于某种原因 DELETE 没有发生（例如触发器阻止了它，或者它已被自身删除，
	 * 或者已被另一事务并发删除），那么我们也应该跳过插入；否则 UPDATE 可能
	 * 导致所有分区的总行数增加，这显然是错误的。
	 *
	 * 对于常规 UPDATE，元组遭到并发 UPDATE 或 DELETE 的情况由 EvalPlanQual
	 * 机制处理；但对于我们已转换为从本分区 DELETE 并向其他分区 INSERT 的
	 * UPDATE，该机制不可用，因为 CTID 链不能跨越关系边界。我们通过当 DELETE
	 * 未找到元组时跳过 INSERT 来在有限程度上模拟该语义。这确保了两次并发尝试
	 * 同时 UPDATE 同一个元组不会将一个元组变成两个，并且对刚删除元组的 UPDATE
	 * 不会使其复活。
	 */
	if (!tuple_deleted)
	{
		/*
		 * epqslot 通常为 NULL。但当 ExecDelete() 发现另一事务已并发更新同一行时，
		 * 它会重新获取该行，跳过删除，并将 epqslot 设为重新获取的元组槽。这种情况
		 * 下我们需要重新执行所有检查。对于 MERGE，我们将一切留给调用方（它必须
		 * 执行额外的重新检查，并且最终可能会执行完全不同的动作）。
		 */
		if (mtstate->operation == CMD_MERGE)
			return *tmresult == TM_Ok;
		else if (TupIsNull(epqslot))
			return true;
		else
		{
			/* 获取旧元组的最新版本。 */
			TupleTableSlot *oldSlot;

			/* ...但首先确保 ri_oldTupleSlot 已初始化。 */
			if (unlikely(!resultRelInfo->ri_projectNewInfoValid))
				ExecInitUpdateProjection(mtstate, resultRelInfo);
			oldSlot = resultRelInfo->ri_oldTupleSlot;
			if (!table_tuple_fetch_row_version(resultRelInfo->ri_RelationDesc,
											   tupleid,
											   SnapshotAny,
											   oldSlot))
				elog(ERROR, "failed to fetch tuple being updated");
			/* 并投影出用于重试 UPDATE 的新元组 */
			*retry_slot = ExecGetUpdateNewTuple(resultRelInfo, epqslot,
												oldSlot);
			return false;
		}
	}

	/*
	 * resultRelInfo 是每个关系的 resultRelInfo 之一。因此如果需要，我们应当
	 * 将元组转换为根表的元组描述符，因为 ExecInsert() 从根表开始搜索。
	 */
	tupconv_map = ExecGetChildToRootMap(resultRelInfo);
	if (tupconv_map != NULL)
		slot = execute_attr_map_slot(tupconv_map->attrMap,
									 slot,
									 mtstate->mt_root_tuple_slot);

	/* 元组路由从根表开始。 */
	context->cpUpdateReturningSlot =
		ExecInsert(context, mtstate->rootResultRelInfo, slot, canSetTag,
				   inserted_tuple, insert_destrel);

	/*
	 * 重置可能已被 INSERT 写入的过渡状态。
	 */
	if (mtstate->mt_transition_capture)
		mtstate->mt_transition_capture->tcs_original_insert_tuple = NULL;

	/* 移动完成。 */
	return true;
}

/*
 * ExecUpdatePrologue -- ExecUpdate 的子例程
 *
 * 为 UPDATE 准备执行器状态。这包括运行 BEFORE ROW 触发器。如果其中某个
 * 触发器使更新成为空操作，则返回 false；否则返回 true。
 */
static bool
ExecUpdatePrologue(ModifyTableContext *context, ResultRelInfo *resultRelInfo,
				   ItemPointer tupleid, HeapTuple oldtuple, TupleTableSlot *slot,
				   TM_Result *result)
{
	Relation	resultRelationDesc = resultRelInfo->ri_RelationDesc;

	if (result)
		*result = TM_Ok;

	ExecMaterializeSlot(slot);

	/*
	 * 如果尚未打开表的索引，则打开它们，以便为更新后的元组添加新的索引项。
	 */
	if (resultRelationDesc->rd_rel->relhasindex &&
		resultRelInfo->ri_IndexRelationDescs == NULL)
		ExecOpenIndices(resultRelInfo, false);

	/* BEFORE ROW UPDATE 触发器 */
	if (resultRelInfo->ri_TrigDesc &&
		resultRelInfo->ri_TrigDesc->trig_update_before_row)
	{
		/* 刷入所有待处理的插入，以便行对触发器可见 */
		if (context->estate->es_insert_pending_result_relations != NIL)
			ExecPendingInserts(context->estate);

		return ExecBRUpdateTriggers(context->estate, context->epqstate,
									resultRelInfo, tupleid, oldtuple, slot,
									result, &context->tmfd,
									context->mtstate->operation == CMD_MERGE);
	}

	return true;
}

/*
 * ExecUpdatePrepareSlot -- ExecUpdateAct 的子例程
 *
 * 在更新之前对元组槽应用最终修改。（之所以拆分出来，是因为在外部表代码路径
 * 中我们也需要它。）
 */
static void
ExecUpdatePrepareSlot(ResultRelInfo *resultRelInfo,
					  TupleTableSlot *slot,
					  EState *estate)
{
	Relation	resultRelationDesc = resultRelInfo->ri_RelationDesc;

	/*
	 * 约束和 GENERATED 表达式可能会引用 tableoid 列，因此在求值之前（重新）
	 * 初始化 tts_tableOid。
	 */
	slot->tts_tableOid = RelationGetRelid(resultRelationDesc);

	/*
	 * 计算存储生成列
	 */
	if (resultRelationDesc->rd_att->constr &&
		resultRelationDesc->rd_att->constr->has_generated_stored)
		ExecComputeStoredGenerated(resultRelInfo, estate, slot,
								   CMD_UPDATE);
}

/*
 * ExecUpdateAct -- ExecUpdate 的子例程
 *
 * 在操作普通表时实际更新元组。如果该表是分区，且调用命令引用的是祖先分区表，
 * 则此例程会将结果元组迁移到另一个分区。
 *
 * 调用方负责按需保持索引最新。如果发现元组已被并发更新，调用方还负责执行
 * EvalPlanQual。不过，在跨分区更新的情况下，由本例程执行它。
 */
static TM_Result
ExecUpdateAct(ModifyTableContext *context, ResultRelInfo *resultRelInfo,
			  ItemPointer tupleid, HeapTuple oldtuple, TupleTableSlot *slot,
			  bool canSetTag, UpdateContext *updateCxt)
{
	EState	   *estate = context->estate;
	Relation	resultRelationDesc = resultRelInfo->ri_RelationDesc;
	bool		partition_constraint_failed;
	TM_Result	result;

	updateCxt->crossPartUpdate = false;

	/*
	 * 如果我们将元组移动到新分区，会循环回到这里以重新计算 GENERATED 值
	 * （允许不同分区之间有所不同）并重新检查任何 RLS 策略和约束。但是，我们
	 * 不会触发新分区的任何 BEFORE 触发器。
	 */
lreplace:
	/* 填充 GENERATED 列 */
	ExecUpdatePrepareSlot(resultRelInfo, slot, estate);

	/* 确保槽是独立的，例如考虑 EPQ 的情况 */
	ExecMaterializeSlot(slot);

	/*
	 * 如果分区约束失败，此行可能会被移动到另一个分区；这种情况下我们应该在
	 * 插入新分区之前检查 RLS CHECK 策略，而不是在这里检查。这是因为该分区上
	 * 的触发器可能会再次更改该行。因此，如果分区约束失败，则跳过 WCO 检查。
	 */
	partition_constraint_failed =
		resultRelationDesc->rd_rel->relispartition &&
		!ExecPartitionCheck(resultRelInfo, slot, estate, false);

	/* 检查任何 RLS UPDATE WITH CHECK 策略 */
	if (!partition_constraint_failed &&
		resultRelInfo->ri_WithCheckOptions != NIL)
	{
		/*
		 * ExecWithCheckOptions() 会跳过任何不属于我们当前要查找类型的 WCO。
		 */
		ExecWithCheckOptions(WCO_RLS_UPDATE_CHECK,
							 resultRelInfo, slot, estate);
	}

	/*
	 * 如果分区检查失败，尝试将行移动到正确的分区。
	 */
	if (partition_constraint_failed)
	{
		TupleTableSlot *inserted_tuple,
				   *retry_slot;
		ResultRelInfo *insert_destrel = NULL;

		/*
		 * ExecCrossPartitionUpdate 会先从该行当前所在的分区 DELETE 它，然后再将其
		 * 插回根表，根表会将其重新路由到正确的分区。不过，如果元组已被并发更新，
		 * 则需要重试。
		 */
		if (ExecCrossPartitionUpdate(context, resultRelInfo,
									 tupleid, oldtuple, slot,
									 canSetTag, updateCxt,
									 &result,
									 &retry_slot,
									 &inserted_tuple,
									 &insert_destrel))
		{
			/* success! */
			updateCxt->crossPartUpdate = true;

			/*
			 * 如果正在更新的分区表被外键引用，则排入触发器事件以检查没有任何外键被违反。
			 * 在非跨分区更新情况下无需特殊处理，因为叶分区的 AR 更新触发器会处理它。
			 * 在实现为先对源分区执行删除再对目标分区执行插入的跨分区更新期间，必须触发
			 * 根表（即查询中提到的表）的 AR-UPDATE 触发器。
			 *
			 * insert_destrel 为 NULL 表示移动未能发生，即更新失败，因此在那种情况下
			 * 无需做任何事情。
			 */
			if (insert_destrel &&
				resultRelInfo->ri_TrigDesc &&
				resultRelInfo->ri_TrigDesc->trig_update_after_row)
				ExecCrossPartitionUpdateForeignKey(context,
												   resultRelInfo,
												   insert_destrel,
												   tupleid, slot,
												   inserted_tuple);

			return TM_Ok;
		}

		/*
		 * 不走运，需要重试。如果正在运行 MERGE，我们不在这里重试；而是让它按
		 * 自己的规则处理。
		 */
		if (context->mtstate->operation == CMD_MERGE)
			return result;

		/*
		 * ExecCrossPartitionUpdate 在重试槽中安装了新元组的更新版本；重新开始。
		 */
		slot = retry_slot;
		goto lreplace;
	}

	/*
	 * 检查元组的约束。我们已经在上面检查过分区约束；不过，我们仍必须确保元组
	 * 通过所有其他约束，因此调用 ExecConstraints() 让它验证所有剩余检查。
	 */
	if (resultRelationDesc->rd_att->constr)
		ExecConstraints(resultRelInfo, slot, estate);

	/*
	 * 替换堆元组
	 *
	 * 注意：如果 es_crosscheck_snapshot 不是 InvalidSnapshot，我们会检查要更新
	 * 的行对该快照是否可见，如果不可见则抛出无法序列化错误。这是事务快照模式
	 * 事务中引用完整性更新所需的特殊行为。
	 */
	result = table_tuple_update(resultRelationDesc, tupleid, slot,
								estate->es_output_cid,
								0,
								estate->es_snapshot,
								estate->es_crosscheck_snapshot,
								true /* 等待提交 */ ,
								&context->tmfd, &updateCxt->lockmode,
								&updateCxt->updateIndexes);

	return result;
}

/*
 * ExecUpdateEpilogue -- ExecUpdate 的子例程
 *
 * 更新元组的收尾步骤。如果 ExecUpdateAct 返回指示元组已更新，则必须调用。
 */
static void
ExecUpdateEpilogue(ModifyTableContext *context, UpdateContext *updateCxt,
				   ResultRelInfo *resultRelInfo, ItemPointer tupleid,
				   HeapTuple oldtuple, TupleTableSlot *slot)
{
	ModifyTableState *mtstate = context->mtstate;
	List	   *recheckIndexes = NIL;

	/* 如果需要，为元组插入索引项 */
	if (resultRelInfo->ri_NumIndices > 0 && (updateCxt->updateIndexes != TU_None))
	{
		uint32		flags = EIIT_IS_UPDATE;

		if (updateCxt->updateIndexes == TU_Summarizing)
			flags |= EIIT_ONLY_SUMMARIZING;
		recheckIndexes = ExecInsertIndexTuples(resultRelInfo, context->estate,
											   flags, slot, NIL,
											   NULL);
	}

	/* AFTER ROW UPDATE 触发器 */
	ExecARUpdateTriggers(context->estate, resultRelInfo,
						 NULL, NULL,
						 tupleid, oldtuple, slot,
						 recheckIndexes,
						 mtstate->operation == CMD_INSERT ?
						 mtstate->mt_oc_transition_capture :
						 mtstate->mt_transition_capture,
						 false);

	list_free(recheckIndexes);

	/*
	 * 检查来自父视图的任何 WITH CHECK OPTION 约束。根据 SQL 规范，我们必须
	 * 在测试完所有约束和唯一性冲突之后执行此操作，因此我们在实际更新堆和所有
	 * 索引中的记录之后才进行检查。
	 *
	 * ExecWithCheckOptions() 会跳过任何不属于我们当前要查找类型的 WCO。
	 */
	if (resultRelInfo->ri_WithCheckOptions != NIL)
		ExecWithCheckOptions(WCO_VIEW_CHECK, resultRelInfo,
							 slot, context->estate);
}

/*
 * 使用目标根分区表的触发器排入一个更新事件，以检查跨分区更新没有破坏任何
 * 指向它的外键。
 */
static void
ExecCrossPartitionUpdateForeignKey(ModifyTableContext *context,
								   ResultRelInfo *sourcePartInfo,
								   ResultRelInfo *destPartInfo,
								   ItemPointer tupleid,
								   TupleTableSlot *oldslot,
								   TupleTableSlot *newslot)
{
	ListCell   *lc;
	ResultRelInfo *rootRelInfo;
	List	   *ancestorRels;

	rootRelInfo = sourcePartInfo->ri_RootResultRelInfo;
	ancestorRels = ExecGetAncestorResultRels(context->estate, sourcePartInfo);

	/*
	 * 对于任何直接指向源分区非根祖先的外键，如果我们能够判断源分区和目标分区
	 * 都在同一祖先下，理论上我们可以触发更新事件，利用其触发器来强制执行这些
	 * 约束。但目前，我们只是简单地报告一个错误，说明这些约束无法强制执行。
	 */
	foreach(lc, ancestorRels)
	{
		ResultRelInfo *rInfo = lfirst(lc);
		TriggerDesc *trigdesc = rInfo->ri_TrigDesc;
		bool		has_noncloned_fkey = false;

		/* 根祖先的触发器将会被处理。 */
		if (rInfo == rootRelInfo)
			continue;

		if (trigdesc && trigdesc->trig_update_after_row)
		{
			for (int i = 0; i < trigdesc->numtriggers; i++)
			{
				Trigger    *trig = &trigdesc->triggers[i];

				if (!trig->tgisclone &&
					RI_FKey_trigger_type(trig->tgfoid) == RI_TRIGGER_PK)
				{
					has_noncloned_fkey = true;
					break;
				}
			}
		}

		if (has_noncloned_fkey)
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
					 errmsg("cannot move tuple across partitions when a non-root ancestor of the source partition is directly referenced in a foreign key"),
					 errdetail("A foreign key points to ancestor \"%s\" but not the root ancestor \"%s\".",
							   RelationGetRelationName(rInfo->ri_RelationDesc),
							   RelationGetRelationName(rootRelInfo->ri_RelationDesc)),
					 errhint("Consider defining the foreign key on table \"%s\".",
							 RelationGetRelationName(rootRelInfo->ri_RelationDesc))));
	}

	/* 执行根表的触发器。 */
	ExecARUpdateTriggers(context->estate,
						 rootRelInfo, sourcePartInfo, destPartInfo,
						 tupleid, NULL, newslot, NIL, NULL, true);
}

/* ----------------------------------------------------------------
 * 		ExecUpdate
 *
 * 		注意：我们不能在关闭事务的情况下运行 UPDATE 查询，因为 UPDATE 实际
 * 		上是 INSERT，且我们的扫描会错误地无限循环，不断更新刚刚插入的元组..
 * 		这应该被修复，但在修复之前，我们不希望陷入损坏数据库的无限循环..
 *
 * 		更新表时，tupleid 标识要更新的元组且 oldtuple 为 NULL。通过视图的
 * 		INSTEAD OF 触发器更新时，oldtuple 传给触发器并标识要更新的对象，且
 * 		tupleid 无效。更新外部表时，tupleid 无效；FDW 必须使用 planSlot 中的
 * 		数据弄清楚要更新哪一行。oldtuple 会传给外部表触发器；当外部表没有
 * 		相关触发器时为 NULL。
 *
 * 		oldSlot 包含旧元组值。
 * 		slot 包含要存储的新元组值。
 * 		planSlot 是 ModifyTable 子计划的输出；我们用它来访问来自其他输入表
 * 		的值（用于 RETURNING）、行 ID 垃圾列等。
 *
 * 		如果有 RETURNING 结果则返回它，否则返回 NULL。退出时，如果 tupleid
 * 		曾标识要更新的元组，它将标识在 EvalPlanQual 之后实际更新的元组。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecUpdate(ModifyTableContext *context, ResultRelInfo *resultRelInfo,
		   ItemPointer tupleid, HeapTuple oldtuple, TupleTableSlot *oldSlot,
		   TupleTableSlot *slot, bool canSetTag)
{
	EState	   *estate = context->estate;
	Relation	resultRelationDesc = resultRelInfo->ri_RelationDesc;
	UpdateContext updateCxt = {0};
	TM_Result	result;

	/*
	 * 如果未在事务中运行，则中止操作
	 */
	if (IsBootstrapProcessingMode())
		elog(ERROR, "cannot UPDATE during bootstrap");

	/*
	 * 为更新做准备。这包括 BEFORE ROW 触发器，因此如果它表示已完成，我们就结束了。
	 */
	context->tmfd.traversed = false;
	if (!ExecUpdatePrologue(context, resultRelInfo, tupleid, oldtuple, slot, NULL))
		return NULL;

	/*
	 * 如果目标元组被并发更新，触发器代码将已执行 EPQ 并沿着更新链更新了
	 * tupleid。在这种情况下，为了 RETURNING 的需要，我们必须获取旧元组的最新
	 * 版本。从技术上讲，如果没有 RETURNING 子句或者它没有引用 OLD，我们可以
	 * 不这样做，但总是确保 oldSlot 的内容正确似乎更好。
	 */
	if (context->tmfd.traversed)
	{
		if (!table_tuple_fetch_row_version(resultRelInfo->ri_RelationDesc,
										   tupleid,
										   SnapshotAny,
										   oldSlot))
			elog(ERROR, "failed to re-fetch tuple updated during trigger execution");
	}

	/* INSTEAD OF ROW UPDATE 触发器 */
	if (resultRelInfo->ri_TrigDesc &&
		resultRelInfo->ri_TrigDesc->trig_update_instead_row)
	{
		if (!ExecIRUpdateTriggers(estate, resultRelInfo,
								  oldtuple, slot))
			return NULL;		/* "什么也不做" */
	}
	else if (resultRelInfo->ri_FdwRoutine)
	{
		/* 填充 GENERATED 列 */
		ExecUpdatePrepareSlot(resultRelInfo, slot, estate);

		/*
		 * 更新外部表：交由 FDW 处理
		 */
		slot = resultRelInfo->ri_FdwRoutine->ExecForeignUpdate(estate,
															   resultRelInfo,
															   slot,
															   context->planSlot);

		if (slot == NULL)		/* "什么也不做" */
			return NULL;

		/*
		 * AFTER ROW 触发器或 RETURNING 表达式可能会引用 tableoid 列，因此在求值之前
		 * （重新）初始化 tts_tableOid。（这涵盖了 FDW 替换了槽的情况。）
		 */
		slot->tts_tableOid = RelationGetRelid(resultRelationDesc);
	}
	else
	{
		ItemPointerData lockedtid;

		/*
		 * 如果我们在 EvalPlanQual 测试后生成了新的候选元组，必须循环回到这里重试。
		 * （不过无需重做触发器。如果有任何 BEFORE 触发器，trigger.c 应该已经调用
		 * table_tuple_lock 锁定了正确的元组，因此无需再次执行它们。）
		 */
redo_act:
		lockedtid = *tupleid;
		result = ExecUpdateAct(context, resultRelInfo, tupleid, oldtuple, slot,
							   canSetTag, &updateCxt);

		/*
		 * 如果 ExecUpdateAct 报告已执行跨分区更新，则 RETURNING 元组（如果有）已经
		 * 投影完毕，我们无其他事情可做。
		 */
		if (updateCxt.crossPartUpdate)
			return context->cpUpdateReturningSlot;

		switch (result)
		{
			case TM_SelfModified:

				/*
				 * 目标元组已被当前命令或当前事务中更晚的命令更新或删除。前一种情况可能
				 * 出现在连接 UPDATE 中，其中多个元组连接到同一个目标元组。这相当可疑，
				 * 但 Postgres 一向允许这样做：我们只需执行第一次更新动作并忽略额外的更新尝试。
				 *
				 * 后一种情况出现在元组被 BEFORE 触发器中的命令、或者可能被查询中使用的
				 * 易失函数中的命令修改时。在这种情况下，我们不应该忽略更新，但继续执行
				 * 同样不安全。我们不想在保留基于其触发动作的同时丢弃原始 UPDATE，而且
				 * 我们没有有原则的方式将此更新与先前的更新合并。因此抛出错误是唯一安全的做法。
				 *
				 * 如果触发器确实打算进行此类交互，它可以重新执行 UPDATE（假设它能弄清楚
				 * 怎么做），然后返回 NULL 以取消外层更新。
				 */
				if (context->tmfd.cmax != estate->es_output_cid)
					ereport(ERROR,
							(errcode(ERRCODE_TRIGGERED_DATA_CHANGE_VIOLATION),
							 errmsg("tuple to be updated was already modified by an operation triggered by the current command"),
							 errhint("Consider using an AFTER trigger instead of a BEFORE trigger to propagate changes to other rows.")));

				/* 否则，已被自身更新；无事可做 */
				return NULL;

			case TM_Ok:
				break;

			case TM_Updated:
				{
					TupleTableSlot *inputslot;
					TupleTableSlot *epqslot;

					if (IsolationUsesXactSnapshot())
						ereport(ERROR,
								(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
								 errmsg("could not serialize access due to concurrent update")));

					/*
					 * 已知我们将需要执行 EPQ，因此直接将元组获取到正确的槽中。
					 */
					inputslot = EvalPlanQualSlot(context->epqstate, resultRelationDesc,
												 resultRelInfo->ri_RangeTableIndex);

					result = table_tuple_lock(resultRelationDesc, tupleid,
											  estate->es_snapshot,
											  inputslot, estate->es_output_cid,
											  updateCxt.lockmode, LockWaitBlock,
											  TUPLE_LOCK_FLAG_FIND_LAST_VERSION,
											  &context->tmfd);

					switch (result)
					{
						case TM_Ok:
							Assert(context->tmfd.traversed);

							epqslot = EvalPlanQual(context->epqstate,
												   resultRelationDesc,
												   resultRelInfo->ri_RangeTableIndex,
												   inputslot);
							if (TupIsNull(epqslot))
								/* 元组不再通过限定条件（qual），正在退出... */
								return NULL;

							/* 确保 ri_oldTupleSlot 已初始化。 */
							if (unlikely(!resultRelInfo->ri_projectNewInfoValid))
								ExecInitUpdateProjection(context->mtstate,
														 resultRelInfo);

							if (resultRelInfo->ri_needLockTagTuple)
							{
								UnlockTuple(resultRelationDesc,
											&lockedtid, InplaceUpdateTupleLock);
								LockTuple(resultRelationDesc,
										  tupleid, InplaceUpdateTupleLock);
							}

							/* 获取旧元组的最新版本。 */
							oldSlot = resultRelInfo->ri_oldTupleSlot;
							if (!table_tuple_fetch_row_version(resultRelationDesc,
															   tupleid,
															   SnapshotAny,
															   oldSlot))
								elog(ERROR, "failed to fetch tuple being updated");
							slot = ExecGetUpdateNewTuple(resultRelInfo,
														 epqslot, oldSlot);
							goto redo_act;

						case TM_Deleted:
							/* 元组已被删除；无事可做 */
							return NULL;

						case TM_SelfModified:

							/*
							 * 当沿着另一会话更新的元组的更新链追踪，并到达本事务中已更新过的元组时，
							 * 可能会执行到这里。如果先前是被本命令修改的，则忽略该多余的更新，否则报错。
							 *
							 * 另请参见上面对 table_tuple_update() 的 TM_SelfModified 响应。
							 */
							if (context->tmfd.cmax != estate->es_output_cid)
								ereport(ERROR,
										(errcode(ERRCODE_TRIGGERED_DATA_CHANGE_VIOLATION),
										 errmsg("tuple to be updated was already modified by an operation triggered by the current command"),
										 errhint("Consider using an AFTER trigger instead of a BEFORE trigger to propagate changes to other rows.")));
							return NULL;

						default:
							/* 参见 ExecDelete() 中的 table_tuple_lock 调用 */
							elog(ERROR, "unexpected table_tuple_lock status: %u",
								 result);
							return NULL;
					}
				}

				break;

			case TM_Deleted:
				if (IsolationUsesXactSnapshot())
					ereport(ERROR,
							(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
							 errmsg("could not serialize access due to concurrent delete")));
				/* 元组已被删除；无事可做 */
				return NULL;

			default:
				elog(ERROR, "unrecognized table_tuple_update status: %u",
					 result);
				return NULL;
		}
	}

	if (canSetTag)
		(estate->es_processed)++;

	ExecUpdateEpilogue(context, &updateCxt, resultRelInfo, tupleid, oldtuple,
					   slot);

	/* 如果存在 RETURNING，则处理之 */
	if (resultRelInfo->ri_projectReturning)
		return ExecProcessReturning(context, resultRelInfo, false,
									oldSlot, slot, context->planSlot);

	return NULL;
}

/*
 * ExecOnConflictLockRow --- 为 ON CONFLICT DO SELECT/UPDATE 锁定行
 *
 * 作为 ON CONFLICT DO UPDATE 或 ON CONFLICT DO SELECT FOR UPDATE/SHARE
 * 的推测性插入的一部分，尝试为更新锁定元组。
 *
 * 如果行成功锁定则返回 true，或者如果调用方必须从头重试 INSERT 则返回 false。
 */
static bool
ExecOnConflictLockRow(ModifyTableContext *context,
					  TupleTableSlot *existing,
					  ItemPointer conflictTid,
					  Relation relation,
					  LockTupleMode lockmode,
					  bool isUpdate)
{
	TM_FailureData tmfd;
	TM_Result	test;
	Datum		xminDatum;
	TransactionId xmin;
	bool		isnull;

	/*
	 * 使用 lockmode 锁定元组。当不追踪更新就无法锁定元组时，不要追踪更新。
	 * 此处的行锁冲突意味着我们先前关于该元组已确定提交的结论不再成立。
	 */
	test = table_tuple_lock(relation, conflictTid,
							context->estate->es_snapshot,
							existing, context->estate->es_output_cid,
							lockmode, LockWaitBlock, 0,
							&tmfd);
	switch (test)
	{
		case TM_Ok:
			/* success! */
			break;

		case TM_Invisible:

			/*
			 * 当在同一命令中再次更新刚插入的元组时可能会发生这种情况，例如因为插入了
			 * 多个具有相同冲突键值的行。
			 *
			 * 这有点类似于 ExecUpdate() 的 TM_SelfModified 情况。我们不希望继续执行，
			 * 因为这会导致同一行以某种未指定的顺序被更新第二次；而且与普通 UPDATE
			 * 不同，这里没有需要保留的历史行为。
			 *
			 * 用户有责任防止这种情况发生。这些问题也正是 SQL 标准同样规定对于 SQL
			 * MERGE 而言，如果尝试两次更新同一行则必须引发异常的原因。
			 */
			xminDatum = slot_getsysattr(existing,
										MinTransactionIdAttributeNumber,
										&isnull);
			Assert(!isnull);
			xmin = DatumGetTransactionId(xminDatum);

			if (TransactionIdIsCurrentTransactionId(xmin))
				ereport(ERROR,
						(errcode(ERRCODE_CARDINALITY_VIOLATION),
				/* translator: %s is a SQL command name */
						 errmsg("%s command cannot affect row a second time",
								isUpdate ? "ON CONFLICT DO UPDATE" : "ON CONFLICT DO SELECT"),
						 errhint("Ensure that no rows proposed for insertion within the same command have duplicate constrained values.")));

			/* 这不应该发生 */
			elog(ERROR, "attempted to lock invisible tuple");
			break;

		case TM_SelfModified:

			/*
			 * 永远不应该到达此状态。由于使用脏快照查找冲突元组，推测性插入本不应看到
			 * 与此行发生冲突。
			 */
			elog(ERROR, "unexpected self-updated tuple");
			break;

		case TM_Updated:
			if (IsolationUsesXactSnapshot())
				ereport(ERROR,
						(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
						 errmsg("could not serialize access due to concurrent update")));

			/*
			 * 告知调用方从最开始重试。
			 *
			 * 这里使用通常的 EvalPlanQual() 风格循环没有意义，因为该行的新版本可能
			 * 不再冲突，或者冲突元组实际上已经被删除。
			 */
			ExecClearTuple(existing);
			return false;

		case TM_Deleted:
			if (IsolationUsesXactSnapshot())
				ereport(ERROR,
						(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
						 errmsg("could not serialize access due to concurrent delete")));

			/* 参见 TM_Updated 情况 */
			ExecClearTuple(existing);
			return false;

		default:
			elog(ERROR, "unrecognized table_tuple_lock status: %u", test);
	}

	/* 成功，元组已锁定。 */
	return true;
}

/*
 * ExecOnConflictUpdate --- 执行 INSERT ON CONFLICT DO UPDATE 的 UPDATE
 *
 * 作为推测性插入的一部分，尝试为更新锁定元组。如果源自 ON CONFLICT DO
 * UPDATE 的限定条件得到满足，则更新（但仍然锁定行，即使它可能不满足 estate
 * 的快照）。
 *
 * 如果我们完成（无论是否更新）则返回 true，或者如果调用方必须从头重试
 * INSERT 则返回 false。
 */
static bool
ExecOnConflictUpdate(ModifyTableContext *context,
					 ResultRelInfo *resultRelInfo,
					 ItemPointer conflictTid,
					 TupleTableSlot *excludedSlot,
					 bool canSetTag,
					 TupleTableSlot **returning)
{
	ModifyTableState *mtstate = context->mtstate;
	ExprContext *econtext = mtstate->ps.ps_ExprContext;
	Relation	relation = resultRelInfo->ri_RelationDesc;
	ExprState  *onConflictSetWhere = resultRelInfo->ri_onConflict->oc_WhereClause;
	TupleTableSlot *existing = resultRelInfo->ri_onConflict->oc_Existing;
	LockTupleMode lockmode;

	/*
	 * 解析分析应该已经禁止了对所有系统关系（包括这些关系）使用 ON CONFLICT。
	 * 支持这一点没有根本障碍；我们只需像另一个 ExecUpdate() 调用方那样处理
	 * LOCKTAG_TUPLE 即可。
	 */
	Assert(!resultRelInfo->ri_needLockTagTuple);

	/* 确定要使用的锁模式 */
	lockmode = ExecUpdateLockMode(context->estate, resultRelInfo);

	/* 为更新锁定元组 */
	if (!ExecOnConflictLockRow(context, existing, conflictTid,
							   resultRelInfo->ri_RelationDesc, lockmode, true))
		return false;

	/*
	 * 如果当前隔离级别强制要求，验证该元组对我们的 MVCC 快照可见。
	 *
	 * 仅依赖 ExecUpdate() 内部的检查是不够的，因为例如 CONFLICT ... WHERE
	 * 子句可能会阻止我们到达那里。
	 *
	 * 这意味着只有当当前事务中的新命令能够看到该行时，我们才会继续，即使在
	 * READ COMMITTED 模式下该元组按当前语句的快照不可见。这与 UPDATE 处理
	 * 更新元组版本的方式一致。
	 */
	ExecCheckTupleVisible(context->estate, relation, existing);

	/*
	 * 使元组及任何所需的连接变量对 ExecQual 和 ExecProject 可用。EXCLUDED 元组
	 * 安装在 ecxt_innertuple 中，而目标表的现有元组安装在 scantuple 中。在
	 * setrefs.c 中已使 EXCLUDED 引用 INNER_VAR，但没有其他重定向。
	 */
	econtext->ecxt_scantuple = existing;
	econtext->ecxt_innertuple = excludedSlot;
	econtext->ecxt_outertuple = NULL;

	if (!ExecQual(onConflictSetWhere, econtext))
	{
		ExecClearTuple(existing);	/* 参见下面的 return */
		InstrCountFiltered1(&mtstate->ps, 1);
		return true;			/* 该元组处理完成 */
	}

	if (resultRelInfo->ri_WithCheckOptions != NIL)
	{
		/*
		 * 对照适用于 UPDATE 的 USING 安全屏障限定条件（如果有）检查目标表的现有
		 * 元组；这些条件在此处作为 RLS 检查/WCO 强制执行。
		 *
		 * 重写器会为 UPDATE 安全限定条件创建 UPDATE RLS 检查/WCO，并将它们存储为
		 * "kind" 为 WCO_RLS_CONFLICT_CHECK 的 WCO。由于 INSERT ... ON CONFLICT DO
		 * UPDATE 总是需要目标表上的 SELECT 权限，重写器还会为 SELECT 安全限定条件
		 * 添加相同 kind 的 SELECT RLS 检查/WCO，本次检查同样强制执行它们。
		 *
		 * 重写器还会关联适用于 UPDATE 的直接 RLS 检查/WCO，以供随后的 ExecUpdate()
		 * 调用使用。INSERT 和 UPDATE 的 WCO kind 天然互斥，因此不存在在 INSERT
		 * 或 UPDATE 路径中误触发过度强制执行的风险。
		 */
		ExecWithCheckOptions(WCO_RLS_CONFLICT_CHECK, resultRelInfo,
							 existing,
							 mtstate->ps.state);
	}

	/* 投影出新的元组版本 */
	ExecProject(resultRelInfo->ri_onConflict->oc_ProjInfo);

	/*
	 * 请注意，在上述 table_tuple_lock 之后，目标元组可能已在本会话中被修改。
	 * 我们选择在那种情况下不报错，这与 ExecUpdate 对类似情况的处理方式一致。
	 * 如果从上述 ExecQual()、ExecWithCheckOptions() 或 ExecProject() 内部
	 * 触发了 UPDATE（例如通过在 ON CONFLICT 的 SET 中从 wCTE 执行查询），就可能
	 * 发生这种情况。
	 */

	/* 带投影执行 UPDATE */
	*returning = ExecUpdate(context, resultRelInfo,
							conflictTid, NULL, existing,
							resultRelInfo->ri_onConflict->oc_ProjSlot,
							canSetTag);

	/*
	 * 清空现有元组，因为接下来的输入行中可能不会再有冲突。我们不希望一直持有资源
	 * 直到查询结束。不过首先，如果 returning 槽存在且引用了任何 OLD 列，要确保
	 * 它拥有任何 OLD 按引用传递值的本地拷贝。
	 */
	if (*returning != NULL &&
		resultRelInfo->ri_projectReturning->pi_state.flags & EEO_FLAG_HAS_OLD)
		ExecMaterializeSlot(*returning);

	ExecClearTuple(existing);

	return true;
}

/*
 * ExecOnConflictSelect --- 执行 INSERT ON CONFLICT DO SELECT 的 SELECT
 *
 * 如果指定了 SELECT FOR UPDATE/SHARE，则作为推测性插入的一部分尝试锁定元组。
 * 如果源自 ON CONFLICT DO SELECT 的限定条件得到满足，则选择该行（但仍锁定
 * 该行，即使它可能不满足 estate 的快照）。
 *
 * 如果我们完成（无论是否选择）则返回 true，或者如果调用方必须从头重试 INSERT
 * 则返回 false。
 */
static bool
ExecOnConflictSelect(ModifyTableContext *context,
					 ResultRelInfo *resultRelInfo,
					 ItemPointer conflictTid,
					 TupleTableSlot *excludedSlot,
					 bool canSetTag,
					 TupleTableSlot **returning)
{
	ModifyTableState *mtstate = context->mtstate;
	ExprContext *econtext = mtstate->ps.ps_ExprContext;
	Relation	relation = resultRelInfo->ri_RelationDesc;
	ExprState  *onConflictSelectWhere = resultRelInfo->ri_onConflict->oc_WhereClause;
	TupleTableSlot *existing = resultRelInfo->ri_onConflict->oc_Existing;
	LockClauseStrength lockStrength = resultRelInfo->ri_onConflict->oc_LockStrength;

	/*
	 * 解析分析应该已经禁止了对所有系统关系（包括这些关系）使用 ON CONFLICT。
	 * 支持这一点没有根本障碍；我们只需适当地处理 LOCKTAG_TUPLE 即可。
	 */
	Assert(!resultRelInfo->ri_needLockTagTuple);

	/* 根据请求的锁强度获取/锁定现有元组 */
	if (lockStrength == LCS_NONE)
	{
		if (!table_tuple_fetch_row_version(relation,
										   conflictTid,
										   SnapshotAny,
										   existing))
			elog(ERROR, "failed to fetch conflicting tuple for ON CONFLICT");
	}
	else
	{
		LockTupleMode lockmode;

		switch (lockStrength)
		{
			case LCS_FORKEYSHARE:
				lockmode = LockTupleKeyShare;
				break;
			case LCS_FORSHARE:
				lockmode = LockTupleShare;
				break;
			case LCS_FORNOKEYUPDATE:
				lockmode = LockTupleNoKeyExclusive;
				break;
			case LCS_FORUPDATE:
				lockmode = LockTupleExclusive;
				break;
			default:
				elog(ERROR, "Unexpected lock strength %d", (int) lockStrength);
		}

		if (!ExecOnConflictLockRow(context, existing, conflictTid,
								   resultRelInfo->ri_RelationDesc, lockmode, false))
			return false;
	}

	/*
	 * 如果当前隔离级别强制要求，验证该元组对我们的 MVCC 快照可见。参见
	 * ExecOnConflictUpdate() 中的注释。
	 */
	ExecCheckTupleVisible(context->estate, relation, existing);

	/*
	 * 使元组及任何所需的连接变量对 ExecQual 可用。EXCLUDED 元组安装在
	 * ecxt_innertuple 中，而目标表的现有元组安装在 scantuple 中。在 setrefs.c 中
	 * 已使 EXCLUDED 引用 INNER_VAR，但没有其他重定向。
	 */
	econtext->ecxt_scantuple = existing;
	econtext->ecxt_innertuple = excludedSlot;
	econtext->ecxt_outertuple = NULL;

	if (!ExecQual(onConflictSelectWhere, econtext))
	{
		ExecClearTuple(existing);	/* 参见下面的 return */
		InstrCountFiltered1(&mtstate->ps, 1);
		return true;			/* 该元组处理完成 */
	}

	if (resultRelInfo->ri_WithCheckOptions != NIL)
	{
		/*
		 * 对照适用于 SELECT 的 USING 安全屏障限定条件（如果有）检查目标表的现有
		 * 元组；这些条件在此处作为 RLS 检查/WCO 强制执行。
		 *
		 * 重写器会从 SELECT 策略的 USING 限定条件创建 WCO，并将它们存储为 "kind"
		 * 为 WCO_RLS_CONFLICT_CHECK 的 WCO。如果指定了 FOR UPDATE/SHARE，则需要
		 * 目标表上的 UPDATE 权限，重写器还会添加由 UPDATE 策略的 USING 限定条件
		 * 构建的相同 kind 的 WCO，本次检查同样强制执行它们。
		 */
		ExecWithCheckOptions(WCO_RLS_CONFLICT_CHECK, resultRelInfo,
							 existing,
							 mtstate->ps.state);
	}

	/* DO SELECT 需要 RETURNING */
	Assert(resultRelInfo->ri_projectReturning);

	*returning = ExecProcessReturning(context, resultRelInfo, false,
									  existing, existing, context->planSlot);

	if (canSetTag)
		context->estate->es_processed++;

	/*
	 * 在释放现有元组之前，确保 returning 槽拥有任何按引用传递值的本地拷贝。
	 */
	ExecMaterializeSlot(*returning);

	/*
	 * 清空现有元组，因为接下来的输入行中可能不会再有冲突。我们不希望一直持有资源
	 * 直到查询结束。
	 */
	ExecClearTuple(existing);

	return true;
}

/*
 * 执行 MERGE。
 */
static TupleTableSlot *
ExecMerge(ModifyTableContext *context, ResultRelInfo *resultRelInfo,
		  ItemPointer tupleid, HeapTuple oldtuple, bool canSetTag)
{
	TupleTableSlot *rslot = NULL;
	bool		matched;

	/*-----
	 * 如果我们处理的是 WHEN MATCHED 情况，tupleid 或 oldtuple 有效，具体取决于
	 * 结果关系是表还是视图。我们执行第一个通过了额外 WHEN MATCHED AND 限定条件
	 * 的动作。如果找到没有限定条件的动作，则执行该动作。
	 *
	 * 类似地，在 WHEN NOT MATCHED BY SOURCE 情况下，tupleid 或 oldtuple 有效，
	 * 我们按顺序查看给定的 WHEN NOT MATCHED BY SOURCE 动作，直到有一个通过。
	 * 这与 WHEN MATCHED 情况几乎相同，两种情况都由 ExecMergeMatched() 处理。
	 *
	 * 最后，在 WHEN NOT MATCHED [BY TARGET] 情况下，tupleid 和 oldtuple 都无效，
	 * 我们按顺序查看给定的 WHEN NOT MATCHED [BY TARGET] 动作，直到有一个通过。
	 *
	 * 当目标元组遭到并发更新/删除时，情况会变得有趣。这种并发更新/删除会在我们
	 * 执行 WHEN MATCHED 或 WHEN NOT MATCHED BY SOURCE 动作时被检测到。
	 *
	 * 并发更新可能会：
	 *
	 * 1. 修改目标元组，使得检查附属于 WHEN MATCHED 或 WHEN NOT MATCHED BY SOURCE
	 *    动作的任何额外限定条件的结果可能发生变化，但连接限定条件的结果不变。
	 *
	 *    在这种情况下，我们处理的仍是同一种匹配（MATCHED 或 NOT MATCHED BY
	 *    SOURCE）。我们从头重新检查同一动作列表，并选择第一个满足新目标元组的动作。
	 *
	 * 2. 在 WHEN MATCHED 情况下修改目标元组，使得连接限定条件不再通过，因此源元组
	 *    与目标元组不再匹配。
	 *
	 *    在这种情况下，我们现在处理的是 NOT MATCHED 情况，我们会同时处理
	 *    WHEN NOT MATCHED BY SOURCE 和 WHEN NOT MATCHED [BY TARGET] 动作。首先
	 *    ExecMergeMatched() 按顺序处理 WHEN NOT MATCHED BY SOURCE 动作列表直到
	 *    有一个通过，然后 ExecMergeNotMatched() 按顺序处理任何 WHEN NOT MATCHED
	 *    [BY TARGET] 动作直到有一个通过。因此我们可能会执行两个动作，每种各一个。
	 *
	 * 因此我们支持将 MATCHED 候选行变为 NOT MATCHED 行的并发更新。然而，我们
	 * 不尝试支持将 NOT MATCHED 行变为 MATCHED 行、或导致目标行匹配不同源行的情况。
	 *
	 * 并发删除会将 WHEN MATCHED 情况变为 WHEN NOT MATCHED [BY TARGET]。
	 *
	 * 只要目标元组仍然存在，ExecMergeMatched() 就会负责追踪更新链并重新查找符合
	 * 条件的 WHEN MATCHED 或 WHEN NOT MATCHED BY SOURCE 动作。如果目标元组被删除
	 * 或者并发更新导致连接限定条件失败，它会返回 false 的 matched 状态，而我们
	 * 调用 ExecMergeNotMatched()。鉴于 ExecMergeMatched() 总是通过追踪更新链
	 * 取得进展，且我们从不从 ExecMergeNotMatched() 切回 ExecMergeMatched()，
	 * 因此不存在活锁风险。
	 */
	matched = tupleid != NULL || oldtuple != NULL;
	if (matched)
		rslot = ExecMergeMatched(context, resultRelInfo, tupleid, oldtuple,
								 canSetTag, &matched);

	/*
	 * 处理 NOT MATCHED 情况（要么是来自连接的 NOT MATCHED 元组，要么是先前的
	 * MATCHED 元组但 ExecMergeMatched() 将 "matched" 设为 false，表明它不再匹配）。
	 */
	if (!matched)
	{
		/*
		 * 如果并发更新将 MATCHED 情况变为 NOT MATCHED 情况，且我们同时有
		 * WHEN NOT MATCHED BY SOURCE 和 WHEN NOT MATCHED [BY TARGET] 动作，并且存在
		 * RETURNING 子句，那么 ExecMergeMatched() 可能已经执行了一个
		 * WHEN NOT MATCHED BY SOURCE 动作并计算了要返回的行。如果如此，我们现在不能
		 * 执行 WHEN NOT MATCHED [BY TARGET] 动作，因此将其标记为待处理（将在下次调用
		 * ExecModifyTable() 时处理）。否则，现在直接处理该动作。
		 */
		if (rslot == NULL)
			rslot = ExecMergeNotMatched(context, resultRelInfo, canSetTag);
		else
			context->mtstate->mt_merge_pending_not_matched = context->planSlot;
	}

	return rslot;
}

/*
 * 根据连接限定条件是否满足，检查并执行第一个符合条件的 MATCHED 或
 * NOT MATCHED BY SOURCE 动作。如果目标关系是表，则当前目标元组由 tupleid
 * 标识；否则如果目标关系是视图，则 oldtuple 是来自该视图的当前目标元组。
 *
 * 我们从第一个 WHEN MATCHED 或 WHEN NOT MATCHED BY SOURCE 动作开始，检查
 * WHEN 限定条件（如果有）是否通过。如果第一个动作的 WHEN 限定条件未通过，
 * 我们检查第二个、第三个，依此类推。如果到达末尾仍未找到符合条件的动作，则
 * 返回 NULL。否则，执行该符合条件的动作并返回其 RETURNING 结果（如果有）
 * 或 NULL。
 *
 * 进入函数时，假定 "*matched" 为 true。如果检测到导致连接限定条件不再通过的
 * 并发更新或删除，我们将其设为 false，指示调用方应处理任何
 * NOT MATCHED [BY TARGET] 动作。
 *
 * 在并发更新之后，我们从第一个动作重新开始寻找要执行的新符合条件动作。如果
 * 连接限定条件最初通过，而并发更新导致它们不再通过，那么我们在重新开始（并将
 * "*matched" 设为 false）之前，会从 MATCHED 列表切换到 NOT MATCHED BY SOURCE
 * 动作列表。结果是我们可能会执行一个 WHEN NOT MATCHED BY SOURCE 动作，并将
 * "*matched" 设为 false，从而导致调用方也执行一个 WHEN NOT MATCHED [BY TARGET]
 * 动作。
 */
static TupleTableSlot *
ExecMergeMatched(ModifyTableContext *context, ResultRelInfo *resultRelInfo,
				 ItemPointer tupleid, HeapTuple oldtuple, bool canSetTag,
				 bool *matched)
{
	ModifyTableState *mtstate = context->mtstate;
	List	  **mergeActions = resultRelInfo->ri_MergeActions;
	ItemPointerData lockedtid;
	List	   *actionStates;
	TupleTableSlot *newslot = NULL;
	TupleTableSlot *rslot = NULL;
	EState	   *estate = context->estate;
	ExprContext *econtext = mtstate->ps.ps_ExprContext;
	bool		isNull;
	EPQState   *epqstate = &mtstate->mt_epqstate;
	ListCell   *l;

	/* 预期进入时 matched 为 true */
	Assert(*matched);

	/*
	 * 如果没有 WHEN MATCHED 或 WHEN NOT MATCHED BY SOURCE 动作，我们就完成了。
	 */
	if (mergeActions[MERGE_WHEN_MATCHED] == NIL &&
		mergeActions[MERGE_WHEN_NOT_MATCHED_BY_SOURCE] == NIL)
		return NULL;

	/*
	 * 使元组及任何所需的连接变量对 ExecQual 和 ExecProject 可用。目标表的现有元组
	 * 安装在 scantuple 中。仅在 MATCHED 或 NOT MATCHED BY SOURCE 元组以及
	 * UPDATE/DELETE 动作的情况下才需要该目标关系的槽。
	 */
	econtext->ecxt_scantuple = resultRelInfo->ri_oldTupleSlot;
	econtext->ecxt_innertuple = context->planSlot;
	econtext->ecxt_outertuple = NULL;

	/*
	 * 此例程仅对已匹配的目标行调用，因此我们要么拥有目标行的 tupleid，要么拥有
	 * 来自目标表 wholerow 垃圾属性的旧元组。
	 */
	Assert(tupleid != NULL || oldtuple != NULL);
	ItemPointerSetInvalid(&lockedtid);
	if (oldtuple != NULL)
	{
		Assert(!resultRelInfo->ri_needLockTagTuple);
		ExecForceStoreHeapTuple(oldtuple, resultRelInfo->ri_oldTupleSlot,
								false);
	}
	else
	{
		if (resultRelInfo->ri_needLockTagTuple)
		{
			/*
			 * 即使对于 CMD_DELETE、CMD_NOTHING 以及不匹配 mas_whenqual 的元组，这里
			 * 也会加锁。系统目录上的 MERGE 是次要用例，因此不费心优化那些情况。
			 */
			LockTuple(resultRelInfo->ri_RelationDesc, tupleid,
					  InplaceUpdateTupleLock);
			lockedtid = *tupleid;
		}
		if (!table_tuple_fetch_row_version(resultRelInfo->ri_RelationDesc,
										   tupleid,
										   SnapshotAny,
										   resultRelInfo->ri_oldTupleSlot))
			elog(ERROR, "failed to fetch the target tuple");
	}

	/*
	 * 测试连接条件。如果满足，执行 MATCHED 动作。否则，执行 NOT MATCHED BY
	 * SOURCE 动作。
	 *
	 * 请注意，如果没有 NOT MATCHED BY SOURCE 动作，此连接条件将为 NULL ---
	 * 参见 transform_MERGE_to_join()。在那种情况下，这里我们只需考虑 MATCHED 动作。
	 */
	if (ExecQual(resultRelInfo->ri_MergeJoinCondition, econtext))
		actionStates = mergeActions[MERGE_WHEN_MATCHED];
	else
		actionStates = mergeActions[MERGE_WHEN_NOT_MATCHED_BY_SOURCE];

lmerge_matched:

	foreach(l, actionStates)
	{
		MergeActionState *relaction = (MergeActionState *) lfirst(l);
		CmdType		commandType = relaction->mas_action->commandType;
		TM_Result	result;
		UpdateContext updateCxt = {0};

		/*
		 * 测试条件（如果有）。
		 *
		 * 在没有任何条件的情况下，我们无条件执行该动作（无需单独检查，因为如果
		 * 没有要求值的条件，ExecQual() 会返回 true）。
		 */
		if (!ExecQual(relaction->mas_whenqual, econtext))
			continue;

		/*
		 * 检查现有目标元组是否满足 UPDATE/DELETE RLS 策略的 USING 检查。如果这些
		 * 检查失败，我们抛出错误。
		 *
		 * UPDATE RLS 策略的 WITH CHECK 限定条件在 ExecUpdateAct() 中应用，因此我们
		 * 无需做任何特殊处理。
		 *
		 * 注意：我们必须在 WHEN 限定条件求值之后执行此操作，以便仅在策略相关时才检查。
		 */
		if (resultRelInfo->ri_WithCheckOptions && commandType != CMD_NOTHING)
		{
			ExecWithCheckOptions(commandType == CMD_UPDATE ?
								 WCO_RLS_MERGE_UPDATE_CHECK : WCO_RLS_MERGE_DELETE_CHECK,
								 resultRelInfo,
								 resultRelInfo->ri_oldTupleSlot,
								 context->mtstate->ps.state);
		}

		/* 执行声明的动作 */
		switch (commandType)
		{
			case CMD_UPDATE:

				/*
				 * 投影输出元组，并用它来更新表。我们不需要过滤掉垃圾属性，因为 UPDATE 动作
				 * 的目标列表中没有垃圾属性。
				 */
				newslot = ExecProject(relaction->mas_proj);

				mtstate->mt_merge_action = relaction;
				if (!ExecUpdatePrologue(context, resultRelInfo,
										tupleid, NULL, newslot, &result))
				{
					if (result == TM_Ok)
						goto out;	/* "什么也不做" */

					break;		/* 并发更新/删除 */
				}

				/* INSTEAD OF ROW UPDATE 触发器 */
				if (resultRelInfo->ri_TrigDesc &&
					resultRelInfo->ri_TrigDesc->trig_update_instead_row)
				{
					if (!ExecIRUpdateTriggers(estate, resultRelInfo,
											  oldtuple, newslot))
						goto out;	/* "什么也不做" */
				}
				else
				{
					/* 上面已检查 ri_needLockTagTuple */
					Assert(oldtuple == NULL);

					result = ExecUpdateAct(context, resultRelInfo, tupleid,
										   NULL, newslot, canSetTag,
										   &updateCxt);

					/*
					 * 与 ExecUpdate() 中一样，如果 ExecUpdateAct() 报告已执行跨分区更新，则
					 * 我们无其他事情可做 --- UPDATE 已被转换为一次 DELETE 和一次 INSERT，且我们
					 * 不得执行任何常规的更新后任务。此外，RETURNING 元组（如果有）已投影完毕，
					 * 因此可以直接返回它。
					 */
					if (updateCxt.crossPartUpdate)
					{
						mtstate->mt_merge_updated += 1;
						rslot = context->cpUpdateReturningSlot;
						goto out;
					}
				}

				if (result == TM_Ok)
				{
					ExecUpdateEpilogue(context, &updateCxt, resultRelInfo,
									   tupleid, NULL, newslot);
					mtstate->mt_merge_updated += 1;
				}
				break;

			case CMD_DELETE:
				mtstate->mt_merge_action = relaction;
				if (!ExecDeletePrologue(context, resultRelInfo, tupleid,
										NULL, NULL, &result))
				{
					if (result == TM_Ok)
						goto out;	/* "什么也不做" */

					break;		/* 并发更新/删除 */
				}

				/* INSTEAD OF ROW DELETE 触发器 */
				if (resultRelInfo->ri_TrigDesc &&
					resultRelInfo->ri_TrigDesc->trig_delete_instead_row)
				{
					if (!ExecIRDeleteTriggers(estate, resultRelInfo,
											  oldtuple))
						goto out;	/* "什么也不做" */
				}
				else
				{
					/* 上面已检查 ri_needLockTagTuple */
					Assert(oldtuple == NULL);

					result = ExecDeleteAct(context, resultRelInfo, tupleid,
										   false);
				}

				if (result == TM_Ok)
				{
					ExecDeleteEpilogue(context, resultRelInfo, tupleid, NULL,
									   false);
					mtstate->mt_merge_deleted += 1;
				}
				break;

			case CMD_NOTHING:
				/* 什么也不做总是可以的 */
				result = TM_Ok;
				break;

			default:
				elog(ERROR, "unknown action in MERGE WHEN clause");
		}

		switch (result)
		{
			case TM_Ok:
				/* 一切正常；执行最终动作 */
				if (canSetTag && commandType != CMD_NOTHING)
					(estate->es_processed)++;

				break;

			case TM_SelfModified:

				/*
				 * 目标元组已被当前命令或当前事务中更晚的命令更新或删除。前一种情况在 SQL
				 * 标准中对 MERGE 是明确禁止的，该标准坚持要求 MERGE 连接条件不得将目标行
				 * 连接到不止一个源行。
				 *
				 * 后一种情况出现在元组被 BEFORE 触发器中的命令、或者可能被查询中使用的
				 * 易失函数中的命令修改时。在这种情况下，我们不应该忽略 MERGE 动作，但继续
				 * 执行同样不安全。我们不想在保留基于其触发动作的同时丢弃原始 MERGE 动作；
				 * 在丢弃其触发更新的同时允许原始 MERGE 动作也不会更好。因此抛出错误是唯一
				 * 安全的做法。
				 */
				if (context->tmfd.cmax != estate->es_output_cid)
					ereport(ERROR,
							(errcode(ERRCODE_TRIGGERED_DATA_CHANGE_VIOLATION),
							 errmsg("tuple to be updated or deleted was already modified by an operation triggered by the current command"),
							 errhint("Consider using an AFTER trigger instead of a BEFORE trigger to propagate changes to other rows.")));

				if (TransactionIdIsCurrentTransactionId(context->tmfd.xmax))
					ereport(ERROR,
							(errcode(ERRCODE_CARDINALITY_VIOLATION),
					/* translator: %s is a SQL command name */
							 errmsg("%s command cannot affect row a second time",
									"MERGE"),
							 errhint("Ensure that not more than one source row matches any one target row.")));

				/* 这不应该发生 */
				elog(ERROR, "attempted to update or delete invisible tuple");
				break;

			case TM_Deleted:
				if (IsolationUsesXactSnapshot())
					ereport(ERROR,
							(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
							 errmsg("could not serialize access due to concurrent delete")));

				/*
				 * 如果元组已被删除，将 matched 设为 false，让调用方在
				 * NOT MATCHED [BY TARGET] 子句下处理它。
				 */
				*matched = false;
				goto out;

			case TM_Updated:
				{
					bool		was_matched;
					Relation	resultRelationDesc;
					TupleTableSlot *epqslot,
							   *inputslot;
					LockTupleMode lockmode;

					if (IsolationUsesXactSnapshot())
						ereport(ERROR,
								(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
								 errmsg("could not serialize access due to concurrent update")));

					/*
					 * 目标元组已被某个其他事务并发更新。如果我们当前正在处理 MATCHED 动作，
					 * 则使用元组的新版本调用 EvalPlanQual() 并重新检查连接限定条件，以检测从
					 * MATCHED 情况到 NOT MATCHED 情况的变化。如果我们已经在处理
					 * NOT MATCHED BY SOURCE 动作，则跳过此步骤（不能从 NOT MATCHED BY SOURCE
					 * 切换到 MATCHED）。
					 */
					was_matched = relaction->mas_action->matchKind == MERGE_WHEN_MATCHED;
					resultRelationDesc = resultRelInfo->ri_RelationDesc;
					lockmode = ExecUpdateLockMode(estate, resultRelInfo);

					if (was_matched)
						inputslot = EvalPlanQualSlot(epqstate, resultRelationDesc,
													 resultRelInfo->ri_RangeTableIndex);
					else
						inputslot = resultRelInfo->ri_oldTupleSlot;

					result = table_tuple_lock(resultRelationDesc, tupleid,
											  estate->es_snapshot,
											  inputslot, estate->es_output_cid,
											  lockmode, LockWaitBlock,
											  TUPLE_LOCK_FLAG_FIND_LAST_VERSION,
											  &context->tmfd);
					switch (result)
					{
						case TM_Ok:

							/*
							 * 如果元组被并发更新并迁移到另一个分区，当前的 MERGE 实现无法追踪。
							 * 也许有更好的方法来处理这种情况，但那需要识别元组移动到的关系，并将我们
							 * 当前的 resultRelInfo 设置为该关系。
							 */
							if (ItemPointerIndicatesMovedPartitions(tupleid))
								ereport(ERROR,
										(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
										 errmsg("tuple to be merged was already moved to another partition due to concurrent update")));

							/*
							 * 如果这是 MATCHED 情况，使用 EvalPlanQual() 重新检查连接条件。
							 */
							if (was_matched)
							{
								epqslot = EvalPlanQual(epqstate,
													   resultRelationDesc,
													   resultRelInfo->ri_RangeTableIndex,
													   inputslot);

								/*
								 * 如果子计划没有返回元组，那么我们一定是在处理连接条件已不再匹配的内连接。
								 * 这只有在不存在 NOT MATCHED 动作时才会发生，因此无其他事情可做。
								 */
								if (TupIsNull(epqslot))
									goto out;

								/*
								 * 如果我们从子计划得到 NULL ctid，则连接限定条件不再通过，我们切换到
								 * NOT MATCHED BY SOURCE 情况。
								 */
								(void) ExecGetJunkAttribute(epqslot,
															resultRelInfo->ri_RowIdAttNo,
															&isNull);
								if (isNull)
									*matched = false;

								/*
								 * 否则，重新检查连接限定条件，查看是否需要切换到 NOT MATCHED BY SOURCE 情况。
								 */
								if (resultRelInfo->ri_needLockTagTuple)
								{
									if (ItemPointerIsValid(&lockedtid))
										UnlockTuple(resultRelInfo->ri_RelationDesc, &lockedtid,
													InplaceUpdateTupleLock);
									LockTuple(resultRelInfo->ri_RelationDesc, tupleid,
											  InplaceUpdateTupleLock);
									lockedtid = *tupleid;
								}

								if (!table_tuple_fetch_row_version(resultRelationDesc,
																   tupleid,
																   SnapshotAny,
																   resultRelInfo->ri_oldTupleSlot))
									elog(ERROR, "failed to fetch the target tuple");

								if (*matched)
									*matched = ExecQual(resultRelInfo->ri_MergeJoinCondition,
														econtext);

								/* 如果需要，切换列表 */
								if (!*matched)
								{
									actionStates = mergeActions[MERGE_WHEN_NOT_MATCHED_BY_SOURCE];

									/*
									 * 如果我们同时有 NOT MATCHED BY SOURCE 和 NOT MATCHED BY TARGET 动作
									 * （源关系和目标关系之间的全连接），那么来自外部计划节点的单个先前已匹配
									 * 元组会被视为两个未匹配元组，就像它们一开始就没有匹配一样。因此，如果
									 * 我们正在对查询进行仪表监控，就必须调整外部计划节点的元组计数，以获得
									 * 正确的 "skipped" 行数 --- 参见 show_modifytable_info()。
									 */
									if (outerPlanState(mtstate)->instrument &&
										mergeActions[MERGE_WHEN_NOT_MATCHED_BY_SOURCE] &&
										mergeActions[MERGE_WHEN_NOT_MATCHED_BY_TARGET])
										InstrUpdateTupleCount(outerPlanState(mtstate)->instrument, 1.0);
								}
							}

							/*
							 * 循环回去并从头处理 MATCHED 或 NOT MATCHED BY SOURCE 动作。
							 */
							goto lmerge_matched;

						case TM_Deleted:

							/*
							 * 元组已被删除；告知调用方运行 NOT MATCHED [BY TARGET] 动作
							 */
							*matched = false;
							goto out;

						case TM_SelfModified:

							/*
							 * 当沿着另一会话更新的元组的更新链追踪，并到达已被当前命令或当前事务中
							 * 更晚命令更新或删除的元组时，可能会执行到这里。同上，这应当始终视为错误。
							 */
							if (context->tmfd.cmax != estate->es_output_cid)
								ereport(ERROR,
										(errcode(ERRCODE_TRIGGERED_DATA_CHANGE_VIOLATION),
										 errmsg("tuple to be updated or deleted was already modified by an operation triggered by the current command"),
										 errhint("Consider using an AFTER trigger instead of a BEFORE trigger to propagate changes to other rows.")));

							if (TransactionIdIsCurrentTransactionId(context->tmfd.xmax))
								ereport(ERROR,
										(errcode(ERRCODE_CARDINALITY_VIOLATION),
								/* translator: %s is a SQL command name */
										 errmsg("%s command cannot affect row a second time",
												"MERGE"),
										 errhint("Ensure that not more than one source row matches any one target row.")));

							/* 这不应该发生 */
							elog(ERROR, "attempted to update or delete invisible tuple");
							goto out;

						default:
							/* 参见 ExecDelete() 中的 table_tuple_lock 调用 */
							elog(ERROR, "unexpected table_tuple_lock status: %u",
								 result);
							goto out;
					}
				}

			case TM_Invisible:
			case TM_WouldBlock:
			case TM_BeingModified:
				/* 这些不应该出现 */
				elog(ERROR, "unexpected tuple operation result: %d", result);
				break;
		}

		/* 如果存在 RETURNING，则处理之 */
		if (resultRelInfo->ri_projectReturning)
		{
			switch (commandType)
			{
				case CMD_UPDATE:
					rslot = ExecProcessReturning(context,
												 resultRelInfo,
												 false,
												 resultRelInfo->ri_oldTupleSlot,
												 newslot,
												 context->planSlot);
					break;

				case CMD_DELETE:
					rslot = ExecProcessReturning(context,
												 resultRelInfo,
												 true,
												 resultRelInfo->ri_oldTupleSlot,
												 NULL,
												 context->planSlot);
					break;

				case CMD_NOTHING:
					break;

				default:
					elog(ERROR, "unrecognized commandType: %d",
						 (int) commandType);
			}
		}

		/*
		 * 我们已激活了其中一个 WHEN 子句，因此不再继续搜索。这是必需的行为，
		 * 而非优化。
		 */
		break;
	}

	/*
	 * 成功执行了一个动作，或者未找到符合条件的动作。
	 */
out:
	if (ItemPointerIsValid(&lockedtid))
		UnlockTuple(resultRelInfo->ri_RelationDesc, &lockedtid,
					InplaceUpdateTupleLock);
	return rslot;
}

/*
 * 执行第一个符合条件的 NOT MATCHED [BY TARGET] 动作。
 */
static TupleTableSlot *
ExecMergeNotMatched(ModifyTableContext *context, ResultRelInfo *resultRelInfo,
					bool canSetTag)
{
	ModifyTableState *mtstate = context->mtstate;
	ExprContext *econtext = mtstate->ps.ps_ExprContext;
	List	   *actionStates;
	TupleTableSlot *rslot = NULL;
	ListCell   *l;

	/*
	 * 对于 INSERT 动作，根关系的 merge 动作就足够了，因为 INSERT 的目标列表和
	 * WHEN 条件只能引用源关系，因此我们操作的是哪个结果关系无关紧要。
	 *
	 * XXX 这是否意味着对于分区表上的未匹配动作，我们可以避免创建 actionStates
	 * 的副本？
	 */
	actionStates = resultRelInfo->ri_MergeActions[MERGE_WHEN_NOT_MATCHED_BY_TARGET];

	/*
	 * 使源元组对 ExecQual 和 ExecProject 可用。我们不需要目标元组，因为 WHEN
	 * 限定条件和目标列表不能引用目标列。
	 */
	econtext->ecxt_scantuple = NULL;
	econtext->ecxt_innertuple = context->planSlot;
	econtext->ecxt_outertuple = NULL;

	foreach(l, actionStates)
	{
		MergeActionState *action = (MergeActionState *) lfirst(l);
		CmdType		commandType = action->mas_action->commandType;
		TupleTableSlot *newslot;

		/*
		 * 测试条件（如果有）。
		 *
		 * 在没有任何条件的情况下，我们无条件执行该动作（无需单独检查，因为如果
		 * 没有要求值的条件，ExecQual() 会返回 true）。
		 */
		if (!ExecQual(action->mas_whenqual, econtext))
			continue;

		/* 执行声明的动作 */
		switch (commandType)
		{
			case CMD_INSERT:

				/*
				 * 投影元组。对于分区表，投影已经构建为使用根表的描述符，因此这里我们不需要
				 * 映射元组。
				 */
				newslot = ExecProject(action->mas_proj);
				mtstate->mt_merge_action = action;

				rslot = ExecInsert(context, mtstate->rootResultRelInfo,
								   newslot, canSetTag, NULL, NULL);
				mtstate->mt_merge_inserted += 1;
				break;
			case CMD_NOTHING:
				/* 什么也不做 */
				break;
			default:
				elog(ERROR, "unknown action in MERGE WHEN NOT MATCHED clause");
		}

		/*
		 * 我们已激活了其中一个 WHEN 子句，因此不再继续搜索。这是必需的行为，
		 * 而非优化。
		 */
		break;
	}

	return rslot;
}

/*
 * 为执行 MERGE 初始化状态。
 */
void
ExecInitMerge(ModifyTableState *mtstate, EState *estate)
{
	List	   *mergeActionLists = mtstate->mt_mergeActionLists;
	List	   *mergeJoinConditions = mtstate->mt_mergeJoinConditions;
	ResultRelInfo *rootRelInfo = mtstate->rootResultRelInfo;
	ResultRelInfo *resultRelInfo;
	ExprContext *econtext;
	ListCell   *lc;
	int			i;

	if (mergeActionLists == NIL)
		return;

	mtstate->mt_merge_subcommands = 0;

	if (mtstate->ps.ps_ExprContext == NULL)
		ExecAssignExprContext(estate, &mtstate->ps);
	econtext = mtstate->ps.ps_ExprContext;

	/*
	 * 为 mergeActionList 中的每个动作创建一个 MergeActionState，并将其添加到
	 * 已匹配动作列表或未匹配动作列表中。
	 *
	 * 类似的逻辑出现在 ExecInitPartitionInfo() 中，因此如果更改这里的任何内容，
	 * 也请更改那里。
	 */
	i = 0;
	foreach(lc, mergeActionLists)
	{
		List	   *mergeActionList = lfirst(lc);
		Node	   *joinCondition;
		TupleDesc	relationDesc;
		ListCell   *l;

		joinCondition = (Node *) list_nth(mergeJoinConditions, i);
		resultRelInfo = mtstate->resultRelInfo + i;
		i++;
		relationDesc = RelationGetDescr(resultRelInfo->ri_RelationDesc);

		/* 为从该关系执行的 MERGE 获取操作初始化槽 */
		if (unlikely(!resultRelInfo->ri_projectNewInfoValid))
			ExecInitMergeTupleSlots(mtstate, resultRelInfo);

		/* 初始化用于连接条件检查的状态 */
		resultRelInfo->ri_MergeJoinCondition =
			ExecInitQual((List *) joinCondition, &mtstate->ps);

		foreach(l, mergeActionList)
		{
			MergeAction *action = (MergeAction *) lfirst(l);
			MergeActionState *action_state;
			TupleTableSlot *tgtslot;
			TupleDesc	tgtdesc;

			/*
			 * 为此关系构建动作 merge 状态。（对于分区，ExecInitPartitionInfo 中存在
			 * 等价代码。）
			 */
			action_state = makeNode(MergeActionState);
			action_state->mas_action = action;
			action_state->mas_whenqual = ExecInitQual((List *) action->qual,
													  &mtstate->ps);

			/*
			 * 我们创建三个列表 - 每个 MergeMatchKind 一个 - 并将 MergeActionState 放入
			 * 适当的列表中。
			 */
			resultRelInfo->ri_MergeActions[action->matchKind] =
				lappend(resultRelInfo->ri_MergeActions[action->matchKind],
						action_state);

			switch (action->commandType)
			{
				case CMD_INSERT:
					/* INSERT 动作总是使用 rootRelInfo */
					ExecCheckPlanOutput(rootRelInfo->ri_RelationDesc,
										action->targetList);

					/*
					 * 如果 MERGE 以分区表为目标，任何 INSERT 动作都必须通过它而不是子关系
					 * 进行路由。如果尚未完成，请为此初始化路由结构体和根表的 "new" 元组槽。
					 * 我们为所有关系准备的投影都使用根关系描述符，并以计划的根槽为目标。
					 * （这与我们在上面已检查过计划输出匹配根关系一致。）
					 */
					if (rootRelInfo->ri_RelationDesc->rd_rel->relkind ==
						RELKIND_PARTITIONED_TABLE)
					{
						if (mtstate->mt_partition_tuple_routing == NULL)
						{
							/*
							 * 如果尚未完成，为路由初始化 planstate。
							 *
							 * 请注意，该槽作为属于 ModifyTableState 的独立槽管理，因此第 2 个参数
							 * 传 NULL。
							 */
							mtstate->mt_root_tuple_slot =
								table_slot_create(rootRelInfo->ri_RelationDesc,
												  NULL);
							mtstate->mt_partition_tuple_routing =
								ExecSetupPartitionTupleRouting(estate,
															   rootRelInfo->ri_RelationDesc);
						}
						tgtslot = mtstate->mt_root_tuple_slot;
						tgtdesc = RelationGetDescr(rootRelInfo->ri_RelationDesc);
					}
					else
					{
						/*
						 * 如果 MERGE 以继承表为目标，我们插入到根表中，因此如果尚未完成，必须
						 * 初始化其 "new" 元组槽，并在投影中使用其关系描述符。
						 *
						 * 对于非继承表，rootRelInfo 和 resultRelInfo 是同一个，且 "new" 元组槽
						 * 应该已经初始化过了。
						 */
						if (rootRelInfo->ri_newTupleSlot == NULL)
							rootRelInfo->ri_newTupleSlot =
								table_slot_create(rootRelInfo->ri_RelationDesc,
												  &estate->es_tupleTable);

						tgtslot = rootRelInfo->ri_newTupleSlot;
						tgtdesc = RelationGetDescr(rootRelInfo->ri_RelationDesc);
					}

					action_state->mas_proj =
						ExecBuildProjectionInfo(action->targetList, econtext,
												tgtslot,
												&mtstate->ps,
												tgtdesc);

					mtstate->mt_merge_subcommands |= MERGE_INSERT;
					break;
				case CMD_UPDATE:
					action_state->mas_proj =
						ExecBuildUpdateProjection(action->targetList,
												  true,
												  action->updateColnos,
												  relationDesc,
												  econtext,
												  resultRelInfo->ri_newTupleSlot,
												  &mtstate->ps);
					mtstate->mt_merge_subcommands |= MERGE_UPDATE;
					break;
				case CMD_DELETE:
					mtstate->mt_merge_subcommands |= MERGE_DELETE;
					break;
				case CMD_NOTHING:
					break;
				default:
					elog(ERROR, "unknown action in MERGE WHEN clause");
					break;
			}
		}
	}

	/*
	 * 如果 MERGE 以继承表为目标，任何 INSERT 动作都将使用 rootRelInfo，而
	 * rootRelInfo 不会在 resultRelInfo 数组中。因此我们必须初始化其
	 * WITH CHECK OPTION 约束和 RETURNING 投影，就像 ExecInitModifyTable 为
	 * resultRelInfo 条目所做的那样。
	 *
	 * 请注意，规划器不会为根关系构建 withCheckOptionList 或 returningList，
	 * 但与 ExecInitPartitionInfo 中一样，我们可以使用第一个 resultRelInfo 条目
	 * 作为参考来计算根表的 attno。
	 */
	if (rootRelInfo != mtstate->resultRelInfo &&
		rootRelInfo->ri_RelationDesc->rd_rel->relkind != RELKIND_PARTITIONED_TABLE &&
		(mtstate->mt_merge_subcommands & MERGE_INSERT) != 0)
	{
		ModifyTable *node = (ModifyTable *) mtstate->ps.plan;
		Relation	rootRelation = rootRelInfo->ri_RelationDesc;
		Relation	firstResultRel = mtstate->resultRelInfo[0].ri_RelationDesc;
		int			firstVarno = mtstate->resultRelInfo[0].ri_RangeTableIndex;
		AttrMap    *part_attmap = NULL;
		bool		found_whole_row;

		if (node->withCheckOptionLists != NIL)
		{
			List	   *wcoList;
			List	   *wcoExprs = NIL;

			/* WCO 列表的数量应与结果关系数量相同 */
			Assert(list_length(node->withCheckOptionLists) ==
				   list_length(node->resultRelations));

			/*
			 * 使用第一个 WCO 列表作为参考。在最常见的情况下，这将对应于与 rootRelInfo
			 * 相同的关系，因此无需调整其 attno。
			 */
			wcoList = linitial(node->withCheckOptionLists);
			if (rootRelation != firstResultRel)
			{
				/* 将其中的任何 Var 转换为包含根表的 attno */
				part_attmap =
					build_attrmap_by_name(RelationGetDescr(rootRelation),
										  RelationGetDescr(firstResultRel),
										  false);

				wcoList = (List *)
					map_variable_attnos((Node *) wcoList,
										firstVarno, 0,
										part_attmap,
										RelationGetForm(rootRelation)->reltype,
										&found_whole_row);
			}

			foreach(lc, wcoList)
			{
				WithCheckOption *wco = lfirst_node(WithCheckOption, lc);
				ExprState  *wcoExpr = ExecInitQual(castNode(List, wco->qual),
												   &mtstate->ps);

				wcoExprs = lappend(wcoExprs, wcoExpr);
			}

			rootRelInfo->ri_WithCheckOptions = wcoList;
			rootRelInfo->ri_WithCheckOptionExprs = wcoExprs;
		}

		if (node->returningLists != NIL)
		{
			List	   *returningList;

			/* returning 列表的数量应与结果关系数量相同 */
			Assert(list_length(node->returningLists) ==
				   list_length(node->resultRelations));

			/*
			 * 使用第一个 returning 列表作为参考。在最常见的情况下，这将对应于与
			 * rootRelInfo 相同的关系，因此无需调整其 attno。
			 */
			returningList = linitial(node->returningLists);
			if (rootRelation != firstResultRel)
			{
				/* 将其中的任何 Var 转换为包含根表的 attno */
				if (part_attmap == NULL)
					part_attmap =
						build_attrmap_by_name(RelationGetDescr(rootRelation),
											  RelationGetDescr(firstResultRel),
											  false);

				returningList = (List *)
					map_variable_attnos((Node *) returningList,
										firstVarno, 0,
										part_attmap,
										RelationGetForm(rootRelation)->reltype,
										&found_whole_row);
			}
			rootRelInfo->ri_returningList = returningList;

			/* 初始化 RETURNING 投影 */
			rootRelInfo->ri_projectReturning =
				ExecBuildProjectionInfo(returningList, econtext,
										mtstate->ps.ps_ResultTupleSlot,
										&mtstate->ps,
										RelationGetDescr(rootRelation));
		}
	}
}

/*
 * 为任何 MERGE 动作初始化 ResultRelInfo 中的元组槽。
 *
 * 即使投影本身未在此处初始化，我们也会标记 'projectNewInfoValid'。
 */
void
ExecInitMergeTupleSlots(ModifyTableState *mtstate,
						ResultRelInfo *resultRelInfo)
{
	EState	   *estate = mtstate->ps.state;

	Assert(!resultRelInfo->ri_projectNewInfoValid);

	resultRelInfo->ri_oldTupleSlot =
		table_slot_create(resultRelInfo->ri_RelationDesc,
						  &estate->es_tupleTable);
	resultRelInfo->ri_newTupleSlot =
		table_slot_create(resultRelInfo->ri_RelationDesc,
						  &estate->es_tupleTable);
	resultRelInfo->ri_projectNewInfoValid = true;
}

/*
 * 处理 BEFORE EACH STATEMENT 触发器
 */
static void
fireBSTriggers(ModifyTableState *node)
{
	ModifyTable *plan = (ModifyTable *) node->ps.plan;
	ResultRelInfo *resultRelInfo = node->rootResultRelInfo;

	switch (node->operation)
	{
		case CMD_INSERT:
			ExecBSInsertTriggers(node->ps.state, resultRelInfo);
			if (plan->onConflictAction == ONCONFLICT_UPDATE)
				ExecBSUpdateTriggers(node->ps.state,
									 resultRelInfo);
			break;
		case CMD_UPDATE:
			ExecBSUpdateTriggers(node->ps.state, resultRelInfo);
			break;
		case CMD_DELETE:
			ExecBSDeleteTriggers(node->ps.state, resultRelInfo);
			break;
		case CMD_MERGE:
			if (node->mt_merge_subcommands & MERGE_INSERT)
				ExecBSInsertTriggers(node->ps.state, resultRelInfo);
			if (node->mt_merge_subcommands & MERGE_UPDATE)
				ExecBSUpdateTriggers(node->ps.state, resultRelInfo);
			if (node->mt_merge_subcommands & MERGE_DELETE)
				ExecBSDeleteTriggers(node->ps.state, resultRelInfo);
			break;
		default:
			elog(ERROR, "unknown operation");
			break;
	}
}

/*
 * 处理 AFTER EACH STATEMENT 触发器
 */
static void
fireASTriggers(ModifyTableState *node)
{
	ModifyTable *plan = (ModifyTable *) node->ps.plan;
	ResultRelInfo *resultRelInfo = node->rootResultRelInfo;

	switch (node->operation)
	{
		case CMD_INSERT:
			if (plan->onConflictAction == ONCONFLICT_UPDATE)
				ExecASUpdateTriggers(node->ps.state,
									 resultRelInfo,
									 node->mt_oc_transition_capture);
			ExecASInsertTriggers(node->ps.state, resultRelInfo,
								 node->mt_transition_capture);
			break;
		case CMD_UPDATE:
			ExecASUpdateTriggers(node->ps.state, resultRelInfo,
								 node->mt_transition_capture);
			break;
		case CMD_DELETE:
			ExecASDeleteTriggers(node->ps.state, resultRelInfo,
								 node->mt_transition_capture);
			break;
		case CMD_MERGE:
			if (node->mt_merge_subcommands & MERGE_DELETE)
				ExecASDeleteTriggers(node->ps.state, resultRelInfo,
									 node->mt_transition_capture);
			if (node->mt_merge_subcommands & MERGE_UPDATE)
				ExecASUpdateTriggers(node->ps.state, resultRelInfo,
									 node->mt_transition_capture);
			if (node->mt_merge_subcommands & MERGE_INSERT)
				ExecASInsertTriggers(node->ps.state, resultRelInfo,
									 node->mt_transition_capture);
			break;
		default:
			elog(ERROR, "unknown operation");
			break;
	}
}

/*
 * 设置用于为 AFTER 触发器收集过渡元组所需的状态。
 */
static void
ExecSetupTransitionCaptureState(ModifyTableState *mtstate, EState *estate)
{
	ModifyTable *plan = (ModifyTable *) mtstate->ps.plan;
	ResultRelInfo *targetRelInfo = mtstate->rootResultRelInfo;

	/* 检查直接作为目标的关系上是否存在过渡表。 */
	mtstate->mt_transition_capture =
		MakeTransitionCaptureState(targetRelInfo->ri_TrigDesc,
								   RelationGetRelid(targetRelInfo->ri_RelationDesc),
								   mtstate->operation);
	if (plan->operation == CMD_INSERT &&
		plan->onConflictAction == ONCONFLICT_UPDATE)
		mtstate->mt_oc_transition_capture =
			MakeTransitionCaptureState(targetRelInfo->ri_TrigDesc,
									   RelationGetRelid(targetRelInfo->ri_RelationDesc),
									   CMD_UPDATE);
}

/*
 * ExecPrepareTupleRouting --- 准备路由一个元组
 *
 * 确定 slot 中的元组应插入哪个分区，并在 *partRelInfo 中返回其 ResultRelInfo。
 * 返回值是一个保存该分区行类型元组的槽。
 *
 * 这还会根据选定的分区设置 mtstate 中的过渡表信息。
 */
static TupleTableSlot *
ExecPrepareTupleRouting(ModifyTableState *mtstate,
						EState *estate,
						PartitionTupleRouting *proute,
						ResultRelInfo *targetRelInfo,
						TupleTableSlot *slot,
						ResultRelInfo **partRelInfo)
{
	ResultRelInfo *partrel;
	TupleConversionMap *map;

	/*
	 * 查找目标分区的 ResultRelInfo。如果 ExecFindPartition 未为 'slot' 中的
	 * 元组找到有效分区，则会引发错误。如果找到的分区不是 INSERT 的有效目标，
	 * 也可能会引发错误。这是必需的，因为分区表到另一分区的 UPDATE 会变成
	 * DELETE+INSERT。
	 */
	partrel = ExecFindPartition(mtstate, targetRelInfo, proute, slot, estate);

	/*
	 * 如果正在捕获过渡元组，我们可能需要从分区行类型转换为根分区表的行类型。
	 * 但如果分区上没有可能更改元组的 BEFORE 触发器，我们可以直接记住原始未转换
	 * 的元组，以避免不必要的往返转换。
	 */
	if (mtstate->mt_transition_capture != NULL)
	{
		bool		has_before_insert_row_trig;

		has_before_insert_row_trig = (partrel->ri_TrigDesc &&
									  partrel->ri_TrigDesc->trig_insert_before_row);

		mtstate->mt_transition_capture->tcs_original_insert_tuple =
			!has_before_insert_row_trig ? slot : NULL;
	}

	/*
	 * 如果需要，转换元组。
	 */
	map = ExecGetRootToChildMap(partrel, estate);
	if (map != NULL)
	{
		TupleTableSlot *new_slot = partrel->ri_PartitionTupleSlot;

		slot = execute_attr_map_slot(map->attrMap, slot, new_slot);
	}

	*partRelInfo = partrel;
	return slot;
}

/* ----------------------------------------------------------------
 * 	   ExecModifyTable
 *
 * 		按需执行表修改，并在需要时返回 RETURNING 结果。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecModifyTable(PlanState *pstate)
{
	ModifyTableState *node = castNode(ModifyTableState, pstate);
	ModifyTableContext context;
	EState	   *estate = node->ps.state;
	CmdType		operation = node->operation;
	ResultRelInfo *resultRelInfo;
	PlanState  *subplanstate;
	TupleTableSlot *slot;
	TupleTableSlot *oldSlot;
	ItemPointerData tuple_ctid;
	HeapTupleData oldtupdata;
	HeapTuple	oldtuple;
	ItemPointer tupleid;
	bool		tuplock;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 在 EvalPlanQual 期间绝不应该调用此函数；我们本应向 EvalPlanQual 传递一个
	 * 子计划树。使用运行时测试而不仅仅是 Assert，因为此条件在测试中很容易被
	 * 遗漏。（注意：尽管 ModifyTable 不应在 EvalPlanQual 操作内执行，但我们
	 * 确实必须允许它被初始化和关闭，以防它位于 CTE 子计划内。因此该测试必须
	 * 放在这里，而不是放在 ExecInitModifyTable 中。）
	 */
	if (estate->es_epq_active != NULL)
		elog(ERROR, "ModifyTable should not be called during EvalPlanQual");

	/*
	 * 如果我们已完成处理，不要尝试做更多操作。我们需要这个测试，因为
	 * ExecPostprocessPlan 可能会额外调用我们一次，而我们的子计划节点不一定
	 * 能经受得住被额外调用。
	 */
	if (node->mt_done)
		return NULL;

	/*
	 * 首次调用时，在继续之前触发 BEFORE STATEMENT 触发器。
	 */
	if (node->fireBSTriggers)
	{
		fireBSTriggers(node);
		node->fireBSTriggers = false;
	}

	/* 预加载局部变量 */
	resultRelInfo = node->resultRelInfo + node->mt_lastResultIndex;
	subplanstate = outerPlanState(node);

	/* 设置全局上下文 */
	context.mtstate = node;
	context.epqstate = &node->mt_epqstate;
	context.estate = estate;

	/*
	 * 从子计划获取行，并为每一行执行所需的表修改。
	 */
	for (;;)
	{
		/*
		 * 重置每输出元组 exprcontext。这是必需的，因为触发器预期使用该上下文作为
		 * 工作区。不过，在计划顶层下方这样做有点丑陋。我们稍后可能需要重新考虑这一点。
		 */
		ResetPerTupleExprContext(estate);

		/*
		 * 重置用于处理 on conflict 和 returning 子句的每元组内存上下文，以释放上一
		 * 周期中分配的所有表达式求值存储空间。
		 */
		if (pstate->ps_ExprContext)
			ResetExprContext(pstate->ps_ExprContext);

		/*
		 * 如果有待处理的 MERGE ... WHEN NOT MATCHED [BY TARGET] 动作要执行，
		 * 现在就执行 --- 参见 ExecMerge() 中的注释。
		 */
		if (node->mt_merge_pending_not_matched != NULL)
		{
			context.planSlot = node->mt_merge_pending_not_matched;
			context.cpDeletedSlot = NULL;

			slot = ExecMergeNotMatched(&context, node->resultRelInfo,
									   node->canSetTag);

			/* 清除待处理动作 */
			node->mt_merge_pending_not_matched = NULL;

			/*
			 * 如果获得了 RETURNING 结果，将其返回给调用方。我们将在下次调用时继续工作。
			 */
			if (slot)
				return slot;

			continue;			/* 继续处理下一个元组 */
		}

		/* 从子计划获取下一行 */
		context.planSlot = ExecProcNode(subplanstate);
		context.cpDeletedSlot = NULL;

		/* 没有更多元组要处理了？ */
		if (TupIsNull(context.planSlot))
			break;

		/*
		 * 当存在多个结果关系时，每个元组包含一个垃圾列，给出它所来自关系的 OID。
		 * 提取它并选择正确的结果关系。
		 */
		if (AttributeNumberIsValid(node->mt_resultOidAttno))
		{
			Datum		datum;
			bool		isNull;
			Oid			resultoid;

			datum = ExecGetJunkAttribute(context.planSlot, node->mt_resultOidAttno,
										 &isNull);
			if (isNull)
			{
				/*
				 * 对于 MERGE 以外的命令，tableoid 为 InvalidOid 的任何元组都是错误。对于
				 * MERGE，我们可能需要将其作为 WHEN NOT MATCHED 子句（如果有）来处理，
				 * 因此这样做。
				 *
				 * 请注意，我们使用的是节点的顶层 resultRelInfo，而不是任何特定分区的。
				 */
				if (operation == CMD_MERGE)
				{
					EvalPlanQualSetSlot(&node->mt_epqstate, context.planSlot);

					slot = ExecMerge(&context, node->resultRelInfo,
									 NULL, NULL, node->canSetTag);

					/*
					 * 如果获得了 RETURNING 结果，将其返回给调用方。我们将在下次调用时继续工作。
					 */
					if (slot)
						return slot;

					continue;	/* 继续处理下一个元组 */
				}

				elog(ERROR, "tableoid is NULL");
			}
			resultoid = DatumGetObjectId(datum);

			/* 如果与上次不同，我们需要定位该关系 */
			if (resultoid != node->mt_lastResultOid)
				resultRelInfo = ExecLookupResultRelByOid(node, resultoid,
														 false, true);
		}

		/*
		 * 如果 resultRelInfo->ri_usesFdwDirectModify 为 true，我们在这里唯一需要
		 * 做的就是计算 RETURNING 表达式。
		 */
		if (resultRelInfo->ri_usesFdwDirectModify)
		{
			Assert(resultRelInfo->ri_projectReturning);

			/*
			 * 包含实际插入、更新或删除数据的扫描槽已经由 IterateDirectModify 提供给
			 * ExecProcessReturning，因此无需在此处提供。不需要单独的旧槽和新槽，因为
			 * 如果 RETURNING 列表引用 OLD/NEW 值，则会禁用直接修改。
			 */
			Assert((resultRelInfo->ri_projectReturning->pi_state.flags & EEO_FLAG_HAS_OLD) == 0 &&
				   (resultRelInfo->ri_projectReturning->pi_state.flags & EEO_FLAG_HAS_NEW) == 0);

			slot = ExecProcessReturning(&context, resultRelInfo,
										operation == CMD_DELETE,
										NULL, NULL, context.planSlot);

			return slot;
		}

		EvalPlanQualSetSlot(&node->mt_epqstate, context.planSlot);
		slot = context.planSlot;

		tupleid = NULL;
		oldtuple = NULL;

		/*
		 * 对于 UPDATE/DELETE/MERGE，获取要更新/删除/合并的元组的行标识信息。对于
		 * 堆关系，那是一个 TID；否则我们可能有一个完整携带旧元组的 wholerow 垃圾
		 * 属性。这需要与 ExecInitModifyTable 中设置 ri_RowIdAttNo 的部分保持一致。
		 */
		if (operation == CMD_UPDATE || operation == CMD_DELETE ||
			operation == CMD_MERGE)
		{
			char		relkind;
			Datum		datum;
			bool		isNull;

			relkind = resultRelInfo->ri_RelationDesc->rd_rel->relkind;
			if (relkind == RELKIND_RELATION ||
				relkind == RELKIND_MATVIEW ||
				relkind == RELKIND_PARTITIONED_TABLE)
			{
				/*
				 * ri_RowIdAttNo 引用一个 ctid 属性。参见 ExecInitModifyTable() 中的注释。
				 */
				Assert(AttributeNumberIsValid(resultRelInfo->ri_RowIdAttNo) ||
					   relkind == RELKIND_PARTITIONED_TABLE);
				datum = ExecGetJunkAttribute(slot,
											 resultRelInfo->ri_RowIdAttNo,
											 &isNull);

				/*
				 * 对于 MERGE 以外的命令，行标识符为 NULL 的任何元组都是错误。对于 MERGE，
				 * 我们可能需要将其作为 WHEN NOT MATCHED 子句（如果有）来处理，因此这样做。
				 *
				 * 请注意，我们使用的是节点的顶层 resultRelInfo，而不是任何特定分区的。
				 */
				if (isNull)
				{
					if (operation == CMD_MERGE)
					{
						EvalPlanQualSetSlot(&node->mt_epqstate, context.planSlot);

						slot = ExecMerge(&context, node->resultRelInfo,
										 NULL, NULL, node->canSetTag);

						/*
						 * 如果获得了 RETURNING 结果，将其返回给调用方。我们将在下次调用时继续工作。
						 */
						if (slot)
							return slot;

						continue;	/* 继续处理下一个元组 */
					}

					elog(ERROR, "ctid is NULL");
				}

				tupleid = (ItemPointer) DatumGetPointer(datum);
				tuple_ctid = *tupleid;	/* 确保不要释放 ctid！ */
				tupleid = &tuple_ctid;
			}

			/*
			 * 当 wholerow 属性可用时，用它来重建旧的关系元组。旧元组用于以下一个或
			 * 两个目的：1) 作为行级触发器的 OLD 元组；2) 为 UPDATE 的 NEW 元组提供
			 * 所有未变更列的值，因为子计划不会生成目标表的所有列。
			 *
			 * 请注意，wholerow 属性不携带系统列，因此外部表触发器看不到这些系统列，
			 * 只不过我们在这里知道足够的信息来设置 t_tableOid。与此完全独立的是，FDW
			 * 可能会获取它自己的垃圾属性来标识行。
			 *
			 * 其他相关的 relkind（目前仅限于视图）总是具有 wholerow 属性。
			 */
			else if (AttributeNumberIsValid(resultRelInfo->ri_RowIdAttNo))
			{
				datum = ExecGetJunkAttribute(slot,
											 resultRelInfo->ri_RowIdAttNo,
											 &isNull);

				/*
				 * 对于 MERGE 以外的命令，行标识符为 NULL 的任何元组都是错误。对于 MERGE，
				 * 我们可能需要将其作为 WHEN NOT MATCHED 子句（如果有）来处理，因此这样做。
				 *
				 * 请注意，我们使用的是节点的顶层 resultRelInfo，而不是任何特定分区的。
				 */
				if (isNull)
				{
					if (operation == CMD_MERGE)
					{
						EvalPlanQualSetSlot(&node->mt_epqstate, context.planSlot);

						slot = ExecMerge(&context, node->resultRelInfo,
										 NULL, NULL, node->canSetTag);

						/*
						 * 如果获得了 RETURNING 结果，将其返回给调用方。我们将在下次调用时继续工作。
						 */
						if (slot)
							return slot;

						continue;	/* 继续处理下一个元组 */
					}

					elog(ERROR, "wholerow is NULL");
				}

				oldtupdata.t_data = DatumGetHeapTupleHeader(datum);
				oldtupdata.t_len =
					HeapTupleHeaderGetDatumLength(oldtupdata.t_data);
				ItemPointerSetInvalid(&(oldtupdata.t_self));
				/* 历史上，视图触发器看到的是无效的 t_tableOid。 */
				oldtupdata.t_tableOid =
					(relkind == RELKIND_VIEW) ? InvalidOid :
					RelationGetRelid(resultRelInfo->ri_RelationDesc);

				oldtuple = &oldtupdata;
			}
			else
			{
				/* 只允许外部表省略行 ID 属性 */
				Assert(relkind == RELKIND_FOREIGN_TABLE);
			}
		}

		switch (operation)
		{
			case CMD_INSERT:
				/* 如果是首次处理该表，则初始化投影信息 */
				if (unlikely(!resultRelInfo->ri_projectNewInfoValid))
					ExecInitInsertProjection(node, resultRelInfo);
				slot = ExecGetInsertNewTuple(resultRelInfo, context.planSlot);
				slot = ExecInsert(&context, resultRelInfo, slot,
								  node->canSetTag, NULL, NULL);
				break;

			case CMD_UPDATE:
				tuplock = false;

				/* 如果是首次处理该表，则初始化投影信息 */
				if (unlikely(!resultRelInfo->ri_projectNewInfoValid))
					ExecInitUpdateProjection(node, resultRelInfo);

				/*
				 * 通过将计划的输出元组与正在更新的旧元组组合来生成新元组。
				 */
				oldSlot = resultRelInfo->ri_oldTupleSlot;
				if (oldtuple != NULL)
				{
					Assert(!resultRelInfo->ri_needLockTagTuple);
					/* 将 wholerow 垃圾属性用作旧元组。 */
					ExecForceStoreHeapTuple(oldtuple, oldSlot, false);
				}
				else
				{
					/* 获取旧元组的最新版本。 */
					Relation	relation = resultRelInfo->ri_RelationDesc;

					if (resultRelInfo->ri_needLockTagTuple)
					{
						LockTuple(relation, tupleid, InplaceUpdateTupleLock);
						tuplock = true;
					}
					if (!table_tuple_fetch_row_version(relation, tupleid,
													   SnapshotAny,
													   oldSlot))
						elog(ERROR, "failed to fetch tuple being updated");
				}
				slot = ExecGetUpdateNewTuple(resultRelInfo, context.planSlot,
											 oldSlot);

				/* 现在应用更新。 */
				slot = ExecUpdate(&context, resultRelInfo, tupleid, oldtuple,
								  oldSlot, slot, node->canSetTag);
				if (tuplock)
					UnlockTuple(resultRelInfo->ri_RelationDesc, tupleid,
								InplaceUpdateTupleLock);
				break;

			case CMD_DELETE:
				slot = ExecDelete(&context, resultRelInfo, tupleid, oldtuple,
								  true, false, node->canSetTag, NULL, NULL, NULL);
				break;

			case CMD_MERGE:
				slot = ExecMerge(&context, resultRelInfo, tupleid, oldtuple,
								 node->canSetTag);
				break;

			default:
				elog(ERROR, "unknown operation");
				break;
		}

		/*
		 * 如果获得了 RETURNING 结果，将其返回给调用方。我们将在下次调用时继续工作。
		 */
		if (slot)
			return slot;
	}

	/*
	 * 插入批量插入中剩余的元组。
	 */
	if (estate->es_insert_pending_result_relations != NIL)
		ExecPendingInserts(estate);

	/*
	 * 已完成，但在退出之前触发 AFTER STATEMENT 触发器。
	 */
	fireASTriggers(node);

	node->mt_done = true;

	return NULL;
}

/*
 * ExecLookupResultRelByOid
 * 		如果具有给定 OID 的表属于给定 ModifyTable 节点要更新的结果关系，
 * 		则返回其 ResultRelInfo。
 *
 * 如果未找到：当 missing_ok 为 true 时返回 NULL，否则引发错误。
 *
 * 如果 update_cache 为 true，则在查找成功后更新节点的单元素缓存。
 * 只有 ExecModifyTable 可以对此参数传 true。
 */
ResultRelInfo *
ExecLookupResultRelByOid(ModifyTableState *node, Oid resultoid,
						 bool missing_ok, bool update_cache)
{
	if (node->mt_resultOidHash)
	{
		/* 使用预构建的哈希表定位关系 */
		MTTargetRelLookup *mtlookup;

		mtlookup = (MTTargetRelLookup *)
			hash_search(node->mt_resultOidHash, &resultoid, HASH_FIND, NULL);
		if (mtlookup)
		{
			if (update_cache)
			{
				node->mt_lastResultOid = resultoid;
				node->mt_lastResultIndex = mtlookup->relationIndex;
			}
			return node->resultRelInfo + mtlookup->relationIndex;
		}
	}
	else
	{
		/* 目标关系很少时，直接搜索 ResultRelInfo 数组 */
		for (int ndx = 0; ndx < node->mt_nrels; ndx++)
		{
			ResultRelInfo *rInfo = node->resultRelInfo + ndx;

			if (RelationGetRelid(rInfo->ri_RelationDesc) == resultoid)
			{
				if (update_cache)
				{
					node->mt_lastResultOid = resultoid;
					node->mt_lastResultIndex = ndx;
				}
				return rInfo;
			}
		}
	}

	if (!missing_ok)
		elog(ERROR, "incorrect result relation OID %u", resultoid);
	return NULL;
}

/* ----------------------------------------------------------------
 * 		ExecInitModifyTable
 * ----------------------------------------------------------------
 */
ModifyTableState *
ExecInitModifyTable(ModifyTable *node, EState *estate, int eflags)
{
	ModifyTableState *mtstate;
	Plan	   *subplan = outerPlan(node);
	CmdType		operation = node->operation;
	int			total_nrels = list_length(node->resultRelations);
	int			nrels;
	List	   *resultRelations = NIL;
	List	   *withCheckOptionLists = NIL;
	List	   *returningLists = NIL;
	List	   *updateColnosLists = NIL;
	List	   *mergeActionLists = NIL;
	List	   *mergeJoinConditions = NIL;
	List	   *fdwPrivLists = NIL;
	Bitmapset  *fdwDirectModifyPlans = NULL;
	ResultRelInfo *resultRelInfo;
	List	   *arowmarks;
	ListCell   *l;
	int			i;
	Relation	rel;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 仅对未被剪枝的关系初始化其 ResultRelInfo 结构体以及其他字段（如
	 * withCheckOptions 等）。
	 *
	 * 注意：我们必须避免剪枝掉每一个结果关系。这对 MERGE 很重要，因为即使
	 * 每一个结果关系都已从子计划中剪枝，仍可能存在 NOT MATCHED 行，对于这些
	 * 行可能仍有 INSERT 动作需要执行。为了允许找到这些动作，必须至少保留一个
	 * 结果关系。此外，当插入到分区表时，ExecInitPartitionInfo() 需要一个
	 * ResultRelInfo 结构体作为构建目标分区 ResultRelInfo 的参考。无论哪种情况，
	 * 保留哪个结果关系无关紧要，因此如果所有其他结果关系都已被剪枝，我们只需
	 * 保留第一个。另请参见 ExecDoInitialPruning()，它确保这第一个结果关系
	 * 已被锁定。
	 */
	i = 0;
	foreach(l, node->resultRelations)
	{
		Index		rti = lfirst_int(l);
		bool		keep_rel;

		keep_rel = bms_is_member(rti, estate->es_unpruned_relids);
		if (!keep_rel && i == total_nrels - 1 && resultRelations == NIL)
		{
			/* 所有结果关系均已剪枝；保留第一个 */
			keep_rel = true;
			rti = linitial_int(node->resultRelations);
			i = 0;
		}

		if (keep_rel)
		{
			List	   *fdwPrivList = (List *) list_nth(node->fdwPrivLists, i);

			resultRelations = lappend_int(resultRelations, rti);
			if (node->withCheckOptionLists)
			{
				List	   *withCheckOptions = list_nth_node(List,
															 node->withCheckOptionLists,
															 i);

				withCheckOptionLists = lappend(withCheckOptionLists, withCheckOptions);
			}
			if (node->returningLists)
			{
				List	   *returningList = list_nth_node(List,
														  node->returningLists,
														  i);

				returningLists = lappend(returningLists, returningList);
			}
			if (node->updateColnosLists)
			{
				List	   *updateColnosList = list_nth(node->updateColnosLists, i);

				updateColnosLists = lappend(updateColnosLists, updateColnosList);
			}
			if (node->mergeActionLists)
			{
				List	   *mergeActionList = list_nth(node->mergeActionLists, i);

				mergeActionLists = lappend(mergeActionLists, mergeActionList);
			}
			if (node->mergeJoinConditions)
			{
				List	   *mergeJoinCondition = list_nth(node->mergeJoinConditions, i);

				mergeJoinConditions = lappend(mergeJoinConditions, mergeJoinCondition);
			}

			/*
			 * fdwPrivLists/fdwDirectModifyPlans 被重新索引以匹配 resultRelations
			 */
			fdwPrivLists = lappend(fdwPrivLists, fdwPrivList);
			if (bms_is_member(i, node->fdwDirectModifyPlans))
			{
				int			new_index = list_length(resultRelations) - 1;

				fdwDirectModifyPlans = bms_add_member(fdwDirectModifyPlans,
													  new_index);
			}
		}
		i++;
	}
	nrels = list_length(resultRelations);
	Assert(nrels > 0);

	/*
	 * 创建状态结构体
	 */
	mtstate = makeNode(ModifyTableState);
	mtstate->ps.plan = (Plan *) node;
	mtstate->ps.state = estate;
	mtstate->ps.ExecProcNode = ExecModifyTable;

	mtstate->operation = operation;
	mtstate->canSetTag = node->canSetTag;
	mtstate->mt_done = false;

	mtstate->mt_nrels = nrels;
	mtstate->resultRelInfo = palloc_array(ResultRelInfo, nrels);

	mtstate->mt_merge_pending_not_matched = NULL;
	mtstate->mt_merge_inserted = 0;
	mtstate->mt_merge_updated = 0;
	mtstate->mt_merge_deleted = 0;
	mtstate->mt_updateColnosLists = updateColnosLists;
	mtstate->mt_mergeActionLists = mergeActionLists;
	mtstate->mt_mergeJoinConditions = mergeJoinConditions;
	mtstate->mt_fdwPrivLists = fdwPrivLists;

	/*----------
	 * 解析目标关系。它与以下关系相同：
	 *
	 * - 我们将为其触发 FOR STATEMENT 触发器的关系，
	 * - 所有捕获的过渡元组必须转换为其元组格式的关系，以及
	 * - 用于元组路由的根分区表。
	 *
	 * 如果是分区表或继承表，根分区或 appendrel 的 RTE 不会出现在计划的其他
	 * 地方，其 RT 索引显式在 node->rootRelation 中给出。否则，目标关系是
	 * node->resultRelations 列表中的唯一关系，而且由于它永远不可能被剪枝，
	 * 它也会在上面构造的 resultRelations 列表中。
	 * ----------
	 */
	if (node->rootRelation > 0)
	{
		Assert(bms_is_member(node->rootRelation, estate->es_unpruned_relids));
		mtstate->rootResultRelInfo = makeNode(ResultRelInfo);
		ExecInitResultRelation(estate, mtstate->rootResultRelInfo,
							   node->rootRelation);
	}
	else
	{
		Assert(list_length(node->resultRelations) == 1);
		Assert(list_length(resultRelations) == 1);
		mtstate->rootResultRelInfo = mtstate->resultRelInfo;
		ExecInitResultRelation(estate, mtstate->resultRelInfo,
							   linitial_int(resultRelations));
	}

	/* 暂时使用哑子计划数据设置 epqstate */
	EvalPlanQualInit(&mtstate->mt_epqstate, estate, NULL, NIL,
					 node->epqParam, resultRelations);
	mtstate->fireBSTriggers = true;

	/*
	 * 构建用于收集过渡元组的状态。这需要拥有有效的触发器查询上下文，因此在
	 * 仅 explain 模式下跳过它。
	 */
	if (!(eflags & EXEC_FLAG_EXPLAIN_ONLY))
		ExecSetupTransitionCaptureState(mtstate, estate);

	/*
	 * 打开所有结果关系并初始化 ResultRelInfo 结构体。（但如果根关系是该数组
	 * 的一部分，则已在上面初始化过了。）我们必须在初始化子计划之前完成此操作，
	 * 因为直接修改的 FDW 预期它们的 ResultRelInfo 已经可用。
	 */
	resultRelInfo = mtstate->resultRelInfo;
	i = 0;
	foreach(l, resultRelations)
	{
		Index		resultRelation = lfirst_int(l);
		List	   *mergeActions = NIL;

		if (mergeActionLists)
			mergeActions = list_nth(mergeActionLists, i);

		if (resultRelInfo != mtstate->rootResultRelInfo)
		{
			ExecInitResultRelation(estate, resultRelInfo, resultRelation);

			/*
			 * 对于子结果关系，存储根结果关系指针。这样做是为了方便那些想要查看查询
			 * 原始目标关系但手头没有 mtstate 的地方。
			 */
			resultRelInfo->ri_RootResultRelInfo = mtstate->rootResultRelInfo;
		}

		/* 初始化 usesFdwDirectModify 标志 */
		resultRelInfo->ri_usesFdwDirectModify =
			bms_is_member(i, fdwDirectModifyPlans);

		/*
		 * 验证结果关系是当前操作的有效目标
		 */
		CheckValidResultRel(resultRelInfo, operation, node->onConflictAction,
							mergeActions);

		resultRelInfo++;
		i++;
	}

	/*
	 * 现在可以初始化子计划了。
	 */
	outerPlanState(mtstate) = ExecInitNode(subplan, estate, eflags);

	/*
	 * 执行额外的每结果关系初始化。
	 */
	for (i = 0; i < nrels; i++)
	{
		resultRelInfo = &mtstate->resultRelInfo[i];

		/* 让 FDW 为外部表结果关系自行初始化 */
		if (!resultRelInfo->ri_usesFdwDirectModify &&
			resultRelInfo->ri_FdwRoutine != NULL &&
			resultRelInfo->ri_FdwRoutine->BeginForeignModify != NULL)
		{
			List	   *fdw_private = (List *) list_nth(fdwPrivLists, i);

			resultRelInfo->ri_FdwRoutine->BeginForeignModify(mtstate,
															 resultRelInfo,
															 fdw_private,
															 i,
															 eflags);
		}

		/*
		 * 对于 UPDATE/DELETE/MERGE，现在查找适当的垃圾属性，根据 relkind 的不同，
		 * 它要么是 'ctid' 要么是 'wholerow' 属性。对于外部表，FDW 可能已创建了
		 * 额外的垃圾属性，但那些与我们无关。
		 */
		if (operation == CMD_UPDATE || operation == CMD_DELETE ||
			operation == CMD_MERGE)
		{
			char		relkind;

			relkind = resultRelInfo->ri_RelationDesc->rd_rel->relkind;
			if (relkind == RELKIND_RELATION ||
				relkind == RELKIND_MATVIEW ||
				relkind == RELKIND_PARTITIONED_TABLE)
			{
				resultRelInfo->ri_RowIdAttNo =
					ExecFindJunkAttributeInTlist(subplan->targetlist, "ctid");

				/*
				 * 对于堆关系，必须存在 ctid 垃圾属性。分区表仅当所有叶分区都已被剪枝时
				 * 才会出现在这里；在这种情况下不会产生任何行，且不需要 ctid。
				 */
				if (relkind == RELKIND_PARTITIONED_TABLE)
					Assert(nrels == 1);
				else if (!AttributeNumberIsValid(resultRelInfo->ri_RowIdAttNo))
					elog(ERROR, "could not find junk ctid column");
			}
			else if (relkind == RELKIND_FOREIGN_TABLE)
			{
				/*
				 * 目前我们不支持在外部表上使用 MERGE。（这有问题，因为该实现使用 CTID。）
				 */
				Assert(operation != CMD_MERGE);

				/*
				 * 当存在行级触发器时，应该有 wholerow 属性。在 UPDATE 和 MERGE 中我们也
				 * 要求它存在，以便我们能够获取未变更列的值。
				 */
				resultRelInfo->ri_RowIdAttNo =
					ExecFindJunkAttributeInTlist(subplan->targetlist,
												 "wholerow");
				if ((mtstate->operation == CMD_UPDATE || mtstate->operation == CMD_MERGE) &&
					!AttributeNumberIsValid(resultRelInfo->ri_RowIdAttNo))
					elog(ERROR, "could not find junk wholerow column");
			}
			else
			{
				/* 其他有效的目标 relkind 必须提供 wholerow */
				resultRelInfo->ri_RowIdAttNo =
					ExecFindJunkAttributeInTlist(subplan->targetlist,
												 "wholerow");
				if (!AttributeNumberIsValid(resultRelInfo->ri_RowIdAttNo))
					elog(ERROR, "could not find junk wholerow column");
			}
		}
	}

	/*
	 * 如果这是继承的 update/delete/merge，子计划的目标列表中将存在名为
	 * "tableoid" 的垃圾属性。它将用于标识要更新/删除/合并的给定元组对应的
	 * 结果关系。
	 */
	mtstate->mt_resultOidAttno =
		ExecFindJunkAttributeInTlist(subplan->targetlist, "tableoid");
	Assert(AttributeNumberIsValid(mtstate->mt_resultOidAttno) || total_nrels == 1);
	mtstate->mt_lastResultOid = InvalidOid; /* 在首个元组时强制查找 */
	mtstate->mt_lastResultIndex = 0;	/* 如果没有这样的属性则必须为 0 */

	/* 获取根目标关系 */
	rel = mtstate->rootResultRelInfo->ri_RelationDesc;

	/*
	 * 如果是分区 INSERT，则为元组路由构建状态。UPDATE 或 MERGE 可能也需要它，
	 * 但仅当它实际在分区之间移动元组时才需要；那种情况下由
	 * ExecCrossPartitionUpdate 完成设置。
	 */
	if (rel->rd_rel->relkind == RELKIND_PARTITIONED_TABLE &&
		operation == CMD_INSERT)
		mtstate->mt_partition_tuple_routing =
			ExecSetupPartitionTupleRouting(estate, rel);

	/*
	 * 如果需要，初始化任何 WITH CHECK OPTION 约束。
	 */
	resultRelInfo = mtstate->resultRelInfo;
	foreach(l, withCheckOptionLists)
	{
		List	   *wcoList = (List *) lfirst(l);
		List	   *wcoExprs = NIL;
		ListCell   *ll;

		foreach(ll, wcoList)
		{
			WithCheckOption *wco = (WithCheckOption *) lfirst(ll);
			ExprState  *wcoExpr = ExecInitQual((List *) wco->qual,
											   &mtstate->ps);

			wcoExprs = lappend(wcoExprs, wcoExpr);
		}

		resultRelInfo->ri_WithCheckOptions = wcoList;
		resultRelInfo->ri_WithCheckOptionExprs = wcoExprs;
		resultRelInfo++;
	}

	/*
	 * 如果需要，初始化 RETURNING 投影。
	 */
	if (returningLists)
	{
		TupleTableSlot *slot;
		ExprContext *econtext;

		/*
		 * 使用计划节点声明的目标列表（规划器将其设置为与第一个——运行时剪枝前的
		 * ——RETURNING 列表相同）初始化结果元组槽并分配其行类型。我们假设所有
		 * 结果关系都会生成兼容的输出。
		 */
		ExecInitResultTupleSlotTL(&mtstate->ps, &TTSOpsVirtual);
		slot = mtstate->ps.ps_ResultTupleSlot;

		/* 也需要一个 econtext */
		if (mtstate->ps.ps_ExprContext == NULL)
			ExecAssignExprContext(estate, &mtstate->ps);
		econtext = mtstate->ps.ps_ExprContext;

		/*
		 * 为每个结果关系构建一个投影。
		 */
		resultRelInfo = mtstate->resultRelInfo;
		foreach(l, returningLists)
		{
			List	   *rlist = (List *) lfirst(l);

			resultRelInfo->ri_returningList = rlist;
			resultRelInfo->ri_projectReturning =
				ExecBuildProjectionInfo(rlist, econtext, slot, &mtstate->ps,
										resultRelInfo->ri_RelationDesc->rd_att);
			resultRelInfo++;
		}
	}
	else
	{
		/*
		 * 我们仍必须构造一个哑结果元组类型，因为 InitPlan 预期有一个（也许应该改变
		 * 这一点？）。
		 */
		ExecInitResultTypeTL(&mtstate->ps);

		mtstate->ps.ps_ExprContext = NULL;
	}

	/* 如果需要用于 ON CONFLICT，则设置仲裁者（arbiter）索引列表 */
	resultRelInfo = mtstate->resultRelInfo;
	if (node->onConflictAction != ONCONFLICT_NONE)
	{
		/* insert 只能有一个关系，不会展开继承 */
		Assert(total_nrels == 1);
		resultRelInfo->ri_onConflictArbiterIndexes = node->arbiterIndexes;
	}

	/*
	 * 对于 ON CONFLICT DO SELECT/UPDATE，初始化 ON CONFLICT 动作状态。
	 */
	if (node->onConflictAction == ONCONFLICT_UPDATE ||
		node->onConflictAction == ONCONFLICT_SELECT)
	{
		OnConflictActionState *onconfl = makeNode(OnConflictActionState);

		/* 如果上面的 RETURNING 处理创建了它，则已存在 */
		if (mtstate->ps.ps_ExprContext == NULL)
			ExecAssignExprContext(estate, &mtstate->ps);

		/* DO SELECT/UPDATE 的动作状态 */
		resultRelInfo->ri_onConflict = onconfl;

		/* DO SELECT [FOR UPDATE/SHARE] 的锁强度 */
		onconfl->oc_LockStrength = node->onConflictLockStrength;

		/* 为现有元组初始化槽 */
		onconfl->oc_Existing =
			table_slot_create(resultRelInfo->ri_RelationDesc,
							  &mtstate->ps.state->es_tupleTable);

		/*
		 * 对于 ON CONFLICT DO UPDATE，初始化目标列表和投影。
		 */
		if (node->onConflictAction == ONCONFLICT_UPDATE)
		{
			ExprContext *econtext;
			TupleDesc	relationDesc;

			econtext = mtstate->ps.ps_ExprContext;
			relationDesc = resultRelInfo->ri_RelationDesc->rd_att;

			/*
			 * 为 UPDATE SET 投影创建元组槽。这里我们需要一个表类型的槽，因为该槽
			 * 将用于插入表中以及用于 RETURNING 处理——后者可能会访问系统属性。
			 */
			onconfl->oc_ProjSlot =
				table_slot_create(resultRelInfo->ri_RelationDesc,
								  &mtstate->ps.state->es_tupleTable);

			/* 构建 UPDATE SET 投影状态 */
			onconfl->oc_ProjInfo =
				ExecBuildUpdateProjection(node->onConflictSet,
										  true,
										  node->onConflictCols,
										  relationDesc,
										  econtext,
										  onconfl->oc_ProjSlot,
										  &mtstate->ps);
		}

		/* 初始化用于求值 WHERE 子句（如果有）的状态 */
		if (node->onConflictWhere)
		{
			ExprState  *qualexpr;

			qualexpr = ExecInitQual((List *) node->onConflictWhere,
									&mtstate->ps);
			onconfl->oc_WhereClause = qualexpr;
		}
	}

	/*
	 * 如果我们在 UPDATE 或 DELETE 中有任何辅助关系，它们需要像
	 * SELECT FOR UPDATE 中的非锁定关系一样对待，即需要告知 EvalPlanQual 机制
	 * 关于它们的信息。这也适用于 MERGE 中的源关系。定位相关的 ExecRowMark。
	 */
	arowmarks = NIL;
	foreach(l, node->rowMarks)
	{
		PlanRowMark *rc = lfirst_node(PlanRowMark, l);
		RangeTblEntry *rte = exec_rt_fetch(rc->rti, estate);
		ExecRowMark *erm;
		ExecAuxRowMark *aerm;

		/* 忽略 "parent" rowmark；它们在运行时无关紧要 */
		if (rc->isParent)
			continue;

		/*
		 * 也忽略属于已在 ExecDoInitialPruning() 中被剪枝的子表的 rowmark。
		 */
		if (rte->rtekind == RTE_RELATION &&
			!bms_is_member(rc->rti, estate->es_unpruned_relids))
			continue;

		/* 查找 ExecRowMark 并构建 ExecAuxRowMark */
		erm = ExecFindRowMark(estate, rc->rti, false);
		aerm = ExecBuildAuxRowMark(erm, subplan->targetlist);
		arowmarks = lappend(arowmarks, aerm);
	}

	/* 对于 MERGE 命令，初始化其状态 */
	if (mtstate->operation == CMD_MERGE)
		ExecInitMerge(mtstate, estate);

	EvalPlanQualSetPlan(&mtstate->mt_epqstate, subplan, arowmarks);

	/*
	 * 如果存在大量结果关系，使用哈希表加速查找。如果数量不多，简单的线性搜索
	 * 更快。
	 *
	 * 阈值具体在哪里尚不清楚，但先从 64 开始尝试。在调试构建中使用一个较小的
	 * 阈值，以便两个代码路径都能获得一定的测试覆盖。
	 */
#ifdef USE_ASSERT_CHECKING
#define MT_NRELS_HASH 4
#else
#define MT_NRELS_HASH 64
#endif
	if (nrels >= MT_NRELS_HASH)
	{
		HASHCTL		hash_ctl;

		hash_ctl.keysize = sizeof(Oid);
		hash_ctl.entrysize = sizeof(MTTargetRelLookup);
		hash_ctl.hcxt = CurrentMemoryContext;
		mtstate->mt_resultOidHash =
			hash_create("ModifyTable target hash",
						nrels, &hash_ctl,
						HASH_ELEM | HASH_BLOBS | HASH_CONTEXT);
		for (i = 0; i < nrels; i++)
		{
			Oid			hashkey;
			MTTargetRelLookup *mtlookup;
			bool		found;

			resultRelInfo = &mtstate->resultRelInfo[i];
			hashkey = RelationGetRelid(resultRelInfo->ri_RelationDesc);
			mtlookup = (MTTargetRelLookup *)
				hash_search(mtstate->mt_resultOidHash, &hashkey,
							HASH_ENTER, &found);
			Assert(!found);
			mtlookup->relationIndex = i;
		}
	}
	else
		mtstate->mt_resultOidHash = NULL;

	/*
	 * 确定 FDW 是否支持批量插入以及确定批大小（FDW 可能支持批处理，但可能对该
	 * 服务器/表禁用了它）。
	 *
	 * 我们只对 INSERT 执行此操作，以便对于 UPDATE/DELETE，批大小保持为 0。
	 */
	if (operation == CMD_INSERT)
	{
		/* insert 只能有一个关系，不会展开继承 */
		Assert(total_nrels == 1);
		resultRelInfo = mtstate->resultRelInfo;
		if (!resultRelInfo->ri_usesFdwDirectModify &&
			resultRelInfo->ri_FdwRoutine != NULL &&
			resultRelInfo->ri_FdwRoutine->GetForeignModifyBatchSize &&
			resultRelInfo->ri_FdwRoutine->ExecForeignBatchInsert)
		{
			resultRelInfo->ri_BatchSize =
				resultRelInfo->ri_FdwRoutine->GetForeignModifyBatchSize(resultRelInfo);
			Assert(resultRelInfo->ri_BatchSize >= 1);
		}
		else
			resultRelInfo->ri_BatchSize = 1;
	}

	/*
	 * 最后，如果这不是主（canSetTag）ModifyTable 节点，将其添加到
	 * estate->es_auxmodifytables，以便 ExecPostprocessPlan 会将其运行至完成。
	 * （其实把主 ModifyTable 节点也加进去也能正常工作，但没有必要。）注意这里
	 * 使用 lcons 而不是 lappend：我们需要后初始化的 ModifyTable 节点先于
	 * 先初始化的节点关闭。这确保了我们不会丢弃稍后 CTE 子计划需要看到的
	 * RETURNING 行。
	 */
	if (!mtstate->canSetTag)
		estate->es_auxmodifytables = lcons(mtstate,
										   estate->es_auxmodifytables);

	return mtstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndModifyTable
 *
 * 		关闭计划。
 *
 * 		不返回任何有意义的值。
 * ----------------------------------------------------------------
 */
void
ExecEndModifyTable(ModifyTableState *node)
{
	int			i;

	/*
	 * 允许任何 FDW 关闭
	 */
	for (i = 0; i < node->mt_nrels; i++)
	{
		int			j;
		ResultRelInfo *resultRelInfo = node->resultRelInfo + i;

		if (!resultRelInfo->ri_usesFdwDirectModify &&
			resultRelInfo->ri_FdwRoutine != NULL &&
			resultRelInfo->ri_FdwRoutine->EndForeignModify != NULL)
			resultRelInfo->ri_FdwRoutine->EndForeignModify(node->ps.state,
														   resultRelInfo);

		/*
		 * 清理已初始化的批处理槽。这仅对支持批处理的 FDW 有意义，其他情况的
		 * ri_NumSlotsInitialized == 0。
		 */
		for (j = 0; j < resultRelInfo->ri_NumSlotsInitialized; j++)
		{
			ExecDropSingleTupleTableSlot(resultRelInfo->ri_Slots[j]);
			ExecDropSingleTupleTableSlot(resultRelInfo->ri_PlanSlots[j]);
		}
	}

	/*
	 * 如果已设置，关闭所有分区表、叶分区及其索引，并释放用于元组路由的槽。
	 */
	if (node->mt_partition_tuple_routing)
	{
		ExecCleanupTupleRouting(node, node->mt_partition_tuple_routing);

		if (node->mt_root_tuple_slot)
			ExecDropSingleTupleTableSlot(node->mt_root_tuple_slot);
	}

	/*
	 * 如果处于活动状态，则终止 EPQ 执行
	 */
	EvalPlanQualEnd(&node->mt_epqstate);

	/*
	 * 关闭子计划
	 */
	ExecEndNode(outerPlanState(node));
}

void
ExecReScanModifyTable(ModifyTableState *node)
{
	/*
	 * 目前，我们无需在 ModifyTable 节点上支持重新扫描。无论如何其语义都会有点
	 * 争议。
	 */
	elog(ERROR, "ExecReScanModifyTable is not implemented");
}
