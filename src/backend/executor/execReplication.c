/*-------------------------------------------------------------------------
 *
 * execReplication.c
 * 	  用于逻辑复制的杂项执行器例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/execReplication.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/amapi.h"
#include "access/commit_ts.h"
#include "access/genam.h"
#include "access/gist.h"
#include "access/relscan.h"
#include "access/tableam.h"
#include "access/transam.h"
#include "access/xact.h"
#include "access/heapam.h"
#include "catalog/pg_am_d.h"
#include "commands/trigger.h"
#include "executor/executor.h"
#include "executor/nodeModifyTable.h"
#include "replication/conflict.h"
#include "replication/logicalrelation.h"
#include "storage/lmgr.h"
#include "utils/builtins.h"
#include "utils/lsyscache.h"
#include "utils/rel.h"
#include "utils/snapmgr.h"
#include "utils/syscache.h"
#include "utils/typcache.h"


static bool tuples_equal(TupleTableSlot *slot1, TupleTableSlot *slot2,
						 TypeCacheEntry **eq, Bitmapset *columns);

/*
 * 为关系 'rel' 中针对元组 'key' 的查找设置一个 ScanKey，其中 'key'
 * 是按 'rel'（而非 idxrel！）构建的。
 *
 * 返回用于索引扫描的列数。
 *
 * 这不是一个通用例程，idxrel 必须是主键（PK）、复制标识（RI），或者
 * 可用于 REPLICA IDENTITY FULL 表的索引。详情参见
 * FindUsableIndexForReplicaIdentityFull()。
 *
 * 根据定义，关系的复制标识满足所有相关限制。注意，任何其他索引也可能
 * 满足这些限制。
 */
static int
build_replindex_scan_key(ScanKey skey, Relation rel, Relation idxrel,
						 TupleTableSlot *searchslot)
{
	int			index_attoff;
	int			skey_attoff = 0;
	Datum		indclassDatum;
	oidvector  *opclass;
	int2vector *indkey = &idxrel->rd_index->indkey;

	indclassDatum = SysCacheGetAttrNotNull(INDEXRELID, idxrel->rd_indextuple,
										   Anum_pg_index_indclass);
	opclass = (oidvector *) DatumGetPointer(indclassDatum);

	/* 为索引中的每个非表达式属性构建扫描键。 */
	for (index_attoff = 0; index_attoff < IndexRelationGetNumberOfKeyAttributes(idxrel);
		 index_attoff++)
	{
		Oid			operator;
		Oid			optype;
		Oid			opfamily;
		RegProcedure regop;
		int			table_attno = indkey->values[index_attoff];
		StrategyNumber eq_strategy;

		if (!AttributeNumberIsValid(table_attno))
		{
			/*
			 * XXX：目前我们不支持扫描键中的表达式，参见下方代码。
			 */
			continue;
		}

		/*
		 * 加载操作符信息。我们需要它来获取扫描键所需的等值操作符函数。
		 */
		optype = get_opclass_input_type(opclass->values[index_attoff]);
		opfamily = get_opclass_family(opclass->values[index_attoff]);
		eq_strategy = IndexAmTranslateCompareType(COMPARE_EQ, idxrel->rd_rel->relam, opfamily, false);
		operator = get_opfamily_member(opfamily, optype,
									   optype,
									   eq_strategy);

		if (!OidIsValid(operator))
			elog(ERROR, "missing operator %d(%u,%u) in opfamily %u",
				 eq_strategy, optype, optype, opfamily);

		regop = get_opcode(operator);

		/* 初始化扫描键。 */
		ScanKeyInit(&skey[skey_attoff],
					index_attoff + 1,
					eq_strategy,
					regop,
					searchslot->tts_values[table_attno - 1]);

		skey[skey_attoff].sk_collation = idxrel->rd_indcollation[index_attoff];

		/* 检查空值。 */
		if (searchslot->tts_isnull[table_attno - 1])
			skey[skey_attoff].sk_flags |= (SK_ISNULL | SK_SEARCHNULL);

		skey_attoff++;
	}

	/* 索引扫描必须始终至少有一个属性。 */
	Assert(skey_attoff > 0);

	return skey_attoff;
}


/*
 * 辅助函数，用于检查是否因并发修改而需要重新获取并锁定元组。
 * 此函数应在调用 table_tuple_lock 之后调用。
 */
static bool
should_refetch_tuple(TM_Result res, TM_FailureData *tmfd)
{
	bool		refetch = false;

	switch (res)
	{
		case TM_Ok:
			break;
		case TM_Updated:
			/* XXX：此处需要改进处理方式 */
			if (ItemPointerIndicatesMovedPartitions(&tmfd->ctid))
				ereport(LOG,
						(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
						 errmsg("tuple to be locked was already moved to another partition due to concurrent update, retrying")));
			else
				ereport(LOG,
						(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
						 errmsg("concurrent update, retrying")));
			refetch = true;
			break;
		case TM_Deleted:
			/* XXX：此处需要改进处理方式 */
			ereport(LOG,
					(errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
					 errmsg("concurrent delete, retrying")));
			refetch = true;
			break;
		case TM_Invisible:
			elog(ERROR, "attempted to lock invisible tuple");
			break;
		default:
			elog(ERROR, "unexpected table_tuple_lock status: %u", res);
			break;
	}

	return refetch;
}

/*
 * 使用索引在关系 'rel' 中查找元组。
 *
 * 如果找到匹配的元组，用 lockmode 锁定它，将其内容填入槽中并返回 true；
 * 否则返回 false。
 */
bool
RelationFindReplTupleByIndex(Relation rel, Oid idxoid,
							 LockTupleMode lockmode,
							 TupleTableSlot *searchslot,
							 TupleTableSlot *outslot)
{
	ScanKeyData skey[INDEX_MAX_KEYS];
	int			skey_attoff;
	IndexScanDesc scan;
	SnapshotData snap;
	TransactionId xwait;
	Relation	idxrel;
	bool		found;
	TypeCacheEntry **eq = NULL;
	bool		isIdxSafeToSkipDuplicates;

	/* 打开索引。 */
	idxrel = index_open(idxoid, RowExclusiveLock);

	isIdxSafeToSkipDuplicates = (GetRelationIdentityOrPK(rel) == idxoid);

	InitDirtySnapshot(snap);

	/* 构建扫描键。 */
	skey_attoff = build_replindex_scan_key(skey, rel, idxrel, searchslot);

	/* 启动索引扫描。 */
	scan = index_beginscan(rel, idxrel,
						   &snap, NULL, skey_attoff, 0, SO_NONE);

retry:
	found = false;

	index_rescan(scan, skey, skey_attoff, NULL, 0);

	/* 尝试查找元组 */
	while (index_getnext_slot(scan, ForwardScanDirection, outslot))
	{
		/*
		 * 如果索引是主键索引或复制标识索引，则避免开销较大的等值检查。
		 */
		if (!isIdxSafeToSkipDuplicates)
		{
			if (eq == NULL)
				eq = palloc0_array(TypeCacheEntry *, outslot->tts_tupleDescriptor->natts);

			if (!tuples_equal(outslot, searchslot, eq, NULL))
				continue;
		}

		ExecMaterializeSlot(outslot);

		xwait = TransactionIdIsValid(snap.xmin) ?
			snap.xmin : snap.xmax;

		/*
		 * 如果元组已被锁定，则等待持有锁的事务结束然后重试。
		 */
		if (TransactionIdIsValid(xwait))
		{
			XactLockTableWait(xwait, NULL, NULL, XLTW_None);
			goto retry;
		}

		/* 找到目标元组，且它未被锁定 */
		found = true;
		break;
	}

	/* 找到元组，尝试以 lockmode 模式锁定它。 */
	if (found)
	{
		TM_FailureData tmfd;
		TM_Result	res;

		PushActiveSnapshot(GetLatestSnapshot());

		res = table_tuple_lock(rel, &(outslot->tts_tid), GetActiveSnapshot(),
							   outslot,
							   GetCurrentCommandId(false),
							   lockmode,
							   LockWaitBlock,
							   0 /* 不跟随更新链 */ ,
							   &tmfd);

		PopActiveSnapshot();

		if (should_refetch_tuple(res, &tmfd))
			goto retry;
	}

	index_endscan(scan);

	/* 在提交前不要释放锁。 */
	index_close(idxrel, NoLock);

	return found;
}

/*
 * 通过检查槽中的元组是否具有相等的值来比较它们。
 *
 * 如果 'columns' 不为 null，则等值检查只考虑其中指定的列，忽略其他所有列。
 */
static bool
tuples_equal(TupleTableSlot *slot1, TupleTableSlot *slot2,
			 TypeCacheEntry **eq, Bitmapset *columns)
{
	int			attrnum;

	Assert(slot1->tts_tupleDescriptor->natts ==
		   slot2->tts_tupleDescriptor->natts);

	slot_getallattrs(slot1);
	slot_getallattrs(slot2);

	/* 检查各属性的相等性。 */
	for (attrnum = 0; attrnum < slot1->tts_tupleDescriptor->natts; attrnum++)
	{
		Form_pg_attribute att;
		TypeCacheEntry *typentry;

		att = TupleDescAttr(slot1->tts_tupleDescriptor, attrnum);

		/*
		 * 忽略已删除列和生成列，因为发布端不会发送这些列
		 */
		if (att->attisdropped || att->attgenerated)
			continue;

		/*
		 * 忽略未列入检查范围的列。
		 */
		if (columns &&
			!bms_is_member(att->attnum - FirstLowInvalidHeapAttributeNumber,
						   columns))
			continue;

		/*
		 * 如果一个值为 NULL 而另一个不为 NULL，则它们肯定不相等
		 */
		if (slot1->tts_isnull[attrnum] != slot2->tts_isnull[attrnum])
			return false;

		/*
		 * 如果两者都为 NULL，则可以视为相等。
		 */
		if (slot1->tts_isnull[attrnum] || slot2->tts_isnull[attrnum])
			continue;

		typentry = eq[attrnum];
		if (typentry == NULL)
		{
			typentry = lookup_type_cache(att->atttypid,
										 TYPECACHE_EQ_OPR_FINFO);
			if (!OidIsValid(typentry->eq_opr_finfo.fn_oid))
				ereport(ERROR,
						(errcode(ERRCODE_UNDEFINED_FUNCTION),
						 errmsg("could not identify an equality operator for type %s",
								format_type_be(att->atttypid))));
			eq[attrnum] = typentry;
		}

		if (!DatumGetBool(FunctionCall2Coll(&typentry->eq_opr_finfo,
											att->attcollation,
											slot1->tts_values[attrnum],
											slot2->tts_values[attrnum])))
			return false;
	}

	return true;
}

/*
 * 使用顺序扫描在关系 'rel' 中查找元组。
 *
 * 如果找到匹配的元组，用 lockmode 锁定它，将其内容填入槽中并返回 true；
 * 否则返回 false。
 *
 * 注意，找到第一个匹配的元组时即停止。
 *
 * 显然，在超过少数几行的表上这可能会非常慢。
 */
bool
RelationFindReplTupleSeq(Relation rel, LockTupleMode lockmode,
						 TupleTableSlot *searchslot, TupleTableSlot *outslot)
{
	TupleTableSlot *scanslot;
	TableScanDesc scan;
	SnapshotData snap;
	TypeCacheEntry **eq;
	TransactionId xwait;
	bool		found;
	TupleDesc	desc PG_USED_FOR_ASSERTS_ONLY = RelationGetDescr(rel);

	Assert(equalTupleDescs(desc, outslot->tts_tupleDescriptor));

	eq = palloc0_array(TypeCacheEntry *, outslot->tts_tupleDescriptor->natts);

	/* 启动堆扫描。 */
	InitDirtySnapshot(snap);
	scan = table_beginscan(rel, &snap, 0, NULL,
						   SO_NONE);
	scanslot = table_slot_create(rel, NULL);

retry:
	found = false;

	table_rescan(scan, NULL);

	/* 尝试查找元组 */
	while (table_scan_getnextslot(scan, ForwardScanDirection, scanslot))
	{
		if (!tuples_equal(scanslot, searchslot, eq, NULL))
			continue;

		found = true;
		ExecCopySlot(outslot, scanslot);

		xwait = TransactionIdIsValid(snap.xmin) ?
			snap.xmin : snap.xmax;

		/*
		 * 如果元组已被锁定，则等待持有锁的事务结束然后重试。
		 */
		if (TransactionIdIsValid(xwait))
		{
			XactLockTableWait(xwait, NULL, NULL, XLTW_None);
			goto retry;
		}

		/* 找到目标元组，且它未被锁定 */
		break;
	}

	/* 找到元组，尝试以 lockmode 模式锁定它。 */
	if (found)
	{
		TM_FailureData tmfd;
		TM_Result	res;

		PushActiveSnapshot(GetLatestSnapshot());

		res = table_tuple_lock(rel, &(outslot->tts_tid), GetActiveSnapshot(),
							   outslot,
							   GetCurrentCommandId(false),
							   lockmode,
							   LockWaitBlock,
							   0 /* 不跟随更新链 */ ,
							   &tmfd);

		PopActiveSnapshot();

		if (should_refetch_tuple(res, &tmfd))
			goto retry;
	}

	table_endscan(scan);
	ExecDropSingleTupleTableSlot(scanslot);

	return found;
}

/*
 * 构建冲突检测所需的额外索引信息。
 */
static void
BuildConflictIndexInfo(ResultRelInfo *resultRelInfo, Oid conflictindex)
{
	for (int i = 0; i < resultRelInfo->ri_NumIndices; i++)
	{
		Relation	indexRelation = resultRelInfo->ri_IndexRelationDescs[i];
		IndexInfo  *indexRelationInfo = resultRelInfo->ri_IndexRelationInfo[i];

		if (conflictindex != RelationGetRelid(indexRelation))
			continue;

		/*
		 * 如果对给定索引调用两次 BuildSpeculativeIndexInfo()，此 Assert 将会失败。
		 */
		Assert(indexRelationInfo->ii_UniqueOps == NULL);

		BuildSpeculativeIndexInfo(indexRelation, indexRelationInfo);
	}
}

/*
 * 如果元组是最近死亡的（recently dead），并且由提交时间戳晚于先前记录的事务
 * 所删除，则更新关联的事务 ID、提交时间和来源（origin）。这有助于确保冲突检测
 * 使用最新且最相关的删除元数据。
 */
static void
update_most_recent_deletion_info(TupleTableSlot *scanslot,
								 TransactionId oldestxmin,
								 TransactionId *delete_xid,
								 TimestampTz *delete_time,
								 ReplOriginId *delete_origin)
{
	BufferHeapTupleTableSlot *hslot;
	HeapTuple	tuple;
	Buffer		buf;
	bool		recently_dead = false;
	TransactionId xmax;
	TimestampTz localts;
	ReplOriginId localorigin;

	hslot = (BufferHeapTupleTableSlot *) scanslot;

	tuple = ExecFetchSlotHeapTuple(scanslot, false, NULL);
	buf = hslot->buffer;

	LockBuffer(buf, BUFFER_LOCK_SHARE);

	/*
	 * 我们不考虑 HEAPTUPLE_DEAD 状态，因为它表示以下两种情况之一：
	 * 插入事务已中止的元组（这意味着没有提交时间戳或来源），或者被早于
	 * oldestxmin 的事务删除的元组，因此在冲突检测期间可以安全地忽略它们
	 * （详情参见 worker.c 顶部注释）。
	 */
	if (HeapTupleSatisfiesVacuum(tuple, oldestxmin, buf) == HEAPTUPLE_RECENTLY_DEAD)
		recently_dead = true;

	LockBuffer(buf, BUFFER_LOCK_UNLOCK);

	if (!recently_dead)
		return;

	xmax = HeapTupleHeaderGetUpdateXid(tuple->t_data);
	if (!TransactionIdIsValid(xmax))
		return;

	/* 选择提交时间戳最新的死元组 */
	if (TransactionIdGetCommitTsData(xmax, &localts, &localorigin) &&
		TimestampDifferenceExceeds(*delete_time, localts, 0))
	{
		*delete_xid = xmax;
		*delete_time = localts;
		*delete_origin = localorigin;
	}
}

/*
 * 在关系 'rel' 中搜索最近被删除的元组，该元组须匹配 'searchslot' 中的值，
 * 且尚不可被 VACUUM 移除。此函数返回删除该元组的事务的事务 ID、来源和
 * 提交时间戳。
 *
 * 'oldestxmin' 作为截止事务 ID。由 ID >= 'oldestxmin' 的事务删除的元组
 * 被视为最近死亡（recently dead），有资格参与冲突检测。
 *
 * 我们不停止于第一个匹配项，而是扫描所有匹配的死元组以找出最新的删除。
 * 这至关重要，因为只有最新的删除与解决冲突相关。
 *
 * 例如，考虑订阅端上的如下场景：某一行被删除、重新插入，然后在订阅端
 * 再次单独被删除：
 *
 *   - (pk, 1) - 删除于 9:00，
 *   - (pk, 1) - 删除于 9:02，
 *
 * 此时，一条远端更新到达：(pk, 1) -> (pk, 2)，时间戳为 9:01。
 *
 * 如果我们错误地返回了较早的删除（9:00），系统可能会错误地按最后更新胜出
 * （last-update-wins）策略应用远端更新。相反，我们必须识别 9:02 的较新删除
 * 并跳过该更新。详情参见 worker.c 顶部注释。注意，截至目前，冲突解决尚未
 * 实现。因此，系统可能会错误地将较旧的元组报告为冲突元组，从而导致误导性
 * 结果。
 *
 * 使用删除事务的提交时间戳来确定哪个元组是最近删除的。
 */
bool
RelationFindDeletedTupleInfoSeq(Relation rel, TupleTableSlot *searchslot,
								TransactionId oldestxmin,
								TransactionId *delete_xid,
								ReplOriginId *delete_origin,
								TimestampTz *delete_time)
{
	TupleTableSlot *scanslot;
	TableScanDesc scan;
	TypeCacheEntry **eq;
	Bitmapset  *indexbitmap;
	TupleDesc	desc PG_USED_FOR_ASSERTS_ONLY = RelationGetDescr(rel);

	Assert(equalTupleDescs(desc, searchslot->tts_tupleDescriptor));

	*delete_xid = InvalidTransactionId;
	*delete_origin = InvalidReplOriginId;
	*delete_time = 0;

	/*
	 * 如果关系的复制标识键或主键无法用于定位已删除元组（参见
	 * IsIndexUsableForFindingDeletedTuple），则必须进行全表扫描。在这种情况下，
	 * 不需要比较整个元组，因为远端元组可能不包含所有列值。相反，仅凭索引列
	 * 就足以识别目标元组（参见 logicalrep_rel_mark_updatable）。
	 */
	indexbitmap = RelationGetIndexAttrBitmap(rel,
											 INDEX_ATTR_BITMAP_IDENTITY_KEY);

	/* 如果没有复制标识，则回退到主键（PK） */
	if (!indexbitmap)
		indexbitmap = RelationGetIndexAttrBitmap(rel,
												 INDEX_ATTR_BITMAP_PRIMARY_KEY);

	eq = palloc0_array(TypeCacheEntry *, searchslot->tts_tupleDescriptor->natts);

	/*
	 * 使用 SnapshotAny 启动堆扫描，以识别在标准 MVCC 快照下不可见的死元组。
	 * 来自尚未提交的事务或在扫描前刚提交的事务的元组，会在
	 * update_most_recent_deletion_info() 中被排除。
	 */
	scan = table_beginscan(rel, SnapshotAny, 0, NULL,
						   SO_NONE);
	scanslot = table_slot_create(rel, NULL);

	table_rescan(scan, NULL);

	/* 尝试查找元组 */
	while (table_scan_getnextslot(scan, ForwardScanDirection, scanslot))
	{
		if (!tuples_equal(scanslot, searchslot, eq, indexbitmap))
			continue;

		update_most_recent_deletion_info(scanslot, oldestxmin, delete_xid,
										 delete_time, delete_origin);
	}

	table_endscan(scan);
	ExecDropSingleTupleTableSlot(scanslot);

	return *delete_time != 0;
}

/*
 * 与 RelationFindDeletedTupleInfoSeq() 类似，但使用索引扫描来定位已删除元组。
 */
bool
RelationFindDeletedTupleInfoByIndex(Relation rel, Oid idxoid,
									TupleTableSlot *searchslot,
									TransactionId oldestxmin,
									TransactionId *delete_xid,
									ReplOriginId *delete_origin,
									TimestampTz *delete_time)
{
	Relation	idxrel;
	ScanKeyData skey[INDEX_MAX_KEYS];
	int			skey_attoff;
	IndexScanDesc scan;
	TupleTableSlot *scanslot;
	TypeCacheEntry **eq = NULL;
	bool		isIdxSafeToSkipDuplicates;
	TupleDesc	desc PG_USED_FOR_ASSERTS_ONLY = RelationGetDescr(rel);

	Assert(equalTupleDescs(desc, searchslot->tts_tupleDescriptor));
	Assert(OidIsValid(idxoid));

	*delete_xid = InvalidTransactionId;
	*delete_time = 0;
	*delete_origin = InvalidReplOriginId;

	isIdxSafeToSkipDuplicates = (GetRelationIdentityOrPK(rel) == idxoid);

	scanslot = table_slot_create(rel, NULL);

	idxrel = index_open(idxoid, RowExclusiveLock);

	/* 构建扫描键。 */
	skey_attoff = build_replindex_scan_key(skey, rel, idxrel, searchslot);

	/*
	 * 使用 SnapshotAny 启动索引扫描，以识别在标准 MVCC 快照下不可见的死元组。
	 * 来自尚未提交的事务或在扫描前刚提交的事务的元组，会在
	 * update_most_recent_deletion_info() 中被排除。
	 */
	scan = index_beginscan(rel, idxrel,
						   SnapshotAny, NULL, skey_attoff, 0, SO_NONE);

	index_rescan(scan, skey, skey_attoff, NULL, 0);

	/* 尝试查找元组 */
	while (index_getnext_slot(scan, ForwardScanDirection, scanslot))
	{
		/*
		 * 如果索引是主键索引或复制标识索引，则避免开销较大的等值检查。
		 */
		if (!isIdxSafeToSkipDuplicates)
		{
			if (eq == NULL)
				eq = palloc0_array(TypeCacheEntry *, scanslot->tts_tupleDescriptor->natts);

			if (!tuples_equal(scanslot, searchslot, eq, NULL))
				continue;
		}

		update_most_recent_deletion_info(scanslot, oldestxmin, delete_xid,
										 delete_time, delete_origin);
	}

	index_endscan(scan);

	index_close(idxrel, NoLock);

	ExecDropSingleTupleTableSlot(scanslot);

	return *delete_time != 0;
}

/*
 * 查找违反传入的唯一索引（conflictindex）的元组。
 *
 * 如果找到冲突元组则返回 true，否则返回 false。
 *
 * 我们会锁定该元组，以防止它在调用者获取所需信息之前被删除。注意，
 * 如果元组在获取锁之前被删除，我们将重试以再次查找冲突元组。
 */
static bool
FindConflictTuple(ResultRelInfo *resultRelInfo, EState *estate,
				  Oid conflictindex, TupleTableSlot *slot,
				  TupleTableSlot **conflictslot)
{
	Relation	rel = resultRelInfo->ri_RelationDesc;
	ItemPointerData conflictTid;
	TM_FailureData tmfd;
	TM_Result	res;

	*conflictslot = NULL;

	/*
	 * 构建检查约束冲突所需的额外信息。参见 check_exclusion_or_unique_constraint()。
	 */
	BuildConflictIndexInfo(resultRelInfo, conflictindex);

retry:
	if (ExecCheckIndexConstraints(resultRelInfo, slot, estate,
								  &conflictTid, &slot->tts_tid,
								  list_make1_oid(conflictindex)))
	{
		if (*conflictslot)
			ExecDropSingleTupleTableSlot(*conflictslot);

		*conflictslot = NULL;
		return false;
	}

	*conflictslot = table_slot_create(rel, NULL);

	PushActiveSnapshot(GetLatestSnapshot());

	res = table_tuple_lock(rel, &conflictTid, GetActiveSnapshot(),
						   *conflictslot,
						   GetCurrentCommandId(false),
						   LockTupleShare,
						   LockWaitBlock,
						   0 /* 不跟随更新链 */ ,
						   &tmfd);

	PopActiveSnapshot();

	if (should_refetch_tuple(res, &tmfd))
		goto retry;

	return true;
}

/*
 * 检查 'recheckIndexes' 中的所有唯一索引是否与 'remoteslot' 中的元组冲突，
 * 如果发现冲突则予以报告。
 */
static void
CheckAndReportConflict(ResultRelInfo *resultRelInfo, EState *estate,
					   ConflictType type, List *recheckIndexes,
					   TupleTableSlot *searchslot, TupleTableSlot *remoteslot)
{
	List	   *conflicttuples = NIL;
	TupleTableSlot *conflictslot;

	/* 检查所有唯一索引是否存在冲突 */
	foreach_oid(uniqueidx, resultRelInfo->ri_onConflictArbiterIndexes)
	{
		if (list_member_oid(recheckIndexes, uniqueidx) &&
			FindConflictTuple(resultRelInfo, estate, uniqueidx, remoteslot,
							  &conflictslot))
		{
			ConflictTupleInfo *conflicttuple = palloc0_object(ConflictTupleInfo);

			conflicttuple->slot = conflictslot;
			conflicttuple->indexoid = uniqueidx;

			GetTupleTransactionInfo(conflictslot, &conflicttuple->xmin,
									&conflicttuple->origin, &conflicttuple->ts);

			conflicttuples = lappend(conflicttuples, conflicttuple);
		}
	}

	/* 如果发现冲突，则报告它 */
	if (conflicttuples)
		ReportApplyConflict(estate, resultRelInfo, ERROR,
							list_length(conflicttuples) > 1 ? CT_MULTIPLE_UNIQUE_CONFLICTS : type,
							searchslot, remoteslot, conflicttuples);
}

/*
 * 将槽中表示的元组插入到关系中，更新索引，并执行所有约束和行级触发器。
 *
 * 调用者负责打开索引。
 */
void
ExecSimpleRelationInsert(ResultRelInfo *resultRelInfo,
						 EState *estate, TupleTableSlot *slot)
{
	bool		skip_tuple = false;
	Relation	rel = resultRelInfo->ri_RelationDesc;

	/* 目前我们仅支持普通表。 */
	Assert(rel->rd_rel->relkind == RELKIND_RELATION);

	CheckCmdReplicaIdentity(rel, CMD_INSERT);

	/* BEFORE ROW INSERT 触发器 */
	if (resultRelInfo->ri_TrigDesc &&
		resultRelInfo->ri_TrigDesc->trig_insert_before_row)
	{
		if (!ExecBRInsertTriggers(estate, resultRelInfo, slot))
			skip_tuple = true;	/* "什么也不做" */
	}

	if (!skip_tuple)
	{
		List	   *recheckIndexes = NIL;
		List	   *conflictindexes;
		bool		conflict = false;

		/* 计算存储生成列 */
		if (rel->rd_att->constr &&
			rel->rd_att->constr->has_generated_stored)
			ExecComputeStoredGenerated(resultRelInfo, estate, slot,
									   CMD_INSERT);

		/* 检查元组的约束 */
		if (rel->rd_att->constr)
			ExecConstraints(resultRelInfo, slot, estate);
		if (rel->rd_rel->relispartition)
			ExecPartitionCheck(resultRelInfo, slot, estate, true);

		/* 好，存储该元组并为其创建索引项 */
		simple_table_tuple_insert(resultRelInfo->ri_RelationDesc, slot);

		conflictindexes = resultRelInfo->ri_onConflictArbiterIndexes;

		if (resultRelInfo->ri_NumIndices > 0)
		{
			uint32		flags;

			if (conflictindexes != NIL)
				flags = EIIT_NO_DUPE_ERROR;
			else
				flags = 0;
			recheckIndexes = ExecInsertIndexTuples(resultRelInfo,
												   estate, flags,
												   slot, conflictindexes,
												   &conflict);
		}

		/*
		 * 检查冲突索引以获取冲突的本地行并报告冲突。我们在这里执行此检查，
		 * 而不是在实际插入之前额外执行一次索引扫描并在发现冲突行时报告冲突。
		 * 这样做是为了避免对每次 INSERT 操作（即使未发生冲突）都执行额外扫描
		 * 的开销；否则可能会给复制带来显著开销，尤其是在冲突罕见的情况下。
		 *
		 * XXX 另一方面，在发生冲突时，这可能会给堆和索引中新增的死元组带来
		 * 清理工作。但由于冲突不应是频繁事件，我们倾向于省去每次插入前额外
		 * 扫描的性能开销。
		 */
		if (conflict)
			CheckAndReportConflict(resultRelInfo, estate, CT_INSERT_EXISTS,
								   recheckIndexes, NULL, slot);

		/* AFTER ROW INSERT 触发器 */
		ExecARInsertTriggers(estate, resultRelInfo, slot,
							 recheckIndexes, NULL);

		/*
		 * XXX 理论上我们应该向上方传递一个 TransitionCaptureState 对象以捕获
		 * 过渡元组，但无论如何，目前复制还不会触发 AFTER STATEMENT 触发器
		 */

		list_free(recheckIndexes);
	}
}

/*
 * 查找 searchslot 元组并用 slot 中的数据更新它，更新索引，并执行所有
 * 约束和行级触发器。
 *
 * 调用者负责打开索引。
 */
void
ExecSimpleRelationUpdate(ResultRelInfo *resultRelInfo,
						 EState *estate, EPQState *epqstate,
						 TupleTableSlot *searchslot, TupleTableSlot *slot)
{
	bool		skip_tuple = false;
	Relation	rel = resultRelInfo->ri_RelationDesc;
	ItemPointer tid = &(searchslot->tts_tid);

	/*
	 * 我们仅支持非系统表，由 check_publication_add_relation() 负责保证。
	 */
	Assert(rel->rd_rel->relkind == RELKIND_RELATION);
	Assert(!IsCatalogRelation(rel));

	CheckCmdReplicaIdentity(rel, CMD_UPDATE);

	/* BEFORE ROW UPDATE 触发器 */
	if (resultRelInfo->ri_TrigDesc &&
		resultRelInfo->ri_TrigDesc->trig_update_before_row)
	{
		if (!ExecBRUpdateTriggers(estate, epqstate, resultRelInfo,
								  tid, NULL, slot, NULL, NULL, false))
			skip_tuple = true;	/* "什么也不做" */
	}

	if (!skip_tuple)
	{
		List	   *recheckIndexes = NIL;
		TU_UpdateIndexes update_indexes;
		List	   *conflictindexes;
		bool		conflict = false;

		/* 计算存储生成列 */
		if (rel->rd_att->constr &&
			rel->rd_att->constr->has_generated_stored)
			ExecComputeStoredGenerated(resultRelInfo, estate, slot,
									   CMD_UPDATE);

		/* 检查元组的约束 */
		if (rel->rd_att->constr)
			ExecConstraints(resultRelInfo, slot, estate);
		if (rel->rd_rel->relispartition)
			ExecPartitionCheck(resultRelInfo, slot, estate, true);

		simple_table_tuple_update(rel, tid, slot, estate->es_snapshot,
								  &update_indexes);

		conflictindexes = resultRelInfo->ri_onConflictArbiterIndexes;

		if (resultRelInfo->ri_NumIndices > 0 && (update_indexes != TU_None))
		{
			uint32		flags = EIIT_IS_UPDATE;

			if (conflictindexes != NIL)
				flags |= EIIT_NO_DUPE_ERROR;
			if (update_indexes == TU_Summarizing)
				flags |= EIIT_ONLY_SUMMARIZING;
			recheckIndexes = ExecInsertIndexTuples(resultRelInfo,
												   estate, flags,
												   slot, conflictindexes,
												   &conflict);
		}

		/*
		 * 请参考 ExecSimpleRelationInsert 中调用 CheckAndReportConflict() 上方
		 * 的注释，以了解为何在此处执行该检查。
		 */
		if (conflict)
			CheckAndReportConflict(resultRelInfo, estate, CT_UPDATE_EXISTS,
								   recheckIndexes, searchslot, slot);

		/* AFTER ROW UPDATE 触发器 */
		ExecARUpdateTriggers(estate, resultRelInfo,
							 NULL, NULL,
							 tid, NULL, slot,
							 recheckIndexes, NULL, false);

		list_free(recheckIndexes);
	}
}

/*
 * 查找 searchslot 元组并删除它，同时执行所有约束和行级触发器。
 *
 * 调用者负责打开索引。
 */
void
ExecSimpleRelationDelete(ResultRelInfo *resultRelInfo,
						 EState *estate, EPQState *epqstate,
						 TupleTableSlot *searchslot)
{
	bool		skip_tuple = false;
	Relation	rel = resultRelInfo->ri_RelationDesc;
	ItemPointer tid = &searchslot->tts_tid;

	CheckCmdReplicaIdentity(rel, CMD_DELETE);

	/* BEFORE ROW DELETE 触发器 */
	if (resultRelInfo->ri_TrigDesc &&
		resultRelInfo->ri_TrigDesc->trig_delete_before_row)
	{
		skip_tuple = !ExecBRDeleteTriggers(estate, epqstate, resultRelInfo,
										   tid, NULL, NULL, NULL, NULL, false);
	}

	if (!skip_tuple)
	{
		/* 好，删除该元组 */
		simple_table_tuple_delete(rel, tid, estate->es_snapshot);

		/* AFTER ROW DELETE 触发器 */
		ExecARDeleteTriggers(estate, resultRelInfo,
							 tid, NULL, NULL, false);
	}
}

/*
 * 检查命令是否可以在当前复制标识下执行。
 */
void
CheckCmdReplicaIdentity(Relation rel, CmdType cmd)
{
	PublicationDesc pubdesc;

	/*
	 * 跳过对分区表的复制标识检查，因为操作实际上是在叶子分区上执行的。
	 */
	if (rel->rd_rel->relkind == RELKIND_PARTITIONED_TABLE)
		return;

	/* 我们只需对 UPDATE 和 DELETE 执行检查。 */
	if (cmd != CMD_UPDATE && cmd != CMD_DELETE)
		return;

	/*
	 * 只有当该关系不发布 UPDATE 或 DELETE，或者满足以下全部条件时，执行
	 * UPDATE/DELETE 才是安全的：
	 *
	 * 1. 该关系所属发布的行过滤器中引用的所有列都有效 —— 即所有被引用
	 * 的列都是 REPLICA IDENTITY 的一部分。
	 *
	 * 2. 列列表中引用的所有列都有效 —— 即 REPLICA IDENTITY 中引用的所有列
	 * 都被列列表覆盖。
	 *
	 * 3. 关系的 REPLICA IDENTITY 中的所有生成列都有效 —— 即所有这些生成列
	 * 都被发布。
	 *
	 * XXX 我们可以先检查是否有任何发布为此关系定义了行过滤器或列列表，
	 * 或者该关系是否包含生成列来对此进行优化。如果这些都不存在且该关系
	 * 具有复制标识，则可以避免构建描述符；但由于这只发生一次，似乎不值得
	 * 为此增加额外的复杂性。
	 */
	RelationBuildPublicationDesc(rel, &pubdesc);
	if (cmd == CMD_UPDATE && !pubdesc.rf_valid_for_update)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_COLUMN_REFERENCE),
				 errmsg("cannot update table \"%s\"",
						RelationGetRelationName(rel)),
				 errdetail("Column used in the publication WHERE expression is not part of the replica identity.")));
	else if (cmd == CMD_UPDATE && !pubdesc.cols_valid_for_update)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_COLUMN_REFERENCE),
				 errmsg("cannot update table \"%s\"",
						RelationGetRelationName(rel)),
				 errdetail("Column list used by the publication does not cover the replica identity.")));
	else if (cmd == CMD_UPDATE && !pubdesc.gencols_valid_for_update)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_COLUMN_REFERENCE),
				 errmsg("cannot update table \"%s\"",
						RelationGetRelationName(rel)),
				 errdetail("Replica identity must not contain unpublished generated columns.")));
	else if (cmd == CMD_DELETE && !pubdesc.rf_valid_for_delete)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_COLUMN_REFERENCE),
				 errmsg("cannot delete from table \"%s\"",
						RelationGetRelationName(rel)),
				 errdetail("Column used in the publication WHERE expression is not part of the replica identity.")));
	else if (cmd == CMD_DELETE && !pubdesc.cols_valid_for_delete)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_COLUMN_REFERENCE),
				 errmsg("cannot delete from table \"%s\"",
						RelationGetRelationName(rel)),
				 errdetail("Column list used by the publication does not cover the replica identity.")));
	else if (cmd == CMD_DELETE && !pubdesc.gencols_valid_for_delete)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_COLUMN_REFERENCE),
				 errmsg("cannot delete from table \"%s\"",
						RelationGetRelationName(rel)),
				 errdetail("Replica identity must not contain unpublished generated columns.")));

	/* 如果关系具有复制标识，则总是没问题。 */
	if (OidIsValid(RelationGetReplicaIndex(rel)))
		return;

	/* REPLICA IDENTITY FULL 对于 UPDATE/DELETE 同样没问题。 */
	if (rel->rd_rel->relreplident == REPLICA_IDENTITY_FULL)
		return;

	/*
	 * 这是 UPDATE/DELETE 且没有复制标识。
	 *
	 * 检查该表是否发布 UPDATE 或 DELETE。
	 */
	if (cmd == CMD_UPDATE && pubdesc.pubactions.pubupdate)
		ereport(ERROR,
				(errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
				 errmsg("cannot update table \"%s\" because it does not have a replica identity and publishes updates",
						RelationGetRelationName(rel)),
				 errhint("To enable updating the table, set REPLICA IDENTITY using ALTER TABLE.")));
	else if (cmd == CMD_DELETE && pubdesc.pubactions.pubdelete)
		ereport(ERROR,
				(errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
				 errmsg("cannot delete from table \"%s\" because it does not have a replica identity and publishes deletes",
						RelationGetRelationName(rel)),
				 errhint("To enable deleting from the table, set REPLICA IDENTITY using ALTER TABLE.")));
}


/*
 * 检查我们是否支持写入本地关系的特定 relkind，并检查它是否与发布端上
 * 关系的 relkind 一致。
 *
 * nspname 和 relname 仅用于错误报告。
 */
void
CheckSubscriptionRelkind(char localrelkind, char remoterelkind,
						 const char *nspname, const char *relname)
{
	if (localrelkind != RELKIND_RELATION &&
		localrelkind != RELKIND_PARTITIONED_TABLE &&
		localrelkind != RELKIND_SEQUENCE)
		ereport(ERROR,
				(errcode(ERRCODE_WRONG_OBJECT_TYPE),
				 errmsg("cannot use relation \"%s.%s\" as logical replication target",
						nspname, relname),
				 errdetail_relkind_not_supported(localrelkind)));

	/*
	 * 允许将 RELKIND_RELATION 和 RELKIND_PARTITIONED_TABLE 互换处理，但确保
	 * 序列（RELKIND_SEQUENCE）在发布端和订阅端上完全匹配。
	 */
	if ((localrelkind == RELKIND_SEQUENCE && remoterelkind != RELKIND_SEQUENCE) ||
		(localrelkind != RELKIND_SEQUENCE && remoterelkind == RELKIND_SEQUENCE))
		ereport(ERROR,
				errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
		/* translator: 3rd and 4th %s are "sequence" or "table" */
				errmsg("relation \"%s.%s\" type mismatch: source \"%s\", target \"%s\"",
					   nspname, relname,
					   remoterelkind == RELKIND_SEQUENCE ? "sequence" : "table",
					   localrelkind == RELKIND_SEQUENCE ? "sequence" : "table"));
}
