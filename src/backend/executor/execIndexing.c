/*-------------------------------------------------------------------------
 *
 * execIndexing.c
 * 	  用于插入索引元组以及强制实施唯一约束和排他约束的例程。
 *
 * ExecInsertIndexTuples() 是主入口点。它在将元组插入堆后被调用，
 * 并将对应的索引元组插入到所有索引中。与此同时，它会强制实施
 * 所有的唯一约束和排他约束：
 *
 * 唯一索引
 * --------
 *
 * 强制实施唯一约束非常直接。当索引 AM 将元组插入索引时，
 * 它还会同时检查索引中是否已存在冲突元组。该检查是原子执行的，
 * 因此即使两个后端同时尝试插入相同的键，也只有一个能够成功。
 * 确保原子性以及等待进行中事务结束的所有逻辑，都由索引 AM 处理。
 *
 * 如果唯一约束是可延迟的（deferred），我们会请求索引 AM 在发现冲突时
 * 不要抛出错误。相反，我们会记录发生了冲突，并将存在冲突的索引列表
 * 返回给调用者。调用者必须稍后通过带 UNIQUE_CHECK_EXISTING 选项
 * 调用 index_insert() 来重新检查这些索引。
 *
 * 排他约束
 * --------
 *
 * 排他约束与唯一索引的不同之处在于：将元组插入索引时，索引 AM 不会
 * 同时检查重复键。在插入之后，我们会单独执行一次索引扫描以检查
 * 冲突元组；如果发现冲突，就抛出错误并中止事务。如果冲突元组的
 * 插入者或删除者仍在进行中，我们会先等待其结束。
 *
 * 如果两个后端同时插入元组，然后各自执行扫描以检查冲突，则有可能
 * 发生死锁。它们会发现彼此的元组，并都试图等待对方。死锁检测器会
 * 检测到这种情况并中止其中一个事务。这相当无害，因为无论如何其中
 * 一个事务注定会因 "重复键错误" 而中止，只是报错信息不同。
 *
 * 如果排他约束是可延迟的，我们仍会在插入索引元组后立即执行冲突检查
 * 扫描。但如果在扫描中发现冲突，我们不会抛出错误，而是将该信息返回
 * 给调用者。调用者必须稍后调用 check_exclusion_constraint() 进行重新检查。
 *
 * 投机插入
 * --------
 *
 * 投机插入（speculative insertion）是一种用于实现 INSERT ... ON CONFLICT
 * 的两阶段机制。元组首先被插入堆中，并照常更新索引；但如果违反了约束，
 * 我们仍可以撤回这次插入，而无需中止整个事务。在 INSERT ... ON CONFLICT
 * 语句中，如果检测到冲突，已插入的元组会被撤回，转而执行 ON CONFLICT 动作。
 *
 * 向唯一索引插入的过程照常进行：索引 AM 会在插入时原子地检查重复键。
 * 但发生冲突时不会抛出错误，而是撤回投机插入的堆元组。
 *
 * 排他约束稍微复杂一些。如前所述，当两个后端并发插入相同的键时存在
 * 死锁风险。对于常规插入来说这不是问题，因为无论如何总有一个事务
 * 必须中止；但对于投机插入，我们不能允许死锁发生，因为在发生冲突时
 * 我们只想撤回投机插入的元组，而不是中止整个事务。
 *
 * 当一个后端检测到投机插入与另一个进行中的元组冲突时，它有两个选择：
 *
 * 1. 先撤回投机插入的元组，然后等待另一个事务，再重试。或者，
 * 2. 保留投机插入的元组，同时等待另一个事务。
 *
 * 如果两个后端同时插入并都试图等待对方，就会发生死锁，因此选择 2
 * 不可接受。选择 1 避免了死锁，但容易发生 livelock（活锁）：两个事务
 * 都会在对方撤回后立即唤醒，然后双双重试、再次彼此冲突，如此反复循环。
 *
 * 为避免活锁，其中一个后端必须先撤回再等待，而另一个后端则在不撤回的
 * 情况下等待。由哪一个撤回并不重要，因此我们采用一条任意规则：让 XID
 * 较大的事务先撤回。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/execIndexing.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/genam.h"
#include "access/relscan.h"
#include "access/tableam.h"
#include "access/xact.h"
#include "catalog/index.h"
#include "executor/executor.h"
#include "nodes/nodeFuncs.h"
#include "storage/lmgr.h"
#include "utils/injection_point.h"
#include "utils/lsyscache.h"
#include "utils/multirangetypes.h"
#include "utils/rangetypes.h"
#include "utils/snapmgr.h"

/* check_exclusion_or_unique_constraint() 的 waitMode 参数 */
typedef enum
{
	CEOUC_WAIT,
	CEOUC_NOWAIT,
	CEOUC_LIVELOCK_PREVENTING_WAIT,
} CEOUC_WAIT_MODE;

static bool check_exclusion_or_unique_constraint(Relation heap, Relation index,
												 IndexInfo *indexInfo,
												 const ItemPointerData *tupleid,
												 const Datum *values, const bool *isnull,
												 EState *estate, bool newIndex,
												 CEOUC_WAIT_MODE waitMode,
												 bool violationOK,
												 ItemPointer conflictTid);

static bool index_recheck_constraint(Relation index, const Oid *constr_procs,
									 const Datum *existing_values, const bool *existing_isnull,
									 const Datum *new_values);
static bool index_unchanged_by_update(ResultRelInfo *resultRelInfo,
									  EState *estate, IndexInfo *indexInfo,
									  Relation indexRelation);
static bool index_expression_changed_walker(Node *node,
											Bitmapset *allUpdatedCols);
static void ExecWithoutOverlapsNotEmpty(Relation rel, NameData attname, Datum attval,
										char typtype, Oid atttypid);

/* ----------------------------------------------------------------
 * 		ExecOpenIndices
 *
 * 		查找与结果关系关联的索引并打开它们，
 * 		将相关信息保存到结果 ResultRelInfo 中。
 *
 * 		进入时，调用者必须已经打开并锁定了
 * 		resultRelInfo->ri_RelationDesc。
 * ----------------------------------------------------------------
 */
void
ExecOpenIndices(ResultRelInfo *resultRelInfo, bool speculative)
{
	Relation	resultRelation = resultRelInfo->ri_RelationDesc;
	List	   *indexoidlist;
	ListCell   *l;
	int			len,
				i;
	RelationPtr relationDescs;
	IndexInfo **indexInfoArray;

	resultRelInfo->ri_NumIndices = 0;

	/* 无索引时的快速路径 */
	if (!RelationGetForm(resultRelation)->relhasindex)
		return;

	/*
	 * 获取缓存的索引 OID 列表
	 */
	indexoidlist = RelationGetIndexList(resultRelation);
	len = list_length(indexoidlist);
	if (len == 0)
		return;

	/* 如果 ExecOpenIndices 被调用两次，此 Assert 将失败 */
	Assert(resultRelInfo->ri_IndexRelationDescs == NULL);

	/*
	 * 为结果数组分配空间
	 */
	relationDescs = palloc_array(Relation, len);
	indexInfoArray = palloc_array(IndexInfo *, len);

	resultRelInfo->ri_NumIndices = len;
	resultRelInfo->ri_IndexRelationDescs = relationDescs;
	resultRelInfo->ri_IndexRelationInfo = indexInfoArray;

	/*
	 * 对每个索引，打开索引关系并保存 pg_index 信息。我们获取
	 * RowExclusiveLock，表示我们将更新该索引。
	 *
	 * 注意：即使索引不是 indisready，我们也会这样做；为这种情况做优化
	 * 不值得付出额外复杂度。
	 */
	i = 0;
	foreach(l, indexoidlist)
	{
		Oid			indexOid = lfirst_oid(l);
		Relation	indexDesc;
		IndexInfo  *ii;

		indexDesc = index_open(indexOid, RowExclusiveLock);

		/* 从索引的 pg_index 信息中提取索引键信息 */
		ii = BuildIndexInfo(indexDesc);

		/*
		 * 如果这些索引要用于投机插入，则添加唯一索引项所需的额外信息。
		 */
		if (speculative && ii->ii_Unique && !indexDesc->rd_index->indisexclusion)
			BuildSpeculativeIndexInfo(indexDesc, ii);

		relationDescs[i] = indexDesc;
		indexInfoArray[i] = ii;
		i++;
	}

	list_free(indexoidlist);
}

/* ----------------------------------------------------------------
 * 		ExecCloseIndices
 *
 * 		关闭存储在 resultRelInfo 中的索引关系
 * ----------------------------------------------------------------
 */
void
ExecCloseIndices(ResultRelInfo *resultRelInfo)
{
	int			i;
	int			numIndices;
	RelationPtr indexDescs;
	IndexInfo **indexInfos;

	numIndices = resultRelInfo->ri_NumIndices;
	indexDescs = resultRelInfo->ri_IndexRelationDescs;
	indexInfos = resultRelInfo->ri_IndexRelationInfo;

	for (i = 0; i < numIndices; i++)
	{
		/* 如果 ExecCloseIndices 被调用两次，此 Assert 将失败 */
		Assert(indexDescs[i] != NULL);

		/* 给索引一个执行插入后清理的机会 */
		index_insert_cleanup(indexDescs[i], indexInfos[i]);

		/* 释放 ExecOpenIndices 获取的锁 */
		index_close(indexDescs[i], RowExclusiveLock);

		/* 将索引标记为已关闭 */
		indexDescs[i] = NULL;
	}

	/*
	 * 我们不尝试释放 IndexInfo 数据结构或数组，而是假定这些内容
	 * 会在 FreeExecutorState 中自动清理。
	 */
}

/* ----------------------------------------------------------------
 * 		ExecInsertIndexTuples
 *
 * 		当向结果关系插入堆元组时，此例程负责将索引元组
 * 		插入到所有索引该结果关系的关系中。
 *
 * 		当设置了 EIIT_IS_UPDATE 且未设置 EIIT_ONLY_SUMMARIZING 时，
 * 		执行器正在执行一个无法使用类似 heapam 的 HOT 优化的 UPDATE
 * 		（更一般地说，调用了 table_tuple_update() 并将 'update_indexes'
 * 		设置为 TU_All）。收到此提示后，我们会考虑是否应相应地向下传递
 * 		'indexUnchanged' 提示。当且仅当设置了 EIIT_IS_UPDATE 时，
 * 		我们才会针对每次 index_insert() 调用判断这一点。
 * 		（未设置该标志时，我们已经知道不应向任何索引传递此提示。）
 *
 * 		如果设置了 EIIT_ONLY_SUMMARIZING，则已应用了等价于 HOT 的优化，
 * 		且所有被更新的列仅由汇总索引（summarizing index）建立索引
 * 		（更一般地说，调用了 table_tuple_update() 并将 'update_indexes'
 * 		设置为 TU_Summarizing）。因此，我们只能（而且必须）仅更新
 * 		'amsummarizing' = true 的索引。
 *
 * 		同时会强制实施唯一约束和排他约束。该函数返回一个索引 OID 列表，
 * 		包含所有可延迟且存在潜在（未确认）冲突的唯一约束或排他约束。
 * 		（如果设置了 EIIT_NO_DUPE_ERROR，则对不可延迟约束也做同样处理，
 * 		但会向调用者报告冲突是投机冲突还是延迟冲突。）
 *
 * 		如果 'arbiterIndexes' 非空，EIIT_NO_DUPE_ERROR 仅适用于这些索引。
 * 		NIL 表示 EIIT_NO_DUPE_ERROR 适用于所有索引。
 * ----------------------------------------------------------------
 */
List *
ExecInsertIndexTuples(ResultRelInfo *resultRelInfo,
					  EState *estate,
					  uint32 flags,
					  TupleTableSlot *slot,
					  List *arbiterIndexes,
					  bool *specConflict)
{
	ItemPointer tupleid = &slot->tts_tid;
	List	   *result = NIL;
	int			i;
	int			numIndices;
	RelationPtr relationDescs;
	Relation	heapRelation;
	IndexInfo **indexInfoArray;
	ExprContext *econtext;
	Datum		values[INDEX_MAX_KEYS];
	bool		isnull[INDEX_MAX_KEYS];

	Assert(ItemPointerIsValid(tupleid));

	/*
	 * 从结果关系信息结构中获取信息。
	 */
	numIndices = resultRelInfo->ri_NumIndices;
	relationDescs = resultRelInfo->ri_IndexRelationDescs;
	indexInfoArray = resultRelInfo->ri_IndexRelationInfo;
	heapRelation = resultRelInfo->ri_RelationDesc;

	/* 完整性检查：slot 必须属于与 resultRelInfo 相同的关系。 */
	Assert(slot->tts_tableOid == RelationGetRelid(heapRelation));

	/*
	 * 我们将使用 EState 的每元组上下文来求值谓词和索引表达式
	 * （如果尚不存在，则创建它）。
	 */
	econtext = GetPerTupleExprContext(estate);

	/* 将 econtext 的扫描元组设置为待检查的元组 */
	econtext->ecxt_scantuple = slot;

	/*
	 * 对每个索引，构造并插入索引元组
	 */
	for (i = 0; i < numIndices; i++)
	{
		Relation	indexRelation = relationDescs[i];
		IndexInfo  *indexInfo;
		bool		applyNoDupErr;
		IndexUniqueCheck checkUnique;
		bool		indexUnchanged;
		bool		satisfiesConstraint;

		if (indexRelation == NULL)
			continue;

		indexInfo = indexInfoArray[i];

		/* 如果索引被标记为只读，则忽略它 */
		if (!indexInfo->ii_ReadyForInserts)
			continue;

		/*
		 * 如果仅更新汇总索引，则跳过非汇总索引的处理
		 */
		if ((flags & EIIT_ONLY_SUMMARIZING) && !indexInfo->ii_Summarizing)
			continue;

		/* 检查部分索引 */
		if (indexInfo->ii_Predicate != NIL)
		{
			ExprState  *predicate;

			/*
			 * 如果尚未建立谓词状态，则创建它（在 estate 的每查询上下文中）
			 */
			predicate = indexInfo->ii_PredicateState;
			if (predicate == NULL)
			{
				predicate = ExecPrepareQual(indexInfo->ii_Predicate, estate);
				indexInfo->ii_PredicateState = predicate;
			}

			/* 如果不满足谓词条件，则跳过此索引更新 */
			if (!ExecQual(predicate, econtext))
				continue;
		}

		/*
		 * FormIndexDatum 会用对应于索引各列的恰当值填充其 values 和 isnull 参数。
		 */
		FormIndexDatum(indexInfo,
					   slot,
					   estate,
					   values,
					   isnull);

		/* 检查是否应对此索引应用 noDupErr */
		applyNoDupErr = (flags & EIIT_NO_DUPE_ERROR) &&
			(arbiterIndexes == NIL ||
			 list_member_oid(arbiterIndexes,
							 indexRelation->rd_index->indexrelid));

		/*
		 * 实际的插入以及唯一性检查由索引 AM 执行。
		 *
		 * 对于立即模式（immediate-mode）的唯一索引，我们只需告诉索引 AM
		 * 在不唯一时抛出错误。
		 *
		 * 对于可延迟的唯一索引，我们告诉索引 AM 只检测可能的不唯一性；
		 * 如果需要进一步检查，就将该索引 OID 添加到结果列表中。
		 *
		 * 对于投机插入（由 INSERT ... ON CONFLICT 使用），执行与可延迟
		 * 唯一索引相同的操作。
		 */
		if (!indexRelation->rd_index->indisunique)
			checkUnique = UNIQUE_CHECK_NO;
		else if (applyNoDupErr)
			checkUnique = UNIQUE_CHECK_PARTIAL;
		else if (indexRelation->rd_index->indimmediate)
			checkUnique = UNIQUE_CHECK_YES;
		else
			checkUnique = UNIQUE_CHECK_PARTIAL;

		/*
		 * 此索引确定将执行一次 index_insert() 调用。如果是作为 UPDATE 语句
		 * 的一部分被调用，则考虑是否应传递 'indexUnchanged' = true 提示。
		 */
		indexUnchanged = ((flags & EIIT_IS_UPDATE) &&
						  index_unchanged_by_update(resultRelInfo,
													estate,
													indexInfo,
													indexRelation));

		satisfiesConstraint =
			index_insert(indexRelation, /* 索引关系 */
						 values,	/* 索引 Datum 数组 */
						 isnull,	/* 空值标志 */
						 tupleid,	/* 堆元组的 TID */
						 heapRelation,	/* 堆关系 */
						 checkUnique,	/* 要执行的唯一性检查类型 */
						 indexUnchanged,	/* 是否为无逻辑变更的 UPDATE？ */
						 indexInfo);	/* 索引 AM 可能需要此项 */

		/*
		 * 如果索引有关联的排他约束，则进行检查。这比唯一性检查的过程更简单，
		 * 因为我们总是先插入再检查。如果约束是可延迟的，我们仍会在此时检查，
		 * 但不会在违反约束时抛出错误，也不会等待并发插入得出最终结果；
		 * 相反，我们会排队一个重新检查事件。类似地，noDupErr 调用者
		 * （投机插入者）会在稍后重新检查，并在那时等待最终结果。
		 *
		 * 排他约束的索引不能同时是 UNIQUE（这并非本质属性，只是我们在语法上
		 * 不允许这样做），因此无需保留 satisfiesConstraint 之前的状态。
		 */
		if (indexInfo->ii_ExclusionOps != NULL)
		{
			bool		violationOK;
			CEOUC_WAIT_MODE waitMode;

			if (applyNoDupErr)
			{
				violationOK = true;
				waitMode = CEOUC_LIVELOCK_PREVENTING_WAIT;
			}
			else if (!indexRelation->rd_index->indimmediate)
			{
				violationOK = true;
				waitMode = CEOUC_NOWAIT;
			}
			else
			{
				violationOK = false;
				waitMode = CEOUC_WAIT;
			}

			satisfiesConstraint =
				check_exclusion_or_unique_constraint(heapRelation,
													 indexRelation, indexInfo,
													 tupleid, values, isnull,
													 estate, false,
													 waitMode, violationOK, NULL);
		}

		if ((checkUnique == UNIQUE_CHECK_PARTIAL ||
			 indexInfo->ii_ExclusionOps != NULL) &&
			!satisfiesConstraint)
		{
			/*
			 * 该元组可能违反了唯一约束或排他约束，因此记下该索引以便稍后重新检查。
			 * 如果是投机冲突，会告知投机插入者，因为投机冲突总是需要重启操作。
			 */
			result = lappend_oid(result, RelationGetRelid(indexRelation));
			if (indexRelation->rd_index->indimmediate && specConflict)
				*specConflict = true;
		}
	}

	return result;
}

/* ----------------------------------------------------------------
 * 		ExecCheckIndexConstraints
 *
 * 		此例程检查元组是否违反任何唯一约束或排他约束。
 * 		若无冲突，返回 true。否则返回 false，并将冲突元组的
 * 		TID 返回到 *conflictTid 中。
 *
 * 		如果给定了 'arbiterIndexes'，则只检查这些索引。
 * 		NIL 表示检查所有索引。
 *
 * 		注意，此函数不会以任何方式锁定值，因此在返回后立即插入
 * 		冲突元组是可能的。它可以用于插入前的预检查，也可以用于
 * 		发现冲突后的重新检查。
 *
 * 		'tupleid' 应为刚插入元组的 TID（如果尚未插入新元组，
 * 		则可以无效）。该元组将在冲突检查中被排除。
 * ----------------------------------------------------------------
 */
bool
ExecCheckIndexConstraints(ResultRelInfo *resultRelInfo, TupleTableSlot *slot,
						  EState *estate, ItemPointer conflictTid,
						  const ItemPointerData *tupleid, List *arbiterIndexes)
{
	int			i;
	int			numIndices;
	RelationPtr relationDescs;
	Relation	heapRelation;
	IndexInfo **indexInfoArray;
	ExprContext *econtext;
	Datum		values[INDEX_MAX_KEYS];
	bool		isnull[INDEX_MAX_KEYS];
	ItemPointerData invalidItemPtr;
	bool		checkedIndex = false;

	ItemPointerSetInvalid(conflictTid);
	ItemPointerSetInvalid(&invalidItemPtr);

	/*
	 * 从结果关系信息结构中获取信息。
	 */
	numIndices = resultRelInfo->ri_NumIndices;
	relationDescs = resultRelInfo->ri_IndexRelationDescs;
	indexInfoArray = resultRelInfo->ri_IndexRelationInfo;
	heapRelation = resultRelInfo->ri_RelationDesc;

	/*
	 * 我们将使用 EState 的每元组上下文来求值谓词和索引表达式
	 * （如果尚不存在，则创建它）。
	 */
	econtext = GetPerTupleExprContext(estate);

	/* 将 econtext 的扫描元组设置为待检查的元组 */
	econtext->ecxt_scantuple = slot;

	/*
	 * 对每个索引，构造索引元组并检查是否满足约束。
	 */
	for (i = 0; i < numIndices; i++)
	{
		Relation	indexRelation = relationDescs[i];
		IndexInfo  *indexInfo;
		bool		satisfiesConstraint;

		if (indexRelation == NULL)
			continue;

		indexInfo = indexInfoArray[i];

		if (!indexInfo->ii_Unique && !indexInfo->ii_ExclusionOps)
			continue;

		/* 如果索引被标记为只读，则忽略它 */
		if (!indexInfo->ii_ReadyForInserts)
			continue;

		/* 请求了特定的仲裁索引（arbiter index）时，仅检查它们 */
		if (arbiterIndexes != NIL &&
			!list_member_oid(arbiterIndexes,
							 indexRelation->rd_index->indexrelid))
			continue;

		if (!indexRelation->rd_index->indimmediate)
			ereport(ERROR,
					(errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
					 errmsg("ON CONFLICT does not support deferrable unique constraints/exclusion constraints as arbiters"),
					 errtableconstraint(heapRelation,
										RelationGetRelationName(indexRelation))));

		checkedIndex = true;

		/* 检查部分索引 */
		if (indexInfo->ii_Predicate != NIL)
		{
			ExprState  *predicate;

			/*
			 * 如果尚未建立谓词状态，则创建它（在 estate 的每查询上下文中）
			 */
			predicate = indexInfo->ii_PredicateState;
			if (predicate == NULL)
			{
				predicate = ExecPrepareQual(indexInfo->ii_Predicate, estate);
				indexInfo->ii_PredicateState = predicate;
			}

			/* 如果不满足谓词条件，则跳过此索引更新 */
			if (!ExecQual(predicate, econtext))
				continue;
		}

		/*
		 * FormIndexDatum 会用对应于索引各列的恰当值填充其 values 和 isnull 参数。
		 */
		FormIndexDatum(indexInfo,
					   slot,
					   estate,
					   values,
					   isnull);

		satisfiesConstraint =
			check_exclusion_or_unique_constraint(heapRelation, indexRelation,
												 indexInfo, tupleid,
												 values, isnull, estate, false,
												 CEOUC_WAIT, true,
												 conflictTid);
		if (!satisfiesConstraint)
			return false;
	}

	if (arbiterIndexes != NIL && !checkedIndex)
		elog(ERROR, "unexpected failure to find arbiter index");

	return true;
}

/*
 * 检查是否违反排他约束或唯一约束
 *
 * heap：包含新元组的表
 * index：支撑该约束的索引
 * indexInfo：索引的相关信息，包括排他约束属性
 * tupleid：刚插入的新元组的堆 TID（若尚未插入新元组则无效）
 * values, isnull：为新元组计算的 *索引* 列值
 * estate：可用于求值的 EState
 * newIndex：如果为 true，表示正在尝试构建新索引（这仅影响错误消息的措辞）
 * waitMode：是否等待并发的插入者/删除者
 * violationOK：如果为 true，违反约束时不抛出错误
 * conflictTid：如果非 NULL，则在此返回冲突元组的 TID
 *
 * 若无违反返回 true；若存在实际或潜在违反则返回 false
 *
 * 'waitMode' 决定当检测到与仍在运行的事务插入或删除的元组冲突时会发生什么。
 * CEOUC_WAIT 表示我们在抛出错误或返回之前，等待该事务提交。
 * CEOUC_NOWAIT 表示我们立即报告违反；因此该违反只是潜在的，调用者必须在稍后
 * 重新检查。这种行为适合延迟排他检查；如果在插入时肯定没有冲突，我们就无需
 * 麻烦地排队一个延迟事件。
 *
 * CEOUC_LIVELOCK_PREVENTING_WAIT 与 CEOUC_NOWAIT 类似，但在某些情况下
 * 我们仍会等待，以防止两个事务同时插入时发生活锁。这用于 INSERT ON CONFLICT
 * 语句中的投机插入。（参见文件头部的说明）
 *
 * 如果 violationOK 为 true，我们只需返回 'false'，向调用者报告潜在或实际
 * 违反。否则，我们在此抛出描述性错误消息。当 violationOK 为 false 时，
 * 不可能返回 false。
 *
 * 注意：索引 AM 通常负责检查唯一约束，因此此函数通常只需用于排他约束。
 * 但在投机插入期间对唯一约束执行冲突 "预检查" 时，也会调用此函数。
 * 调用者可以使用返回的冲突 TID 执行后续步骤。
 */
static bool
check_exclusion_or_unique_constraint(Relation heap, Relation index,
									 IndexInfo *indexInfo,
									 const ItemPointerData *tupleid,
									 const Datum *values, const bool *isnull,
									 EState *estate, bool newIndex,
									 CEOUC_WAIT_MODE waitMode,
									 bool violationOK,
									 ItemPointer conflictTid)
{
	Oid		   *constr_procs;
	uint16	   *constr_strats;
	Oid		   *index_collations = index->rd_indcollation;
	int			indnkeyatts = IndexRelationGetNumberOfKeyAttributes(index);
	IndexScanDesc index_scan;
	ScanKeyData scankeys[INDEX_MAX_KEYS];
	SnapshotData DirtySnapshot;
	int			i;
	bool		conflict;
	bool		found_self;
	ExprContext *econtext;
	TupleTableSlot *existing_slot;
	TupleTableSlot *save_scantuple;

	if (indexInfo->ii_ExclusionOps)
	{
		constr_procs = indexInfo->ii_ExclusionProcs;
		constr_strats = indexInfo->ii_ExclusionStrats;
	}
	else
	{
		constr_procs = indexInfo->ii_UniqueProcs;
		constr_strats = indexInfo->ii_UniqueStrats;
	}

	/*
	 * 如果这是一个 WITHOUT OVERLAPS 约束，我们还必须禁止空范围/多范围。
	 * 这一步必须在下面检查 NULL 之前完成，否则 UNIQUE 约束可能会同时插入
	 * 空范围和标量部分的 NULL。
	 */
	if (indexInfo->ii_WithoutOverlaps)
	{
		/*
		 * 从堆元组中查找类型，但检查来自索引元组的 Datum。
		 */
		AttrNumber	attno = indexInfo->ii_IndexAttrNumbers[indnkeyatts - 1];

		if (!isnull[indnkeyatts - 1])
		{
			TupleDesc	tupdesc = RelationGetDescr(heap);
			Form_pg_attribute att = TupleDescAttr(tupdesc, attno - 1);
			TypeCacheEntry *typcache = lookup_type_cache(att->atttypid,
														 TYPECACHE_DOMAIN_BASE_INFO);
			char		typtype;

			if (OidIsValid(typcache->domainBaseType))
				typtype = get_typtype(typcache->domainBaseType);
			else
				typtype = typcache->typtype;

			ExecWithoutOverlapsNotEmpty(heap, att->attname,
										values[indnkeyatts - 1],
										typtype, att->atttypid);
		}
	}

	/*
	 * 如果任何输入值为 NULL，且索引使用默认的 NULL 互异（nulls-are-distinct）
	 * 模式，则假定约束检查通过（即我们假定操作符是严格的）。否则，我们将约束
	 * 解释为对输入值为 NULL 的每一列指定 IS NULL。
	 */
	if (!indexInfo->ii_NullsNotDistinct)
	{
		for (i = 0; i < indnkeyatts; i++)
		{
			if (isnull[i])
				return true;
		}
	}

	/*
	 * 在索引中的元组里搜索任何违反约束的元组，包括尚未可见的元组。
	 */
	InitDirtySnapshot(DirtySnapshot);

	for (i = 0; i < indnkeyatts; i++)
	{
		ScanKeyEntryInitialize(&scankeys[i],
							   isnull[i] ? SK_ISNULL | SK_SEARCHNULL : 0,
							   i + 1,
							   constr_strats[i],
							   InvalidOid,
							   index_collations[i],
							   constr_procs[i],
							   values[i]);
	}

	/*
	 * 需要一个 TupleTableSlot 来存放现有元组。
	 *
	 * 为了使用 FormIndexDatum，我们必须让 econtext 的 scantuple 指向此槽。
	 * 务必保存并恢复调用者原本的 scantuple 值。
	 */
	existing_slot = table_slot_create(heap, NULL);

	econtext = GetPerTupleExprContext(estate);
	save_scantuple = econtext->ecxt_scantuple;
	econtext->ecxt_scantuple = existing_slot;

	/*
	 * 如果发现潜在冲突，可能需要从此处重新启动扫描。
	 */
retry:
	conflict = false;
	found_self = false;
	index_scan = index_beginscan(heap, index,
								 &DirtySnapshot, NULL, indnkeyatts, 0,
								 SO_NONE);
	index_rescan(index_scan, scankeys, indnkeyatts, NULL, 0);

	while (index_getnext_slot(index_scan, ForwardScanDirection, existing_slot))
	{
		TransactionId xwait;
		XLTW_Oper	reason_wait;
		Datum		existing_values[INDEX_MAX_KEYS];
		bool		existing_isnull[INDEX_MAX_KEYS];
		char	   *error_new;
		char	   *error_existing;

		/*
		 * 忽略我们正在检查的元组自身的索引项。
		 */
		if (ItemPointerIsValid(tupleid) &&
			ItemPointerEquals(tupleid, &existing_slot->tts_tid))
		{
			if (found_self)		/* 不应发生 */
				elog(ERROR, "found self tuple multiple times in index \"%s\"",
					 RelationGetRelationName(index));
			found_self = true;
			continue;
		}

		/*
		 * 从现有元组中提取索引列值和 isnull 标志。
		 */
		FormIndexDatum(indexInfo, existing_slot, estate,
					   existing_values, existing_isnull);

		/* 如果是损耗索引扫描（lossy indexscan），必须重新检查条件 */
		if (index_scan->xs_recheck)
		{
			if (!index_recheck_constraint(index,
										  constr_procs,
										  existing_values,
										  existing_isnull,
										  values))
				continue;		/* 元组实际上并不匹配，因此没有冲突 */
		}

		/*
		 * 至此，我们遇到一个冲突或潜在冲突。
		 *
		 * 如果有进行中的事务影响该元组的可见性，我们需要等待它完成再重新检查
		 * （除非调用者要求不等待）。为简单起见，我们直接重新启动整个扫描来执行
		 * 重新检查 --- 这种情况大概不会频繁到值得更复杂的处理，而且无论如何，
		 * 我们不想在等待期间持有任何索引内部锁。
		 */
		xwait = TransactionIdIsValid(DirtySnapshot.xmin) ?
			DirtySnapshot.xmin : DirtySnapshot.xmax;

		if (TransactionIdIsValid(xwait) &&
			(waitMode == CEOUC_WAIT ||
			 (waitMode == CEOUC_LIVELOCK_PREVENTING_WAIT &&
			  DirtySnapshot.speculativeToken &&
			  TransactionIdPrecedes(GetCurrentTransactionId(), xwait))))
		{
			reason_wait = indexInfo->ii_ExclusionOps ?
				XLTW_RecheckExclusionConstr : XLTW_InsertIndex;
			index_endscan(index_scan);
			if (DirtySnapshot.speculativeToken)
				SpeculativeInsertionWait(DirtySnapshot.xmin,
										 DirtySnapshot.speculativeToken);
			else
				XactLockTableWait(xwait, heap,
								  &existing_slot->tts_tid, reason_wait);
			goto retry;
		}

		/*
		 * 我们遇到了确切冲突（或者潜在冲突，但调用者不想等待）。
		 * 将其返回给调用者，或直接报告错误。
		 */
		if (violationOK)
		{
			conflict = true;
			if (conflictTid)
			{
				*conflictTid = existing_slot->tts_tid;

				/*
				 * 冲突元组决定了 INSERT ... ON CONFLICT 的结果，因此从 SSI 的角度来看
				 * 它已经被读取，即便之后什么也不会写入。扫描所使用的脏快照并不是
				 * MVCC 快照，所以 SSI 忽略了那次读取。这里用查询快照再次读取该元组
				 * 以记录之。此处不关心读取结果，调用者会自行检查可见性。
				 */
				if (IsolationIsSerializable())
				{
					INJECTION_POINT("check-exclusion-or-unique-constraint-conflict", NULL);
					(void) table_tuple_fetch_row_version(heap, conflictTid,
														 estate->es_snapshot,
														 existing_slot);
				}
			}
			break;
		}

		error_new = BuildIndexValueDescription(index, values, isnull);
		error_existing = BuildIndexValueDescription(index, existing_values,
													existing_isnull);
		if (newIndex)
			ereport(ERROR,
					(errcode(ERRCODE_EXCLUSION_VIOLATION),
					 errmsg("could not create exclusion constraint \"%s\"",
							RelationGetRelationName(index)),
					 error_new && error_existing ?
					 errdetail("Key %s conflicts with key %s.",
							   error_new, error_existing) :
					 errdetail("Key conflicts exist."),
					 errtableconstraint(heap,
										RelationGetRelationName(index))));
		else
			ereport(ERROR,
					(errcode(ERRCODE_EXCLUSION_VIOLATION),
					 errmsg("conflicting key value violates exclusion constraint \"%s\"",
							RelationGetRelationName(index)),
					 error_new && error_existing ?
					 errdetail("Key %s conflicts with existing key %s.",
							   error_new, error_existing) :
					 errdetail("Key conflicts with existing key."),
					 errtableconstraint(heap,
										RelationGetRelationName(index))));
	}

	index_endscan(index_scan);

	/*
	 * 通常，此时搜索应该已经找到了最初插入的元组（如果有的话），除非我们因为
	 * 冲突而提前退出了循环。不过，也可以定义不会出现这种情况的排他约束 ---
	 * 例如，当操作符为 <> 时。因此，如果 found_self 仍为 false，我们不再报错。
	 */

	econtext->ecxt_scantuple = save_scantuple;

	ExecDropSingleTupleTableSlot(existing_slot);

#ifdef USE_INJECTION_POINTS
	if (!conflict)
		INJECTION_POINT("check-exclusion-or-unique-constraint-no-conflict", NULL);
#endif

	return !conflict;
}

/*
 * 检查是否违反排他约束
 *
 * 这是 check_exclusion_or_unique_constraint 面向外部调用者的简化版本。
 * 外部调用者不需要所有那些特殊模式。
 */
void
check_exclusion_constraint(Relation heap, Relation index,
						   IndexInfo *indexInfo,
						   const ItemPointerData *tupleid,
						   const Datum *values, const bool *isnull,
						   EState *estate, bool newIndex)
{
	(void) check_exclusion_or_unique_constraint(heap, index, indexInfo, tupleid,
												values, isnull,
												estate, newIndex,
												CEOUC_WAIT, false, NULL);
}

/*
 * 检查现有元组的索引值，看它针对 new_values 是否确实匹配排他条件。
 * 如果冲突则返回 true。
 */
static bool
index_recheck_constraint(Relation index, const Oid *constr_procs,
						 const Datum *existing_values, const bool *existing_isnull,
						 const Datum *new_values)
{
	int			indnkeyatts = IndexRelationGetNumberOfKeyAttributes(index);
	int			i;

	for (i = 0; i < indnkeyatts; i++)
	{
		/* 假定排他操作符是严格的（strict） */
		if (existing_isnull[i])
			return false;

		if (!DatumGetBool(OidFunctionCall2Coll(constr_procs[i],
											   index->rd_indcollation[i],
											   existing_values[i],
											   new_values[i])))
			return false;
	}

	return true;
}

/*
 * 检查 ExecInsertIndexTuples() 是否应传递 indexUnchanged 提示。
 *
 * 当执行器执行需要新一轮索引元组的 UPDATE 时，确定是否应为单个索引
 * 传递 'indexUnchanged' = true 提示。
 */
static bool
index_unchanged_by_update(ResultRelInfo *resultRelInfo, EState *estate,
						  IndexInfo *indexInfo, Relation indexRelation)
{
	Bitmapset  *updatedCols;
	Bitmapset  *extraUpdatedCols;
	Bitmapset  *allUpdatedCols;
	bool		hasexpression = false;
	List	   *idxExprs;

	/*
	 * 先检查缓存
	 */
	if (indexInfo->ii_CheckedUnchanged)
		return indexInfo->ii_IndexUnchanged;
	indexInfo->ii_CheckedUnchanged = true;

	/*
	 * 检查已索引属性是否与已更新列重叠。
	 *
	 * 仅对键列执行此检查。INCLUDE 索引中非键列的更改不应计入此处。
	 * 对索引 AM 而言，非键列值是不透明的载荷状态，有点像额外的表 TID。
	 *
	 * 注意，行级 BEFORE 触发器不会影响我们的行为，因为它们通常不会影响
	 * updatedCols 位图。直接检查哪些属性被更改似乎不值得付出额外代价。
	 */
	updatedCols = ExecGetUpdatedCols(resultRelInfo, estate);
	extraUpdatedCols = ExecGetExtraUpdatedCols(resultRelInfo, estate);
	for (int attr = 0; attr < indexInfo->ii_NumIndexKeyAttrs; attr++)
	{
		int			keycol = indexInfo->ii_IndexAttrNumbers[attr];

		if (keycol <= 0)
		{
			/*
			 * 暂时跳过表达式，但记住稍后处理它们
			 */
			hasexpression = true;
			continue;
		}

		if (bms_is_member(keycol - FirstLowInvalidHeapAttributeNumber,
						  updatedCols) ||
			bms_is_member(keycol - FirstLowInvalidHeapAttributeNumber,
						  extraUpdatedCols))
		{
			/* 键列已变更 -- 不为此索引传递提示 */
			indexInfo->ii_IndexUnchanged = false;
			return false;
		}
	}

	/*
	 * 如果执行到这里且索引没有表达式，则返回 true，以便 index_insert()
	 * 调用继续传递 'indexUnchanged' = true 提示。
	 *
	 * _没有_ 与已更新属性重叠的已索引键属性（再加上完全没有索引表达式）
	 * 表明，该索引作为一个整体在逻辑上未因 UPDATE 而改变。
	 */
	if (!hasexpression)
	{
		indexInfo->ii_IndexUnchanged = true;
		return true;
	}

	/*
	 * 只需要向辅助函数 expression_tree_walker 传递一个 bms。
	 * 在没有额外列的常见情况下避免分配内存。
	 */
	if (!extraUpdatedCols)
		allUpdatedCols = updatedCols;
	else
		allUpdatedCols = bms_union(updatedCols, extraUpdatedCols);

	/*
	 * 对于存在索引表达式的情况，我们需要稍微多花点工夫，但原理与之前相同：
	 * 尝试寻找与已知已更新列重叠的列（实际上是 Var）。
	 *
	 * 如果找到任何匹配的 Var，就不为该索引传递提示。否则传递提示。
	 */
	idxExprs = RelationGetIndexExpressions(indexRelation);
	hasexpression = index_expression_changed_walker((Node *) idxExprs,
													allUpdatedCols);
	list_free(idxExprs);
	if (extraUpdatedCols)
		bms_free(allUpdatedCols);

	if (hasexpression)
	{
		indexInfo->ii_IndexUnchanged = false;
		return false;
	}

	/*
	 * 故意不考虑索引谓词。即使结果关系的 "更新后元组" 没有对应的索引元组
	 * （这在部分索引中是可能的，只要满足通常条件），我们也应该给出该提示。
	 */
	indexInfo->ii_IndexUnchanged = true;
	return true;
}

/*
 * index_unchanged_by_update() 的索引表达式辅助函数。
 *
 * 当找到出现在 allUpdatedCols 中的 Var 时返回 true。
 */
static bool
index_expression_changed_walker(Node *node, Bitmapset *allUpdatedCols)
{
	if (node == NULL)
		return false;

	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		if (bms_is_member(var->varattno - FirstLowInvalidHeapAttributeNumber,
						  allUpdatedCols))
		{
			/* Var 已更新 -- 表示不应传递提示 */
			return true;
		}

		/* 仍未找到不传递提示的理由 */
		return false;
	}

	return expression_tree_walker(node, index_expression_changed_walker,
								  allUpdatedCols);
}

/*
 * ExecWithoutOverlapsNotEmpty - 如果元组在给定属性上包含空范围或
 * 空多范围，则抛出错误。
 */
static void
ExecWithoutOverlapsNotEmpty(Relation rel, NameData attname, Datum attval, char typtype, Oid atttypid)
{
	bool		isempty;
	RangeType  *r;
	MultirangeType *mr;

	switch (typtype)
	{
		case TYPTYPE_RANGE:
			r = DatumGetRangeTypeP(attval);
			isempty = RangeIsEmpty(r);
			break;
		case TYPTYPE_MULTIRANGE:
			mr = DatumGetMultirangeTypeP(attval);
			isempty = MultirangeIsEmpty(mr);
			break;
		default:
			elog(ERROR, "WITHOUT OVERLAPS column \"%s\" is not a range or multirange",
				 NameStr(attname));
	}

	/* 报告 CHECK_VIOLATION */
	if (isempty)
		ereport(ERROR,
				(errcode(ERRCODE_CHECK_VIOLATION),
				 errmsg("empty WITHOUT OVERLAPS value found in column \"%s\" in relation \"%s\"",
						NameStr(attname), RelationGetRelationName(rel))));
}
