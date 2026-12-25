/*-------------------------------------------------------------------------
 *
 * execPartition.c
 * 	  分区的支持例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/execPartition.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/table.h"
#include "access/tableam.h"
#include "access/tupconvert.h"
#include "catalog/index.h"
#include "catalog/partition.h"
#include "executor/execPartition.h"
#include "executor/executor.h"
#include "executor/nodeModifyTable.h"
#include "foreign/fdwapi.h"
#include "mb/pg_wchar.h"
#include "miscadmin.h"
#include "partitioning/partbounds.h"
#include "partitioning/partdesc.h"
#include "partitioning/partprune.h"
#include "rewrite/rewriteManip.h"
#include "utils/acl.h"
#include "utils/injection_point.h"
#include "utils/lsyscache.h"
#include "utils/partcache.h"
#include "utils/rls.h"
#include "utils/ruleutils.h"


/*-----------------------
 * PartitionTupleRouting - 封装将插入分区表的元组路由到其某个叶子分区
 * 所需的全部信息。
 *
 * partition_root
 * 		作为命令目标的分区表。
 *
 * partition_dispatch_info
 * 		包含 'max_dispatch' 个元素的数组，每个元素指向一个 PartitionDispatch
 * 		对象，对应元组路由所触及的每一个分区表。目标分区表的条目 *始终*
 * 		位于该数组的第 0 个元素中。有关如何索引此数组的详细信息，请参见
 * 		PartitionDispatchData->indexes 的注释。
 *
 * nonleaf_partitions
 * 		包含 'max_dispatch' 个元素的数组，每个元素指向非叶子分区的伪
 * 		ResultRelInfo 对象，用于检查分区约束。
 *
 * num_dispatch
 * 		当前存储在 'partition_dispatch_info' 数组中的项数。同时也作为
 * 		需要存储新 PartitionDispatch 对象时下一个空闲数组元素的下标。
 *
 * max_dispatch
 * 		'partition_dispatch_info' 数组当前已分配的大小。
 *
 * partitions
 * 		包含 'max_partitions' 个元素的数组，每个元素指向元组路由所触及的
 * 		每个叶子分区的 ResultRelInfo。其中一部分指针借自所属的
 * 		ModifyTableState 节点，其余则是专门为元组路由构建的。有关如何索引
 * 		此数组的详细信息，请参见 PartitionDispatchData->indexes 的注释。
 *
 * is_borrowed_rel
 * 		包含 'max_partitions' 个布尔值的数组，记录 'partitions' 中的给定
 * 		条目是指向从所属 ModifyTableState 节点借来的 ResultRelInfo 指针，
 * 		还是在此处构建的。
 *
 * num_partitions
 * 		当前存储在 'partitions' 数组中的项数。同时也作为需要存储新
 * 		ResultRelInfo 对象时下一个空闲数组元素的下标。
 *
 * max_partitions
 * 		'partitions' 数组当前已分配的大小。
 *
 * memcxt
 * 		用于分配子结构体的内存上下文。
 * -----------------------
 */
struct PartitionTupleRouting
{
	Relation	partition_root;
	PartitionDispatch *partition_dispatch_info;
	ResultRelInfo **nonleaf_partitions;
	int			num_dispatch;
	int			max_dispatch;
	ResultRelInfo **partitions;
	bool	   *is_borrowed_rel;
	int			num_partitions;
	int			max_partitions;
	MemoryContext memcxt;
};

/*-----------------------
 * PartitionDispatch - 将元组路由到某个分区层次结构中任意分区所需的单个
 * 分区表信息。PartitionDispatch 总是封装在 PartitionTupleRouting 结构体
 * 内部，并存储在其 'partition_dispatch_info' 数组中。
 *
 * reldesc
 * 		该表的关系描述符
 *
 * key
 * 		该表的分区键信息
 *
 * keystate
 * 		分区键中表达式所需的执行状态
 *
 * partdesc
 * 		该表的分区描述符
 *
 * tupslot
 * 		用该表的元组描述符初始化的独立 TupleTableSlot；如果与父表之间
 * 		不需要进行元组转换，则为 NULL。
 *
 * tupmap
 * 		用于将父表行类型转换为该表行类型的 TupleConversionMap
 * 		（在即将通过该表路由元组之前提取元组分区键时使用）。如果不需要
 * 		进行元组转换，则存储 NULL。
 *
 * indexes
 * 		包含 partdesc->nparts 个元素的数组。对于叶子分区，其下标对应于
 * 		封装它的 PartitionTupleRouting 的 partitions 数组中该分区的
 * 		ResultRelInfo。对于子分区表，其下标对应于 partition_dispatch_info
 * 		数组中它的 PartitionDispatch。-1 表示尚未在 PartitionTupleRouting
 * 		中为该分区分配任何内容。
 * -----------------------
 */
typedef struct PartitionDispatchData
{
	Relation	reldesc;
	PartitionKey key;
	List	   *keystate;		/* ExprState 列表 */
	PartitionDesc partdesc;
	TupleTableSlot *tupslot;
	AttrMap    *tupmap;
	int			indexes[FLEXIBLE_ARRAY_MEMBER];
}			PartitionDispatchData;


static ResultRelInfo *ExecInitPartitionInfo(ModifyTableState *mtstate,
											EState *estate, PartitionTupleRouting *proute,
											PartitionDispatch dispatch,
											ResultRelInfo *rootResultRelInfo,
											int partidx);
static void ExecInitRoutingInfo(ModifyTableState *mtstate,
								EState *estate,
								PartitionTupleRouting *proute,
								PartitionDispatch dispatch,
								ResultRelInfo *partRelInfo,
								int partidx,
								bool is_borrowed_rel);
static PartitionDispatch ExecInitPartitionDispatchInfo(EState *estate,
													   PartitionTupleRouting *proute,
													   Oid partoid, PartitionDispatch parent_pd,
													   int partidx, ResultRelInfo *rootResultRelInfo);
static void FormPartitionKeyDatum(PartitionDispatch pd,
								  TupleTableSlot *slot,
								  EState *estate,
								  Datum *values,
								  bool *isnull);
static int	get_partition_for_tuple(PartitionDispatch pd, const Datum *values,
									const bool *isnull);
static char *ExecBuildSlotPartitionKeyDescription(Relation rel,
												  const Datum *values,
												  const bool *isnull,
												  int maxfieldlen);
static List *adjust_partition_colnos(List *colnos, ResultRelInfo *leaf_part_rri);
static List *adjust_partition_colnos_using_map(List *colnos, AttrMap *attrMap);
static PartitionPruneState *CreatePartitionPruneState(EState *estate,
													  PartitionPruneInfo *pruneinfo,
													  Bitmapset **all_leafpart_rtis);
static void InitPartitionPruneContext(PartitionPruneContext *context,
									  List *pruning_steps,
									  PartitionDesc partdesc,
									  PartitionKey partkey,
									  PlanState *planstate,
									  ExprContext *econtext);
static void InitExecPartitionPruneContexts(PartitionPruneState *prunestate,
										   PlanState *parent_plan,
										   Bitmapset *initially_valid_subplans,
										   int n_total_subplans);
static void find_matching_subplans_recurse(PartitionPruningData *prunedata,
										   PartitionedRelPruningData *pprune,
										   bool initial_prune,
										   Bitmapset **validsubplans,
										   Bitmapset **validsubplan_rtis);


/*
 * ExecSetupPartitionTupleRouting - 设置分区表元组路由期间所需的信息，
 * 将其封装在 PartitionTupleRouting 中并返回。
 *
 * 调用者必须在调用 ExecFindPartition() 时使用返回的 PartitionTupleRouting。
 * 分区的实际 ResultRelInfo 仅在首次找到该分区时分配。
 *
 * 使用当前内存上下文来分配该结构体以及稍后将从其中分配的所有子结构体。
 * 通常应该是 estate->es_query_cxt。
 */
PartitionTupleRouting *
ExecSetupPartitionTupleRouting(EState *estate, Relation rel)
{
	PartitionTupleRouting *proute;

	/*
	 * 在此我们尽量减少设置 PartitionTupleRouting 的开销。每个分区的 ResultRelInfo
	 * 都是按需构建的，仅在实际需要将元组路由到该分区时才会构建。原因在于，
	 * INSERT 向分区表插入单个元组是一种常见情况，必须足够快速。
	 */
	proute = palloc0_object(PartitionTupleRouting);
	proute->partition_root = rel;
	proute->memcxt = CurrentMemoryContext;
	/* 其余成员通过清零初始化 */

	/*
	 * 初始化该表的 PartitionDispatch 对象。这里我们将父表传为 NULL，
	 * 因为我们不需要关心目标分区表的任何父表。
	 */
	ExecInitPartitionDispatchInfo(estate, proute, RelationGetRelid(rel),
								  NULL, 0, NULL);

	return proute;
}

/*
 * ExecFindPartition -- 返回 *slot 中包含的元组所属叶子分区的 ResultRelInfo。
 *
 * 如果该分区的 ResultRelInfo 在 'proute' 中尚不存在，我们就设置一个，
 * 或复用 mtstate 的 resultRelInfo 数组中的一个。复用 mtstate 中的
 * ResultRelInfo 时，我们会验证该关系是 INSERT 的有效目标，并初始化
 * 元组路由信息。
 *
 * rootResultRelInfo 是查询中命名的关系。
 *
 * estate 必须非 NULL；我们需要它来计算分区键中的任何表达式。此外，
 * 它的每元组上下文用作求值临时空间。
 *
 * 如果未找到叶子分区，此例程会报错并给出恰当的错误消息。如果找到的
 * 目标分区不是 INSERT 的有效目标，也可能会引发错误。
 */
ResultRelInfo *
ExecFindPartition(ModifyTableState *mtstate,
				  ResultRelInfo *rootResultRelInfo,
				  PartitionTupleRouting *proute,
				  TupleTableSlot *slot, EState *estate)
{
	PartitionDispatch *pd = proute->partition_dispatch_info;
	Datum		values[PARTITION_MAX_KEYS];
	bool		isnull[PARTITION_MAX_KEYS];
	Relation	rel;
	PartitionDispatch dispatch;
	PartitionDesc partdesc;
	ExprContext *ecxt = GetPerTupleExprContext(estate);
	TupleTableSlot *ecxt_scantuple_saved = ecxt->ecxt_scantuple;
	TupleTableSlot *rootslot = slot;
	TupleTableSlot *myslot = NULL;
	MemoryContext oldcxt;
	ResultRelInfo *rri = NULL;

	/* 此处使用每元组上下文以避免内存泄漏 */
	oldcxt = MemoryContextSwitchTo(GetPerTupleMemoryContext(estate));

	/*
	 * 首先检查根表的分区约束（如果有的话）。如果元组本身不属于根表，
	 * 就没有必要对它进行路由。
	 */
	if (rootResultRelInfo->ri_RelationDesc->rd_rel->relispartition)
		ExecPartitionCheck(rootResultRelInfo, slot, estate, true);

	/* 从根分区表开始 */
	dispatch = pd[0];
	while (dispatch != NULL)
	{
		int			partidx = -1;
		bool		is_leaf;

		CHECK_FOR_INTERRUPTS();

		rel = dispatch->reldesc;
		partdesc = dispatch->partdesc;

		/*
		 * 从元组中提取分区键。FormPartitionKeyDatum() 调用的表达式求值机制
		 * 要求 ecxt_scantuple 指向正确的元组槽。如果当前分区层级的表与父表具有
		 * 不同的元组描述符，那么该槽可能已与用于父表的槽不同。因此相应地更新
		 * ecxt_scantuple。
		 */
		ecxt->ecxt_scantuple = slot;
		FormPartitionKeyDatum(dispatch, slot, estate, values, isnull);

		/*
		 * 如果该分区表没有分区，或没有对应这些值的分区，则报错。
		 */
		if (partdesc->nparts == 0 ||
			(partidx = get_partition_for_tuple(dispatch, values, isnull)) < 0)
		{
			char	   *val_desc;

			val_desc = ExecBuildSlotPartitionKeyDescription(rel,
															values, isnull, 64);
			Assert(OidIsValid(RelationGetRelid(rel)));
			ereport(ERROR,
					(errcode(ERRCODE_CHECK_VIOLATION),
					 errmsg("no partition of relation \"%s\" found for row",
							RelationGetRelationName(rel)),
					 val_desc ?
					 errdetail("Partition key of the failing row contains %s.",
							   val_desc) : 0,
					 errtable(rel)));
		}

		is_leaf = partdesc->is_leaf[partidx];
		if (is_leaf)
		{
			/*
			 * 已到达叶子分区 -- 完成。查看是否已经为该分区准备好了 ResultRelInfo。
			 */
			if (likely(dispatch->indexes[partidx] >= 0))
			{
				/* ResultRelInfo 已构建 */
				Assert(dispatch->indexes[partidx] < proute->num_partitions);
				rri = proute->partitions[dispatch->indexes[partidx]];
			}
			else
			{
				/*
				 * 如果所属 ModifyTableState 节点已知该分区，我们可以复用那个 ResultRelInfo，
				 * 而不必使用 ExecInitPartitionInfo() 创建一个新的。
				 */
				rri = ExecLookupResultRelByOid(mtstate,
											   partdesc->oids[partidx],
											   true, false);
				if (rri)
				{
					ModifyTable *node = (ModifyTable *) mtstate->ps.plan;

					/* 验证此 ResultRelInfo 允许执行 INSERT */
					CheckValidResultRel(rri, CMD_INSERT,
										node ? node->onConflictAction : ONCONFLICT_NONE,
										NIL);

					/*
					 * 初始化将当前及后续元组插入该分区（路由至该分区）所需的信息。
					 */
					ExecInitRoutingInfo(mtstate, estate, proute, dispatch,
										rri, partidx, true);
				}
				else
				{
					/* 我们需要创建一个新的。 */
					rri = ExecInitPartitionInfo(mtstate, estate, proute,
												dispatch,
												rootResultRelInfo, partidx);
				}
			}
			Assert(rri != NULL);

			/* 发出终止循环的信号 */
			dispatch = NULL;
		}
		else
		{
			/*
			 * 该分区是子分区表；获取其 PartitionDispatch
			 */
			if (likely(dispatch->indexes[partidx] >= 0))
			{
				/* 已构建。 */
				Assert(dispatch->indexes[partidx] < proute->num_dispatch);

				rri = proute->nonleaf_partitions[dispatch->indexes[partidx]];

				/*
				 * 向下移动到下一个分区层级并再次搜索，直到找到匹配该元组的叶子分区
				 */
				dispatch = pd[dispatch->indexes[partidx]];
			}
			else
			{
				/* 尚未构建。现在就构建它。 */
				PartitionDispatch subdispatch;

				/*
				 * 创建新的 PartitionDispatch。我们将当前的 PartitionDispatch 作为父级传入
				 */
				subdispatch = ExecInitPartitionDispatchInfo(estate,
															proute,
															partdesc->oids[partidx],
															dispatch, partidx,
															mtstate->rootResultRelInfo);
				Assert(dispatch->indexes[partidx] >= 0 &&
					   dispatch->indexes[partidx] < proute->num_dispatch);

				rri = proute->nonleaf_partitions[dispatch->indexes[partidx]];
				dispatch = subdispatch;
			}

			/*
			 * 如果与前一个父表的布局不同，则将元组转换为新父表的布局。
			 */
			if (dispatch->tupslot)
			{
				AttrMap    *map = dispatch->tupmap;
				TupleTableSlot *tempslot = myslot;

				myslot = dispatch->tupslot;
				slot = execute_attr_map_slot(map, slot, myslot);

				if (tempslot != NULL)
					ExecClearTuple(tempslot);
			}
		}

		/*
		 * 如果此分区是默认分区，我们现在必须检查它的分区约束，该约束可能由于
		 * 并发地向父表添加新分区而发生了变化。
		 *
		 * （我们在此处执行此检查，而不依赖 ExecInsert 来执行，是因为我们不想
		 * 漏掉非叶子分区的检查。）
		 */
		if (partidx == partdesc->boundinfo->default_index)
		{
			/*
			 * 元组必须与分区的布局相匹配，才能成功求值约束表达式。如果分区是
			 * 子分区表，上述代码已经保证了这一点；但对于叶子分区，元组仍然匹配
			 * 父表的布局。
			 *
			 * 注意，我们有从根表到当前分区的转换映射，但没有从直接父表到当前分区的
			 * 转换映射。因此如果需要转换，就从根槽进行转换；如果不需要，就原样使用
			 * 根槽。
			 */
			if (is_leaf)
			{
				TupleConversionMap *map = ExecGetRootToChildMap(rri, estate);

				if (map)
					slot = execute_attr_map_slot(map->attrMap, rootslot,
												 rri->ri_PartitionTupleSlot);
				else
					slot = rootslot;
			}

			ExecPartitionCheck(rri, slot, estate, true);
		}
	}

	/* 释放最底层父表专用槽中的元组。 */
	if (myslot != NULL)
		ExecClearTuple(myslot);
	/* 并恢复 ecxt 的 scantuple */
	ecxt->ecxt_scantuple = ecxt_scantuple_saved;
	MemoryContextSwitchTo(oldcxt);

	return rri;
}

/*
 * IsIndexCompatibleAsArbiter
 * 		如果两个索引在 INSERT ON CONFLICT 的用途上是相同的，则返回 true。
 *
 * 仅支持同一关系的索引。
 */
static bool
IsIndexCompatibleAsArbiter(Relation arbiterIndexRelation,
						   IndexInfo *arbiterIndexInfo,
						   Relation indexRelation,
						   IndexInfo *indexInfo)
{
	Assert(arbiterIndexRelation->rd_index->indrelid == indexRelation->rd_index->indrelid);

	/* 是否唯一必须一致 */
	if (arbiterIndexInfo->ii_Unique != indexInfo->ii_Unique)
		return false;

	/* 目前不支持比较排他索引。 */
	if (arbiterIndexInfo->ii_ExclusionOps != NULL ||
		indexInfo->ii_ExclusionOps != NULL)
		return false;

	/* "nulls not distinct" 条件必须一致 */
	if (arbiterIndexInfo->ii_NullsNotDistinct !=
		indexInfo->ii_NullsNotDistinct)
		return false;

	/* 键属性数量必须一致 */
	if (arbiterIndexInfo->ii_NumIndexKeyAttrs !=
		indexInfo->ii_NumIndexKeyAttrs)
		return false;

	for (int i = 0; i < arbiterIndexInfo->ii_NumIndexKeyAttrs; i++)
	{
		if (arbiterIndexRelation->rd_indcollation[i] !=
			indexRelation->rd_indcollation[i])
			return false;

		if (arbiterIndexRelation->rd_opfamily[i] !=
			indexRelation->rd_opfamily[i])
			return false;

		if (arbiterIndexRelation->rd_index->indkey.values[i] !=
			indexRelation->rd_index->indkey.values[i])
			return false;
	}

	if (list_difference(RelationGetIndexExpressions(arbiterIndexRelation),
						RelationGetIndexExpressions(indexRelation)) != NIL)
		return false;

	if (list_difference(RelationGetIndexPredicate(arbiterIndexRelation),
						RelationGetIndexPredicate(indexRelation)) != NIL)
		return false;
	return true;
}

/*
 * ExecInitPartitionInfo
 * 		锁定分区并初始化 ResultRelInfo。同时为该分区设置其他信息，
 * 		并将其存储在 proute->partitions 数组的下一个空槽中。
 *
 * 返回 ResultRelInfo
 */
static ResultRelInfo *
ExecInitPartitionInfo(ModifyTableState *mtstate, EState *estate,
					  PartitionTupleRouting *proute,
					  PartitionDispatch dispatch,
					  ResultRelInfo *rootResultRelInfo,
					  int partidx)
{
	ModifyTable *node = (ModifyTable *) mtstate->ps.plan;
	Oid			partOid = dispatch->partdesc->oids[partidx];
	Relation	partrel;
	int			firstVarno = mtstate->resultRelInfo[0].ri_RangeTableIndex;
	Relation	firstResultRel = mtstate->resultRelInfo[0].ri_RelationDesc;
	ResultRelInfo *leaf_part_rri;
	MemoryContext oldcxt;
	AttrMap    *part_attmap = NULL;
	bool		found_whole_row;

	oldcxt = MemoryContextSwitchTo(proute->memcxt);

	partrel = table_open(partOid, RowExclusiveLock);

	leaf_part_rri = makeNode(ResultRelInfo);
	InitResultRelInfo(leaf_part_rri,
					  partrel,
					  0,
					  rootResultRelInfo,
					  estate->es_instrument);

	/*
	 * 验证结果关系是 INSERT 的有效目标。分区键的 UPDATE 会变成 DELETE+INSERT
	 * 操作，因此当操作为 CMD_UPDATE 时仍需要进行此检查。
	 */
	CheckValidResultRel(leaf_part_rri, CMD_INSERT,
						node ? node->onConflictAction : ONCONFLICT_NONE, NIL);

	/*
	 * 打开分区索引。用户可能要求在此叶子分区内检查冲突，并在冲突时执行
	 * "nothing" 而不是抛出错误。通过初始化 ExecInsert() 执行投机插入
	 * 所需的索引信息，为这种情况做好准备。
	 */
	if (partrel->rd_rel->relhasindex &&
		leaf_part_rri->ri_IndexRelationDescs == NULL)
		ExecOpenIndices(leaf_part_rri,
						(node != NULL &&
						 node->onConflictAction != ONCONFLICT_NONE));

	/*
	 * 为该分区构建 WITH CHECK OPTION 约束。注意，我们没有在规划器中为各分区
	 * 构建 withCheckOptionList，但简单地转换 varattnos 就已足够。这仅发生在
	 * INSERT 情况，或未找到可复用结果关系的 UPDATE/MERGE 元组路由情况。
	 */
	if (node && node->withCheckOptionLists != NIL)
	{
		List	   *wcoList;
		List	   *wcoExprs = NIL;
		ListCell   *ll;

		/*
		 * 在针对分区表的 INSERT 情况中，只有一个计划。同样地，也只有一个 WCO
		 * 列表，而不是每个分区一个。对于 UPDATE/MERGE，计划有多少个，WCO 列表
		 * 就有多少个。
		 */
		Assert((node->operation == CMD_INSERT &&
				list_length(node->withCheckOptionLists) == 1 &&
				list_length(node->resultRelations) == 1) ||
			   (node->operation == CMD_UPDATE &&
				list_length(node->withCheckOptionLists) ==
				list_length(node->resultRelations)) ||
			   (node->operation == CMD_MERGE &&
				list_length(node->withCheckOptionLists) ==
				list_length(node->resultRelations)));

		/*
		 * 使用第一个计划的 WCO 列表作为参考，以计算此分区 WCO 列表的 attno。
		 * 在 INSERT 情况中，它指向根分区表；而在 UPDATE 元组路由情况中，它指向
		 * mtstate->resultRelInfo 数组中的第一个分区。无论哪种情况，该关系与此分区
		 * 都应具有相同的列，因此我们应该能够成功映射属性。
		 */
		wcoList = linitial(node->withCheckOptionLists);

		/*
		 * 将其中的 Var 转换为包含此分区的属性号。
		 */
		part_attmap =
			build_attrmap_by_name(RelationGetDescr(partrel),
								  RelationGetDescr(firstResultRel),
								  false);
		wcoList = (List *)
			map_variable_attnos((Node *) wcoList,
								firstVarno, 0,
								part_attmap,
								RelationGetForm(partrel)->reltype,
								&found_whole_row);
		/* 我们忽略 found_whole_row 的值。 */

		foreach(ll, wcoList)
		{
			WithCheckOption *wco = lfirst_node(WithCheckOption, ll);
			ExprState  *wcoExpr = ExecInitQual(castNode(List, wco->qual),
											   &mtstate->ps);

			wcoExprs = lappend(wcoExprs, wcoExpr);
		}

		leaf_part_rri->ri_WithCheckOptions = wcoList;
		leaf_part_rri->ri_WithCheckOptionExprs = wcoExprs;
	}

	/*
	 * 为该分区构建 RETURNING 投影。注意，我们没有在规划器中为各分区构建
	 * returningList，但简单地转换 varattnos 就已足够。这仅发生在 INSERT
	 * 情况，或未找到可复用结果关系的 UPDATE/MERGE 元组路由情况。
	 */
	if (node && node->returningLists != NIL)
	{
		TupleTableSlot *slot;
		ExprContext *econtext;
		List	   *returningList;

		/* 参见上面关于 WCO 列表的注释。 */
		Assert((node->operation == CMD_INSERT &&
				list_length(node->returningLists) == 1 &&
				list_length(node->resultRelations) == 1) ||
			   (node->operation == CMD_UPDATE &&
				list_length(node->returningLists) ==
				list_length(node->resultRelations)) ||
			   (node->operation == CMD_MERGE &&
				list_length(node->returningLists) ==
				list_length(node->resultRelations)));

		/*
		 * 使用第一个计划的 RETURNING 列表作为参考，以计算此分区 RETURNING 列表
		 * 的 attno。有关为何这样可行，更多细节参见上面关于 WCO 列表的注释。
		 */
		returningList = linitial(node->returningLists);

		/*
		 * 将其中的 Var 转换为包含此分区的属性号。
		 */
		if (part_attmap == NULL)
			part_attmap =
				build_attrmap_by_name(RelationGetDescr(partrel),
									  RelationGetDescr(firstResultRel),
									  false);
		returningList = (List *)
			map_variable_attnos((Node *) returningList,
								firstVarno, 0,
								part_attmap,
								RelationGetForm(partrel)->reltype,
								&found_whole_row);
		/* 我们忽略 found_whole_row 的值。 */

		leaf_part_rri->ri_returningList = returningList;

		/*
		 * 初始化投影本身。
		 *
		 * 使用在 ExecInitModifyTable() 中为投影输出设置的槽和表达式上下文。
		 */
		Assert(mtstate->ps.ps_ResultTupleSlot != NULL);
		slot = mtstate->ps.ps_ResultTupleSlot;
		Assert(mtstate->ps.ps_ExprContext != NULL);
		econtext = mtstate->ps.ps_ExprContext;
		leaf_part_rri->ri_projectReturning =
			ExecBuildProjectionInfo(returningList, econtext, slot,
									&mtstate->ps, RelationGetDescr(partrel));
	}

	/* 设置将元组路由到该分区所需的信息。 */
	ExecInitRoutingInfo(mtstate, estate, proute, dispatch,
						leaf_part_rri, partidx, false);

	/*
	 * 如果存在 ON CONFLICT 子句，则为其初始化状态。
	 */
	if (node && node->onConflictAction != ONCONFLICT_NONE)
	{
		TupleDesc	partrelDesc = RelationGetDescr(partrel);
		ExprContext *econtext = mtstate->ps.ps_ExprContext;
		List	   *arbiterIndexes = NIL;
		int			additional_arbiters = 0;

		/*
		 * 如果存在仲裁索引列表，将其映射到该分区中的索引列表。我们还会为其中
		 * 任何索引添加所有 "完全相同的索引"，以覆盖某个索引正在被并发重建索引
		 * 的情况。
		 */
		if (rootResultRelInfo->ri_onConflictArbiterIndexes != NIL)
		{
			List	   *unparented_idxs = NIL,
					   *arbiters_listidxs = NIL,
					   *ancestors_seen = NIL;

			for (int listidx = 0; listidx < leaf_part_rri->ri_NumIndices; listidx++)
			{
				Oid			indexoid;
				List	   *ancestors;

				/*
				 * 如果该索引的某个祖先在根表的仲裁列表中，则将此索引作为该分区的
				 * 仲裁索引。否则，如果该索引没有父索引，则先记录下来，以防
				 * REINDEX CONCURRENTLY 正在处理其中一个仲裁索引。
				 *
				 * 然而，如果两个索引看似拥有同一个父索引，则将第二个索引视为没有
				 * 父索引。这听起来有违直觉，但如果运行 REINDEX CONCURRENTLY 的事务
				 * 恰好在另一个进程于此循环中检查这两个索引之间提交，就可能发生这种
				 * 情况。这样做的效果是同时将第二个索引也作为仲裁索引。
				 *
				 * XXX get_partition_ancestors 会扫描 pg_inherits，这不仅很慢，而且
				 * 意味着每次循环迭代都可能使目录快照失效（参见
				 * GetNonHistoricCatalogSnapshot）。是否可以考虑使用 syscache 或其他
				 * 方式进行缓存？
				 */
				indexoid = RelationGetRelid(leaf_part_rri->ri_IndexRelationDescs[listidx]);
				ancestors = get_partition_ancestors(indexoid);
				INJECTION_POINT("exec-init-partition-after-get-partition-ancestors", NULL);

				if (ancestors != NIL &&
					!list_member_oid(ancestors_seen, linitial_oid(ancestors)))
				{
					foreach_oid(parent_idx, rootResultRelInfo->ri_onConflictArbiterIndexes)
					{
						if (list_member_oid(ancestors, parent_idx))
						{
							ancestors_seen = lappend_oid(ancestors_seen, linitial_oid(ancestors));
							arbiterIndexes = lappend_oid(arbiterIndexes, indexoid);
							arbiters_listidxs = lappend_int(arbiters_listidxs, listidx);
							break;
						}
					}
				}
				else
					unparented_idxs = lappend_int(unparented_idxs, listidx);

				list_free(ancestors);
			}

			/*
			 * 如果我们发现了任何没有祖先的索引，那么某个仲裁索引可能正在经历
			 * 并发重建索引。将所有无父索引与仲裁索引进行匹配；将匹配的无父索引
			 * 添加为 "额外仲裁索引"。
			 *
			 * 这一点至关重要，可确保在 REINDEX CONCURRENTLY 期间所有并发事务使用
			 * 相同的集合作为仲裁索引，以避免虚假的 "重复键" 错误。
			 */
			if (unparented_idxs && arbiterIndexes)
			{
				foreach_int(unparented_i, unparented_idxs)
				{
					Relation	unparented_rel;
					IndexInfo  *unparented_ii;

					unparented_rel = leaf_part_rri->ri_IndexRelationDescs[unparented_i];
					unparented_ii = leaf_part_rri->ri_IndexRelationInfo[unparented_i];

					Assert(!list_member_oid(arbiterIndexes,
											unparented_rel->rd_index->indexrelid));

					/* 忽略尚未就绪的索引 */
					if (!unparented_ii->ii_ReadyForInserts)
						continue;

					foreach_int(arbiter_i, arbiters_listidxs)
					{
						Relation	arbiter_rel;
						IndexInfo  *arbiter_ii;

						arbiter_rel = leaf_part_rri->ri_IndexRelationDescs[arbiter_i];
						arbiter_ii = leaf_part_rri->ri_IndexRelationInfo[arbiter_i];

						/*
						 * 如果无祖先索引与仲裁索引兼容，则也将该无祖先索引作为仲裁索引。
						 */
						if (IsIndexCompatibleAsArbiter(arbiter_rel,
													   arbiter_ii,
													   unparented_rel,
													   unparented_ii))
						{
							arbiterIndexes = lappend_oid(arbiterIndexes,
														 unparented_rel->rd_index->indexrelid);
							additional_arbiters++;
							break;
						}
					}
				}
			}
			list_free(unparented_idxs);
			list_free(arbiters_listidxs);
			list_free(ancestors_seen);
		}

		/*
		 * 我们预期在此分区上找到的仲裁索引数量等于根表拥有的数量，再加上
		 * 我们找到的 "额外仲裁索引"（即正在被并发重建的那些）的数量。
		 */
		if (list_length(rootResultRelInfo->ri_onConflictArbiterIndexes) !=
			list_length(arbiterIndexes) - additional_arbiters)
			elog(ERROR, "invalid arbiter index list");
		leaf_part_rri->ri_onConflictArbiterIndexes = arbiterIndexes;

		/*
		 * 在 DO UPDATE 和 DO SELECT 情况中，我们还有一些额外的状态需要初始化。
		 */
		if (node->onConflictAction == ONCONFLICT_UPDATE ||
			node->onConflictAction == ONCONFLICT_SELECT)
		{
			OnConflictActionState *onconfl = makeNode(OnConflictActionState);
			TupleConversionMap *map;

			map = ExecGetRootToChildMap(leaf_part_rri, estate);

			Assert(node->onConflictSet != NIL ||
				   node->onConflictAction == ONCONFLICT_SELECT);
			Assert(rootResultRelInfo->ri_onConflict != NULL);

			leaf_part_rri->ri_onConflict = onconfl;

			/* DO SELECT [FOR UPDATE/SHARE] 的锁强度 */
			onconfl->oc_LockStrength =
				rootResultRelInfo->ri_onConflict->oc_LockStrength;

			/*
			 * 每个分区都需要一个独立的 existing 槽，因为即使元组描述符匹配，
			 * 分区也可能属于不同的 AM。
			 */
			onconfl->oc_Existing =
				table_slot_create(leaf_part_rri->ri_RelationDesc,
								  &mtstate->ps.state->es_tupleTable);

			/*
			 * 如果分区的元组描述符与根父表完全匹配（常见情况），我们可以复用
			 * 父表的大部分 ON CONFLICT 动作状态，省去大量工作。否则，需要为此分区
			 * 创建专用状态。
			 */
			if (map == NULL)
			{
				/*
				 * 从分区根表复用这些对象是安全的，因为我们每次只处理一个元组
				 * （因此不会覆盖槽中需要的数据），且任何投影的结果都独立于底层存储。
				 * 投影和 where 子句本身不存储状态，且独立于底层存储。
				 */
				onconfl->oc_ProjSlot =
					rootResultRelInfo->ri_onConflict->oc_ProjSlot;
				onconfl->oc_ProjInfo =
					rootResultRelInfo->ri_onConflict->oc_ProjInfo;
				onconfl->oc_WhereClause =
					rootResultRelInfo->ri_onConflict->oc_WhereClause;
			}
			else
			{
				/*
				 * 对于 ON CONFLICT DO UPDATE，需要转换 onConflictSet 中的表达式以适配
				 * 不同的属性号。为此，需要映射分区 varattnos 两次：第一次处理
				 * EXCLUDED 伪关系（INNER_VAR），第二次处理主目标关系（firstVarno）。
				 */
				if (node->onConflictAction == ONCONFLICT_UPDATE)
				{
					List	   *onconflset;
					List	   *onconflcols;

					onconflset = copyObject(node->onConflictSet);
					if (part_attmap == NULL)
						part_attmap =
							build_attrmap_by_name(RelationGetDescr(partrel),
												  RelationGetDescr(firstResultRel),
												  false);
					onconflset = (List *)
						map_variable_attnos((Node *) onconflset,
											INNER_VAR, 0,
											part_attmap,
											RelationGetForm(partrel)->reltype,
											&found_whole_row);
					/* 我们忽略 found_whole_row 的值。 */
					onconflset = (List *)
						map_variable_attnos((Node *) onconflset,
											firstVarno, 0,
											part_attmap,
											RelationGetForm(partrel)->reltype,
											&found_whole_row);
					/* 我们忽略 found_whole_row 的值。 */

					/*
					 * 最后，调整目标 colnos 以匹配该分区。
					 */
					onconflcols = adjust_partition_colnos(node->onConflictCols,
														  leaf_part_rri);

					/* 为 UPDATE SET 投影创建元组槽 */
					onconfl->oc_ProjSlot =
						table_slot_create(partrel,
										  &mtstate->ps.state->es_tupleTable);

					/* 构建 UPDATE SET 投影状态 */
					onconfl->oc_ProjInfo =
						ExecBuildUpdateProjection(onconflset,
												  true,
												  onconflcols,
												  partrelDesc,
												  econtext,
												  onconfl->oc_ProjSlot,
												  &mtstate->ps);
				}

				/*
				 * 对于 ON CONFLICT DO UPDATE 和 ON CONFLICT DO SELECT，都可能存在 WHERE
				 * 子句。如果是这样，则初始化对其求值的状态，并适当映射属性号。与
				 * onConflictSet 一样，我们需要映射分区 varattnos 两次，以同时处理
				 * EXCLUDED 伪关系（INNER_VAR）和主目标关系（firstVarno）。
				 */
				if (node->onConflictWhere)
				{
					List	   *clause;

					if (part_attmap == NULL)
						part_attmap =
							build_attrmap_by_name(RelationGetDescr(partrel),
												  RelationGetDescr(firstResultRel),
												  false);

					clause = copyObject((List *) node->onConflictWhere);
					clause = (List *)
						map_variable_attnos((Node *) clause,
											INNER_VAR, 0,
											part_attmap,
											RelationGetForm(partrel)->reltype,
											&found_whole_row);
					/* 我们忽略 found_whole_row 的值。 */
					clause = (List *)
						map_variable_attnos((Node *) clause,
											firstVarno, 0,
											part_attmap,
											RelationGetForm(partrel)->reltype,
											&found_whole_row);
					/* 我们忽略 found_whole_row 的值。 */
					onconfl->oc_WhereClause =
						ExecInitQual(clause, &mtstate->ps);
				}
			}
		}
	}

	/*
	 * 由于我们刚初始化了这个 ResultRelInfo，它尚未加入挂在 estate 上的任何
	 * 列表。将其加入，以便稍后能够找到它。
	 *
	 * 注意，此列表中的条目没有预定顺序，因为分区结果关系是按需逐个初始化的。
	 */
	MemoryContextSwitchTo(estate->es_query_cxt);
	estate->es_tuple_routing_result_relations =
		lappend(estate->es_tuple_routing_result_relations,
				leaf_part_rri);

	/*
	 * 初始化处理 MERGE 所需的此分区相关信息。我们以 "第一个" 结果关系的
	 * mergeActionList 为参考，为此关系创建一份副本，并将引用属性号的内容
	 * 转换为匹配此关系的属性号。
	 *
	 * 这与 ExecInitMerge() 中的大部分逻辑重复，因此如果那边有改动，这里也要
	 * 一并查看。
	 */
	if (node && node->operation == CMD_MERGE)
	{
		List	   *firstMergeActionList = linitial(node->mergeActionLists);
		ListCell   *lc;
		ExprContext *econtext = mtstate->ps.ps_ExprContext;
		Node	   *joinCondition;

		if (part_attmap == NULL)
			part_attmap =
				build_attrmap_by_name(RelationGetDescr(partrel),
									  RelationGetDescr(firstResultRel),
									  false);

		if (unlikely(!leaf_part_rri->ri_projectNewInfoValid))
			ExecInitMergeTupleSlots(mtstate, leaf_part_rri);

		/* 初始化用于检查连接条件的状态。 */
		joinCondition =
			map_variable_attnos(linitial(node->mergeJoinConditions),
								firstVarno, 0,
								part_attmap,
								RelationGetForm(partrel)->reltype,
								&found_whole_row);
		/* 我们忽略 found_whole_row 的值。 */
		leaf_part_rri->ri_MergeJoinCondition =
			ExecInitQual((List *) joinCondition, &mtstate->ps);

		foreach(lc, firstMergeActionList)
		{
			/* 安全起见，为此关系创建一份副本。 */
			MergeAction *action = copyObject(lfirst(lc));
			MergeActionState *action_state;

			/* 为此关系生成该动作的状态 */
			action_state = makeNode(MergeActionState);
			action_state->mas_action = action;

			/* 并将该动作放入合适的列表中 */
			leaf_part_rri->ri_MergeActions[action->matchKind] =
				lappend(leaf_part_rri->ri_MergeActions[action->matchKind],
						action_state);

			switch (action->commandType)
			{
				case CMD_INSERT:

					/*
					 * 在初始化 "第一个" 结果关系时已对目标列表执行过 ExecCheckPlanOutput()，
					 * 且它对所有结果关系都是相同的。
					 */
					action_state->mas_proj =
						ExecBuildProjectionInfo(action->targetList, econtext,
												leaf_part_rri->ri_newTupleSlot,
												&mtstate->ps,
												RelationGetDescr(partrel));
					break;
				case CMD_UPDATE:

					/*
					 * 将 updateColnos 从 "第一个" 结果关系的属性号转换为此结果关系的属性号。
					 */
					if (part_attmap)
						action->updateColnos =
							adjust_partition_colnos_using_map(action->updateColnos,
															  part_attmap);
					action_state->mas_proj =
						ExecBuildUpdateProjection(action->targetList,
												  true,
												  action->updateColnos,
												  RelationGetDescr(leaf_part_rri->ri_RelationDesc),
												  econtext,
												  leaf_part_rri->ri_newTupleSlot,
												  NULL);
					break;
				case CMD_DELETE:
				case CMD_NOTHING:
					/* 无需操作 */
					break;

				default:
					elog(ERROR, "unknown action in MERGE WHEN clause");
			}

			/* 有意忽略 found_whole_row。 */
			action->qual =
				map_variable_attnos(action->qual,
									firstVarno, 0,
									part_attmap,
									RelationGetForm(partrel)->reltype,
									&found_whole_row);
			action_state->mas_whenqual =
				ExecInitQual((List *) action->qual, &mtstate->ps);
		}
	}
	MemoryContextSwitchTo(oldcxt);

	return leaf_part_rri;
}

/*
 * ExecInitRoutingInfo
 * 		设置用于在根分区表格式与分区格式之间转换元组所需的信息，
 * 		并将其记录在 PartitionTupleRouting 中。
 */
static void
ExecInitRoutingInfo(ModifyTableState *mtstate,
					EState *estate,
					PartitionTupleRouting *proute,
					PartitionDispatch dispatch,
					ResultRelInfo *partRelInfo,
					int partidx,
					bool is_borrowed_rel)
{
	MemoryContext oldcxt;
	int			rri_index;

	oldcxt = MemoryContextSwitchTo(proute->memcxt);

	/*
	 * 如果根父表和该分区具有不同的行类型，则在两者之间设置元组转换。
	 * 如果确实需要转换，还应初始化一个专门用于存储该分区转换后元组的槽。
	 * 路由后应用于元组的各种操作（如检查约束）都会引用这个槽。
	 */
	if (ExecGetRootToChildMap(partRelInfo, estate) != NULL)
	{
		Relation	partrel = partRelInfo->ri_RelationDesc;

		/*
		 * 这会钉住（pin）该分区的 TupleDesc，它将在命令结束时释放。
		 */
		partRelInfo->ri_PartitionTupleSlot =
			table_slot_create(partrel, &estate->es_tupleTable);
	}
	else
		partRelInfo->ri_PartitionTupleSlot = NULL;

	/*
	 * 如果该分区是外部表，则让 FDW 自行初始化以将元组路由到该分区。
	 */
	if (partRelInfo->ri_FdwRoutine != NULL &&
		partRelInfo->ri_FdwRoutine->BeginForeignInsert != NULL)
		partRelInfo->ri_FdwRoutine->BeginForeignInsert(mtstate, partRelInfo);

	/*
	 * 确定 FDW 是否支持批量插入并确定批量大小（FDW 可能支持批处理，但可能
	 * 针对该服务器/表或此特定查询禁用了它）。
	 *
	 * 如果 FDW 不支持批处理，我们将批量大小设为 1。
	 */
	if (partRelInfo->ri_FdwRoutine != NULL &&
		partRelInfo->ri_FdwRoutine->GetForeignModifyBatchSize &&
		partRelInfo->ri_FdwRoutine->ExecForeignBatchInsert)
		partRelInfo->ri_BatchSize =
			partRelInfo->ri_FdwRoutine->GetForeignModifyBatchSize(partRelInfo);
	else
		partRelInfo->ri_BatchSize = 1;

	Assert(partRelInfo->ri_BatchSize >= 1);

	partRelInfo->ri_CopyMultiInsertBuffer = NULL;

	/*
	 * 在 PartitionTupleRouting->partitions 数组中记录它。
	 */
	Assert(dispatch->indexes[partidx] == -1);

	rri_index = proute->num_partitions++;

	/* 按需分配或扩展数组 */
	if (proute->num_partitions >= proute->max_partitions)
	{
		if (proute->max_partitions == 0)
		{
			proute->max_partitions = 8;
			proute->partitions = palloc_array(ResultRelInfo *, proute->max_partitions);
			proute->is_borrowed_rel = palloc_array(bool, proute->max_partitions);
		}
		else
		{
			proute->max_partitions *= 2;
			proute->partitions = (ResultRelInfo **)
				repalloc(proute->partitions, sizeof(ResultRelInfo *) *
						 proute->max_partitions);
			proute->is_borrowed_rel = (bool *)
				repalloc(proute->is_borrowed_rel, sizeof(bool) *
						 proute->max_partitions);
		}
	}

	proute->partitions[rri_index] = partRelInfo;
	proute->is_borrowed_rel[rri_index] = is_borrowed_rel;
	dispatch->indexes[partidx] = rri_index;

	MemoryContextSwitchTo(oldcxt);
}

/*
 * ExecInitPartitionDispatchInfo
 * 		锁定分区表（如果尚未锁定），为该分区表初始化 PartitionDispatch，
 * 		并将其存储在 proute->partition_dispatch_info 数组的下一个可用槽中。
 * 		同时，在 parent_pd->indexes[] 数组的 partidx 元素中记录进入此数组的
 * 		下标，以便稍后能正确取回新创建的 PartitionDispatch。
 */
static PartitionDispatch
ExecInitPartitionDispatchInfo(EState *estate,
							  PartitionTupleRouting *proute, Oid partoid,
							  PartitionDispatch parent_pd, int partidx,
							  ResultRelInfo *rootResultRelInfo)
{
	Relation	rel;
	PartitionDesc partdesc;
	PartitionDispatch pd;
	int			dispatchidx;
	MemoryContext oldcxt;

	/*
	 * 对于数据修改操作，执行器最好不包含正在分离（detach）的分区，除非
	 * 运行在快照隔离（snapshot-isolation）模式下。这意味着，当向正在被并发
	 * 分离的分区插入元组时，read-committed 事务会立即收到
	 * "no partition for tuple" 错误，而 repeatable-read 模式的事务仍可以使用
	 * 此类分区。
	 */
	if (estate->es_partition_directory == NULL)
		estate->es_partition_directory =
			CreatePartitionDirectory(estate->es_query_cxt,
									 !IsolationUsesXactSnapshot());

	oldcxt = MemoryContextSwitchTo(proute->memcxt);

	/*
	 * 这里只需锁定子分区表。根分区表在查询的 rtable 中被引用，因此已经
	 * 被锁定。
	 */
	if (partoid != RelationGetRelid(proute->partition_root))
		rel = table_open(partoid, RowExclusiveLock);
	else
		rel = proute->partition_root;
	partdesc = PartitionDirectoryLookup(estate->es_partition_directory, rel);

	pd = (PartitionDispatch) palloc(offsetof(PartitionDispatchData, indexes) +
									partdesc->nparts * sizeof(int));
	pd->reldesc = rel;
	pd->key = RelationGetPartitionKey(rel);
	pd->keystate = NIL;
	pd->partdesc = partdesc;
	if (parent_pd != NULL)
	{
		TupleDesc	tupdesc = RelationGetDescr(rel);

		/*
		 * 对于列顺序与其直接父分区表不同的子分区表，我们必须存储一个用其
		 * 元组描述符初始化的元组表槽，以及一个将元组从其父表行类型转换为
		 * 自身行类型的元组转换映射。这是为了确保在为元组路由计算分区键时，
		 * 我们使用正确的元组描述符查看正确的行。
		 */
		pd->tupmap = build_attrmap_by_name_if_req(RelationGetDescr(parent_pd->reldesc),
												  tupdesc,
												  false);
		pd->tupslot = pd->tupmap ?
			MakeSingleTupleTableSlot(tupdesc, &TTSOpsVirtual) : NULL;
	}
	else
	{
		/* 根分区表不需要此项 */
		pd->tupmap = NULL;
		pd->tupslot = NULL;
	}

	/*
	 * 用 -1 初始化，以表示对应分区的 ResultRelInfo 或 PartitionDispatch
	 * 尚未创建。
	 */
	memset(pd->indexes, -1, sizeof(int) * partdesc->nparts);

	/* 在 PartitionTupleRouting 中记录以备后用 */
	dispatchidx = proute->num_dispatch++;

	/* 按需分配或扩展数组 */
	if (proute->num_dispatch >= proute->max_dispatch)
	{
		if (proute->max_dispatch == 0)
		{
			proute->max_dispatch = 4;
			proute->partition_dispatch_info = palloc_array(PartitionDispatch, proute->max_dispatch);
			proute->nonleaf_partitions = palloc_array(ResultRelInfo *, proute->max_dispatch);
		}
		else
		{
			proute->max_dispatch *= 2;
			proute->partition_dispatch_info = (PartitionDispatch *)
				repalloc(proute->partition_dispatch_info,
						 sizeof(PartitionDispatch) * proute->max_dispatch);
			proute->nonleaf_partitions = (ResultRelInfo **)
				repalloc(proute->nonleaf_partitions,
						 sizeof(ResultRelInfo *) * proute->max_dispatch);
		}
	}
	proute->partition_dispatch_info[dispatchidx] = pd;

	/*
	 * 如果正在为子分区表设置 PartitionDispatch，我们可能还需要一个最小有效的
	 * ResultRelInfo 用于稍后检查分区约束；现在就设置它。
	 */
	if (parent_pd)
	{
		ResultRelInfo *rri = makeNode(ResultRelInfo);

		InitResultRelInfo(rri, rel, 0, rootResultRelInfo, 0);
		proute->nonleaf_partitions[dispatchidx] = rri;
	}
	else
		proute->nonleaf_partitions[dispatchidx] = NULL;

	/*
	 * 最后，如果正在为子分区表设置 PartitionDispatch，则在父表中安装一个
	 * 向下链接（downlink）以便快速下钻。
	 */
	if (parent_pd)
	{
		Assert(parent_pd->indexes[partidx] == -1);
		parent_pd->indexes[partidx] = dispatchidx;
	}

	MemoryContextSwitchTo(oldcxt);

	return pd;
}

/*
 * ExecCleanupTupleRouting -- 清理为分区元组路由分配的对象。
 *
 * 关闭所有分区表、叶子分区及其索引。
 */
void
ExecCleanupTupleRouting(ModifyTableState *mtstate,
						PartitionTupleRouting *proute)
{
	int			i;

	/*
	 * 记住，proute->partition_dispatch_info[0] 对应于根分区表，我们绝不能
	 * 尝试关闭它，因为它是查询的主目标表，将由 ExecEndPlan() 或 DoCopy()
	 * 等调用者关闭。此外，根分区表的 tupslot 为 NULL。
	 */
	for (i = 1; i < proute->num_dispatch; i++)
	{
		PartitionDispatch pd = proute->partition_dispatch_info[i];

		table_close(pd->reldesc, NoLock);

		if (pd->tupslot)
			ExecDropSingleTupleTableSlot(pd->tupslot);
	}

	for (i = 0; i < proute->num_partitions; i++)
	{
		ResultRelInfo *resultRelInfo = proute->partitions[i];

		/* 允许所有 FDW 关闭 */
		if (resultRelInfo->ri_FdwRoutine != NULL &&
			resultRelInfo->ri_FdwRoutine->EndForeignInsert != NULL)
			resultRelInfo->ri_FdwRoutine->EndForeignInsert(mtstate->ps.state,
														   resultRelInfo);

		/*
		 * 如果它不是从所属 ModifyTableState 借来的结果关系，则关闭它；
		 * 借来的那些将由 ExecEndPlan() 关闭。
		 */
		if (proute->is_borrowed_rel[i])
			continue;

		ExecCloseIndices(resultRelInfo);
		table_close(resultRelInfo->ri_RelationDesc, NoLock);
	}
}

/* ----------------
 * 		FormPartitionKeyDatum
 * 			为元组的分区键构造 values[] 和 isnull[] 数组。
 *
 * 	pd				分区表的分区派发对象
 * 	slot			从中提取分区键的堆元组
 * 	estate			用于求值任何分区键表达式的执行器状态（必须非 NULL）
 * 	values			分区键 Datum 数组（输出区域）
 * 	isnull			is-null 指示符数组（输出区域）
 *
 * estate 的每元组表达式上下文的 ecxt_scantuple 槽必须指向传入的堆元组。
 * ----------------
 */
static void
FormPartitionKeyDatum(PartitionDispatch pd,
					  TupleTableSlot *slot,
					  EState *estate,
					  Datum *values,
					  bool *isnull)
{
	ListCell   *partexpr_item;
	int			i;

	if (pd->key->partexprs != NIL && pd->keystate == NIL)
	{
		/* 检查调用者是否正确设置了上下文 */
		Assert(estate != NULL &&
			   GetPerTupleExprContext(estate)->ecxt_scantuple == slot);

		/* 首次进入时，设置表达式求值状态 */
		pd->keystate = ExecPrepareExprList(pd->key->partexprs, estate);
	}

	partexpr_item = list_head(pd->keystate);
	for (i = 0; i < pd->key->partnatts; i++)
	{
		AttrNumber	keycol = pd->key->partattrs[i];
		Datum		datum;
		bool		isNull;

		if (keycol != 0)
		{
			/* 普通列；直接从堆元组获取值 */
			datum = slot_getattr(slot, keycol, &isNull);
		}
		else
		{
			/* 表达式；需要对其求值 */
			if (partexpr_item == NULL)
				elog(ERROR, "wrong number of partition key expressions");
			datum = ExecEvalExprSwitchContext((ExprState *) lfirst(partexpr_item),
											  GetPerTupleExprContext(estate),
											  &isNull);
			partexpr_item = lnext(pd->keystate, partexpr_item);
		}
		values[i] = datum;
		isnull[i] = isNull;
	}

	if (partexpr_item != NULL)
		elog(ERROR, "wrong number of partition key expressions");
}

/*
 * 在从对给定值执行二分查找切换为仅检查值是否属于上次找到的分区之前，
 * 必须连续找到同一个分区的次数。此值必须大于 0。
 */
#define PARTITION_CACHED_FIND_THRESHOLD			16

/*
 * get_partition_for_tuple
 * 		查找接受 values 和 isnull 中指定分区键的关系分区。
 *
 * 当 LIST 和 RANGE 分区表包含许多分区时，调用此函数可能相当昂贵，这是
 * 由于查找正确分区时执行的二分查找。LIST 和 RANGE 分区表的许多用例使
 * 后续 ExecFindPartition() 调用很可能找到同一个分区。对于以当前时间作为
 * 分区键的 TIMESTAMP 列上的 RANGE 分区表等场景尤其如此。当要求为 RANGE
 * 或 LIST 分区表查找分区时，我们会在 PartitionDesc（存储在 relcache 中）
 * 里记录针对给定 'values' 找到的分区下标和 datum 偏移量；如果连续
 * PARTITION_CACHED_FIND_THRESHOLD 次找到同一个分区，我们就会启用缓存逻辑，
 * 不再执行二分查找来寻找正确分区，而是只再次检查 'values' 是否仍属于
 * 上次找到的分区；如果是，就直接返回该分区下标，从而跳过二分查找。
 * 如果在复查时未能匹配上次的分区，则回退到执行二分查找。此时，除非我们
 * 发现 'values' 属于 DEFAULT 分区，否则我们会重置命中同一分区的次数，
 * 以便在再次连续找到该分区至少 PARTITION_CACHED_FIND_THRESHOLD 次之前，
 * 不再尝试使用缓存。
 *
 * 对于每次查找分区都会变化的情况，所需的额外工作仅仅是记录上次找到的
 * 分区和边界偏移量，然后重置命中计数器。这很便宜，对此类情况似乎不会
 * 造成任何有意义的性能下降。
 *
 * 当上次找到的分区是 DEFAULT 或 NULL 分区时，不对分区执行缓存。对于
 * DEFAULT 分区，没有存储匹配 datum 的边界偏移量，因此无法确认下标匹配。
 * 对于 NULL 分区，开销实在太低，没有缓存的意义。
 *
 * 如果找到分区，返回值是该分区的下标（>= 0 且 < partdesc->nparts）；
 * 如果未找到，则返回 -1。
 */
static int
get_partition_for_tuple(PartitionDispatch pd, const Datum *values, const bool *isnull)
{
	int			bound_offset = -1;
	int			part_index = -1;
	PartitionKey key = pd->key;
	PartitionDesc partdesc = pd->partdesc;
	PartitionBoundInfo boundinfo = partdesc->boundinfo;

	/*
	 * 在下面的 switch 语句中，当对 RANGE 和 LIST 分区表执行缓存查找时，
	 * 如果我们发现上次找到的分区匹配 'values'，就立即返回分区下标。
	 * 我们这样做而不是跳出 switch，因为我们不想执行关于 DEFAULT 分区的代码，
	 * 也不想更新任何与缓存相关的字段。那将是白费工夫，因为我们已经知道它
	 * 不是 DEFAULT 分区，也没必要将找到同一分区的次数增加到超过
	 * PARTITION_CACHED_FIND_THRESHOLD。
	 */

	/* 根据分区策略进行相应路由。 */
	switch (key->strategy)
	{
		case PARTITION_STRATEGY_HASH:
			{
				uint64		rowHash;

				/* 哈希分区开销太低，不值得缓存 */
				rowHash = compute_partition_hash_value(key->partnatts,
													   key->partsupfunc,
													   key->partcollation,
													   values, isnull);

				/*
				 * HASH 分区不能有 DEFAULT 分区，且我们不对它们执行任何缓存工作，
				 * 因此直接返回分区下标
				 */
				return boundinfo->indexes[rowHash % boundinfo->nindexes];
			}

		case PARTITION_STRATEGY_LIST:
			if (isnull[0])
			{
				/* 这实在太便宜了，不值得做任何缓存 */
				if (partition_bound_accepts_nulls(boundinfo))
				{
					/*
					 * 当存在 NULL 分区时，我们直接返回它。我们没有 bound_offset，因此
					 * 落入 switch 之后检查并更新缓存字段的代码是无效的。我们或许应该使
					 * 上次缓存分区的详情失效，但实际没有必要。保留这些字段的值，有助于
					 * 在下次查找时有机会命中已缓存的分区。
					 */
					return boundinfo->null_index;
				}
			}
			else
			{
				bool		equal;

				if (partdesc->last_found_count >= PARTITION_CACHED_FIND_THRESHOLD)
				{
					int			last_datum_offset = partdesc->last_found_datum_index;
					Datum		lastDatum = boundinfo->datums[last_datum_offset][0];
					int32		cmpval;

					/* 上次找到的 datum 下标是否匹配该 datum？ */
					cmpval = DatumGetInt32(FunctionCall2Coll(&key->partsupfunc[0],
															 key->partcollation[0],
															 lastDatum,
															 values[0]));

					if (cmpval == 0)
						return boundinfo->indexes[last_datum_offset];

					/* fall-through and do a manual lookup */
				}

				bound_offset = partition_list_bsearch(key->partsupfunc,
													  key->partcollation,
													  boundinfo,
													  values[0], &equal);
				if (bound_offset >= 0 && equal)
					part_index = boundinfo->indexes[bound_offset];
			}
			break;

		case PARTITION_STRATEGY_RANGE:
			{
				bool		equal = false,
							range_partkey_has_null = false;
				int			i;

				/*
				 * 没有任何范围包含 NULL，因此如果有默认分区，它会被默认分区接受；
				 * 否则会被拒绝。
				 */
				for (i = 0; i < key->partnatts; i++)
				{
					if (isnull[i])
					{
						range_partkey_has_null = true;
						break;
					}
				}

				/* NULL 属于 DEFAULT 分区 */
				if (range_partkey_has_null)
					break;

				if (partdesc->last_found_count >= PARTITION_CACHED_FIND_THRESHOLD)
				{
					int			last_datum_offset = partdesc->last_found_datum_index;
					Datum	   *lastDatums = boundinfo->datums[last_datum_offset];
					PartitionRangeDatumKind *kind = boundinfo->kind[last_datum_offset];
					int32		cmpval;

					/* 检查值是否 >= 下界 */
					cmpval = partition_rbound_datum_cmp(key->partsupfunc,
														key->partcollation,
														lastDatums,
														kind,
														values,
														key->partnatts);

					/*
					 * 如果等于下界，则无需检查上界。
					 */
					if (cmpval == 0)
						return boundinfo->indexes[last_datum_offset + 1];

					if (cmpval < 0 && last_datum_offset + 1 < boundinfo->ndatums)
					{
						/* 检查值是否小于上界 */
						lastDatums = boundinfo->datums[last_datum_offset + 1];
						kind = boundinfo->kind[last_datum_offset + 1];
						cmpval = partition_rbound_datum_cmp(key->partsupfunc,
															key->partcollation,
															lastDatums,
															kind,
															values,
															key->partnatts);

						if (cmpval > 0)
							return boundinfo->indexes[last_datum_offset + 1];
					}
					/* fall-through and do a manual lookup */
				}

				bound_offset = partition_range_datum_bsearch(key->partsupfunc,
															 key->partcollation,
															 boundinfo,
															 key->partnatts,
															 values,
															 &equal);

				/*
				 * bound_offset 处的边界小于或等于元组值，因此 offset+1 处的边界就是
				 * 我们正在查找的分区的上界（如果该分区确实存在的话）。
				 */
				part_index = boundinfo->indexes[bound_offset + 1];
			}
			break;

		default:
			elog(ERROR, "unexpected partition strategy: %d",
				 (int) key->strategy);
	}

	/*
	 * part_index < 0 表示我们未能找到该父表的分区。如果存在默认分区，
	 * 则使用默认分区。
	 */
	if (part_index < 0)
	{
		/*
		 * 这里无需重置缓存字段。下一组值可能最终属于已缓存的分区，因此保留
		 * 缓存不动可以提高下次查找时的缓存命中几率。
		 */
		return boundinfo->default_index;
	}

	/* 只有当上面的代码设置了 bound_offset 时，我们才应该到达这里 */
	Assert(bound_offset >= 0);

	/*
	 * 维护缓存字段。如果 bound_offset 匹配上次缓存的边界偏移量，则我们
	 * 找到了与上次相同的分区，因此将计数加一。如果一切顺利，我们最终会
	 * 达到 PARTITION_CACHED_FIND_THRESHOLD，并在下次尝试缓存路径。否则，
	 * 我们将缓存计数重置回 1，以标记这是我们首次找到该分区。
	 */
	if (bound_offset == partdesc->last_found_datum_index)
		partdesc->last_found_count++;
	else
	{
		partdesc->last_found_count = 1;
		partdesc->last_found_part_index = part_index;
		partdesc->last_found_datum_index = bound_offset;
	}

	return part_index;
}

/*
 * ExecBuildSlotPartitionKeyDescription
 *
 * 这与 BuildIndexValueDescription() 非常相似，目前用于在 ExecFindPartition()
 * 无法为行找到分区时构建错误消息。
 */
static char *
ExecBuildSlotPartitionKeyDescription(Relation rel,
									 const Datum *values,
									 const bool *isnull,
									 int maxfieldlen)
{
	StringInfoData buf;
	PartitionKey key = RelationGetPartitionKey(rel);
	int			partnatts = get_partition_natts(key);
	int			i;
	Oid			relid = RelationGetRelid(rel);
	AclResult	aclresult;

	if (check_enable_rls(relid, InvalidOid, true) == RLS_ENABLED)
		return NULL;

	/* 如果用户拥有表级访问权限，直接去构建描述即可。 */
	aclresult = pg_class_aclcheck(relid, GetUserId(), ACL_SELECT);
	if (aclresult != ACLCHECK_OK)
	{
		/*
		 * 遍历分区键的各列，确保用户对所有列都拥有 SELECT 权限。
		 */
		for (i = 0; i < partnatts; i++)
		{
			AttrNumber	attnum = get_partition_col_attnum(key, i);

			/*
			 * 如果此分区键列是表达式，我们不返回详细信息，而不去试图弄清楚该表达式
			 * 包含哪些列以及用户是否对它们拥有 SELECT 权限。
			 */
			if (attnum == InvalidAttrNumber ||
				pg_attribute_aclcheck(relid, attnum, GetUserId(),
									  ACL_SELECT) != ACLCHECK_OK)
				return NULL;
		}
	}

	initStringInfo(&buf);
	appendStringInfo(&buf, "(%s) = (",
					 pg_get_partkeydef_columns(relid, true));

	for (i = 0; i < partnatts; i++)
	{
		char	   *val;
		int			vallen;

		if (isnull[i])
			val = "null";
		else
		{
			Oid			foutoid;
			bool		typisvarlena;

			getTypeOutputInfo(get_partition_col_typid(key, i),
							  &foutoid, &typisvarlena);
			val = OidOutputFunctionCall(foutoid, values[i]);
		}

		if (i > 0)
			appendStringInfoString(&buf, ", ");

		/* 必要时截断 */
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

	appendStringInfoChar(&buf, ')');

	return buf.data;
}

/*
 * adjust_partition_colnos
 * 		调整 UPDATE 目标列号列表，以说明父表与分区之间的属性差异。
 *
 * 注意：如果不需要调整，则不得调用。
 */
static List *
adjust_partition_colnos(List *colnos, ResultRelInfo *leaf_part_rri)
{
	TupleConversionMap *map = ExecGetChildToRootMap(leaf_part_rri);

	Assert(map != NULL);

	return adjust_partition_colnos_using_map(colnos, map->attrMap);
}

/*
 * adjust_partition_colnos_using_map
 * 		与 adjust_partition_colnos 类似，但使用调用者提供的映射，而不是
 * 		假定从 "根" 结果关系进行映射。
 *
 * 注意：如果不需要调整，则不得调用。
 */
static List *
adjust_partition_colnos_using_map(List *colnos, AttrMap *attrMap)
{
	List	   *new_colnos = NIL;
	ListCell   *lc;

	Assert(attrMap != NULL);	/* 否则我们不应该到达这里 */

	foreach(lc, colnos)
	{
		AttrNumber	parentattrno = lfirst_int(lc);

		if (parentattrno <= 0 ||
			parentattrno > attrMap->maplen ||
			attrMap->attnums[parentattrno - 1] == 0)
			elog(ERROR, "unexpected attno %d in target column list",
				 parentattrno);
		new_colnos = lappend_int(new_colnos,
								 attrMap->attnums[parentattrno - 1]);
	}

	return new_colnos;
}

/*-------------------------------------------------------------------------
 * 运行时分区剪枝支持。
 *
 * 下面这一系列函数用于支持对分区表查询移除不需要的子计划。这里提供的
 * 支持函数旨在适用于支持任意数量子计划的任何计划类型，例如 Append、
 * MergeAppend。
 *
 * 当剪枝涉及将分区键与常量比较时，它由规划器完成。然而，如果是与非常量
 * 但非易失的表达式比较，这就为执行器提供了运行时剪枝的机会，使无关分区
 * 能够被动态跳过。
 *
 * 我们必须区分包含 PARAM_EXEC Param 的表达式与不包含它们的表达式。
 * 尽管 PARAM_EXEC Param 被视为稳定表达式，但在查询执行期间，它的值
 * 可能会从计划节点的一次扫描变到下一次扫描。不涉及此类 Param 的稳定比较
 * 表达式允许在执行器启动期间仅执行一次分区剪枝。涉及此类 Param 的表达式
 * 则要求我们为父计划节点的每次扫描分别进行剪枝。
 *
 * 注意，在执行器启动期间剪掉不需要的子计划还有额外的好处，即完全不必
 * 初始化这些不需要的子计划。
 *
 *
 * 函数：
 *
 * ExecDoInitialPruning：
 * 		如果需要，执行运行时 "初始" 剪枝，以确定对于所有包含
 * 		PartitionPruneInfo 的计划节点，在 ExecInitNode() 期间需要初始化的
 * 		子节点的集合。
 *
 * ExecInitPartitionExecPruning：
 * 		更新在 EState.es_part_prune_states 中给定 part_prune_index 处找到的
 * 		PartitionPruneState，以便在需要时用于 "执行期" 剪枝。同时返回要
 * 		初始化的子计划集合，该集合原本由 ExecDoInitialPruning() 存储在
 * 		EState.es_part_prune_results 的 part_prune_index 位置。会更新
 * 		PartitionPruneState 中的映射，以考虑初始剪枝可能已经消除了部分
 * 		子计划。
 *
 * ExecFindMatchingSubPlans：
 * 		在求值给定时间点可以安全求值的表达式之后，返回匹配子计划的下标。
 * 		此函数首先在 ExecDoInitialPruning() 期间调用，以基于初始剪枝步骤
 * 		找出初始匹配的子计划；之后每当 PartitionPruneState 的
 * 		'execparamids' 中列出的 Param 的值发生变化时，都必须再次调用它。
 * -------------------------------------------------------------------------
 */


/*
 * ExecDoInitialPruning
 * 		如果需要，对于支持分区剪枝的计划节点，执行运行时 "初始" 剪枝，
 * 		以确定在 ExecInitNode() 期间需要初始化的子节点集合。
 *
 * 此函数遍历 estate->es_part_prune_infos 中的每个 PartitionPruneInfo 条目。
 * 对于每个条目，它创建一个 PartitionPruneState 并将其添加到
 * es_part_prune_states。ExecInitPartitionExecPruning() 通过这些状态在
 * es_part_prune_states 中对应的下标访问它们，并将每个状态分配给父节点的
 * PlanState，后续将从那里用于 "执行期" 剪枝。
 *
 * 如果某个 PartitionPruneInfo 条目存在初始剪枝步骤，此函数会执行这些
 * 剪枝步骤，并将结果作为有效子计划的位图集存储，标识哪些子计划应该为
 * 执行而初始化。结果保存在 estate->es_part_prune_results 中。
 *
 * 如果未对给定的 PartitionPruneInfo 执行初始剪枝，仍会在
 * es_part_prune_results 中添加一个 NULL 条目，以保持与 es_part_prune_infos
 * 的对齐。这确保 ExecInitPartitionExecPruning() 可以使用相同的下标来检索
 * 剪枝结果。
 */
void
ExecDoInitialPruning(EState *estate)
{
	ListCell   *lc;

	foreach(lc, estate->es_part_prune_infos)
	{
		PartitionPruneInfo *pruneinfo = lfirst_node(PartitionPruneInfo, lc);
		PartitionPruneState *prunestate;
		Bitmapset  *validsubplans = NULL;
		Bitmapset  *all_leafpart_rtis = NULL;
		Bitmapset  *validsubplan_rtis = NULL;

		/* 创建并保存 PartitionPruneState。 */
		prunestate = CreatePartitionPruneState(estate, pruneinfo,
											   &all_leafpart_rtis);
		estate->es_part_prune_states = lappend(estate->es_part_prune_states,
											   prunestate);

		/*
		 * 执行初始剪枝步骤（如果有的话），并按文件头注释所述保存结果位图集或
		 * NULL。
		 */
		if (prunestate->do_initial_prune)
			validsubplans = ExecFindMatchingSubPlans(prunestate, true,
													 &validsubplan_rtis);
		else
			validsubplan_rtis = all_leafpart_rtis;

		estate->es_unpruned_relids = bms_add_members(estate->es_unpruned_relids,
													 validsubplan_rtis);
		estate->es_part_prune_results = lappend(estate->es_part_prune_results,
												validsubplans);
	}
}

/*
 * ExecInitPartitionExecPruning
 * 		初始化运行时 "执行期" 分区剪枝所需的数据结构，并返回初始剪枝的
 * 		结果（如果有的话）。
 *
 * 'relids' 标识父计划和由 'part_prune_index' 给出的 PartitionPruneInfo
 * 同时所属的关系。
 *
 * 返回时，*initially_valid_subplans 被赋值为必须与父计划节点一起初始化的
 * 子计划下标集合。如果有必要，ExecDoInitialPruning() 已经执行了初始剪枝，
 * 并且幸存子计划下标的位图集已作为 EState.es_part_prune_results 的第
 * part_prune_index 个元素存储。
 *
 * 如果确实在初始剪枝期间剪掉了子计划，则返回的 PartitionPruneState 中的
 * subplan_map 数组会被重新排序编号以排除这些子计划，但这仅在这些映射
 * 后续执行剪枝阶段仍需使用时才会进行。
 */
PartitionPruneState *
ExecInitPartitionExecPruning(PlanState *planstate,
							 int n_total_subplans,
							 int part_prune_index,
							 Bitmapset *relids,
							 Bitmapset **initially_valid_subplans)
{
	PartitionPruneState *prunestate;
	EState	   *estate = planstate->state;
	PartitionPruneInfo *pruneinfo;

	/* 获取我们需要的 pruneinfo。 */
	pruneinfo = list_nth_node(PartitionPruneInfo, estate->es_part_prune_infos,
							  part_prune_index);

	/* 它的 relids 必须与计划节点的匹配，否则就是规划器出错了。 */
	if (!bms_equal(relids, pruneinfo->relids))
		elog(ERROR, "wrong pruneinfo with relids=%s found at part_prune_index=%d contained in plan node with relids=%s",
			 bmsToString(pruneinfo->relids), part_prune_index,
			 bmsToString(relids));

	/*
	 * PartitionPruneState 应已由 ExecDoInitialPruning() 创建，并作为
	 * EState.es_part_prune_states 的第 part_prune_index 个元素存储。
	 */
	prunestate = list_nth(estate->es_part_prune_states, part_prune_index);
	Assert(prunestate != NULL);

	/* 使用 ExecDoInitialPruning() 完成的初始剪枝结果。 */
	if (prunestate->do_initial_prune)
		*initially_valid_subplans = list_nth_node(Bitmapset,
												  estate->es_part_prune_results,
												  part_prune_index);
	else
	{
		/* 无剪枝，因此我们需要初始化所有子计划 */
		Assert(n_total_subplans > 0);
		*initially_valid_subplans = bms_add_range(NULL, 0,
												  n_total_subplans - 1);
	}

	/*
	 * 在执行期间可用于剪枝之前，还必须初始化执行剪枝状态（如果需要的话）。
	 *
	 * 这还会对 prunestate 中包含的子计划下标重新编号，以说明因初始剪枝而被
	 * 移除的任何子计划；请参考 InitExecPartitionPruneContexts() 中用于决定
	 * 是否执行此操作的条件。如果无需执行期剪枝，我们将让这些映射处于无效
	 * 状态，但这没关系，因为这些数据不会再被查询（参见
	 * ExecFindMatchingSubPlans 开头的 Assert）。
	 */
	if (prunestate->do_exec_prune)
		InitExecPartitionPruneContexts(prunestate, planstate,
									   *initially_valid_subplans,
									   n_total_subplans);

	return prunestate;
}

/*
 * CreatePartitionPruneState
 * 		构建调用 ExecFindMatchingSubPlans 所需的数据结构
 *
 * 这包括 PartitionPruneContext（存储在对应于 PartitionedRelPruneInfo 的
 * 每个 PartitionedRelPruningData 中），它保存了求值剪枝表达式所需的
 * ExprState，以及用于将分区下标从剪枝逻辑转换为父计划节点子计划列表中
 * 子计划下标的映射数组。
 *
 * 'pruneinfo' 是由 make_partition_pruneinfo 生成的 PartitionPruneInfo。
 * 在此，我们构建一个 PartitionPruneState，它为每个分区层次结构（即
 * pruneinfo->prune_infos 的每个子列表）包含一个 PartitionPruningData，
 * 而每个 PartitionPruningData 又为该子列表中出现的每个
 * PartitionedRelPruneInfo 包含一个 PartitionedRelPruningData。当
 * UNION ALL 包含多个分区表作为子项时，需要这种两层系统以避免混淆不同的
 * 层次结构。存储在每个 PartitionedRelPruningData 中的数据可以在每次我们
 * 重新评估哪些分区匹配各 PartitionedRelPruneInfo 中提供的剪枝步骤时复用。
 *
 * 注意，这里仅初始化用于初始剪枝的 PartitionPruneContext。执行剪枝所需的
 * 上下文稍后在 ExecInitPartitionExecPruning() 中初始化，因为它们依赖于
 * 父计划节点的 PlanState 是否可用。
 *
 * 如果将要跳过初始剪枝步骤（例如在 EXPLAIN (GENERIC_PLAN) 期间），则
 * *all_leafpart_rtis 将被填充为所有叶子分区的 RT 下标，这些叶子分区的
 * 扫描子节点包含在父计划节点的子计划列表中。调用者必须将这些 RT 下标
 * 添加到 estate->es_unpruned_relids。
 */
static PartitionPruneState *
CreatePartitionPruneState(EState *estate, PartitionPruneInfo *pruneinfo,
						  Bitmapset **all_leafpart_rtis)
{
	PartitionPruneState *prunestate;
	int			n_part_hierarchies;
	ListCell   *lc;
	int			i;

	/*
	 * 表达式上下文，将由 partkey_datum_from_expr() 用于求值与分区边界比较的
	 * 表达式。
	 */
	ExprContext *econtext = CreateExprContext(estate);

	/* 对于数据读取，执行器总是包含已分离的分区 */
	if (estate->es_partition_directory == NULL)
		estate->es_partition_directory =
			CreatePartitionDirectory(estate->es_query_cxt, false);

	n_part_hierarchies = list_length(pruneinfo->prune_infos);
	Assert(n_part_hierarchies > 0);

	/*
	 * 分配数据结构
	 */
	prunestate = (PartitionPruneState *)
		palloc(offsetof(PartitionPruneState, partprunedata) +
			   sizeof(PartitionPruningData *) * n_part_hierarchies);

	/* 保存 ExprContext 以供 InitExecPartitionPruneContexts() 使用。 */
	prunestate->econtext = econtext;
	prunestate->execparamids = NULL;
	/* other_subplans 在运行时可能改变，因此我们需要自己的副本 */
	prunestate->other_subplans = bms_copy(pruneinfo->other_subplans);
	prunestate->do_initial_prune = false;	/* 可能会在下面设置 */
	prunestate->do_exec_prune = false;	/* 可能会在下面设置 */
	prunestate->num_partprunedata = n_part_hierarchies;

	/*
	 * 创建一个短期内存上下文，在调用分区剪枝函数时使用。由于剪枝函数会调用
	 * 不受我们控制的比较函数，这可以避免潜在的内存泄漏。
	 */
	prunestate->prune_context =
		AllocSetContextCreate(CurrentMemoryContext,
							  "Partition Prune",
							  ALLOCSET_DEFAULT_SIZES);

	i = 0;
	foreach(lc, pruneinfo->prune_infos)
	{
		List	   *partrelpruneinfos = lfirst_node(List, lc);
		int			npartrelpruneinfos = list_length(partrelpruneinfos);
		PartitionPruningData *prunedata;
		ListCell   *lc2;
		int			j;

		prunedata = (PartitionPruningData *)
			palloc(offsetof(PartitionPruningData, partrelprunedata) +
				   npartrelpruneinfos * sizeof(PartitionedRelPruningData));
		prunestate->partprunedata[i] = prunedata;
		prunedata->num_partrelprunedata = npartrelpruneinfos;

		j = 0;
		foreach(lc2, partrelpruneinfos)
		{
			PartitionedRelPruneInfo *pinfo = lfirst_node(PartitionedRelPruneInfo, lc2);
			PartitionedRelPruningData *pprune = &prunedata->partrelprunedata[j];
			Relation	partrel;
			PartitionDesc partdesc;
			PartitionKey partkey;

			/*
			 * 我们可以依赖出现在分区表 relcache 条目中的分区键和分区描述符副本，
			 * 因为该条目将在本次执行器运行期间保持打开并锁定。
			 */
			partrel = ExecGetRangeTableRelation(estate, pinfo->rtindex, false);

			/* 记住它以供 InitExecPartitionPruneContexts() 使用。 */
			pprune->partrel = partrel;

			partkey = RelationGetPartitionKey(partrel);
			partdesc = PartitionDirectoryLookup(estate->es_partition_directory,
												partrel);

			/*
			 * 初始化 subplan_map 和 subpart_map。
			 *
			 * 现在存在的分区集合可能与制定计划时存在的集合不同。通常情况下两者是
			 * 相同的；通过快速比较针对该情况进行优化，直接拷贝 subplan_map 并让
			 * subpart_map、leafpart_rti_map 指向 PruneInfo 中的数组。
			 *
			 * 对于两者不相同的情况，任意一侧都可能拥有更多分区；甚至两侧分区数量
			 * 完全相同但 OID 集合并不完全匹配。通过创建新的 subplan_map 和
			 * subpart_map 数组来处理此情况，它们在新分区描述符的 OID 匹配处对应于
			 * PruneInfo 中的数组。任何不匹配的项都可以设为 -1，就好像它们已被剪枝
			 * 一样。按构造方式，两个数组都按分区边界顺序排列。
			 */
			pprune->nparts = partdesc->nparts;
			pprune->subplan_map = palloc_array(int, partdesc->nparts);

			if (partdesc->nparts == pinfo->nparts &&
				memcmp(partdesc->oids, pinfo->relid_map,
					   sizeof(int) * partdesc->nparts) == 0)
			{
				pprune->subpart_map = pinfo->subpart_map;
				pprune->leafpart_rti_map = pinfo->leafpart_rti_map;
				memcpy(pprune->subplan_map, pinfo->subplan_map,
					   sizeof(int) * pinfo->nparts);
			}
			else
			{
				int			pd_idx = 0;
				int			pp_idx;

				/*
				 * 当分区数组不相同时，可能新增了一些分区，但也可能移除了某个分区；
				 * 我们通过遍历数组并丢弃不匹配的项来同时处理这两种情况。
				 *
				 * 如果两侧的分区数量相同，仍有可能分离了一个分区又附加了另一个分区。
				 * 通过创建一个跳过所有不匹配项的映射来处理这种情况。
				 */
				pprune->subpart_map = palloc_array(int, partdesc->nparts);
				pprune->leafpart_rti_map = palloc_array(int, partdesc->nparts);

				for (pp_idx = 0; pp_idx < partdesc->nparts; pp_idx++)
				{
					/* 跳过所有 InvalidOid 的 relid_map 条目 */
					while (pd_idx < pinfo->nparts &&
						   !OidIsValid(pinfo->relid_map[pd_idx]))
						pd_idx++;

			recheck:
					if (pd_idx < pinfo->nparts &&
						pinfo->relid_map[pd_idx] == partdesc->oids[pp_idx])
					{
						/* match... */
						pprune->subplan_map[pp_idx] =
							pinfo->subplan_map[pd_idx];
						pprune->subpart_map[pp_idx] =
							pinfo->subpart_map[pd_idx];
						pprune->leafpart_rti_map[pp_idx] =
							pinfo->leafpart_rti_map[pd_idx];
						pd_idx++;
						continue;
					}

					/*
					 * 两个数组对应位置上不存在精确匹配。在 pinfo->relid_map 中向前窥视，
					 * 查看是否存在与 partdesc 中当前分区匹配的项。通常如果存在匹配，
					 * 它就在后面一个元素的位置，这意味着规划器多看到了一个我们现在已看不到的
					 * 分区（其并发分离操作正好在这期间完成了）；因此我们通过将 pd_idx 更新到
					 * 新位置并跳回上面来跳过该项。跳过无匹配的 OID 后，我们可以继续匹配其余
					 * 元素；不再为被跳过的元素尝试后续匹配，因为我们知道这两个数组顺序相同。
					 *
					 * 如果在 pinfo->relid_map 的其余部分中任何地方都没有找到匹配，这意味着
					 * 我们现在看到了一个规划器未曾看到的元素，因此将其标记为已剪枝并继续。
					 */
					for (int pd_idx2 = pd_idx + 1; pd_idx2 < pinfo->nparts; pd_idx2++)
					{
						if (pd_idx2 >= pinfo->nparts)
							break;
						if (pinfo->relid_map[pd_idx2] == partdesc->oids[pp_idx])
						{
							pd_idx = pd_idx2;
							goto recheck;
						}
					}

					pprune->subpart_map[pp_idx] = -1;
					pprune->subplan_map[pp_idx] = -1;
					pprune->leafpart_rti_map[pp_idx] = 0;
				}
			}

			/* present_parts 稍后也可能被修改 */
			pprune->present_parts = bms_copy(pinfo->present_parts);

			/*
			 * 这里仅初始化 initial_context。exec_context 在
			 * ExecInitPartitionExecPruning() 中当父计划的 PlanState 可用时才初始化。
			 *
			 * 注意，在 EXPLAIN (GENERIC_PLAN) 中，我们必须跳过执行期（包括 "init" 和
			 * "exec"）分区剪枝，因为参数值可能缺失。
			 */
			pprune->initial_pruning_steps = pinfo->initial_pruning_steps;
			if (pinfo->initial_pruning_steps &&
				!(econtext->ecxt_estate->es_top_eflags & EXEC_FLAG_EXPLAIN_GENERIC))
			{
				InitPartitionPruneContext(&pprune->initial_context,
										  pprune->initial_pruning_steps,
										  partdesc, partkey, NULL,
										  econtext);
				/* 记录在任意层级是否需要初始剪枝 */
				prunestate->do_initial_prune = true;
			}
			pprune->exec_pruning_steps = pinfo->exec_pruning_steps;
			if (pinfo->exec_pruning_steps &&
				!(econtext->ecxt_estate->es_top_eflags & EXEC_FLAG_EXPLAIN_GENERIC))
			{
				/* 记录在任意层级是否需要执行期剪枝 */
				prunestate->do_exec_prune = true;
			}

			/*
			 * 累积影响此计划节点分区决策的所有 PARAM_EXEC Param 的 ID。
			 */
			prunestate->execparamids = bms_add_members(prunestate->execparamids,
													   pinfo->execparamids);

			/*
			 * 如果我们在 EXPLAIN (GENERIC_PLAN) 情况中跳过剪枝，则返回所有叶子分区
			 * 下标。
			 */
			if (pinfo->initial_pruning_steps && !prunestate->do_initial_prune)
			{
				int			part_index = -1;

				while ((part_index = bms_next_member(pprune->present_parts,
													 part_index)) >= 0)
				{
					Index		rtindex = pprune->leafpart_rti_map[part_index];

					if (rtindex)
						*all_leafpart_rtis = bms_add_member(*all_leafpart_rtis,
															rtindex);
				}
			}

			j++;
		}
		i++;
	}

	return prunestate;
}

/*
 * 为给定的剪枝步骤列表初始化 PartitionPruneContext。
 */
static void
InitPartitionPruneContext(PartitionPruneContext *context,
						  List *pruning_steps,
						  PartitionDesc partdesc,
						  PartitionKey partkey,
						  PlanState *planstate,
						  ExprContext *econtext)
{
	int			n_steps;
	int			partnatts;
	ListCell   *lc;

	n_steps = list_length(pruning_steps);

	context->strategy = partkey->strategy;
	context->partnatts = partnatts = partkey->partnatts;
	context->nparts = partdesc->nparts;
	context->boundinfo = partdesc->boundinfo;
	context->partcollation = partkey->partcollation;
	context->partsupfunc = partkey->partsupfunc;

	/* 我们将按需查找特定类型的支持函数 */
	context->stepcmpfuncs = palloc0_array(FmgrInfo, n_steps * partnatts);

	context->ppccontext = CurrentMemoryContext;
	context->planstate = planstate;
	context->exprcontext = econtext;

	/* 为需要的每个表达式初始化表达式状态 */
	context->exprstates = palloc0_array(ExprState *, n_steps * partnatts);
	foreach(lc, pruning_steps)
	{
		PartitionPruneStepOp *step = (PartitionPruneStepOp *) lfirst(lc);
		ListCell   *lc2 = list_head(step->exprs);
		int			keyno;

		/* 其他步骤类型不需要 */
		if (!IsA(step, PartitionPruneStepOp))
			continue;

		Assert(list_length(step->exprs) <= partnatts);

		for (keyno = 0; keyno < partnatts; keyno++)
		{
			if (bms_is_member(keyno, step->nullkeys))
				continue;

			if (lc2 != NULL)
			{
				Expr	   *expr = lfirst(lc2);

				/* Const 不需要 */
				if (!IsA(expr, Const))
				{
					int			stateidx = PruneCxtStateIdx(partnatts,
															step->step.step_id,
															keyno);

					/*
					 * 当 planstate 为 NULL 时，已知 pruning_steps 不包含任何依赖于父计划的
					 * 表达式。此时必须显式传递任何可用的 EXTERN 参数的信息，调用者必须已
					 * 通过 econtext 使其可用。
					 */
					if (planstate == NULL)
						context->exprstates[stateidx] =
							ExecInitExprWithParams(expr,
												   econtext->ecxt_param_list_info);
					else
						context->exprstates[stateidx] =
							ExecInitExpr(expr, context->planstate);
				}
				lc2 = lnext(step->exprs, lc2);
			}
		}
	}
}

/*
 * InitExecPartitionPruneContexts
 * 		初始化由 CreatePartitionPruneState() 推迟的执行期剪枝上下文
 *
 * 此函数通过为需要父计划 PlanState 的剪枝步骤初始化上下文，完成
 * PartitionPruneState 的执行期剪枝设置。它遍历 PartitionPruningData 条目，
 * 为查询执行期间的剪枝设置必要的执行上下文。
 *
 * 此外，还会结合在初始剪枝中幸存下来的新子计划列表，修正 prunestate 中
 * 包含的分区下标到子计划下标的映射。
 *
 * PartitionPruneState 中现有的下标值计入了初始剪枝前存在的全部子计划。
 * 如果初始剪枝去掉了一部分子计划，那么后续的任何剪枝阶段面对的都是与
 * 初始剪枝前集合不同的目标子计划集合，因此 PartitionPruneState 中包含
 * 这些下标的映射必须更新，以反映子计划在初始剪枝后集合中的新下标。
 */
static void
InitExecPartitionPruneContexts(PartitionPruneState *prunestate,
							   PlanState *parent_plan,
							   Bitmapset *initially_valid_subplans,
							   int n_total_subplans)
{
	EState	   *estate;
	int		   *new_subplan_indexes = NULL;
	Bitmapset  *new_other_subplans;
	int			i;
	int			newidx;
	bool		fix_subplan_map = false;

	Assert(prunestate->do_exec_prune);
	Assert(parent_plan != NULL);
	estate = parent_plan->state;

	/*
	 * 如果初始剪枝没有消除任何子计划，则无需修正子计划映射。
	 */
	if (bms_num_members(initially_valid_subplans) < n_total_subplans)
	{
		fix_subplan_map = true;

		/*
		 * 首先，我们必须构建一个将旧子计划下标映射到新下标的临时数组。
		 * 为方便初始化，我们在该数组中使用从 1 开始的下标，并将已剪枝项留为 0。
		 */
		new_subplan_indexes = palloc0_array(int, n_total_subplans);
		newidx = 1;
		i = -1;
		while ((i = bms_next_member(initially_valid_subplans, i)) >= 0)
		{
			Assert(i < n_total_subplans);
			new_subplan_indexes[i] = newidx++;
		}
	}

	/*
	 * 现在我们可以用新的子计划下标更新每个 PartitionedRelPruneInfo 的
	 * subplan_map。我们还必须重新计算其 present_parts 位图。
	 */
	for (i = 0; i < prunestate->num_partprunedata; i++)
	{
		PartitionPruningData *prunedata = prunestate->partprunedata[i];
		int			j;

		/*
		 * 在每个层次结构内部，我们按从后往前的顺序执行此循环，以便首先确定
		 * 最低层级分区表的 present_parts。这样，我们就可以判断某个子分区表的
		 * 分区是否已全部被剪枝，从而将其从当前层级的 present_parts 中排除。
		 */
		for (j = prunedata->num_partrelprunedata - 1; j >= 0; j--)
		{
			PartitionedRelPruningData *pprune = &prunedata->partrelprunedata[j];
			int			nparts = pprune->nparts;
			int			k;

			/* 如有需要，为执行期剪枝初始化 PartitionPruneContext。 */
			if (pprune->exec_pruning_steps != NIL)
			{
				PartitionKey partkey;
				PartitionDesc partdesc;

				/*
				 * 有关 partdesc 和 partkey 的用法，请参见 CreatePartitionPruneState()
				 * 中的注释。
				 */
				partkey = RelationGetPartitionKey(pprune->partrel);
				partdesc = PartitionDirectoryLookup(estate->es_partition_directory,
													pprune->partrel);

				InitPartitionPruneContext(&pprune->exec_context,
										  pprune->exec_pruning_steps,
										  partdesc, partkey, parent_plan,
										  prunestate->econtext);
			}

			if (!fix_subplan_map)
				continue;

			/* 我们直接从头重建 present_parts */
			bms_free(pprune->present_parts);
			pprune->present_parts = NULL;

			for (k = 0; k < nparts; k++)
			{
				int			oldidx = pprune->subplan_map[k];
				int			subidx;

				/*
				 * 如果此分区原本作为子计划存在，则将旧子计划下标更改为新子计划下标。
				 * 如果该分区在上面被剪枝了，新下标可能变为 -1；或者由于列表中更靠前的
				 * 某些子计划被移除，新下标可能只是在子计划列表中前移了。如果它是子分区，
				 * 除非已被完全剪枝，否则将其添加到 present_parts 中。
				 */
				if (oldidx >= 0)
				{
					Assert(oldidx < n_total_subplans);
					pprune->subplan_map[k] = new_subplan_indexes[oldidx] - 1;

					if (new_subplan_indexes[oldidx] > 0)
						pprune->present_parts =
							bms_add_member(pprune->present_parts, k);
				}
				else if ((subidx = pprune->subpart_map[k]) >= 0)
				{
					PartitionedRelPruningData *subprune;

					subprune = &prunedata->partrelprunedata[subidx];

					if (!bms_is_empty(subprune->present_parts))
						pprune->present_parts =
							bms_add_member(pprune->present_parts, k);
				}
			}
		}
	}

	/*
	 * 如果我们修正了子计划映射，还必须重新计算 other_subplans 集合，因为
	 * 其中的下标可能发生变化。
	 */
	if (fix_subplan_map)
	{
		new_other_subplans = NULL;
		i = -1;
		while ((i = bms_next_member(prunestate->other_subplans, i)) >= 0)
			new_other_subplans = bms_add_member(new_other_subplans,
												new_subplan_indexes[i] - 1);

		bms_free(prunestate->other_subplans);
		prunestate->other_subplans = new_other_subplans;

		pfree(new_subplan_indexes);
	}
}

/*
 * ExecFindMatchingSubPlans
 * 		针对当前的比较表达式值，确定哪些子计划匹配 'prunestate' 中
 * 		详细列出的剪枝步骤。
 *
 * 如果 PARAM_EXEC Param 尚不可求值，则传入 initial_prune。这用于区分
 * 初始执行器启动时的剪枝步骤与稍后的运行时剪枝。
 *
 * 调用者必须在初始剪枝期间传入非 NULL 的 validsubplan_rtis，以收集将要
 * 执行其子节点的叶子分区的 RT 下标。这些 RT 下标稍后会被添加到
 * EState.es_unpruned_relids 中。
 */
Bitmapset *
ExecFindMatchingSubPlans(PartitionPruneState *prunestate,
						 bool initial_prune,
						 Bitmapset **validsubplan_rtis)
{
	Bitmapset  *result = NULL;
	MemoryContext oldcontext;
	int			i;

	/*
	 * 要么我们处于剪枝初始化期间进行的初始剪枝中，要么我们处于可以对
	 * PARAM_EXEC Param 求值 *且* 存在待执行步骤的时间点。
	 */
	Assert(initial_prune || prunestate->do_exec_prune);
	Assert(validsubplan_rtis != NULL || !initial_prune);

	/*
	 * 切换到临时上下文，以避免在执行器的查询生命周期内存上下文中泄漏内存。
	 */
	oldcontext = MemoryContextSwitchTo(prunestate->prune_context);

	/*
	 * 对于每个层次结构，执行剪枝测试，并将不可删除的子计划下标添加到
	 * "result" 中。
	 */
	for (i = 0; i < prunestate->num_partprunedata; i++)
	{
		PartitionPruningData *prunedata = prunestate->partprunedata[i];
		PartitionedRelPruningData *pprune;

		/*
		 * 我们传入属于该层次结构根表的第零个项，由
		 * find_matching_subplans_recurse() 负责按需递归到其他（较低层级的）父表。
		 */
		pprune = &prunedata->partrelprunedata[0];
		find_matching_subplans_recurse(prunedata, pprune, initial_prune,
									   &result, validsubplan_rtis);

		/*
		 * 表达式求值可能也使用了 ExprContext 中的空间。在初始剪枝期间避免访问
		 * exec_context，因为它在那个阶段无效。
		 */
		if (!initial_prune && pprune->exec_pruning_steps)
			ResetExprContext(pprune->exec_context.exprcontext);
	}

	/* 加入分区剪枝未计入的所有子计划 */
	result = bms_add_members(result, prunestate->other_subplans);

	MemoryContextSwitchTo(oldcontext);

	/* 在重置临时上下文之前将 result 拷贝出去 */
	result = bms_copy(result);
	if (validsubplan_rtis)
		*validsubplan_rtis = bms_copy(*validsubplan_rtis);

	MemoryContextReset(prunestate->prune_context);

	return result;
}

/*
 * find_matching_subplans_recurse
 * 		ExecFindMatchingSubPlans 的递归工作函数
 *
 * 将有效（不可剪枝）的子计划 ID 添加到 *validsubplans 中。如果
 * *validsubplan_rtis 非 NULL，还会添加其对应分区的 RT 下标，但仅限于
 * 叶子分区。
 */
static void
find_matching_subplans_recurse(PartitionPruningData *prunedata,
							   PartitionedRelPruningData *pprune,
							   bool initial_prune,
							   Bitmapset **validsubplans,
							   Bitmapset **validsubplan_rtis)
{
	Bitmapset  *partset;
	int			i;

	/* 防止因分区层次结构过深而导致栈溢出。 */
	check_stack_depth();

	/*
	 * 如果有匹配当前执行上下文的剪枝步骤，则执行相应剪枝。否则直接包含
	 * 此层级的所有分区。
	 */
	if (initial_prune && pprune->initial_pruning_steps)
		partset = get_matching_partitions(&pprune->initial_context,
										  pprune->initial_pruning_steps);
	else if (!initial_prune && pprune->exec_pruning_steps)
		partset = get_matching_partitions(&pprune->exec_context,
										  pprune->exec_pruning_steps);
	else
		partset = pprune->present_parts;

	/* 将 partset 转换为子计划下标 */
	i = -1;
	while ((i = bms_next_member(partset, i)) >= 0)
	{
		if (pprune->subplan_map[i] >= 0)
		{
			*validsubplans = bms_add_member(*validsubplans,
											pprune->subplan_map[i]);

			/*
			 * 仅报告叶子分区。当非叶子分区使用未扁平化的 Append 或 MergeAppend 时，
			 * 它们可能出现在此处。
			 */
			if (validsubplan_rtis && pprune->leafpart_rti_map[i])
				*validsubplan_rtis = bms_add_member(*validsubplan_rtis,
													pprune->leafpart_rti_map[i]);
		}
		else
		{
			int			partidx = pprune->subpart_map[i];

			if (partidx >= 0)
				find_matching_subplans_recurse(prunedata,
											   &prunedata->partrelprunedata[partidx],
											   initial_prune, validsubplans,
											   validsubplan_rtis);
			else
			{
				/*
				 * 如果规划器已经剪掉了此分区的所有子分区，就会到达这里。此时静默忽略
				 * 该分区。最终结果是一样的：我们同样会剪掉所有分区，只是没有任何剪枝
				 * 步骤可执行以验证这一点。
				 */
			}
		}
	}
}
