/*-------------------------------------------------------------------------
 *
 * plancat.c
 * 	   用于访问系统目录的例程
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/plancat.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include <math.h>

#include "access/genam.h"
#include "access/htup_details.h"
#include "access/nbtree.h"
#include "access/sysattr.h"
#include "access/table.h"
#include "access/tableam.h"
#include "access/transam.h"
#include "access/xlog.h"
#include "catalog/catalog.h"
#include "catalog/heap.h"
#include "catalog/pg_am.h"
#include "catalog/pg_proc.h"
#include "catalog/pg_statistic_ext.h"
#include "catalog/pg_statistic_ext_data.h"
#include "foreign/fdwapi.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "nodes/supportnodes.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/plancat.h"
#include "parser/parse_relation.h"
#include "parser/parsetree.h"
#include "partitioning/partdesc.h"
#include "rewrite/rewriteHandler.h"
#include "rewrite/rewriteManip.h"
#include "statistics/statistics.h"
#include "storage/bufmgr.h"
#include "tcop/tcopprot.h"
#include "utils/builtins.h"
#include "utils/lsyscache.h"
#include "utils/partcache.h"
#include "utils/rel.h"
#include "utils/snapmgr.h"
#include "utils/syscache.h"

/* GUC 参数 */
int			constraint_exclusion = CONSTRAINT_EXCLUSION_PARTITION;

typedef struct NotnullHashEntry
{
	Oid			relid;			/* 关系的 OID */
	Bitmapset  *notnullattnums; /* NOT NULL 列的 attnum */
} NotnullHashEntry;


static void get_relation_foreign_keys(PlannerInfo *root, RelOptInfo *rel,
									  Relation relation, bool inhparent);
static bool infer_collation_opclass_match(InferenceElem *elem, Relation idxRel,
										  List *idxExprs);
static List *get_relation_constraints(PlannerInfo *root,
									  Oid relationObjectId, RelOptInfo *rel,
									  bool include_noinherit,
									  bool include_notnull,
									  bool include_partition);
static List *build_index_tlist(PlannerInfo *root, IndexOptInfo *index,
							   Relation heapRelation);
static List *get_relation_statistics(PlannerInfo *root, RelOptInfo *rel,
									 Relation relation);
static void set_relation_partition_info(PlannerInfo *root, RelOptInfo *rel,
										Relation relation);
static PartitionScheme find_partition_scheme(PlannerInfo *root,
											 Relation relation);
static void set_baserel_partition_key_exprs(Relation relation,
											RelOptInfo *rel);
static void set_baserel_partition_constraint(Relation relation,
											 RelOptInfo *rel);


/*
 * get_relation_info -
 * 	  检索给定关系的系统目录信息。
 *
 * 给定关系的 OID，将以下信息返回到 RelOptInfo 结构体的字段中：
 *
 * 	min_attr	最小有效 AttrNumber
 * 	max_attr	最大有效 AttrNumber
 * 	indexlist	关系索引的 IndexOptInfo 列表
 * 	statlist	关系统计对象的 StatisticExtInfo 列表
 * 	serverid	如果是外部表，则为服务器 OID
 * 	fdwroutine	如果是外部表，则为 FDW 函数指针
 * 	pages		页数
 * 	tuples		元组数
 * 	rel_parallel_workers 用户定义的并行工作进程数
 *
 * 此外，将有关该关系外键的信息添加到 root->fkey_list。
 *
 * 此外，初始化 attr_needed[] 和 attr_widths[] 数组。在大多数情况下它们
 * 保留为零，但有时需要在此处计算属性宽度，我们不妨将结果缓存供 costsize.c
 * 使用。
 *
 * 如果 inhparent 为 true，只需设置属性数组即可：RelOptInfo 实际上表示由
 * 继承树形成的 appendrel，因此父关系自身的物理大小和索引信息对它并不重要；
 * 不过，对于分区表，我们确实会填充 indexlist，因为规划器会将唯一索引作为
 * 某些优化的唯一性证明。
 */
void
get_relation_info(PlannerInfo *root, Oid relationObjectId, bool inhparent,
				  RelOptInfo *rel)
{
	Index		varno = rel->relid;
	Relation	relation;
	bool		hasindex;
	List	   *indexinfos = NIL;

	/*
	 * 无需锁定该关系，因为它已由重写器锁定，或在 expand_inherited_rtentry()
	 * 将其添加到查询的范围表时已锁定。
	 */
	relation = table_open(relationObjectId, NoLock);

	/*
	 * 没有表 AM 的关系只有在属于特殊处理的 relkind 时才可用于查询。此检查
	 * 防止我们稍后崩溃（例如当视图的 ON SELECT 规则丢失时）。注意，
	 * table_open() 已经拒绝了索引和复合类型；此处采用与它相同的错误表述。
	 */
	if (!relation->rd_tableam)
	{
		if (!(relation->rd_rel->relkind == RELKIND_FOREIGN_TABLE ||
			  relation->rd_rel->relkind == RELKIND_PARTITIONED_TABLE))
			ereport(ERROR,
					(errcode(ERRCODE_WRONG_OBJECT_TYPE),
					 errmsg("cannot open relation \"%s\"",
							RelationGetRelationName(relation)),
					 errdetail_relkind_not_supported(relation->rd_rel->relkind)));
	}

	/* 临时关系和未记录日志的关系在恢复期间不可访问。 */
	if (!RelationIsPermanent(relation) && RecoveryInProgress())
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("cannot access temporary or unlogged relations during recovery")));

	rel->min_attr = FirstLowInvalidHeapAttributeNumber + 1;
	rel->max_attr = RelationGetNumberOfAttributes(relation);
	rel->reltablespace = RelationGetForm(relation)->reltablespace;

	Assert(rel->max_attr >= rel->min_attr);
	rel->attr_needed = (Relids *)
		palloc0((rel->max_attr - rel->min_attr + 1) * sizeof(Relids));
	rel->attr_widths = (int32 *)
		palloc0((rel->max_attr - rel->min_attr + 1) * sizeof(int32));

	/*
	 * 记录哪些列定义为 NOT NULL。对于非分区继承父关系，我们不填充此字段，因为
	 * 其含义存在歧义：某些子表可能对某列有 NOT NULL 约束，而其他子表可能没有。
	 * 我们可以更进一步构建所有子关系 notnullattnums 的并集，但目前没有这个需要。
	 * 对应 !inh RangeTblEntry 的 RelOptInfo 会被填充。
	 */
	if (!inhparent || relation->rd_rel->relkind == RELKIND_PARTITIONED_TABLE)
		rel->notnullattnums = find_relation_notnullatts(root, relationObjectId);

	/*
	 * 估算关系大小 --- 除非它是继承父关系，在那种情况下我们想要的大小不是该
	 * 关系自身的大小，而是其继承树的大小。那将在 set_append_rel_size() 中计算。
	 */
	if (!inhparent)
		estimate_rel_size(relation, rel->attr_widths - rel->min_attr,
						  &rel->pages, &rel->tuples, &rel->allvisfrac);

	/* 获取 parallel_workers reloption，如果未设置则为 -1。 */
	rel->rel_parallel_workers = RelationGetParallelWorkers(relation, -1);

	/*
	 * 构建索引列表。如果收到指示，则忽略系统目录上的索引。不要理会传统继承
	 * 父表上的索引。对于分区表，至少需要一个唯一索引列表，因为它们用作某些
	 * 规划器优化的唯一性证明。不过，此处不做区分，直接记录所有分区索引，无论
	 * 是否为唯一索引。
	 */
	if ((inhparent && relation->rd_rel->relkind != RELKIND_PARTITIONED_TABLE)
		|| (IgnoreSystemIndexes && IsSystemRelation(relation)))
		hasindex = false;
	else
		hasindex = relation->rd_rel->relhasindex;

	if (hasindex)
	{
		List	   *indexoidlist;
		LOCKMODE	lmode;
		ListCell   *l;

		indexoidlist = RelationGetIndexList(relation);

		/*
		 * 对于每个索引，获取与执行器所需相同的锁类型，并且不释放它。这省去了几趟
		 * 访问共享锁管理器的开销，同时不会造成真正的并发性损失，因为在我们持有父
		 * 关系上的锁期间，索引上不可能发生任何模式更改，而且用于查询的锁类型都不
		 * 会阻塞任何其他类型的索引操作。
		 */
		lmode = root->simple_rte_array[varno]->rellockmode;

		foreach(l, indexoidlist)
		{
			Oid			indexoid = lfirst_oid(l);
			Relation	indexRelation;
			Form_pg_index index;
			const IndexAmRoutine *amroutine = NULL;
			IndexOptInfo *info;
			int			ncolumns,
						nkeycolumns;
			int			i;

			/*
			 * 从索引的关系描述符中提取信息。
			 */
			indexRelation = index_open(indexoid, lmode);
			index = indexRelation->rd_index;

			/*
			 * 忽略无效索引，因为无法安全地将它们用于查询。注意，这是可以接受的，
			 * 因为我们正在构建的数据结构仅由规划器使用 --- 如果索引被标记为
			 * indisready，执行器仍需要向"无效"索引中插入数据。
			 */
			if (!index->indisvalid)
			{
				index_close(indexRelation, NoLock);
				continue;
			}

			/*
			 * 如果索引有效但尚不能使用，则忽略它；但将正在生成的计划标记为瞬态计划。
			 * 相关讨论见 src/backend/access/heap/README.HOT。
			 */
			if (index->indcheckxmin &&
				!TransactionIdPrecedes(HeapTupleHeaderGetXmin(indexRelation->rd_indextuple->t_data),
									   TransactionXmin))
			{
				root->glob->transientPlan = true;
				index_close(indexRelation, NoLock);
				continue;
			}

			info = makeNode(IndexOptInfo);

			info->indexoid = index->indexrelid;
			info->reltablespace =
				RelationGetForm(indexRelation)->reltablespace;
			info->rel = rel;
			info->ncolumns = ncolumns = index->indnatts;
			info->nkeycolumns = nkeycolumns = index->indnkeyatts;

			info->indexkeys = palloc_array(int, ncolumns);
			info->indexcollations = palloc_array(Oid, nkeycolumns);
			info->opfamily = palloc_array(Oid, nkeycolumns);
			info->opcintype = palloc_array(Oid, nkeycolumns);
			info->canreturn = palloc_array(bool, ncolumns);

			for (i = 0; i < ncolumns; i++)
			{
				info->indexkeys[i] = index->indkey.values[i];
				info->canreturn[i] = index_can_return(indexRelation, i + 1);
			}

			for (i = 0; i < nkeycolumns; i++)
			{
				info->opfamily[i] = indexRelation->rd_opfamily[i];
				info->opcintype[i] = indexRelation->rd_opcintype[i];
				info->indexcollations[i] = indexRelation->rd_indcollation[i];
			}

			info->relam = indexRelation->rd_rel->relam;

			/*
			 * 分区索引没有访问方法（AM），因此将其 AM 相关字段置为 NULL。
			 */
			if (indexRelation->rd_rel->relkind != RELKIND_PARTITIONED_INDEX)
			{
				/* 仅复制所需字段，而非整个 rd_indam */
				amroutine = indexRelation->rd_indam;
				info->amcanorderbyop = amroutine->amcanorderbyop;
				info->amoptionalkey = amroutine->amoptionalkey;
				info->amsearcharray = amroutine->amsearcharray;
				info->amsearchnulls = amroutine->amsearchnulls;
				info->amcanparallel = amroutine->amcanparallel;
				info->amhasgettuple = (amroutine->amgettuple != NULL);
				info->amhasgetbitmap = amroutine->amgetbitmap != NULL &&
					relation->rd_tableam->scan_bitmap_next_tuple != NULL;
				info->amcanmarkpos = (amroutine->ammarkpos != NULL &&
									  amroutine->amrestrpos != NULL);
				info->amcostestimate = amroutine->amcostestimate;
				Assert(info->amcostestimate != NULL);

				/* 获取索引操作符类选项 */
				info->opclassoptions = RelationGetIndexAttOptions(indexRelation, true);

				/*
				 * 获取索引的排序信息（如果有）。
				 */
				if (info->relam == BTREE_AM_OID)
				{
					/*
					 * 如果是 B-树索引，可以直接将其操作符族 OID 用作排序操作符族 OID。
					 */
					Assert(amroutine->amcanorder);

					info->sortopfamily = info->opfamily;
					info->reverse_sort = palloc_array(bool, nkeycolumns);
					info->nulls_first = palloc_array(bool, nkeycolumns);

					for (i = 0; i < nkeycolumns; i++)
					{
						int16		opt = indexRelation->rd_indoption[i];

						info->reverse_sort[i] = (opt & INDOPTION_DESC) != 0;
						info->nulls_first[i] = (opt & INDOPTION_NULLS_FIRST) != 0;
					}
				}
				else if (amroutine->amcanorder)
				{
					/*
					 * 否则，通过尝试将此索引的 "<" 操作符映射到 B-树来识别对应的 B-树
					 * 操作符族。由于 "<" 唯一定义了排序顺序的行为，这是一个充分的测试。
					 *
					 * XXX 此方法相当慢且复杂。如果能有一种方法为其他索引类型的每个操作符族
					 * 显式声明对应的 B-树操作符族，会更好。
					 */
					info->sortopfamily = palloc_array(Oid, nkeycolumns);
					info->reverse_sort = palloc_array(bool, nkeycolumns);
					info->nulls_first = palloc_array(bool, nkeycolumns);

					for (i = 0; i < nkeycolumns; i++)
					{
						int16		opt = indexRelation->rd_indoption[i];
						Oid			ltopr;
						Oid			opfamily;
						Oid			opcintype;
						CompareType cmptype;

						info->reverse_sort[i] = (opt & INDOPTION_DESC) != 0;
						info->nulls_first[i] = (opt & INDOPTION_NULLS_FIRST) != 0;

						ltopr = get_opfamily_member_for_cmptype(info->opfamily[i],
																info->opcintype[i],
																info->opcintype[i],
																COMPARE_LT);
						if (OidIsValid(ltopr) &&
							get_ordering_op_properties(ltopr,
													   &opfamily,
													   &opcintype,
													   &cmptype) &&
							opcintype == info->opcintype[i] &&
							cmptype == COMPARE_LT)
						{
							/* 映射成功 */
							info->sortopfamily[i] = opfamily;
						}
						else
						{
							/* 失败... 静默地将该索引视为无序 */
							info->sortopfamily = NULL;
							info->reverse_sort = NULL;
							info->nulls_first = NULL;
							break;
						}
					}
				}
				else
				{
					info->sortopfamily = NULL;
					info->reverse_sort = NULL;
					info->nulls_first = NULL;
				}
			}
			else
			{
				info->amcanorderbyop = false;
				info->amoptionalkey = false;
				info->amsearcharray = false;
				info->amsearchnulls = false;
				info->amcanparallel = false;
				info->amhasgettuple = false;
				info->amhasgetbitmap = false;
				info->amcanmarkpos = false;
				info->amcostestimate = NULL;

				info->sortopfamily = NULL;
				info->reverse_sort = NULL;
				info->nulls_first = NULL;
			}

			/*
			 * 获取索引表达式和谓词（如果有）。必须修改从 relcache 获取的副本，使其
			 * 具有父关系的正确 varno，以便与 qual 子句正确匹配。
			 *
			 * 修正 varno 后，需要使用有效的 "root" 再次对索引表达式和谓词运行
			 * 常量化简。这可确保 Var 的 NullTest qual 能正确化简。
			 */
			info->indexprs = RelationGetIndexExpressions(indexRelation);
			info->indpred = RelationGetIndexPredicate(indexRelation);
			if (info->indexprs)
			{
				if (varno != 1)
					ChangeVarNodes((Node *) info->indexprs, 1, varno, 0);

				info->indexprs = (List *)
					eval_const_expressions(root, (Node *) info->indexprs);
			}
			if (info->indpred)
			{
				if (varno != 1)
					ChangeVarNodes((Node *) info->indpred, 1, varno, 0);

				info->indpred = (List *)
					eval_const_expressions(root,
										   (Node *) make_ands_explicit(info->indpred));
				info->indpred = make_ands_implicit((Expr *) info->indpred);
			}

			/* 使用已完成的 indexprs 数据构建目标列表 */
			info->indextlist = build_index_tlist(root, info, relation);

			info->indrestrictinfo = NIL;	/* 稍后在 indxpath.c 中设置 */
			info->predOK = false;	/* 稍后在 indxpath.c 中设置 */
			info->unique = index->indisunique;
			info->nullsnotdistinct = index->indnullsnotdistinct;
			info->immediate = index->indimmediate;
			info->hypothetical = false;

			/*
			 * 估算索引大小。如果不是部分索引，则将元组数估算值锁定为等于父表；如果
			 * 是部分索引，则必须使用与表相同的方法，但可以确定索引不大于表。此处必须
			 * 忽略分区索引，因为它们不是物理索引。
			 */
			if (indexRelation->rd_rel->relkind != RELKIND_PARTITIONED_INDEX)
			{
				if (info->indpred == NIL)
				{
					info->pages = RelationGetNumberOfBlocks(indexRelation);
					info->tuples = rel->tuples;
				}
				else
				{
					double		allvisfrac; /* dummy */

					estimate_rel_size(indexRelation, NULL,
									  &info->pages, &info->tuples, &allvisfrac);
					if (info->tuples > rel->tuples)
						info->tuples = rel->tuples;
				}

				/*
				 * 在索引处于打开状态时获取树高度
				 */
				if (amroutine->amgettreeheight)
				{
					info->tree_height = amroutine->amgettreeheight(indexRelation);
				}
				else
				{
					/* 对于其他索引类型，目前直接设为 "unknown" */
					info->tree_height = -1;
				}
			}
			else
			{
				/* 对于分区索引将这些字段清零 */
				info->pages = 0;
				info->tuples = 0.0;
				info->tree_height = -1;
			}

			index_close(indexRelation, NoLock);

			/*
			 * 历史上此处一直使用 lcons()。使用 lappend() 会更合理，但在两个索引看
			 * 起来同样有吸引力的情况下，那会导致规划器行为发生变化。目前继续保留
			 * lcons() --- 极少有表拥有多到使 lcons() 的 O(N^2) 行为真正成为问题的
			 * 索引数量。
			 */
			indexinfos = lcons(info, indexinfos);
		}

		list_free(indexoidlist);
	}

	rel->indexlist = indexinfos;

	rel->statlist = get_relation_statistics(root, rel, relation);

	/* 在 relcache 条目仍打开时，从中获取外部表信息 */
	if (relation->rd_rel->relkind == RELKIND_FOREIGN_TABLE)
	{
		/* 检查对外部表的访问是否受限 */
		if (unlikely((restrict_nonsystem_relation_kind & RESTRICT_RELKIND_FOREIGN_TABLE) != 0))
		{
			/* 不得存在内置外部表 */
			Assert(RelationGetRelid(relation) >= FirstNormalObjectId);

			ereport(ERROR,
					(errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
					 errmsg("access to non-system foreign table is restricted")));
		}

		rel->serverid = GetForeignServerIdByRelId(RelationGetRelid(relation));
		rel->fdwroutine = GetFdwRoutineForRelation(relation, true);
	}
	else
	{
		rel->serverid = InvalidOid;
		rel->fdwroutine = NULL;
	}

	/* 收集有关关系外键的信息（如果相关） */
	get_relation_foreign_keys(root, rel, relation, inhparent);

	/* 收集有关该关系表 AM 所实现函数的信息。 */
	if (relation->rd_tableam &&
		relation->rd_tableam->scan_set_tidrange != NULL &&
		relation->rd_tableam->scan_getnextslot_tidrange != NULL)
		rel->amflags |= AMFLAG_HAS_TID_RANGE;

	/*
	 * 收集有关关系分区方案的信息（如果有）。只有继承父关系才能是分区表。
	 */
	if (inhparent && relation->rd_rel->relkind == RELKIND_PARTITIONED_TABLE)
		set_relation_partition_info(root, rel, relation);

	table_close(relation, NoLock);
}

/*
 * get_relation_foreign_keys -
 * 	  检索给定关系的外键信息。
 *
 * 为相关外键创建 ForeignKeyOptInfo 并添加到 root->fkey_list。我们在仍持有
 * 打开的 relcache 条目时完成此事。如果等到所有 RelOptInfo 都构建完毕，
 * 有时可以避免创建无用的 ForeignKeyOptInfo，但重新打开 relcache 条目的
 * 代价可能会超过任何节省。
 */
static void
get_relation_foreign_keys(PlannerInfo *root, RelOptInfo *rel,
						  Relation relation, bool inhparent)
{
	List	   *rtable = root->parse->rtable;
	List	   *cachedfkeys;
	ListCell   *lc;

	/*
	 * 如果它不是基关系，就不关心其外键。此外，如果查询仅引用单个关系，可以
	 * 跳过查找，因为没有任何外键能满足下方的要求。
	 */
	if (rel->reloptkind != RELOPT_BASEREL ||
		list_length(rtable) < 2)
		return;

	/*
	 * 如果它是继承树的父关系，则忽略其外键。如果我们发现继承树的所有成员都
	 * 具有等价的外键约束，本可以做出基于外键的有用推导，但检测这一点所需的
	 * 代码尚未编写。
	 */
	if (inhparent)
		return;

	/*
	 * 从 relcache 中提取有关关系外键的数据。注意，该列表属于 relcache，可能
	 * 会在缓存刷新时消失，因此在本函数内不得执行任何进一步的目录访问。
	 */
	cachedfkeys = RelationGetFKeyList(relation);

	/*
	 * 找出此查询所关注的外键，并为它们创建 ForeignKeyOptInfo。我们仅需要引用
	 * 当前查询中其他某个 RTE 的外键。在包含自连接的查询中，被引用表可能对应
	 * 多个其他 RTE，应为每次出现都创建一个 ForeignKeyOptInfo。
	 *
	 * 理想情况下，会忽略对应于非基关系的 RTE，但在这里识别它们太困难，因此
	 * 最终可能会创建一些无用的 ForeignKeyOptInfo。果真如此，
	 * match_foreign_keys_to_quals() 会再次移除它们。
	 */
	foreach(lc, cachedfkeys)
	{
		ForeignKeyCacheInfo *cachedfk = (ForeignKeyCacheInfo *) lfirst(lc);
		Index		rti;
		ListCell   *lc2;

		/* conrelid 应始终等于正在考虑的表的 OID */
		Assert(cachedfk->conrelid == RelationGetRelid(relation));

		/* 跳过当前未强制执行的约束 */
		if (!cachedfk->conenforced)
			continue;

		/* 扫描以查找与 confrelid 匹配的其他 RTE */
		rti = 0;
		foreach(lc2, rtable)
		{
			RangeTblEntry *rte = (RangeTblEntry *) lfirst(lc2);
			ForeignKeyOptInfo *info;

			rti++;
			/* 如果不是正确的表则忽略 */
			if (rte->rtekind != RTE_RELATION ||
				rte->relid != cachedfk->confrelid)
				continue;
			/* 如果是继承父关系则忽略；它并不真正匹配 */
			if (rte->inh)
				continue;
			/* 忽略自引用外键；我们只关心连接 */
			if (rti == rel->relid)
				continue;

			/* 确定，创建一个条目 */
			info = makeNode(ForeignKeyOptInfo);
			info->con_relid = rel->relid;
			info->ref_relid = rti;
			info->nkeys = cachedfk->nkeys;
			memcpy(info->conkey, cachedfk->conkey, sizeof(info->conkey));
			memcpy(info->confkey, cachedfk->confkey, sizeof(info->confkey));
			memcpy(info->conpfeqop, cachedfk->conpfeqop, sizeof(info->conpfeqop));
			/* 将待由 match_foreign_keys_to_quals 填充的字段清零 */
			info->nmatched_ec = 0;
			info->nconst_ec = 0;
			info->nmatched_rcols = 0;
			info->nmatched_ri = 0;
			memset(info->eclass, 0, sizeof(info->eclass));
			memset(info->fk_eclass_member, 0, sizeof(info->fk_eclass_member));
			memset(info->rinfos, 0, sizeof(info->rinfos));

			root->fkey_list = lappend(root->fkey_list, info);
		}
	}
}

/*
 * get_relation_notnullatts -
 * 	  检索给定关系的列 NOT NULL 约束信息。
 *
 * 我们在 relcache 条目仍打开时完成此事，并将列 NOT NULL 约束信息存储在
 * 按关系 OID 索引的哈希表中。
 */
void
get_relation_notnullatts(PlannerInfo *root, Relation relation)
{
	Oid			relid = RelationGetRelid(relation);
	NotnullHashEntry *hentry;
	bool		found;
	Bitmapset  *notnullattnums = NULL;

	/* 如果该关系没有 NOT NULL 约束则提前退出 */
	if (relation->rd_att->constr == NULL ||
		!relation->rd_att->constr->has_not_null)
		return;

	/* 如果哈希表尚未创建，则创建它 */
	if (root->glob->rel_notnullatts_hash == NULL)
	{
		HTAB	   *hashtab;
		HASHCTL		hash_ctl;

		hash_ctl.keysize = sizeof(Oid);
		hash_ctl.entrysize = sizeof(NotnullHashEntry);
		hash_ctl.hcxt = CurrentMemoryContext;

		hashtab = hash_create("Relation NOT NULL attnums",
							  64L,	/* 任意初始大小 */
							  &hash_ctl,
							  HASH_ELEM | HASH_BLOBS | HASH_CONTEXT);

		root->glob->rel_notnullatts_hash = hashtab;
	}

	/*
	 * 如果尚无该关系 OID 的哈希条目，则创建一个。
	 */
	hentry = (NotnullHashEntry *) hash_search(root->glob->rel_notnullatts_hash,
											  &relid,
											  HASH_ENTER,
											  &found);

	/* 如果该关系 OID 的哈希条目已存在，则提前退出 */
	if (found)
		return;

	/* 收集此关系的列 NOT NULL 约束信息 */
	for (int i = 0; i < relation->rd_att->natts; i++)
	{
		CompactAttribute *attr = TupleDescCompactAttr(relation->rd_att, i);

		Assert(attr->attnullability != ATTNULLABLE_UNKNOWN);

		if (attr->attnullability == ATTNULLABLE_VALID)
		{
			notnullattnums = bms_add_member(notnullattnums, i + 1);

			/*
			 * 根据 RemoveAttributeById()，已删除列的 attnotnull 会被清除，因此无需
			 * 在上方条件中检查已删除列。
			 */
			Assert(!attr->attisdropped);
		}
	}

	/* ... 并初始化新的哈希条目 */
	hentry->notnullattnums = notnullattnums;
}

/*
 * find_relation_notnullatts -
 * 	  搜索哈希表并返回给定关系的列 NOT NULL 约束信息。
 */
Bitmapset *
find_relation_notnullatts(PlannerInfo *root, Oid relid)
{
	NotnullHashEntry *hentry;
	bool		found;

	if (root->glob->rel_notnullatts_hash == NULL)
		return NULL;

	hentry = (NotnullHashEntry *) hash_search(root->glob->rel_notnullatts_hash,
											  &relid,
											  HASH_FIND,
											  &found);
	if (!found)
		return NULL;

	return hentry->notnullattnums;
}

/*
 * infer_arbiter_indexes -
 * 	  确定用于仲裁推测性插入的唯一索引。
 *
 * 使用用户提供的推断子句表达式和谓词，在堆关系（目标表）上已定义且就绪的
 * 索引中匹配一个唯一索引。列/表达式必须精确匹配（尽管它们可以按任意顺序
 * 出现）。不过，用户给出的谓词只需要将插入限制到某个特定唯一索引（尤其是
 * 部分唯一索引）所覆盖的表区域的子集即可被推断出来。
 *
 * 此实现不考虑任何特定可用唯一索引属性使用哪个 B-树操作符类，除非推断规范
 * 中指定了操作符类。排序规则也是如此。特别是，推断过程在系统层面不依赖于
 * 默认操作符类。如果未指定操作符类（或排序规则），则所有匹配的索引（无论
 * 各属性的操作符类/排序规则是否与默认值匹配）都会用于推断。
 */
List *
infer_arbiter_indexes(PlannerInfo *root)
{
	OnConflictExpr *onconflict = root->parse->onConflict;

	/* 迭代状态 */
	Index		varno;
	RangeTblEntry *rte;
	Relation	relation;
	Oid			indexOidFromConstraint = InvalidOid;
	List	   *indexList;
	List	   *indexRelList = NIL;

	/*
	 * 用于将索引与用户给出的子句进行匹配的必需属性和表达式。在 ON CONFLICT
	 * ON CONSTRAINT 情况下，我们从该约束的索引计算这些信息以匹配所有其他索引，
	 * 从而顾及该索引可能正在被并发重建的情况。
	 */
	List	   *inferIndexExprs = (List *) onconflict->arbiterWhere;
	Bitmapset  *inferAttrs = NULL;
	List	   *inferElems = NIL;

	/* Results */
	List	   *results = NIL;
	bool		foundValid = false;

	/*
	 * 对于没有推断规范或命名约束的 ON CONFLICT DO NOTHING，快速返回 NIL。
	 * ON CONFLICT DO SELECT/UPDATE 语句必须始终提供两者之一（但解析器应当
	 * 已经捕获了该错误）。
	 */
	if (onconflict->arbiterElems == NIL &&
		onconflict->constraint == InvalidOid)
		return NIL;

	/*
	 * 无需锁定该关系，因为它已由重写器锁定，或在 expand_inherited_rtentry()
	 * 将其添加到查询的范围表时已锁定。
	 */
	varno = root->parse->resultRelation;
	rte = rt_fetch(varno, root->parse->rtable);

	relation = table_open(rte->relid, NoLock);

	/*
	 * 构建普通索引属性的规范化/BMS 表示，以及独立的表达式项列表。这简化了
	 * 与目录中索引定义的匹配。
	 */
	foreach_ptr(InferenceElem, elem, onconflict->arbiterElems)
	{
		Var		   *var;
		int			attno;

		/* 根据语法，不能同时指定约束名 */
		Assert(!OidIsValid(onconflict->constraint));

		if (!IsA(elem->expr, Var))
		{
			/* 如果不是普通 Var，暂时直接放入 inferElems */
			inferElems = lappend(inferElems, elem->expr);
			continue;
		}

		var = (Var *) elem->expr;
		attno = var->varattno;

		if (attno == 0)
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
					 errmsg("whole row unique index inference specifications are not supported")));

		inferAttrs = bms_add_member(inferAttrs,
									attno - FirstLowInvalidHeapAttributeNumber);
	}

	/*
	 * 接下来，打开所有索引。需要此列表用于两个目的：第一，如果给出了
	 * ON CONSTRAINT 子句且该约束的索引正在执行 REINDEX CONCURRENTLY，则需要
	 * 考虑该索引的所有匹配项。第二，如果 ON CONFLICT 子句中指定了属性列表，
	 * 则使用该列表查找属性与之匹配的索引。
	 */
	indexList = RelationGetIndexList(relation);
	foreach_oid(indexoid, indexList)
	{
		Relation	idxRel;

		/* 获取执行器最终将使用的相同锁类型 */
		idxRel = index_open(indexoid, rte->rellockmode);
		indexRelList = lappend(indexRelList, idxRel);
	}

	/*
	 * 如果命令中指定了约束名，则查找其索引。我们不立即返回它，因为需要执行
	 * 一些额外的理智性检查，而且还需要将其他索引包含为仲裁索引，以顾及
	 * REINDEX CONCURRENTLY 正在处理它的情况。
	 */
	if (onconflict->constraint != InvalidOid)
	{
		/* 根据语法，不能同时提供显式元素列表 */
		Assert(onconflict->arbiterElems == NIL);

		indexOidFromConstraint = get_constraint_index(onconflict->constraint);
		if (indexOidFromConstraint == InvalidOid)
			ereport(ERROR,
					(errcode(ERRCODE_WRONG_OBJECT_TYPE),
					 errmsg("constraint in ON CONFLICT clause has no associated index")));

		/*
		 * 查找命名约束对应的索引，以提取其属性和谓词。
		 */
		foreach_ptr(RelationData, idxRel, indexRelList)
		{
			Form_pg_index idxForm = idxRel->rd_index;

			if (indexOidFromConstraint == idxForm->indexrelid)
			{
				/* 已找到。 */
				Assert(idxForm->indisready);

				/*
				 * 设置 inferElems 和 inferIndexExprs 以匹配约束索引，以便在下面的循环中
				 * 匹配它们。
				 */
				for (int natt = 0; natt < idxForm->indnkeyatts; natt++)
				{
					int			attno;

					attno = idxRel->rd_index->indkey.values[natt];
					if (attno != InvalidAttrNumber)
						inferAttrs =
							bms_add_member(inferAttrs,
										   attno - FirstLowInvalidHeapAttributeNumber);
				}

				inferElems = RelationGetIndexExpressions(idxRel);
				inferIndexExprs = RelationGetIndexPredicate(idxRel);
				break;
			}
		}
	}

	/*
	 * 使用该表示遍历目标关系上的索引列表以查找匹配项。
	 */
	foreach_ptr(RelationData, idxRel, indexRelList)
	{
		Form_pg_index idxForm;
		Bitmapset  *indexedAttrs;
		List	   *idxExprs;
		List	   *predExprs;
		AttrNumber	natt;
		bool		match;

		/*
		 * 从索引的关系描述符中提取信息。
		 *
		 * 让执行器直接针对 !indimmediate 情况报错，因为省略推断子句时无论如何都
		 * 需要在那里强制检查。
		 */
		idxForm = idxRel->rd_index;

		/*
		 * 忽略未标记为 indisready 的索引，因为尚不能信任其目录结构。不过，如果
		 * 任何索引标记为 indisready 但尚未标记为 indisvalid，仍会考虑它们，因为
		 * 它们可能在运行期间变为有效。这样做允许持有稍晚目录快照的并发事务推断
		 * 出同一组索引，这对于防止虚假的 "duplicate key" 错误至关重要。
		 *
		 * 然而，另一个关键方面是，尚未标记为 indisvalid=true 的唯一索引可能尚未
		 * 完整，这意味着它可能无法检测到重复行。为了防止假阴性，我们要求在推断
		 * 出的索引集合中至少包含一个标记为有效的索引。
		 */
		if (!idxForm->indisready)
			continue;

		/*
		 * 对于分区表，忽略无效索引。某些分区可能（尚）没有该索引，那样在
		 * ExecInitPartitionInfo 期间就找不到匹配项。
		 */
		if (relation->rd_rel->relkind == RELKIND_PARTITIONED_TABLE &&
			!idxForm->indisvalid)
			continue;

		/*
		 * 注意，此处不执行类似 get_relation_info() 的 indcheckxmin 检查来剔除候选
		 * 索引，因为唯一性检查只关心最近已提交的元组版本。
		 */

		/*
		 * 查找 "ON constraint_name" 变体的匹配项，它可能不是唯一约束。这只能是
		 * 约束名。
		 */
		if (indexOidFromConstraint == idxForm->indexrelid)
		{
			/*
			 * 排除约束不支持 ON CONFLICT DO UPDATE 和 ON CONFLICT DO SELECT。
			 */
			if (idxForm->indisexclusion &&
				(onconflict->action == ONCONFLICT_UPDATE ||
				 onconflict->action == ONCONFLICT_SELECT))
				ereport(ERROR,
						errcode(ERRCODE_WRONG_OBJECT_TYPE),
						errmsg("ON CONFLICT DO %s not supported with exclusion constraints",
							   onconflict->action == ONCONFLICT_UPDATE ? "UPDATE" : "SELECT"));

			/* 直接将此项视为匹配 */
			results = lappend_oid(results, idxForm->indexrelid);
			foundValid |= idxForm->indisvalid;
			continue;
		}
		else if (indexOidFromConstraint != InvalidOid)
		{
			/*
			 * 在 "ON constraint_name DO SELECT/UPDATE" 情况下，需要跳过非唯一候选项。
			 */
			if (!idxForm->indisunique &&
				(onconflict->action == ONCONFLICT_UPDATE ||
				 onconflict->action == ONCONFLICT_SELECT))
				continue;
		}
		else
		{
			/*
			 * 此时仅考虑常规推断（非命名约束），因此如果所考虑的索引不是唯一索引，
			 * 可直接跳过。
			 */
			if (!idxForm->indisunique)
				continue;
		}

		/*
		 * 带 WITHOUT OVERLAPS 的所谓唯一约束实际上是排除约束，因此也跳过它们。
		 */
		if (idxForm->indisexclusion)
			continue;

		/* 构建普通（非表达式）索引属性的 BMS 表示 */
		indexedAttrs = NULL;
		for (natt = 0; natt < idxForm->indnkeyatts; natt++)
		{
			int			attno = idxRel->rd_index->indkey.values[natt];

			if (attno != 0)
				indexedAttrs = bms_add_member(indexedAttrs,
											  attno - FirstLowInvalidHeapAttributeNumber);
		}

		/* 非表达式属性（如果有）必须匹配 */
		if (!bms_equal(indexedAttrs, inferAttrs))
			continue;

		/* 表达式属性（如果有）必须匹配 */
		idxExprs = RelationGetIndexExpressions(idxRel);
		if (idxExprs)
		{
			if (varno != 1)
				ChangeVarNodes((Node *) idxExprs, 1, varno, 0);

			idxExprs = (List *) eval_const_expressions(root, (Node *) idxExprs);
		}

		/*
		 * 如果存在 arbiterElems，则检查它们。（注意，如果命令行中给出了约束名，
		 * 此列表为 NIL。）
		 */
		match = true;
		foreach_ptr(InferenceElem, elem, onconflict->arbiterElems)
		{
			/*
			 * 确保推断表达式元素的排序规则/操作符类方面匹配。尽管此循环主要关注匹配
			 * 表达式，但这里是同时检查作为推断元素出现的表达式和普通（非表达式）属性
			 * 的便捷位置。
			 */
			if (!infer_collation_opclass_match(elem, idxRel, idxExprs))
			{
				match = false;
				break;
			}

			/*
			 * 普通 Var 不计入表达式元素数量，且其是否满足索引定义的问题已经考虑过
			 * （必须满足）。
			 */
			if (IsA(elem->expr, Var))
				continue;

			/*
			 * 在少数需要 infer_collation_opclass_match() 执行实际工作的情况下，不妨
			 * 避免冗余检查。否则，检查元素表达式是否出现在目录中的索引定义中。
			 */
			if (elem->infercollid != InvalidOid ||
				elem->inferopclass != InvalidOid ||
				list_member(idxExprs, elem->expr))
				continue;

			match = false;
			break;
		}
		if (!match)
			continue;

		/*
		 * 在从属性列表进行推断的情况下，确保推断子句中的表达式元素没有遗漏任何
		 * 目录中的表达式。当唯一索引冗余重复同一属性，或属性在推断子句中冗余出现
		 * 多次时，这会正确处理。
		 *
		 * 在指定了约束名的情况下，确保候选项具有与命名约束的索引相同的表达式集合。
		 */
		if (list_difference(idxExprs, inferElems) != NIL)
			continue;

		predExprs = RelationGetIndexPredicate(idxRel);
		if (predExprs)
		{
			if (varno != 1)
				ChangeVarNodes((Node *) predExprs, 1, varno, 0);

			predExprs = (List *)
				eval_const_expressions(root,
									   (Node *) make_ands_explicit(predExprs));
			predExprs = make_ands_implicit((Expr *) predExprs);
		}

		/*
		 * 部分索引对每种 ON CONFLICT 形式的影响不同：如果指定了约束名，则谓词必须
		 * 完全相同。在常规推断中，索引的谓词必须由 WHERE 子句所蕴含。
		 */
		if (OidIsValid(indexOidFromConstraint))
		{
			if (list_difference(predExprs, inferIndexExprs) != NIL)
				continue;
		}
		else
		{
			if (!predicate_implied_by(predExprs, inferIndexExprs, false))
				continue;
		}

		/* 全部通过 -- 将此索引视为匹配 */
		results = lappend_oid(results, idxForm->indexrelid);
		foundValid |= idxForm->indisvalid;
	}

	/* 关闭所有索引 */
	foreach_ptr(RelationData, idxRel, indexRelList)
	{
		index_close(idxRel, NoLock);
	}

	list_free(indexList);
	list_free(indexRelList);
	table_close(relation, NoLock);

	/* 要求至少有一个 indisvalid 索引 */
	if (results == NIL || !foundValid)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_COLUMN_REFERENCE),
				 errmsg("there is no unique or exclusion constraint matching the ON CONFLICT specification")));

	return results;
}

/*
 * infer_collation_opclass_match - 确保推断元素的操作符类/排序规则匹配
 *
 * 给定推断规范中的唯一索引推断元素，如果指定了排序规则或操作符类，则验证
 * 至少存在一个匹配的索引属性（偶尔可能不止一个）。在推断规范不包含排序
 * 规则或操作符类的常见情况下跳过此检查（而是匹配所有项，不考虑索引属性在
 * 目录中记录的排序规则/操作符类）。
 *
 * 至少在历史上，Postgres 未提供与默认相等概念不同的排序规则或操作符类，
 * 因此这些附加条件应仅在少数情况下才需要。
 *
 * 当推断元素匹配某个在目录中记录为已索引但不满足额外操作符类/排序规则
 * 条件的属性时，不要立即放弃。这样做是为了使实现尽可能宽容目录中索引
 * 属性内部的冗余（或者用处稍小的推断规范元素内部的冗余）。如果看似冗余
 * 索引的属性之间排序规则实际不同（无论在同一索引内还是跨索引），那么就
 * 不存在真正的冗余。
 *
 * 注意，如果某个推断元素同时指定了操作符类和排序规则，则两者必须在索引
 * 目录定义中的至少某个特定属性上同时匹配，该推断元素才被视为已推断/已满足。
 */
static bool
infer_collation_opclass_match(InferenceElem *elem, Relation idxRel,
							  List *idxExprs)
{
	AttrNumber	natt;
	Oid			inferopfamily = InvalidOid; /* opclass opfamily 的 OID */
	Oid			inferopcinputtype = InvalidOid; /* opclass 输入类型的 OID */
	int			nplain = 0;		/* 观察到的普通属性数量 */

	/*
	 * 如果推断规范元素缺少排序规则/操作符类，则无需检查精确匹配。
	 */
	if (elem->infercollid == InvalidOid && elem->inferopclass == InvalidOid)
		return true;

	/*
	 * 查找操作符族和输入类型，用于匹配索引
	 */
	if (elem->inferopclass)
	{
		inferopfamily = get_opclass_family(elem->inferopclass);
		inferopcinputtype = get_opclass_input_type(elem->inferopclass);
	}

	for (natt = 1; natt <= idxRel->rd_att->natts; natt++)
	{
		Oid			opfamily = idxRel->rd_opfamily[natt - 1];
		Oid			opcinputtype = idxRel->rd_opcintype[natt - 1];
		Oid			collation = idxRel->rd_indcollation[natt - 1];
		int			attno = idxRel->rd_index->indkey.values[natt - 1];

		if (attno != 0)
			nplain++;

		if (elem->inferopclass != InvalidOid &&
			(inferopfamily != opfamily || inferopcinputtype != opcinputtype))
		{
			/* 属性需要匹配操作符类，但未匹配 */
			continue;
		}

		if (elem->infercollid != InvalidOid &&
			elem->infercollid != collation)
		{
			/* 属性需要匹配排序规则，但未匹配 */
			continue;
		}

		/* 如果找到一个匹配的索引属性，就足够了 -- 返回 true */
		if (IsA(elem->expr, Var))
		{
			if (((Var *) elem->expr)->varattno == attno)
				return true;
		}
		else if (attno == 0)
		{
			Node	   *nattExpr = list_nth(idxExprs, (natt - 1) - nplain);

			/*
			 * 注意，与 match_index_to_operand() 等例程不同，这里无需关心
			 * RelabelType。索引定义和推断子句中都不应包含它们。
			 */
			if (equal(elem->expr, nattExpr))
				return true;
		}
	}

	return false;
}

/*
 * estimate_rel_size - 估算表或索引中的页数和元组数
 *
 * 同时估算在可见性映射中标记为全部可见的页面比例，供仅索引扫描估算使用。
 *
 * 如果 attr_widths 不为 NULL，它指向关系的 attr_widths[] 缓存的零号索引项；
 * 如果出于估算目的需要计算属性宽度，则在此填充它。
 */
void
estimate_rel_size(Relation rel, int32 *attr_widths,
				  BlockNumber *pages, double *tuples, double *allvisfrac)
{
	BlockNumber curpages;
	BlockNumber relpages;
	double		reltuples;
	BlockNumber relallvisible;
	double		density;

	if (RELKIND_HAS_TABLE_AM(rel->rd_rel->relkind))
	{
		table_relation_estimate_size(rel, attr_widths, pages, tuples,
									 allvisfrac);
	}
	else if (rel->rd_rel->relkind == RELKIND_INDEX)
	{
		/*
		 * XXX：将其移入回调函数可能会更好，例如各索引类型知道自己是否有元页。
		 */

		/* 它拥有存储，可以调用 smgr */
		curpages = RelationGetNumberOfBlocks(rel);

		/* 报告估算页数 */
		*pages = curpages;
		/* 如果关系明显为空则快速退出 */
		if (curpages == 0)
		{
			*tuples = 0;
			*allvisfrac = 0;
			return;
		}

		/* 将 pg_class 中的值强制转换为更合适的类型 */
		relpages = (BlockNumber) rel->rd_rel->relpages;
		reltuples = (double) rel->rd_rel->reltuples;
		relallvisible = (BlockNumber) rel->rd_rel->relallvisible;

		/*
		 * 估算元组数时扣除元页。这是权宜之计，因为它对索引结构的假设超出了应有的
		 * 程度。目前对 B-树、哈希和 GIN 索引没问题，但对 GiST 索引存疑。
		 */
		if (relpages > 0)
		{
			curpages--;
			relpages--;
		}

		/* 根据先前的元组密度估算元组数 */
		if (reltuples >= 0 && relpages > 0)
			density = reltuples / (double) relpages;
		else
		{
			/*
			 * 如果因为该关系从未执行过清理而没有数据，则根据属性数据类型估算元组
			 * 宽度。此处假设页面完全填满，这对表是可以的（因为推测它们尚未执行过
			 * VACUUM），但对索引来说可能是高估。幸运的是，get_relation_info() 可以
			 * 将该高估钳制在父表的大小以内。
			 *
			 * 注意：本代码有意忽略对齐考量，因为 (a) 考虑到估算有多粗糙，那样做属于
			 * 画蛇添足，并且 (b) 它会在默认计划中造成平台相关性，这给回归测试带来
			 * 不小的麻烦。
			 *
			 * XXX：此逻辑是否应该更特定于索引类型？
			 */
			int32		tuple_width;

			tuple_width = get_rel_data_width(rel, attr_widths);
			tuple_width += MAXALIGN(SizeofHeapTupleHeader);
			tuple_width += sizeof(ItemIdData);
			/* 注意：此处的整数除法是有意为之 */
			density = (BLCKSZ - SizeOfPageHeaderData) / tuple_width;
		}
		*tuples = rint(density * (double) curpages);

		/*
		 * 我们按原样使用 relallvisible，而不像对页数和元组数那样按比例放大，理由
		 * 是自上次 VACUUM 以来新增的任何页面极有可能未标记为全部可见。但
		 * costsize.c 需要将其转换为比例。
		 */
		if (relallvisible == 0 || curpages <= 0)
			*allvisfrac = 0;
		else if ((double) relallvisible >= curpages)
			*allvisfrac = 1;
		else
			*allvisfrac = (double) relallvisible / curpages;
	}
	else
	{
		/*
		 * 直接使用 pg_class 中的值。这涵盖外部表、序列以及无存储的 relkind
		 * （不应到达此处？）；参见 AddNewRelationTuple() 中的初始化。注意，如果
		 * reltuples 为 -1，FDW 必须能够应对！
		 */
		*pages = rel->rd_rel->relpages;
		*tuples = rel->rd_rel->reltuples;
		*allvisfrac = 0;
	}
}


/*
 * get_rel_data_width
 *
 * 估算关系元组（数据部分）的平均宽度。
 *
 * 如果 attr_widths 不为 NULL，它指向关系的 attr_widths[] 缓存的零号索引项；
 * 请酌情使用并更新该缓存。
 *
 * 目前我们忽略已删除列。理想情况下应将它们包含在结果中，但我们无法获取
 * 有关它们的信息；而且由于它们可能大多为 NULL，将其视为零宽度也未必是
 * 错误的处理。
 */
int32
get_rel_data_width(Relation rel, int32 *attr_widths)
{
	int64		tuple_width = 0;
	int			i;

	for (i = 1; i <= RelationGetNumberOfAttributes(rel); i++)
	{
		Form_pg_attribute att = TupleDescAttr(rel->rd_att, i - 1);
		int32		item_width;

		if (att->attisdropped)
			continue;

		/* 使用先前缓存的数据（如果有） */
		if (attr_widths != NULL && attr_widths[i] > 0)
		{
			tuple_width += attr_widths[i];
			continue;
		}

		/* 这应与 costsize.c 中的 set_rel_width() 匹配 */
		item_width = get_attavgwidth(RelationGetRelid(rel), i);
		if (item_width <= 0)
		{
			item_width = get_typavgwidth(att->atttypid, att->atttypmod);
			Assert(item_width > 0);
		}
		if (attr_widths != NULL)
			attr_widths[i] = item_width;
		tuple_width += item_width;
	}

	return clamp_width_est(tuple_width);
}

/*
 * get_relation_data_width
 *
 * get_rel_data_width 的外部 API：行为相同，只是必须自行打开 relcache
 * 条目。
 */
int32
get_relation_data_width(Oid relid, int32 *attr_widths)
{
	int32		result;
	Relation	relation;

	/* 如上所述，假设关系已锁定 */
	relation = table_open(relid, NoLock);

	result = get_rel_data_width(relation, attr_widths);

	table_close(relation, NoLock);

	return result;
}


/*
 * get_relation_constraints
 *
 * 检索给定关系的适用约束表达式。仅考虑已验证的约束。
 *
 * 返回一个约束表达式的 List（可能为空）。每个表达式都已规范化，且其 Var
 * 已修改为具有由 rel->relid 指示的 varno。这使得表达式易于与取自 WHERE
 * 的表达式进行比较。
 *
 * 如果 include_noinherit 为 true，则可以包含标记为 NO INHERIT 的约束。
 *
 * 如果 include_notnull 为 true，则为每个标记为 attnotnull 的列生成
 * "col IS NOT NULL" 表达式并添加到结果中。
 *
 * 如果 include_partition 为 true 且关系是分区，则同时包含分区约束。
 *
 * 注意：目前每次规划器运行对每个关系最多调用此函数一次，且在许多情况下
 * 根本不会调用，因此似乎没有必要在 RelOptInfo 中缓存该数据。
 */
static List *
get_relation_constraints(PlannerInfo *root,
						 Oid relationObjectId, RelOptInfo *rel,
						 bool include_noinherit,
						 bool include_notnull,
						 bool include_partition)
{
	List	   *result = NIL;
	Index		varno = rel->relid;
	Relation	relation;
	TupleConstr *constr;

	/*
	 * 假设关系已安全锁定。
	 */
	relation = table_open(relationObjectId, NoLock);

	constr = relation->rd_att->constr;
	if (constr != NULL)
	{
		int			num_check = constr->num_check;
		int			i;

		for (i = 0; i < num_check; i++)
		{
			Node	   *cexpr;

			/*
			 * 如果此约束尚未完全验证，则此处必须忽略它。
			 */
			if (!constr->check[i].ccvalid)
				continue;

			/*
			 * NOT ENFORCED 约束始终标记为无效，本应已被忽略。
			 */
			Assert(constr->check[i].ccenforced);

			/*
			 * 如果是 NO INHERIT 且未告知我们这样是安全的，也忽略它。
			 */
			if (constr->check[i].ccnoinherit && !include_noinherit)
				continue;

			cexpr = stringToNode(constr->check[i].ccbin);

			/*
			 * 将 Var 修正为所需的 varno。这必须在常量化简之前完成，因为
			 * eval_const_expressions 会基于 varno 化简 Var 的 NullTest。
			 */
			if (varno != 1)
				ChangeVarNodes(cexpr, 1, varno, 0);

			/*
			 * 对每个表达式运行常量化简和规范化。这不仅是一项优化，而且是必需的，因为
			 * 我们将把它与经类似处理的 qual 子句进行比较，否则可能无法检测到有效匹配。
			 * 这必须与 preprocess_expression() 中对 qual 子句的处理匹配！（不过，
			 * 可以跳过涉及子查询的处理，因为 CHECK 约束中不允许包含子查询。）
			 */
			cexpr = eval_const_expressions(root, cexpr);

			cexpr = (Node *) canonicalize_qual((Expr *) cexpr, true);

			/*
			 * 最后，转换为隐式 AND 格式（即 List），并将结果项追加到输出列表中。
			 */
			result = list_concat(result,
								 make_ands_implicit((Expr *) cexpr));
		}

		/* 如果请求，则以表达式形式添加 NOT NULL 约束 */
		if (include_notnull && constr->has_not_null)
		{
			int			natts = relation->rd_att->natts;

			for (i = 1; i <= natts; i++)
			{
				CompactAttribute *att = TupleDescCompactAttr(relation->rd_att, i - 1);

				if (att->attnullability == ATTNULLABLE_VALID && !att->attisdropped)
				{
					Form_pg_attribute wholeatt = TupleDescAttr(relation->rd_att, i - 1);
					NullTest   *ntest = makeNode(NullTest);

					ntest->arg = (Expr *) makeVar(varno,
												  i,
												  wholeatt->atttypid,
												  wholeatt->atttypmod,
												  wholeatt->attcollation,
												  0);
					ntest->nulltesttype = IS_NOT_NULL;

					/*
					 * 即使对于复合列，argisrow=false 也是正确的，因为在这种情况下 attnotnull
					 * 并不代表 SQL 规范的 IS NOT NULL 测试，而只是 IS DISTINCT FROM NULL。
					 */
					ntest->argisrow = false;
					ntest->location = -1;
					result = lappend(result, ntest);
				}
			}
		}
	}

	/*
	 * 如果请求，则添加分区约束。
	 */
	if (include_partition && relation->rd_rel->relispartition)
	{
		/* 确保已设置 rel->partition_qual */
		set_baserel_partition_constraint(relation, rel);
		result = list_concat(result, rel->partition_qual);
	}

	/*
	 * 展开约束表达式中的虚拟生成列。
	 */
	if (result)
		result = (List *) expand_generated_columns_in_expr((Node *) result,
														   relation,
														   varno);

	table_close(relation, NoLock);

	return result;
}

/*
 * 尝试加载统计对象的数据。
 *
 * 我们不知道（由 statOid 和 inh 值指定的）数据是否存在。结果存储在
 * stainfos 列表中。
 */
static void
get_relation_statistics_worker(List **stainfos, RelOptInfo *rel,
							   Oid statOid, bool inh,
							   Bitmapset *keys, List *exprs)
{
	Form_pg_statistic_ext_data dataForm;
	HeapTuple	dtup;

	dtup = SearchSysCache2(STATEXTDATASTXOID,
						   ObjectIdGetDatum(statOid), BoolGetDatum(inh));
	if (!HeapTupleIsValid(dtup))
		return;

	dataForm = (Form_pg_statistic_ext_data) GETSTRUCT(dtup);

	/* 为每种已构建的类型添加一个 StatisticExtInfo */
	if (statext_is_kind_built(dtup, STATS_EXT_NDISTINCT))
	{
		StatisticExtInfo *info = makeNode(StatisticExtInfo);

		info->statOid = statOid;
		info->inherit = dataForm->stxdinherit;
		info->rel = rel;
		info->kind = STATS_EXT_NDISTINCT;
		info->keys = bms_copy(keys);
		info->exprs = exprs;

		*stainfos = lappend(*stainfos, info);
	}

	if (statext_is_kind_built(dtup, STATS_EXT_DEPENDENCIES))
	{
		StatisticExtInfo *info = makeNode(StatisticExtInfo);

		info->statOid = statOid;
		info->inherit = dataForm->stxdinherit;
		info->rel = rel;
		info->kind = STATS_EXT_DEPENDENCIES;
		info->keys = bms_copy(keys);
		info->exprs = exprs;

		*stainfos = lappend(*stainfos, info);
	}

	if (statext_is_kind_built(dtup, STATS_EXT_MCV))
	{
		StatisticExtInfo *info = makeNode(StatisticExtInfo);

		info->statOid = statOid;
		info->inherit = dataForm->stxdinherit;
		info->rel = rel;
		info->kind = STATS_EXT_MCV;
		info->keys = bms_copy(keys);
		info->exprs = exprs;

		*stainfos = lappend(*stainfos, info);
	}

	if (statext_is_kind_built(dtup, STATS_EXT_EXPRESSIONS))
	{
		StatisticExtInfo *info = makeNode(StatisticExtInfo);

		info->statOid = statOid;
		info->inherit = dataForm->stxdinherit;
		info->rel = rel;
		info->kind = STATS_EXT_EXPRESSIONS;
		info->keys = bms_copy(keys);
		info->exprs = exprs;

		*stainfos = lappend(*stainfos, info);
	}

	ReleaseSysCache(dtup);
}

/*
 * get_relation_statistics
 * 		检索表上定义的扩展统计信息。
 *
 * 返回描述这些统计信息的 StatisticExtInfo 对象 List（可能为空）。注意，
 * 这不会加载实际的统计数据，仅加载标识性元数据。仅考虑实际已构建的统计
 * 信息。
 */
static List *
get_relation_statistics(PlannerInfo *root, RelOptInfo *rel,
						Relation relation)
{
	Index		varno = rel->relid;
	List	   *statoidlist;
	List	   *stainfos = NIL;
	ListCell   *l;

	statoidlist = RelationGetStatExtList(relation);

	foreach(l, statoidlist)
	{
		Oid			statOid = lfirst_oid(l);
		Form_pg_statistic_ext staForm;
		HeapTuple	htup;
		Bitmapset  *keys = NULL;
		List	   *exprs = NIL;
		int			i;

		htup = SearchSysCache1(STATEXTOID, ObjectIdGetDatum(statOid));
		if (!HeapTupleIsValid(htup))
			elog(ERROR, "cache lookup failed for statistics object %u", statOid);
		staForm = (Form_pg_statistic_ext) GETSTRUCT(htup);

		/*
		 * 首先，构建所覆盖列的数组。如果该对象内没有任何统计信息实际已构建，这些
		 * 工作最终会被浪费，但似乎不值得为那种情况费心。
		 */
		for (i = 0; i < staForm->stxkeys.dim1; i++)
			keys = bms_add_member(keys, staForm->stxkeys.values[i]);

		/*
		 * 预处理表达式（如果有）。读取表达式，修正 varno，并通过
		 * eval_const_expressions 运行它们。
		 *
		 * XXX 目前还不知道此统计对象在任一 stxdinherit 值下是否存在任何数据。但
		 * 合理假设至少存在其中之一，甚至两者都有。因此在此处处理键和表达式更好。
		 */
		{
			bool		isnull;
			Datum		datum;

			/* 解码表达式（如果有） */
			datum = SysCacheGetAttr(STATEXTOID, htup,
									Anum_pg_statistic_ext_stxexprs, &isnull);

			if (!isnull)
			{
				char	   *exprsString;

				exprsString = TextDatumGetCString(datum);
				exprs = (List *) stringToNode(exprsString);
				pfree(exprsString);

				/* 展开表达式中的虚拟生成列 */
				exprs = (List *) expand_generated_columns_in_expr((Node *) exprs, relation, 1);

				/*
				 * 修改从 relcache 获取的副本，使其具有父关系的正确 varno，以便与 qual
				 * 子句正确匹配。
				 *
				 * 这必须在常量化简之前完成，因为 eval_const_expressions 会基于 varno
				 * 化简 Var 的 NullTest。
				 */
				if (varno != 1)
					ChangeVarNodes((Node *) exprs, 1, varno, 0);

				/*
				 * 通过 eval_const_expressions 运行表达式。这不仅是一项优化，而且是必需的，
				 * 因为规划器会将它们与经类似处理的 qual 子句进行比较，否则可能无法检测到
				 * 有效匹配。不过不得使用 canonicalize_qual，因为它们不是 qual 表达式。
				 */
				exprs = (List *) eval_const_expressions(root, (Node *) exprs);

				/* 不妨也修正 opfuncids */
				fix_opfuncids((Node *) exprs);
			}
		}

		/* 针对可能的 stxdinherit 标志值提取统计信息 */

		get_relation_statistics_worker(&stainfos, rel, statOid, true, keys, exprs);

		get_relation_statistics_worker(&stainfos, rel, statOid, false, keys, exprs);

		ReleaseSysCache(htup);
		bms_free(keys);
	}

	list_free(statoidlist);

	return stainfos;
}

/*
 * relation_excluded_by_constraints
 *
 * 检测关系是否无需扫描，因为其约束条件要么自相矛盾，要么与该关系的适用
 * 约束不一致。
 *
 * 注意：此函数仅检查 rel->relid、rel->reloptkind 和 rel->baserestrictinfo；
 * 因此它可以在填充 RelOptInfo 的其他字段之前调用。
 */
bool
relation_excluded_by_constraints(PlannerInfo *root,
								 RelOptInfo *rel, RangeTblEntry *rte)
{
	bool		include_noinherit;
	bool		include_notnull;
	bool		include_partition = false;
	List	   *safe_restrictions;
	List	   *constraint_pred;
	List	   *safe_constraints;
	ListCell   *lc;

	/* 截至目前，约束排除仅适用于简单关系。 */
	Assert(IS_SIMPLE_REL(rel));

	/*
	 * 如果没有基本约束子句，就不可能在下文证明任何东西，因此快速退出。
	 */
	if (rel->baserestrictinfo == NIL)
		return false;

	/*
	 * 无论 constraint_exclusion 如何设置，都检测常量 FALSE 或 NULL 的约束子句。
	 * 尽管常量折叠会将 "anything AND FALSE" 化简为仅 "FALSE"，但由于 qual
	 * 下推和其他机制，baserestrictinfo 列表仍可能包含除 FALSE 常量外的其他
	 * 成员；因此检查所有成员。这不会很常触发，但代价似乎足够低，无论如何都
	 * 值得去做。（没有它，我们将错过 9.5 及更早版本通过迂回得多的方法找到的
	 * 一些优化。）
	 */
	foreach(lc, rel->baserestrictinfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);
		Expr	   *clause = rinfo->clause;

		if (clause && IsA(clause, Const) &&
			(((Const *) clause)->constisnull ||
			 !DatumGetBool(((Const *) clause)->constvalue)))
			return true;
	}

	/*
	 * 根据 constraint_exclusion 跳过进一步测试。
	 */
	switch (constraint_exclusion)
	{
		case CONSTRAINT_EXCLUSION_OFF:
			/* 在 'off' 模式下，绝不执行任何进一步测试 */
			return false;

		case CONSTRAINT_EXCLUSION_PARTITION:

			/*
			 * 当 constraint_exclusion 设为 'partition' 时，仅处理 appendrel 成员。
			 * 分区剪枝已经应用，因此此处无需考虑该关系的分区约束。
			 */
			if (rel->reloptkind == RELOPT_OTHER_MEMBER_REL)
				break;			/* appendrel 成员，因此处理它 */
			return false;

		case CONSTRAINT_EXCLUSION_ON:

			/*
			 * 在 'on' 模式下，始终应用约束排除。如果正在考虑一个身为分区的基关系
			 * （即它是直接命名的，而非从父表展开得到的），则其分区约束尚未考虑，因此
			 * 在此处的处理中包含它们。
			 */
			if (rel->reloptkind == RELOPT_BASEREL)
				include_partition = true;
			break;				/* 始终尝试排除 */
	}

	/*
	 * 检查自相矛盾的约束子句。我们不敢对非不可变函数进行推导，但任何自相矛盾
	 * 的不可变子句都允许我们得出无需扫描的结论。
	 *
	 * 注意：剥离 RestrictInfo，因为 predicate_refuted_by() 不期望在其谓词参数
	 * 中看到 RestrictInfo。
	 */
	safe_restrictions = NIL;
	foreach(lc, rel->baserestrictinfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		if (!contain_mutable_functions((Node *) rinfo->clause))
			safe_restrictions = lappend(safe_restrictions, rinfo->clause);
	}

	/*
	 * 此处可以使用弱反驳，因为正在将约束子句与约束子句进行比较。
	 */
	if (predicate_refuted_by(safe_restrictions, safe_restrictions, true))
		return true;

	/*
	 * 只有普通关系才有约束，因此对于其他 rtekind 在此处停止。
	 */
	if (rte->rtekind != RTE_RELATION)
		return false;

	/*
	 * 如果仅扫描此表，可以使用 NO INHERIT 约束；如果还要扫描其子表，则不能。
	 * （注意，分区表不应有 NO INHERIT 约束；但此处没必要做此假设。）
	 */
	include_noinherit = !rte->inh;

	/*
	 * 目前，除非这是分区表，否则必须将 attnotnull 约束视为 NO INHERIT。将来
	 * 可能会更准确地跟踪它们的继承状态，从而允许改进此处。
	 *
	 * XXX 是否需要/想要修改这一点？
	 */
	include_notnull = (!rte->inh || rte->relkind == RELKIND_PARTITIONED_TABLE);

	/*
	 * 获取适当的约束表达式集合。
	 */
	constraint_pred = get_relation_constraints(root, rte->relid, rel,
											   include_noinherit,
											   include_notnull,
											   include_partition);

	/*
	 * 目前不强制要求 CHECK 约束仅包含不可变函数，因此必须在此检查。我们不敢
	 * 从非不可变函数的规划期求值得出结论。由于它们是 AND 连接的，可以直接忽略
	 * 列表中的任何易变约束，仅对其余约束进行推理。
	 */
	safe_constraints = NIL;
	foreach(lc, constraint_pred)
	{
		Node	   *pred = (Node *) lfirst(lc);

		if (!contain_mutable_functions(pred))
			safe_constraints = lappend(safe_constraints, pred);
	}

	/*
	 * 这些约束实际上是 AND 连接在一起的，因此可以直接尝试一次性反驳整个集合。
	 * 这可能使我们做出逐个考虑时会失败的证明。
	 *
	 * 注意：使用 rel->baserestrictinfo，而不是看似明显优化的
	 * safe_restrictions。某些子句可能是同时包含易变和非易变子子句的 OR 子句，
	 * 利用非易变部分进行推导是可以的。
	 *
	 * 我们需要强反驳，因为必须证明约束会产生 false，而不仅仅是 NULL。
	 */
	if (predicate_refuted_by(safe_constraints, rel->baserestrictinfo, false))
		return true;

	return false;
}


/*
 * build_physical_tlist
 *
 * 构建一个按顺序精确包含该关系用户属性的目标列表。执行器可以特殊处理此类
 * tlist 以避免运行时的投影步骤，因此我们优先为扫描节点使用此类 tlist。
 *
 * 例外：如果存在任何已删除或缺少的列，则放弃并返回 NIL。理想情况下也希望
 * 处理这些情况。不过这会给 ExecTypeFromTL 带来问题，它可能被要求为一个包含
 * 已不存在类型 Var 的 tlist 构建 tupdesc。理论上可以从关系的 pg_attribute
 * 条目中挖出所需信息，但该数据对 ExecTypeFromTL 并非唾手可得。目前，当存在
 * 已删除列时，不应用物理 tlist 优化。
 *
 * 我们也支持为子查询、函数、值列表、表表达式和 CTE 构建"物理" tlist，因为
 * 同样的优化也可能发生在 SubqueryScan、FunctionScan、ValuesScan、CteScan、
 * TableFunc、NamedTuplestoreScan 和 WorkTableScan 节点中。
 */
List *
build_physical_tlist(PlannerInfo *root, RelOptInfo *rel)
{
	List	   *tlist = NIL;
	Index		varno = rel->relid;
	RangeTblEntry *rte = planner_rt_fetch(varno, root);
	Relation	relation;
	Query	   *subquery;
	Var		   *var;
	ListCell   *l;
	int			attrno,
				numattrs;
	List	   *colvars;

	switch (rte->rtekind)
	{
		case RTE_RELATION:
			/* 假设已持有足够的锁 */
			relation = table_open(rte->relid, NoLock);

			numattrs = RelationGetNumberOfAttributes(relation);
			for (attrno = 1; attrno <= numattrs; attrno++)
			{
				Form_pg_attribute att_tup = TupleDescAttr(relation->rd_att,
														  attrno - 1);

				if (att_tup->attisdropped || att_tup->atthasmissing)
				{
					/* 发现已删除或缺少的列，因此放弃 */
					tlist = NIL;
					break;
				}

				var = makeVar(varno,
							  attrno,
							  att_tup->atttypid,
							  att_tup->atttypmod,
							  att_tup->attcollation,
							  0);

				tlist = lappend(tlist,
								makeTargetEntry((Expr *) var,
												attrno,
												NULL,
												false));
			}

			table_close(relation, NoLock);
			break;

		case RTE_SUBQUERY:
			subquery = rte->subquery;
			foreach(l, subquery->targetList)
			{
				TargetEntry *tle = (TargetEntry *) lfirst(l);

				/*
				 * 子查询的 resjunk 列可以在物理 tlist 中反映为 resjunk；无需放弃。
				 */
				var = makeVarFromTargetEntry(varno, tle);

				tlist = lappend(tlist,
								makeTargetEntry((Expr *) var,
												tle->resno,
												NULL,
												tle->resjunk));
			}
			break;

		case RTE_FUNCTION:
		case RTE_TABLEFUNC:
		case RTE_VALUES:
		case RTE_CTE:
		case RTE_NAMEDTUPLESTORE:
		case RTE_RESULT:
			/* 并非所有这些都可能有已删除列，但无论如何共享代码 */
			expandRTE(rte, varno, 0, VAR_RETURNING_DEFAULT, -1,
					  true /* 包含已删除列 */ , NULL, &colvars);
			foreach(l, colvars)
			{
				var = (Var *) lfirst(l);

				/*
				 * expandRTE 输出中的非 Var 表示已删除列；必须放弃。
				 */
				if (!IsA(var, Var))
				{
					tlist = NIL;
					break;
				}

				tlist = lappend(tlist,
								makeTargetEntry((Expr *) var,
												var->varattno,
												NULL,
												false));
			}
			break;

		default:
			/* 调用方错误 */
			elog(ERROR, "unsupported RTE kind %d in build_physical_tlist",
				 (int) rte->rtekind);
			break;
	}

	return tlist;
}

/*
 * build_index_tlist
 *
 * 构建一个代表指定索引各列的目标列表。每一列酌情由对应基关系列的 Var 或
 * 基关系 Var 上的表达式表示。
 *
 * 索引中绝不会有任何已删除列，因此与 build_physical_tlist 不同，无需失败
 * 情况。
 */
static List *
build_index_tlist(PlannerInfo *root, IndexOptInfo *index,
				  Relation heapRelation)
{
	List	   *tlist = NIL;
	Index		varno = index->rel->relid;
	ListCell   *indexpr_item;
	int			i;

	indexpr_item = list_head(index->indexprs);
	for (i = 0; i < index->ncolumns; i++)
	{
		int			indexkey = index->indexkeys[i];
		Expr	   *indexvar;

		if (indexkey != 0)
		{
			/* 简单列 */
			const FormData_pg_attribute *att_tup;

			if (indexkey < 0)
				att_tup = SystemAttributeDefinition(indexkey);
			else
				att_tup = TupleDescAttr(heapRelation->rd_att, indexkey - 1);

			indexvar = (Expr *) makeVar(varno,
										indexkey,
										att_tup->atttypid,
										att_tup->atttypmod,
										att_tup->attcollation,
										0);
		}
		else
		{
			/* 表达式列 */
			if (indexpr_item == NULL)
				elog(ERROR, "wrong number of index expressions");
			indexvar = (Expr *) lfirst(indexpr_item);
			indexpr_item = lnext(index->indexprs, indexpr_item);
		}

		tlist = lappend(tlist,
						makeTargetEntry(indexvar,
										i + 1,
										NULL,
										false));
	}
	if (indexpr_item != NULL)
		elog(ERROR, "wrong number of index expressions");

	return tlist;
}

/*
 * restriction_selectivity
 *
 * 返回指定约束操作符子句的选择率。此代码通过调用函数管理器，执行存储在
 * 操作符关系中的已注册过程。
 *
 * 其他参数的含义见 clause_selectivity()。
 */
Selectivity
restriction_selectivity(PlannerInfo *root,
						Oid operatorid,
						List *args,
						Oid inputcollid,
						int varRelid)
{
	RegProcedure oprrest = get_oprrest(operatorid);
	float8		result;

	/*
	 * 如果因任何原因缺少 oprrest 过程，则使用 0.5 作为选择率
	 */
	if (!oprrest)
		return (Selectivity) 0.5;

	result = DatumGetFloat8(OidFunctionCall4Coll(oprrest,
												 inputcollid,
												 PointerGetDatum(root),
												 ObjectIdGetDatum(operatorid),
												 PointerGetDatum(args),
												 Int32GetDatum(varRelid)));

	if (result < 0.0 || result > 1.0)
		elog(ERROR, "invalid restriction selectivity: %f", result);

	return (Selectivity) result;
}

/*
 * join_selectivity
 *
 * 返回指定连接操作符子句的选择率。此代码通过调用函数管理器，执行存储在
 * 操作符关系中的已注册过程。
 *
 * 其他参数的含义见 clause_selectivity()。
 */
Selectivity
join_selectivity(PlannerInfo *root,
				 Oid operatorid,
				 List *args,
				 Oid inputcollid,
				 JoinType jointype,
				 SpecialJoinInfo *sjinfo)
{
	RegProcedure oprjoin = get_oprjoin(operatorid);
	float8		result;

	/*
	 * 如果因任何原因缺少 oprjoin 过程，则使用 0.5 作为选择率
	 */
	if (!oprjoin)
		return (Selectivity) 0.5;

	result = DatumGetFloat8(OidFunctionCall5Coll(oprjoin,
												 inputcollid,
												 PointerGetDatum(root),
												 ObjectIdGetDatum(operatorid),
												 PointerGetDatum(args),
												 Int16GetDatum(jointype),
												 PointerGetDatum(sjinfo)));

	if (result < 0.0 || result > 1.0)
		elog(ERROR, "invalid join selectivity: %f", result);

	return (Selectivity) result;
}

/*
 * function_selectivity
 *
 * 尝试通过询问支持函数来估算指定布尔函数子句的选择率。如果该函数缺少支持
 * 函数，则返回 -1。
 *
 * 其他参数的含义见 clause_selectivity()。
 */
Selectivity
function_selectivity(PlannerInfo *root,
					 Oid funcid,
					 List *args,
					 Oid inputcollid,
					 bool is_join,
					 int varRelid,
					 JoinType jointype,
					 SpecialJoinInfo *sjinfo)
{
	RegProcedure prosupport = get_func_support(funcid);
	SupportRequestSelectivity req;
	SupportRequestSelectivity *sresult;

	if (!prosupport)
		return (Selectivity) -1;	/* 无支持函数 */

	req.type = T_SupportRequestSelectivity;
	req.root = root;
	req.funcid = funcid;
	req.args = args;
	req.inputcollid = inputcollid;
	req.is_join = is_join;
	req.varRelid = varRelid;
	req.jointype = jointype;
	req.sjinfo = sjinfo;
	req.selectivity = -1;		/* 用于捕获未能设置该值的情况 */

	sresult = (SupportRequestSelectivity *)
		DatumGetPointer(OidFunctionCall1(prosupport,
										 PointerGetDatum(&req)));

	if (sresult != &req)
		return (Selectivity) -1;	/* 函数未遵守请求 */

	if (req.selectivity < 0.0 || req.selectivity > 1.0)
		elog(ERROR, "invalid function selectivity: %f", req.selectivity);

	return (Selectivity) req.selectivity;
}

/*
 * add_function_cost
 *
 * 获取函数执行代价的估算值，并将其*累加*到 *cost 的内容中。由于 QualCost
 * 包含一次性代价和每元组代价，该估算值可能同时包含这两个分量。
 *
 * 必须始终提供 funcid。如果是作为特定解析树节点（FuncExpr、OpExpr、
 * WindowFunc 等）的实现被调用，则将该节点作为 "node" 传入，否则传入 NULL。
 *
 * 在某些用法中，root 也可能为 NULL。
 */
void
add_function_cost(PlannerInfo *root, Oid funcid, Node *node,
				  QualCost *cost)
{
	HeapTuple	proctup;
	Form_pg_proc procform;

	proctup = SearchSysCache1(PROCOID, ObjectIdGetDatum(funcid));
	if (!HeapTupleIsValid(proctup))
		elog(ERROR, "cache lookup failed for function %u", funcid);
	procform = (Form_pg_proc) GETSTRUCT(proctup);

	if (OidIsValid(procform->prosupport))
	{
		SupportRequestCost req;
		SupportRequestCost *sresult;

		req.type = T_SupportRequestCost;
		req.root = root;
		req.funcid = funcid;
		req.node = node;

		/* 初始化代价值字段，以便支持函数不必自行初始化 */
		req.startup = 0;
		req.per_tuple = 0;

		sresult = (SupportRequestCost *)
			DatumGetPointer(OidFunctionCall1(procform->prosupport,
											 PointerGetDatum(&req)));

		if (sresult == &req)
		{
			/* 成功，因此将支持函数的估算值累加到 *cost */
			cost->startup += req.startup;
			cost->per_tuple += req.per_tuple;
			ReleaseSysCache(proctup);
			return;
		}
	}

	/* 无支持函数，或支持函数失败，因此依赖 procost */
	cost->per_tuple += procform->procost * cpu_operator_cost;

	ReleaseSysCache(proctup);
}

/*
 * get_function_rows
 *
 * 获取集合返回函数返回行数的估算值。
 *
 * 必须始终提供 funcid。在当前用法中，始终会提供调用节点，且它要么是
 * FuncExpr，要么是 OpExpr。但即使它为 NULL 也不失败是个好主意。
 *
 * 在某些用法中，root 也可能为 NULL。
 *
 * 注意：这返回支持函数（如果有）未经筛选的结果。通常最好对结果应用
 * clamp_row_est()，但我们将其留给调用方完成。
 */
double
get_function_rows(PlannerInfo *root, Oid funcid, Node *node)
{
	HeapTuple	proctup;
	Form_pg_proc procform;
	double		result;

	proctup = SearchSysCache1(PROCOID, ObjectIdGetDatum(funcid));
	if (!HeapTupleIsValid(proctup))
		elog(ERROR, "cache lookup failed for function %u", funcid);
	procform = (Form_pg_proc) GETSTRUCT(proctup);

	Assert(procform->proretset);	/* 否则为调用方错误 */

	if (OidIsValid(procform->prosupport))
	{
		SupportRequestRows req;
		SupportRequestRows *sresult;

		req.type = T_SupportRequestRows;
		req.root = root;
		req.funcid = funcid;
		req.node = node;

		req.rows = 0;			/* 仅用于理智性检查 */

		sresult = (SupportRequestRows *)
			DatumGetPointer(OidFunctionCall1(procform->prosupport,
											 PointerGetDatum(&req)));

		if (sresult == &req)
		{
			/* Success */
			ReleaseSysCache(proctup);
			return req.rows;
		}
	}

	/* 无支持函数，或支持函数失败，因此依赖 prorows */
	result = procform->prorows;

	ReleaseSysCache(proctup);

	return result;
}

/*
 * has_unique_index
 *
 * 检测指定关系的指定属性上是否存在唯一索引，从而允许我们推断该属性的所有
 * （非空）值都是互不相同的。
 *
 * 此函数不检查索引的 indimmediate 属性，这意味着事务内可能暂时无法保持
 * 唯一性。在进行统计估算时这很合适，但在将其用于任何正确性证明时须加小心。
 */
bool
has_unique_index(RelOptInfo *rel, AttrNumber attno)
{
	ListCell   *ilist;

	foreach(ilist, rel->indexlist)
	{
		IndexOptInfo *index = (IndexOptInfo *) lfirst(ilist);

		/*
		 * 注意：忽略部分索引，因为它们不允许推断所有属性值都互不相同，*除非*它们
		 * 被标记为 predOK（这意味着已知查询满足索引谓词）。也不关注表达式索引。
		 * 此外，多列唯一索引不允许推断仅指定属性本身是唯一的。
		 */
		if (index->unique &&
			index->nkeycolumns == 1 &&
			index->indexkeys[0] == attno &&
			(index->indpred == NIL || index->predOK))
			return true;
	}
	return false;
}


/*
 * has_row_triggers
 *
 * 检测指定关系针对指定事件是否存在任何行级触发器。
 */
bool
has_row_triggers(PlannerInfo *root, Index rti, CmdType event)
{
	RangeTblEntry *rte = planner_rt_fetch(rti, root);
	Relation	relation;
	TriggerDesc *trigDesc;
	bool		result = false;

	/* 假设已持有足够的锁 */
	relation = table_open(rte->relid, NoLock);

	trigDesc = relation->trigdesc;
	switch (event)
	{
		case CMD_INSERT:
			if (trigDesc &&
				(trigDesc->trig_insert_after_row ||
				 trigDesc->trig_insert_before_row))
				result = true;
			break;
		case CMD_UPDATE:
			if (trigDesc &&
				(trigDesc->trig_update_after_row ||
				 trigDesc->trig_update_before_row))
				result = true;
			break;
		case CMD_DELETE:
			if (trigDesc &&
				(trigDesc->trig_delete_after_row ||
				 trigDesc->trig_delete_before_row))
				result = true;
			break;
			/* MERGE 没有单独的事件，只有 INSERT/UPDATE/DELETE */
		case CMD_MERGE:
			result = false;
			break;
		default:
			elog(ERROR, "unrecognized CmdType: %d", (int) event);
			break;
	}

	table_close(relation, NoLock);
	return result;
}

/*
 * has_transition_tables
 *
 * 检测指定关系针对指定事件是否存在任何过渡表。
 */
bool
has_transition_tables(PlannerInfo *root, Index rti, CmdType event)
{
	RangeTblEntry *rte = planner_rt_fetch(rti, root);
	Relation	relation;
	TriggerDesc *trigDesc;
	bool		result = false;

	Assert(rte->rtekind == RTE_RELATION);

	/* 目前外部表不能有过渡表 */
	if (rte->relkind == RELKIND_FOREIGN_TABLE)
		return result;

	/* 假设已持有足够的锁 */
	relation = table_open(rte->relid, NoLock);

	trigDesc = relation->trigdesc;
	switch (event)
	{
		case CMD_INSERT:
			if (trigDesc &&
				trigDesc->trig_insert_new_table)
				result = true;
			break;
		case CMD_UPDATE:
			if (trigDesc &&
				(trigDesc->trig_update_old_table ||
				 trigDesc->trig_update_new_table))
				result = true;
			break;
		case CMD_DELETE:
			if (trigDesc &&
				trigDesc->trig_delete_old_table)
				result = true;
			break;
			/* MERGE 没有单独的事件，只有 INSERT/UPDATE/DELETE */
		case CMD_MERGE:
			result = false;
			break;
		default:
			elog(ERROR, "unrecognized CmdType: %d", (int) event);
			break;
	}

	table_close(relation, NoLock);
	return result;
}

/*
 * has_stored_generated_columns
 *
 * 由 RTI 标识的表是否有任何 STORED GENERATED 列？
 */
bool
has_stored_generated_columns(PlannerInfo *root, Index rti)
{
	RangeTblEntry *rte = planner_rt_fetch(rti, root);
	Relation	relation;
	TupleDesc	tupdesc;
	bool		result = false;

	/* 假设已持有足够的锁 */
	relation = table_open(rte->relid, NoLock);

	tupdesc = RelationGetDescr(relation);
	result = tupdesc->constr && tupdesc->constr->has_generated_stored;

	table_close(relation, NoLock);

	return result;
}

/*
 * get_dependent_generated_columns
 *
 * 获取关系中依赖于 target_cols 所列任何列的任何 STORED GENERATED 列的列号。
 * 输入和结果 bitmapset 中的列号均偏移 FirstLowInvalidHeapAttributeNumber。
 */
Bitmapset *
get_dependent_generated_columns(PlannerInfo *root, Index rti,
								Bitmapset *target_cols)
{
	Bitmapset  *dependentCols = NULL;
	RangeTblEntry *rte = planner_rt_fetch(rti, root);
	Relation	relation;
	TupleDesc	tupdesc;
	TupleConstr *constr;

	/* 假设已持有足够的锁 */
	relation = table_open(rte->relid, NoLock);

	tupdesc = RelationGetDescr(relation);
	constr = tupdesc->constr;

	if (constr && constr->has_generated_stored)
	{
		for (int i = 0; i < constr->num_defval; i++)
		{
			AttrDefault *defval = &constr->defval[i];
			Node	   *expr;
			Bitmapset  *attrs_used = NULL;

			/* 如果不是生成列则跳过 */
			if (!TupleDescCompactAttr(tupdesc, defval->adnum - 1)->attgenerated)
				continue;

			/* 识别此生成列所依赖的列 */
			expr = stringToNode(defval->adbin);
			pull_varattnos(expr, 1, &attrs_used);

			if (bms_overlap(target_cols, attrs_used))
				dependentCols = bms_add_member(dependentCols,
											   defval->adnum - FirstLowInvalidHeapAttributeNumber);
		}
	}

	table_close(relation, NoLock);

	return dependentCols;
}

/*
 * set_relation_partition_info
 *
 * 为分区表设置分区方案及相关信息。
 */
static void
set_relation_partition_info(PlannerInfo *root, RelOptInfo *rel,
							Relation relation)
{
	PartitionDesc partdesc;

	/*
	 * 如果尚未创建，则创建 PartitionDirectory 基础设施。
	 */
	if (root->glob->partition_directory == NULL)
	{
		root->glob->partition_directory =
			CreatePartitionDirectory(CurrentMemoryContext, true);
	}

	partdesc = PartitionDirectoryLookup(root->glob->partition_directory,
										relation);
	rel->part_scheme = find_partition_scheme(root, relation);
	Assert(partdesc != NULL && rel->part_scheme != NULL);
	rel->boundinfo = partdesc->boundinfo;
	rel->nparts = partdesc->nparts;
	set_baserel_partition_key_exprs(relation, rel);
	set_baserel_partition_constraint(relation, rel);
}

/*
 * find_partition_scheme
 *
 * 为该 Relation 查找或创建一个 PartitionScheme。
 */
static PartitionScheme
find_partition_scheme(PlannerInfo *root, Relation relation)
{
	PartitionKey partkey = RelationGetPartitionKey(relation);
	ListCell   *lc;
	int			partnatts,
				i;
	PartitionScheme part_scheme;

	/* 分区表应具有分区键。 */
	Assert(partkey != NULL);

	partnatts = partkey->partnatts;

	/* 搜索匹配的分区方案，如果找到则返回。 */
	foreach(lc, root->part_schemes)
	{
		part_scheme = lfirst(lc);

		/* 匹配分区策略和键的数量。 */
		if (partkey->strategy != part_scheme->strategy ||
			partnatts != part_scheme->partnatts)
			continue;

		/* 匹配分区键类型属性。 */
		if (memcmp(partkey->partopfamily, part_scheme->partopfamily,
				   sizeof(Oid) * partnatts) != 0 ||
			memcmp(partkey->partopcintype, part_scheme->partopcintype,
				   sizeof(Oid) * partnatts) != 0 ||
			memcmp(partkey->partcollation, part_scheme->partcollation,
				   sizeof(Oid) * partnatts) != 0)
			continue;

		/*
		 * 当 partopcintype 匹配时，长度和 byval 信息应当匹配。
		 */
		Assert(memcmp(partkey->parttyplen, part_scheme->parttyplen,
					  sizeof(int16) * partnatts) == 0);
		Assert(memcmp(partkey->parttypbyval, part_scheme->parttypbyval,
					  sizeof(bool) * partnatts) == 0);

		/*
		 * 如果 partopfamily 和 partopcintype 匹配，则必须具有相同的分区比较函数。
		 * 注意，我们无法可靠地断言函数结构体本身相等，因为它们在不同的
		 * PartitionKey 之间可能不同，因此仅对函数 OID 进行 Assert。
		 */
#ifdef USE_ASSERT_CHECKING
		for (i = 0; i < partkey->partnatts; i++)
			Assert(partkey->partsupfunc[i].fn_oid ==
				   part_scheme->partsupfunc[i].fn_oid);
#endif

		/* 找到匹配的分区方案。 */
		return part_scheme;
	}

	/*
	 * 未找到匹配的分区方案。从 relcache 复制相关信息创建一个新方案。需要
	 * 复制数组内容，因为在关闭关系之后 relcache 条目可能不再有效。
	 */
	part_scheme = palloc0_object(PartitionSchemeData);
	part_scheme->strategy = partkey->strategy;
	part_scheme->partnatts = partkey->partnatts;

	part_scheme->partopfamily = palloc_array(Oid, partnatts);
	memcpy(part_scheme->partopfamily, partkey->partopfamily,
		   sizeof(Oid) * partnatts);

	part_scheme->partopcintype = palloc_array(Oid, partnatts);
	memcpy(part_scheme->partopcintype, partkey->partopcintype,
		   sizeof(Oid) * partnatts);

	part_scheme->partcollation = palloc_array(Oid, partnatts);
	memcpy(part_scheme->partcollation, partkey->partcollation,
		   sizeof(Oid) * partnatts);

	part_scheme->parttyplen = palloc_array(int16, partnatts);
	memcpy(part_scheme->parttyplen, partkey->parttyplen,
		   sizeof(int16) * partnatts);

	part_scheme->parttypbyval = palloc_array(bool, partnatts);
	memcpy(part_scheme->parttypbyval, partkey->parttypbyval,
		   sizeof(bool) * partnatts);

	part_scheme->partsupfunc = palloc_array(FmgrInfo, partnatts);
	for (i = 0; i < partnatts; i++)
		fmgr_info_copy(&part_scheme->partsupfunc[i], &partkey->partsupfunc[i],
					   CurrentMemoryContext);

	/* 将分区方案添加到 PlannerInfo。 */
	root->part_schemes = lappend(root->part_schemes, part_scheme);

	return part_scheme;
}

/*
 * set_baserel_partition_key_exprs
 *
 * 为给定基关系构建分区键表达式并填充 rel->partexprs。
 */
static void
set_baserel_partition_key_exprs(Relation relation,
								RelOptInfo *rel)
{
	PartitionKey partkey = RelationGetPartitionKey(relation);
	int			partnatts;
	int			cnt;
	List	  **partexprs;
	ListCell   *lc;
	Index		varno = rel->relid;

	Assert(IS_SIMPLE_REL(rel) && rel->relid > 0);

	/* 分区表应具有分区键。 */
	Assert(partkey != NULL);

	partnatts = partkey->partnatts;
	partexprs = palloc_array(List *, partnatts);
	lc = list_head(partkey->partexprs);

	for (cnt = 0; cnt < partnatts; cnt++)
	{
		Expr	   *partexpr;
		AttrNumber	attno = partkey->partattrs[cnt];

		if (attno != InvalidAttrNumber)
		{
			/* 单列分区键存储为 Var 节点。 */
			Assert(attno > 0);

			partexpr = (Expr *) makeVar(varno, attno,
										partkey->parttypid[cnt],
										partkey->parttypmod[cnt],
										partkey->parttypcoll[cnt], 0);
		}
		else
		{
			if (lc == NULL)
				elog(ERROR, "wrong number of partition key expressions");

			/* 用给定的 varno 重新标记表达式。 */
			partexpr = (Expr *) copyObject(lfirst(lc));
			ChangeVarNodes((Node *) partexpr, 1, varno, 0);
			lc = lnext(partkey->partexprs, lc);
		}

		/* 基关系的每个键只有一个表达式。 */
		partexprs[cnt] = list_make1(partexpr);
	}

	rel->partexprs = partexprs;

	/*
	 * 基关系没有可空分区键表达式，因为不涉及外连接。我们仍分配一个空表达式
	 * 列表数组，以保持分区键表达式处理代码简洁。见
	 * build_joinrel_partition_info() 和 match_expr_to_partition_keys()。
	 */
	rel->nullable_partexprs = palloc0_array(List *, partnatts);
}

/*
 * set_baserel_partition_constraint
 *
 * 为给定基关系构建分区约束并将其设置到给定 RelOptInfo 中。所有 Var 节点
 * 都用给定关系的 relid 重新标记。
 */
static void
set_baserel_partition_constraint(Relation relation, RelOptInfo *rel)
{
	List	   *partconstr;

	if (rel->partition_qual)	/* 已完成 */
		return;

	/*
	 * 类似于 CHECK 约束，对分区 qual 运行常量化简。不过跳过
	 * canonicalize_qual，因为分区 qual 应当已经是规范形式；而且由于 qual
	 * 处于隐式 AND 格式，我们不得不将其显式转换为显式 AND 格式再转换回来。
	 */
	partconstr = RelationGetPartitionQual(relation);
	if (partconstr)
	{
		partconstr = (List *) expression_planner((Expr *) partconstr);
		if (rel->relid != 1)
			ChangeVarNodes((Node *) partconstr, 1, rel->relid, 0);
		rel->partition_qual = partconstr;
	}
}
