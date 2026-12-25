/*-------------------------------------------------------------------------
 *
 * initsplan.c
 * 	  目标列表、GROUP BY、限定条件与连接信息的初始化例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/plan/initsplan.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/nbtree.h"
#include "access/sysattr.h"
#include "catalog/pg_constraint.h"
#include "catalog/pg_type.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/clauses.h"
#include "optimizer/cost.h"
#include "optimizer/inherit.h"
#include "optimizer/joininfo.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/placeholder.h"
#include "optimizer/planmain.h"
#include "optimizer/restrictinfo.h"
#include "parser/analyze.h"
#include "rewrite/rewriteManip.h"
#include "utils/lsyscache.h"
#include "utils/rel.h"
#include "utils/typcache.h"

/* 这些参数由 GUC 设置 */
int			from_collapse_limit;
int			join_collapse_limit;


/*
 * deconstruct_jointree 需要多趟遍历连接树，因为我们必须在开始分发
 * 限定条件之前先完成 JoinDomain 的计算。既然如此，诸如相关 qualscope
 * 之类的其他信息也不妨在第一趟中一并计算出来。
 *
 * deconstruct_recurse 递归检查连接树，并（按深度优先遍历顺序）构建
 * JoinTreeItem 结构体 List，随后由 deconstruct_distribute 迭代处理。
 * 如果存在外连接，非退化的外连接子句将在第三趟 deconstruct_distribute_oj_quals
 * 中处理。
 *
 * JoinTreeItem 结构体本身可以在 deconstruct_jointree 结束时释放，但不得
 * 修改或释放其子结构，因为 relid 集合也可能被 RestrictInfo 和
 * SpecialJoinInfo 节点所指向。
 */
typedef struct JoinTreeItem
{
	/* deconstruct_recurse 期间填充的字段： */
	Node	   *jtnode;			/* 待检查的连接树节点 */
	JoinDomain *jdomain;		/* 其 ON/WHERE 子句所属的连接域 */
	struct JoinTreeItem *jti_parent;	/* 该节点父节点的 JoinTreeItem，
 * 若为顶层节点则为 NULL */
	Relids		qualscope;		/* 语法上包含在该连接树节点中的
 * 基本关系+外连接 Relids */
	Relids		inner_join_rels;	/* 语法上包含在该连接树节点或其下方
 * 内连接中的基本关系+外连接 Relids */
	Relids		left_rels;		/* 若为连接节点，则为左侧的 Relids */
	Relids		right_rels;		/* 若为连接节点，则为右侧的 Relids */
	Relids		nonnullable_rels;	/* 若为外连接，则为不可空侧的
 * Relids */
	/* deconstruct_distribute 期间填充的字段： */
	SpecialJoinInfo *sjinfo;	/* 若为外连接，则为其 SpecialJoinInfo */
	List	   *oj_joinclauses; /* 尚未分发的外连接限定条件 */
	List	   *lateral_clauses;	/* 因横向引用而从子节点
 * 推迟处理的限定条件 */
} JoinTreeItem;

/*
 * 单个 GROUP BY 项的兼容性信息，预先计算供
 * remove_useless_groupby_columns() 在将唯一索引列与
 * GROUP BY 项匹配时使用。
 */
typedef struct GroupByColInfo
{
	AttrNumber	attno;			/* var->varattno（列属性号） */
	List	   *eq_opfamilies;	/* sgc->eqop 的归并连接操作符族 */
	Oid			coll;			/* var->varcollid（排序规则 OID） */
} GroupByColInfo;


static bool is_partial_agg_memory_risky(PlannerInfo *root);
static void create_agg_clause_infos(PlannerInfo *root);
static void create_grouping_expr_infos(PlannerInfo *root);
static EquivalenceClass *get_eclass_for_sortgroupclause(PlannerInfo *root,
														SortGroupClause *sgc,
														Expr *expr);
static void extract_lateral_references(PlannerInfo *root, RelOptInfo *brel,
									   Index rtindex);
static List *deconstruct_recurse(PlannerInfo *root, Node *jtnode,
								 JoinDomain *parent_domain,
								 JoinTreeItem *parent_jtitem,
								 List **item_list);
static void deconstruct_distribute(PlannerInfo *root, JoinTreeItem *jtitem);
static void process_security_barrier_quals(PlannerInfo *root,
										   int rti, JoinTreeItem *jtitem);
static void mark_rels_nulled_by_join(PlannerInfo *root, Index ojrelid,
									 Relids lower_rels);
static SpecialJoinInfo *make_outerjoininfo(PlannerInfo *root,
										   Relids left_rels, Relids right_rels,
										   Relids inner_join_rels,
										   JoinType jointype, Index ojrelid,
										   List *clause);
static void compute_semijoin_info(PlannerInfo *root, SpecialJoinInfo *sjinfo,
								  List *clause);
static void deconstruct_distribute_oj_quals(PlannerInfo *root,
											List *jtitems,
											JoinTreeItem *jtitem);
static void distribute_quals_to_rels(PlannerInfo *root, List *clauses,
									 JoinTreeItem *jtitem,
									 SpecialJoinInfo *sjinfo,
									 Index security_level,
									 Relids qualscope,
									 Relids ojscope,
									 Relids outerjoin_nonnullable,
									 Relids incompatible_relids,
									 bool allow_equivalence,
									 bool has_clone,
									 bool is_clone,
									 List **postponed_oj_qual_list);
static void distribute_qual_to_rels(PlannerInfo *root, Node *clause,
									JoinTreeItem *jtitem,
									SpecialJoinInfo *sjinfo,
									Index security_level,
									Relids qualscope,
									Relids ojscope,
									Relids outerjoin_nonnullable,
									Relids incompatible_relids,
									bool allow_equivalence,
									bool has_clone,
									bool is_clone,
									List **postponed_oj_qual_list);
static Relids get_join_domain_min_rels(PlannerInfo *root, Relids domain_relids);
static void check_mergejoinable(RestrictInfo *restrictinfo);
static void check_hashjoinable(RestrictInfo *restrictinfo);
static void check_memoizable(RestrictInfo *restrictinfo);


/*****************************************************************************
 *
 * 	 连接树
 *****************************************************************************/

/*
 * add_base_rels_to_query
 *
 * 	  扫描查询的连接树，为连接树中出现的所有基本关系
 * 	  （例如表、子查询和函数 RTE）创建基本关系的 RelOptInfo。
 *
 * 初始调用必须将 root->parse->jointree 作为 jtnode 的值传入。
 * 在函数内部会递归遍历连接树。
 *
 * 该过程结束时，查询中用到的每一个非连接 RTE 都应有一个对应的
 * 基本关系 RelOptInfo。其中某些基本关系可能是 appendrel 的父关系，
 * 它们需要为其成员关系额外创建 "otherrel" 的 RelOptInfo，但那些
 * 会在稍后添加。
 */
void
add_base_rels_to_query(PlannerInfo *root, Node *jtnode)
{
	if (jtnode == NULL)
		return;
	if (IsA(jtnode, RangeTblRef))
	{
		int			varno = ((RangeTblRef *) jtnode)->rtindex;

		(void) build_simple_rel(root, varno, NULL);
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		foreach(l, f->fromlist)
			add_base_rels_to_query(root, lfirst(l));
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		add_base_rels_to_query(root, j->larg);
		add_base_rels_to_query(root, j->rarg);
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
}

/*
 * add_other_rels_to_query
 * 	  为 appendrel 基本关系的子关系创建 "otherrel" 类型的 RelOptInfo
 *
 * 该过程结束时，所有将被查询扫描的关系都应拥有对应的 RelOptInfo。
 */
void
add_other_rels_to_query(PlannerInfo *root)
{
	int			rti;

	for (rti = 1; rti < root->simple_rel_array_size; rti++)
	{
		RelOptInfo *rel = root->simple_rel_array[rti];
		RangeTblEntry *rte = root->simple_rte_array[rti];

		/* 可能存在对应于非基本关系 RTE 的空槽 */
		if (rel == NULL)
			continue;

		/* 忽略已添加的任意 "otherrel"。 */
		if (rel->reloptkind != RELOPT_BASEREL)
			continue;

		/* 如果标记为可继承，则查找子关系。 */
		if (rte->inh)
			expand_inherited_rtentry(root, rel, rte, rti);
	}
}


/*****************************************************************************
 *
 * 	 目标列表
 *****************************************************************************/

/*
 * build_base_rel_tlists
 * 	  为查询最终目标列表（以及 HAVING 子句，如果有的话）中所需的每个 Var，
 * 	  向相应的基关系添加目标列表项。
 *
 * 我们将这些 Var 标记为 "relation 0" 所需，以确保它们会一路
 * 向上传播到所有连接计划步骤。
 */
void
build_base_rel_tlists(PlannerInfo *root, List *final_tlist)
{
	List	   *tlist_vars = pull_var_clause((Node *) final_tlist,
											 PVC_RECURSE_AGGREGATES |
											 PVC_RECURSE_WINDOWFUNCS |
											 PVC_INCLUDE_PLACEHOLDERS);

	if (tlist_vars != NIL)
	{
		add_vars_to_targetlist(root, tlist_vars, bms_make_singleton(0));
		list_free(tlist_vars);
	}

	/*
	 * 如果存在 HAVING 子句，我们也会需要它使用的 Var。注意
	 * HAVING 可以包含 Aggref，但不能包含 WindowFunc。
	 */
	if (root->parse->havingQual)
	{
		List	   *having_vars = pull_var_clause(root->parse->havingQual,
												  PVC_RECURSE_AGGREGATES |
												  PVC_INCLUDE_PLACEHOLDERS);

		if (having_vars != NIL)
		{
			add_vars_to_targetlist(root, having_vars,
								   bms_make_singleton(0));
			list_free(having_vars);
		}
	}
}

/*
 * add_vars_to_targetlist
 * 	  对于列表中出现的每个变量，如果所属关系的目标列表中尚未存在，
 * 	  则将其添加进去，并标记该变量在指定连接中需要用到（如果
 * 	  where_needed 包含 "relation 0"，则表示最终输出需要用到）。
 *
 * 	  该列表也可能包含 PlaceHolderVar。这些节点不一定只有单一的
 * 	  所属关系；我们将它们的 attr_needed 信息保存在
 * 	  root->placeholder_list 中。查找或创建关联的 PlaceHolderInfo
 * 	  项，并更新其 ph_needed。
 */
void
add_vars_to_targetlist(PlannerInfo *root, List *vars,
					   Relids where_needed)
{
	ListCell   *temp;

	Assert(!bms_is_empty(where_needed));

	foreach(temp, vars)
	{
		Node	   *node = (Node *) lfirst(temp);

		if (IsA(node, Var))
		{
			Var		   *var = (Var *) node;
			RelOptInfo *rel = find_base_rel(root, var->varno);
			int			attno = var->varattno;

			if (bms_is_subset(where_needed, rel->relids))
				continue;
			Assert(attno >= rel->min_attr && attno <= rel->max_attr);
			attno -= rel->min_attr;
			if (rel->attr_needed[attno] == NULL)
			{
				/*
				 * 变量尚未被请求，因此将其添加到关系的目标列表中。
				 *
				 * 在该关系的扫描层级可用的值尚未被任何外连接置为 NULL，
				 * 因此去除其 varnullingrels。
				 * （我们在沿着连接树向上回溯时会重新加上它们。）
				 */
				var = copyObject(var);
				var->varnullingrels = NULL;
				rel->reltarget->exprs = lappend(rel->reltarget->exprs, var);
				/* reltarget 的代价和宽度将在稍后计算 */
			}
			rel->attr_needed[attno] = bms_add_members(rel->attr_needed[attno],
													  where_needed);
		}
		else if (IsA(node, PlaceHolderVar))
		{
			PlaceHolderVar *phv = (PlaceHolderVar *) node;
			PlaceHolderInfo *phinfo = find_placeholder_info(root, phv);

			phinfo->ph_needed = bms_add_members(phinfo->ph_needed,
												where_needed);
		}
		else
			elog(ERROR, "unrecognized node type: %d", (int) nodeTag(node));
	}
}

/*****************************************************************************
 *
 * 	  GROUP BY
 *****************************************************************************/

/*
 * remove_useless_groupby_columns
 * 		移除 GROUP BY 子句中因函数依赖于其他 GROUP BY 列而冗余的列。
 *
 * 由于某些其他 DBMS 不允许引用未分组的列，经常会看到 GROUP BY 中
 * 列出了所有列，尽管实际上只需列出主键列或唯一约束列就足够了。
 * 删除这些多余的列可以避免不必要的排序或哈希工作，因此值得这样做。
 *
 * relcache 失效机制会确保当底层的支撑索引被删除或某列的 NOT NULL
 * 属性被移除时，已缓存的计划随之失效。
 */
void
remove_useless_groupby_columns(PlannerInfo *root)
{
	Query	   *parse = root->parse;
	Bitmapset **groupbyattnos;
	List	  **groupbycols;
	Bitmapset **surplusvars;
	bool		tryremove = false;
	ListCell   *lc;
	int			relid;

	/* 如果 GROUP BY 项少于两项，就没有可精简的空间 */
	if (list_length(root->processed_groupClause) < 2)
		return;

	/* 如果查询包含分组集，不要改动 GROUP BY 子句 */
	if (parse->groupingSets)
		return;

	/*
	 * 扫描 GROUP BY 子句，找出属于简单 Var 的 GROUP BY 项。
	 * 用属于 GROUP BY 项的 RTE k 列 attno 位图集合填充 groupbyattnos[k]，
	 * 并用平行的 GroupByColInfo 记录列表填充 groupbycols[k]。我们需要后者，
	 * 以便在将该关系的 GROUP BY 项与唯一索引核对时，能够验证索引的相等性定义
	 * 与每个索引列的至少一个 GROUP BY 项相一致。
	 */
	groupbyattnos = palloc0_array(Bitmapset *, list_length(parse->rtable) + 1);
	groupbycols = palloc0_array(List *, list_length(parse->rtable) + 1);
	foreach(lc, root->processed_groupClause)
	{
		SortGroupClause *sgc = lfirst_node(SortGroupClause, lc);
		TargetEntry *tle = get_sortgroupclause_tle(sgc, parse->targetList);
		Var		   *var = (Var *) tle->expr;
		GroupByColInfo *info;

		/*
		 * 忽略非 Var 节点以及来自其他查询层级的 Var。
		 *
		 * XXX 原则上，如果包含 Var 的稳定表达式中所有 Var 都函数依赖于其他
		 * GROUP BY 项，这些表达式也可以移除。但尚不确定此类情况是否常见到
		 * 值得为此费心。
		 */
		if (!IsA(var, Var) ||
			var->varlevelsup > 0)
			continue;

		/* 好的，记录我们有这个 Var */
		relid = var->varno;
		Assert(relid <= list_length(parse->rtable));

		/*
		 * 如果这不是该关系的第一列，那么现在就有了多列。
		 * 这意味着其中可能存在可以移除的列。
		 */
		tryremove |= !bms_is_empty(groupbyattnos[relid]);
		groupbyattnos[relid] = bms_add_member(groupbyattnos[relid],
											  var->varattno - FirstLowInvalidHeapAttributeNumber);

		info = palloc(sizeof(GroupByColInfo));
		info->attno = var->varattno;
		info->eq_opfamilies = get_mergejoin_opfamilies(sgc->eqop);
		info->coll = var->varcollid;
		groupbycols[relid] = lappend(groupbycols[relid], info);
	}

	/*
	 * 没有 Var，或者在 GROUP BY 中没有任何关系包含多个 Var？
	 * 如果是这样，就没有任何列可移除，不要再浪费精力尝试。
	 */
	if (!tryremove)
		return;

	/*
	 * 逐一考察每个关系，看是否能从 GROUP BY 中移除其部分 Var。
	 * 为简洁和速度起见，我们在单独一趟中执行实际移除。这里只需用
	 * RTE k 中可移除的 GROUP BY 项的列 attno 位图集合填充 surplusvars[k]。
	 */
	surplusvars = NULL;			/* 除非必要，否则不分配数组 */
	relid = 0;
	foreach(lc, parse->rtable)
	{
		RangeTblEntry *rte = lfirst_node(RangeTblEntry, lc);
		RelOptInfo *rel;
		Bitmapset  *relattnos;
		Bitmapset  *best_keycolumns = NULL;
		int32		best_nkeycolumns = PG_INT32_MAX;

		relid++;

		/* 只有普通关系才可能具有主键约束 */
		if (rte->rtekind != RTE_RELATION)
			continue;

		/*
		 * 我们必须跳过继承父表，因为部分子关系可能会导致重复行。
		 * 不过分区表不会出现这种情况。
		 */
		if (rte->inh && rte->relkind != RELKIND_PARTITIONED_TABLE)
			continue;

		/* 除非该关系在 GROUP BY 中包含多个 Var，否则无事可做 */
		relattnos = groupbyattnos[relid];
		if (bms_membership(relattnos) != BMS_MULTIPLE)
			continue;

		rel = root->simple_rel_array[relid];

		/*
		 * 现在检查该关系的每个索引，看是否有任何索引的列集合是
		 * 该关系分组列集合的真子集。
		 */
		foreach_node(IndexOptInfo, index, rel->indexlist)
		{
			Bitmapset  *ind_attnos;
			bool		index_check_ok;

			/*
			 * 跳过任何非唯一索引和可延迟索引。部分索引（谓词索引）
			 * 尚未检查，因此也必须跳过，因为稍后执行的 predOK 检查可能会失败。
			 */
			if (!index->unique || !index->immediate || index->indpred != NIL)
				continue;

			/* 为简单起见，我们目前不支持表达式索引 */
			if (index->indexprs != NIL)
				continue;

			ind_attnos = NULL;
			index_check_ok = true;
			for (int i = 0; i < index->nkeycolumns; i++)
			{
				AttrNumber	indkey_attno = index->indexkeys[i];
				Oid			indkey_opfamily = index->opfamily[i];
				Oid			indkey_coll = index->indexcollations[i];
				ListCell   *lc2;

				/*
				 * 我们必须要求所有索引列都定义为 NOT NULL，否则可能存在
				 * 重复的 NULL 值。不过，当索引定义为 NULLS NOT DISTINCT 时，
				 * 可以放宽这项检查，因为最多只可能存在 1 个 NULL 行，因此
				 * 尽管存在 NULL，对唯一列的函数依赖仍然成立。
				 */
				if (!index->nullsnotdistinct &&
					!bms_is_member(indkey_attno, rel->notnullattnums))
				{
					index_check_ok = false;
					break;
				}

				/*
				 * 索引仅在其自身的操作符族和排序规则下证明唯一性。
				 * 因此要求该列上的某个 GROUP BY 项使用兼容的 eqop 和排序规则，
				 * 这与 relation_has_unique_index_for() 应用于连接子句的检查相同。
				 */
				foreach(lc2, groupbycols[relid])
				{
					GroupByColInfo *info = (GroupByColInfo *) lfirst(lc2);

					if (info->attno != indkey_attno)
						continue;
					if (list_member_oid(info->eq_opfamilies, indkey_opfamily) &&
						collations_agree_on_equality(indkey_coll, info->coll))
						break;
				}
				if (lc2 == NULL)
				{
					index_check_ok = false;
					break;
				}

				ind_attnos =
					bms_add_member(ind_attnos,
								   indkey_attno -
								   FirstLowInvalidHeapAttributeNumber);
			}

			if (!index_check_ok)
				continue;

			/*
			 * 跳过索引列不是 GROUP BY 列真子集的任何索引。
			 */
			if (bms_subset_compare(ind_attnos, relattnos) != BMS_SUBSET1)
				continue;

			/*
			 * 记录列数最少的索引的属性号。这样可以从 GROUP BY 子句中
			 * 移除数量最多的列。将来我们或许可以考虑使用总宽度最窄的列集合，
			 * 并参考 pg_statistic.stawidth，因为使用一个包含两个 INT4 列的索引，
			 * 可能比包含一个长 varlena 列的索引更好。
			 */
			if (index->nkeycolumns < best_nkeycolumns)
			{
				best_keycolumns = ind_attnos;
				best_nkeycolumns = index->nkeycolumns;
			}
		}

		/* 我们是否找到了合适的索引？ */
		if (!bms_is_empty(best_keycolumns))
		{
			/*
			 * 为了方便地记住是否找到了可做的事情，直到确实找到可移除列时，
			 * 我们才分配 surplusvars[] 数组。
			 */
			if (surplusvars == NULL)
				surplusvars = palloc0_array(Bitmapset *, list_length(parse->rtable) + 1);

			/* 记住可移除列的 attno */
			surplusvars[relid] = bms_difference(relattnos, best_keycolumns);
		}
	}

	/*
	 * 如果找到了任何多余的 Var，则构建一个不含它们的新 GROUP BY 子句。
	 * （注意：这可能会使一些 TLE 保留未被引用的 ressortgroupref 标记，
	 * 但这并无害处。）
	 */
	if (surplusvars != NULL)
	{
		List	   *new_groupby = NIL;

		foreach(lc, root->processed_groupClause)
		{
			SortGroupClause *sgc = lfirst_node(SortGroupClause, lc);
			TargetEntry *tle = get_sortgroupclause_tle(sgc, parse->targetList);
			Var		   *var = (Var *) tle->expr;

			/*
			 * 新列表必须包含非 Var 节点、外层 Var，以及任何未标记为
			 * 多余的项。
			 */
			if (!IsA(var, Var) ||
				var->varlevelsup > 0 ||
				!bms_is_member(var->varattno - FirstLowInvalidHeapAttributeNumber,
							   surplusvars[var->varno]))
				new_groupby = lappend(new_groupby, sgc);
		}

		root->processed_groupClause = new_groupby;
	}
}

/*
 * setup_eager_aggregation
 * 	  检查是否适用预先聚合（eager aggregation），若适用则收集查询中
 * 	  合适的聚合表达式和分组表达式。
 */
void
setup_eager_aggregation(PlannerInfo *root)
{
	/*
	 * 如果用户禁用了预先聚合，则不要应用它。
	 */
	if (!enable_eager_aggregate)
		return;

	/*
	 * 如果没有可用的 GROUP BY 子句，则不要应用预先聚合。
	 */
	if (!root->processed_groupClause)
		return;

	/*
	 * 目前我们不尝试支持分组集。
	 */
	if (root->parse->groupingSets)
		return;

	/*
	 * 目前我们不尝试支持 DISTINCT 或 ORDER BY 聚合。
	 */
	if (root->numOrderedAggs > 0)
		return;

	/*
	 * 如果存在任何不支持部分模式的聚合，或者任何不可序列化的
	 * 部分聚合，则不要应用预先聚合。
	 */
	if (root->hasNonPartialAggs || root->hasNonSerialAggs)
		return;

	/*
	 * 如果目标列表中存在集合返回函数，我们不尝试应用预先聚合。
	 */
	if (root->parse->hasTargetSRFs)
		return;

	/*
	 * 只有当查询中存在多个基本关系时，预先聚合才有意义。
	 */
	if (bms_membership(root->all_baserels) != BMS_MULTIPLE)
		return;

	/*
	 * 如果任何聚合在部分聚合期间存在内存使用过大的风险，
	 * 则不要应用预先聚合。
	 */
	if (is_partial_agg_memory_risky(root))
		return;

	/*
	 * 收集目标列表和 havingQual 中出现的聚合表达式与普通 Var。
	 */
	create_agg_clause_infos(root);

	/*
	 * 如果没有合适的聚合表达式，就无法应用预先聚合。
	 */
	if (root->agg_clause_list == NIL)
		return;

	/*
	 * 收集分组子句中出现的分组表达式。
	 */
	create_grouping_expr_infos(root);
}

/*
 * is_partial_agg_memory_risky
 * 	  检查是否有任何聚合在部分聚合期间存在内存使用过大的风险。
 *
 * 我们检查是否有任何聚合具有负的 aggtransspace 值，这表示其状态转移
 * 数据大小可能无界增长。在这种情况下应用预先聚合会面临高内存使用风险，
 * 因为部分聚合结果可能会存储在连接哈希表或物化节点中。
 */
static bool
is_partial_agg_memory_risky(PlannerInfo *root)
{
	ListCell   *lc;

	foreach(lc, root->aggtransinfos)
	{
		AggTransInfo *transinfo = lfirst_node(AggTransInfo, lc);

		if (transinfo->aggtransspace < 0)
			return true;
	}

	return false;
}

/*
 * create_agg_clause_infos
 * 	  在目标列表和 havingQual 中搜索 Aggref 和普通 Var，
 * 	  并为每个 Aggref 节点创建一个 AggClauseInfo。
 */
static void
create_agg_clause_infos(PlannerInfo *root)
{
	List	   *tlist_exprs;
	List	   *agg_clause_list = NIL;
	List	   *tlist_vars = NIL;
	Relids		aggregate_relids = NULL;
	bool		eager_agg_applicable = true;
	ListCell   *lc;

	Assert(root->agg_clause_list == NIL);
	Assert(root->tlist_vars == NIL);

	tlist_exprs = pull_var_clause((Node *) root->processed_tlist,
								  PVC_INCLUDE_AGGREGATES |
								  PVC_RECURSE_WINDOWFUNCS |
								  PVC_RECURSE_PLACEHOLDERS);

	/*
	 * HAVING 子句中的聚合需要按与目标列表中聚合相同的方式处理。
	 * 注意 HAVING 可以包含 Aggref，但不能包含 WindowFunc。
	 */
	if (root->parse->havingQual != NULL)
	{
		List	   *having_exprs;

		having_exprs = pull_var_clause((Node *) root->parse->havingQual,
									   PVC_INCLUDE_AGGREGATES |
									   PVC_RECURSE_PLACEHOLDERS);
		if (having_exprs != NIL)
		{
			tlist_exprs = list_concat(tlist_exprs, having_exprs);
			list_free(having_exprs);
		}
	}

	foreach(lc, tlist_exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);
		Aggref	   *aggref;
		Relids		agg_eval_at;
		AggClauseInfo *ac_info;

		/* 目前我们不尝试支持 GROUPING() 表达式 */
		if (IsA(expr, GroupingFunc))
		{
			eager_agg_applicable = false;
			break;
		}

		/* 收集普通 Var 以供后续引用 */
		if (IsA(expr, Var))
		{
			tlist_vars = list_append_unique(tlist_vars, expr);
			continue;
		}

		aggref = castNode(Aggref, expr);

		Assert(aggref->aggorder == NIL);
		Assert(aggref->aggdistinct == NIL);

		/*
		 * 我们不能下推包含易变函数的聚合。
		 * 这样做会改变该函数的求值次数。
		 */
		if (contain_volatile_functions((Node *) aggref))
		{
			eager_agg_applicable = false;
			break;
		}

		/*
		 * 如果存在任何 securityQual，且存在非防泄漏（non-leakproof）聚合函数，
		 * 则不要尝试应用预先聚合。
		 * 这过于严格，但目前先这样……
		 */
		if (root->qual_security_level > 0 &&
			!get_func_leakproof(aggref->aggfnoid))
		{
			eager_agg_applicable = false;
			break;
		}

		agg_eval_at = pull_varnos(root, (Node *) aggref);

		/*
		 * 如果查询中的所有基本关系都被聚合函数引用，
		 * 则预先聚合不适用。
		 */
		aggregate_relids = bms_add_members(aggregate_relids, agg_eval_at);
		if (bms_is_subset(root->all_baserels, aggregate_relids))
		{
			eager_agg_applicable = false;
			break;
		}

		/* 好的，创建 AggClauseInfo 节点 */
		ac_info = makeNode(AggClauseInfo);
		ac_info->aggref = aggref;
		ac_info->agg_eval_at = agg_eval_at;

		/* ... 并将其添加到列表中 */
		agg_clause_list = list_append_unique(agg_clause_list, ac_info);
	}

	list_free(tlist_exprs);

	if (eager_agg_applicable)
	{
		root->agg_clause_list = agg_clause_list;
		root->tlist_vars = tlist_vars;
	}
	else
	{
		list_free_deep(agg_clause_list);
		list_free(tlist_vars);
	}
}

/*
 * create_grouping_expr_infos
 * 	  为每个可用作分组键的表达式创建一个 GroupingExprInfo。
 *
 * 如果任何分组表达式不合适，我们直接返回，并保持
 * root->group_expr_list 为 NIL。
 */
static void
create_grouping_expr_infos(PlannerInfo *root)
{
	List	   *exprs = NIL;
	List	   *sortgrouprefs = NIL;
	List	   *ecs = NIL;
	ListCell   *lc,
			   *lc1,
			   *lc2,
			   *lc3;

	Assert(root->group_expr_list == NIL);

	foreach(lc, root->processed_groupClause)
	{
		SortGroupClause *sgc = lfirst_node(SortGroupClause, lc);
		TargetEntry *tle = get_sortgroupclause_tle(sgc, root->processed_tlist);
		TypeCacheEntry *tce;
		Oid			equalimageproc;

		Assert(tle->ressortgroupref > 0);

		/*
		 * 目前我们仅支持将普通 Var 作为分组表达式。
		 */
		if (!IsA(tle->expr, Var))
			return;

		/*
		 * 仅当每个分组键的相等性蕴含字节镜像相等性时，才可能执行预先聚合。
		 * 否则，将具有不同字节镜像的键放入同一分组中，可能会导致丢失
		 * 计算上层限定条件子句可能所需的信息。
		 *
		 * 例如，不支持 NUMERIC 数据类型，因为相等操作符认为相等的值
		 * （如 0 和 0.0）可能具有不同的标度。
		 */
		tce = lookup_type_cache(exprType((Node *) tle->expr),
								TYPECACHE_BTREE_OPFAMILY);
		if (!OidIsValid(tce->btree_opf) ||
			!OidIsValid(tce->btree_opintype))
			return;

		equalimageproc = get_opfamily_proc(tce->btree_opf,
										   tce->btree_opintype,
										   tce->btree_opintype,
										   BTEQUALIMAGE_PROC);

		/*
		 * 如果不存在 BTEQUALIMAGE_PROC，则假定预先聚合不安全。
		 * 否则，我们调用该过程进行检查。我们必须注意传入表达式的
		 * 实际排序规则，而不是数据类型的默认排序规则，以确保正确处理
		 * 非确定性排序规则。
		 */
		if (!OidIsValid(equalimageproc) ||
			!DatumGetBool(OidFunctionCall1Coll(equalimageproc,
											   exprCollation((Node *) tle->expr),
											   ObjectIdGetDatum(tce->btree_opintype))))
			return;

		exprs = lappend(exprs, tle->expr);
		sortgrouprefs = lappend_int(sortgrouprefs, tle->ressortgroupref);
		ecs = lappend(ecs, get_eclass_for_sortgroupclause(root, sgc, tle->expr));
	}

	/*
	 * 为每个表达式构建一个 GroupingExprInfo。
	 */
	forthree(lc1, exprs, lc2, sortgrouprefs, lc3, ecs)
	{
		Expr	   *expr = (Expr *) lfirst(lc1);
		int			sortgroupref = lfirst_int(lc2);
		EquivalenceClass *ec = (EquivalenceClass *) lfirst(lc3);
		GroupingExprInfo *ge_info;

		ge_info = makeNode(GroupingExprInfo);
		ge_info->expr = (Expr *) copyObject(expr);
		ge_info->sortgroupref = sortgroupref;
		ge_info->ec = ec;

		root->group_expr_list = lappend(root->group_expr_list, ge_info);
	}
}

/*
 * get_eclass_for_sortgroupclause
 * 	  给定一个分组子句和一个表达式，查找包含该表达式的现有等价类；
 * 	  如果没有则返回 NULL。
 */
static EquivalenceClass *
get_eclass_for_sortgroupclause(PlannerInfo *root, SortGroupClause *sgc,
							   Expr *expr)
{
	Oid			opfamily,
				opcintype,
				collation;
	CompareType cmptype;
	Oid			equality_op;
	List	   *opfamilies;

	/* 如果该分组子句不可排序，则放弃 */
	if (!OidIsValid(sgc->sortop))
		return NULL;

	/* 在 pg_amop 中查找该操作符 --- 不应失败 */
	if (!get_ordering_op_properties(sgc->sortop,
									&opfamily, &opcintype, &cmptype))
		elog(ERROR, "operator %u is not a valid ordering operator",
			 sgc->sortop);

	/* 由于 SortGroupClause 不携带排序规则，因此查询 expr */
	collation = exprCollation((Node *) expr);

	/*
	 * EquivalenceClass 需要包含基于可归并连接相等操作符的族成员关系的
	 * 操作符族列表，而这些操作符可能属于不止一个操作符族。因此我们
	 * 必须查找该操作符族的相等操作符并获取其成员关系。
	 */
	equality_op = get_opfamily_member_for_cmptype(opfamily,
												  opcintype,
												  opcintype,
												  COMPARE_EQ);
	if (!OidIsValid(equality_op))	/* 不应发生 */
		elog(ERROR, "missing operator %d(%u,%u) in opfamily %u",
			 COMPARE_EQ, opcintype, opcintype, opfamily);
	opfamilies = get_mergejoin_opfamilies(equality_op);
	if (!opfamilies)			/* 理应一定能找到 */
		elog(ERROR, "could not find opfamilies for equality operator %u",
			 equality_op);

	/* 现在查找匹配的 EquivalenceClass */
	return get_eclass_for_sort_expr(root, expr, opfamilies, opcintype,
									collation, sgc->tleSortGroupRef,
									NULL, false);
}

/*****************************************************************************
 *
 * 	  横向引用
 *****************************************************************************/

/*
 * find_lateral_references
 * 	  对于每个 LATERAL 子查询，提取其对当前查询层级 Var 和
 * 	  PlaceHolderVar 的所有引用，并确保这些值在对子查询求值时可用。
 *
 * 虽然随后的规划步骤会确保相对于 LATERAL 子查询而言，Var/PHV 的源关系
 * 位于嵌套循环的外侧，但我们还需要确保这些 Var/PHV 能够向上传播到
 * 嵌套循环连接层级；这意味着要为它们设置合适的 where_needed 值。
 *
 * 注意，这里只处理未展平的 LATERAL 子查询中的横向引用。当我们展平一个
 * LATERAL 子查询时，其横向引用会变成父查询中的普通 Var，但如果外连接会
 * 将其置为 NULL 而不同时置空该 LATERAL 子查询，则它们可能需要被包装在
 * PlaceHolderVar 中。这些都在其他地方处理。
 *
 * 这必须在 deconstruct_jointree 之前运行，因为它可能会导致创建
 * PlaceHolderInfo。
 */
void
find_lateral_references(PlannerInfo *root)
{
	Index		rti;

	/* 如果查询不包含 LATERAL RTE，则无需做任何事 */
	if (!root->hasLateralRTEs)
		return;

	/*
	 * 检查所有基本关系（此时 rel 数组应已设置好）。
	 */
	for (rti = 1; rti < root->simple_rel_array_size; rti++)
	{
		RelOptInfo *brel = root->simple_rel_array[rti];

		/* 可能存在对应于非基本关系 RTE 的空槽 */
		if (brel == NULL)
			continue;

		Assert(brel->relid == rti); /* 对数组进行健全性检查 */

		/*
		 * 这一点不如表面看起来那么显而易见。我们忽略 appendrel 的 otherrel，
		 * 只考虑其父基本关系。如果一个包含 LATERAL 的 UNION ALL 子查询被上拉，
		 * 实际进入计划的是 otherrel。然而，我们要将其所有横向引用标记为父关系
		 * 所需，因为在连接规划中使用的是父关系的 relid。而且父关系的 RTE 会包含
		 * 我们需要知道的所有横向引用，因为被上拉的成员不过是原始 RTE 子查询
		 * 部分内容的副本。我们也可以改为访问父关系的子关系，再把它们的引用
		 * 转换回父关系的 relid，但那样要复杂得多，却没有什么实际收益。
		 * （这里重要的是，子成员除了被上拉之外尚未接受任何其他处理。）
		 * 类似地，由继承展开创建的 appendrel，只需查看父关系即可。
		 */

		/* 忽略属于 "other rel" 的 RTE */
		if (brel->reloptkind != RELOPT_BASEREL)
			continue;

		extract_lateral_references(root, brel, rti);
	}
}

static void
extract_lateral_references(PlannerInfo *root, RelOptInfo *brel, Index rtindex)
{
	RangeTblEntry *rte = root->simple_rte_array[rtindex];
	List	   *vars;
	List	   *newvars;
	Relids		where_needed;
	ListCell   *lc;

	/* 如果不是 LATERAL，就不可能存在交叉引用 */
	if (!rte->lateral)
		return;

	/* 获取相应的变量 */
	if (rte->rtekind == RTE_RELATION)
		vars = pull_vars_of_level((Node *) rte->tablesample, 0);
	else if (rte->rtekind == RTE_SUBQUERY)
		vars = pull_vars_of_level((Node *) rte->subquery, 1);
	else if (rte->rtekind == RTE_FUNCTION)
		vars = pull_vars_of_level((Node *) rte->functions, 0);
	else if (rte->rtekind == RTE_TABLEFUNC)
		vars = pull_vars_of_level((Node *) rte->tablefunc, 0);
	else if (rte->rtekind == RTE_VALUES)
		vars = pull_vars_of_level((Node *) rte->values_lists, 0);
	else
	{
		Assert(false);
		return;					/* 让编译器保持安静 */
	}

	if (vars == NIL)
		return;					/* 无事可做 */

	/* 复制每个 Var（或 PlaceHolderVar）并将其调整为匹配当前层级 */
	newvars = NIL;
	foreach(lc, vars)
	{
		Node	   *node = (Node *) lfirst(lc);

		node = copyObject(node);
		if (IsA(node, Var))
		{
			Var		   *var = (Var *) node;

			/* 由于只是一个节点，调整起来很简单 */
			var->varlevelsup = 0;
		}
		else if (IsA(node, PlaceHolderVar))
		{
			PlaceHolderVar *phv = (PlaceHolderVar *) node;
			int			levelsup = phv->phlevelsup;

			/*
			 * 必须花更多功夫来一并调整其中包含的表达式。
			 * （其表达式已经由 subquery_planner() 预处理过，
			 * 因此我们不能在这里再做一次。）
			 */
			if (levelsup != 0)
				IncrementVarSublevelsUp(node, -levelsup, 0);
		}
		else
			Assert(false);
		newvars = lappend(newvars, node);
	}

	list_free(vars);

	/*
	 * 我们将这些 Var 标记为在 LATERAL RTE 处"需要"。这有点取巧：
	 * 更正式的做法是将每个 Var 标记为在 LATERAL RTE 与其源 RTE 的连接处
	 * 需要。但这样做也能奏效，而且比分别为每个 Var 计算 where_needed
	 * 省事得多。
	 */
	where_needed = bms_make_singleton(rtindex);

	/*
	 * 将 Var 推入其源关系的目标列表，并将 PHV 推入
	 * root->placeholder_list。
	 */
	add_vars_to_targetlist(root, newvars, where_needed);

	/* 记住这些横向引用，供 create_lateral_join_info 使用 */
	brel->lateral_vars = newvars;
}

/*
 * create_lateral_join_info
 * 	  填充每个基本关系的 direct_lateral_relids、lateral_relids
 * 	  和 lateral_referencers 集合。
 */
void
create_lateral_join_info(PlannerInfo *root)
{
	bool		found_laterals = false;
	Index		rti;
	ListCell   *lc;

	/* 如果查询不包含 LATERAL RTE，则无需做任何事 */
	if (!root->hasLateralRTEs)
		return;

	/* 我们将需要 PlaceHolderVar 的 ph_eval_at 值 */
	Assert(root->placeholdersFrozen);

	/*
	 * 检查所有基本关系（此时 rel 数组应已设置好）。
	 */
	for (rti = 1; rti < root->simple_rel_array_size; rti++)
	{
		RelOptInfo *brel = root->simple_rel_array[rti];
		Relids		lateral_relids;

		/* 可能存在对应于非基本关系 RTE 的空槽 */
		if (brel == NULL)
			continue;

		Assert(brel->relid == rti); /* 对数组进行健全性检查 */

		/* 忽略属于 "other rel" 的 RTE */
		if (brel->reloptkind != RELOPT_BASEREL)
			continue;

		lateral_relids = NULL;

		/* 考察每个横向引用的 Var 或 PHV */
		foreach(lc, brel->lateral_vars)
		{
			Node	   *node = (Node *) lfirst(lc);

			if (IsA(node, Var))
			{
				Var		   *var = (Var *) node;

				found_laterals = true;
				lateral_relids = bms_add_member(lateral_relids,
												var->varno);
			}
			else if (IsA(node, PlaceHolderVar))
			{
				PlaceHolderVar *phv = (PlaceHolderVar *) node;
				PlaceHolderInfo *phinfo = find_placeholder_info(root, phv);

				found_laterals = true;
				lateral_relids = bms_add_members(lateral_relids,
												 phinfo->ph_eval_at);
			}
			else
				Assert(false);
		}

		/* 现在我们已得到来自该关系的所有简单横向引用 */
		brel->direct_lateral_relids = lateral_relids;
		brel->lateral_relids = bms_copy(lateral_relids);
	}

	/*
	 * 现在检查 PlaceHolderVar 内部的横向引用，并将它们的 eval_at
	 * 关系标记为对源关系存在横向引用。
	 *
	 * 对于预定在基本关系处求值的 PHV，将其源关系标记为该基本关系的
	 * 直接横向依赖（追加到上面记录的集合中）。如果预定在连接处求值，
	 * 则将其源关系标记为该连接中每个基本关系的间接横向依赖，即放入
	 * lateral_relids 而不放入 direct_lateral_relids。这样做是合适的，
	 * 因为我们不能将任何此类基本关系置于与该 PHV 的某个横向依赖相连接
	 * 的外侧，但另一方面，我们也不能直接将其与该依赖关系连接。
	 */
	foreach(lc, root->placeholder_list)
	{
		PlaceHolderInfo *phinfo = (PlaceHolderInfo *) lfirst(lc);
		Relids		eval_at = phinfo->ph_eval_at;
		Relids		lateral_refs;
		int			varno;

		if (phinfo->ph_lateral == NULL)
			continue;			/* 如果没有横向引用，则 PHV 不值得关注 */

		found_laterals = true;

		/*
		 * 在求值位置的横向 relid 中只包含基本关系，而不包含外连接。
		 * 这样可以避免外连接顺序重排时出现问题，同时仍应能确保横向值
		 * 在需要时可用。
		 */
		lateral_refs = bms_intersect(phinfo->ph_lateral, root->all_baserels);
		Assert(!bms_is_empty(lateral_refs));

		if (bms_get_singleton_member(eval_at, &varno))
		{
			/* 求值位置是基本关系 */
			RelOptInfo *brel = find_base_rel(root, varno);

			brel->direct_lateral_relids =
				bms_add_members(brel->direct_lateral_relids,
								lateral_refs);
			brel->lateral_relids =
				bms_add_members(brel->lateral_relids,
								lateral_refs);
		}
		else
		{
			/* 求值位置是连接 */
			varno = -1;
			while ((varno = bms_next_member(eval_at, varno)) >= 0)
			{
				RelOptInfo *brel = find_base_rel_ignore_join(root, varno);

				if (brel == NULL)
					continue;	/* 忽略 eval_at 中的外连接 */
				brel->lateral_relids = bms_add_members(brel->lateral_relids,
													   lateral_refs);
			}
		}
	}

	/*
	 * 如果未发现实际的横向引用，就完成了；但重置 hasLateralRTEs
	 * 标志以避免后续做无用功。
	 */
	if (!found_laterals)
	{
		root->hasLateralRTEs = false;
		return;
	}

	/*
	 * 计算 lateral_relids 集合的传递闭包，使其同时描述直接和间接的
	 * 横向引用。如果关系 X 横向引用 Y，而 Y 横向引用 Z，那么我们将
	 * 不得不在与 Z 的嵌套循环内侧扫描 X，因此无论从哪方面看，X 在
	 * 横向上也依赖于 Z。
	 *
	 * 这段代码本质上是求传递闭包的 Warshall 算法。外层循环考察每个
	 * 基本关系，并将其横向依赖传播到那些横向依赖于它的基本关系。
	 */
	for (rti = 1; rti < root->simple_rel_array_size; rti++)
	{
		RelOptInfo *brel = root->simple_rel_array[rti];
		Relids		outer_lateral_relids;
		Index		rti2;

		if (brel == NULL || brel->reloptkind != RELOPT_BASEREL)
			continue;

		/* 如果没有横向引用，则无需进一步考虑该基本关系 */
		outer_lateral_relids = brel->lateral_relids;
		if (outer_lateral_relids == NULL)
			continue;

		/* 否则扫描所有基本关系 */
		for (rti2 = 1; rti2 < root->simple_rel_array_size; rti2++)
		{
			RelOptInfo *brel2 = root->simple_rel_array[rti2];

			if (brel2 == NULL || brel2->reloptkind != RELOPT_BASEREL)
				continue;

			/* 如果 brel2 对 brel 有横向引用，则传播 brel 的引用 */
			if (bms_is_member(rti, brel2->lateral_relids))
				brel2->lateral_relids = bms_add_members(brel2->lateral_relids,
														outer_lateral_relids);
		}
	}

	/*
	 * 现在我们已经识别出所有横向引用，将每个基本关系标记为横向
	 * （可能是间接）引用它的关系的 relid 集合 --- 即 lateral_relids
	 * 的反向映射。
	 */
	for (rti = 1; rti < root->simple_rel_array_size; rti++)
	{
		RelOptInfo *brel = root->simple_rel_array[rti];
		Relids		lateral_relids;
		int			rti2;

		if (brel == NULL || brel->reloptkind != RELOPT_BASEREL)
			continue;

		/* 对于没有横向引用的关系无事可做 */
		lateral_relids = brel->lateral_relids;
		if (bms_is_empty(lateral_relids))
			continue;

		/* 任何关系都不应横向依赖于自身 */
		Assert(!bms_is_member(rti, lateral_relids));

		/* 标记该关系所引用的对象 */
		rti2 = -1;
		while ((rti2 = bms_next_member(lateral_relids, rti2)) >= 0)
		{
			RelOptInfo *brel2 = root->simple_rel_array[rti2];

			if (brel2 == NULL)
				continue;		/* 必须是外连接 */

			Assert(brel2->reloptkind == RELOPT_BASEREL);
			brel2->lateral_referencers =
				bms_add_member(brel2->lateral_referencers, rti);
		}
	}
}


/*****************************************************************************
 *
 * 	  连接树处理
 *****************************************************************************/

/*
 * deconstruct_jointree
 * 	  递归扫描查询的连接树以查找 WHERE 和 JOIN/ON 限定条件子句，
 * 	  并将它们添加到属于基本 RelOptInfo 的相应 restrictinfo 和
 * 	  joininfo 列表中。同时，为查询树中出现的任何外连接向
 * 	  root->join_info_list 添加 SpecialJoinInfo 节点。
 * 	  返回一个 "joinlist" 数据结构，展示需要由 make_one_rel()
 * 	  做出的连接顺序决策。
 *
 * "joinlist" 结果是一个元素列表，每个元素要么是 RangeTblRef 连接树
 * 节点，要么是子 joinlist。同一层级 joinlist 中的所有元素必须按
 * make_one_rel() 确定的顺序连接（注意合法顺序可能受 SpecialJoinInfo
 * 节点约束）。子 joinlist 表示需要单独规划的子问题。目前子 joinlist
 * 仅来自 FULL OUTER JOIN，或者当子问题的折叠被 join_collapse_limit
 * 或 from_collapse_limit 阻止时产生。
 */
List *
deconstruct_jointree(PlannerInfo *root)
{
	List	   *result;
	JoinDomain *top_jdomain;
	List	   *item_list = NIL;
	ListCell   *lc;

	/*
	 * 在此之后，不得再创建任何 PlaceHolderInfo，因为我们在沿着连接树
	 * 向上回溯时，make_outerjoininfo 要求所有活跃的占位符都已存在于
	 * root->placeholder_list 中。
	 */
	root->placeholdersFrozen = true;

	/* 获取已为查询创建的顶层连接域 */
	top_jdomain = linitial_node(JoinDomain, root->join_domains);
	top_jdomain->jd_relids = NULL;	/* 在 deconstruct_recurse 期间填充 */

	/* 从连接树顶部开始递归 */
	Assert(root->parse->jointree != NULL &&
		   IsA(root->parse->jointree, FromExpr));

	/* 这些字段在扫描连接树时填充 */
	root->all_baserels = NULL;
	root->outer_join_rels = NULL;

	/* 执行对连接树的初始扫描 */
	result = deconstruct_recurse(root, (Node *) root->parse->jointree,
								 top_jdomain, NULL,
								 &item_list);

	/* 现在我们也可以构建 all_query_rels 的值 */
	root->all_query_rels = bms_union(root->all_baserels, root->outer_join_rels);

	/* ... 它应当与我们为顶层连接域计算的结果相匹配 */
	Assert(bms_equal(root->all_query_rels, top_jdomain->jd_relids));

	/* 现在再次扫描所有连接树节点，并分发限定条件 */
	foreach(lc, item_list)
	{
		JoinTreeItem *jtitem = (JoinTreeItem *) lfirst(lc);

		deconstruct_distribute(root, jtitem);
	}

	/*
	 * 如果存在任何特殊连接，那么我们可能有一些推迟处理的 LEFT JOIN
	 * 子句需要处理。
	 */
	if (root->join_info_list)
	{
		foreach(lc, item_list)
		{
			JoinTreeItem *jtitem = (JoinTreeItem *) lfirst(lc);

			if (jtitem->oj_joinclauses != NIL)
				deconstruct_distribute_oj_quals(root, item_list, jtitem);
		}
	}

	/* 不再需要 JoinTreeItem 了 */
	list_free_deep(item_list);

	return result;
}

/*
 * deconstruct_recurse
 * 	  deconstruct_jointree 初始连接树扫描的一个递归层级。
 *
 * jtnode 是待检查的连接树节点，parent_domain 是外围连接域。
 * （我们必须将此处及下方出现的所有基本关系+外连接 relid 添加到
 * parent_domain 中。）parent_jtitem 是父连接树节点的 JoinTreeItem，
 * 在递归顶层则为 NULL。
 *
 * item_list 是一个输入/输出参数：我们按深度优先遍历顺序，为每个
 * 连接树节点向该列表添加一个 JoinTreeItem 结构体。
 * （因此，每次调用后，最后一个列表元素都对应于其 jtnode。）
 *
 * 返回值是该连接树节点对应的 joinlist。
 */
static List *
deconstruct_recurse(PlannerInfo *root, Node *jtnode,
					JoinDomain *parent_domain,
					JoinTreeItem *parent_jtitem,
					List **item_list)
{
	List	   *joinlist;
	JoinTreeItem *jtitem;

	Assert(jtnode != NULL);

	/* 创建新的 JoinTreeItem，但暂不将其添加到 item_list */
	jtitem = palloc0_object(JoinTreeItem);
	jtitem->jtnode = jtnode;
	jtitem->jti_parent = parent_jtitem;

	if (IsA(jtnode, RangeTblRef))
	{
		int			varno = ((RangeTblRef *) jtnode)->rtindex;

		/* 遇到基本关系连接树节点时填充 all_baserels */
		root->all_baserels = bms_add_member(root->all_baserels, varno);
		/* 该节点属于 parent_domain */
		jtitem->jdomain = parent_domain;
		parent_domain->jd_relids = bms_add_member(parent_domain->jd_relids,
												  varno);
		/* qualscope 就是这一个 RTE */
		jtitem->qualscope = bms_make_singleton(varno);
		/* 单个基本关系不构成内连接 */
		jtitem->inner_join_rels = NULL;
		joinlist = list_make1(jtnode);
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		int			remaining;
		ListCell   *l;

		/* 该节点及其子节点均属于 parent_domain */
		jtitem->jdomain = parent_domain;

		/*
		 * 递归处理子节点并计算输出 joinlist。只要产生的 joinlist 成员数
		 * 不超过 from_collapse_limit，我们就将子问题折叠到单个 joinlist 中。
		 * 另外，始终折叠单元素子问题，因为那样反正不会增加 joinlist 的长度。
		 */
		jtitem->qualscope = NULL;
		jtitem->inner_join_rels = NULL;
		joinlist = NIL;
		remaining = list_length(f->fromlist);
		foreach(l, f->fromlist)
		{
			JoinTreeItem *sub_item;
			List	   *sub_joinlist;
			int			sub_members;

			sub_joinlist = deconstruct_recurse(root, lfirst(l),
											   parent_domain,
											   jtitem,
											   item_list);
			sub_item = (JoinTreeItem *) llast(*item_list);
			jtitem->qualscope = bms_add_members(jtitem->qualscope,
												sub_item->qualscope);
			jtitem->inner_join_rels = sub_item->inner_join_rels;
			sub_members = list_length(sub_joinlist);
			remaining--;
			if (sub_members <= 1 ||
				list_length(joinlist) + sub_members + remaining <= from_collapse_limit)
				joinlist = list_concat(joinlist, sub_joinlist);
			else
				joinlist = lappend(joinlist, sub_joinlist);
		}

		/*
		 * 包含多个列表元素的 FROM 是一个囊括其下所有节点的内连接，因此我们
		 * 应当报告 inner_join_rels = qualscope。如果恰好只有一个元素，我们应当
		 * （并且已经）报告其原有的 inner_join_rels。如果没有任何元素（那现在
		 * 还有可能吗？），循环前的初始化已经处理好了。
		 */
		if (list_length(f->fromlist) > 1)
			jtitem->inner_join_rels = jtitem->qualscope;
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;
		JoinDomain *child_domain,
				   *fj_domain;
		JoinTreeItem *left_item,
				   *right_item;
		List	   *leftjoinlist,
				   *rightjoinlist;

		switch (j->jointype)
		{
			case JOIN_INNER:
				/* 该节点及其子节点均属于 parent_domain */
				jtitem->jdomain = parent_domain;
				/* Recurse */
				leftjoinlist = deconstruct_recurse(root, j->larg,
												   parent_domain,
												   jtitem,
												   item_list);
				left_item = (JoinTreeItem *) llast(*item_list);
				rightjoinlist = deconstruct_recurse(root, j->rarg,
													parent_domain,
													jtitem,
													item_list);
				right_item = (JoinTreeItem *) llast(*item_list);
				/* 计算 qualscope 等字段 */
				jtitem->qualscope = bms_union(left_item->qualscope,
											  right_item->qualscope);
				jtitem->inner_join_rels = jtitem->qualscope;
				jtitem->left_rels = left_item->qualscope;
				jtitem->right_rels = right_item->qualscope;
				/* 内连接不对限定条件添加任何限制 */
				jtitem->nonnullable_rels = NULL;
				break;
			case JOIN_LEFT:
			case JOIN_ANTI:
				/* 为当前连接的限定条件和右侧创建新的连接域 */
				child_domain = makeNode(JoinDomain);
				child_domain->jd_relids = NULL; /* 由递归填充 */
				root->join_domains = lappend(root->join_domains, child_domain);
				jtitem->jdomain = child_domain;
				/* Recurse */
				leftjoinlist = deconstruct_recurse(root, j->larg,
												   parent_domain,
												   jtitem,
												   item_list);
				left_item = (JoinTreeItem *) llast(*item_list);
				rightjoinlist = deconstruct_recurse(root, j->rarg,
													child_domain,
													jtitem,
													item_list);
				right_item = (JoinTreeItem *) llast(*item_list);
				/* 计算连接域内容、qualscope 等字段 */
				parent_domain->jd_relids =
					bms_add_members(parent_domain->jd_relids,
									child_domain->jd_relids);
				jtitem->qualscope = bms_union(left_item->qualscope,
											  right_item->qualscope);
				/* 注意：由 SEMI 派生的 ANTI 连接将缺少 rtindex */
				if (j->rtindex != 0)
				{
					parent_domain->jd_relids =
						bms_add_member(parent_domain->jd_relids,
									   j->rtindex);
					jtitem->qualscope = bms_add_member(jtitem->qualscope,
													   j->rtindex);
					root->outer_join_rels = bms_add_member(root->outer_join_rels,
														   j->rtindex);
					mark_rels_nulled_by_join(root, j->rtindex,
											 right_item->qualscope);
				}
				jtitem->inner_join_rels = bms_union(left_item->inner_join_rels,
													right_item->inner_join_rels);
				jtitem->left_rels = left_item->qualscope;
				jtitem->right_rels = right_item->qualscope;
				jtitem->nonnullable_rels = left_item->qualscope;
				break;
			case JOIN_SEMI:
				/* 该节点及其子节点均属于 parent_domain */
				jtitem->jdomain = parent_domain;
				/* Recurse */
				leftjoinlist = deconstruct_recurse(root, j->larg,
												   parent_domain,
												   jtitem,
												   item_list);
				left_item = (JoinTreeItem *) llast(*item_list);
				rightjoinlist = deconstruct_recurse(root, j->rarg,
													parent_domain,
													jtitem,
													item_list);
				right_item = (JoinTreeItem *) llast(*item_list);
				/* 计算 qualscope 等字段 */
				jtitem->qualscope = bms_union(left_item->qualscope,
											  right_item->qualscope);
				/* SEMI 连接从不拥有 rtindex，因此不添加到任何集合 */
				Assert(j->rtindex == 0);
				jtitem->inner_join_rels = bms_union(left_item->inner_join_rels,
													right_item->inner_join_rels);
				jtitem->left_rels = left_item->qualscope;
				jtitem->right_rels = right_item->qualscope;
				/* 半连接不对限定条件添加任何限制 */
				jtitem->nonnullable_rels = NULL;
				break;
			case JOIN_FULL:
				/* FULL JOIN 的限定条件需要拥有自己的独立连接域 */
				fj_domain = makeNode(JoinDomain);
				root->join_domains = lappend(root->join_domains, fj_domain);
				jtitem->jdomain = fj_domain;
				/* 递归处理，给每一侧各自独立的连接域 */
				child_domain = makeNode(JoinDomain);
				child_domain->jd_relids = NULL; /* 由递归填充 */
				root->join_domains = lappend(root->join_domains, child_domain);
				leftjoinlist = deconstruct_recurse(root, j->larg,
												   child_domain,
												   jtitem,
												   item_list);
				left_item = (JoinTreeItem *) llast(*item_list);
				fj_domain->jd_relids = bms_copy(child_domain->jd_relids);
				child_domain = makeNode(JoinDomain);
				child_domain->jd_relids = NULL; /* 由递归填充 */
				root->join_domains = lappend(root->join_domains, child_domain);
				rightjoinlist = deconstruct_recurse(root, j->rarg,
													child_domain,
													jtitem,
													item_list);
				right_item = (JoinTreeItem *) llast(*item_list);
				/* 计算 qualscope 等字段 */
				fj_domain->jd_relids = bms_add_members(fj_domain->jd_relids,
													   child_domain->jd_relids);
				parent_domain->jd_relids = bms_add_members(parent_domain->jd_relids,
														   fj_domain->jd_relids);
				jtitem->qualscope = bms_union(left_item->qualscope,
											  right_item->qualscope);
				Assert(j->rtindex != 0);
				parent_domain->jd_relids = bms_add_member(parent_domain->jd_relids,
														  j->rtindex);
				jtitem->qualscope = bms_add_member(jtitem->qualscope,
												   j->rtindex);
				root->outer_join_rels = bms_add_member(root->outer_join_rels,
													   j->rtindex);
				mark_rels_nulled_by_join(root, j->rtindex,
										 left_item->qualscope);
				mark_rels_nulled_by_join(root, j->rtindex,
										 right_item->qualscope);
				jtitem->inner_join_rels = bms_union(left_item->inner_join_rels,
													right_item->inner_join_rels);
				jtitem->left_rels = left_item->qualscope;
				jtitem->right_rels = right_item->qualscope;
				/* 每一侧都既是外侧又是内侧 */
				jtitem->nonnullable_rels = jtitem->qualscope;
				break;
			default:
				/* JOIN_RIGHT 在 reduce_outer_joins() 期间已被消除 */
				elog(ERROR, "unrecognized join type: %d",
					 (int) j->jointype);
				leftjoinlist = rightjoinlist = NIL; /* 让编译器保持安静 */
				break;
		}

		/*
		 * 计算输出 joinlist。除非遇到 FULL JOIN 或会超出 join_collapse_limit，
		 * 否则将子问题折叠到一起。
		 */
		if (j->jointype == JOIN_FULL)
		{
			/* 在此节点处精确强制连接顺序 */
			joinlist = list_make1(list_make2(leftjoinlist, rightjoinlist));
		}
		else if (list_length(leftjoinlist) + list_length(rightjoinlist) <=
				 join_collapse_limit)
		{
			/* 可以合并子问题 */
			joinlist = list_concat(leftjoinlist, rightjoinlist);
		}
		else
		{
			/* 无法合并，但不必在此节点上方强制连接顺序 */
			Node	   *leftpart,
					   *rightpart;

			/* 避免创建无用的单元素子列表 */
			if (list_length(leftjoinlist) == 1)
				leftpart = (Node *) linitial(leftjoinlist);
			else
				leftpart = (Node *) leftjoinlist;
			if (list_length(rightjoinlist) == 1)
				rightpart = (Node *) linitial(rightjoinlist);
			else
				rightpart = (Node *) rightjoinlist;
			joinlist = list_make2(leftpart, rightpart);
		}
	}
	else
	{
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
		joinlist = NIL;			/* 让编译器保持安静 */
	}

	/* 最后，将新的 JoinTreeItem 添加到 item_list */
	*item_list = lappend(*item_list, jtitem);

	return joinlist;
}

/*
 * deconstruct_distribute
 * 	  在 deconstruct_jointree 处理的第 2 阶段处理一个连接树节点。
 *
 * 将该节点的限定条件分发到相应的约束列表和连接列表。
 * 此外，还会为外连接向 root->join_info_list 添加条目。
 */
static void
deconstruct_distribute(PlannerInfo *root, JoinTreeItem *jtitem)
{
	Node	   *jtnode = jtitem->jtnode;

	if (IsA(jtnode, RangeTblRef))
	{
		int			varno = ((RangeTblRef *) jtnode)->rtindex;

		/* 处理附着在该 RTE 上的所有 securityQuals */
		if (root->qual_security_level > 0)
			process_security_barrier_quals(root,
										   varno,
										   jtitem);
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;

		/*
		 * 处理由子节点推迟到此层级的所有横向引用限定条件。
		 */
		distribute_quals_to_rels(root, jtitem->lateral_clauses,
								 jtitem,
								 NULL,
								 root->qual_security_level,
								 jtitem->qualscope,
								 NULL, NULL, NULL,
								 true, false, false,
								 NULL);

		/*
		 * 现在处理顶层限定条件。
		 */
		distribute_quals_to_rels(root, (List *) f->quals,
								 jtitem,
								 NULL,
								 root->qual_security_level,
								 jtitem->qualscope,
								 NULL, NULL, NULL,
								 true, false, false,
								 NULL);
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;
		Relids		ojscope;
		List	   *my_quals;
		SpecialJoinInfo *sjinfo;
		List	  **postponed_oj_qual_list;

		/*
		 * 将从子节点推迟的横向引用限定条件包含进 my_quals，以便它们能在
		 * make_outerjoininfo 中得到正确处理。（这会破坏性地修改
		 * jtitem->lateral_clauses，但我们不会再使用它。）
		 */
		my_quals = list_concat(jtitem->lateral_clauses,
							   (List *) j->quals);

		/*
		 * 对于外连接，现在就构建 SpecialJoinInfo，以便将其传递给
		 * distribute_qual_to_rels。我们还必须计算其 ojscope。
		 *
		 * 半连接有点像混合体：我们构建一个 SpecialJoinInfo，但在调用
		 * distribute_qual_to_rels 时希望传入 ojscope = NULL。
		 */
		if (j->jointype != JOIN_INNER)
		{
			sjinfo = make_outerjoininfo(root,
										jtitem->left_rels,
										jtitem->right_rels,
										jtitem->inner_join_rels,
										j->jointype,
										j->rtindex,
										my_quals);
			jtitem->sjinfo = sjinfo;
			if (j->jointype == JOIN_SEMI)
				ojscope = NULL;
			else
				ojscope = bms_union(sjinfo->min_lefthand,
									sjinfo->min_righthand);
		}
		else
		{
			sjinfo = NULL;
			ojscope = NULL;
		}

		/*
		 * 如果这是一个连接子句对 LHS 严格（strict）的左连接，那么我们需要
		 * 推迟处理所有非退化的连接子句，以防该连接能够依据恒等式 3 与另一
		 * 个左连接交换。（退化子句无需推迟，因为它们无论如何都会下沉到此
		 * 连接之下。）
		 */
		if (j->jointype == JOIN_LEFT && sjinfo->lhs_strict)
		{
			postponed_oj_qual_list = &jtitem->oj_joinclauses;

			/*
			 * 补回从 min_lefthand 或 min_righthand 中移除的所有可交换下层外连接
			 * relid，否则 distribute_qual_to_rels 中的 ojscope 交叉检查会报错。
			 * 由于我们推迟了非退化子句的处理，这一补充除了该交叉检查外不会影响
			 * 任何事情。真正的子句定位决策将在稍后重新访问推迟子句时做出。
			 */
			ojscope = bms_add_members(ojscope, sjinfo->commute_below_l);
			ojscope = bms_add_members(ojscope, sjinfo->commute_below_r);
		}
		else
			postponed_oj_qual_list = NULL;

		/* 处理该 JOIN 的限定条件子句 */
		distribute_quals_to_rels(root, my_quals,
								 jtitem,
								 sjinfo,
								 root->qual_security_level,
								 jtitem->qualscope,
								 ojscope, jtitem->nonnullable_rels,
								 NULL,	/* incompatible_relids */
								 true,	/* allow_equivalence */
								 false, false,	/* 非克隆子句 */
								 postponed_oj_qual_list);

		/* 并将 SpecialJoinInfo 添加到 join_info_list */
		if (sjinfo)
			root->join_info_list = lappend(root->join_info_list, sjinfo);
	}
	else
	{
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
	}
}

/*
 * process_security_barrier_quals
 * 	  将安全屏障（security-barrier）限定条件转移到关系的
 * 	  baserestrictinfo 列表中。
 *
 * 重写器已将所有相关的安全屏障条件放入 RTE 的 securityQuals 字段，
 * 但现在是时候将它们复制到关系的 baserestrictinfo 中了。
 *
 * 在继承情况下，我们此处仅考虑附着在父关系上的限定条件；它们对所有
 * 子关系同样有效，因此将其用于等价类创建等目的是安全的。附着在各个
 * 子关系上的限定条件将在路径创建期间处理。
 */
static void
process_security_barrier_quals(PlannerInfo *root,
							   int rti, JoinTreeItem *jtitem)
{
	RangeTblEntry *rte = root->simple_rte_array[rti];
	Index		security_level = 0;
	ListCell   *lc;

	/*
	 * securityQuals 列表的每个元素都已预处理为隐式 AND 的子句列表。
	 * 给定子列表中的所有子句应获得相同的安全级别，而后续子列表会获得
	 * 更高的级别。
	 */
	foreach(lc, rte->securityQuals)
	{
		List	   *qualset = (List *) lfirst(lc);

		/*
		 * 我们这里稍微取巧，传入了 ojscope = qualscope 而非逻辑上更合理的
		 * NULL。这样做唯一的效果是强制无 Var 的限定条件在该关系处求值，
		 * 而不是被上推到树顶部，因为那不是我们想要的。
		 */
		distribute_quals_to_rels(root, qualset,
								 jtitem,
								 NULL,
								 security_level,
								 jtitem->qualscope,
								 jtitem->qualscope,
								 NULL,
								 NULL,
								 true,
								 false, false,	/* 非克隆子句 */
								 NULL);
		security_level++;
	}

	/* 断言 qual_security_level 高于我们刚刚使用的任何级别 */
	Assert(security_level <= root->qual_security_level);
}

/*
 * mark_rels_nulled_by_join
 * 	  填充被此外连接置空的基关系的 RelOptInfo.nulling_relids
 *
 * 输入：
 * 	ojrelid：连接 RTE 的 RT 索引（不得为 0）
 * 	lower_rels：语法上位于连接可空侧下方的基本关系+外连接 Relids
 */
static void
mark_rels_nulled_by_join(PlannerInfo *root, Index ojrelid,
						 Relids lower_rels)
{
	int			relid = -1;

	while ((relid = bms_next_member(lower_rels, relid)) > 0)
	{
		RelOptInfo *rel = root->simple_rel_array[relid];

		/* 忽略 RTE_GROUP RTE */
		if (relid == root->group_rtindex)
			continue;

		if (rel == NULL)		/* 必须是外连接 */
		{
			Assert(bms_is_member(relid, root->outer_join_rels));
			continue;
		}
		rel->nulling_relids = bms_add_member(rel->nulling_relids, ojrelid);
	}
}

/*
 * make_outerjoininfo
 * 	  为当前外连接构建一个 SpecialJoinInfo
 *
 * 输入：
 * 	left_rels：语法上位于连接外侧的基本关系+外连接 Relids
 * 	right_rels：语法上位于连接内侧的基本关系+外连接 Relids
 * 	inner_join_rels：参与此连接下方内连接的基本关系+外连接 Relids
 * 	jointype：顾名思义（必须始终为 LEFT、FULL、SEMI 或 ANTI）
 * 	ojrelid：连接 RTE 的 RT 索引（SEMI 为 0，因为它不在 RT 列表中）
 * 	clause：外连接的连接条件（隐式 AND 格式）
 *
 * 该节点最终应追加到 root->join_info_list，但我们不在此处执行。
 *
 * 注意：我们假定此函数是自底向上调用的，因此 root->join_info_list
 * 已包含语法上位于此连接下方的所有外连接的条目。
 */
static SpecialJoinInfo *
make_outerjoininfo(PlannerInfo *root,
				   Relids left_rels, Relids right_rels,
				   Relids inner_join_rels,
				   JoinType jointype, Index ojrelid,
				   List *clause)
{
	SpecialJoinInfo *sjinfo = makeNode(SpecialJoinInfo);
	Relids		clause_relids;
	Relids		strict_relids;
	Relids		min_lefthand;
	Relids		min_righthand;
	Relids		commute_below_l;
	Relids		commute_below_r;
	ListCell   *l;

	/*
	 * 这里不应看到 RIGHT JOIN，因为左/右两侧已在更早阶段交换
	 */
	Assert(jointype != JOIN_INNER);
	Assert(jointype != JOIN_RIGHT);

	/*
	 * 目前执行器无法支持对出现在外连接可空侧的关系进行 FOR [KEY]
	 * UPDATE/SHARE 标记。（无论如何，其含义也不太明确：当结果行不是
	 * 由可空关系的任何元素生成时，我们应当标记什么？）因此，如果任何
	 * 可空关系带有 FOR [KEY] UPDATE/SHARE，则报错。
	 *
	 * 你可能会疑惑为什么不在解析器上游很早的地方做这项检查。这是因为
	 * 解析器没有足够的信息 --- 想想对视图应用 FOR UPDATE 的情况。
	 * 只有在重写和展平之后，我们才知道该视图是否包含外连接。
	 *
	 * 我们在此处使用原始的 RowMarkClause 列表；PlanRowMark 列表会
	 * 列出所有内容。
	 */
	foreach(l, root->parse->rowMarks)
	{
		RowMarkClause *rc = (RowMarkClause *) lfirst(l);

		if (bms_is_member(rc->rti, right_rels) ||
			(jointype == JOIN_FULL && bms_is_member(rc->rti, left_rels)))
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
			/*------
			 translator: %s is a SQL row locking clause such as FOR UPDATE */
					 errmsg("%s cannot be applied to the nullable side of an outer join",
							LCS_asString(rc->strength))));
	}

	sjinfo->syn_lefthand = left_rels;
	sjinfo->syn_righthand = right_rels;
	sjinfo->jointype = jointype;
	sjinfo->ojrelid = ojrelid;
	/* 这些字段稍后可能会追加内容： */
	sjinfo->commute_above_l = NULL;
	sjinfo->commute_above_r = NULL;
	sjinfo->commute_below_l = NULL;
	sjinfo->commute_below_r = NULL;

	compute_semijoin_info(root, sjinfo, clause);

	/* 如果是全连接，无需太聪明 */
	if (jointype == JOIN_FULL)
	{
		sjinfo->min_lefthand = bms_copy(left_rels);
		sjinfo->min_righthand = bms_copy(right_rels);
		sjinfo->lhs_strict = false; /* 不关心此字段 */
		return sjinfo;
	}

	/*
	 * 获取连接子句中提及的所有 relid。
	 */
	clause_relids = pull_varnos(root, (Node *) clause);

	/*
	 * 该子句对哪些 relid 严格（即如果该关系的所有列均为 NULL，则该子句
	 * 无法成功）？
	 */
	strict_relids = find_nonnullable_rels((Node *) clause);

	/* 记住该子句是否对任何 LHS 关系严格 */
	sjinfo->lhs_strict = bms_overlap(strict_relids, left_rels);

	/*
	 * 必需的 LHS 始终包含子句中提及的 LHS 关系。根据下层外连接的情况，
	 * 我们可能还需要添加更多关系；见下文。
	 */
	min_lefthand = bms_intersect(clause_relids, left_rels);

	/*
	 * 对于必需的 RHS 也是如此。但在此处，我们还必须包含所有下层内连接，
	 * 以确保我们不会尝试与其中的任何一个交换。
	 */
	min_righthand = bms_int_members(bms_union(clause_relids, inner_join_rels),
									right_rels);

	/*
	 * 现在检查之前的外连接以确定顺序约束。
	 *
	 * commute_below_l 和 commute_below_r 累积我们认为此连接可以与之
	 * 交换的下层外连接的 relid。在该循环内，这些决定只是暂时的，因为
	 * 我们可能会发现某个中间外连接阻止了交换。留存下来的 relid 随后
	 * 会合并到 SpecialJoinInfo 结构体中。
	 */
	commute_below_l = commute_below_r = NULL;
	foreach(l, root->join_info_list)
	{
		SpecialJoinInfo *otherinfo = (SpecialJoinInfo *) lfirst(l);
		bool		have_unsafe_phvs;

		/*
		 * 全连接是一个优化屏障：我们不能结合进它内部，也不能结合出它外部。
		 * 因此，如果它与当前关系的 LHS 或 RHS 重叠，就将该侧的最小关系集
		 * 扩展至覆盖整个全连接。
		 */
		if (otherinfo->jointype == JOIN_FULL)
		{
			Assert(otherinfo->ojrelid != 0);
			if (bms_overlap(left_rels, otherinfo->syn_lefthand) ||
				bms_overlap(left_rels, otherinfo->syn_righthand))
			{
				min_lefthand = bms_add_members(min_lefthand,
											   otherinfo->syn_lefthand);
				min_lefthand = bms_add_members(min_lefthand,
											   otherinfo->syn_righthand);
				min_lefthand = bms_add_member(min_lefthand,
											  otherinfo->ojrelid);
			}
			if (bms_overlap(right_rels, otherinfo->syn_lefthand) ||
				bms_overlap(right_rels, otherinfo->syn_righthand))
			{
				min_righthand = bms_add_members(min_righthand,
												otherinfo->syn_lefthand);
				min_righthand = bms_add_members(min_righthand,
												otherinfo->syn_righthand);
				min_righthand = bms_add_member(min_righthand,
											   otherinfo->ojrelid);
			}
			/* 对该全连接无需再做任何其他处理 */
			continue;
		}

		/*
		 * 如果我们的连接条件包含任何需要在下层外连接上方求值的
		 * PlaceHolderVar，那么我们不能与之交换。
		 */
		if (otherinfo->ojrelid != 0)
			have_unsafe_phvs =
				contain_placeholder_references_to(root,
												  (Node *) clause,
												  otherinfo->ojrelid);
		else
			have_unsafe_phvs = false;

		/*
		 * 对于位于我们 LHS 中的下层外连接，如果我们的连接条件使用了下层连接
		 * 的 RHS 且对该关系不严格（strict），我们必须保留这两个外连接的顺序，
		 * 因此将下层外连接的完整语法关系集添加到 min_lefthand。（我们必须使用
		 * 其完整的语法关系集，而不仅仅是 min_lefthand + min_righthand。这是
		 * 因为在该外连接下方可能还有其他可与之交换的外连接，但如果我们不与此
		 * 外连接交换，也就不能与那些外连接交换。）此外，如果我们有不安全的 PHV，
		 * 或者当前连接是半连接或反连接，则无论是否严格都必须保留顺序。
		 *
		 * 注意：我认为我们必须要求至少对下层外连接 min_righthand 中的某个关系
		 * 严格，而不是整个 syn_righthand。
		 *
		 * 当不需要保留顺序时，检查外连接恒等式 3 是否适用；如果适用，则从
		 * min_lefthand 中移除下层外连接的 ojrelid，从而允许交换。
		 */
		if (bms_overlap(left_rels, otherinfo->syn_righthand))
		{
			if (bms_overlap(clause_relids, otherinfo->syn_righthand) &&
				(have_unsafe_phvs ||
				 jointype == JOIN_SEMI || jointype == JOIN_ANTI ||
				 !bms_overlap(strict_relids, otherinfo->min_righthand)))
			{
				/* 保留顺序 */
				min_lefthand = bms_add_members(min_lefthand,
											   otherinfo->syn_lefthand);
				min_lefthand = bms_add_members(min_lefthand,
											   otherinfo->syn_righthand);
				if (otherinfo->ojrelid != 0)
					min_lefthand = bms_add_member(min_lefthand,
												  otherinfo->ojrelid);
			}
			else if (jointype == JOIN_LEFT &&
					 otherinfo->jointype == JOIN_LEFT &&
					 bms_overlap(strict_relids, otherinfo->min_righthand) &&
					 !bms_overlap(clause_relids, otherinfo->syn_lefthand))
			{
				/* 恒等式 3 适用，因此移除顺序约束 */
				min_lefthand = bms_del_member(min_lefthand, otherinfo->ojrelid);
				/* 记录（仍为暂时的）可交换性关系 */
				commute_below_l =
					bms_add_member(commute_below_l, otherinfo->ojrelid);
			}
		}

		/*
		 * 对于位于我们 RHS 中的下层外连接，如果我们的连接条件不使用下层连接
		 * 的 RHS，且下层外连接的连接条件是严格的，那么我们可以互换这两个外
		 * 连接的顺序；否则我们必须将下层外连接的完整语法关系集添加到
		 * min_righthand。
		 *
		 * 此外，如果我们的连接条件也不使用下层连接的 LHS，则强制保留顺序。
		 * 否则可能会出现具有相同 min_righthand 的 SpecialJoinInfo，这会混淆
		 * join_is_legal（参见 backend/optimizer/README 中的讨论）。
		 *
		 * 另外，如果我们有不安全的 PHV，或者当前连接或下层外连接是半连接或
		 * 反连接，无论如何都必须保留顺序。
		 *
		 * 当不需要保留顺序时，检查外连接恒等式 3 是否适用；如果适用，则从
		 * min_righthand 中移除下层外连接的 ojrelid，从而允许交换。
		 */
		if (bms_overlap(right_rels, otherinfo->syn_righthand))
		{
			if (bms_overlap(clause_relids, otherinfo->syn_righthand) ||
				!bms_overlap(clause_relids, otherinfo->min_lefthand) ||
				have_unsafe_phvs ||
				jointype == JOIN_SEMI ||
				jointype == JOIN_ANTI ||
				otherinfo->jointype == JOIN_SEMI ||
				otherinfo->jointype == JOIN_ANTI ||
				!otherinfo->lhs_strict)
			{
				/* 保留顺序 */
				min_righthand = bms_add_members(min_righthand,
												otherinfo->syn_lefthand);
				min_righthand = bms_add_members(min_righthand,
												otherinfo->syn_righthand);
				if (otherinfo->ojrelid != 0)
					min_righthand = bms_add_member(min_righthand,
												   otherinfo->ojrelid);
			}
			else if (jointype == JOIN_LEFT &&
					 otherinfo->jointype == JOIN_LEFT &&
					 otherinfo->lhs_strict)
			{
				/* 恒等式 3 适用，因此移除顺序约束 */
				min_righthand = bms_del_member(min_righthand,
											   otherinfo->ojrelid);
				/* 记录（仍为暂时的）可交换性关系 */
				commute_below_r =
					bms_add_member(commute_below_r, otherinfo->ojrelid);
			}
		}
	}

	/*
	 * 检查 PlaceHolderVar。如果某个 PHV 预定在此连接的可空侧内部求值，
	 * 则确保 min_righthand 包含该 PHV 的完整 eval_at 集合。这保证了该
	 * PHV 确实可以在 RHS 内部求值。注意，这之所以有效，仅是因为我们此时
	 * 理应已经确定了语法上位于此连接内的任何 PHV 的最终 eval_at 层级。
	 */
	foreach(l, root->placeholder_list)
	{
		PlaceHolderInfo *phinfo = (PlaceHolderInfo *) lfirst(l);
		Relids		ph_syn_level = phinfo->ph_var->phrels;

		/* 如果占位符在语法上并非来自 RHS，则忽略它 */
		if (!bms_is_subset(ph_syn_level, right_rels))
			continue;

		/* 否则，防止在求值该 PHV 之前形成此连接 */
		min_righthand = bms_add_members(min_righthand, phinfo->ph_eval_at);
	}

	/*
	 * 如果找不到任何可放入 min_lefthand 的内容，则退而将其设为完整的 LHS，
	 * 以避免出现空的 min_lefthand 而混淆后续处理。（对于这类情况我们不
	 * 尝试自作聪明，只求正确。）对 min_righthand 同样如此。
	 */
	if (bms_is_empty(min_lefthand))
		min_lefthand = bms_copy(left_rels);
	if (bms_is_empty(min_righthand))
		min_righthand = bms_copy(right_rels);

	/* 现在它们最好是非空的 */
	Assert(!bms_is_empty(min_lefthand));
	Assert(!bms_is_empty(min_righthand));
	/* 也不应当重叠 */
	Assert(!bms_overlap(min_lefthand, min_righthand));

	sjinfo->min_lefthand = min_lefthand;
	sjinfo->min_righthand = min_righthand;

	/*
	 * 现在我们已经确定了正确的 min_lefthand 和 min_righthand，任何未因
	 * 中间外连接而被重新加回这些集合的 commute_below_l 或 commute_below_r
	 * relid，确实可以与此连接交换。
	 *
	 * 首先，删除所有随后被重新加回的 relid（这比在上述全部逻辑中精确维护
	 * commute_below_l/r 更容易）。
	 */
	commute_below_l = bms_del_members(commute_below_l, min_lefthand);
	commute_below_r = bms_del_members(commute_below_r, min_righthand);

	/* 还有剩余吗？ */
	if (commute_below_l || commute_below_r)
	{
		/* 是的，因此我们必须更新 SpecialJoinInfo 中的派生数据 */
		sjinfo->commute_below_l = commute_below_l;
		sjinfo->commute_below_r = commute_below_r;
		foreach(l, root->join_info_list)
		{
			SpecialJoinInfo *otherinfo = (SpecialJoinInfo *) lfirst(l);

			if (bms_is_member(otherinfo->ojrelid, commute_below_l))
				otherinfo->commute_above_l =
					bms_add_member(otherinfo->commute_above_l, ojrelid);
			else if (bms_is_member(otherinfo->ojrelid, commute_below_r))
				otherinfo->commute_above_r =
					bms_add_member(otherinfo->commute_above_r, ojrelid);
		}
	}

	return sjinfo;
}

/*
 * compute_semijoin_info
 * 	  填充新 SpecialJoinInfo 的半连接相关字段
 *
 * 注意：此函数仅依赖 SpecialJoinInfo 的 jointype 和 syn_righthand 字段；
 * 其余字段可能尚未设置。
 */
static void
compute_semijoin_info(PlannerInfo *root, SpecialJoinInfo *sjinfo, List *clause)
{
	List	   *semi_operators;
	List	   *semi_rhs_exprs;
	bool		all_btree;
	bool		all_hash;
	ListCell   *lc;

	/* 初始化半连接相关字段，以防无法进行唯一化 */
	sjinfo->semi_can_btree = false;
	sjinfo->semi_can_hash = false;
	sjinfo->semi_operators = NIL;
	sjinfo->semi_rhs_exprs = NIL;

	/* 如果不是半连接，则无需再做其他工作 */
	if (sjinfo->jointype != JOIN_SEMI)
		return;

	/*
	 * 查看半连接的连接限定条件是否由 AND 连接的相等操作符组成，且每个
	 * 操作符只有一侧包含（仅包含）RHS 变量。如果是这样，我们就可以想出
	 * 如何对 RHS 强制唯一性。
	 *
	 * 注意，输入子句列表是在 *语法上* 与半连接关联的限定条件列表，实际
	 * 上就是为 IN 合成的比较列表，或 EXISTS 的 WHERE 子句。特别是在后一种
	 * 情况下，它可能包含在 *语义上* 不与该连接关联、而只引用一侧或另一侧
	 * 的子句。这里我们可以忽略此类子句，因为它们只会下沉到一侧或另一侧内
	 * 处理。（这里仅考虑语法上关联的子句是可以的，因为对于半连接，没有
	 * 更高层的限定条件能引用 RHS，所以不存在在语义上与该连接关联的其他
	 * 限定条件。我们采用这种做法，是因为在能够提取实际与特定连接在语义上
	 * 关联的限定条件列表之前，先获得潜在的唯一化表达式集合很有用。）
	 *
	 * 注意，semi_operators 列表由连接限定条件操作符本身组成（必要时进行
	 * 交换，以将 RHS 值放在右侧）。这些操作符可能是跨类型操作符，此时
	 * 唯一性实际需要的是一个相关的单类型操作符。我们在此假设到时可以从
	 * btree 或 hash 操作符类中获取该操作符 ... 如果不能，create_unique_plan()
	 * 将会失败。
	 */
	semi_operators = NIL;
	semi_rhs_exprs = NIL;
	all_btree = true;
	all_hash = enable_hashagg;	/* 如果未启用哈希，则不考虑哈希 */
	foreach(lc, clause)
	{
		OpExpr	   *op = (OpExpr *) lfirst(lc);
		Oid			opno;
		Node	   *left_expr;
		Node	   *right_expr;
		Relids		left_varnos;
		Relids		right_varnos;
		Relids		all_varnos;
		Oid			opinputtype;

		/* 它是二元操作符子句吗？ */
		if (!IsA(op, OpExpr) ||
			list_length(op->args) != 2)
		{
			/* 不是，但它是否同时引用了两侧？ */
			all_varnos = pull_varnos(root, (Node *) op);
			if (!bms_overlap(all_varnos, sjinfo->syn_righthand) ||
				bms_is_subset(all_varnos, sjinfo->syn_righthand))
			{
				/*
				 * 子句仅引用一个关系，因此忽略它 --- 除非它包含易变函数，
				 * 那种情况下我们最好放弃。
				 */
				if (contain_volatile_functions((Node *) op))
					return;
				continue;
			}
			/* 引用两侧的非操作符子句，必须放弃 */
			return;
		}

		/* 从二元操作符子句中提取数据 */
		opno = op->opno;
		left_expr = linitial(op->args);
		right_expr = lsecond(op->args);
		left_varnos = pull_varnos(root, left_expr);
		right_varnos = pull_varnos(root, right_expr);
		all_varnos = bms_union(left_varnos, right_varnos);
		opinputtype = exprType(left_expr);

		/* 它是否同时引用了两侧？ */
		if (!bms_overlap(all_varnos, sjinfo->syn_righthand) ||
			bms_is_subset(all_varnos, sjinfo->syn_righthand))
		{
			/*
			 * 子句仅引用一个关系，因此忽略它 --- 除非它包含易变函数，
			 * 那种情况下我们最好放弃。
			 */
			if (contain_volatile_functions((Node *) op))
				return;
			continue;
		}

		/* 检查参数所属的关系成员关系 */
		if (!bms_is_empty(right_varnos) &&
			bms_is_subset(right_varnos, sjinfo->syn_righthand) &&
			!bms_overlap(left_varnos, sjinfo->syn_righthand))
		{
			/* 典型情况，right_expr 是 RHS 变量 */
		}
		else if (!bms_is_empty(left_varnos) &&
				 bms_is_subset(left_varnos, sjinfo->syn_righthand) &&
				 !bms_overlap(right_varnos, sjinfo->syn_righthand))
		{
			/* 翻转情况，left_expr 是 RHS 变量 */
			opno = get_commutator(opno);
			if (!OidIsValid(opno))
				return;
			right_expr = left_expr;
		}
		else
		{
			/* 参数的成员关系混合，放弃 */
			return;
		}

		/* 所有操作符都必须是 btree 相等或 hash 相等 */
		if (all_btree)
		{
			/* oprcanmerge 被视为提示... */
			if (!op_mergejoinable(opno, opinputtype) ||
				get_mergejoin_opfamilies(opno) == NIL)
				all_btree = false;
		}
		if (all_hash)
		{
			/* ... 但 oprcanhash 最好是正确的 */
			if (!op_hashjoinable(opno, opinputtype))
				all_hash = false;
		}
		if (!(all_btree || all_hash))
			return;

		/*
		 * 确保 RHS 表达式公开连接的输入排序规则（其类型应当已经没问题）；
		 * 参见 canonicalize_ec_expression 的注释。
		 */
		right_expr = (Node *) canonicalize_ec_expression((Expr *) copyObject(right_expr),
														 exprType(right_expr),
														 op->inputcollid);

		/* 目前一切顺利，继续构建列表 */
		semi_operators = lappend_oid(semi_operators, opno);
		semi_rhs_exprs = lappend(semi_rhs_exprs, right_expr);
	}

	/* 如果未找到至少一个可唯一化的列，则放弃 */
	if (semi_rhs_exprs == NIL)
		return;

	/*
	 * 我们需要唯一化的表达式不得是易变的。
	 */
	if (contain_volatile_functions((Node *) semi_rhs_exprs))
		return;

	/*
	 * 如果执行到这里，我们可以至少使用排序和哈希之一来唯一化半连接的
	 * RHS。保存有关如何执行该操作的信息。
	 */
	sjinfo->semi_can_btree = all_btree;
	sjinfo->semi_can_hash = all_hash;
	sjinfo->semi_operators = semi_operators;
	sjinfo->semi_rhs_exprs = semi_rhs_exprs;
}

/*
 * deconstruct_distribute_oj_quals
 * 	  调整 LEFT JOIN 限定条件使其适用于交换左连接的情况，
 * 	  然后将其推入 joinqual 列表和 EquivalenceClass 结构。
 *
 * 此函数在我们完成 deconstruct_distribute 扫描后立即运行。
 * jtitems 包含全部 JoinTreeItem（按深度优先顺序），而 jtitem 是具有
 * 待处理推迟 oj_joinclauses 的那个节点。
 */
static void
deconstruct_distribute_oj_quals(PlannerInfo *root,
								List *jtitems,
								JoinTreeItem *jtitem)
{
	SpecialJoinInfo *sjinfo = jtitem->sjinfo;
	Relids		qualscope,
				ojscope,
				nonnullable_rels;

	/* 重新计算此左连接的语法作用域和语义作用域 */
	qualscope = bms_union(sjinfo->syn_lefthand, sjinfo->syn_righthand);
	qualscope = bms_add_member(qualscope, sjinfo->ojrelid);
	ojscope = bms_union(sjinfo->min_lefthand, sjinfo->min_righthand);
	nonnullable_rels = sjinfo->syn_lefthand;

	/*
	 * 如果该连接能按外连接恒等式 3 与任何其他连接交换，并且它是为连接
	 * 子句提供灵活语义的那个连接，那么我们必须生成带有不同 nullingrels
	 * 标记的连接子句变体。否则，直接按原样推出被推迟的子句即可。
	 */
	Assert(sjinfo->lhs_strict); /* 否则我们不应该出现在这里 */
	if (sjinfo->commute_above_r || sjinfo->commute_below_l)
	{
		Relids		joins_above;
		Relids		joins_below;
		Relids		incompatible_joins;
		Relids		joins_so_far;
		List	   *quals;
		int			save_last_rinfo_serial;
		ListCell   *lc;

		/* 识别该连接可与之交换的外连接 */
		joins_above = sjinfo->commute_above_r;
		joins_below = sjinfo->commute_below_l;

		/*
		 * 生成带有不同 nullingrels 位集合的限定条件变体。
		 *
		 * 我们只需要对应于此连接及其可交换连接中语法嵌套深度逐级递减的
		 * 子集的位集合。这首先是因为显然只有这些形式的 Var 和 PHV 可能在
		 * 查询的其他地方出现，其次是因为外连接恒等式并未提供一种以需要不同
		 * 标记的方式重排此类连接的方法。（也就是说，虽然当前连接可能与多个
		 * 其他连接交换，但那些其他连接彼此之间不能交换。）为了按语法嵌套顺序
		 * 访问这些相关的连接，我们依赖 jtitems 列表本身已按该顺序排列。
		 *
		 * 我们首先剥离对应于此连接下方可交换连接的全部 nullingrels 位，
		 * 然后在沿着连接栈向上爬升时依次将它们加回。
		 */
		quals = jtitem->oj_joinclauses;
		if (!bms_is_empty(joins_below))
			quals = (List *) remove_nulling_relids((Node *) quals,
												   joins_below,
												   NULL);

		/*
		 * 我们需要将限定条件的较低版本标记为不能在栈中尚未处理的连接上方
		 * 应用。这可以防止在错误的连接层级应用克隆的限定条件。
		 */
		incompatible_joins = bms_union(joins_below, joins_above);
		incompatible_joins = bms_add_member(incompatible_joins,
											sjinfo->ojrelid);

		/*
		 * 每次从这些限定条件生成 RestrictInfo 时，重置 last_rinfo_serial
		 * 计数器，以便"相同"限定条件的 RestrictInfo 获得相同的序列号。
		 * （这依赖于我们不会以任何影响据此构建 RestrictInfo 数量的方式
		 * 修改限定条件列表。）这将使我们稍后能够检测重复的限定条件使用。
		 */
		save_last_rinfo_serial = root->last_rinfo_serial;

		joins_so_far = NULL;
		foreach(lc, jtitems)
		{
			JoinTreeItem *otherjtitem = (JoinTreeItem *) lfirst(lc);
			SpecialJoinInfo *othersj = otherjtitem->sjinfo;
			bool		below_sjinfo = false;
			bool		above_sjinfo = false;
			Relids		this_qualscope;
			Relids		this_ojscope;
			bool		allow_equivalence,
						has_clone,
						is_clone;

			if (othersj == NULL)
				continue;		/* 非外连接项，忽略 */

			if (bms_is_member(othersj->ojrelid, joins_below))
			{
				/* othersj 从左下侧与 sjinfo 交换 */
				below_sjinfo = true;
			}
			else if (othersj == sjinfo)
			{
				/* 在语法顺序中找到了当前连接 */
				Assert(bms_equal(joins_so_far, joins_below));
			}
			else if (bms_is_member(othersj->ojrelid, joins_above))
			{
				/* othersj 从上方与 sjinfo 交换 */
				above_sjinfo = true;
			}
			else
			{
				/* othersj 无关，忽略 */
				continue;
			}

			/* 为此版本的限定条件重置序列计数器 */
			root->last_rinfo_serial = save_last_rinfo_serial;

			/*
			 * 当查看 sjinfo 上方的连接时，我们设想将 sjinfo 上推到 othersj 上方，
			 * 因此在分发限定条件之前添加 othersj 的置空位（nulling bit）。
			 * 我们应当将其添加到来自当前连接 LHS 的 Var 上：我们希望将外连接
			 * 恒等式 3 的第二种形式转换为第一种形式，在第一种形式中，关系 B 的
			 * Var 在 Pbc 子句内显示为被语法上层的 OJ 置空，但关系 C 的 Var 不会。
			 * （按照 optimizer/README 使用的记号，我们将形如 Pbc 的限定条件转换
			 * 为 Pb*c。）当然，我们还必须从 incompatible_joins 值中移除该位，
			 * 否则会生成一个无法放置在任何位置的限定条件。
			 */
			if (above_sjinfo)
			{
				quals = (List *)
					add_nulling_relids((Node *) quals,
									   sjinfo->syn_lefthand,
									   bms_make_singleton(othersj->ojrelid));
				incompatible_joins = bms_del_member(incompatible_joins,
													othersj->ojrelid);
			}

			/* 计算此连接层级的 qualscope 和 ojscope */
			this_qualscope = bms_union(qualscope, joins_so_far);
			this_ojscope = bms_union(ojscope, joins_so_far);
			if (above_sjinfo)
			{
				/* othersj 尚未加入 joins_so_far，但我们需要它 */
				this_qualscope = bms_add_member(this_qualscope,
												othersj->ojrelid);
				this_ojscope = bms_add_member(this_ojscope,
											  othersj->ojrelid);
				/* sjinfo 已在 joins_so_far 中，而我们不想要它 */
				this_ojscope = bms_del_member(this_ojscope,
											  sjinfo->ojrelid);
			}

			/*
			 * 我们仅从限定条件的第一种形式（设置的 nullingrels 位最少）生成
			 * EquivalenceClass。据此版本的限定条件生成的 EC 在外连接嵌套下方
			 * 仍然有用，而设置了部分 nullingrels 位的版本则不然。我们不能从
			 * 多个版本生成 EC，否则会得出荒谬的结论：设置了 nullingrels 位的
			 * Var 等于未设置该位的版本。幸运的是，这类 EC 无论如何也不会太有用，
			 * 因为它们等同化的是在连接嵌套外部不可观察的值。（参见 optimizer/README。）
			 *
			 * 限定条件的第一种形式也是唯一被标记为 has_clone 而非 is_clone 的形式。
			 */
			allow_equivalence = (joins_so_far == NULL);
			has_clone = allow_equivalence;
			is_clone = !has_clone;

			distribute_quals_to_rels(root, quals,
									 otherjtitem,
									 sjinfo,
									 root->qual_security_level,
									 this_qualscope,
									 this_ojscope, nonnullable_rels,
									 bms_copy(incompatible_joins),
									 allow_equivalence,
									 has_clone,
									 is_clone,
									 NULL); /* 不再推迟处理 */

			/*
			 * 如有需要，为上一层级调整限定条件的置空位（nulling bits）。
			 * 我们根本不想放入 sjinfo 自身的位；如果当前处于 sjinfo 上方，
			 * 则刚才已经处理过了。在这里，我们应当标记所有来自下层连接 RHS 的
			 * Var。（同样，我们将形如 Pbc 的限定条件转换为 Pb*c，但这次是在放回
			 * 解析器输出中原本存在、并在上方被临时剥离的位。）同时更新
			 * incompatible_joins。
			 */
			if (below_sjinfo)
			{
				quals = (List *)
					add_nulling_relids((Node *) quals,
									   othersj->syn_righthand,
									   bms_make_singleton(othersj->ojrelid));
				incompatible_joins = bms_del_member(incompatible_joins,
													othersj->ojrelid);
			}

			/* ... 并跟踪迄今已处理的连接 */
			joins_so_far = bms_add_member(joins_so_far, othersj->ojrelid);
		}
	}
	else
	{
		/* 不可能发生交换，直接处理被推迟的子句 */
		distribute_quals_to_rels(root, jtitem->oj_joinclauses,
								 jtitem,
								 sjinfo,
								 root->qual_security_level,
								 qualscope,
								 ojscope, nonnullable_rels,
								 NULL,	/* incompatible_relids */
								 true,	/* allow_equivalence */
								 false, false,	/* 非克隆子句 */
								 NULL); /* 不再推迟处理 */
	}
}


/*****************************************************************************
 *
 * 	  限定条件
 *****************************************************************************/

/*
 * distribute_quals_to_rels
 * 	  便捷例程，对 AND 连接的子句列表中的每个元素应用 distribute_qual_to_rels。
 */
static void
distribute_quals_to_rels(PlannerInfo *root, List *clauses,
						 JoinTreeItem *jtitem,
						 SpecialJoinInfo *sjinfo,
						 Index security_level,
						 Relids qualscope,
						 Relids ojscope,
						 Relids outerjoin_nonnullable,
						 Relids incompatible_relids,
						 bool allow_equivalence,
						 bool has_clone,
						 bool is_clone,
						 List **postponed_oj_qual_list)
{
	ListCell   *lc;

	foreach(lc, clauses)
	{
		Node	   *clause = (Node *) lfirst(lc);

		distribute_qual_to_rels(root, clause,
								jtitem,
								sjinfo,
								security_level,
								qualscope,
								ojscope,
								outerjoin_nonnullable,
								incompatible_relids,
								allow_equivalence,
								has_clone,
								is_clone,
								postponed_oj_qual_list);
	}
}

/*
 * distribute_qual_to_rels
 * 	  将子句信息添加到子句中提及的每个基本关系的 baserestrictinfo 或
 * 	  joininfo 列表中（取决于该子句是否为连接子句）。创建一个 RestrictInfo
 * 	  节点并添加到各关系的相应列表中。或者，如果该子句使用可归并连接的操作符，
 * 	  则将其左侧和右侧表达式加入查询的 EquivalenceClass 中。
 *
 * 在某些情况下，限定条件会被添加到父 jtitem 的 lateral_clauses 或
 * postponed_oj_qual_list 中，而不是立即处理。这些条件将在后续调用
 * deconstruct_distribute 时处理。
 *
 * 'clause'：待分发的限定条件子句
 * 'jtitem'：包含该子句的连接树节点的 JoinTreeItem
 * 'sjinfo'：连接的 SpecialJoinInfo（对于内连接或 WHERE 子句为 NULL）
 * 'security_level'：要分配给该限定条件的 security_level
 * 'qualscope'：该限定条件的语法作用域所覆盖的基本关系+外连接集合
 * 'ojscope'：若不是外连接限定条件则为 NULL，否则为形成此连接所需的
 * 		最小基本关系+外连接集合
 * 'outerjoin_nonnullable'：若不是外连接限定条件则为 NULL，否则为出现在
 * 		连接外侧（不可空侧）的基本关系+外连接集合（对于 FULL JOIN，
 * 		这包含连接的两侧，且实际上必须等于 qualscope）
 * 'incompatible_relids'：不得在此限定条件下方计算的外连接 relid 集合。
 * 		我们仅对"克隆"限定条件才费心计算该集合，否则可留为 NULL。
 * 'allow_equivalence'：若允许将子句转换为 EquivalenceClass，则为 true
 * 'has_clone'：要分配给该限定条件的 has_clone 属性
 * 'is_clone'：要分配给该限定条件的 is_clone 属性
 * 'postponed_oj_qual_list'：若不为 NULL，非退化外连接子句应添加到此
 * 		列表而不是立即处理（列表元素仅为裸子句）
 *
 * 'qualscope' 标识该限定条件在语法上源自哪一层 JOIN。
 * 如果我们决定将限定条件强制上移到外连接层级（即 ojscope，不一定等于
 * qualscope），则需要用到 'ojscope'。
 */
static void
distribute_qual_to_rels(PlannerInfo *root, Node *clause,
						JoinTreeItem *jtitem,
						SpecialJoinInfo *sjinfo,
						Index security_level,
						Relids qualscope,
						Relids ojscope,
						Relids outerjoin_nonnullable,
						Relids incompatible_relids,
						bool allow_equivalence,
						bool has_clone,
						bool is_clone,
						List **postponed_oj_qual_list)
{
	Relids		relids;
	bool		is_pushed_down;
	bool		pseudoconstant = false;
	bool		maybe_equivalence;
	bool		maybe_outer_join;
	RestrictInfo *restrictinfo;

	/*
	 * 获取子句中提及的所有 relid。
	 */
	relids = pull_varnos(root, clause);

	/*
	 * 在普通 SQL 中，WHERE 或 JOIN/ON 子句不能引用不在其语法作用域内的
	 * 关系；然而，如果我们上拉了 LATERAL 子查询，则可能会在被上拉的限定条件
	 * 中发现此类引用。我们需要将这类限定条件视为属于包含其所引用全部关系的
	 * 连接层级。虽然我们本可以让 pull_up_subqueries() 从一开始就正确放置
	 * 此类限定条件，但在这里处理更为简单。当发现一个子句包含超出其语法作用域
	 * 的 Var 时，定位包含所有必需关系的最近父连接层级，并将该子句添加到该层级
	 * 的 lateral_clauses 列表中。到达该连接层级时再处理它。
	 */
	if (!bms_is_subset(relids, qualscope))
	{
		JoinTreeItem *pitem;

		Assert(root->hasLateralRTEs);	/* 否则不应发生 */
		Assert(sjinfo == NULL); /* 不得推迟跨越外连接 */
		for (pitem = jtitem->jti_parent; pitem; pitem = pitem->jti_parent)
		{
			if (bms_is_subset(relids, pitem->qualscope))
			{
				pitem->lateral_clauses = lappend(pitem->lateral_clauses,
												 clause);
				return;
			}

			/*
			 * 我们不应将任何限定条件推迟跨越外连接。如果此断言触发，说明
			 * pull_up_subqueries() 出错了。
			 */
			Assert(pitem->sjinfo == NULL);
		}
		elog(ERROR, "failed to postpone qual containing lateral reference");
	}

	/*
	 * 如果是外连接子句，还需检查 relids 是否为 ojscope 的子集。
	 * （如果语法作用域检查通过，这里不应失败。）
	 */
	if (ojscope && !bms_is_subset(relids, ojscope))
		elog(ERROR, "JOIN qualification cannot refer to other relations");

	/*
	 * 如果子句不含变量，我们通常将其下推至仅涉及的关系的启发式策略就会
	 * 失效，因为它没有提及任何关系。
	 *
	 * 如果该子句是外连接子句，我们必须将其强制放在该外连接的语义层级，
	 * 以保留语义。
	 *
	 * 否则，当子句包含易变函数时，我们强制在其原始语法层级求值，以保留
	 * 预期语义。
	 *
	 * 当子句也不包含易变函数时，它实际上是一个伪常量（pseudoconstant）子句，
	 * 在计划的任何一次执行期间其值都不会改变，因此可用作门控 Result 计划
	 * 节点中的一次性限定条件。我们暂时将此类子句放入常规 RestrictInfo
	 * 列表中，但最终 createplan.c 会将其提取出来，并在该伪常量子句所属的
	 * 任意计划节点正上方生成一个门控 Result 节点。通常最好将门控节点放在
	 * 计划树中尽可能高的位置。
	 */
	if (bms_is_empty(relids))
	{
		if (ojscope)
		{
			/* 子句附着于外连接，就在该处求值 */
			relids = bms_copy(ojscope);
			/* 不得用作门控限定条件，因此不标记为 pseudoconstant */
		}
		else if (contain_volatile_functions(clause))
		{
			/* 在原始语法层级求值 */
			relids = bms_copy(qualscope);
			/* 同样，不能标记为 pseudoconstant */
		}
		else
		{
			/*
			 * 如果处于顶层连接域中，我们可以将该限定条件上推至计划树顶部。
			 * 否则，保守处理，在其原始语法层级求值。（理想情况下，我们在所有
			 * 情况下都应将其上推至当前连接域顶部，但如果稍后重排外连接求值顺序，
			 * 那会引发问题。低于顶层的伪常量限定条件是很罕见的情况，因此不确定
			 * 是否值得为此大费周章。）
			 */
			if (jtitem->jdomain == (JoinDomain *) linitial(root->join_domains))
				relids = bms_copy(jtitem->jdomain->jd_relids);
			else
				relids = bms_copy(qualscope);
			/* 标记为门控限定条件 */
			pseudoconstant = true;
			/* 通知 createplan.c 检查门控限定条件 */
			root->hasPseudoConstantQuals = true;
		}
	}

	/*----------
	 * 检查是否因外连接考量而必须延迟应用该子句。
	 *
	 * 关于 is_pushed_down 的说明：如果限定条件（可能）在与其原始语法层级
	 * 不同的层级适用，则将其标记为 "pushed down"（已下推）。该标志用于将
	 * OUTER JOIN ON 限定条件与下推到同一 joinrel 的其他限定条件区分开。
	 * 规则如下：
	 * 		WHERE 限定条件和 INNER JOIN 限定条件：is_pushed_down = true。
	 * 		非退化的 OUTER JOIN 限定条件：is_pushed_down = false。
	 * 		退化的 OUTER JOIN 限定条件：is_pushed_down = true。
	 * "退化"（degenerate）OUTER JOIN 限定条件是指不提及不可空侧的条件，
	 * 因此可以下推到可空侧而不改变连接结果。在其求值层级将其视为常规
	 * 过滤条件是正确的。
	 *
	 * 注意：单个布尔值是否足够这一点并不显而易见：如果出于某种原因我们把
	 * 退化限定条件附着到其原始连接层级，在那里就需要将其视为外连接限定条件。
	 * 然而，这不会发生，因为子句提及的所有关系都必须位于外连接的
	 * min_righthand 中，因此它所需的连接必须在外连接之前形成；而我们总是
	 * 将限定条件附着在可以求值的最低层级。但如果我们将来重新引入延迟求值
	 * "昂贵"限定条件的机制，这一区域将需要修改。
	 *
	 * 注意：通常，使用 is_pushed_down 必须通过宏 RINFO_IS_PUSHED_DOWN，
	 * 因为仅靠该标志本身并不总是足以判断某个子句在上下文中是否必须视为
	 * 已下推。这似乎是或许应该重新考虑它的另一个原因。
	 * ----------
	 */
	if (bms_overlap(relids, outerjoin_nonnullable))
	{
		/*
		 * 该限定条件附着于外连接，并提及了不可空侧的（部分）关系，因此不是
		 * 退化的。如果调用方希望推迟处理此类子句，只需将其添加到
		 * postponed_oj_qual_list 并返回。（到目前为止完成的工作稍后必须重做，
		 * 但工作量不大。）
		 */
		if (postponed_oj_qual_list != NULL)
		{
			*postponed_oj_qual_list = lappend(*postponed_oj_qual_list, clause);
			return;
		}

		/*
		 * 我们不能使用此类子句来推导等价性（连接上方左侧和右侧可能不相等，
		 * 因为其中一侧可能已变为 NULL）... 但如果它是可归并连接的，或许可以
		 * 将其用于更有限的推导。因此考虑将其添加到保留的外连接子句列表中。
		 */
		is_pushed_down = false;
		maybe_equivalence = false;
		maybe_outer_join = true;

		/*
		 * 现在强制该限定条件恰好在与此外连接对应的连接层级求值。我们不能让它
		 * 被下推到不可空侧，否则对于未通过该限定条件的任何不可空侧行，我们将
		 * 不会生成预期的单条 NULL 扩展行，而是完全不生成输出行。
		 */
		Assert(ojscope);
		relids = ojscope;
		Assert(!pseudoconstant);
	}
	else
	{
		/*
		 * 普通限定条件子句或退化的外连接子句。无论哪种情况，都可以将其标记为
		 * 已下推。
		 */
		is_pushed_down = true;

		/* 如果调用方允许，则将限定条件送入等价机制 */
		maybe_equivalence = allow_equivalence;

		/*
		 * 由于它不提及 LHS，即使位于外连接中，也肯定不能作为保留的外连接子句。
		 */
		maybe_outer_join = false;
	}

	/*
	 * 构建 RestrictInfo 节点本身。
	 */
	restrictinfo = make_restrictinfo(root,
									 (Expr *) clause,
									 is_pushed_down,
									 has_clone,
									 is_clone,
									 pseudoconstant,
									 security_level,
									 relids,
									 incompatible_relids,
									 outerjoin_nonnullable);

	/*
	 * 如果它是连接子句，则将该子句中使用的 Var 添加到其所属关系的目标列表，
	 * 以便扫描这些关系的计划节点输出它们（否则在连接节点处将不可用！）。
	 *
	 * 通常，我们将这些 Var 标记为在由 "relids" 标识的连接处需要。然而，
	 * 如果这是一个克隆子句，则忽略该集合中的外连接 relid。否则，出现在克隆
	 * 子句中的 Var 最终会被标记为必须传播到可交换连接中的最高层，这往往
	 * 是高估。对于此类子句，通过让 ojscope 包含连接两侧的输入关系，可以
	 * 确保 Var 正确传播。
	 *
	 * 注意：如果该子句被吸收进 EquivalenceClass，这可能是不必要的，但目前
	 * 我们仍必须这样做，以覆盖 EC 变为 ec_broken 并最终将原始子句重新插入
	 * 计划的情况。
	 */
	if (bms_membership(relids) == BMS_MULTIPLE)
	{
		List	   *vars = pull_var_clause(clause,
										   PVC_RECURSE_AGGREGATES |
										   PVC_RECURSE_WINDOWFUNCS |
										   PVC_INCLUDE_PLACEHOLDERS);
		Relids		where_needed;

		if (is_clone)
			where_needed = bms_intersect(relids, root->all_baserels);
		else
			where_needed = relids;
		add_vars_to_targetlist(root, vars, where_needed);
		list_free(vars);
	}

	/*
	 * 我们检查每个子句（而不仅仅是连接子句）的"可归并连接性"，因为我们
	 * 希望了解同一关系各 Var 之间，或 Var 与常量之间的等价关系。
	 */
	check_mergejoinable(restrictinfo);

	/*
	 * 如果它是真正的等价子句，就将其送入 EquivalenceClass 机制。我们 *不会*
	 * 将其直接附着到任何约束或连接列表。EC 代码稍后会将其传播到适当的位置。
	 *
	 * 如果该子句具有可归并连接的操作符，但因是外连接子句而并非等价子句，
	 * EC 代码仍可能利用它做些事情。我们将其添加到合适的列表中以供稍后进一步
	 * 考虑。具体而言：
	 *
	 * 如果它是关联外连接两侧的左外连接或右外连接限定条件（没有诸如
	 * leftvar1 = leftvar2 + rightvar 之类的古怪形式），则根据不可空变量
	 * 出现在哪一侧，将其添加到 root->left_join_clauses 或
	 * root->right_join_clauses。
	 *
	 * 如果它是全外连接限定条件，则将其添加到 root->full_join_clauses。
	 * （理想情况下，我们会像对左/右连接那样丢弃非 leftvar = rightvar 的
	 * 情况，但此例程没有做到这一点所需的信息；而且当前 full_join_clauses
	 * 列表的用法也不需要这样做，因此目前不值得为此使该例程的 API 复杂化。）
	 *
	 * 如果上述条件均不成立，则将其交给 distribute_restrictinfo_to_rels()。
	 *
	 * 在所有情况下，初始化可归并连接子句的 left_ec 和 right_ec 字段都很重要，
	 * 以便所有可能可归并连接的表达式在 EquivalenceClass 中都有对应表示。
	 * 如果 process_equivalence 成功，它会处理此事；否则，我们必须调用
	 * initialize_mergeclause_eclasses 来完成。
	 */
	if (restrictinfo->mergeopfamilies)
	{
		if (maybe_equivalence)
		{
			if (process_equivalence(root, &restrictinfo, jtitem->jdomain))
				return;
			/* EC 拒绝了它，因此只好费力手动设置 left_ec/right_ec ... */
			if (restrictinfo->mergeopfamilies)	/* EC 可能修改了此字段 */
				initialize_mergeclause_eclasses(root, restrictinfo);
			/* ... and fall through to distribute_restrictinfo_to_rels */
		}
		else if (maybe_outer_join && restrictinfo->can_join)
		{
			/* 我们需要费力手动设置 left_ec/right_ec */
			initialize_mergeclause_eclasses(root, restrictinfo);
			/* 现在看它是否应放入任何外连接列表 */
			Assert(sjinfo != NULL);
			if (bms_is_subset(restrictinfo->left_relids,
							  outerjoin_nonnullable) &&
				!bms_overlap(restrictinfo->right_relids,
							 outerjoin_nonnullable))
			{
				/* 形如 outervar = innervar */
				OuterJoinClauseInfo *ojcinfo = makeNode(OuterJoinClauseInfo);

				ojcinfo->rinfo = restrictinfo;
				ojcinfo->sjinfo = sjinfo;
				root->left_join_clauses = lappend(root->left_join_clauses,
												  ojcinfo);
				return;
			}
			if (bms_is_subset(restrictinfo->right_relids,
							  outerjoin_nonnullable) &&
				!bms_overlap(restrictinfo->left_relids,
							 outerjoin_nonnullable))
			{
				/* 形如 innervar = outervar */
				OuterJoinClauseInfo *ojcinfo = makeNode(OuterJoinClauseInfo);

				ojcinfo->rinfo = restrictinfo;
				ojcinfo->sjinfo = sjinfo;
				root->right_join_clauses = lappend(root->right_join_clauses,
												   ojcinfo);
				return;
			}
			if (sjinfo->jointype == JOIN_FULL)
			{
				/* FULL JOIN（上述测试在这种情况下不可能匹配） */
				OuterJoinClauseInfo *ojcinfo = makeNode(OuterJoinClauseInfo);

				ojcinfo->rinfo = restrictinfo;
				ojcinfo->sjinfo = sjinfo;
				root->full_join_clauses = lappend(root->full_join_clauses,
												  ojcinfo);
				return;
			}
			/* nope, so fall through to distribute_restrictinfo_to_rels */
		}
		else
		{
			/* 我们仍然需要设置 left_ec/right_ec */
			initialize_mergeclause_eclasses(root, restrictinfo);
		}
	}

	/* 不适用任何 EC 特殊情况，因此将其推入子句列表 */
	distribute_restrictinfo_to_rels(root, restrictinfo);
}

/*
 * add_base_clause_to_rel
 * 		将 'restrictinfo' 作为 baserestrictinfo 添加到 'relid' 所表示的
 * 		基本关系中。我们提供一些简单的预检查，尝试判断该限定条件是否恒为
 * 		真，若是则忽略而不添加。若检测到该限定条件恒为假，则将其替换为
 * 		常量 FALSE。
 */
static void
add_base_clause_to_rel(PlannerInfo *root, Index relid,
					   RestrictInfo *restrictinfo)
{
	RelOptInfo *rel = find_base_rel(root, relid);
	RangeTblEntry *rte = root->simple_rte_array[relid];

	Assert(bms_membership(restrictinfo->required_relids) == BMS_SINGLETON);

	/*
	 * 对于继承父表，我们必须始终按原样将 RestrictInfo 记录在 baserestrictinfo
	 * 中。如果我们对其进行了转换或跳过添加，那么原始条件在 apply_child_basequals
	 * 中将不可用。由于继承父表有两个 RangeTblEntry（一个 inh==true，另一个
	 * inh==false），我们仍然可以对 inh==false 的那个应用此优化。
	 * apply_child_basequals() 看到的是 inh==true 的那个，而最终计划中扫描节点
	 * 使用的是 inh==false 的那个。
	 *
	 * 对于分区表我们例外处理。对于分区表，我们始终应用常量 TRUE 和常量 FALSE
	 * 转换。对分区表而言为其中之一的限定条件，对其所有子分区也必然如此。
	 */
	if (!rte->inh || rte->relkind == RELKIND_PARTITIONED_TABLE)
	{
		/* 如果子句恒为真，则不要添加 */
		if (restriction_is_always_true(root, restrictinfo))
			return;

		/*
		 * 如果原始限定条件可证明恒为假，则将其替换为常量 FALSE。
		 *
		 * 注意，我们需要保持相同的 rinfo_serial，因为这在实践中仍是同一个条件。
		 * 我们还需要重置 last_rinfo_serial 计数器，这对于确保"相同"限定条件
		 * 的 RestrictInfo 获得相同的序列号至关重要（参见
		 * deconstruct_distribute_oj_quals）。
		 */
		if (restriction_is_always_false(root, restrictinfo))
		{
			int			save_rinfo_serial = restrictinfo->rinfo_serial;
			int			save_last_rinfo_serial = root->last_rinfo_serial;

			restrictinfo = make_restrictinfo(root,
											 (Expr *) makeBoolConst(false, false),
											 restrictinfo->is_pushed_down,
											 restrictinfo->has_clone,
											 restrictinfo->is_clone,
											 restrictinfo->pseudoconstant,
											 0, /* security_level */
											 restrictinfo->required_relids,
											 restrictinfo->incompatible_relids,
											 restrictinfo->outer_relids);
			restrictinfo->rinfo_serial = save_rinfo_serial;
			root->last_rinfo_serial = save_last_rinfo_serial;
		}
	}

	/* 将子句添加到关系的约束列表 */
	rel->baserestrictinfo = lappend(rel->baserestrictinfo, restrictinfo);

	/* 更新安全级别信息 */
	rel->baserestrict_min_security = Min(rel->baserestrict_min_security,
										 restrictinfo->security_level);
}

/*
 * restriction_is_always_true
 * 	  检查 RestrictInfo 是否恒为真。
 *
 * 目前我们仅检查 NullTest 限定条件和包含 NullTest 限定条件的 OR 子句。
 * 将来可能会进行扩展。
 */
bool
restriction_is_always_true(PlannerInfo *root,
						   RestrictInfo *restrictinfo)
{
	/*
	 * 对于克隆子句，我们没有可靠的方法来判断 NullTest 的输入表达式是否不可空：
	 * 克隆子句中的 nullingrel 位可能不反映现实情况，因此我们不敢根据克隆子句
	 * 推断 Var 是否保证非空。
	 */
	if (restrictinfo->has_clone || restrictinfo->is_clone)
		return false;

	/* 检查 NullTest 限定条件 */
	if (IsA(restrictinfo->clause, NullTest))
	{
		NullTest   *nulltest = (NullTest *) restrictinfo->clause;

		/* 该 NullTest 是否为 IS_NOT_NULL 限定条件？ */
		if (nulltest->nulltesttype != IS_NOT_NULL)
			return false;

		/*
		 * 空行在某些上下文中可能表现为 NULL，而在其他上下文中表现为 NOT NULL，
		 * 因此不对行表达式应用此优化。
		 */
		if (nulltest->argisrow)
			return false;

		return expr_is_nonnullable(root, nulltest->arg, NOTNULL_SOURCE_RELOPT);
	}

	/* 如果是 OR，则检查其子句 */
	if (restriction_is_or_clause(restrictinfo))
	{
		ListCell   *lc;

		Assert(is_orclause(restrictinfo->orclause));

		/*
		 * 如果给定的任意 OR 分支可证明恒为真，则整个条件为真。
		 */
		foreach(lc, ((BoolExpr *) restrictinfo->orclause)->args)
		{
			Node	   *orarg = (Node *) lfirst(lc);

			if (!IsA(orarg, RestrictInfo))
				continue;

			if (restriction_is_always_true(root, (RestrictInfo *) orarg))
				return true;
		}
	}

	return false;
}

/*
 * restriction_is_always_false
 * 	  检查 RestrictInfo 是否恒为假。
 *
 * 目前我们仅检查 NullTest 限定条件和包含 NullTest 限定条件的 OR 子句。
 * 将来可能会进行扩展。
 */
bool
restriction_is_always_false(PlannerInfo *root,
							RestrictInfo *restrictinfo)
{
	/*
	 * 对于克隆子句，我们没有可靠的方法来判断 NullTest 的输入表达式是否不可空：
	 * 克隆子句中的 nullingrel 位可能不反映现实情况，因此我们不敢根据克隆子句
	 * 推断 Var 是否保证非空。
	 */
	if (restrictinfo->has_clone || restrictinfo->is_clone)
		return false;

	/* 检查 NullTest 限定条件 */
	if (IsA(restrictinfo->clause, NullTest))
	{
		NullTest   *nulltest = (NullTest *) restrictinfo->clause;

		/* 该 NullTest 是否为 IS_NULL 限定条件？ */
		if (nulltest->nulltesttype != IS_NULL)
			return false;

		/*
		 * 空行在某些上下文中可能表现为 NULL，而在其他上下文中表现为 NOT NULL，
		 * 因此不对行表达式应用此优化。
		 */
		if (nulltest->argisrow)
			return false;

		return expr_is_nonnullable(root, nulltest->arg, NOTNULL_SOURCE_RELOPT);
	}

	/* 如果是 OR，则检查其子句 */
	if (restriction_is_or_clause(restrictinfo))
	{
		ListCell   *lc;

		Assert(is_orclause(restrictinfo->orclause));

		/*
		 * 目前处理 OR 表达式时，我们仅在所有 OR 分支都恒为假时才返回 true。
		 * 这或许可以扩展为移除可证明为假的 OR 分支。这样做可能会很有用，因为
		 * 它可能让 OR 只剩下一个参数。这很有益，因为这将允许用其单个参数替换
		 * OR 条件，从而可能允许使用索引对剩余条件进行更快的过滤。
		 */
		foreach(lc, ((BoolExpr *) restrictinfo->orclause)->args)
		{
			Node	   *orarg = (Node *) lfirst(lc);

			if (!IsA(orarg, RestrictInfo) ||
				!restriction_is_always_false(root, (RestrictInfo *) orarg))
				return false;
		}
		return true;
	}

	return false;
}

/*
 * distribute_restrictinfo_to_rels
 * 	  将构建完成的 RestrictInfo 推入正确的约束或连接子句列表。
 *
 * 对于普通限定条件子句，这是 distribute_qual_to_rels() 的最后一步。
 * 对等价类处理有意义的子句会被分流到 EC 机制中，但最终可能会反馈回这里。
 */
void
distribute_restrictinfo_to_rels(PlannerInfo *root,
								RestrictInfo *restrictinfo)
{
	Relids		relids = restrictinfo->required_relids;

	if (!bms_is_empty(relids))
	{
		int			relid;

		if (bms_get_singleton_member(relids, &relid))
		{
			/*
			 * 子句中仅涉及一个关系，因此它是该关系的约束子句。
			 */
			add_base_clause_to_rel(root, relid, restrictinfo);
		}
		else
		{
			/*
			 * 由于该子句的 relid 集合中有多个关系，因此它是连接子句。
			 */

			/*
			 * 检查可哈希连接的操作符。（除真正的连接子句外，我们不费心设置
			 * 哈希连接信息。）
			 */
			check_hashjoinable(restrictinfo);

			/*
			 * 同样，检查该子句是否适用于 Memoize 节点，以便在参数化嵌套循环期间
			 * 缓存内侧元组。
			 */
			check_memoizable(restrictinfo);

			/*
			 * 将子句添加到所有相关关系的连接列表中。
			 */
			add_join_clause_to_rels(root, restrictinfo, relids);
		}
	}
	else
	{
		/*
		 * 子句未引用任何关系，因此没有地方可以附着它。如果调用方工作正常，
		 * 不应执行到这里。
		 */
		elog(ERROR, "cannot cope with variable-free clause");
	}
}

/*
 * process_implied_equality
 * 	  创建一个表示 "item1 op item2" 的 restrictinfo 项，并将其推入
 * 	  适当的列表。（实践中 opno 总是 btree 相等操作符。）
 *
 * "qualscope" 是赋予该 restrictinfo 的名义语法层级。它必须至少包含
 * 表达式中使用的所有关系，但仅当两个表达式都不含变量时，才用于设置
 * 限定条件的应用层级。（因此，它通常应与该子句适用的连接域相匹配。）
 * 否则，限定条件应用于提供其所有变量的最低连接层级。
 *
 * "security_level" 是要分配给新 restrictinfo 的安全级别。
 *
 * "both_const" 指示两个项是否都已知为伪常量；在这种情况下，值得应用
 * eval_const_expressions()，看看能否生成常量 TRUE 或常量 FALSE。
 * （否则不值得，因为这些表达式已经过 eval_const_expressions 处理。）
 *
 * 返回生成的 RestrictInfo（如果有）。如果 both_const 为 true 且我们成功
 * 将该子句归约为常量 TRUE，则结果将为 NULL。
 *
 * 注意：此函数会复制 item1 和 item2，但调用方有责任确保 Relids 参数
 * 是未与其他用途共享的新副本。
 *
 * 注意：我们不在此处调用 initialize_mergeclause_eclasses()。调用方
 * 有责任按需设置 left_ec/right_ec。
 */
RestrictInfo *
process_implied_equality(PlannerInfo *root,
						 Oid opno,
						 Oid collation,
						 Expr *item1,
						 Expr *item2,
						 Relids qualscope,
						 Index security_level,
						 bool both_const)
{
	RestrictInfo *restrictinfo;
	Node	   *clause;
	Relids		relids;
	bool		pseudoconstant = false;

	/*
	 * 构建新子句。进行复制以确保它不与原始子句共享子结构
	 * （如果其中存在子查询，这是必要的...）
	 */
	clause = (Node *) make_opclause(opno,
									BOOLOID,	/* opresulttype */
									false,	/* opretset */
									copyObject(item1),
									copyObject(item2),
									InvalidOid,
									collation);

	/* 如果两者都是常量，则尝试归约为布尔常量。 */
	if (both_const)
	{
		clause = eval_const_expressions(root, clause);

		/* 如果生成了常量 TRUE，直接丢弃该子句 */
		if (clause && IsA(clause, Const))
		{
			Const	   *cclause = (Const *) clause;

			Assert(cclause->consttype == BOOLOID);
			if (!cclause->constisnull && DatumGetBool(cclause->constvalue))
				return NULL;
		}
	}

	/*
	 * 其余部分是 distribute_qual_to_rels 的高度精简版本。我们可以跳过
	 * 其中的大部分工作，但仍需处理几个特殊情况。
	 *
	 * 获取可能已简化的子句中提及的所有 relid。
	 */
	relids = pull_varnos(root, clause);
	Assert(bms_is_subset(relids, qualscope));

	/*
	 * 如果子句不含变量，我们通常将其下推至仅涉及的关系的启发式策略就会
	 * 失效，因为它没有提及任何关系。将其作为门控限定条件应用在合适的层级
	 * （参见 get_join_domain_min_rels 的注释）。
	 */
	if (bms_is_empty(relids))
	{
		/* 在连接域的安全层级求值 */
		relids = get_join_domain_min_rels(root, qualscope);
		/* 标记为门控限定条件 */
		pseudoconstant = true;
		/* 通知 createplan.c 检查门控限定条件 */
		root->hasPseudoConstantQuals = true;
	}

	/*
	 * 构建 RestrictInfo 节点本身。
	 */
	restrictinfo = make_restrictinfo(root,
									 (Expr *) clause,
									 true,	/* is_pushed_down */
									 false, /* !has_clone */
									 false, /* !is_clone */
									 pseudoconstant,
									 security_level,
									 relids,
									 NULL,	/* incompatible_relids */
									 NULL); /* outer_relids */

	/*
	 * 如果它是连接子句，则将该子句中使用的 Var 添加到其所属关系的目标列表，
	 * 以便扫描这些关系的计划节点输出它们（否则在连接节点处将不可用！）。
	 *
	 * 通常，当组件表达式首次被 distribute_qual_to_rels 看到时，我们就已经
	 * 完成了这一步；但某些 Var 可能错过了这一步，因为它们最初只出现在
	 * 单关系子句中。因此为安全起见，这里再做一次。
	 */
	if (bms_membership(relids) == BMS_MULTIPLE)
	{
		List	   *vars = pull_var_clause(clause,
										   PVC_RECURSE_AGGREGATES |
										   PVC_RECURSE_WINDOWFUNCS |
										   PVC_INCLUDE_PLACEHOLDERS);

		add_vars_to_targetlist(root, vars, relids);
		list_free(vars);
	}

	/*
	 * 检查可归并连接性。这通常会成功，因为操作符来自 EquivalenceClass；
	 * 但我们可能已将原始子句归约为常量。
	 */
	check_mergejoinable(restrictinfo);

	/*
	 * 注意我们不调用 initialize_mergeclause_eclasses()；调用方可以以比我们
	 * 低得多的代价完成它。在此之前调用 distribute_restrictinfo_to_rels()
	 * 是安全的。
	 */

	/*
	 * 将新子句推入所有合适的 restrictinfo 列表。
	 */
	distribute_restrictinfo_to_rels(root, restrictinfo);

	return restrictinfo;
}

/*
 * build_implied_join_equality --- 为派生等式构建 RestrictInfo
 *
 * 这与 process_implied_equality() 的功能有所重叠，但我们不得将
 * RestrictInfo 推入 joininfo 树。
 *
 * 注意：此函数会复制 item1 和 item2，但调用方有责任确保 Relids 参数
 * 是未与其他用途共享的新副本。
 *
 * 注意：我们不在此处调用 initialize_mergeclause_eclasses()。调用方
 * 有责任按需设置 left_ec/right_ec。
 */
RestrictInfo *
build_implied_join_equality(PlannerInfo *root,
							Oid opno,
							Oid collation,
							Expr *item1,
							Expr *item2,
							Relids qualscope,
							Index security_level)
{
	RestrictInfo *restrictinfo;
	Expr	   *clause;

	/*
	 * 构建新子句。进行复制以确保它不与原始子句共享子结构
	 * （如果其中存在子查询，这是必要的...）
	 */
	clause = make_opclause(opno,
						   BOOLOID, /* opresulttype */
						   false,	/* opretset */
						   copyObject(item1),
						   copyObject(item2),
						   InvalidOid,
						   collation);

	/*
	 * 构建 RestrictInfo 节点本身。
	 */
	restrictinfo = make_restrictinfo(root,
									 clause,
									 true,	/* is_pushed_down */
									 false, /* !has_clone */
									 false, /* !is_clone */
									 false, /* pseudoconstant */
									 security_level,	/* security_level */
									 qualscope, /* required_relids */
									 NULL,	/* incompatible_relids */
									 NULL); /* outer_relids */

	/* 设置可归并连接/可哈希连接标志 */
	check_mergejoinable(restrictinfo);
	check_hashjoinable(restrictinfo);
	check_memoizable(restrictinfo);

	return restrictinfo;
}

/*
 * get_join_domain_min_rels
 * 	  识别属于具有给定 relid 的连接域的派生限定条件的合适连接层级。
 *
 * 当我们从 EquivalenceClass 派生出伪常量（无 Var）子句时，理想情况下
 * 我们会在该 EC 连接域的顶层应用该子句。然而，如果该域内存在与域外连接
 * 发生交换的外连接，这将导致找不到正确的位置来应用该子句。相反，从
 * relid 集合中移除所有下层外连接，并仅将子句应用于剩余的关系。这仍会
 * 产生正确答案，因为如果子句求值为 FALSE，这些连接的 LHS 将为空，
 * 从而导致连接结果为空。
 *
 * 但是，如果这是查询的顶层连接域，就不需要移除外连接，因为此时没有其他
 * 连接可与之交换。
 *
 * 注意：在 distribute_qual_to_rels 处理伪常量限定条件时很想使用此函数；
 * 但我们不能这样做，因为在那个时候必要的 SpecialJoinInfo 尚未全部形成。
 *
 * 结果始终是新 palloc 分配的；我们不修改 domain_relids。
 */
static Relids
get_join_domain_min_rels(PlannerInfo *root, Relids domain_relids)
{
	Relids		result = bms_copy(domain_relids);
	ListCell   *lc;

	/* 顶层连接域？ */
	if (bms_equal(result, root->all_query_rels))
		return result;

	/* 不是，查找可能向外交换的下层外连接 */
	foreach(lc, root->join_info_list)
	{
		SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(lc);

		if (sjinfo->jointype == JOIN_LEFT &&
			bms_is_member(sjinfo->ojrelid, result))
		{
			result = bms_del_member(result, sjinfo->ojrelid);
			result = bms_del_members(result, sjinfo->syn_righthand);
		}
	}
	return result;
}


/*
 * match_foreign_keys_to_quals
 * 		将外键约束与等价类和连接限定条件进行匹配
 *
 * 这里的想法是找出哪些查询连接条件与外键关系的相等约束相匹配。
 * 对于这类连接条件，我们可以利用外键语义做出比统计信息估算更可靠的
 * 选择率估算，尤其是对于多列外键，此时常规的条件独立性假设往往会失效。
 *
 * 在此函数中，我们为 root->fkey_list 中的 ForeignKeyOptInfo 标注它们
 * 匹配了哪些等价类和连接限定条件子句，并丢弃与查询无关的任何
 * ForeignKeyOptInfo。
 */
void
match_foreign_keys_to_quals(PlannerInfo *root)
{
	List	   *newlist = NIL;
	ListCell   *lc;

	foreach(lc, root->fkey_list)
	{
		ForeignKeyOptInfo *fkinfo = (ForeignKeyOptInfo *) lfirst(lc);
		RelOptInfo *con_rel;
		RelOptInfo *ref_rel;
		int			colno;

		/*
		 * 任一 relid 都可能标识一个位于查询 rtable 中、但未被连接树引用的关系
		 * （通常是因为已被连接消除移除），因此它没有 RelOptInfo。故此处不要使用
		 * find_base_rel()。我们可以忽略此类外键。
		 */
		if (fkinfo->con_relid >= root->simple_rel_array_size ||
			fkinfo->ref_relid >= root->simple_rel_array_size)
			continue;			/* 只是防御性检查 */
		con_rel = root->simple_rel_array[fkinfo->con_relid];
		if (con_rel == NULL)
			continue;
		ref_rel = root->simple_rel_array[fkinfo->ref_relid];
		if (ref_rel == NULL)
			continue;

		/*
		 * 除非两个关系都是基本关系，否则忽略该外键。这将剔除链接到继承子关系
		 * （otherrel）的外键。
		 */
		if (con_rel->reloptkind != RELOPT_BASEREL ||
			ref_rel->reloptkind != RELOPT_BASEREL)
			continue;

		/*
		 * 扫描各列并尝试将它们与等价类和限定条件匹配。
		 *
		 * 注意：对于简单内连接，任何匹配都应当位于某个等价类中。语法上匹配
		 * 外键等式的"松散"（loose）限定条件必然是因为它们是外连接限定条件或
		 * 类似情况而被等价类拒绝的。我们仍可认为它们与该外键匹配。
		 */
		for (colno = 0; colno < fkinfo->nkeys; colno++)
		{
			EquivalenceClass *ec;
			AttrNumber	con_attno,
						ref_attno;
			Oid			fpeqop;
			ListCell   *lc2;

			ec = match_eclasses_to_foreign_key_col(root, fkinfo, colno);
			/* 如果已获得 EC 匹配，就不要费心查找松散限定条件了 */
			if (ec != NULL)
			{
				fkinfo->nmatched_ec++;
				if (ec->ec_has_const)
					fkinfo->nconst_ec++;
				continue;
			}

			/*
			 * 扫描 joininfo 列表以查找相关子句。任一关系的 joininfo 列表都可以；
			 * 我们使用 con_rel 的。
			 */
			con_attno = fkinfo->conkey[colno];
			ref_attno = fkinfo->confkey[colno];
			fpeqop = InvalidOid;	/* 仅在需要时才查找此值 */

			foreach(lc2, con_rel->joininfo)
			{
				RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc2);
				OpExpr	   *clause = (OpExpr *) rinfo->clause;
				Var		   *leftvar;
				Var		   *rightvar;

				/* 只有二元 OpExpr 值得考虑 */
				if (!IsA(clause, OpExpr) ||
					list_length(clause->args) != 2)
					continue;
				leftvar = (Var *) get_leftop((Expr *) clause);
				rightvar = (Var *) get_rightop((Expr *) clause);

				/* 操作数必须是 Var，可能带有 RelabelType */
				while (leftvar && IsA(leftvar, RelabelType))
					leftvar = (Var *) ((RelabelType *) leftvar)->arg;
				if (!(leftvar && IsA(leftvar, Var)))
					continue;
				while (rightvar && IsA(rightvar, RelabelType))
					rightvar = (Var *) ((RelabelType *) rightvar)->arg;
				if (!(rightvar && IsA(rightvar, Var)))
					continue;

				/* 现在尝试将这些 Var 与当前外键列匹配 */
				if (fkinfo->ref_relid == leftvar->varno &&
					ref_attno == leftvar->varattno &&
					fkinfo->con_relid == rightvar->varno &&
					con_attno == rightvar->varattno)
				{
					/* Var 匹配了，但操作符正确吗？ */
					if (clause->opno == fkinfo->conpfeqop[colno])
					{
						fkinfo->rinfos[colno] = lappend(fkinfo->rinfos[colno],
														rinfo);
						fkinfo->nmatched_ri++;
					}
				}
				else if (fkinfo->ref_relid == rightvar->varno &&
						 ref_attno == rightvar->varattno &&
						 fkinfo->con_relid == leftvar->varno &&
						 con_attno == leftvar->varattno)
				{
					/*
					 * 反向匹配，必须检查交换操作符。如果之前未查找过，现在就查找。
					 * （在最坏情况下，我们可能会在此处执行多次查找，但这需要一个没有
					 * 交换操作符的外键相等操作符，不太可能发生。）
					 */
					if (!OidIsValid(fpeqop))
						fpeqop = get_commutator(fkinfo->conpfeqop[colno]);
					if (clause->opno == fpeqop)
					{
						fkinfo->rinfos[colno] = lappend(fkinfo->rinfos[colno],
														rinfo);
						fkinfo->nmatched_ri++;
					}
				}
			}
			/* 如果找到了任何匹配的松散限定条件，则将该列计为已匹配 */
			if (fkinfo->rinfos[colno])
				fkinfo->nmatched_rcols++;
		}

		/*
		 * 目前，我们丢弃未与查询完全匹配的多列外键。将来我们或许能想出如何
		 * 从中推导出某种估算，届时该检查应放宽为
		 * "if ((fkinfo->nmatched_ec + fkinfo->nmatched_rcols) > 0)"。
		 */
		if ((fkinfo->nmatched_ec + fkinfo->nmatched_rcols) == fkinfo->nkeys)
			newlist = lappend(newlist, fkinfo);
	}
	/* 替换 fkey_list，从而丢弃所有无用的条目 */
	root->fkey_list = newlist;
}


/*****************************************************************************
 *
 * 	 可归并连接与可哈希连接子句检查
 *****************************************************************************/

/*
 * check_mergejoinable
 * 	  如果 restrictinfo 的子句可归并连接，则设置 restrictinfo 中的
 * 	  归并连接信息字段。
 *
 * 	  目前，对于操作符为可归并连接操作符的二元操作符子句，我们支持
 * 	  归并连接。参数可以是任意表达式 --- 只要其中不含易变函数即可。
 */
static void
check_mergejoinable(RestrictInfo *restrictinfo)
{
	Expr	   *clause = restrictinfo->clause;
	Oid			opno;
	Node	   *leftarg;

	if (restrictinfo->pseudoconstant)
		return;
	if (!is_opclause(clause))
		return;
	if (list_length(((OpExpr *) clause)->args) != 2)
		return;

	opno = ((OpExpr *) clause)->opno;
	leftarg = linitial(((OpExpr *) clause)->args);

	if (op_mergejoinable(opno, exprType(leftarg)) &&
		!contain_volatile_functions((Node *) restrictinfo))
		restrictinfo->mergeopfamilies = get_mergejoin_opfamilies(opno);

	/*
	 * 注意：op_mergejoinable 只是一个提示；如果我们无法在任何 btree
	 * 操作符族中找到该操作符，mergeopfamilies 将保持为 NIL，因此该子句
	 * 不会被视为可归并连接。
	 */
}

/*
 * check_hashjoinable
 * 	  如果 restrictinfo 的子句可哈希连接，则设置 restrictinfo 中的
 * 	  哈希连接信息字段。
 *
 * 	  目前，对于操作符为可哈希连接操作符的二元操作符子句，我们支持
 * 	  哈希连接。参数可以是任意表达式 --- 只要其中不含易变函数即可。
 */
static void
check_hashjoinable(RestrictInfo *restrictinfo)
{
	Expr	   *clause = restrictinfo->clause;
	Oid			opno;
	Node	   *leftarg;

	if (restrictinfo->pseudoconstant)
		return;
	if (!is_opclause(clause))
		return;
	if (list_length(((OpExpr *) clause)->args) != 2)
		return;

	opno = ((OpExpr *) clause)->opno;
	leftarg = linitial(((OpExpr *) clause)->args);

	if (op_hashjoinable(opno, exprType(leftarg)) &&
		!contain_volatile_functions((Node *) restrictinfo))
		restrictinfo->hashjoinoperator = opno;
}

/*
 * check_memoizable
 * 	  如果 restrictinfo 的子句适用于 Memoize 节点，则将
 * 	  left_hasheqoperator 和 right_hasheqoperator 设置为缓存期间所需的
 * 	  哈希相等操作符。
 */
static void
check_memoizable(RestrictInfo *restrictinfo)
{
	TypeCacheEntry *typentry;
	Expr	   *clause = restrictinfo->clause;
	Oid			lefttype;
	Oid			righttype;

	if (restrictinfo->pseudoconstant)
		return;
	if (!is_opclause(clause))
		return;
	if (list_length(((OpExpr *) clause)->args) != 2)
		return;

	lefttype = exprType(linitial(((OpExpr *) clause)->args));

	typentry = lookup_type_cache(lefttype, TYPECACHE_HASH_PROC |
								 TYPECACHE_EQ_OPR);

	if (OidIsValid(typentry->hash_proc) && OidIsValid(typentry->eq_opr))
		restrictinfo->left_hasheqoperator = typentry->eq_opr;

	righttype = exprType(lsecond(((OpExpr *) clause)->args));

	/*
	 * 查找右侧类型，除非它与左侧类型相同，此时 typentry 已经指向所需的
	 * TypeCacheEntry。
	 */
	if (lefttype != righttype)
		typentry = lookup_type_cache(righttype, TYPECACHE_HASH_PROC |
									 TYPECACHE_EQ_OPR);

	if (OidIsValid(typentry->hash_proc) && OidIsValid(typentry->eq_opr))
		restrictinfo->right_hasheqoperator = typentry->eq_opr;
}
