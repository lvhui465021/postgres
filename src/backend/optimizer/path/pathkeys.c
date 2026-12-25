/*-------------------------------------------------------------------------
 *
 * pathkeys.c
 * 	  用于匹配和构建路径键（PathKey）的工具函数
 *
 * 关于路径键的性质和用途，参见 src/backend/optimizer/README 中的大量说明。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/path/pathkeys.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/stratnum.h"
#include "catalog/pg_opfamily.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "partitioning/partbounds.h"
#include "rewrite/rewriteManip.h"
#include "utils/lsyscache.h"

/* 是否考虑对 GROUP BY 键重新排序？ */
bool		enable_group_by_reordering = true;

static bool pathkey_is_redundant(PathKey *new_pathkey, List *pathkeys);
static bool matches_boolean_partition_clause(RestrictInfo *rinfo,
											 RelOptInfo *partrel,
											 int partkeycol);
static Var *find_var_for_subquery_tle(RelOptInfo *rel, TargetEntry *tle);
static bool right_merge_direction(PlannerInfo *root, PathKey *pathkey);


/****************************************************************************
 * 		路径键构建与冗余检测
 ****************************************************************************/

/*
 * make_canonical_pathkey
 * 	  根据给定 PathKey 参数，在查询的"规范"（canonical）路径键列表中查找任何
 * 	  预先存在的匹配路径键。如果尚不存在，则创建一个新项。
 *
 * 注意：在完成 EquivalenceClass 合并之前，不得调用此函数。
 */
PathKey *
make_canonical_pathkey(PlannerInfo *root,
					   EquivalenceClass *eclass, Oid opfamily,
					   CompareType cmptype, bool nulls_first)
{
	PathKey    *pk;
	ListCell   *lc;
	MemoryContext oldcontext;

	/* 如果等价类（EC）集合仍可能变化，则无法生成规范路径键 */
	if (!root->ec_merging_done)
		elog(ERROR, "too soon to build canonical pathkeys");

	/* 传入的 eclass 可能不是规范的，因此沿着合并链向上找到顶层 */
	while (eclass->ec_merged)
		eclass = eclass->ec_merged;

	foreach(lc, root->canon_pathkeys)
	{
		pk = (PathKey *) lfirst(lc);
		if (eclass == pk->pk_eclass &&
			opfamily == pk->pk_opfamily &&
			cmptype == pk->pk_cmptype &&
			nulls_first == pk->pk_nulls_first)
			return pk;
	}

	/*
	 * 确保规范路径键在主规划上下文中分配。
	 * 在常规规划中这不是问题，但在 GEQO 中则是必需的。
	 */
	oldcontext = MemoryContextSwitchTo(root->planner_cxt);

	pk = makeNode(PathKey);
	pk->pk_eclass = eclass;
	pk->pk_opfamily = opfamily;
	pk->pk_cmptype = cmptype;
	pk->pk_nulls_first = nulls_first;

	root->canon_pathkeys = lappend(root->canon_pathkeys, pk);

	MemoryContextSwitchTo(oldcontext);

	return pk;
}

/*
 * append_pathkeys
 * 		将 "source" 中所有非冗余的 PathKey 追加到 "target" 末尾，
 * 		并返回更新后的 "target" 列表。
 */
List *
append_pathkeys(List *target, List *source)
{
	ListCell   *lc;

	Assert(target != NIL);

	foreach(lc, source)
	{
		PathKey    *pk = lfirst_node(PathKey, lc);

		if (!pathkey_is_redundant(pk, target))
			target = lappend(target, pk);
	}
	return target;
}

/*
 * pathkey_is_redundant
 * 	   判断某个路径键相对于给定列表中已有的路径键是否冗余？
 *
 * 我们检测两种情形：
 *
 * 1. 如果新路径键的等价类包含常量，并且不位于外连接之下，那么可以忽略它，
 * 不作为排序键。示例：
 * 			SELECT ... WHERE x = 42 ORDER BY x, y;
 * 我们不妨直接按 y 排序。注意，由于操作符族匹配，这在语义上是正确的：
 * 我们知道该等值约束确实会在可能与该等价类配合的任何排序操作符的意义下，
 * 将变量绑定到单一值。这一规则不仅允许我们简化（甚至跳过）显式排序，
 * 而且还能在存在无关紧要的索引列时，将索引排序顺序匹配到查询上。
 *
 * 2. 如果新路径键的等价类与路径键列表中任何现有成员的等价类相同，
 * 那么它是冗余的。示例：
 * 			SELECT ... ORDER BY x, x;
 * 			SELECT ... ORDER BY x, x DESC;
 * 			SELECT ... WHERE x = y ORDER BY x, y;
 * 在所有这些情形中，第二个排序键都无法区分被第一个排序键视为相等的值，
 * 因此没有必要使用它。特别注意，我们不需要比较操作符族（该等价类的所有
 * 操作符族对相等具有相同概念），也不需要比较排序方向。
 *
 * 给定的路径键和列表成员都必须是规范的，此机制才能正常工作，但这没关系，
 * 因为我们不再构建任何非规范路径键。（注意：路径键*列表*为规范的概念
 * 还包含"没有冗余项"这一额外要求，这正是我们在此处检查的内容。）
 *
 * 因为 equivclass.c 机制对每个查询中的任意等价类只形成一份副本，
 * 所以指针比较就足以判断两个规范等价类是否相同。
 */
static bool
pathkey_is_redundant(PathKey *new_pathkey, List *pathkeys)
{
	EquivalenceClass *new_ec = new_pathkey->pk_eclass;
	ListCell   *lc;

	/* 检查等价类（EC）是否包含常量 --- 若是则无条件冗余 */
	if (EC_MUST_BE_REDUNDANT(new_ec))
		return true;

	/* 如果列表中已使用相同的等价类（EC），则冗余 */
	foreach(lc, pathkeys)
	{
		PathKey    *old_pathkey = (PathKey *) lfirst(lc);

		if (new_ec == old_pathkey->pk_eclass)
			return true;
	}

	return false;
}

/*
 * make_pathkey_from_sortinfo
 * 	  根据给定表达式与排序顺序信息创建一个 PathKey。
 * 	  结果始终是一个"规范"PathKey，但可能是冗余的。
 *
 * 如果该 PathKey 是由 SortGroupClause 生成的，sortref 应为该 SortGroupClause
 * 的 SortGroupRef；否则为零。
 *
 * 如果 rel 不为 NULL，它标识我们正在为其考虑路径的特定关系，并表示可以考虑
 * 该关系的子等价类成员。否则忽略子成员。（参见 get_eclass_for_sort_expr
 * 的注释。）
 *
 * 如果为表示排序键需要创建缺失的 EquivalenceClass，则 create_it 为 true。
 * 如果为 false，则在排序键尚不存在于任何 EquivalenceClass 时返回 NULL。
 */
static PathKey *
make_pathkey_from_sortinfo(PlannerInfo *root,
						   Expr *expr,
						   Oid opfamily,
						   Oid opcintype,
						   Oid collation,
						   bool reverse_sort,
						   bool nulls_first,
						   Index sortref,
						   Relids rel,
						   bool create_it)
{
	CompareType cmptype;
	Oid			equality_op;
	List	   *opfamilies;
	EquivalenceClass *eclass;

	cmptype = reverse_sort ? COMPARE_GT : COMPARE_LT;

	/*
	 * EquivalenceClass 需要包含基于可归并连接（mergejoinable）等值操作符的
	 * 操作符族成员资格的操作符族列表，而这些操作符可能属于不止一个操作符族。
	 * 因此我们必须查找该操作符族的等值操作符并获取其成员资格。
	 */
	equality_op = get_opfamily_member_for_cmptype(opfamily,
												  opcintype,
												  opcintype,
												  COMPARE_EQ);
	if (!OidIsValid(equality_op))	/* 不应发生 */
		elog(ERROR, "missing operator %d(%u,%u) in opfamily %u",
			 COMPARE_EQ, opcintype, opcintype, opfamily);
	opfamilies = get_mergejoin_opfamilies(equality_op);
	if (!opfamilies)			/* 必然应该能找到一些 */
		elog(ERROR, "could not find opfamilies for equality operator %u",
			 equality_op);

	/* 现在查找或（可选地）创建匹配的 EquivalenceClass */
	eclass = get_eclass_for_sort_expr(root, expr,
									  opfamilies, opcintype, collation,
									  sortref, rel, create_it);

	/* 如果无等价类且 !create_it，则失败返回 */
	if (!eclass)
		return NULL;

	/* 最后，我们可以查找或创建一个 PathKey 节点 */
	return make_canonical_pathkey(root, eclass, opfamily,
								  cmptype, nulls_first);
}

/*
 * make_pathkey_from_sortop
 * 	  类似于 make_pathkey_from_sortinfo，但基于排序操作符进行工作。
 *
 * 此函数最终应该移除，不过我们需要先重构 SortGroupClause。
 */
static PathKey *
make_pathkey_from_sortop(PlannerInfo *root,
						 Expr *expr,
						 Oid ordering_op,
						 bool reverse_sort,
						 bool nulls_first,
						 Index sortref,
						 bool create_it)
{
	Oid			opfamily,
				opcintype,
				collation;
	CompareType cmptype;

	/* 在 pg_amop 中查找操作符 --- 不应失败 */
	if (!get_ordering_op_properties(ordering_op,
									&opfamily, &opcintype, &cmptype))
		elog(ERROR, "operator %u is not a valid ordering operator",
			 ordering_op);

	/* 由于 SortGroupClause 不携带排序规则，因此查询 expr */
	collation = exprCollation((Node *) expr);

	return make_pathkey_from_sortinfo(root,
									  expr,
									  opfamily,
									  opcintype,
									  collation,
									  reverse_sort,
									  nulls_first,
									  sortref,
									  NULL,
									  create_it);
}


/****************************************************************************
 * 		路径键比较
 ****************************************************************************/

/*
 * compare_pathkeys
 * 	  比较两个路径键列表以查看它们是否等价，如果不等价则判断
 * 	  其中一个是否"优于"另一个。
 *
 * 	  我们假设路径键是规范的，因此可以通过简单的指针比较来检查是否相等。
 */
PathKeysComparison
compare_pathkeys(List *keys1, List *keys2)
{
	ListCell   *key1,
			   *key2;

	/*
	 * 如果传入的是两个完全相同的列表，则快速退出。这主要捕获两者均为 NIL
	 * 的情形，但该情形足够常见，值得做此检查。
	 */
	if (keys1 == keys2)
		return PATHKEYS_EQUAL;

	forboth(key1, keys1, key2, keys2)
	{
		PathKey    *pathkey1 = (PathKey *) lfirst(key1);
		PathKey    *pathkey2 = (PathKey *) lfirst(key2);

		if (pathkey1 != pathkey2)
			return PATHKEYS_DIFFERENT;	/* 无需继续查找 */
	}

	/*
	 * 如果我们只到达了其中一个列表的末尾，那么另一个列表更长，
	 * 因此不是子集。
	 */
	if (key1 != NULL)
		return PATHKEYS_BETTER1;	/* keys1 更长 */
	if (key2 != NULL)
		return PATHKEYS_BETTER2;	/* keys2 更长 */
	return PATHKEYS_EQUAL;
}

/*
 * pathkeys_contained_in
 * 	  compare_pathkeys 的常见特例：我们只想知道 keys2 是否
 * 	  至少与 keys1 一样有序。
 */
bool
pathkeys_contained_in(List *keys1, List *keys2)
{
	switch (compare_pathkeys(keys1, keys2))
	{
		case PATHKEYS_EQUAL:
		case PATHKEYS_BETTER2:
			return true;
		default:
			break;
	}
	return false;
}

/*
 * group_keys_reorder_by_pathkeys
 * 		重新排序 GROUP BY 路径键与子句，以匹配输入路径键。
 *
 * "pathkeys" 是输入路径键列表
 * "*group_pathkeys" 和 "*group_clauses" 是需要重排的路径键和子句列表。
 * 		指针会重定向到新列表，原列表保持不变。
 * "num_groupby_pathkeys" 是要在 "*group_pathkeys" 前多少项中查找
 * 		匹配路径键的数量。
 *
 * 返回具有匹配路径键的 GROUP BY 键数量。
 */
static int
group_keys_reorder_by_pathkeys(List *pathkeys, List **group_pathkeys,
							   List **group_clauses,
							   int num_groupby_pathkeys)
{
	List	   *new_group_pathkeys = NIL,
			   *new_group_clauses = NIL;
	List	   *grouping_pathkeys;
	ListCell   *lc;
	int			n;

	if (pathkeys == NIL || *group_pathkeys == NIL)
		return 0;

	/*
	 * 我们将只在 *group_pathkeys 的前 num_groupby_pathkeys 项内搜索。
	 * 原因是作为 *group_pathkeys 传入的 root->group_pathkeys 同时包含了
	 * 分组路径键和聚合路径键。如果处理聚合路径键，调用
	 * get_sortgroupref_clause_noerr() 可能会得到无效结果，因为它们的
	 * pathkey->pk_eclass->ec_sortref 并不引用查询的目标列表。
	 * 因此，我们为查找操作单独分配一个路径键列表。
	 */
	grouping_pathkeys = list_copy_head(*group_pathkeys, num_groupby_pathkeys);

	/*
	 * 遍历 pathkeys（它决定了输入路径的顺序），查看是否存在匹配的 GROUP BY 键。
	 * 如果找到一个，就将其追加到列表中，并对子句执行同样操作。
	 *
	 * 一旦遇到第一个没有匹配 GROUP BY 键的路径键，其余路径键就都无用，
	 * 无法用于执行分组，因此我们中止循环并忽略剩余路径键。
	 */
	foreach(lc, pathkeys)
	{
		PathKey    *pathkey = (PathKey *) lfirst(lc);
		SortGroupClause *sgc;

		/*
		 * 路径键的构建方式允许直接通过指针比较进行匹配。
		 * 如果找不到匹配的指针，则放弃。如果出于某种原因不存在排序子句引用，
		 * 也同样放弃。
		 */
		if (foreach_current_index(lc) >= num_groupby_pathkeys ||
			!list_member_ptr(grouping_pathkeys, pathkey) ||
			pathkey->pk_eclass->ec_sortref == 0)
			break;

		/*
		 * 自提交 1349d27 起，来自底层节点的路径键可能存在于 root->group_pathkeys
		 * 中，但不在 processed_groupClause 中。因此此处必须小心处理。
		 */
		sgc = get_sortgroupref_clause_noerr(pathkey->pk_eclass->ec_sortref,
											*group_clauses);
		if (!sgc)
			/* 分组子句不覆盖此路径键 */
			break;

		/*
		 * 只要存在关联的路径键，排序分组子句就应具有排序操作符。
		 */
		Assert(OidIsValid(sgc->sortop));

		new_group_pathkeys = lappend(new_group_pathkeys, pathkey);
		new_group_clauses = lappend(new_group_clauses, sgc);
	}

	/* 记录具有匹配 GROUP BY 键的路径键数量 */
	n = list_length(new_group_pathkeys);

	/* 追加剩余的分组路径键（将被视为未排序） */
	*group_pathkeys = list_concat_unique_ptr(new_group_pathkeys,
											 *group_pathkeys);
	*group_clauses = list_concat_unique_ptr(new_group_clauses,
											*group_clauses);

	list_free(grouping_pathkeys);
	return n;
}

/*
 * get_useful_group_keys_orderings
 * 		确定 GROUP BY 键的哪些排序顺序可能值得关注。
 *
 * 返回一个 GroupByOrdering 项的列表，每一项表示 GROUP BY 键的一种
 * 值得关注的顺序。每一项按匹配顺序保存路径键和子句。
 *
 * 函数考虑（并保留）以下 GROUP BY 排序顺序：
 *
 * - 由 preprocess_groupclause() 排好序的 GROUP BY 键，以尽可能匹配目标
 *   ORDER BY 子句；
 * - 重新排序后的 GROUP BY 键，以尽可能匹配 "path" 的排序顺序。
 */
List *
get_useful_group_keys_orderings(PlannerInfo *root, Path *path)
{
	Query	   *parse = root->parse;
	List	   *infos = NIL;
	GroupByOrdering *info;

	List	   *pathkeys = root->group_pathkeys;
	List	   *clauses = root->processed_groupClause;

	/* 始终至少返回原始的路径键/子句 */
	info = makeNode(GroupByOrdering);
	info->pathkeys = pathkeys;
	info->clauses = clauses;
	infos = lappend(infos, info);

	/*
	 * 是否应尝试为分组键生成替代排序顺序？如果不尝试，则只产生查询中
	 * 指定的顺序，即该优化实际上被禁用。
	 */
	if (!enable_group_by_reordering)
		return infos;

	/*
	 * 分组集（grouping sets）有其自身且更复杂的逻辑来决定排序顺序。
	 */
	if (parse->groupingSets)
		return infos;

	/*
	 * 如果路径以某种方式排了序，则尝试重新排列分组键，以尽可能多地匹配
	 * 该路径的顺序。这样借助增量排序，就能以尽可能低的代价获得此排序。
	 */
	if (path->pathkeys &&
		!pathkeys_contained_in(path->pathkeys, root->group_pathkeys))
	{
		int			n;

		n = group_keys_reorder_by_pathkeys(path->pathkeys, &pathkeys, &clauses,
										   root->num_groupby_pathkeys);

		if (n > 0 &&
			(enable_incremental_sort || n == root->num_groupby_pathkeys) &&
			compare_pathkeys(pathkeys, root->group_pathkeys) != PATHKEYS_EQUAL)
		{
			info = makeNode(GroupByOrdering);
			info->pathkeys = pathkeys;
			info->clauses = clauses;

			infos = lappend(infos, info);
		}
	}

#ifdef USE_ASSERT_CHECKING
	{
		GroupByOrdering *pinfo = linitial_node(GroupByOrdering, infos);
		ListCell   *lc;

		/* 测试各 info 结构体的一致性 */
		for_each_from(lc, infos, 1)
		{
			ListCell   *lc1,
					   *lc2;

			info = lfirst_node(GroupByOrdering, lc);

			Assert(list_length(info->clauses) == list_length(pinfo->clauses));
			Assert(list_length(info->pathkeys) == list_length(pinfo->pathkeys));
			Assert(list_difference(info->clauses, pinfo->clauses) == NIL);
			Assert(list_difference_ptr(info->pathkeys, pinfo->pathkeys) == NIL);

			forboth(lc1, info->clauses, lc2, info->pathkeys)
			{
				SortGroupClause *sgc = lfirst_node(SortGroupClause, lc1);
				PathKey    *pk = lfirst_node(PathKey, lc2);

				Assert(pk->pk_eclass->ec_sortref == sgc->tleSortGroupRef);
			}
		}
	}
#endif
	return infos;
}

/*
 * pathkeys_count_contained_in
 *    与 pathkeys_contained_in 相同，但还会设置 keys1 与 keys2 最长
 *    公共前缀的长度。
 */
bool
pathkeys_count_contained_in(List *keys1, List *keys2, int *n_common)
{
	int			n = 0;
	ListCell   *key1,
			   *key2;

	/*
	 * 看是否可以避免遍历两个列表。在最坏情况测试中，该优化可为规划时间
	 * 节省数个百分点。
	 */
	if (keys1 == keys2)
	{
		*n_common = list_length(keys1);
		return true;
	}
	else if (keys1 == NIL)
	{
		*n_common = 0;
		return true;
	}
	else if (keys2 == NIL)
	{
		*n_common = 0;
		return false;
	}

	/*
	 * 如果两个列表均非空，则同时遍历两者以找出共有多少个元素。
	 */
	forboth(key1, keys1, key2, keys2)
	{
		PathKey    *pathkey1 = (PathKey *) lfirst(key1);
		PathKey    *pathkey2 = (PathKey *) lfirst(key2);

		if (pathkey1 != pathkey2)
		{
			*n_common = n;
			return false;
		}
		n++;
	}

	/* 如果结束时为空值，则说明我们已处理完整个列表。 */
	*n_common = n;
	return (key1 == NULL);
}

/*
 * get_cheapest_path_for_pathkeys
 * 	  查找满足给定路径键与参数化条件，并且在需要时具备并行安全性的
 * 	  代价最低路径（按指定准则）。
 * 	  如果没有此类路径，则返回 NULL。
 *
 * "paths" 是全部生成同一关系的候选路径列表
 * "pathkeys" 表示要求的排序顺序（规范形式！）
 * "required_outer" 表示参数化路径允许的外层关系
 * "cost_criterion" 为 STARTUP_COST 或 TOTAL_COST
 * "require_parallel_safe" 使我们仅考虑并行安全路径
 */
Path *
get_cheapest_path_for_pathkeys(List *paths, List *pathkeys,
							   Relids required_outer,
							   CostSelector cost_criterion,
							   bool require_parallel_safe)
{
	Path	   *matched_path = NULL;
	ListCell   *l;

	foreach(l, paths)
	{
		Path	   *path = (Path *) lfirst(l);

		/* 如果需要，拒绝非并行安全的路径 */
		if (require_parallel_safe && !path->parallel_safe)
			continue;

		/*
		 * 由于代价比较比路径键比较便宜得多，因此先做代价比较。
		 * （XXX 这点现在还成立吗？）
		 */
		if (matched_path != NULL &&
			compare_path_costs(matched_path, path, cost_criterion) <= 0)
			continue;

		if (pathkeys_contained_in(pathkeys, path->pathkeys) &&
			bms_is_subset(PATH_REQ_OUTER(path), required_outer))
			matched_path = path;
	}
	return matched_path;
}

/*
 * get_cheapest_fractional_path_for_pathkeys
 * 	  查找满足给定路径键与参数化条件的（用于检索全部元组中指定比例的）
 * 	  代价最低路径。
 * 	  如果没有此类路径，则返回 NULL。
 *
 * 关于 fraction 参数的含义，参见 compare_fractional_path_costs()。
 *
 * "paths" 是全部生成同一关系的候选路径列表
 * "pathkeys" 表示要求的排序顺序（规范形式！）
 * "required_outer" 表示参数化路径允许的外层关系
 * "fraction" 是预期检索的总元组比例
 */
Path *
get_cheapest_fractional_path_for_pathkeys(List *paths,
										  List *pathkeys,
										  Relids required_outer,
										  double fraction)
{
	Path	   *matched_path = NULL;
	ListCell   *l;

	foreach(l, paths)
	{
		Path	   *path = (Path *) lfirst(l);

		/*
		 * 由于代价比较比路径键比较便宜得多，因此先做代价比较。
		 * （XXX 这点现在还成立吗？）
		 */
		if (matched_path != NULL &&
			compare_fractional_path_costs(matched_path, path, fraction) <= 0)
			continue;

		if (pathkeys_contained_in(pathkeys, path->pathkeys) &&
			bms_is_subset(PATH_REQ_OUTER(path), required_outer))
			matched_path = path;
	}
	return matched_path;
}


/*
 * get_cheapest_parallel_safe_total_inner
 * 	  查找总代价最低的无参数化并行安全路径。
 */
Path *
get_cheapest_parallel_safe_total_inner(List *paths)
{
	ListCell   *l;

	foreach(l, paths)
	{
		Path	   *innerpath = (Path *) lfirst(l);

		if (innerpath->parallel_safe &&
			bms_is_empty(PATH_REQ_OUTER(innerpath)))
			return innerpath;
	}

	return NULL;
}

/****************************************************************************
 * 		新路径键构建
 ****************************************************************************/

/*
 * build_index_pathkeys
 * 	  构建描述使用给定索引进行索引扫描时所产生排序顺序的路径键列表。
 * 	  （注意，无序索引不会产生任何排序顺序，因此返回 NIL。）
 *
 * 如果 "scandir" 为 BackwardScanDirection，则构建表示反向扫描该索引的路径键。
 *
 * 我们仅遍历覆盖索引的键列，因为非键列不影响索引排序。结果是规范的，
 * 即已移除冗余路径键；因此结果中的项数可能少于索引的键列数。
 *
 * 提前停止的另一个原因是我们可能能够判断出某个索引列的排序顺序对当前查询
 * 没有意义。不过，该测试仅基于 EquivalenceClass 是否存在，而不基于在路径键
 * 列表中的位置，因此并不完整。调用者应调用 truncate_useless_pathkeys() 以
 * 进一步移除可能无用的路径键。
 */
List *
build_index_pathkeys(PlannerInfo *root,
					 IndexOptInfo *index,
					 ScanDirection scandir)
{
	List	   *retval = NIL;
	ListCell   *lc;
	int			i;

	if (index->sortopfamily == NULL)
		return NIL;				/* 不可排序索引 */

	i = 0;
	foreach(lc, index->indextlist)
	{
		TargetEntry *indextle = (TargetEntry *) lfirst(lc);
		Expr	   *indexkey;
		bool		reverse_sort;
		bool		nulls_first;
		PathKey    *cpathkey;

		/*
		 * INCLUDE 列在索引中无序存储，因此不支持有序索引扫描。
		 */
		if (i >= index->nkeycolumns)
			break;

		/* 我们假设无需对目标列表项做拷贝 */
		indexkey = indextle->expr;

		if (ScanDirectionIsBackward(scandir))
		{
			reverse_sort = !index->reverse_sort[i];
			nulls_first = !index->nulls_first[i];
		}
		else
		{
			reverse_sort = index->reverse_sort[i];
			nulls_first = index->nulls_first[i];
		}

		/*
		 * 好的，尝试为此排序键构建规范路径键。
		 */
		cpathkey = make_pathkey_from_sortinfo(root,
											  indexkey,
											  index->sortopfamily[i],
											  index->opcintype[i],
											  index->indexcollations[i],
											  reverse_sort,
											  nulls_first,
											  0,
											  index->rel->relids,
											  false);

		if (cpathkey)
		{
			/*
			 * 我们在某个 EquivalenceClass 中找到了该排序键，因此它与当前查询相关。
			 * 除非它是冗余的，否则将其添加到列表中。
			 */
			if (!pathkey_is_redundant(cpathkey, retval))
				retval = lappend(retval, cpathkey);
		}
		else
		{
			/*
			 * 即使布尔索引键未出现在 EquivalenceClass 中，它们也可能是冗余的，
			 * 因为我们对布尔等值条件做了特殊处理 --- 参见
			 * indexcol_is_bool_constant_for_query() 的注释。如果适用该情况，
			 * 我们可以继续检查低序索引列。否则，该排序键对当前查询不是值得关注的
			 * 排序顺序，因此我们应停止考虑索引列；任何低序排序键也不会有用。
			 */
			if (!indexcol_is_bool_constant_for_query(root, index, i))
				break;
		}

		i++;
	}

	return retval;
}

/*
 * partkey_is_bool_constant_for_query
 *
 * 如果某个分区键列被查询的 WHERE 条件约束为常量值，那么它在排序顺序
 * 考量中无关紧要。通常这意味着我们有约束子句 WHERE partkeycol = constant，
 * 它会转化为包含常量的 EquivalenceClass，并被 build_partition_pathkeys()
 * 识别为冗余。但如果分区键列是布尔变量（或表达式），我们就不会看到这样的
 * WHERE 子句，因为表达式预处理会将其简化为 "WHERE partkeycol" 或
 * "WHERE NOT partkeycol"。因此我们不会有匹配的 EquivalenceClass（除非查询
 * 还包含 "ORDER BY partkeycol"）。为了让此类情形与非布尔值表现一致，
 * 提供此函数来检测指定的分区键列是否匹配某个布尔约束子句。
 */
static bool
partkey_is_bool_constant_for_query(RelOptInfo *partrel, int partkeycol)
{
	PartitionScheme partscheme = partrel->part_scheme;
	ListCell   *lc;

	/*
	 * 如果分区键不是布尔类型，则不可能匹配。
	 *
	 * 分区目前只能使用内置访问方法（AM），因此检查内置布尔操作符族就足够了。
	 */
	if (!IsBuiltinBooleanOpfamily(partscheme->partopfamily[partkeycol]))
		return false;

	/* 检查分区关系的每条约束子句 */
	foreach(lc, partrel->baserestrictinfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		/* 忽略伪常量限定条件，它们不会匹配 */
		if (rinfo->pseudoconstant)
			continue;

		/* 查看是否能将该子句的表达式匹配到分区键列 */
		if (matches_boolean_partition_clause(rinfo, partrel, partkeycol))
			return true;
	}

	return false;
}

/*
 * matches_boolean_partition_clause
 * 		判断 rinfo 描述的布尔子句是否匹配 partrel 的第 partkeycol 个
 * 		分区键列。
 *
 * "匹配"既可以是精确匹配（等价于 partkey = true），
 * 也可以是精确匹配外层的 NOT（等价于 partkey = false）。
 */
static bool
matches_boolean_partition_clause(RestrictInfo *rinfo,
								 RelOptInfo *partrel, int partkeycol)
{
	Node	   *clause = (Node *) rinfo->clause;
	Node	   *partexpr = (Node *) linitial(partrel->partexprs[partkeycol]);

	/* 直接匹配？ */
	if (equal(partexpr, clause))
		return true;
	/* NOT 子句？ */
	else if (is_notclause(clause))
	{
		Node	   *arg = (Node *) get_notclausearg((Expr *) clause);

		if (equal(partexpr, arg))
			return true;
	}

	return false;
}

/*
 * build_partition_pathkeys
 * 	  构建路径键列表，描述 partrel 的分区在按 scandir 指定的正向或
 * 	  反向扫描下所产生的排序顺序。
 *
 * 调用者必须已检查过分区是否恰当有序（由 partitions_are_ordered() 检测）。
 *
 * 如果仅针对分区键的某个前缀构建了路径键，则将 *partialkeys 设为 true；
 * 如果路径键包含分区键的所有列，则设为 false。
 */
List *
build_partition_pathkeys(PlannerInfo *root, RelOptInfo *partrel,
						 ScanDirection scandir, bool *partialkeys)
{
	List	   *retval = NIL;
	PartitionScheme partscheme = partrel->part_scheme;
	int			i;

	Assert(partscheme != NULL);
	Assert(partitions_are_ordered(partrel->boundinfo, partrel->live_parts));
	/* 目前，我们只能处理基关系（baserel） */
	Assert(IS_SIMPLE_REL(partrel));

	for (i = 0; i < partscheme->partnatts; i++)
	{
		PathKey    *cpathkey;
		Expr	   *keyCol = (Expr *) linitial(partrel->partexprs[i]);

		/*
		 * 尝试为此分区键构建规范路径键。
		 *
		 * 我们假设 PartitionDesc 将任何 NULL 分区列在最后，因此我们把该扫描
		 * 视为类似 NULLS LAST 索引：仅在反向扫描时设置 nulls_first。
		 */
		cpathkey = make_pathkey_from_sortinfo(root,
											  keyCol,
											  partscheme->partopfamily[i],
											  partscheme->partopcintype[i],
											  partscheme->partcollation[i],
											  ScanDirectionIsBackward(scandir),
											  ScanDirectionIsBackward(scandir),
											  0,
											  partrel->relids,
											  false);


		if (cpathkey)
		{
			/*
			 * 我们在某个 EquivalenceClass 中找到了该排序键，因此它与当前查询相关。
			 * 除非它是冗余的，否则将其添加到列表中。
			 */
			if (!pathkey_is_redundant(cpathkey, retval))
				retval = lappend(retval, cpathkey);
		}
		else
		{
			/*
			 * 即使布尔分区键未出现在 EquivalenceClass 中，它们也可能是冗余的，
			 * 因为我们对布尔等值条件做了特殊处理 --- 参见
			 * partkey_is_bool_constant_for_query() 的注释。如果适用该情况，
			 * 我们可以继续检查低序分区键。否则，该排序键对当前查询不是值得关注的
			 * 排序顺序，因此我们应停止考虑分区列；任何低序排序键也不会有用。
			 */
			if (!partkey_is_bool_constant_for_query(partrel, i))
			{
				*partialkeys = true;
				return retval;
			}
		}
	}

	*partialkeys = false;
	return retval;
}

/*
 * build_expression_pathkey
 * 	  构建描述使用给定排序操作符按单个表达式排序的路径键列表。
 *
 * expr 和 rel 的含义与 make_pathkey_from_sortinfo 相同。
 * 我们假设采用该操作符的默认排序顺序来推导其他参数。
 *
 * 与 make_pathkey_from_sortinfo 类似，如果 create_it 为 false 且表达式
 * 尚未出现在任何 EquivalenceClass 中，则结果为 NIL。
 */
List *
build_expression_pathkey(PlannerInfo *root,
						 Expr *expr,
						 Oid opno,
						 Relids rel,
						 bool create_it)
{
	List	   *pathkeys;
	Oid			opfamily,
				opcintype;
	CompareType cmptype;
	PathKey    *cpathkey;

	/* 在 pg_amop 中查找操作符 --- 不应失败 */
	if (!get_ordering_op_properties(opno,
									&opfamily, &opcintype, &cmptype))
		elog(ERROR, "operator %u is not a valid ordering operator",
			 opno);

	cpathkey = make_pathkey_from_sortinfo(root,
										  expr,
										  opfamily,
										  opcintype,
										  exprCollation((Node *) expr),
										  (cmptype == COMPARE_GT),
										  (cmptype == COMPARE_GT),
										  0,
										  rel,
										  create_it);

	if (cpathkey)
		pathkeys = list_make1(cpathkey);
	else
		pathkeys = NIL;

	return pathkeys;
}

/*
 * convert_subquery_pathkeys
 * 	  构建路径键列表，以外层查询的术语描述子查询结果的排序顺序。
 * 	  这本质上是一项转换任务。
 *
 * "rel"：外层查询中对应子查询关系的 RelOptInfo。
 * "subquery_pathkeys"：子查询的输出路径键（以子查询自身术语表示）。
 * "subquery_tlist"：子查询的输出目标列表（以子查询自身术语表示）。
 *
 * 我们有意不在此处调用 truncate_useless_pathkeys()，因为在有些情况下
 * 看到子查询的原始顺序是有帮助的。例如，如果它返回 ORDER BY x DESC，
 * 这可能促使我们构建使用 DESC 顺序而非 ASC 顺序的归并连接；而
 * right_merge_direction 启发式规则会把这些信息丢弃掉。
 */
List *
convert_subquery_pathkeys(PlannerInfo *root, RelOptInfo *rel,
						  List *subquery_pathkeys,
						  List *subquery_tlist)
{
	List	   *retval = NIL;
	int			retvallen = 0;
	int			outer_query_keys = list_length(root->query_pathkeys);
	ListCell   *i;

	foreach(i, subquery_pathkeys)
	{
		PathKey    *sub_pathkey = (PathKey *) lfirst(i);
		EquivalenceClass *sub_eclass = sub_pathkey->pk_eclass;
		PathKey    *best_pathkey = NULL;

		if (sub_eclass->ec_has_volatile)
		{
			/*
			 * 如果 sub_pathkey 的 EquivalenceClass 是易失的（volatile），那么它一定
			 * 来自 ORDER BY 子句，我们必须将其匹配到同一个目标列表项。
			 */
			TargetEntry *tle;
			Var		   *outer_var;

			if (sub_eclass->ec_sortref == 0)	/* 不可能发生 */
				elog(ERROR, "volatile EquivalenceClass has no sortref");
			tle = get_sortgroupref_tle(sub_eclass->ec_sortref, subquery_tlist);
			Assert(tle);
			/* 该目标列表项（TLE）对外层查询是否实际可见？ */
			outer_var = find_var_for_subquery_tle(rel, tle);
			if (outer_var)
			{
				/* 我们可以表示此 sub_pathkey */
				EquivalenceMember *sub_member;
				EquivalenceClass *outer_ec;

				Assert(list_length(sub_eclass->ec_members) == 1);
				sub_member = (EquivalenceMember *) linitial(sub_eclass->ec_members);

				/*
				 * 注意：引用易失子等价类时将 sortref 设为 0 看起来可能有点奇怪。
				 * 不过，该表达式在外层查询中*并非*易失的：它只是一个引用子查询所输出值的
				 * Var。（换言之，外层查询本身不会重新执行该易失表达式。）因此这样做是安全的。
				 */
				outer_ec =
					get_eclass_for_sort_expr(root,
											 (Expr *) outer_var,
											 sub_eclass->ec_opfamilies,
											 sub_member->em_datatype,
											 sub_eclass->ec_collation,
											 0,
											 rel->relids,
											 false);

				/*
				 * 如果我们找不到匹配的等价类（EC），则该子路径键对外层查询不值得关注
				 */
				if (outer_ec)
					best_pathkey =
						make_canonical_pathkey(root,
											   outer_ec,
											   sub_pathkey->pk_opfamily,
											   sub_pathkey->pk_cmptype,
											   sub_pathkey->pk_nulls_first);
			}
		}
		else
		{
			/*
			 * 否则，sub_pathkey 的 EquivalenceClass 可能包含多个元素（表示已知多个项
			 * 实际上相等）。每个元素可能匹配零个、一个或多个对外层查询可见的输出列。
			 * 这意味着在外层查询上下文中，该 sub_pathkey 可能有多种表示方式。
			 * 理想情况下，我们会生成全部表示并将它们都放入外层查询的一个等价类（EC）中，
			 * 从而将等值知识向上传播到外层查询。目前我们还不能这样做，因为调用此处时
			 * 外层查询的 EquivalenceClass 已经冻结。作为替代，我们优先选择"得分"最高
			 * 的那个（等价类对等成员数量，如果匹配外层 query_pathkeys 则再加一）。
			 * 它最有可能在外层查询中派上用场。
			 */
			int			best_score = -1;
			ListCell   *j;

			/* 此处忽略子成员 */
			foreach(j, sub_eclass->ec_members)
			{
				EquivalenceMember *sub_member = (EquivalenceMember *) lfirst(j);
				Expr	   *sub_expr = sub_member->em_expr;
				Oid			sub_expr_type = sub_member->em_datatype;
				Oid			sub_expr_coll = sub_eclass->ec_collation;
				ListCell   *k;

				/* ec_members 中不应存在子成员 */
				Assert(!sub_member->em_is_child);

				foreach(k, subquery_tlist)
				{
					TargetEntry *tle = (TargetEntry *) lfirst(k);
					Var		   *outer_var;
					Expr	   *tle_expr;
					EquivalenceClass *outer_ec;
					PathKey    *outer_pk;
					int			score;

					/* 该目标列表项（TLE）对外层查询是否实际可见？ */
					outer_var = find_var_for_subquery_tle(rel, tle);
					if (!outer_var)
						continue;

					/*
					 * 如果目标列表项在经过排序键规范化后匹配，即视为匹配。
					 * 这是必需的，因为 sub_expr 也经历过相同的处理过程。
					 */
					tle_expr = canonicalize_ec_expression(tle->expr,
														  sub_expr_type,
														  sub_expr_coll);
					if (!equal(tle_expr, sub_expr))
						continue;

					/* 查看该 TLE 是否有匹配的等价类（EC） */
					outer_ec = get_eclass_for_sort_expr(root,
														(Expr *) outer_var,
														sub_eclass->ec_opfamilies,
														sub_expr_type,
														sub_expr_coll,
														0,
														rel->relids,
														false);

					/*
					 * 如果我们找不到匹配的等价类（EC），则此子路径键对外层查询不值得关注
					 */
					if (!outer_ec)
						continue;

					outer_pk = make_canonical_pathkey(root,
													  outer_ec,
													  sub_pathkey->pk_opfamily,
													  sub_pathkey->pk_cmptype,
													  sub_pathkey->pk_nulls_first);
					/* score = 等价类对等成员的数量 */
					score = list_length(outer_ec->ec_members) - 1;
					/* 如果匹配对应的 query_pathkeys 项，则 +1 */
					if (retvallen < outer_query_keys &&
						list_nth(root->query_pathkeys, retvallen) == outer_pk)
						score++;
					if (score > best_score)
					{
						best_pathkey = outer_pk;
						best_score = score;
					}
				}
			}
		}

		/*
		 * 如果我们找不到该 sub_pathkey 的表示方式，就结束了
		 * （它右侧的那些也无法使用）。
		 */
		if (!best_pathkey)
			break;

		/*
		 * 消除冗余排序信息；如果外层查询将子查询键等价起来，就可能发生这种情况...
		 */
		if (!pathkey_is_redundant(best_pathkey, retval))
		{
			retval = lappend(retval, best_pathkey);
			retvallen++;
		}
	}

	return retval;
}

/*
 * find_var_for_subquery_tle
 *
 * 如果给定的子查询目标列表项将由该子查询的扫描节点输出，则返回一个引用它的
 * Var，否则返回 NULL。
 *
 * 我们需要此函数以确保不返回描述在子查询扫描层之上不可用值的路径键。
 */
static Var *
find_var_for_subquery_tle(RelOptInfo *rel, TargetEntry *tle)
{
	ListCell   *lc;

	/* 如果 TLE 是 resjunk，它显然对外层查询不可见 */
	if (tle->resjunk)
		return NULL;

	/* 搜索关系的目标列表以查看它将返回什么 */
	foreach(lc, rel->reltarget->exprs)
	{
		Var		   *var = (Var *) lfirst(lc);

		/* 忽略占位符 */
		if (!IsA(var, Var))
			continue;
		Assert(var->varno == rel->relid);

		/* 如果找到引用此 TLE 的 Var，就可以返回 */
		if (var->varattno == tle->resno)
			return copyObject(var); /* 为安全起见做一个拷贝 */
	}
	return NULL;
}

/*
 * build_join_pathkeys
 * 	  构建由归并连接或嵌套循环连接构造的连接关系的路径键。
 * 	  这通常与外层路径的路径键相同。
 *
 * 	  例外：在 FULL、RIGHT 或 RIGHT_ANTI 连接中，我们不能把结果视为
 * 	  拥有外层路径的路径键，因为空值左侧行可能在随机位置插入。
 * 	  必须将其视为未排序。
 *
 * 	  我们会截断掉对更高层连接无意义的任何路径键。
 *
 * "joinrel" 是正在为其形成路径的连接关系
 * "jointype" 是连接类型（inner、left、full 等）
 * "outer_pathkeys" 是当前外层路径的路径键列表
 *
 * 返回新路径键列表。
 */
List *
build_join_pathkeys(PlannerInfo *root,
					RelOptInfo *joinrel,
					JoinType jointype,
					List *outer_pathkeys)
{
	/* RIGHT_SEMI 不应进入此处 */
	Assert(jointype != JOIN_RIGHT_SEMI);

	if (jointype == JOIN_FULL ||
		jointype == JOIN_RIGHT ||
		jointype == JOIN_RIGHT_ANTI)
		return NIL;

	/*
	 * 这段代码过去相当复杂，但现在所有路径键子列表在创建时就已是规范化的，
	 * 我们在这里什么也不用做了！
	 *
	 * 不过，我们确实需要截断路径键列表，因为它可能包含对形成当前 joinrel
	 * 有用但对更高层没有意义的路径键。
	 */
	return truncate_useless_pathkeys(root, joinrel, outer_pathkeys);
}

/****************************************************************************
 * 		路径键与排序子句
 ****************************************************************************/

/*
 * make_pathkeys_for_sortclauses
 * 		生成一个路径键列表，表示由一组 SortGroupClause 指定的排序顺序
 *
 * 得到的 PathKey 始终处于规范形式。（实际上，现在已没有任何代码会创建
 * 非规范 PathKey 了。）
 *
 * "sortclauses" 是 SortGroupClause 节点列表
 * "tlist" 是用于查找所引用目标列表项的目标列表
 */
List *
make_pathkeys_for_sortclauses(PlannerInfo *root,
							  List *sortclauses,
							  List *tlist)
{
	List	   *result;
	bool		sortable;

	result = make_pathkeys_for_sortclauses_extended(root,
													&sortclauses,
													tlist,
													false,
													false,
													&sortable,
													false);
	/* 并非所有子句都可排序属于调用者错误 */
	Assert(sortable);
	return result;
}

/*
 * make_pathkeys_for_sortclauses_extended
 * 		生成一个路径键列表，表示由一组 SortGroupClause 指定的排序顺序
 *
 * make_pathkeys_for_sortclauses 的注释在这里同样适用。此外：
 *
 * 如果 remove_redundant 为 true，则任何被发现会产生冗余路径键的排序子句
 * 都会从 sortclauses 列表中移除（因此在此版本中必须按引用传递）。
 *
 * 如果 remove_group_rtindex 为 true，则我们需要在为排序表达式生成 PathKey
 * 之前移除其中分组步骤的 RT 索引。
 *
 * 如果所有排序子句实际上都可排序，则 *sortable 被设为 true。如果有任何子句
 * 不可排序，则除将 *sortable 设为 false 外将其忽略。（在这种情况下，输出的
 * 路径键列表其实并不有用。不过我们仍然会处理整个 sortclauses 列表，因为移除
 * 任何可通过等价类逻辑证明为冗余的子句仍然是有效的。即使这种情况下我们必须
 * 使用哈希，也不妨避免对冗余列做哈希。）
 *
 * 如果 set_ec_sortref 为 true，则在路径键的 EquivalenceClass 尚未初始化时
 * 设置其 ec_sortref 值。
 */
List *
make_pathkeys_for_sortclauses_extended(PlannerInfo *root,
									   List **sortclauses,
									   List *tlist,
									   bool remove_redundant,
									   bool remove_group_rtindex,
									   bool *sortable,
									   bool set_ec_sortref)
{
	List	   *pathkeys = NIL;
	ListCell   *l;

	*sortable = true;
	foreach(l, *sortclauses)
	{
		SortGroupClause *sortcl = (SortGroupClause *) lfirst(l);
		Expr	   *sortkey;
		PathKey    *pathkey;

		sortkey = (Expr *) get_sortgroupclause_expr(sortcl, tlist);
		if (!OidIsValid(sortcl->sortop))
		{
			*sortable = false;
			continue;
		}
		if (remove_group_rtindex)
		{
			Assert(root->group_rtindex > 0);
			sortkey = (Expr *)
				remove_nulling_relids((Node *) sortkey,
									  bms_make_singleton(root->group_rtindex),
									  NULL);
		}
		pathkey = make_pathkey_from_sortop(root,
										   sortkey,
										   sortcl->sortop,
										   sortcl->reverse_sort,
										   sortcl->nulls_first,
										   sortcl->tleSortGroupRef,
										   true);
		if (pathkey->pk_eclass->ec_sortref == 0 && set_ec_sortref)
		{
			/*
			 * 如果 sortref 尚未设置，则将其拷贝进去。当该 EquivalenceClass 是从
			 * WHERE 子句构造而来时（即它根本没有目标列表引用），可能出现这种情况。
			 */
			pathkey->pk_eclass->ec_sortref = sortcl->tleSortGroupRef;
		}

		/* 规范形式会消除冗余的排序键 */
		if (!pathkey_is_redundant(pathkey, pathkeys))
			pathkeys = lappend(pathkeys, pathkey);
		else if (remove_redundant)
			*sortclauses = foreach_delete_current(*sortclauses, l);
	}
	return pathkeys;
}

/****************************************************************************
 * 		路径键与归并子句
 ****************************************************************************/

/*
 * initialize_mergeclause_eclasses
 * 		在归并子句的 RestrictInfo 中设置 EquivalenceClass 链接。
 *
 * RestrictInfo 包含一些字段，我们可以在其中缓存指向归并子句左右输入
 * EquivalenceClass 的指针。（如果归并子句是真正的等价子句，两者将是同一个
 * EquivalenceClass；否则不是。）如果该归并子句既用于生成 EquivalenceClass，
 * 或者派生自 EquivalenceClass，那么设置 left_ec 和 right_ec 成员很容易 ---
 * 否则应调用此函数来设置它们。必要时我们将创建新的 EquivalenceClass 来表示
 * 归并子句的左右两侧。
 *
 * 注意此函数在等价类（EC）合并完成之前调用，因此链接不一定指向规范 EC。
 * 在真正使用这些链接之前，必须调用 update_mergeclause_eclasses 以确保它们
 * 已更新为指向规范 EC。
 */
void
initialize_mergeclause_eclasses(PlannerInfo *root, RestrictInfo *restrictinfo)
{
	Expr	   *clause = restrictinfo->clause;
	Oid			lefttype,
				righttype;

	/* 应该是归并子句 ... */
	Assert(restrictinfo->mergeopfamilies != NIL);
	/* ... 且链接尚未设置 */
	Assert(restrictinfo->left_ec == NULL);
	Assert(restrictinfo->right_ec == NULL);

	/* 需要操作符声明的输入类型 */
	op_input_types(((OpExpr *) clause)->opno, &lefttype, &righttype);

	/* 为每一侧查找或创建匹配的 EquivalenceClass */
	restrictinfo->left_ec =
		get_eclass_for_sort_expr(root,
								 (Expr *) get_leftop(clause),
								 restrictinfo->mergeopfamilies,
								 lefttype,
								 ((OpExpr *) clause)->inputcollid,
								 0,
								 NULL,
								 true);
	restrictinfo->right_ec =
		get_eclass_for_sort_expr(root,
								 (Expr *) get_rightop(clause),
								 restrictinfo->mergeopfamilies,
								 righttype,
								 ((OpExpr *) clause)->inputcollid,
								 0,
								 NULL,
								 true);
}

/*
 * update_mergeclause_eclasses
 * 		使归并子句 RestrictInfo 中缓存的 EquivalenceClass 链接生效。
 *
 * 这些指针应该已由 process_equivalence 或 initialize_mergeclause_eclasses
 * 设置，但它们可能指向了后来发生合并的非规范 EC。若是如此，则沿合并链向上
 * 追踪至规范合并父节点。
 */
void
update_mergeclause_eclasses(PlannerInfo *root, RestrictInfo *restrictinfo)
{
	/* 应该是归并子句 ... */
	Assert(restrictinfo->mergeopfamilies != NIL);
	/* ... 且指针已设置 */
	Assert(restrictinfo->left_ec != NULL);
	Assert(restrictinfo->right_ec != NULL);

	/* 根据需要沿链向上追踪至顶层 */
	while (restrictinfo->left_ec->ec_merged)
		restrictinfo->left_ec = restrictinfo->left_ec->ec_merged;
	while (restrictinfo->right_ec->ec_merged)
		restrictinfo->right_ec = restrictinfo->right_ec->ec_merged;
}

/*
 * find_mergeclauses_for_outer_pathkeys
 * 	  此例程尝试查找可与连接外层关系的指定排序顺序配合使用的归并子句列表。
 * 	  如果成功，则返回一个归并子句列表。
 *
 * "pathkeys" 是显示外层关系路径排序顺序的路径键列表。
 * "restrictinfos" 是待形成连接关系的可归并连接约束子句列表，没有特定顺序。
 *
 * 必须（通过 outer_is_left）标记这些 restrictinfos，以指明每条子句的哪一侧
 * 与当前外层路径相关联。（参见 select_mergejoin_clauses()）
 *
 * 如果无法执行归并，则结果为 NIL；否则为可用的最大归并子句列表
 * （表示为其 RestrictInfo 节点列表）。
 * 列表按执行要求排好序以匹配路径键。
 */
List *
find_mergeclauses_for_outer_pathkeys(PlannerInfo *root,
									 List *pathkeys,
									 List *restrictinfos)
{
	List	   *mergeclauses = NIL;
	ListCell   *i;

	/* 确保已在子句中缓存了等价类 */
	foreach(i, restrictinfos)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(i);

		update_mergeclause_eclasses(root, rinfo);
	}

	foreach(i, pathkeys)
	{
		PathKey    *pathkey = (PathKey *) lfirst(i);
		EquivalenceClass *pathkey_ec = pathkey->pk_eclass;
		List	   *matched_restrictinfos = NIL;
		ListCell   *j;

		/*----------
		 * 如果归并连接子句具有相同的 EC，则它与某个路径键匹配。
		 * 如果有多个匹配子句，则全部取用。在普通内连接场景中，我们预期只有一个
		 * 匹配项，因为等价类处理会移除所有冗余的归并子句。但在外连接场景中，可能
		 * 有多个匹配项。示例：
		 *
		 * 	select * from a full join b
		 * 		on a.v1 = b.v1 and a.v2 = b.v2 and a.v1 = b.v2;
		 *
		 * 给定路径键 ({a.v1}, {a.v2})，可以返回全部三条子句（顺序为 a.v1=b.v1、
		 * a.v1=b.v2、a.v2=b.v2），而且实际上我们*必须*这样做，否则将无法形成
		 * 有效计划。
		 *
		 * 我们预期给定的路径键列表是规范的，这意味着没有两个成员具有相同的 EC，
		 * 因此这段代码不可能将同一条归并子句两次放入结果列表。
		 *
		 * 多个匹配子句在内侧可能具有不同的 EC，这种情况下我们将它们放入结果的顺序
		 * 会影响内层输入关系所要求的路径键。不过，此例程没有任何关于哪种顺序最佳的
		 * 信息，所以我们不为此操心。
		 *
		 * 所选的归并连接子句也可能为内侧产生非规范的路径键顺序，即我们可能选到按
		 * b.v1、b.v2、b.v1 顺序引用的子句。这本身并无害，尽管它表明这些子句存在
		 * 部分冗余。由于替代方案是省略归并连接子句并因此可能完全无法生成计划，
		 * 我们接受这一现象。make_inner_pathkeys_for_merge() 在构建内层路径键列表时
		 * 必须删除重复项，而且在 create_mergejoin_plan() 中也必须专门处理这类情况。
		 * ----------
		 */
		foreach(j, restrictinfos)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(j);
			EquivalenceClass *clause_ec;

			clause_ec = rinfo->outer_is_left ?
				rinfo->left_ec : rinfo->right_ec;
			if (clause_ec == pathkey_ec)
				matched_restrictinfos = lappend(matched_restrictinfos, rinfo);
		}

		/*
		 * 如果我们没有找到归并子句，就结束了 --- 路径键中的任何附加排序键位置
		 * 都无用。（不过，只要我们至少找到了一条归并子句，仍然可以进行归并连接。）
		 */
		if (matched_restrictinfos == NIL)
			break;

		/*
		 * 如果确实找到了适用于此排序键位置的归并子句，则将其添加到结果列表。
		 */
		mergeclauses = list_concat(mergeclauses, matched_restrictinfos);
	}

	return mergeclauses;
}

/*
 * select_outer_pathkeys_for_merge
 * 	  构建表示可与给定归并子句配合使用的可能排序顺序的路径键列表。
 *
 * "mergeclauses" 是将在归并连接中使用的归并连接子句 RestrictInfo 列表。
 * "joinrel" 是我们尝试构建的连接关系。
 *
 * 必须（通过 outer_is_left）标记这些 restrictinfos，以指明每条子句的哪一侧
 * 与当前外层路径相关联。（参见 select_mergejoin_clauses()）
 *
 * 返回可应用于外层关系的路径键列表。
 *
 * 由于这里假设需要排序，因此匹配 outerrel 的任何已有顺序没有特别意义。
 * （joinpath.c 有一条完全独立的代码路径来考虑免排序归并连接。）相反，
 * 尝试匹配所请求的 query_pathkeys 或其前缀更有价值，这样可以避免二次输出
 * 排序，或者改用增量排序。只要 query_pathkeys 的某个前缀覆盖了整个连接条件，
 * 就可以仅使用该前缀。如果做不到这一点，我们会尝试把"更热门"的键（即具有最多
 * 未匹配 EquivalenceClass 对等成员的键）排在前面，以期使生成的排序顺序能用于
 * 尽可能多的更高层归并连接。
 */
List *
select_outer_pathkeys_for_merge(PlannerInfo *root,
								List *mergeclauses,
								RelOptInfo *joinrel)
{
	List	   *pathkeys = NIL;
	int			nClauses = list_length(mergeclauses);
	EquivalenceClass **ecs;
	int		   *scores;
	int			necs;
	ListCell   *lc;
	int			j;

	/* 可能没有归并子句 */
	if (nClauses == 0)
		return NIL;

	/*
	 * 构造归并子句所使用 EC 的数组（丢弃重复项）及其"热门度"得分数组。
	 */
	ecs = (EquivalenceClass **) palloc(nClauses * sizeof(EquivalenceClass *));
	scores = (int *) palloc(nClauses * sizeof(int));
	necs = 0;

	foreach(lc, mergeclauses)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);
		EquivalenceClass *oeclass;
		int			score;
		ListCell   *lc2;

		/* 获取外层等价类 */
		update_mergeclause_eclasses(root, rinfo);

		if (rinfo->outer_is_left)
			oeclass = rinfo->left_ec;
		else
			oeclass = rinfo->right_ec;

		/* 剔除重复项 */
		for (j = 0; j < necs; j++)
		{
			if (ecs[j] == oeclass)
				break;
		}
		if (j < necs)
			continue;

		/* 计算得分 */
		score = 0;
		foreach(lc2, oeclass->ec_members)
		{
			EquivalenceMember *em = (EquivalenceMember *) lfirst(lc2);

			/* ec_members 中不应存在子成员 */
			Assert(!em->em_is_child);

			/* 潜在的未来连接伙伴？ */
			if (!em->em_is_const &&
				!bms_overlap(em->em_relids, joinrel->relids))
				score++;
		}

		ecs[necs] = oeclass;
		scores[necs] = score;
		necs++;
	}

	/*
	 * 检查我们是否拥有 query_pathkeys 中提及的所有 EC；如果有，就能生成一个
	 * 对最终输出同样有用的排序顺序。如果我们只拥有 query_pathkeys 的某个前缀，
	 * 且该前缀就是整个连接条件，那么将该前缀用作路径键同样有用，因为这增加了
	 * 上层规划器使用增量排序的机会。
	 */
	if (root->query_pathkeys)
	{
		int			matches = 0;

		foreach(lc, root->query_pathkeys)
		{
			PathKey    *query_pathkey = (PathKey *) lfirst(lc);
			EquivalenceClass *query_ec = query_pathkey->pk_eclass;

			for (j = 0; j < necs; j++)
			{
				if (ecs[j] == query_ec)
					break;		/* 找到匹配 */
			}
			if (j >= necs)
				break;			/* 未找到匹配 */

			matches++;
		}
		/* 如果到达了列表末尾，说明我们已全部拥有 */
		if (lc == NULL)
		{
			/* 拷贝 query_pathkeys 作为输出的起点 */
			pathkeys = list_copy(root->query_pathkeys);
			/* 将其 EC 标记为已输出 */
			foreach(lc, root->query_pathkeys)
			{
				PathKey    *query_pathkey = (PathKey *) lfirst(lc);
				EquivalenceClass *query_ec = query_pathkey->pk_eclass;

				for (j = 0; j < necs; j++)
				{
					if (ecs[j] == query_ec)
					{
						scores[j] = -1;
						break;
					}
				}
			}
		}

		/*
		 * 如果我们没有匹配到所有 query_pathkeys，但确实匹配到了所有连接子句，
		 * 那么我们也会利用这些前缀，因为部分排序的输入对上层规划器而言总比没有好，
		 * 它可能会促成增量排序而非完全排序。
		 */
		else if (matches == nClauses)
		{
			pathkeys = list_copy_head(root->query_pathkeys, matches);

			/* 我们已拥有所有连接路径键，因此无需再做处理 */
			pfree(ecs);
			pfree(scores);

			return pathkeys;
		}
	}

	/*
	 * 按热门度顺序将剩余 EC 添加到列表中，并使用默认排序顺序。（这里本来可以用
	 * qsort()，但列表长度通常很小，不值得这么做。）
	 */
	for (;;)
	{
		int			best_j;
		int			best_score;
		EquivalenceClass *ec;
		PathKey    *pathkey;

		best_j = 0;
		best_score = scores[0];
		for (j = 1; j < necs; j++)
		{
			if (scores[j] > best_score)
			{
				best_j = j;
				best_score = scores[j];
			}
		}
		if (best_score < 0)
			break;				/* 全部完成 */
		ec = ecs[best_j];
		scores[best_j] = -1;
		pathkey = make_canonical_pathkey(root,
										 ec,
										 linitial_oid(ec->ec_opfamilies),
										 COMPARE_LT,
										 false);
		/* 不可能冗余，因为没有重复的 EC */
		Assert(!pathkey_is_redundant(pathkey, pathkeys));
		pathkeys = lappend(pathkeys, pathkey);
	}

	pfree(ecs);
	pfree(scores);

	return pathkeys;
}

/*
 * make_inner_pathkeys_for_merge
 * 	  构建路径键列表，表示必须应用于内层路径以使其能与给定归并子句配合使用的
 * 	  显式排序顺序。
 *
 * "mergeclauses" 是将在归并连接中按顺序使用的归并连接子句 RestrictInfo 列表。
 * "outer_pathkeys" 是连接外侧已知的规范路径键。
 *
 * 必须（通过 outer_is_left）标记这些 restrictinfos，以指明每条子句的哪一侧
 * 与当前外层路径相关联。（参见 select_mergejoin_clauses()）
 *
 * 返回可应用于内层关系的路径键列表。
 *
 * 注意，决定特定输入路径是否实际需要排序并不是此例程的工作。
 * 只需假设必须排序，生成路径键就行了。
 */
List *
make_inner_pathkeys_for_merge(PlannerInfo *root,
							  List *mergeclauses,
							  List *outer_pathkeys)
{
	List	   *pathkeys = NIL;
	EquivalenceClass *lastoeclass;
	PathKey    *opathkey;
	ListCell   *lc;
	ListCell   *lop;

	lastoeclass = NULL;
	opathkey = NULL;
	lop = list_head(outer_pathkeys);

	foreach(lc, mergeclauses)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);
		EquivalenceClass *oeclass;
		EquivalenceClass *ieclass;
		PathKey    *pathkey;

		update_mergeclause_eclasses(root, rinfo);

		if (rinfo->outer_is_left)
		{
			oeclass = rinfo->left_ec;
			ieclass = rinfo->right_ec;
		}
		else
		{
			oeclass = rinfo->right_ec;
			ieclass = rinfo->left_ec;
		}

		/* 外层等价类应匹配当前或下一个路径键 */
		/* 出于调试原因，我们仔细检查这一点 */
		if (oeclass != lastoeclass)
		{
			if (!lop)
				elog(ERROR, "too few pathkeys for mergeclauses");
			opathkey = (PathKey *) lfirst(lop);
			lop = lnext(outer_pathkeys, lop);
			lastoeclass = opathkey->pk_eclass;
			if (oeclass != lastoeclass)
				elog(ERROR, "outer pathkeys do not match mergeclause");
		}

		/*
		 * 通常两侧会有相同的 EC，此时外层路径键对内侧也是规范的，
		 * 我们可以跳过无意义的搜索。
		 */
		if (ieclass == oeclass)
			pathkey = opathkey;
		else
			pathkey = make_canonical_pathkey(root,
											 ieclass,
											 opathkey->pk_opfamily,
											 opathkey->pk_cmptype,
											 opathkey->pk_nulls_first);

		/*
		 * 不要生成冗余路径键（如果多个归并子句引用同一个 EC，就可能发生这种情况）。
		 * 正因为如此，输出路径键列表的顺序不一定与归并子句一致，这使
		 * create_mergejoin_plan() 的工作变复杂了。但如果我们不这么做，就会得到
		 * 非规范的排序键列表，那将非常糟糕；其中一个原因是它肯定无法匹配输入关系
		 * 的任何已有排序顺序。
		 */
		if (!pathkey_is_redundant(pathkey, pathkeys))
			pathkeys = lappend(pathkeys, pathkey);
	}

	return pathkeys;
}

/*
 * trim_mergeclauses_for_inner_pathkeys
 * 	  此例程裁剪归并子句列表，使其仅包含适用于连接内层关系指定排序顺序的
 * 	  那些子句。
 *
 * "mergeclauses" 是待形成连接关系的归并连接子句 RestrictInfo 列表，其顺序
 * 			已知适用于连接外层关系当前考虑的排序顺序。
 * "pathkeys" 是显示内层关系路径排序顺序的路径键列表；它应等于或为
 * 			make_inner_pathkeys_for_merge 对这些归并子句返回结果的截断。
 *
 * 我们返回的结果将是给定 mergeclauses 列表的一个前缀。
 *
 * 我们需要这一逻辑，是因为 make_inner_pathkeys_for_merge 的结果顺序不一定
 * 与 mergeclauses 相同。这意味着如果我们考虑的内层关系路径键列表是该结果的
 * 截断，即使某些归并子句匹配了保留下来的内层路径键，我们仍可能需要丢弃它们。
 * 这种情况发生在它们位于匹配被移除内层路径键的归并子句右侧之时。
 *
 * 必须（通过 outer_is_left）标记这些 mergeclauses，以指明每条子句的哪一侧
 * 与当前外层路径相关联。（参见 select_mergejoin_clauses()）
 */
List *
trim_mergeclauses_for_inner_pathkeys(PlannerInfo *root,
									 List *mergeclauses,
									 List *pathkeys)
{
	List	   *new_mergeclauses = NIL;
	PathKey    *pathkey;
	EquivalenceClass *pathkey_ec;
	bool		matched_pathkey;
	ListCell   *lip;
	ListCell   *i;

	/* 无路径键 => 无归并子句（不过我们不预期出现此情形） */
	if (pathkeys == NIL)
		return NIL;
	/* 初始化以考虑第一个路径键 */
	lip = list_head(pathkeys);
	pathkey = (PathKey *) lfirst(lip);
	pathkey_ec = pathkey->pk_eclass;
	lip = lnext(pathkeys, lip);
	matched_pathkey = false;

	/* 扫描 mergeclauses 以查看可使用多少条 */
	foreach(i, mergeclauses)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(i);
		EquivalenceClass *clause_ec;

		/* 假设此处无需再次调用 update_mergeclause_eclasses */

		/* 对照当前路径键检查子句的内层关系 EC */
		clause_ec = rinfo->outer_is_left ?
			rinfo->right_ec : rinfo->left_ec;

		/* 如果不匹配，尝试前进到下一个路径键 */
		if (clause_ec != pathkey_ec)
		{
			/* 如果没有匹配当前内层路径键的子句，必须停止 */
			if (!matched_pathkey)
				break;

			/* 如果还有下一个内层路径键，则前进到下一个 */
			if (lip == NULL)
				break;
			pathkey = (PathKey *) lfirst(lip);
			pathkey_ec = pathkey->pk_eclass;
			lip = lnext(pathkeys, lip);
			matched_pathkey = false;
		}

		/* 如果归并子句匹配当前内层路径键，就可以使用它 */
		if (clause_ec == pathkey_ec)
		{
			new_mergeclauses = lappend(new_mergeclauses, rinfo);
			matched_pathkey = true;
		}
		else
		{
			/* 否则，无法再添加更多归并子句 */
			break;
		}
	}

	return new_mergeclauses;
}


/****************************************************************************
 * 		路径键有用性检查
 *
 * 我们只想保留一条路径中那些具有某种潜在用途的路径键，无论是用于后续的
 * 归并连接，还是用于满足查询所请求的输出排序顺序。这确保了 add_path() 不会
 * 将某条路径视为具有实质不同的排序顺序，除非它真的有用。这些例程用于检查
 * 给定路径键的有用性。
 ****************************************************************************/

/*
 * pathkeys_useful_for_merging
 * 		统计可能对给定关系之上的归并连接有用的路径键数量。
 *
 * 如果某个路径键对应于该关系任何连接子句任一侧的归并顺序，我们就认为它
 * 可能有用。这可能过于乐观，因为需要不同其他关系的连接子句可能永远无法
 * 同时使用，但试图做到精确可能得不偿失。
 *
 * 为避免让所考虑的归并连接路径数量翻倍，对于任意给定目标列，我们希望只把
 * 两个扫描方向（ASC 或 DESC）之一视为对归并有用。除非其中一个方向恰好匹配
 * 某个 ORDER BY 键，否则这种选择是任意的；若匹配，则应优先选择该方向，
 * 以期避免最终的排序步骤。right_merge_direction() 实现了这一启发式规则。
 */
static int
pathkeys_useful_for_merging(PlannerInfo *root, RelOptInfo *rel, List *pathkeys)
{
	int			useful = 0;
	ListCell   *i;

	foreach(i, pathkeys)
	{
		PathKey    *pathkey = (PathKey *) lfirst(i);
		bool		matched = false;
		ListCell   *j;

		/* 如果方向"错误"，则对归并无用 */
		if (!right_merge_direction(root, pathkey))
			break;

		/*
		 * 首先查看该路径键的 EquivalenceClass，检查是否还有尚未连接到当前关系的
		 * 成员。如果有，肯定可以使用它们生成归并连接子句。
		 */
		if (rel->has_eclass_joins &&
			eclass_useful_for_merging(root, pathkey->pk_eclass, rel))
			matched = true;
		else
		{
			/*
			 * 否则搜索该关系的 joininfo 列表，其中包含无法从 EquivalenceClass 派生的
			 * 连接子句，但它们仍可能是可归并连接的。
			 */
			foreach(j, rel->joininfo)
			{
				RestrictInfo *restrictinfo = (RestrictInfo *) lfirst(j);

				if (restrictinfo->mergeopfamilies == NIL)
					continue;
				update_mergeclause_eclasses(root, restrictinfo);

				if (pathkey->pk_eclass == restrictinfo->left_ec ||
					pathkey->pk_eclass == restrictinfo->right_ec)
				{
					matched = true;
					break;
				}
			}
		}

		/*
		 * 如果我们没有找到归并子句，就结束了 --- 路径键中的任何附加排序键位置
		 * 都无用。（不过，只要我们至少找到了一条归并子句，仍然可以进行归并连接。）
		 */
		if (matched)
			useful++;
		else
			break;
	}

	return useful;
}

/*
 * right_merge_direction
 * 		检查该路径键是否体现了归并其目标列时偏好的排序方向。
 */
static bool
right_merge_direction(PlannerInfo *root, PathKey *pathkey)
{
	ListCell   *l;

	foreach(l, root->query_pathkeys)
	{
		PathKey    *query_pathkey = (PathKey *) lfirst(l);

		if (pathkey->pk_eclass == query_pathkey->pk_eclass &&
			pathkey->pk_opfamily == query_pathkey->pk_opfamily)
		{
			/*
			 * 找到了匹配的查询排序列。当且仅当方向匹配时，偏好此路径键的方向。
			 * 注意我们忽略了 pk_nulls_first，这意味着无论如何都可能需要排序...
			 * 但我们仍然只想偏好两个可能方向之一，不妨就用这一个。
			 */
			return (pathkey->pk_cmptype == query_pathkey->pk_cmptype);
		}
	}

	/* 如果没有匹配的 ORDER BY 请求，偏好 ASC 方向 */
	return (pathkey->pk_cmptype == COMPARE_LT);
}

/*
 * count_common_leading_pathkeys_ordered
 * 		返回两个列表共有的前导路径键数量
 */
static int
count_common_leading_pathkeys_ordered(List *keys1, List *keys2)
{
	int			ncommon;

	(void) pathkeys_count_contained_in(keys1, keys2, &ncommon);

	return ncommon;
}

/*
 * count_common_leading_pathkeys_unordered
 * 		返回 "keys2" 中存在于 "keys1" 里的前导 PathKey 数量。
 */
static int
count_common_leading_pathkeys_unordered(List *keys1, List *keys2)
{
	int			ncommon = 0;

	/* 当 keys1 为空时没有必要搜索 keys2 */
	if (keys1 == NIL)
		return 0;

	/* 遍历 keys2 并在 keys1 中搜索匹配的 PathKey */
	foreach_node(PathKey, pathkey, keys2)
	{
		/*
		 * 一旦 keys1 不包含给定的 keys2 键，立即返回迄今为止的匹配数量。
		 */
		if (!list_member_ptr(keys1, pathkey))
			break;

		ncommon++;
	}

	return ncommon;
}

/*
 * truncate_useless_pathkeys
 * 		将给定的 PathKey 列表缩短为仅包含有用的 PathKey。如果所有 PathKey
 * 		都有用，则返回输入列表；否则返回仅包含有用 PathKey 的新列表。
 */
List *
truncate_useless_pathkeys(PlannerInfo *root,
						  RelOptInfo *rel,
						  List *pathkeys)
{
	int			nuseful;
	int			nuseful2;
	int			ntotal = list_length(pathkeys);

	/*
	 * 在这里我们确定 "pathkeys" 中有多少项可能对规划器所具有的各种路径排序
	 * 要求有用。像 ORDER BY 这样的操作要求路径的 pathkeys 以相同顺序匹配
	 * ORDER BY 的 PathKey，而 GROUP BY 和 DISTINCT 等操作则没那么严格，
	 * 因为 Unique 或 GroupAggregate 只需关心所有 PathKey 都存在于其子路径中，
	 * 而不必关心它们是否与查询子句中的顺序相同。
	 */
	nuseful = count_common_leading_pathkeys_ordered(root->sort_pathkeys,
													pathkeys);

	/* 一旦发现*全部*路径键都有用，就在任意点短路返回 */
	if (nuseful == ntotal)
		return pathkeys;

	nuseful2 = count_common_leading_pathkeys_ordered(root->window_pathkeys,
													 pathkeys);
	if (nuseful2 == ntotal)
		return pathkeys;

	nuseful = Max(nuseful, nuseful2);
	nuseful2 = count_common_leading_pathkeys_ordered(root->setop_pathkeys,
													 pathkeys);
	if (nuseful2 == ntotal)
		return pathkeys;

	nuseful = Max(nuseful, nuseful2);

	/*
	 * 检查这些路径键是否对 GROUP BY 或 DISTINCT 有用。这里的路径键顺序
	 * 无关紧要，因为用于这些操作的 Unique 和 GroupAggregate 可以利用按
	 * 任意 GROUP BY/DISTINCT 路径键预排序的路径。
	 */
	nuseful2 = count_common_leading_pathkeys_unordered(root->group_pathkeys,
													   pathkeys);
	if (nuseful2 == ntotal)
		return pathkeys;

	nuseful = Max(nuseful, nuseful2);
	nuseful2 = count_common_leading_pathkeys_unordered(root->distinct_pathkeys,
													   pathkeys);

	if (nuseful2 == ntotal)
		return pathkeys;

	nuseful = Max(nuseful, nuseful2);

	/*
	 * 最后，检查有多少 PathKey 可能对归并连接有用。这一步开销稍大，
	 * 因此放在最后，并且仅在我们尚未认定全部路径键都有用时才执行。
	 */
	nuseful2 = pathkeys_useful_for_merging(root, rel, pathkeys);
	nuseful = Max(nuseful, nuseful2);

	/*
	 * 注意：破坏性地修改输入列表是不安全的，但如果我们实际上不打算修改它，
	 * 就可以避免拷贝列表
	 */
	if (nuseful == ntotal)
		return pathkeys;
	else
		return list_copy_head(pathkeys, nuseful);
}

/*
 * has_useful_pathkeys
 * 		检测根据 truncate_useless_pathkeys()，指定关系是否可能拥有任何
 * 		有用的路径键。
 *
 * 这是一项廉价测试，使我们在非常简单的查询中可以完全跳过构建路径键。
 * 在实际上没有可用路径键时误返回 "true" 是可以接受的，但反向误判则很糟糕
 * --- 因此请使此函数与上述例程保持同步！
 *
 * 我们可以让这个测试更复杂，例如检查是否真有任何连接子句可归并连接，
 * 但这很可能不足以赢回额外消耗的 CPU 周期。不过既无连接也无排序的查询
 * 相当常见，因此做这么多工作似乎是值得的。
 */
bool
has_useful_pathkeys(PlannerInfo *root, RelOptInfo *rel)
{
	if (rel->joininfo != NIL || rel->has_eclass_joins)
		return true;			/* 可能可以将路径键用于归并 */
	if (root->query_pathkeys != NIL)
		return true;			/* 上层规划器可能需要它们 */

	return false;				/* 肯定无用 */
}
