/*-------------------------------------------------------------------------
 *
 * analyzejoins.c
 * 	  在初始查询分析之后简化连接的例程
 *
 * 虽然我们在 prep/prepjointree.c 中做了大量连接简化工作，但由于缺乏关于查询的
 * 详细信息，某些优化无法在那个阶段执行。这里的例程在 initsplan.c 完成工作后被
 * 调用，可以基于提取到的信息执行额外的连接消除和简化步骤。
 *
 * 虽然关于可以移除什么的决策是使用规划器的派生数据结构做出的，但移除本身是通过
 * 编辑查询的 jointree 实现的，这是一种简单得多且更稳定的表示。我们不尝试更新派生
 * 数据结构以保持匹配；相反，每当我们报告移除了某些内容时，query_planner() 会
 * 丢弃所有派生结构并重新计算它们。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/plan/analyzejoins.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "catalog/pg_class.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/planmain.h"
#include "optimizer/prep.h"
#include "optimizer/restrictinfo.h"
#include "parser/parse_agg.h"
#include "rewrite/rewriteManip.h"
#include "utils/lsyscache.h"

/*
 * 辅助结构体。需要一个排序过程来简化对引用同一数据库关系的 SJE 候选基关系的
 * 搜索。从查询 jointree 收集所有基关系后，规划器按 reloid 值对它们排序，在下一遍
 * 遍历中分组，并尝试消除自连接。
 *
 * 预先排序可防止在存在大量连接时可能造成危害的二次方复杂度行为。
 */
typedef struct
{
	int			relid;
	Oid			reloid;
} SelfJoinCandidate;

bool		enable_self_join_elimination;

/* 局部函数 */
static bool join_is_removable(PlannerInfo *root, SpecialJoinInfo *sjinfo);
static Node *remove_join_from_jointree(Node *jtnode, int ojrelid,
									   int *nremoved);
static void remove_rels_from_query_tree(PlannerInfo *root,
										Relids removed_relids);
static bool reduce_semijoin_in_jointree(Node *jtnode, Relids syn_righthand);
static bool rel_supports_distinctness(PlannerInfo *root, RelOptInfo *rel);
static bool rel_is_distinct_for(PlannerInfo *root, RelOptInfo *rel,
								List *clause_list, List **extra_clauses);
static DistinctColInfo *distinct_col_search(int colno, List *distinct_cols);
static bool innerrel_is_unique_ext(PlannerInfo *root,
								   Relids joinrelids,
								   Relids outerrelids,
								   RelOptInfo *innerrel,
								   JoinType jointype,
								   List *restrictlist,
								   bool force_cache,
								   List **extra_clauses);
static bool is_innerrel_unique_for(PlannerInfo *root,
								   Relids joinrelids,
								   Relids outerrelids,
								   RelOptInfo *innerrel,
								   JoinType jointype,
								   List *restrictlist,
								   List **extra_clauses);
static Node *remove_rel_from_jointree(Node *jtnode, int relid,
									  Node **orphan_quals, int *nremoved);
static Node *merge_quals(Node *quals1, Node *quals2);
static void fixup_selfjoin_jointree(PlannerInfo *root, Node *jtnode, int relid,
									Node **hoist_quals, bool *found_relid);
static List *fixup_selfjoin_quals(PlannerInfo *root, List *quals, int relid);
static Node *replace_selfjoin_qual(Node *qual);
static int	self_join_candidates_cmp(const void *a, const void *b);


/*
 * remove_useless_outer_joins
 * 		检查实际根本无需连接的关系，并将它们从查询的 jointree 中移除。
 *
 * 如果移除了任何内容，则返回 true。在这种情况下，调用者必须丢弃从 jointree
 * 派生的所有内容并重新计算，因为我们不尝试在这里更新任何这些数据。
 */
bool
remove_useless_outer_joins(PlannerInfo *root)
{
	Relids		removed_relids = NULL;
	ListCell   *lc;

	/*
	 * 我们只关心被左连接的关系，因此可以扫描 join_info_list 来轻松找到它们。
	 */
	foreach(lc, root->join_info_list)
	{
		SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(lc);
		int			innerrelid;
		int			nremoved;
		RangeTblEntry *rte;

		/* 如果不可移除则跳过 */
		if (!join_is_removable(root, sjinfo))
			continue;

		/*
		 * join_is_removable 要求连接的语法右侧必须是单个基关系，因此我们可以通过删除
		 * JoinExpr 及其右侧下方的所有内容来实现移除。
		 */
		innerrelid = bms_singleton_member(sjinfo->syn_righthand);

		/* 我们验证恰好移除了一个 JoinExpr */
		nremoved = 0;
		root->parse->jointree = (FromExpr *)
			remove_join_from_jointree((Node *) root->parse->jointree,
									  sjinfo->ojrelid, &nremoved);
		if (nremoved != 1)
			elog(ERROR, "failed to find join %d in jointree", sjinfo->ojrelid);

		/* 跟踪我们已移除的所有 relid，供下文使用 */
		removed_relids = bms_add_member(removed_relids, innerrelid);
		removed_relids = bms_add_member(removed_relids, sjinfo->ojrelid);

		/*
		 * 与 pull_up_simple_subquery 中一样，丢弃不再需要的子查询。这不仅是一项优化，
		 * 而且对于防止后续处理深入过期的子树并看到不一致的数据也是必需的。同样丢弃被
		 * 移除关系的任何 securityQuals。（尽管 simple_rte_array[] 很快会被重建，但我们
		 * 仍可用它在语法解析树中查找该 RTE。）
		 */
		rte = root->simple_rte_array[innerrelid];
		if (rte->rtekind == RTE_SUBQUERY)
			rte->subquery = NULL;
		rte->securityQuals = NIL;

		/*
		 * 即使 join_is_removable 查阅的数据此时略有过期，继续扫描 join_info_list 以
		 * 查找更多可移除的连接也是没问题的。移除连接只会删除 attr_needed 位和连接子句，
		 * 而任何在自身连接层级之上提及被移除关系的 attr_needed 位或连接子句本来就会阻止
		 * 该关系被移除。因此剩余待检查的内容不会因我们刚做的操作而改变。
		 *
		 * 反之则不成立：删除一个连接可能会使此前看起来不可移除的其他连接变得可移除。
		 * 这就是为什么我们的调用者会循环直到我们报告再也找不到可移除的连接。
		 */
	}

	if (bms_is_empty(removed_relids))
		return false;

	/* 清理被移除关系在其他地方留下的痕迹 */
	remove_rels_from_query_tree(root, removed_relids);

	return true;
}

/*
 * join_is_removable
 * 	  检查我们是否根本无需执行这个特殊连接，因为它只会复制其左输入。
 *
 * 对于连接条件不可能匹配超过一行内侧行的左连接，这是成立的。（可能还有其他
 * 值得关注的情况，但我们缺乏证明它们的基础设施。）我们还必须检查内侧不会产生
 * 连接之上所需的任何变量。
 */
static bool
join_is_removable(PlannerInfo *root, SpecialJoinInfo *sjinfo)
{
	int			innerrelid;
	RelOptInfo *innerrel;
	Relids		inputrelids;
	Relids		joinrelids;
	List	   *clause_list = NIL;
	ListCell   *l;
	int			attroff;

	/*
	 * 必须是对单个基关系的左连接，否则我们无法对它做任何处理。
	 */
	if (sjinfo->jointype != JOIN_LEFT)
		return false;

	/*
	 * 我们测试语法右侧而不是 min_righthand，因为移除是通过删除连接的整个右侧子树
	 * 完成的。（当 syn_righthand 不是单元素集合时，min_righthand 可能是单元素集合，
	 * 但在这种情况下下面的 attr_needed 测试无论如何都会拒绝该连接。）
	 */
	if (!bms_get_singleton_member(sjinfo->syn_righthand, &innerrelid))
		return false;
	Assert(bms_equal(sjinfo->min_righthand, sjinfo->syn_righthand));

	/*
	 * 绝不要尝试消除与查询结果关系的左连接。虽然这种情况在标准 SQL 中语法上不可能
	 * 出现，但 MERGE 会构建出看起来正是这样的连接树。
	 */
	if (innerrelid == root->parse->resultRelation)
		return false;

	innerrel = find_base_rel(root, innerrelid);

	/*
	 * 在我们费力检查连接之上是否需要任何 innerrel 变量之前，先做一次快速检查，以
	 * 排除肯定无法证明 innerrel 唯一性的情况。
	 */
	if (!rel_supports_distinctness(root, innerrel))
		return false;

	/* 计算我们正在考虑的连接的 relid 集合 */
	inputrelids = bms_union(sjinfo->min_lefthand, sjinfo->min_righthand);
	Assert(sjinfo->ojrelid != 0);
	joinrelids = bms_copy(inputrelids);
	joinrelids = bms_add_member(joinrelids, sjinfo->ojrelid);

	/*
	 * 如果连接之上使用了任何内关系属性，我们就不能移除该连接。这里的 "之上" 包括
	 * 下推的条件，因此如果 attr_needed 包含 OJ 自身的 relid，我们应该拒绝；因此
	 * 请与 inputrelids 而不是 joinrelids 比较。
	 *
	 * 作为一项微优化，从 max_attr 递减到 min_attr 似乎比从 min_attr 递增到 max_attr
	 * 更好，理由是系统属性不太可能被需要，应当最后测试。
	 */
	for (attroff = innerrel->max_attr - innerrel->min_attr;
		 attroff >= 0;
		 attroff--)
	{
		if (!bms_is_subset(innerrel->attr_needed[attroff], inputrelids))
			return false;
	}

	/*
	 * 类似地，检查内关系是否不被连接之上将使用的任何 PlaceHolderVar 所需要。PHV 的
	 * 情况稍微复杂一些，因为 PHV 可能被分配了包含 innerrel 的 ph_eval_at 位置，但
	 * 它们所包含的表达式实际上可能并不引用 innerrel（例如可能只是个常量）。如果这样
	 * 的 PHV 将在连接之上求值，它无需阻止连接消除。
	 */
	foreach(l, root->placeholder_list)
	{
		PlaceHolderInfo *phinfo = (PlaceHolderInfo *) lfirst(l);

		if (bms_overlap(phinfo->ph_lateral, innerrel->relids))
			return false;		/* 它横向引用了 innerrel */
		if (!bms_overlap(phinfo->ph_eval_at, innerrel->relids))
			continue;			/* 它肯定不引用 innerrel */
		if (bms_is_subset(phinfo->ph_needed, inputrelids))
			continue;			/* PHV 在连接之上未被使用 */
		if (!bms_is_member(sjinfo->ojrelid, phinfo->ph_eval_at))
			return false;		/* 它必须在连接之下求值 */

		/*
		 * 我们需要确保在移除连接后仍有地方可以对 PHV 求值，即 ph_eval_at 不会变为空。
		 */
		if (!bms_overlap(sjinfo->min_lefthand, phinfo->ph_eval_at))
			return false;		/* 没有其他地方可以对 PHV 求值 */
		/* 最后检查所含表达式，因为这开销略高 */
		if (bms_overlap(pull_varnos(root, (Node *) phinfo->ph_var->phexpr),
						innerrel->relids))
			return false;		/* 所含表达式引用了 innerrel */
	}

	/*
	 * 搜索相对于外关系或伪常量约束内关系的可归并连接子句。如果操作符是可归并连接的，
	 * 那么它对某个 B-树操作符类而言表现得像等值操作符，这正是我们想要的。可归并连接
	 * 测试还会排除包含易变函数的子句，因为我们无法依赖它们。
	 */
	foreach(l, innerrel->joininfo)
	{
		RestrictInfo *restrictinfo = (RestrictInfo *) lfirst(l);

		/*
		 * 如果当前连接通过外连接恒等式 3 与某些其他外连接可交换，则 joininfo 列表中
		 * 会存在其连接子句的多个克隆。我们只想考虑此类子句的 has_clone 形式。处理多个
		 * 形式会浪费开销，而且其他某些形式也会混淆下面的 RINFO_IS_PUSHED_DOWN 测试。
		 */
		if (restrictinfo->is_clone)
			continue;			/* 忽略它 */

		/*
		 * 如果它不是此左外连接的连接子句，我们就无法使用它。注意如果子句是下推的，则
		 * 它在逻辑上来自该外连接之上，即使它不引用其他关系（例如可能来自 WHERE）。
		 */
		if (RINFO_IS_PUSHED_DOWN(restrictinfo, joinrelids))
			continue;			/* 忽略；这里没有用处 */

		/* 如果它不是可归并连接子句则忽略 */
		if (!restrictinfo->can_join ||
			restrictinfo->mergeopfamilies == NIL)
			continue;			/* 不可归并连接 */

		/*
		 * 检查子句是否形如 "outer op inner" 或 "inner op outer"，如果是，则标记哪一侧
		 * 是内侧。
		 */
		if (!clause_sides_match_join(restrictinfo, sjinfo->min_lefthand,
									 innerrel->relids))
			continue;			/* 不适合这些输入关系 */

		/* 好的，添加到列表 */
		clause_list = lappend(clause_list, restrictinfo);
	}

	/*
	 * 既然我们已经拥有相关的等值连接子句，尝试证明 innerrel 唯一。
	 */
	if (rel_is_distinct_for(root, innerrel, clause_list, NULL))
		return true;

	/*
	 * 将来的某一天或许可以检查其他确立唯一性的方法。
	 */
	return false;
}

/*
 * remove_join_from_jointree
 * 		从查询的 jointree 中删除具有给定 RT 索引的 JoinExpr 以及其右侧下方的
 * 		所有内容。
 *
 * JoinExpr 被替换为它的左输入。它的 ON 条件可以直接丢弃：因为这是一个左连接，
 * 它们只能决定哪些右行与给定的左行连接，而现在已经没有任何右行了。
 *
 * *nremoved 会加上被移除的 JoinExpr 数量（应当恰好为一个，但由调用者检查）。
 */
static Node *
remove_join_from_jointree(Node *jtnode, int ojrelid, int *nremoved)
{
	if (jtnode == NULL)
		return NULL;
	if (IsA(jtnode, RangeTblRef))
	{
		/* 这里无需操作 */
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		foreach(l, f->fromlist)
			lfirst(l) = remove_join_from_jointree((Node *) lfirst(l),
												  ojrelid, nremoved);
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		if (j->rtindex == ojrelid)
		{
			(*nremoved)++;
			return j->larg;
		}
		j->larg = remove_join_from_jointree(j->larg, ojrelid, nremoved);
		j->rarg = remove_join_from_jointree(j->rarg, ojrelid, nremoved);
	}
	else
		elog(ERROR, "unrecognized jointree node type: %d",
			 (int) nodeTag(jtnode));

	return jtnode;
}

/*
 * remove_rels_from_query_tree
 * 		从查询中删除对给定 relid 的所有剩余引用。
 *
 * 在从 jointree 移除了一些关系和外连接之后，我们必须清除遗留在其他地方的对它们的
 * 任何引用。不应再有被移除关系的普通 Var，但 OJ relid 仍可能出现在幸存的 Var
 * 和 PlaceHolderVar 的 nullingrels 集合中，且常规 relid 和 OJ relid 都可能出现在
 * PlaceHolderVar 的 phrels 集合中。ChangeVarNodes 知道如何从所有这些集合中剔除
 * 某个 relid。
 */
static void
remove_rels_from_query_tree(PlannerInfo *root, Relids removed_relids)
{
	int			relid = -1;

	while ((relid = bms_next_member(removed_relids, relid)) >= 0)
	{
		ChangeVarNodes((Node *) root->parse, relid, INVALID_VAR, 0);

		/*
		 * processed_tlist 与 parse->targetList 共享部分但非全部节点，因此必须单独处理。
		 * （这没有危害：ChangeVarNodes 就地工作，且移除不存在的 relid 是幂等的。）
		 */
		ChangeVarNodes((Node *) root->processed_tlist, relid, INVALID_VAR, 0);

		/* append_rel_list 中也可能存在引用 */
		if (root->append_rel_list != NIL)
			ChangeVarNodes((Node *) root->append_rel_list, relid, INVALID_VAR, 0);
	}
}

/*
 * reduce_unique_semijoins
 * 		检查是否可以将半连接简化为普通内连接，因为对于连接子句而言内关系可被证明
 * 		唯一。
 *
 * 理想情况下这应该在 reduce_outer_joins 期间完成，但在那个时间点我们没有足够的
 * 信息。
 *
 * 与连接消除情况一样，我们在查询的 jointree 上执行此操作，因此返回 true 意味着
 * 调用者必须重新计算派生数据。
 */
bool
reduce_unique_semijoins(PlannerInfo *root)
{
	bool		changed = false;
	ListCell   *lc;

	/*
	 * 扫描 join_info_list 以查找半连接。
	 */
	foreach(lc, root->join_info_list)
	{
		SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(lc);
		int			innerrelid;
		RelOptInfo *innerrel;
		Relids		joinrelids;
		List	   *restrictlist;

		/*
		 * 必须是对单个基关系的半连接，否则我们无法对它做任何处理。
		 */
		if (sjinfo->jointype != JOIN_SEMI)
			continue;

		/*
		 * 我们测试语法右侧，因为那才是标识我们将要修改的 JoinExpr 的依据。
		 */
		if (!bms_get_singleton_member(sjinfo->syn_righthand, &innerrelid))
			continue;
		Assert(bms_equal(sjinfo->min_righthand, sjinfo->syn_righthand));

		innerrel = find_base_rel(root, innerrelid);

		/*
		 * 在我们费力运行 generate_join_implied_equalities 之前，先做一次快速检查，以排除
		 * 肯定无法证明 innerrel 唯一性的情况。
		 */
		if (!rel_supports_distinctness(root, innerrel))
			continue;

		/* 计算我们正在考虑的连接的 relid 集合 */
		joinrelids = bms_union(sjinfo->min_lefthand, sjinfo->min_righthand);
		Assert(sjinfo->ojrelid == 0);	/* SEMI 连接没有 RT 索引 */

		/*
		 * 由于我们仅考虑单关系右侧，它拥有的任何连接子句都必须是将其链接到半连接
		 * min_lefthand 的子句。我们也可以考虑 EC 派生的连接子句。
		 */
		restrictlist =
			list_concat(generate_join_implied_equalities(root,
														 joinrelids,
														 sjinfo->min_lefthand,
														 innerrel,
														 NULL),
						innerrel->joininfo);

		/* 测试 innerrel 对于这些子句是否唯一。 */
		if (!innerrel_is_unique(root,
								joinrelids, sjinfo->min_lefthand, innerrel,
								JOIN_SEMI, restrictlist, true))
			continue;

		/* 好的，在 jointree 中将该连接简化为普通内连接。 */
		if (!reduce_semijoin_in_jointree((Node *) root->parse->jointree,
										 sjinfo->syn_righthand))
			elog(ERROR, "failed to find semijoin in jointree");
		changed = true;
	}

	return changed;
}

/*
 * reduce_semijoin_in_jointree
 * 		查找具有给定语法右侧的半连接 JoinExpr，并将其转换为内连接。
 *
 * 半连接没有自己的 RT 索引，因此我们必须通过其右侧的 relid 集合来识别目标。
 */
static bool
reduce_semijoin_in_jointree(Node *jtnode, Relids syn_righthand)
{
	if (jtnode == NULL)
		return false;
	if (IsA(jtnode, RangeTblRef))
	{
		/* 这里无需操作 */
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		foreach(l, f->fromlist)
		{
			if (reduce_semijoin_in_jointree((Node *) lfirst(l), syn_righthand))
				return true;
		}
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		if (j->jointype == JOIN_SEMI &&
			bms_equal(get_relids_in_jointree(j->rarg, true, false),
					  syn_righthand))
		{
			j->jointype = JOIN_INNER;
			return true;
		}
		if (reduce_semijoin_in_jointree(j->larg, syn_righthand))
			return true;
		if (reduce_semijoin_in_jointree(j->rarg, syn_righthand))
			return true;
	}
	else
		elog(ERROR, "unrecognized jointree node type: %d",
			 (int) nodeTag(jtnode));

	return false;
}


/*
 * rel_supports_distinctness
 * 		该关系是否有可能在某些列集合上被证明唯一？
 *
 * 这实际上是 rel_is_distinct_for() 的预检查函数。如果 rel_is_distinct_for()
 * 对此关系有可能返回 true，则它必须返回 true，但不应消耗大量周期。其思路是，
 * 如果调用不可能成功，调用者可以避免进行可能昂贵的处理来计算
 * rel_is_distinct_for() 的参数列表。
 */
static bool
rel_supports_distinctness(PlannerInfo *root, RelOptInfo *rel)
{
	/* 我们只了解基关系…… */
	if (rel->reloptkind != RELOPT_BASEREL)
		return false;
	if (rel->rtekind == RTE_RELATION)
	{
		/*
		 * 对于普通关系，我们只知道如何通过引用唯一索引来证明唯一性。确保至少存在一个
		 * 合适的唯一索引。它必须是立即强制执行的，且不是部分索引。（请将这些条件与
		 * relation_has_unique_index_for 保持同步！）
		 */
		ListCell   *lc;

		foreach(lc, rel->indexlist)
		{
			IndexOptInfo *ind = (IndexOptInfo *) lfirst(lc);

			if (ind->unique && ind->immediate && ind->indpred == NIL)
				return true;
		}
	}
	else if (rel->rtekind == RTE_SUBQUERY)
	{
		Query	   *subquery = root->simple_rte_array[rel->relid]->subquery;

		/* 检查子查询是否具有任何支持唯一性的特征 */
		if (query_supports_distinctness(subquery))
			return true;
	}
	/* 对于任何其他 rtekind，我们没有证明规则。 */
	return false;
}

/*
 * rel_is_distinct_for
 * 		根据 clause_list，该关系是否只返回唯一行？
 *
 * clause_list 是涉及此关系和另一个关系的连接约束子句列表。如果此关系产生的任何
 * 两行都不可能连接到另一关系的同一行，则返回 true。
 *
 * 调用者必须已经确定每个条件都是可归并连接的等值条件，一侧是此关系中的表达式，
 * 另一侧是不涉及此关系的表达式。临时标志 outer_is_left 用于标识哪一侧引用此关系：
 * outer_is_left 为 false 时为左侧，为 true 时为右侧。
 *
 * 注意传入的 clause_list 可能会被破坏性修改！这对于当前用法没有问题，因为
 * clause_list 是由调用者专门为了传给此函数而构建的。
 *
 * 如果唯一性是由类似 "x = const" 的 baserestrictinfo 子句而非 joininfo 子句
 * 推导出来的，则 (*extra_clauses) 会被设为这些子句的右侧。如果不需要此值，向
 * extra_clauses 传递 NULL。
 */
static bool
rel_is_distinct_for(PlannerInfo *root, RelOptInfo *rel, List *clause_list,
					List **extra_clauses)
{
	/*
	 * 如果我们假定所有调用者都先检查了 rel_supports_distinctness，这里可以跳过几项
	 * 测试，但似乎不值得为此承担任何风险。
	 */
	if (rel->reloptkind != RELOPT_BASEREL)
		return false;
	if (rel->rtekind == RTE_RELATION)
	{
		/*
		 * 检查索引以查看我们是否有匹配的唯一索引。relation_has_unique_index_for 会自动
		 * 添加该关系的任何可用约束子句，因此这里无需自己添加。
		 */
		if (relation_has_unique_index_for(root, rel, clause_list, extra_clauses))
			return true;
	}
	else if (rel->rtekind == RTE_SUBQUERY)
	{
		Index		relid = rel->relid;
		Query	   *subquery = root->simple_rte_array[relid]->subquery;
		List	   *distinct_cols = NIL;
		ListCell   *l;

		/*
		 * 为 query_is_distinct_for 构建参数列表：一个 DistinctColInfo 条目列表，每个
		 * 条目保存查询需要在其上保持唯一的输出列号、列保持唯一所依据的等值操作符，以及
		 * 该操作符的输入排序规则。排序规则很重要，因为子查询自身的 DISTINCT / GROUP BY /
		 * set-op 是在它自己的排序规则下证明唯一性的，而这未必与操作符的排序规则一致。
		 *
		 * （XXX 我们未考虑附加到子查询的约束子句；这值得做吗？）
		 */
		foreach(l, clause_list)
		{
			RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);
			OpExpr	   *opexpr;
			Var		   *var;
			DistinctColInfo *dcinfo;

			/*
			 * 调用者的可归并连接测试应该只选出了 OpExpr。该操作符可能是跨类型操作符，因此
			 * 与子查询自己考虑的操作符并不完全相同；这没关系，因为 query_is_distinct_for
			 * 可以解决此类情况。
			 */
			opexpr = castNode(OpExpr, rinfo->clause);

			/* 调用者已经为我们标识了内侧 */
			if (rinfo->outer_is_left)
				var = (Var *) get_rightop(rinfo->clause);
			else
				var = (Var *) get_leftop(rinfo->clause);

			/*
			 * 我们可以忽略操作数上方的任何 RelabelType 节点。（不会超过一个，因为已经应用过
			 * eval_const_expressions()。）
			 */
			if (var && IsA(var, RelabelType))
				var = (Var *) ((RelabelType *) var)->arg;

			/*
			 * 如果内侧不是引用子查询输出列的 Var，此子句对我们没有帮助。
			 */
			if (!var || !IsA(var, Var) ||
				var->varno != relid || var->varlevelsup != 0)
				continue;

			dcinfo = palloc(sizeof(DistinctColInfo));
			dcinfo->colno = var->varattno;
			dcinfo->opid = opexpr->opno;
			dcinfo->collid = opexpr->inputcollid;
			distinct_cols = lappend(distinct_cols, dcinfo);
		}

		if (query_is_distinct_for(subquery, distinct_cols))
			return true;
	}
	return false;
}


/*
 * query_supports_distinctness - 查询是否有可能在某些输出列集合上被证明唯一？
 *
 * 这实际上是 query_is_distinct_for() 的预检查函数。如果 query_is_distinct_for()
 * 对此查询有可能返回 true，则它必须返回 true，但不应消耗大量周期。其思路是，
 * 如果调用不可能成功，调用者可以避免进行可能昂贵的处理来计算
 * query_is_distinct_for() 的参数列表。
 */
bool
query_supports_distinctness(Query *query)
{
	/* 除普通 DISTINCT 外，SRF 会破坏唯一性，见下文 */
	if (query->hasTargetSRFs &&
		(query->distinctClause == NIL || query->hasDistinctOn))
		return false;

	/* 检查可用于证明唯一性的特性 */
	if (query->distinctClause != NIL ||
		query->groupClause != NIL ||
		query->groupingSets != NIL ||
		query->hasAggs ||
		query->havingQual ||
		query->setOperations)
		return true;

	return false;
}

/*
 * query_is_distinct_for - 查询是否绝不会返回指定列的重复值？
 *
 * query 是尚未规划的子查询（在当前用法中，它始终来自子查询 RTE，规划器会避免
 * 涂改它）。
 *
 * distinct_cols 是 DistinctColInfo 列表，每个请求的输出列对应一项。每个条目命名
 * 我们希望唯一的子查询输出列号、用于比较值的上层等值操作符，以及该操作符的输入
 * 排序规则。我们关心仅由这些列组成的行是否肯定唯一。
 *
 * "唯一性" 根据对应的上层等值操作符是否认为值互不相同来定义。（注意：每个 opid
 * 可能是跨类型操作符，因此并不完全是子查询自身会使用的等值操作符。我们使用
 * equality_ops_are_compatible() 检查兼容性。它会针对已声明支持操作符族内一致
 * 等值语义的索引 AM 检查操作符族成员关系，因此对于这里可能需要处理的所有操作符
 * 都应能给出可信的答案。）
 *
 * collid 在等值性方面还必须与子查询自身的 DISTINCT/GROUP BY/set-op 用于对该列
 * 去重的排序规则一致，否则子查询的唯一性不能延续到调用者的等值语义。如果两个
 * 排序规则相同，或两者都是确定性的（这种情况下两者都将等值归约为字节相等；参见
 * CREATE COLLATION），则它们在等值性方面一致。
 */
bool
query_is_distinct_for(Query *query, List *distinct_cols)
{
	ListCell   *l;
	DistinctColInfo *dcinfo;

	/*
	 * 如果 DISTINCT 子句中的所有列都出现在 colnos 中且操作符语义匹配，DISTINCT
	 * （包括 DISTINCT ON）可保证唯一性。对于普通 DISTINCT，即使 tlist 中存在 SRF
	 * 这也成立，因为它们全都是 DISTINCT 列，因此会在 Unique 步骤之前展开。但对于
	 * DISTINCT ON，规划器可能会将不属于 DISTINCT ON 或 ORDER BY 列的 SRF 推迟到
	 * Unique 步骤之后，这可能产生 DISTINCT ON 列的重复值；因此如果存在任何 tlist
	 * SRF，我们不能依赖 DISTINCT ON。
	 */
	if (query->distinctClause &&
		!(query->hasTargetSRFs && query->hasDistinctOn))
	{
		foreach(l, query->distinctClause)
		{
			SortGroupClause *sgc = (SortGroupClause *) lfirst(l);
			TargetEntry *tle = get_sortgroupclause_tle(sgc,
													   query->targetList);

			dcinfo = distinct_col_search(tle->resno, distinct_cols);
			if (dcinfo == NULL ||
				!equality_ops_are_compatible(dcinfo->opid, sgc->eqop) ||
				!collations_agree_on_equality(dcinfo->collid,
											  exprCollation((Node *) tle->expr)))
				break;			/* 如果没有匹配则提前退出 */
		}
		if (l == NULL)			/* 是否全部都有匹配？ */
			return true;
	}

	/*
	 * 否则，查询目标列表中的集合返回函数可能导致返回重复行，尽管在 tlist 求值之前
	 * 可能进行了分组。（如果所有 tlist SRF 都在 GROUP BY 列内，则会是安全的，因为
	 * 它们会在分组之前展开。但目前看来似乎不值得为此费力检查。）
	 */
	if (query->hasTargetSRFs)
		return false;

	/*
	 * 同样，如果所有分组列都出现在 colnos 中且操作符语义匹配，不带 GROUPING SETS
	 * 的 GROUP BY 可保证唯一性。
	 */
	if (query->groupClause && !query->groupingSets)
	{
		foreach(l, query->groupClause)
		{
			SortGroupClause *sgc = (SortGroupClause *) lfirst(l);
			TargetEntry *tle = get_sortgroupclause_tle(sgc,
													   query->targetList);

			dcinfo = distinct_col_search(tle->resno, distinct_cols);
			if (dcinfo == NULL ||
				!equality_ops_are_compatible(dcinfo->opid, sgc->eqop) ||
				!collations_agree_on_equality(dcinfo->collid,
											  exprCollation((Node *) tle->expr)))
				break;			/* 如果没有匹配则提前退出 */
		}
		if (l == NULL)			/* 是否全部都有匹配？ */
			return true;
	}
	else if (query->groupingSets)
	{
		List	   *gsets;

		/*
		 * 如果有带表达式的分组集，我们可能不具备唯一性，且分析会很困难。放弃。
		 */
		if (query->groupClause)
			return false;

		/*
		 * 如果没有 groupClause（因此没有分组表达式），我们可能有一个或多个空分组集。
		 * 如果只有一个，或者在 GROUP BY 上使用了 DISTINCT 子句，那么我们只返回一行，
		 * 肯定是唯一的。但否则，我们知道肯定不是唯一的。
		 */
		if (query->groupDistinct)
			return true;

		gsets = expand_grouping_sets(query->groupingSets, false, -1);

		return (list_length(gsets) == 1);
	}
	else
	{
		/*
		 * 如果没有 GROUP BY，但确实有聚合或 HAVING，那么结果至多一行，因此对于任何操作
		 * 符它肯定是唯一的。
		 */
		if (query->hasAggs || query->havingQual)
			return true;
	}

	/*
	 * 除了带 ALL 的情况外，UNION、INTERSECT、EXCEPT 都保证整个输出行的唯一性。
	 */
	if (query->setOperations)
	{
		SetOperationStmt *topop = castNode(SetOperationStmt, query->setOperations);

		Assert(topop->op != SETOP_NONE);

		if (!topop->all)
		{
			ListCell   *lg;

			/* 如果所有非 resjunk 输出列都在 colnos 中就可以了 */
			lg = list_head(topop->groupClauses);
			foreach(l, query->targetList)
			{
				TargetEntry *tle = (TargetEntry *) lfirst(l);
				SortGroupClause *sgc;

				if (tle->resjunk)
					continue;	/* 忽略 resjunk 列 */

				/* 非 resjunk 列应当有分组子句 */
				Assert(lg != NULL);
				sgc = (SortGroupClause *) lfirst(lg);
				lg = lnext(topop->groupClauses, lg);

				dcinfo = distinct_col_search(tle->resno, distinct_cols);
				if (dcinfo == NULL ||
					!equality_ops_are_compatible(dcinfo->opid, sgc->eqop) ||
					!collations_agree_on_equality(dcinfo->collid,
												  exprCollation((Node *) tle->expr)))
					break;		/* 如果没有匹配则提前退出 */
			}
			if (l == NULL)		/* 是否全部都有匹配？ */
				return true;
		}
	}

	/*
	 * XXX 是否还有其他我们可以轻松看出结果必然唯一的情况？
	 *
	 * 如果你确实向此函数添加了更多智能逻辑，请务必同步更新
	 * query_supports_distinctness()。
	 */

	return false;
}

/*
 * distinct_col_search - query_is_distinct_for 的子例程
 *
 * 如果 colno 匹配 distinct_cols 中某个条目的 colno 字段，则返回指向该条目的
 * 指针；否则返回 NULL。（通常 distinct_cols 不应包含重复的 colno，但如果包含，
 * 我们任意选择第一个匹配项。）
 */
static DistinctColInfo *
distinct_col_search(int colno, List *distinct_cols)
{
	foreach_ptr(DistinctColInfo, dcinfo, distinct_cols)
	{
		if (dcinfo->colno == colno)
			return dcinfo;
	}

	return NULL;
}


/*
 * innerrel_is_unique
 * 	  根据 "restrictlist" 中的连接子句，检查 innerrel 是否可被证明至多包含
 * 	  一行与来自 outerrel 的任意元组匹配的元组。
 *
 * 我们需要 innerrel 的实际 RelOptInfo，但用 Relids 标识 outerrel 就足够了。
 * 这种不对称性支持在构建 joinrel 之前使用此函数。（期望调用者也提供 joinrelids，
 * 只是为了省去重新计算。）
 *
 * 证明必须仅基于在执行时将成为 "joinquals" 而非 "otherquals" 的子句进行。对于
 * 内连接没有区别；但如果连接是外连接，我们必须忽略下推的过滤条件，因为它们将成为
 * "otherquals"。注意这意味着答案可能因 IS_OUTER_JOIN(jointype) 而异；由于我们
 * 缓存答案时不考虑这一点，调用者必须小心不要用 IS_OUTER_JOIN() 分类不同的
 * jointype 来调用此函数。
 *
 * 实际的证明由 is_innerrel_unique_for() 承担；此函数是一个主要负责缓存答案的
 * 前端。特别是，force_cache 参数允许覆盖关于是否缓存否定答案的内部启发式；如果
 * 发起的查询不属于正常的自底向上连接搜索序列，它应为 "true"。
 */
bool
innerrel_is_unique(PlannerInfo *root,
				   Relids joinrelids,
				   Relids outerrelids,
				   RelOptInfo *innerrel,
				   JoinType jointype,
				   List *restrictlist,
				   bool force_cache)
{
	return innerrel_is_unique_ext(root, joinrelids, outerrelids, innerrel,
								  jointype, restrictlist, force_cache, NULL);
}

/*
 * innerrel_is_unique_ext
 * 	  执行与 innerrel_is_unique() 相同的操作，但还会将 baserestrictinfo 列表中
 * 	  用于证明唯一性的额外子句设置到 (*extra_clauses) 中。
 *
 * 非 NULL 的 extra_clauses 表示我们正在为自连接进行检查，并相应地处理过滤后的
 * 子句。
 */
static bool
innerrel_is_unique_ext(PlannerInfo *root,
					   Relids joinrelids,
					   Relids outerrelids,
					   RelOptInfo *innerrel,
					   JoinType jointype,
					   List *restrictlist,
					   bool force_cache,
					   List **extra_clauses)
{
	MemoryContext old_context;
	ListCell   *lc;
	UniqueRelInfo *uniqueRelInfo;
	List	   *outer_exprs = NIL;
	bool		self_join = (extra_clauses != NULL);

	/* 没有连接子句时当然无法证明唯一性 */
	if (restrictlist == NIL)
		return false;

	/*
	 * 做一次快速检查，以排除肯定无法证明 innerrel 唯一性的情况。
	 */
	if (!rel_supports_distinctness(root, innerrel))
		return false;

	/*
	 * 查询缓存，查看我们是否已经设法证明 innerrel 对于此 outerrel 的任何子集都是
	 * 唯一的。对于非自连接搜索，我们不需要精确匹配，因为额外的 outerrel 不可能使
	 * innerrel 唯一性降低（更正式地说，连接到超集 outerrel 的 restrictlist 必须是
	 * 我们此前成功使用的条件的超集）。对于自连接搜索，我们要求 outerrel 精确匹配，
	 * 因为我们需要额外子句对我们的情况有效。此外，对于自连接检查我们对子句列表进行了
	 * 过滤。因此，我们只能将针对自连接搜索缓存的结果匹配给另一次自连接检查。
	 */
	foreach(lc, innerrel->unique_for_rels)
	{
		uniqueRelInfo = (UniqueRelInfo *) lfirst(lc);

		if ((!self_join && bms_is_subset(uniqueRelInfo->outerrelids, outerrelids)) ||
			(self_join && bms_equal(uniqueRelInfo->outerrelids, outerrelids) &&
			 uniqueRelInfo->self_join))
		{
			if (extra_clauses)
				*extra_clauses = uniqueRelInfo->extra_clauses;
			return true;		/* Success! */
		}
	}

	/*
	 * 反过来，我们可能已经确定此 outerrel 或其某个超集无法证明此 innerrel 唯一。
	 */
	foreach(lc, innerrel->non_unique_for_rels)
	{
		Relids		unique_for_rels = (Relids) lfirst(lc);

		if (bms_is_subset(outerrelids, unique_for_rels))
			return false;
	}

	/* 没有缓存信息，因此尝试进行证明。 */
	if (is_innerrel_unique_for(root, joinrelids, outerrelids, innerrel,
							   jointype, restrictlist,
							   self_join ? &outer_exprs : NULL))
	{
		/*
		 * 缓存肯定结果以备将来探测，并确保即使我们在 GEQO 中工作也将其保留在
		 * planner_cxt 中。
		 *
		 * 注意：有人可能会考虑尝试隔离出证明 innerrel 唯一的 outerrel 最小子集。但这
		 * 不值得麻烦，因为规划器是增量构建 joinrel 的，所以我们无论如何都会在任何超集
		 * 之前先看到最小充分的 outerrel。
		 */
		old_context = MemoryContextSwitchTo(root->planner_cxt);
		uniqueRelInfo = makeNode(UniqueRelInfo);
		uniqueRelInfo->outerrelids = bms_copy(outerrelids);
		uniqueRelInfo->self_join = self_join;
		uniqueRelInfo->extra_clauses = outer_exprs;
		innerrel->unique_for_rels = lappend(innerrel->unique_for_rels,
											uniqueRelInfo);
		MemoryContextSwitchTo(old_context);

		if (extra_clauses)
			*extra_clauses = outer_exprs;
		return true;			/* Success! */
	}
	else
	{
		/*
		 * outerrel 的所有连接条件都未能证明 innerrel 唯一，因此我们可以在将来的检查中
		 * 安全地拒绝此 outerrel 或其任意子集。
		 *
		 * 然而，在常规规划模式下，缓存这一结论完全没有意义；它不会再被查询，因为我们是
		 * 从小到大构建 joinrel 的。这仅在使用 GEQO 或其他尝试多次规划的规划器扩展时
		 * 有用。
		 *
		 * 此外，允许调用者覆盖该启发式并强制缓存；这对 reduce_unique_semijoins 很有用，
		 * 它在正常连接搜索开始之前调用此处。
		 */
		if (force_cache || root->assumeReplanning)
		{
			old_context = MemoryContextSwitchTo(root->planner_cxt);
			innerrel->non_unique_for_rels =
				lappend(innerrel->non_unique_for_rels,
						bms_copy(outerrelids));
			MemoryContextSwitchTo(old_context);
		}

		return false;
	}
}

/*
 * is_innerrel_unique_for
 * 	  根据 "restrictlist" 中的连接子句，检查 innerrel 是否可被证明至多包含
 * 	  一行与来自 outerrel 的任意元组匹配的元组。
 */
static bool
is_innerrel_unique_for(PlannerInfo *root,
					   Relids joinrelids,
					   Relids outerrelids,
					   RelOptInfo *innerrel,
					   JoinType jointype,
					   List *restrictlist,
					   List **extra_clauses)
{
	List	   *clause_list = NIL;
	ListCell   *lc;

	/*
	 * 搜索相对于外关系约束内关系的可归并连接子句。如果操作符是可归并连接的，那么它
	 * 对某个 B-树操作符类而言表现得像等值操作符，这正是我们想要的。可归并连接测试
	 * 还会排除包含易变函数的子句，因为我们无法依赖它们。
	 */
	foreach(lc, restrictlist)
	{
		RestrictInfo *restrictinfo = (RestrictInfo *) lfirst(lc);

		/*
		 * 如上所述，如果它是下推子句且我们位于外连接，我们就无法使用它。
		 */
		if (IS_OUTER_JOIN(jointype) &&
			RINFO_IS_PUSHED_DOWN(restrictinfo, joinrelids))
			continue;

		/* 如果它不是可归并连接子句则忽略 */
		if (!restrictinfo->can_join ||
			restrictinfo->mergeopfamilies == NIL)
			continue;			/* 不可归并连接 */

		/*
		 * 检查子句是否形如 "outer op inner" 或 "inner op outer"，如果是，则标记哪一侧
		 * 是内侧。
		 */
		if (!clause_sides_match_join(restrictinfo, outerrelids,
									 innerrel->relids))
			continue;			/* 不适合这些输入关系 */

		/* 好的，添加到列表 */
		clause_list = lappend(clause_list, restrictinfo);
	}

	/* 让 rel_is_distinct_for() 完成繁重工作 */
	return rel_is_distinct_for(root, innerrel, clause_list, extra_clauses);
}

/*
 * 在我们证明 toRemove 关系仅参与与 toKeep 之间不需要的唯一自连接之后，移除
 * toRemove 关系。
 *
 * 移除方式是从 jointree 中删除该关系的 RangeTblRef，然后将所有引用它的地方都
 * 指向我们保留的关系。附加到被移除关系上的所有条件由此成为剩余关系上的条件，
 * 这正是我们想要的：我们已经证明这两个关系选择的是相同的行。注意这一修改要求我们
 * 将这些条件上提到在语法上包围 toKeep 的某处。
 *
 * kmark 和 rmark 是保留关系和被移除关系的 PlanRowMark（如果有）。我们本可以
 * 重新定位它们，但调用者已经找到了它们。
 */
static void
remove_self_join_rel(PlannerInfo *root,
					 RelOptInfo *toKeep, RelOptInfo *toRemove,
					 PlanRowMark *kmark, PlanRowMark *rmark)
{
	Node	   *orphan_quals = NULL;
	int			nremoved = 0;
	Node	   *hoist_quals = NULL;
	bool		found_relid = false;

	Assert(toKeep->relid > 0);
	Assert(toRemove->relid > 0);

	/* 我们验证从 jointree 中恰好移除了一个引用 */
	root->parse->jointree = (FromExpr *)
		remove_rel_from_jointree((Node *) root->parse->jointree,
								 toRemove->relid,
								 &orphan_quals, &nremoved);
	if (nremoved != 1)
		elog(ERROR, "failed to find relation %d in jointree", toRemove->relid);
	/* 最顶层的 FromExpr 不可能消失，因此不会有任何内容成为孤立节点 */
	Assert(root->parse->jointree != NULL);
	Assert(orphan_quals == NULL);

	/*
	 * 替换对被移除关系的所有引用。注意这必须在 jointree 手术之后进行，否则我们将
	 * 无法区分两个关系的 RangeTblRef。
	 */
	ChangeVarNodes((Node *) root->parse, toRemove->relid, toKeep->relid, 0);

	/*
	 * processed_tlist 与 parse->targetList 共享部分但非全部节点，因此必须单独处理。
	 * （这没有危害：ChangeVarNodes 就地工作，且第二次访问共享节点时找不到任何要
	 * 更改的内容。）
	 */
	ChangeVarNodes((Node *) root->processed_tlist, toRemove->relid,
				   toKeep->relid, 0);

	/* append_rel_list 中也可能存在引用 */
	if (root->append_rel_list != NIL)
		ChangeVarNodes((Node *) root->append_rel_list, toRemove->relid,
					   toKeep->relid, 0);

	/* 清理因替换而被打乱的过滤条件 */
	fixup_selfjoin_jointree(root, (Node *) root->parse->jointree,
							toKeep->relid,
							&hoist_quals, &found_relid);
	/* 我们不应有任何剩余的过滤条件，且必须已经找到 toKeep */
	Assert(hoist_quals == NULL);
	Assert(found_relid);

	/*
	 * 如果被移除的关系有行标记（row mark），将其转移到剩余关系。
	 *
	 * 如果两个关系都有行标记，只需保留与剩余关系对应的那个，因为我们先前已经验证过
	 * 它们具有相同的强度。
	 */
	if (rmark)
	{
		if (kmark)
		{
			Assert(kmark->markType == rmark->markType);

			root->rowMarks = list_delete_ptr(root->rowMarks, rmark);
		}
		else
		{
			/* 此时不应有继承子关系。 */
			Assert(rmark->rti == rmark->prti);

			rmark->rti = rmark->prti = toKeep->relid;
		}
	}
}

/*
 * remove_rel_from_jointree
 * 		从查询的 jointree 中删除给定关系的 RangeTblRef。
 *
 * 这用于自连接消除，其中被移除关系的所有过滤条件都必须保留（它们之后会被转移到
 * 剩余关系上）。因此，如果删除 RangeTblRef 会使 JoinExpr 或 FromExpr 下面
 * 什么都没有，我们不能简单地丢弃该节点；我们将其过滤条件通过 *orphan_quals 交回
 * 给调用者，以便合并到仍然包含内容的最近外层节点中。这仅对内连接是有效的转换，
 * 但在这里 jointree 节点不可能在外连接处变空：remove_self_joins_one_group()
 * 坚持要求两个关系位于每个外连接的同一侧，因此我们保留的关系也必定在被清空的子树
 * 中。
 *
 * *nremoved 会加上被移除的 RangeTblRef 数量（应当恰好为一个，但由调用者检查）。
 */
static Node *
remove_rel_from_jointree(Node *jtnode, int relid,
						 Node **orphan_quals, int *nremoved)
{
	if (jtnode == NULL)
		return NULL;
	if (IsA(jtnode, RangeTblRef))
	{
		RangeTblRef *rtr = (RangeTblRef *) jtnode;

		if (rtr->rtindex == relid)
		{
			(*nremoved)++;
			return NULL;
		}
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		List	   *newfromlist = NIL;
		Node	   *sub_orphans = NULL;
		ListCell   *l;

		foreach(l, f->fromlist)
		{
			Node	   *newchild;

			newchild = remove_rel_from_jointree((Node *) lfirst(l), relid,
												&sub_orphans, nremoved);
			if (newchild != NULL)
				newfromlist = lappend(newfromlist, newchild);
		}
		f->fromlist = newfromlist;
		f->quals = merge_quals(sub_orphans, f->quals);
		if (newfromlist == NIL)
		{
			/* 这里什么也没剩下，因此将我们的过滤条件向上传递给父节点 */
			*orphan_quals = merge_quals(f->quals, *orphan_quals);
			return NULL;
		}
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;
		Node	   *sub_orphans = NULL;

		j->larg = remove_rel_from_jointree(j->larg, relid,
										   &sub_orphans, nremoved);
		j->rarg = remove_rel_from_jointree(j->rarg, relid,
										   &sub_orphans, nremoved);
		if (j->larg == NULL || j->rarg == NULL)
		{
			Node	   *surviving = (j->larg != NULL) ? j->larg : j->rarg;
			Node	   *quals = merge_quals(sub_orphans, j->quals);

			/* 如上所述，这只可能发生在内连接上 */
			Assert(j->jointype == JOIN_INNER);
			/* 我们不可能同时移除了两个子节点 */
			Assert(surviving != NULL);

			/*
			 * 用 FromExpr 替换该连接，以便幸存侧的行仍然受到该连接条件的过滤。
			 */
			return (Node *) makeFromExpr(list_make1(surviving), quals);
		}
		/* 幸存的子树绝不会向我们交回任何过滤条件 */
		Assert(sub_orphans == NULL);
	}
	else
		elog(ERROR, "unrecognized jointree node type: %d",
			 (int) nodeTag(jtnode));

	return jtnode;
}

/*
 * merge_quals
 * 		合并两个 jointree 过滤条件。
 *
 * quals1 应该是来自两个 jointree 层级中较低一层的过滤条件，以便这些过滤条件
 * 先被应用。
 *
 * jointree 过滤条件此时已经过 preprocess_expression() 处理，因此每个过滤条件
 * 要么是 NULL，要么是隐式 AND 的 List。
 */
static Node *
merge_quals(Node *quals1, Node *quals2)
{
	if (quals1 == NULL)
		return quals2;
	if (quals2 == NULL)
		return quals1;
	return (Node *) list_concat(castNode(List, quals1),
								castNode(List, quals2));
}

/*
 * fixup_selfjoin_jointree
 * 		在自连接消除将一个关系合并到另一个关系之后，清理查询的 jointree 过滤
 * 		条件。（relid 是保留的关系。）
 *
 * 有关每个过滤条件列表局部需要修复的内容，参见 fixup_selfjoin_quals()。此外，
 * 我们需要检查过滤条件是否引用了 relid，如果是，则确保将它们上提到语法上高于
 * relid 的某处。通过使用类似 remove_rel_from_jointree 中 "orphan_quals" 的
 * "hoist_quals" 输入/输出参数来完成此操作。（我们无法轻易将这些工作合并到单次
 * 遍历中，因为 remove_rel_from_jointree 必须在重新标记被移除关系的 Var 之前
 * 运行。）此外，如果发现以 jtnode 为根的子树包含 relid 的 RangeTblRef，则将
 * *found_relid 设为 true，以便我们知道何时停止上提过滤条件。如果某个过滤条件被
 * 上提，我们仅在它到达最终层级后才对其应用 fixup_selfjoin_quals()。此规则可提高
 * 检测到重复过滤条件的概率。
 */
static void
fixup_selfjoin_jointree(PlannerInfo *root, Node *jtnode, int relid,
						Node **hoist_quals, bool *found_relid)
{
	if (jtnode == NULL)
		return;
	if (IsA(jtnode, RangeTblRef))
	{
		RangeTblRef *rtr = (RangeTblRef *) jtnode;

		if (rtr->rtindex == relid)
		{
			Assert(!*found_relid);
			*found_relid = true;
		}
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		Node	   *sub_hoist_quals = NULL;
		bool		sub_found_relid = false;
		ListCell   *l;

		foreach(l, f->fromlist)
			fixup_selfjoin_jointree(root, (Node *) lfirst(l), relid,
									&sub_hoist_quals, &sub_found_relid);
		if (sub_found_relid)
		{
			/* 此 FromExpr 涵盖 relid，因此可以在这里停止上提过滤条件 */
			f->quals = merge_quals(sub_hoist_quals, f->quals);
			Assert(!*found_relid);
			*found_relid = true;
		}
		else
		{
			/* 我们可能还需要上提我们自己的一些过滤条件 */
			List	   *hoistable = NIL;
			List	   *keepable = NIL;

			foreach_ptr(Node, qual, castNode(List, f->quals))
			{
				if (bms_is_member(relid, pull_varnos(root, qual)))
					hoistable = lappend(hoistable, qual);
				else
					keepable = lappend(keepable, qual);
			}
			f->quals = (Node *) keepable;
			sub_hoist_quals = merge_quals(sub_hoist_quals, (Node *) hoistable);
			*hoist_quals = merge_quals(sub_hoist_quals, *hoist_quals);
		}
		f->quals = (Node *) fixup_selfjoin_quals(root,
												 castNode(List, f->quals),
												 relid);
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;
		Node	   *sub_hoist_quals = NULL;
		bool		sub_found_relid = false;

		fixup_selfjoin_jointree(root, j->larg, relid,
								&sub_hoist_quals, &sub_found_relid);
		fixup_selfjoin_jointree(root, j->rarg, relid,
								&sub_hoist_quals, &sub_found_relid);
		if (sub_found_relid)
		{
			/* 此 JoinExpr 涵盖 relid，因此可以在这里停止上提过滤条件 */
			j->quals = merge_quals(sub_hoist_quals, j->quals);
			Assert(!*found_relid);
			*found_relid = true;
		}
		else
		{
			/* 我们可能还需要上提我们自己的一些过滤条件 */
			List	   *hoistable = NIL;
			List	   *keepable = NIL;

			foreach_ptr(Node, qual, castNode(List, j->quals))
			{
				if (bms_is_member(relid, pull_varnos(root, qual)))
					hoistable = lappend(hoistable, qual);
				else
					keepable = lappend(keepable, qual);
			}
			j->quals = (Node *) keepable;
			sub_hoist_quals = merge_quals(sub_hoist_quals, (Node *) hoistable);
			/* 我们绝不应该需要将过滤条件上提到外连接之上 */
			Assert(sub_hoist_quals == NULL || j->jointype == JOIN_INNER);
			*hoist_quals = merge_quals(sub_hoist_quals, *hoist_quals);
		}
		j->quals = (Node *) fixup_selfjoin_quals(root,
												 castNode(List, j->quals),
												 relid);
	}
	else
		elog(ERROR, "unrecognized jointree node type: %d",
			 (int) nodeTag(jtnode));
}

/*
 * fixup_selfjoin_quals
 * 		在自连接消除之后清理一个过滤条件列表。
 *
 * 这里有两件事需要修复。首先，诸如 "t1.a = t2.a" 这样的连接子句已变成了
 * "t1.a = t1.a"。对于严格的可归并连接操作符，这意味着 "t1.a IS NOT NULL"，
 * 我们应当进行此替换，原因有二：
 * 1. 它通常会带来更好的选择率估算。
 * 2. 如果我们不这样做，EquivalenceClass 处理很可能会进行替换。虽然这本身没有
 *    直接危害，但那样我们就无法将其识别为用户编写的 "t1.a IS NOT NULL" 子句的
 *    重复项，从而再次导致糟糕的选择率估算。
 * 其次，原本分别针对两个关系编写的条件现在可能完全相同，而我们不想将同一条件
 * 应用两次（更不想重复计算其选择率）。
 *
 * 我们只处理列表的顶层合取项。在顶层，将 NULL 结果变为 FALSE 没有区别，但在
 * NOT 下方则不然，那会使 IS NOT NULL 替换无效。EquivalenceClass 处理不会应用
 * 于子句内部，且清理其中的重复项似乎得不偿失。此外，我们只考虑提及被合并目标
 * 关系的子句，以免改变对任何未涉及内容的处理。
 *
 * 由于这不是正确性问题而只是一个优化机会，我们同样不担心识别出现在不同过滤条件
 * 列表中的重复项。
 */
static List *
fixup_selfjoin_quals(PlannerInfo *root, List *quals, int relid)
{
	List	   *result = NIL;
	ListCell   *l;

	foreach(l, quals)
	{
		Node	   *qual = (Node *) lfirst(l);

		if (bms_is_member(relid, pull_varnos(root, qual)))
		{
			qual = replace_selfjoin_qual(qual);
			/* 如果替换使其成为重复项，则丢弃它 */
			if (list_member(result, qual))
				continue;
		}
		result = lappend(result, qual);
	}

	return result;
}

/*
 * replace_selfjoin_qual
 * 		如果是 "X = X" 过滤条件，则将其替换为 "X IS NOT NULL"。
 */
static Node *
replace_selfjoin_qual(Node *qual)
{
	OpExpr	   *opexpr;
	Node	   *leftop;
	Node	   *rightop;
	NullTest   *ntest;

	/* 查看它是否形如 "X op X" */
	if (!is_opclause(qual))
		return qual;
	opexpr = (OpExpr *) qual;
	if (list_length(opexpr->args) != 2)
		return qual;
	leftop = get_leftop((Expr *) opexpr);
	rightop = get_rightop((Expr *) opexpr);
	if (!equal(leftop, rightop))
		return qual;

	/*
	 * 该操作符必须是严格的且表现得像 B-树等值操作符，否则我们不能断定它对任何非空输入
	 * 都返回 true。而且输入最好不是易变的，否则两次求值的结果可能不一致。如果任一条件
	 * 不成立，该子句就不是等价条件的候选，因此无需担心它被 equivclass.c 替换。
	 */
	set_opfuncid(opexpr);
	if (!func_strict(opexpr->opfuncid))
		return qual;
	if (!op_mergejoinable(opexpr->opno, exprType(leftop)))
		return qual;
	if (contain_volatile_functions(leftop))
		return qual;

	/* 好的，替换它 */
	ntest = makeNode(NullTest);
	ntest->arg = (Expr *) leftop;
	ntest->nulltesttype = IS_NOT_NULL;
	ntest->argisrow = false;	/* 即使参数是复合类型也是正确的 */
	ntest->location = -1;
	return (Node *) ntest;
}

/*
 * split_selfjoin_quals
 * 		通过构建两个列表来处理 "joinquals"：一个包含连接两侧列/表达式相匹配的
 * 		过滤条件，另一个包含其余过滤条件。
 *
 * "joinquals" 必须仅包含 RTE_RELATION 与自身连接时的过滤条件。
 */
static void
split_selfjoin_quals(PlannerInfo *root, List *joinquals, List **selfjoinquals,
					 List **otherjoinquals, int from, int to)
{
	List	   *sjoinquals = NIL;
	List	   *ojoinquals = NIL;

	foreach_node(RestrictInfo, rinfo, joinquals)
	{
		OpExpr	   *expr;
		Node	   *leftexpr;
		Node	   *rightexpr;

		/*
		 * 由于给定的 joinquals 全部来自 generate_join_implied_equalities，它们应当看
		 * 起来像单关系表达式上的等值操作符。但还是检查一下。任何不像那样的内容都可以
		 * 丢进 ojoinquals。
		 */
		if (!rinfo->mergeopfamilies ||
			bms_num_members(rinfo->clause_relids) != 2 ||
			bms_membership(rinfo->left_relids) != BMS_SINGLETON ||
			bms_membership(rinfo->right_relids) != BMS_SINGLETON)
		{
			ojoinquals = lappend(ojoinquals, rinfo);
			continue;
		}

		expr = (OpExpr *) rinfo->clause;

		if (!IsA(expr, OpExpr) || list_length(expr->args) != 2)
		{
			ojoinquals = lappend(ojoinquals, rinfo);
			continue;
		}

		leftexpr = get_leftop(rinfo->clause);
		rightexpr = copyObject(get_rightop(rinfo->clause));

		if (leftexpr && IsA(leftexpr, RelabelType))
			leftexpr = (Node *) ((RelabelType *) leftexpr)->arg;
		if (rightexpr && IsA(rightexpr, RelabelType))
			rightexpr = (Node *) ((RelabelType *) rightexpr)->arg;

		/*
		 * 这是相当昂贵的操作，缩小了使用场景。例如，当我们把同一个 Var 转换为不同
		 * （但兼容）的类型时。
		 */
		ChangeVarNodes(rightexpr,
					   bms_singleton_member(rinfo->right_relids),
					   bms_singleton_member(rinfo->left_relids), 0);

		if (equal(leftexpr, rightexpr))
			sjoinquals = lappend(sjoinquals, rinfo);
		else
			ojoinquals = lappend(ojoinquals, rinfo);
	}

	*selfjoinquals = sjoinquals;
	*otherjoinquals = ojoinquals;
}

/*
 * 检查唯一性至少部分源自 baserestrictinfo 子句的情况。在这种情况下，我们有
 * 机会只返回一行（如果 SJ 两侧的此类子句相等）或什么也不返回（如果它们不同）。
 */
static bool
match_unique_clauses(PlannerInfo *root, RelOptInfo *outer, List *uclauses,
					 Index relid)
{
	foreach_node(RestrictInfo, rinfo, uclauses)
	{
		Expr	   *clause;
		Node	   *iclause;
		Node	   *c1;
		bool		matched = false;

		Assert(outer->relid > 0 && relid > 0);

		/* 我们只应考虑类似 f(R.x1,...,R.xN) == expr 的过滤条件。 */
		Assert(bms_is_empty(rinfo->left_relids) ^
			   bms_is_empty(rinfo->right_relids));

		clause = (Expr *) copyObject(rinfo->clause);
		ChangeVarNodes((Node *) clause, relid, outer->relid, 0);

		iclause = bms_is_empty(rinfo->left_relids) ? get_rightop(clause) :
			get_leftop(clause);
		c1 = bms_is_empty(rinfo->left_relids) ? get_leftop(clause) :
			get_rightop(clause);

		/*
		 * 将这些左侧和右侧与 outer 过滤条件的对应侧进行比较。如果未检测到任何匹配，
		 * 立即返回。
		 */
		foreach_node(RestrictInfo, orinfo, outer->baserestrictinfo)
		{
			Node	   *oclause;
			Node	   *c2;

			if (orinfo->mergeopfamilies == NIL)
				/* 不要考虑不类似于 "F(X)=G(Y)" 的子句 */
				continue;

			Assert(is_opclause(orinfo->clause));

			oclause = bms_is_empty(orinfo->left_relids) ?
				get_rightop(orinfo->clause) : get_leftop(orinfo->clause);
			c2 = (bms_is_empty(orinfo->left_relids) ?
				  get_leftop(orinfo->clause) : get_rightop(orinfo->clause));

			if (equal(iclause, oclause) && equal(c1, c2))
			{
				matched = true;
				break;
			}
		}

		if (!matched)
			return false;
	}

	return true;
}

/*
 * 在具有相同 Oid 的一组基关系中查找并移除唯一的自连接。
 *
 * 如果移除了任何连接，则返回 true。
 *
 * 移除之后，我们会继续搜索更多可移除的连接，尽管测试使用的派生数据现在部分过期。
 * 这是安全的，因为我们是在尝试证明一对候选关系必然匹配同一行，而过期数据只会
 * 遗漏过滤条件，绝不会凭空编造它们。被移除关系的过滤条件在 jointree 中移到了
 * 保留关系上，但没有移入其 baserestrictinfo，且没有其他派生数据发生变化。由适用
 * 过滤条件子集做出的证明在添加其余过滤条件后仍然有效，因为额外的过滤条件只会从
 * 连接中移除行。因此一轮遍历可能会漏掉后续轮次会发现的消除机会，但绝不会执行
 * 没有依据的消除。
 */
static bool
remove_self_joins_one_group(PlannerInfo *root, Relids relids)
{
	bool		removed = false;
	int			k;				/* 保留关系的索引 */
	int			r = -1;			/* 被移除关系的索引 */

	while ((r = bms_next_member(relids, r)) > 0)
	{
		RelOptInfo *rrel = root->simple_rel_array[r];

		/* k 遍历 r 之后的 relid */
		k = r;
		while ((k = bms_next_member(relids, k)) > 0)
		{
			Relids		joinrelids = NULL;
			RelOptInfo *krel = root->simple_rel_array[k];
			List	   *restrictlist;
			List	   *selfjoinquals;
			List	   *otherjoinquals;
			ListCell   *lc;
			bool		jinfo_check = true;
			PlanRowMark *kmark = NULL;
			PlanRowMark *rmark = NULL;
			List	   *uclauses = NIL;

			/* 健全性检查：这两个关系具有相同的 Oid。 */
			Assert(root->simple_rte_array[k]->relid ==
				   root->simple_rte_array[r]->relid);

			/*
			 * 如果两个关系不位于每个外连接的同一侧，就不可能消除它们的连接。否则，规划器
			 * 无法找到正确查询计划的任何变体。
			 */
			foreach(lc, root->join_info_list)
			{
				SpecialJoinInfo *info = (SpecialJoinInfo *) lfirst(lc);

				if ((bms_is_member(k, info->syn_lefthand) ^
					 bms_is_member(r, info->syn_lefthand)) ||
					(bms_is_member(k, info->syn_righthand) ^
					 bms_is_member(r, info->syn_righthand)))
				{
					jinfo_check = false;
					break;
				}
			}
			if (!jinfo_check)
				continue;

			/*
			 * 检查行标记（Row Mark）的等价性。如果两个关系具有不同强度的行标记（例如，一个
			 * 被 FOR UPDATE 锁定，另一个只是为了 EvalPlanQual 重检而持有
			 * ROW_MARK_REFERENCE），我们就无法移除该连接。
			 */
			foreach(lc, root->rowMarks)
			{
				PlanRowMark *rowMark = (PlanRowMark *) lfirst(lc);

				if (rowMark->rti == r)
				{
					Assert(rmark == NULL);
					rmark = rowMark;
				}
				else if (rowMark->rti == k)
				{
					Assert(kmark == NULL);
					kmark = rowMark;
				}

				if (kmark && rmark)
					break;
			}
			if (kmark && rmark && kmark->markType != rmark->markType)
				continue;

			/*
			 * 这里我们只处理基关系，因此它们的 relids 位集合只包含一个成员 —— 它们自身的
			 * relid。
			 */
			joinrelids = bms_add_member(joinrelids, r);
			joinrelids = bms_add_member(joinrelids, k);

			/*
			 * PHV 不应对移除自连接施加任何限制。
			 */

			/*
			 * 在此阶段，内关系和外关系的 joininfo 列表只能包含对更高层外连接必需且不会影响
			 * 此优化的子句。因此，我们可以避免调用 build_joinrel_restrictlist() 例程。
			 */
			restrictlist = generate_join_implied_equalities(root, joinrelids,
															rrel->relids,
															krel, NULL);
			if (restrictlist == NIL)
				continue;

			/*
			 * 处理 restrictlist 以将自连接过滤条件与其他过滤条件分离。例如，"x = x" 进入
			 * selfjoinquals，而 "a = b" 进入 otherjoinquals。
			 */
			split_selfjoin_quals(root, restrictlist, &selfjoinquals,
								 &otherjoinquals, rrel->relid, krel->relid);

			Assert(list_length(restrictlist) ==
				   (list_length(selfjoinquals) + list_length(otherjoinquals)));

			/*
			 * 为了对完全没有任何自连接子句的唯一退化情形启用 SJE，将 baserestrictinfo 添加
			 * 到此列表。该退化情形仅在两侧具有相同子句时有效，因此添加哪一侧都无所谓。
			 */
			selfjoinquals = list_concat(selfjoinquals, krel->baserestrictinfo);

			/*
			 * 确定 rrel 是否可能复制外行。由于我们可能使用的是连接过滤条件的子集，这里必须
			 * 绕过唯一关系缓存。当所有连接过滤条件都是自连接过滤条件时，可以使用
			 * force_cache == true；否则，我们最终可能会向缓存中放入假阴性结果。
			 */
			if (!innerrel_is_unique_ext(root, joinrelids, rrel->relids,
										krel, JOIN_INNER, selfjoinquals,
										list_length(otherjoinquals) == 0,
										&uclauses))
				continue;

			/*
			 * "uclauses" 是 outer->baserestrictinfo 中与索引关联的子句副本。我们通过将
			 * selfjoinquals 与唯一索引匹配证明了外关系对每个内行至多有一条匹配行。有时这并
			 * 不够。例如，当唯一索引是 (a,b) 时，出现 "WHERE s1.b = s2.b AND s1.a = 1 AND
			 * s2.a = 2"。当 uclauses 非空时，我们必须验证内关系的 baserestrictinfo 包含
			 * 相同的表达式，否则我们在连接两侧匹配的就不是同一行。
			 */
			if (!match_unique_clauses(root, rrel, uclauses, krel->relid))
				continue;

			/* 好的，从查询中移除 rrel */
			remove_self_join_rel(root, krel, rrel, kmark, rmark);
			removed = true;

			/*
			 * 由于关系 r 现已移除，我们不得继续寻找与它的匹配项。但我们可以继续扫描后面的
			 * relids 成员以查找其他连接对。
			 */
			break;
		}
	}

	return removed;
}

/*
 * 从 joinlist 中收集基关系的索引并尝试消除自连接。
 *
 * 如果移除了任何连接，则返回 true。
 */
static bool
remove_self_joins_recurse(PlannerInfo *root, List *joinlist)
{
	bool		removed = false;
	ListCell   *jl;
	Relids		relids = NULL;
	SelfJoinCandidate *candidates;
	int			i;
	int			j;
	int			numRels;

	/* 收集连接树的基关系索引 */
	foreach(jl, joinlist)
	{
		Node	   *jlnode = (Node *) lfirst(jl);

		if (IsA(jlnode, RangeTblRef))
		{
			int			varno = ((RangeTblRef *) jlnode)->rtindex;
			RangeTblEntry *rte = root->simple_rte_array[varno];

			/*
			 * 我们只将普通关系视为可移除的候选对象，且这些关系不应指定 TABLESAMPLE 子句。
			 * 移除带有 TABLESAMPLE 子句的关系可能会改变查询的语义。由于 UPDATE/DELETE 的
			 * EPQ 机制，目前无法消除与 Query->resultRelation 或 Query->mergeTargetRelation
			 * 关联的关系。
			 */
			if (rte->rtekind == RTE_RELATION &&
				rte->relkind == RELKIND_RELATION &&
				rte->tablesample == NULL &&
				varno != root->parse->resultRelation &&
				varno != root->parse->mergeTargetRelation)
			{
				Assert(!bms_is_member(varno, relids));
				relids = bms_add_member(relids, varno);
			}
		}
		else if (IsA(jlnode, List))
		{
			/* 在子 joinlist 内递归执行 SJE */
			removed |= remove_self_joins_recurse(root, (List *) jlnode);
		}
		else
			elog(ERROR, "unrecognized joinlist node type: %d",
				 (int) nodeTag(jlnode));
	}

	numRels = bms_num_members(relids);

	/* 如果此层级关系少于两个，则无需工作 */
	if (numRels < 2)
		return removed;			/* ……但不要漏报子层的移除 */

	/*
	 * 为了查找具有相同 oid 的关系，我们先构建一个候选数组，然后按 oid 对其排序。
	 */
	candidates = palloc_array(SelfJoinCandidate, numRels);
	i = -1;
	j = 0;
	while ((i = bms_next_member(relids, i)) >= 0)
	{
		candidates[j].relid = i;
		candidates[j].reloid = root->simple_rte_array[i]->relid;
		j++;
	}

	qsort(candidates, numRels, sizeof(SelfJoinCandidate),
		  self_join_candidates_cmp);

	/*
	 * 迭代地构成一组具有相同 oid 的关系索引，并启动在该组中检测自连接的例程。
	 *
	 * 我们在扫描过程中将已考虑的关系从 relids 中移除，因此该集合在结束时应当为空。
	 */
	i = 0;
	for (j = 1; j <= numRels; j++)
	{
		if (j == numRels || candidates[j].reloid != candidates[i].reloid)
		{
			if (j - i >= 2)
			{
				/* 创建一组具有相同 oid 的关系索引 */
				Relids		group = NULL;

				while (i < j)
				{
					group = bms_add_member(group, candidates[i].relid);
					i++;
				}
				relids = bms_del_members(relids, group);

				/* 尝试从该组中移除自连接 */
				removed |= remove_self_joins_one_group(root, group);
				bms_free(group);
			}
			else
			{
				/* 该组无需处理，直接将其从集合中丢弃 */
				while (i < j)
				{
					relids = bms_del_member(relids, candidates[i].relid);
					i++;
				}
			}
		}
	}

	Assert(bms_is_empty(relids));

	return removed;
}

/*
 * 按 oid 比较自连接候选对象。
 */
static int
self_join_candidates_cmp(const void *a, const void *b)
{
	const SelfJoinCandidate *ca = (const SelfJoinCandidate *) a;
	const SelfJoinCandidate *cb = (const SelfJoinCandidate *) b;

	if (ca->reloid != cb->reloid)
		return (ca->reloid < cb->reloid ? -1 : 1);
	else
		return 0;
}

/*
 * 查找并移除无用的自连接。
 *
 * 搜索关系与自身连接的连接。如果证明来自连接一侧的每个元组的连接子句在另一侧
 * 只能匹配同一物理行（或不匹配任何行），则可以从查询中消除该自连接。假定合适的
 * 连接子句形如 X = X，且可以替换为 NOT NULL 子句。
 *
 * 为了简单起见，我们不对特殊连接应用此优化。以下是我们在某些特定情况下可以采取
 * 的做法列表：
 * "a a1 semi join a a2"：由 reduce_unique_semijoins 简化为内连接，然后正常
 * 移除。
 * "a a1 anti join a a2"：可简化为带有 "outer quals AND (IS NULL on join
 * columns OR NOT inner quals)" 的扫描。
 * "a a1 left join a a2"：可简化为类似内连接的扫描，但连接列上不带 NOT NULL
 * 条件。
 * "a a1 left join (a a2 join b)"：无法简化，因为与 b 的连接既可能移除行也
 * 可能引入重复行。
 *
 * 为了搜索可移除的连接，我们按 Oid 对所有关系排序，遍历具有相同 Oid 的每个集合，
 * 并考虑该集合中的每一对关系。
 *
 * 为了移除该连接，我们从查询的 jointree 中删除参与关系之一，并将所有对它的引用
 * 重写为指向剩余关系。我们还必须修改它们的行标记。
 *
 * "joinlist" 是查询的顶层 joinlist；我们用它来识别可能彼此连接的关系组。
 *
 * 如果我们移除了任何自连接，则返回 true。如果是这样，调用者必须重新计算从
 * jointree 派生的所有内容，并且之后应当再次尝试连接简化，因为我们可能已经暴露
 * 了进行额外简化的机会。
 */
bool
remove_useless_self_joins(PlannerInfo *root, List *joinlist)
{
	/* 如果禁用了 SJE，或者 joinlist 少于 2 个成员，则跳过。 */
	if (!enable_self_join_elimination || joinlist == NIL ||
		(list_length(joinlist) == 1 && !IsA(linitial(joinlist), List)))
		return false;

	/* 尝试合并成对的自连接关系。 */
	return remove_self_joins_recurse(root, joinlist);
}
