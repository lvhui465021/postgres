/*-------------------------------------------------------------------------
 *
 * planmain.c
 * 	  用于规划单个查询的例程
 *
 * 名字里有什么玄机呢？规划器/优化器的顶层入口在 planner.c 中，并不像
 * 你可能从文件名猜想的那样在这里。但这里是规划基本连接操作的主要代码，
 * 剥离了子查询、继承、聚合、分组等特性。（那些都由 planner.c 处理。）
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/plan/planmain.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "optimizer/appendinfo.h"
#include "optimizer/clauses.h"
#include "optimizer/optimizer.h"
#include "optimizer/orclauses.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/placeholder.h"
#include "optimizer/planmain.h"


/*
 * query_planner
 * 	  为基本查询生成路径（即简化的计划）；该查询可能包含连接，但不包含
 * 	  更复杂的特性。
 *
 * 由于 query_planner 不处理顶层处理（分组、排序等），它本身无法选择
 * 最佳路径。相反，它返回顶层连接的 RelOptInfo，由调用方
 * （grouping_planner）在该关系的留存路径中进行选择。
 *
 * root 描述待规划的查询
 * qp_callback 是一个回调函数，用于在安全时机计算 query_pathkeys
 * qp_extra 是传给 qp_callback 的可选额外数据
 *
 * 注意：PlannerInfo 节点还包含一个 query_pathkeys 字段，它告知
 * query_planner 最终输出计划所需的排序顺序。该值在调用时 *不可用*，
 * 而是在我们完成查询等价类合并后由 qp_callback 计算。
 * （在完成等价类合并之前，我们无法构建规范路径键。）
 */
RelOptInfo *
query_planner(PlannerInfo *root,
			  query_pathkeys_callback qp_callback, void *qp_extra)
{
	Query	   *parse;
	List	   *joinlist;
	RelOptInfo *final_rel;

	/*
	 * 下面的连接简化步骤通过修改 parse->jointree 来工作，并且不会尝试
	 * 更新我们从中派生的信息。因此，每当其中某一步成功时，我们都必须丢弃
	 * 所有派生信息并从头重新计算，具体做法是循环跳转回 "restart"。我们不会
	 * 无限循环，因为每次成功的简化要么从连接树中删除一个基本关系，要么将
	 * 半连接转换为内连接，这两者都不会被后续步骤撤销。
	 *
	 * 这些初始断言用于检查入口处的状态是否过于复杂而无法由下面的代码恢复。
	 * 此时还不得存在任何 EquivalenceClass，并且我们应当只有顶层 JoinDomain。
	 */
	Assert(root->eq_classes == NIL);
	Assert(list_length(root->join_domains) == 1);

restart:
	parse = root->parse;

	/*
	 * 将从连接树派生的信息初始化为空。
	 *
	 * 此处务必重置下面各步骤将填充的每一个字段，因为我们可能会多次执行
	 * 这个循环。
	 *
	 * 注意：append_rel_list 在更早之前创建，因此不要在这里清除它；rowMarks
	 * 同理。如有必要，连接简化必须更新它们。
	 */
	root->all_baserels = NULL;
	root->outer_join_rels = NULL;
	root->all_query_rels = NULL;
	root->join_rel_list = NIL;
	root->join_rel_hash = NULL;
	root->join_rel_level = NULL;
	root->join_cur_level = 0;
	root->eq_classes = NIL;
	root->ec_merging_done = false;
	root->canon_pathkeys = NIL;
	root->left_join_clauses = NIL;
	root->right_join_clauses = NIL;
	root->full_join_clauses = NIL;
	root->join_info_list = NIL;
	root->last_rinfo_serial = 0;
	root->placeholder_list = NIL;
	root->placeholder_array = NULL;
	root->placeholder_array_size = 0;
	root->placeholdersFrozen = false;
	root->agg_clause_list = NIL;
	root->group_expr_list = NIL;
	root->tlist_vars = NIL;
	root->fkey_list = NIL;
	root->initial_rels = NIL;
	root->hasPseudoConstantQuals = false;

	/*
	 * 我们不想删除顶层连接域，而是去除其他连接域，以将列表重置为初始状态。
	 * deconstruct_jointree 会负责（重新）计算顶层连接域的 jd_relids。
	 */
	root->join_domains = list_truncate(root->join_domains, 1);

	/*
	 * 设置用于访问基本关系和 AppendRelInfo 的数组。
	 */
	setup_simple_rel_arrays(root);

	/*
	 * 在连接树仅为单个 RTE_RESULT 关系的平凡情况下，跳过此函数的其余
	 * 全部逻辑，直接创建一个 RelOptInfo 及其唯一的访问路径。这值得优化，
	 * 因为它适用于诸如 "SELECT expression" 和 "INSERT ... VALUES()" 这样的
	 * 常见情况。
	 */
	Assert(parse->jointree->fromlist != NIL);
	if (list_length(parse->jointree->fromlist) == 1)
	{
		Node	   *jtnode = (Node *) linitial(parse->jointree->fromlist);

		if (IsA(jtnode, RangeTblRef))
		{
			int			varno = ((RangeTblRef *) jtnode)->rtindex;
			RangeTblEntry *rte = root->simple_rte_array[varno];

			Assert(rte != NULL);
			if (rte->rtekind == RTE_RESULT)
			{
				/* 直接为它创建 RelOptInfo */
				final_rel = build_simple_rel(root, varno, NULL);

				/*
				 * 如果查询总体上允许并行，则检查限定条件是否受并行限制（parallel-restricted）。
				 * （此时无需检查 final_rel->reltarget，因为它当前为空。查询目标列表中
				 * 任何受并行限制的内容将在稍后处理。）在子查询中我们应始终执行此检查，
				 * 因为在父层级的并行路径中使用该子查询可能会很有用。在顶层这通常不值得
				 * 花费开销，因为仅包含 Result 的计划永远不值得并行化。不过，如果开启了
				 * debug_parallel_query，我们就希望尽可能在并行工作进程中执行 Result，
				 * 因此必须进行检查。
				 */
				if (root->glob->parallelModeOK &&
					(root->query_level > 1 ||
					 debug_parallel_query != DEBUG_PARALLEL_OFF))
					final_rel->consider_parallel =
						is_parallel_safe(root, parse->jointree->quals);

				/*
				 * 它唯一的路径是一个平凡的 Result 路径。我们在这里稍微取巧，使用了
				 * GroupResultPath，因为这样就可以直接把限定条件塞进去而无需预处理。
				 * （不过换个角度看，不带 FROM 的 SELECT 也算一种退化的分组情况，所以
				 * 也算不上太取巧。）
				 */
				add_path(final_rel, (Path *)
						 create_group_result_path(root, final_rel,
												  final_rel->reltarget,
												  (List *) parse->jointree->quals));

				/* 选择代价最低的路径（这种情况下相当容易...） */
				set_cheapest(final_rel);

				/*
				 * 填充 all_result_relids 和 leaf_result_relids，以防有地方会查看它们
				 * （撰写本文时，核心代码不会）。此处必须与下面的类似代码段保持一致。
				 */
				if (parse->resultRelation)
				{
					int			rti = parse->resultRelation;
					RangeTblEntry *res_rte = root->simple_rte_array[rti];

					root->all_result_relids = bms_make_singleton(rti);
					if (!res_rte->inh)
						root->leaf_result_relids = bms_make_singleton(rti);
				}

				/*
				 * 我们不需要运行 generate_base_implied_equalities，但确实需要假装
				 * EC 合并已经完成。
				 */
				root->ec_merging_done = true;

				/*
				 * 我们仍然需要调用 qp_callback，以防遇到类似 "SELECT 2+2 ORDER BY 1"
				 * 这样的情况。
				 */
				(*qp_callback) (root, qp_extra);

				return final_rel;
			}
		}
	}

	/*
	 * 为查询中使用的所有基本关系构建 RelOptInfo 节点。appendrel 成员关系
	 * （"other rel"）将在稍后添加。
	 *
	 * 注意：我们通过搜索连接树而不是扫描范围表来查找基本关系，原因是范围表
	 * 中可能包含并未实际参与查询的关系的 RTE，例如视图。我们不想为它们创建
	 * RelOptInfo。
	 */
	add_base_rels_to_query(root, (Node *) parse->jointree);

	/* 移除所有冗余的 GROUP BY 列 */
	remove_useless_groupby_columns(root);

	/*
	 * 检查目标列表和连接树，为所有被引用的 Var 向基本关系的目标列表添加
	 * 条目，并为所有被引用的 PlaceHolderVar 生成 PlaceHolderInfo 条目。
	 * 约束子句和连接子句被添加到所提及关系的相应列表中。我们还会为可证明
	 * 等价的表达式构建 EquivalenceClass。此外还构建 SpecialJoinInfo 列表
	 * 来保存连接顺序限制信息。最后，构建一个目标 joinlist 供 make_one_rel()
	 * 使用。
	 */
	build_base_rel_tlists(root, root->processed_tlist);

	find_placeholders_in_jointree(root);

	find_lateral_references(root);

	joinlist = deconstruct_jointree(root);

	/*
	 * 现在已经构建好了等价类，重新考虑所有被推迟的外连接限定条件。
	 * （这可能会导致等价类的进一步添加或合并。）
	 */
	reconsider_outer_join_clauses(root);

	/*
	 * 如果我们形成了任何等价类，则酌情生成额外的约束子句。
	 * （隐含的连接子句会在稍后动态生成。）
	 */
	generate_base_implied_equalities(root);

	/*
	 * 我们已完成等价集合的合并，因此现在可以生成规范形式的路径键；
	 * 于是计算 query_pathkeys 以及 PlannerInfo 中的其他 pathkeys 字段。
	 */
	(*qp_callback) (root, qp_extra);

	/*
	 * 检查在子查询上拉期间生成的所有"占位符"表达式。确保它们所需的 Var
	 * 被标记为在相关的连接层级需要。这必须在连接消除之前完成，因为它可能
	 * 会导致 Var 或占位符在某个连接上方被需要，而此前并未这样标记。
	 */
	fix_placeholder_input_needed_levels(root);

	/*
	 * 移除所有无用的外连接。理想情况下这应在连接树预处理期间完成，但直到
	 * 构建了基本关系数据结构并对限定条件子句完成分类后，才具备所需的信息。
	 * 如果我们移除了一个连接，则循环回到顶部，重做迄今为止所做的工作。
	 */
	if (remove_useless_outer_joins(root))
		goto restart;

	/*
	 * 同样，将内侧关系唯一的半连接归约为普通内连接。同理，由于此前缺少
	 * 所需信息，现在才能执行此操作；而且如果发现任何可简化之处，我们必须
	 * 重新循环。
	 */
	if (reduce_unique_semijoins(root))
		goto restart;

	/*
	 * 移除基于唯一列的自连接。同样，这无法在更早的时候完成，而且如果发现
	 * 任何可移除的连接，我们必须重新循环。
	 */
	if (remove_useless_self_joins(root, joinlist))
		goto restart;

	/*
	 * 不再有适用的连接简化，因此结束循环。此点之后的代码无需支持重启。
	 */

	/*
	 * 现在按需将"占位符"分发给基本关系。这必须在连接消除之后完成，因为
	 * 消除操作可能会改变占位符是否可在基本关系处求值。
	 */
	add_placeholders_to_base_rels(root);

	/*
	 * 现在已经最终确定了 PlaceHolderVar 的求值层级，构建横向引用集合。
	 */
	create_lateral_join_info(root);

	/*
	 * 将外键与等价类和连接限定条件匹配。这必须在最终确定等价类之后完成，
	 * 并且等到连接消除之后也很有用，这样可以跳过处理涉及已移除关系的外键。
	 */
	match_foreign_keys_to_quals(root);

	/*
	 * 查找可从中提取单关系约束 OR 子句的连接 OR 子句。
	 */
	extract_restriction_or_clauses(root);

	/*
	 * 检查是否适用预先聚合，若适用，则设置 root->agg_clause_list 和
	 * root->group_expr_list。
	 */
	setup_eager_aggregation(root);

	/*
	 * 如果存在结果关系，则初始化 all_result_relids 以包含它；如果已验证
	 * 它是非继承的，则将其标记为叶子目标。如果结果关系有子关系，
	 * add_other_rels_to_query() 会扩展这些集合。
	 */
	if (parse->resultRelation)
	{
		int			rti = parse->resultRelation;
		RangeTblEntry *rte = root->simple_rte_array[rti];

		root->all_result_relids = bms_make_singleton(rti);
		if (!rte->inh)
			root->leaf_result_relids = bms_make_singleton(rti);
	}

	/*
	 * 现在通过为其子关系添加 "otherrel" 来展开 appendrel。我们将此步骤推迟
	 * 到最后，以便每个基本关系都拥有尽可能多的可用信息（包括所有约束子句）。
	 * 这使我们能够剪枝掉不满足约束子句的分区。另外注意，诸如 lateral_relids
	 * 之类的一些信息在此处从基本关系传播到 otherrel，因此我们必须已经计算
	 * 完它们。
	 */
	add_other_rels_to_query(root);

	/*
	 * 将所有 UPDATE/DELETE/MERGE 行标识变量分发到目标关系。这必须在完成
	 * appendrel 展开之后才能执行。
	 */
	distribute_row_identity_vars(root);

	/*
	 * 准备执行主要规划。
	 */
	final_rel = make_one_rel(root, joinlist);

	/* 检查我们至少得到了一条可用路径 */
	if (!final_rel || !final_rel->cheapest_total_path ||
		final_rel->cheapest_total_path->param_info != NULL)
		elog(ERROR, "failed to construct the join relation");

	return final_rel;
}
