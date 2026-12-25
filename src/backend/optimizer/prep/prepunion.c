/*-------------------------------------------------------------------------
 *
 * prepunion.c
 * 	  规划集合操作查询的例程。该文件名是早期仅实现了 UNION 时遗留下来的。
 *
 * 规划器中处理集合操作查询有两条代码路径。如果子查询完全由简单的
 * UNION ALL 操作组成，则将其转换为 "追加关系（append relation）"。否则，
 * 由本模块中的通用代码（plan_set_operations 及其子例程）处理。此处也有一些
 * 针对追加关系情况的支持代码，但大部分繁重工作是在其他地方完成的，尤其是
 * prepjointree.c 和 allpaths.c。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/prep/prepunion.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include <math.h>

#include "access/htup_details.h"
#include "catalog/pg_type.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/cost.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/planner.h"
#include "optimizer/prep.h"
#include "optimizer/tlist.h"
#include "parser/parse_coerce.h"
#include "port/pg_bitutils.h"
#include "utils/selfuncs.h"


static RelOptInfo *recurse_set_operations(Node *setOp, PlannerInfo *root,
										  SetOperationStmt *parentOp,
										  List *colTypes, List *colCollations,
										  List *refnames_tlist,
										  List **pTargetList,
										  bool *istrivial_tlist);
static RelOptInfo *generate_recursion_path(SetOperationStmt *setOp,
										   PlannerInfo *root,
										   List *refnames_tlist,
										   List **pTargetList);
static void build_setop_child_paths(PlannerInfo *root, RelOptInfo *rel,
									bool trivial_tlist, List *child_tlist,
									List *interesting_pathkeys,
									double *pNumGroups);
static RelOptInfo *generate_union_paths(SetOperationStmt *op, PlannerInfo *root,
										List *refnames_tlist,
										List **pTargetList);
static RelOptInfo *generate_nonunion_paths(SetOperationStmt *op, PlannerInfo *root,
										   List *refnames_tlist,
										   List **pTargetList);
static List *plan_union_children(PlannerInfo *root,
								 SetOperationStmt *top_union,
								 List *refnames_tlist,
								 List **tlist_list,
								 List **istrivial_tlist);
static void postprocess_setop_rel(PlannerInfo *root, RelOptInfo *rel);
static List *generate_setop_tlist(List *colTypes, List *colCollations,
								  Index varno,
								  bool hack_constants,
								  List *input_tlist,
								  List *refnames_tlist,
								  bool *trivial_tlist);
static List *generate_append_tlist(List *colTypes, List *colCollations,
								   List *input_tlists,
								   List *refnames_tlist);
static List *generate_setop_grouplist(SetOperationStmt *op, List *targetlist);
static PathTarget *create_setop_pathtarget(PlannerInfo *root, List *tlist,
										   List *child_pathlist);


/*
 * plan_set_operations
 *
 * 	  为集合操作（UNION/INTERSECT/EXCEPT）树规划查询
 *
 * 本例程仅处理给定查询的 setOperations 树。root->parse->sortClause 中
 * 请求的顶层 ORDER BY 将在返回 grouping_planner 后处理；LIMIT 也是如此。
 *
 * 我们返回一个 "upperrel" RelOptInfo，其中包含至少一条实现该集合操作树的
 * Path。此外，root->processed_tlist 会接收一个表示最顶层 setop 节点输出
 * 的目标列表。
 */
RelOptInfo *
plan_set_operations(PlannerInfo *root)
{
	Query	   *parse = root->parse;
	SetOperationStmt *topop = castNode(SetOperationStmt, parse->setOperations);
	Node	   *node;
	RangeTblEntry *leftmostRTE;
	Query	   *leftmostQuery;
	RelOptInfo *setop_rel;
	List	   *top_tlist;

	Assert(topop);

	/* 检查不支持的情况 */
	Assert(parse->jointree->fromlist == NIL);
	Assert(parse->jointree->quals == NULL);
	Assert(parse->groupClause == NIL);
	Assert(parse->havingQual == NULL);
	Assert(parse->windowClause == NIL);
	Assert(parse->distinctClause == NIL);

	/*
	 * 在外层查询层，等价类仅限于定义顶层目标项等价于相应子目标项的那些类。
	 * 不会发生任何等价类合并。标记合并已完成，以便我们构建路径键（pathkey）。
	 */
	Assert(root->eq_classes == NIL);
	root->ec_merging_done = true;

	/*
	 * 我们需要为每个叶子子查询构建 RelOptInfo，它们是此 Query 中的
	 * RTE_SUBQUERY 范围表项。为它们以及可能需要的 AppendRelInfo 准备索引数组。
	 */
	setup_simple_rel_arrays(root);

	/*
	 * 找到最左侧的组成 Query。我们需要将其列名用于所有生成的 tlist（否则
	 * SELECT INTO 将无法正常工作）。
	 */
	node = topop->larg;
	while (node && IsA(node, SetOperationStmt))
		node = ((SetOperationStmt *) node)->larg;
	Assert(node && IsA(node, RangeTblRef));
	leftmostRTE = root->simple_rte_array[((RangeTblRef *) node)->rtindex];
	leftmostQuery = leftmostRTE->subquery;
	Assert(leftmostQuery != NULL);

	/*
	 * 如果最顶层节点是递归 union，则需要进行特殊处理。
	 */
	if (root->hasRecursion)
	{
		setop_rel = generate_recursion_path(topop, root,
											leftmostQuery->targetList,
											&top_tlist);
	}
	else
	{
		bool		trivial_tlist;

		/*
		 * 在 setOperations 树上递归以生成集合操作的路径。最终输出路径应恰好具有
		 * 顶层节点输出所示的列类型。
		 */
		setop_rel = recurse_set_operations((Node *) topop, root,
										   NULL,	/* 无父节点 */
										   topop->colTypes, topop->colCollations,
										   leftmostQuery->targetList,
										   &top_tlist,
										   &trivial_tlist);
	}

	/* 必须将构建的 tlist 返回到 root->processed_tlist。 */
	root->processed_tlist = top_tlist;

	return setop_rel;
}

/*
 * recurse_set_operations
 * 	  递归处理集合操作树中的一个步骤
 *
 * setOp：当前步骤（可能是 SetOperationStmt 或叶子 RangeTblRef）
 * parentOp：父步骤，若无则为 NULL（但见下文）
 * colTypes：集合操作结果列数据类型的 OID 列表
 * colCollations：集合操作结果列排序规则的 OID 列表
 * refnames_tlist：用于获取列名的目标列表
 *
 * 除非父步骤希望从此步骤获取已排序的输出，否则 parentOp 应传入 NULL。
 * （"已排序" 是指 "按照结果列数据类型的默认 B-树操作符类排序"。）
 *
 * 返回该子树的 RelOptInfo，以及以下输出参数：
 * *pTargetList：接收子树顶层计划的完整 tlist
 * *istrivial_tlist：当且仅当父子之间的数据类型匹配时为 true。
 *
 * 如果 setOp 是叶子节点，此函数会规划子查询，但不会填充返回的 RelOptInfo
 * 的 pathlist。调用方将使用子查询的有用路径生成 SubqueryScan 路径（参见
 * build_setop_child_paths）。但此函数确实会为集合操作节点构建路径。
 *
 * pTargetList 输出参数在很大程度上与返回的 RelOptInfo 的 pathtarget 冗余，
 * 但目前我们仍需要它，因为此文件中的许多逻辑都依赖标志列被标记为 resjunk。
 * XXX 既然现在已没有标志列，从而也没有 resjunk 列，我们大概可以重构此文件，
 * 使其仅处理 pathtarget。
 *
 * 这里我们无需关心 typmod：集合操作输入与输出 typmod 之间唯一允许的差异是
 * 输入为特定 typmod 而输出为 -1，这不需要类型转换。
 */
static RelOptInfo *
recurse_set_operations(Node *setOp, PlannerInfo *root,
					   SetOperationStmt *parentOp,
					   List *colTypes, List *colCollations,
					   List *refnames_tlist,
					   List **pTargetList,
					   bool *istrivial_tlist)
{
	RelOptInfo *rel;

	*istrivial_tlist = true;	/* 暂且如此 */

	/* 防止因过度复杂的集合操作嵌套导致栈溢出 */
	check_stack_depth();

	if (IsA(setOp, RangeTblRef))
	{
		RangeTblRef *rtr = (RangeTblRef *) setOp;
		RangeTblEntry *rte = root->simple_rte_array[rtr->rtindex];
		Query	   *subquery = rte->subquery;
		PlannerInfo *subroot;
		List	   *tlist;
		bool		trivial_tlist;
		char	   *plan_name;

		Assert(subquery != NULL);

		/* 为该叶子子查询构建 RelOptInfo。 */
		rel = build_simple_rel(root, rtr->rtindex, NULL);

		/* plan_params 在当前查询层不应处于使用中 */
		Assert(root->plan_params == NIL);

		/*
		 * 为该子查询生成 subroot 和 Path。如果有 parentOp，则将其向下传递，以鼓励
		 * subquery_planner 考虑合适排序的路径。
		 */
		plan_name = choose_plan_name(root->glob, "setop", true);
		subroot = rel->subroot = subquery_planner(root->glob, subquery,
												  plan_name, root, NULL,
												  false, root->tuple_fraction,
												  parentOp);

		/*
		 * 基础查询不可能包含对集合操作树中其他基础查询的任何交叉引用。
		 */
		if (root->plan_params)
			elog(ERROR, "unexpected outer reference in set operation subquery");

		/* 确定该子查询合适的目标列表。 */
		tlist = generate_setop_tlist(colTypes, colCollations,
									 rtr->rtindex,
									 true,
									 subroot->processed_tlist,
									 refnames_tlist,
									 &trivial_tlist);
		rel->reltarget = create_pathtarget(root, tlist);

		/* 同时将完整的 tlist 返回给调用方 */
		*pTargetList = tlist;
		*istrivial_tlist = trivial_tlist;
	}
	else if (IsA(setOp, SetOperationStmt))
	{
		SetOperationStmt *op = (SetOperationStmt *) setOp;

		/* UNION 与 INTERSECT/EXCEPT 截然不同 */
		if (op->op == SETOP_UNION)
			rel = generate_union_paths(op, root,
									   refnames_tlist,
									   pTargetList);
		else
			rel = generate_nonunion_paths(op, root,
										  refnames_tlist,
										  pTargetList);

		/*
		 * 如有必要，添加一个 Result 节点以投影调用方请求的输出列。
		 *
		 * XXX 你其实不太想知道这个：setrefs.c 会对 Result 节点的 tlist 应用
		 * fix_upper_expr()。如果 generate_setop_tlist() 生成的 Var 与子计划对应的
		 * tlist 项不完全 equal()，这就会失败。但由于该子计划是由
		 * generate_union_paths() 或 generate_nonunion_paths() 生成的，从而其 tlist
		 * 是由 generate_append_tlist() 或 generate_setop_tlist() 生成的，所以这可以
		 * 正常工作。我们只需告诉 generate_setop_tlist() 使用 varno 0。
		 */
		if (!tlist_same_datatypes(*pTargetList, colTypes, false) ||
			!tlist_same_collations(*pTargetList, colCollations, false))
		{
			PathTarget *target;
			bool		trivial_tlist;
			ListCell   *lc;

			*pTargetList = generate_setop_tlist(colTypes, colCollations,
												0,
												false,
												*pTargetList,
												refnames_tlist,
												&trivial_tlist);
			*istrivial_tlist = trivial_tlist;
			target = create_pathtarget(root, *pTargetList);

			/* 对每条路径应用投影 */
			foreach(lc, rel->pathlist)
			{
				Path	   *subpath = (Path *) lfirst(lc);
				Path	   *path;

				Assert(subpath->param_info == NULL);
				path = apply_projection_to_path(root, subpath->parent,
												subpath, target);
				/* 如果必须添加 Result，则 path 与 subpath 不同 */
				if (path != subpath)
					lfirst(lc) = path;
			}

			/* 对每条部分路径应用投影 */
			foreach(lc, rel->partial_pathlist)
			{
				Path	   *subpath = (Path *) lfirst(lc);
				Path	   *path;

				Assert(subpath->param_info == NULL);

				/* 避免调用 apply_projection_to_path，以防存在多重引用 */
				path = (Path *) create_projection_path(root, subpath->parent,
													   subpath, target);
				lfirst(lc) = path;
			}
		}
		postprocess_setop_rel(root, rel);
	}
	else
	{
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(setOp));
		*pTargetList = NIL;
		rel = NULL;				/* 避免编译器告警 */
	}

	return rel;
}

/*
 * 为递归 UNION 节点生成路径
 */
static RelOptInfo *
generate_recursion_path(SetOperationStmt *setOp, PlannerInfo *root,
						List *refnames_tlist,
						List **pTargetList)
{
	RelOptInfo *result_rel;
	Path	   *path;
	RelOptInfo *lrel,
			   *rrel;
	Path	   *lpath;
	Path	   *rpath;
	List	   *lpath_tlist;
	bool		lpath_trivial_tlist;
	List	   *rpath_tlist;
	bool		rpath_trivial_tlist;
	List	   *tlist;
	List	   *groupList;
	double		dNumGroups;

	/* 解析器应该已经拒绝了其他情况 */
	if (setOp->op != SETOP_UNION)
		elog(ERROR, "only UNION queries can be recursive");
	/* 工作表 ID 应该已分配 */
	Assert(root->wt_param_id >= 0);

	/*
	 * 与常规 UNION 节点不同，分别处理左右输入，无意将它们合并为一个 Append。
	 */
	lrel = recurse_set_operations(setOp->larg, root,
								  NULL, /* 排序结果没有价值 */
								  setOp->colTypes, setOp->colCollations,
								  refnames_tlist,
								  &lpath_tlist,
								  &lpath_trivial_tlist);
	if (lrel->rtekind == RTE_SUBQUERY)
		build_setop_child_paths(root, lrel, lpath_trivial_tlist, lpath_tlist,
								NIL, NULL);
	lpath = lrel->cheapest_total_path;
	/* 右路径将需要查看左路径…… */
	root->non_recursive_path = lpath;
	rrel = recurse_set_operations(setOp->rarg, root,
								  NULL, /* 排序结果没有价值 */
								  setOp->colTypes, setOp->colCollations,
								  refnames_tlist,
								  &rpath_tlist,
								  &rpath_trivial_tlist);
	if (rrel->rtekind == RTE_SUBQUERY)
		build_setop_child_paths(root, rrel, rpath_trivial_tlist, rpath_tlist,
								NIL, NULL);
	rpath = rrel->cheapest_total_path;
	root->non_recursive_path = NULL;

	/*
	 * 为 RecursiveUnion 路径节点生成 tlist——与 Append 情况相同
	 */
	tlist = generate_append_tlist(setOp->colTypes, setOp->colCollations,
								  list_make2(lpath_tlist, rpath_tlist),
								  refnames_tlist);

	*pTargetList = tlist;

	/* 构建结果关系。 */
	result_rel = fetch_upper_rel(root, UPPERREL_SETOP,
								 bms_union(lrel->relids, rrel->relids));
	result_rel->reltarget = create_pathtarget(root, tlist);

	/*
	 * 如果是 UNION，确定分组操作符
	 */
	if (setOp->all)
	{
		groupList = NIL;
		dNumGroups = 0;
	}
	else
	{
		/* 确定分组语义 */
		groupList = generate_setop_grouplist(setOp, tlist);

		/* 这里仅支持哈希 */
		if (!grouping_is_hashable(groupList))
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
					 errmsg("could not implement recursive UNION"),
					 errdetail("All column datatypes must be hashable.")));

		/*
		 * 目前将非重复分组数取为等于输入总规模，即最坏情况。
		 */
		dNumGroups = lpath->rows + rpath->rows * 10;
	}

	/*
	 * 并创建路径节点。
	 */
	path = (Path *) create_recursiveunion_path(root,
											   result_rel,
											   lpath,
											   rpath,
											   result_rel->reltarget,
											   groupList,
											   root->wt_param_id,
											   dNumGroups);

	add_path(result_rel, path);
	postprocess_setop_rel(root, result_rel);
	return result_rel;
}

/*
 * build_setop_child_paths
 * 		为 "rel" 表示的集合操作子关系构建路径。
 *
 * "rel" 是 RTE_SUBQUERY 关系。我们已经在子查询的 subroot 内生成了路径；
 * 这里的任务是为 "rel" 创建 SubqueryScan 路径，表示对有用子查询路径的扫描。
 *
 * interesting_pathkeys：如果不为 NIL，则同时包含满足这些路径键的路径，并
 * 按需对未排序路径进行排序。
 * *pNumGroups：如果不为 NULL，则估算结果中非重复分组的数量并存储在那里。
 */
static void
build_setop_child_paths(PlannerInfo *root, RelOptInfo *rel,
						bool trivial_tlist, List *child_tlist,
						List *interesting_pathkeys, double *pNumGroups)
{
	RelOptInfo *final_rel;
	List	   *setop_pathkeys = rel->subroot->setop_pathkeys;
	ListCell   *lc;

	/* 如果不是子查询，就不可能是集合操作子关系 */
	Assert(rel->rtekind == RTE_SUBQUERY);

	/* 需要排序时，添加子关系等价类 */
	if (interesting_pathkeys != NIL)
		add_setop_child_rel_equivalences(root,
										 rel,
										 child_tlist,
										 interesting_pathkeys);

	/*
	 * 用估算输出行数、宽度等标记 rel。注意必须在生成外层查询路径之前完成此
	 * 操作，否则 cost_subqueryscan 会出问题。
	 */
	set_subquery_size_estimates(root, rel);

	/*
	 * 由于我们可能希望向该关系添加部分路径，必须正确设置其 consider_parallel
	 * 标志。
	 */
	final_rel = fetch_upper_rel(rel->subroot, UPPERREL_FINAL, NULL);
	rel->consider_parallel = final_rel->consider_parallel;

	/* 为 final_rel 中的任何有用路径生成子查询扫描路径 */
	foreach(lc, final_rel->pathlist)
	{
		Path	   *subpath = (Path *) lfirst(lc);
		List	   *pathkeys;
		Path	   *cheapest_input_path = final_rel->cheapest_total_path;
		bool		is_sorted;
		int			presorted_keys;

		/* 如果输入关系是哑（dummy）关系，将其传播到当前查询层 */
		if (is_dummy_rel(final_rel))
		{
			mark_dummy_rel(rel);
			continue;
		}

		/*
		 * 原样包含代价最低的路径，以便集合操作可以使用不要求输入有序的方法以较低
		 * 代价实现。
		 */
		if (subpath == cheapest_input_path)
		{
			/* 将 subpath 的 pathkey 转换为外层表示 */
			pathkeys = convert_subquery_pathkeys(root, rel, subpath->pathkeys,
												 make_tlist_from_pathtarget(subpath->pathtarget));

			/* 使用该 subpath 生成外层路径 */
			add_path(rel, (Path *) create_subqueryscan_path(root,
															rel,
															subpath,
															trivial_tlist,
															pathkeys,
															NULL));
		}

		/* 如果集合操作不需要有序路径，则跳过处理 */
		if (interesting_pathkeys == NIL)
			continue;

		/*
		 * 创建满足 setop_pathkeys 所需最终排序顺序的路径。这里我们会排序代价最低
		 * 的输入路径（如果尚未排序），并对任何部分有序的路径执行增量排序。
		 */
		is_sorted = pathkeys_count_contained_in(setop_pathkeys,
												subpath->pathkeys,
												&presorted_keys);

		if (!is_sorted)
		{
			double		limittuples = rel->subroot->limit_tuples;

			/*
			 * 至少尝试对代价最低的路径排序，并尝试对已经部分有序的任何路径进行增量
			 * 排序（当增量排序被禁用时，除非它是代价最低的输入路径，否则无需处理带有
			 * 预排序键的路径）。
			 */
			if (subpath != cheapest_input_path &&
				(presorted_keys == 0 || !enable_incremental_sort))
				continue;

			/*
			 * 无需同时考虑排序和增量排序。如果没有预排序键就执行排序，有预排序键就
			 * 执行增量排序。
			 */
			if (presorted_keys == 0 || !enable_incremental_sort)
				subpath = (Path *) create_sort_path(rel->subroot,
													final_rel,
													subpath,
													setop_pathkeys,
													limittuples);
			else
				subpath = (Path *) create_incremental_sort_path(rel->subroot,
																final_rel,
																subpath,
																setop_pathkeys,
																presorted_keys,
																limittuples);
		}

		/*
		 * subpath 现在已排序，因此将其添加到 pathlist。上面我们已经添加过
		 * cheapest_input_path，因此除非刚刚对它排过序，否则不要再次添加。
		 */
		if (subpath != cheapest_input_path)
		{
			/* 将 subpath 的 pathkey 转换为外层表示 */
			pathkeys = convert_subquery_pathkeys(root, rel, subpath->pathkeys,
												 make_tlist_from_pathtarget(subpath->pathtarget));

			/* 使用该 subpath 生成外层路径 */
			add_path(rel, (Path *) create_subqueryscan_path(root,
															rel,
															subpath,
															trivial_tlist,
															pathkeys,
															NULL));
		}
	}

	/* 如果 consider_parallel 为 false，则不应存在部分路径 */
	Assert(final_rel->consider_parallel ||
		   final_rel->partial_pathlist == NIL);

	/*
	 * 如果我们拥有子关系的部分路径，可以用它为当前关系构建部分路径。但除代价
	 * 最低的路径外，没有必要考虑任何其他路径。
	 */
	if (rel->consider_parallel && bms_is_empty(rel->lateral_relids) &&
		final_rel->partial_pathlist != NIL)
	{
		Path	   *partial_subpath;
		Path	   *partial_path;

		partial_subpath = linitial(final_rel->partial_pathlist);
		partial_path = (Path *)
			create_subqueryscan_path(root, rel, partial_subpath,
									 trivial_tlist,
									 NIL, NULL);
		add_partial_path(rel, partial_path);
	}

	postprocess_setop_rel(root, rel);

	/*
	 * 如果调用方需要，则估算分组数。如果子查询使用了分组或聚合，其输出大概
	 * 基本已经是唯一的；否则执行统计估算。
	 *
	 * XXX 你其实不太想知道这个：我们使用 subroot->parse 的原始目标列表表达式
	 * 来进行估算，而不是看似更合适的 subroot->processed_tlist。原因是如果
	 * 子查询本身是集合操作，它可能会返回一个包含由 generate_append_tlist 生成
	 * 的 "varno 0" Var 的 processed_tlist，而那些会让 estimate_num_groups 非常
	 * 困惑。我们应该摆脱 "varno 0" 这一权宜之计，但这需要重新设计集合操作的
	 * 语法解析树表示，以便每个集合操作的输出都有一个对应的 RTE。注意，我们
	 * 使用的是 subroot->parse 的目标列表而非 subquery 的目标列表，因为它经过
	 * 了自连接消除的修订。subquery 的目标列表可能包含对已移除 relid 的引用。
	 */
	if (pNumGroups)
	{
		PlannerInfo *subroot = rel->subroot;
		Query	   *subquery = subroot->parse;

		if (subquery->groupClause || subquery->groupingSets ||
			subquery->distinctClause || subroot->hasHavingQual ||
			subquery->hasAggs)
			*pNumGroups = rel->cheapest_total_path->rows;
		else
			*pNumGroups = estimate_num_groups(subroot,
											  get_tlist_exprs(subroot->parse->targetList, false),
											  rel->cheapest_total_path->rows,
											  NULL,
											  NULL);
	}
}

/*
 * 为 UNION 或 UNION ALL 节点生成路径
 */
static RelOptInfo *
generate_union_paths(SetOperationStmt *op, PlannerInfo *root,
					 List *refnames_tlist,
					 List **pTargetList)
{
	Relids		relids = NULL;
	RelOptInfo *result_rel;
	ListCell   *lc;
	ListCell   *lc2;
	ListCell   *lc3;
	AppendPathInput cheapest = {0};
	AppendPathInput ordered = {0};
	AppendPathInput partial = {0};
	bool		partial_paths_valid = true;
	bool		consider_parallel = true;
	List	   *rellist;
	List	   *tlist_list;
	List	   *trivial_tlist_list;
	List	   *tlist;
	List	   *groupList = NIL;
	Path	   *apath;
	Path	   *gpath = NULL;
	bool		try_sorted = false;
	List	   *union_pathkeys = NIL;

	/*
	 * 如果我的任何子节点是相同的 UNION 节点（相同的 op、all 标志和
	 * colTypes/colCollations），则它们可以合并到当前节点中，使我们只为这批节点
	 * 生成一个 Append/MergeAppend 和去重操作。递归查找此类节点。
	 */
	rellist = plan_union_children(root,
								  op,
								  refnames_tlist,
								  &tlist_list,
								  &trivial_tlist_list);

	/*
	 * 为 Append/MergeAppend 计划节点生成 tlist。
	 *
	 * 就 Append 而言，Append 计划的 tlist 并不重要，但为了上一层计划的利益，
	 * 我们无论如何都必须让它看起来合理。
	 */
	tlist = generate_append_tlist(op->colTypes, op->colCollations,
								  tlist_list, refnames_tlist);
	*pTargetList = tlist;

	/* 对于 UNION（而非 UNION ALL），如果可排序则尝试排序 */
	if (!op->all)
	{
		/* 确定分组语义 */
		groupList = generate_setop_grouplist(op, tlist);

		if (grouping_is_sortable(op->groupClauses))
		{
			try_sorted = true;
			/* 确定按整个目标列表排序的 pathkey */
			union_pathkeys = make_pathkeys_for_sortclauses(root, groupList,
														   tlist);

			root->query_pathkeys = union_pathkeys;
		}
	}

	/*
	 * 既然已经有了追加目标列表，就可以构建 union 子路径。
	 */
	forthree(lc, rellist, lc2, trivial_tlist_list, lc3, tlist_list)
	{
		RelOptInfo *rel = lfirst(lc);
		bool		trivial_tlist = lfirst_int(lc2);
		List	   *child_tlist = lfirst_node(List, lc3);

		/* 仅构建 union 子节点的路径 */
		if (rel->rtekind == RTE_SUBQUERY)
			build_setop_child_paths(root, rel, trivial_tlist, child_tlist,
									union_pathkeys, NULL);
	}

	/* 构建路径列表和 relid 集合。 */
	foreach(lc, rellist)
	{
		RelOptInfo *rel = lfirst(lc);
		Path	   *ordered_path;

		/*
		 * 记录这些 relid，以便下方能够识别正确的 UPPERREL_SETOP RelOptInfo。
		 */
		relids = bms_add_members(relids, rel->relids);

		/* 跳过任何被证明不产生行的 UNION 子节点 */
		if (is_dummy_rel(rel))
			continue;

		cheapest.subpaths = lappend(cheapest.subpaths,
									rel->cheapest_total_path);

		if (try_sorted)
		{
			ordered_path = get_cheapest_path_for_pathkeys(rel->pathlist,
														  union_pathkeys,
														  NULL,
														  TOTAL_COST,
														  false);

			if (ordered_path != NULL)
				ordered.subpaths = lappend(ordered.subpaths, ordered_path);
			else
			{
				/*
				 * 如果找不到已排序路径，就放弃尝试生成正确排序的子路径列表。当因 union
				 * 子节点类型不匹配而向目标列表添加了类型转换时，可能会发生这种情况。
				 */
				try_sorted = false;
			}
		}

		if (consider_parallel)
		{
			if (!rel->consider_parallel)
			{
				consider_parallel = false;
				partial_paths_valid = false;
			}
			else if (rel->partial_pathlist == NIL)
				partial_paths_valid = false;
			else
				partial.partial_subpaths = lappend(partial.partial_subpaths,
												   linitial(rel->partial_pathlist));
		}
	}

	/* 构建结果关系。 */
	result_rel = fetch_upper_rel(root, UPPERREL_SETOP, relids);
	result_rel->reltarget = create_setop_pathtarget(root, tlist,
													cheapest.subpaths);
	result_rel->consider_parallel = consider_parallel;
	result_rel->consider_startup = (root->tuple_fraction > 0);

	/* 如果所有 UNION 子节点都是哑（dummy）关系，则将结果关系设为哑关系 */
	if (cheapest.subpaths == NIL)
	{
		mark_dummy_rel(result_rel);

		return result_rel;
	}

	/*
	 * 使用每个 union 子节点代价最低的路径将子结果追加在一起。
	 */
	apath = (Path *) create_append_path(root, result_rel, cheapest,
										NIL, NULL, 0, false, -1);

	/*
	 * 估算分组数。目前我们只假设输出是唯一的——这对于 UNION 情况当然成立，
	 * 而且无论如何我们都想要最坏情况的估算。
	 */
	result_rel->rows = apath->rows;

	/*
	 * 现在考虑使用部分路径加上 Append 再加上 Gather 来完成同样的事情。
	 */
	if (partial_paths_valid)
	{
		Path	   *papath;
		int			parallel_workers = 0;

		/* 查找任何子路径请求的最高工作进程数。 */
		foreach(lc, partial.partial_subpaths)
		{
			Path	   *subpath = lfirst(lc);

			parallel_workers = Max(parallel_workers,
								   subpath->parallel_workers);
		}
		Assert(parallel_workers > 0);

		/*
		 * 如果允许使用并行追加，始终至少请求 log2(子节点数) 条路径。我们假设这种
		 * 情况下额外的工作进程会很有用，因为它们会分散到各个子节点上。具体公式
		 * 只是一个猜测；参见 add_paths_to_append_rel。
		 */
		if (enable_parallel_append)
		{
			parallel_workers = Max(parallel_workers,
								   pg_leftmost_one_pos32(list_length(partial.partial_subpaths)) + 1);
			parallel_workers = Min(parallel_workers,
								   max_parallel_workers_per_gather);
		}
		Assert(parallel_workers > 0);

		papath = (Path *)
			create_append_path(root, result_rel, partial,
							   NIL, NULL, parallel_workers,
							   enable_parallel_append, -1);
		gpath = (Path *)
			create_gather_path(root, result_rel, papath,
							   result_rel->reltarget, NULL, NULL);
	}

	if (!op->all)
	{
		double		dNumGroups;
		bool		can_sort = grouping_is_sortable(groupList);
		bool		can_hash = grouping_is_hashable(groupList);
		Path	   *first_path = linitial(cheapest.subpaths);

		/*
		 * 估算 UNION 的输出行数。当仅剩单个 UNION 子节点时，我们可以对该子节点
		 * 使用 estimate_num_groups()。必须小心，当该子节点是其他集合操作的结果
		 * 时不要这样做，因为目标列表会包含 varno==0 的 Var，而
		 * estimate_num_groups() 无法接受它们。
		 */
		if (list_length(cheapest.subpaths) == 1 &&
			first_path->parent->reloptkind != RELOPT_UPPER_REL)
		{
			dNumGroups = estimate_num_groups(root,
											 first_path->pathtarget->exprs,
											 first_path->rows,
											 NULL,
											 NULL);
		}
		else
		{
			/*
			 * 否则，目前将非重复分组数取为等于输入总规模，即最坏情况。这过于保守，
			 * 但目前不清楚如何获得真实规模的合理估算。另外还应注意到初学者倾向于
			 * 编写 UNION 而非 UNION ALL，即使他们并不预期存在任何重复……
			 */
			dNumGroups = apath->rows;
		}

		if (can_hash)
		{
			Path	   *path;

			/*
			 * 在 "apath" 上尝试哈希聚合计划。这是包含每个追加子节点的可用最低代价
			 * 路径。
			 */
			path = (Path *) create_agg_path(root,
											result_rel,
											apath,
											result_rel->reltarget,
											AGG_HASHED,
											AGGSPLIT_SIMPLE,
											groupList,
											NIL,
											NULL,
											dNumGroups);
			add_path(result_rel, path);

			/* 如果 Gather 路径有效，则在其上尝试哈希聚合 */
			if (gpath != NULL)
			{
				/* 哈希聚合计划——无需排序 */
				path = (Path *) create_agg_path(root,
												result_rel,
												gpath,
												result_rel->reltarget,
												AGG_HASHED,
												AGGSPLIT_SIMPLE,
												groupList,
												NIL,
												NULL,
												dNumGroups);
				add_path(result_rel, path);
			}
		}

		if (can_sort)
		{
			Path	   *path = apath;

			/* 在 Append 路径上尝试 Sort -> Unique */
			if (groupList != NIL)
				path = (Path *) create_sort_path(root, result_rel, path,
												 make_pathkeys_for_sortclauses(root, groupList, tlist),
												 -1.0);

			path = (Path *) create_unique_path(root,
											   result_rel,
											   path,
											   list_length(path->pathkeys),
											   dNumGroups);

			add_path(result_rel, path);

			/* 如果已设置 Gather 路径，则在其上尝试 Sort -> Unique */
			if (gpath != NULL)
			{
				path = gpath;

				path = (Path *) create_sort_path(root, result_rel, path,
												 make_pathkeys_for_sortclauses(root, groupList, tlist),
												 -1.0);

				path = (Path *) create_unique_path(root,
												   result_rel,
												   path,
												   list_length(path->pathkeys),
												   dNumGroups);
				add_path(result_rel, path);
			}
		}

		/*
		 * 如果我们设法在每个 union 子查询中都找到了具有正确 pathkey 的路径，则
		 * 尝试创建 MergeAppend 路径。
		 */
		if (try_sorted && groupList != NIL)
		{
			Path	   *path;

			path = (Path *) create_merge_append_path(root,
													 result_rel,
													 ordered.subpaths,
													 NIL,
													 union_pathkeys,
													 NULL);

			/* 并对 MergeAppend 执行去重 */
			path = (Path *) create_unique_path(root,
											   result_rel,
											   path,
											   list_length(tlist),
											   dNumGroups);

			add_path(result_rel, path);
		}
	}
	else
	{
		/* UNION ALL（保持原样） */
		add_path(result_rel, apath);

		if (gpath != NULL)
			add_path(result_rel, gpath);
	}

	return result_rel;
}

/*
 * 为 INTERSECT、INTERSECT ALL、EXCEPT 或 EXCEPT ALL 节点生成路径
 */
static RelOptInfo *
generate_nonunion_paths(SetOperationStmt *op, PlannerInfo *root,
						List *refnames_tlist,
						List **pTargetList)
{
	RelOptInfo *result_rel;
	RelOptInfo *lrel,
			   *rrel;
	double		save_fraction = root->tuple_fraction;
	Path	   *lpath,
			   *rpath,
			   *path;
	List	   *lpath_tlist,
			   *rpath_tlist,
			   *tlist,
			   *groupList;
	bool		lpath_trivial_tlist,
				rpath_trivial_tlist,
				result_trivial_tlist;
	List	   *nonunion_pathkeys = NIL;
	double		dLeftGroups,
				dRightGroups,
				dNumGroups,
				dNumOutputRows;
	bool		can_sort;
	bool		can_hash;
	SetOpCmd	cmd;

	/*
	 * 通知子节点获取所有元组。
	 */
	root->tuple_fraction = 0.0;

	/* 递归处理子节点 */
	lrel = recurse_set_operations(op->larg, root,
								  op,
								  op->colTypes, op->colCollations,
								  refnames_tlist,
								  &lpath_tlist,
								  &lpath_trivial_tlist);

	rrel = recurse_set_operations(op->rarg, root,
								  op,
								  op->colTypes, op->colCollations,
								  refnames_tlist,
								  &rpath_tlist,
								  &rpath_trivial_tlist);

	/*
	 * 为 SetOp 计划节点生成 tlist。
	 *
	 * 就 SetOp 而言，SetOp 计划的 tlist 并不重要，但为了上一层计划的利益，
	 * 我们无论如何都必须让它看起来合理。
	 */
	tlist = generate_setop_tlist(op->colTypes, op->colCollations,
								 0, false, lpath_tlist, refnames_tlist,
								 &result_trivial_tlist);

	/* 我们不应该需要在 tlist 中进行任何类型转换 */
	Assert(result_trivial_tlist);

	*pTargetList = tlist;

	/* 确定分组语义 */
	groupList = generate_setop_grouplist(op, tlist);

	/* 检查操作符是否支持排序或哈希 */
	can_sort = grouping_is_sortable(groupList);
	can_hash = grouping_is_hashable(groupList);
	if (!can_sort && !can_hash)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
		/* translator: %s is INTERSECT or EXCEPT */
				 errmsg("could not implement %s",
						(op->op == SETOP_INTERSECT) ? "INTERSECT" : "EXCEPT"),
				 errdetail("Some of the datatypes only support hashing, while others only support sorting.")));

	if (can_sort)
	{
		/* 确定按整个目标列表排序的 pathkey */
		nonunion_pathkeys = make_pathkeys_for_sortclauses(root, groupList,
														  tlist);

		root->query_pathkeys = nonunion_pathkeys;
	}

	/*
	 * 既然已经拥有了所有这些信息，就可以构建子路径。
	 */
	if (lrel->rtekind == RTE_SUBQUERY)
		build_setop_child_paths(root, lrel, lpath_trivial_tlist, lpath_tlist,
								nonunion_pathkeys, &dLeftGroups);
	else
		dLeftGroups = lrel->rows;
	if (rrel->rtekind == RTE_SUBQUERY)
		build_setop_child_paths(root, rrel, rpath_trivial_tlist, rpath_tlist,
								nonunion_pathkeys, &dRightGroups);
	else
		dRightGroups = rrel->rows;

	/* 撤销将 tuple_fraction 强制设为 0 的影响 */
	root->tuple_fraction = save_fraction;

	/*
	 * 对于 EXCEPT，我们必须将左输入放在前面。对于 INTERSECT，两种顺序都应
	 * 得到相同的结果，我们倾向于将较小的输入放在前面，以便：(a) 在哈希情况
	 * 下最小化哈希表的大小；(b) 提高利用执行器针对空左输入快速路径的机会。
	 * "较小" 是指分组数较少的那个。
	 */
	if (op->op != SETOP_EXCEPT && dLeftGroups > dRightGroups)
	{
		/* 需要交换两个输入 */
		RelOptInfo *tmprel;
		List	   *tmplist;
		double		tmpd;

		tmprel = lrel;
		lrel = rrel;
		rrel = tmprel;
		tmplist = lpath_tlist;
		lpath_tlist = rpath_tlist;
		rpath_tlist = tmplist;
		tmpd = dLeftGroups;
		dLeftGroups = dRightGroups;
		dRightGroups = tmpd;
	}

	lpath = lrel->cheapest_total_path;
	rpath = rrel->cheapest_total_path;

	/* 构建结果关系。 */
	result_rel = fetch_upper_rel(root, UPPERREL_SETOP,
								 bms_union(lrel->relids, rrel->relids));

	/*
	 * 创建 PathTarget 并相应设置宽度。对于 EXCEPT，由于集合操作结果不会包含
	 * 来自 rpath 的行，我们只计入 lpath 的宽度。对于 INTERSECT，则使用两个
	 * 输入路径。
	 */
	if (op->op == SETOP_EXCEPT)
		result_rel->reltarget = create_setop_pathtarget(root, tlist,
														list_make1(lpath));
	else
		result_rel->reltarget = create_setop_pathtarget(root, tlist,
														list_make2(lpath, rpath));

	/* 检查可证明为空的集合操作输入并添加短路路径。 */
	if (op->op == SETOP_EXCEPT)
	{
		/*
		 * 对于 EXCEPT，如果左侧是哑（dummy）关系，则无需检查右侧，因为扫描右侧以
		 * 查找要移除的元组并不会让左侧输入变得更空。
		 */
		if (is_dummy_rel(lrel))
		{
			mark_dummy_rel(result_rel);

			return result_rel;
		}

		/* 处理右输入为哑关系的 EXCEPT */
		if (is_dummy_rel(rrel))
		{
			if (op->all)
			{
				Path	   *apath;
				AppendPathInput append = {0};

				append.subpaths = list_make1(lpath);

				/*
				 * EXCEPT ALL：如果右输入是哑关系，那么我们可以直接扫描左输入。为了满足
				 * createplan.c 的要求，使用单子节点 Append 来处理集合操作目标列表与左输入
				 * 目标列表之间的转换。该 Append 将在 setrefs.c 中被移除。
				 */
				apath = (Path *) create_append_path(root, result_rel,
													append, NIL, NULL, 0,
													false, -1);

				add_path(result_rel, apath);

				return result_rel;
			}
			else
			{
				/*
				 * 要让右输入为哑关系的 EXCEPT 正常工作，意味着必须对左输入去重。这虽然
				 * 可以用 AggPath 完成，但似乎不值得费事。让下面常规的路径生成代码处理
				 * 这种情况即可。
				 */
			}
		}
	}
	else
	{
		/*
		 * 对于 INTERSECT，如果任一输入是哑关系，我们就可以将 result_rel 标记为
		 * 哑关系，因为与空关系求交绝不会产生任何结果。无论是 INTERSECT 还是
		 * INTERSECT ALL 都是如此。
		 */
		if (is_dummy_rel(lrel) || is_dummy_rel(rrel))
		{
			mark_dummy_rel(result_rel);

			return result_rel;
		}
	}

	/*
	 * 估算需要哈希表项的非重复分组数；对于 EXCEPT 这是左输入的规模，对于
	 * INTERSECT 则是较小输入的规模。同时估算最终输出行数。在非 ALL 情况下，
	 * 我们估算每个分组产生一行输出；在 ALL 情况下使用相关关系的规模。这当然
	 * 是最坏情况的估算，但我们需要保持保守。
	 */
	if (op->op == SETOP_EXCEPT)
	{
		dNumGroups = dLeftGroups;
		dNumOutputRows = op->all ? lpath->rows : dNumGroups;
	}
	else
	{
		dNumGroups = dLeftGroups;
		dNumOutputRows = op->all ? Min(lpath->rows, rpath->rows) : dNumGroups;
	}
	result_rel->rows = dNumOutputRows;

	/* 选择 SetOpCmd 类型 */
	switch (op->op)
	{
		case SETOP_INTERSECT:
			cmd = op->all ? SETOPCMD_INTERSECT_ALL : SETOPCMD_INTERSECT;
			break;
		case SETOP_EXCEPT:
			cmd = op->all ? SETOPCMD_EXCEPT_ALL : SETOPCMD_EXCEPT;
			break;
		default:
			elog(ERROR, "unrecognized set op: %d", (int) op->op);
			cmd = SETOPCMD_INTERSECT;	/* 避免编译器告警 */
			break;
	}

	/*
	 * 如果支持哈希，只需在代价最低的输入之上添加一个 SetOp。
	 */
	if (can_hash)
	{
		path = (Path *) create_setop_path(root,
										  result_rel,
										  lpath,
										  rpath,
										  cmd,
										  SETOP_HASHED,
										  groupList,
										  dNumGroups,
										  dNumOutputRows);
		add_path(result_rel, path);
	}

	/*
	 * 如果支持排序，则生成代价最低的已排序输入路径，并在其上添加一个 SetOp。
	 */
	if (can_sort)
	{
		List	   *pathkeys;
		Path	   *slpath,
				   *srpath;

		/* 先处理左输入…… */
		pathkeys = make_pathkeys_for_sortclauses(root,
												 groupList,
												 lpath_tlist);
		if (pathkeys_contained_in(pathkeys, lpath->pathkeys))
			slpath = lpath;		/* 代价最低的路径已经有序 */
		else
		{
			slpath = get_cheapest_path_for_pathkeys(lrel->pathlist,
													nonunion_pathkeys,
													NULL,
													TOTAL_COST,
													false);
			/* 子查询未能生成任何预排序路径？ */
			if (slpath == NULL)
				slpath = (Path *) create_sort_path(root,
												   lpath->parent,
												   lpath,
												   pathkeys,
												   -1.0);
		}

		/* 现在对右输入做同样处理。 */
		pathkeys = make_pathkeys_for_sortclauses(root,
												 groupList,
												 rpath_tlist);
		if (pathkeys_contained_in(pathkeys, rpath->pathkeys))
			srpath = rpath;		/* 代价最低的路径已经有序 */
		else
		{
			srpath = get_cheapest_path_for_pathkeys(rrel->pathlist,
													nonunion_pathkeys,
													NULL,
													TOTAL_COST,
													false);
			/* 子查询未能生成任何预排序路径？ */
			if (srpath == NULL)
				srpath = (Path *) create_sort_path(root,
												   rpath->parent,
												   rpath,
												   pathkeys,
												   -1.0);
		}

		path = (Path *) create_setop_path(root,
										  result_rel,
										  slpath,
										  srpath,
										  cmd,
										  SETOP_SORTED,
										  groupList,
										  dNumGroups,
										  dNumOutputRows);
		add_path(result_rel, path);
	}

	return result_rel;
}

/*
 * 上拉属性完全相同的 UNION 子节点，并对 N 路 UNION 下方的查询执行规划。
 *
 * 结果是一个包含子节点 Path 的 RelOptInfo 列表，每个作为叶子查询或非相同
 * setop 的后代节点各占一项。同时返回子节点目标列表和 is-trivial-tlist
 * 标志的并行列表。
 *
 * 注意：我们也可以将 UNION ALL 上拉到 UNION 中，因为无论如何非重复输出
 * 行之外的重复项都会丢失。
 */
static List *
plan_union_children(PlannerInfo *root,
					SetOperationStmt *top_union,
					List *refnames_tlist,
					List **tlist_list,
					List **istrivial_tlist)
{
	List	   *pending_rels = list_make1(top_union);
	List	   *result = NIL;
	List	   *child_tlist;
	bool		trivial_tlist;

	*tlist_list = NIL;
	*istrivial_tlist = NIL;

	while (pending_rels != NIL)
	{
		Node	   *setOp = linitial(pending_rels);

		pending_rels = list_delete_first(pending_rels);

		if (IsA(setOp, SetOperationStmt))
		{
			SetOperationStmt *op = (SetOperationStmt *) setOp;

			if (op->op == top_union->op &&
				(op->all == top_union->all || op->all) &&
				equal(op->colTypes, top_union->colTypes) &&
				equal(op->colCollations, top_union->colCollations))
			{
				/* 相同的 UNION，因此将子节点折叠进父节点 */
				pending_rels = lcons(op->rarg, pending_rels);
				pending_rels = lcons(op->larg, pending_rels);
				continue;
			}
		}

		/*
		 * 不相同，因此单独规划该子节点。
		 *
		 * 如果 top_union 不是 UNION ALL，那么我们希望从该子节点获取有序输出，因此
		 * 将 top_union 作为 parentOp 传入。注意这不一定是该子节点的直接
		 * SetOperationStmt 父节点，但这没关系：它是有效父节点。
		 */
		result = lappend(result, recurse_set_operations(setOp, root,
														top_union->all ? NULL : top_union,
														top_union->colTypes,
														top_union->colCollations,
														refnames_tlist,
														&child_tlist,
														&trivial_tlist));
		*tlist_list = lappend(*tlist_list, child_tlist);
		*istrivial_tlist = lappend_int(*istrivial_tlist, trivial_tlist);
	}

	return result;
}

/*
 * postprocess_setop_rel - 执行添加路径后所需的步骤
 */
static void
postprocess_setop_rel(PlannerInfo *root, RelOptInfo *rel)
{
	/*
	 * 目前我们不考虑允许 FDW 向该关系提供路径，但给扩展一个机会。
	 */
	if (create_upper_paths_hook)
		(*create_upper_paths_hook) (root, UPPERREL_SETOP,
									NULL, rel, NULL);

	/* 选择代价最低的路径 */
	set_cheapest(rel);
}

/*
 * 为集合操作计划节点生成目标列表
 *
 * colTypes：集合操作结果列数据类型的 OID 列表
 * colCollations：集合操作结果列排序规则的 OID 列表
 * varno：生成的 Var 中使用的 varno
 * hack_constants：为 true 时原样拷贝常量（见代码注释）
 * input_tlist：该节点输入节点的目标列表
 * refnames_tlist：用于获取列名的目标列表
 * trivial_tlist：输出参数，如果目标列表是平凡的则设为 true
 */
static List *
generate_setop_tlist(List *colTypes, List *colCollations,
					 Index varno,
					 bool hack_constants,
					 List *input_tlist,
					 List *refnames_tlist,
					 bool *trivial_tlist)
{
	List	   *tlist = NIL;
	int			resno = 1;
	ListCell   *ctlc,
			   *cclc,
			   *itlc,
			   *rtlc;
	TargetEntry *tle;
	Node	   *expr;

	*trivial_tlist = true;		/* 在证明并非如此之前默认为 true */

	forfour(ctlc, colTypes, cclc, colCollations,
			itlc, input_tlist, rtlc, refnames_tlist)
	{
		Oid			colType = lfirst_oid(ctlc);
		Oid			colColl = lfirst_oid(cclc);
		TargetEntry *inputtle = (TargetEntry *) lfirst(itlc);
		TargetEntry *reftle = (TargetEntry *) lfirst(rtlc);

		Assert(inputtle->resno == resno);
		Assert(reftle->resno == resno);
		Assert(!inputtle->resjunk);
		Assert(!reftle->resjunk);

		/*
		 * 生成引用输入列并具有适当数据类型和列名的列。必要时插入数据类型转换。
		 *
		 * 权宜之计：输入目标列表中的常量会被原样上拷，而不是作为子查询输出引用。
		 * 这主要是为了确保当我们尝试将其转换为输出列的数据类型时，UNKNOWN 常量能
		 * 得到正确处理。但这只在子查询扫描计划的第一层进行；我们不希望上层节点的
		 * 输出 tlist 中出现虚假常量！
		 *
		 * 注意拷贝常量本身并不要求我们将 tlist 标记为非平凡；参见 setrefs.c 中的
		 * trivial_subqueryscan()。
		 */
		if (hack_constants && inputtle->expr && IsA(inputtle->expr, Const))
			expr = (Node *) inputtle->expr;
		else
			expr = (Node *) makeVar(varno,
									inputtle->resno,
									exprType((Node *) inputtle->expr),
									exprTypmod((Node *) inputtle->expr),
									exprCollation((Node *) inputtle->expr),
									0);

		if (exprType(expr) != colType)
		{
			/*
			 * 注意：在这里应用 coerce_to_common_type 并不太妥当；一个显著问题是
			 * assign_expr_collations 从未在任何生成的节点上运行。目前这不成问题，因为
			 * 我们在下面强制设置了正确的对外排序规则。不过最好还是让解析器一开始就
			 * 为每个集合操作生成正确的输出 tlist。
			 */
			expr = coerce_to_common_type(NULL,	/* 这里没有 UNKNOWN */
										 expr,
										 colType,
										 "UNION/INTERSECT/EXCEPT");
			*trivial_tlist = false; /* 类型转换使其变为非平凡 */
		}

		/*
		 * 确保 tlist 项的对外排序规则与集合操作匹配。这是必要的，因为
		 * plan_set_operations() 将结果排序报告为 SortGroupClause 列表，这些子句
		 * 本身不携带排序规则，只是引用 tlist 项。如果未展示正确的排序规则，
		 * planner.c 在更高层查询中可能会做出错误处理。
		 *
		 * 注意我们使用 RelabelType 而非 CollateExpr，因为该表达式不再经过任何
		 * 进一步处理就会直接到达执行器。
		 */
		if (exprCollation(expr) != colColl)
		{
			expr = applyRelabelType(expr,
									exprType(expr), exprTypmod(expr), colColl,
									COERCE_IMPLICIT_CAST, -1, false);
			*trivial_tlist = false; /* 重标记使其变为非平凡 */
		}

		tle = makeTargetEntry((Expr *) expr,
							  (AttrNumber) resno++,
							  pstrdup(reftle->resname),
							  false);

		/*
		 * 按照约定，集合操作树中的所有输出列其 ressortgroupref 都等于其 resno。
		 * 某些情况下并不需要该引用，但这比稍后再修改 tlist 更整洁。
		 */
		tle->ressortgroupref = tle->resno;

		tlist = lappend(tlist, tle);
	}

	return tlist;
}

/*
 * 为集合操作 Append 节点生成目标列表
 *
 * colTypes：集合操作结果列数据类型的 OID 列表
 * colCollations：集合操作结果列排序规则的 OID 列表
 * input_tlists：Append 的子计划 tlist 列表
 * refnames_tlist：用于获取列名的目标列表
 *
 * Append 目标列表中的项应始终为简单 Var；我们只需确保它们具有正确的数据
 * 类型/typmod/排序规则。这些 Var 始终以 varno 0 生成。
 *
 * XXX varno 为零的方法存在一个问题：set_pathtarget_cost_width 无法为我们
 * 在此处创建的 tlist 计算出合理的宽度。但无论如何，我们都应该重构此代码
 * 以直接生成 PathTarget。
 */
static List *
generate_append_tlist(List *colTypes, List *colCollations,
					  List *input_tlists,
					  List *refnames_tlist)
{
	List	   *tlist = NIL;
	int			resno = 1;
	ListCell   *curColType;
	ListCell   *curColCollation;
	ListCell   *ref_tl_item;
	int			colindex;
	TargetEntry *tle;
	Node	   *expr;
	ListCell   *tlistl;
	int32	   *colTypmods;

	/*
	 * 先提取要使用的 typmod。
	 *
	 * 如果所有输入在某列的类型和 typmod 上都一致，则使用该 typmod；否则使用 -1。
	 */
	colTypmods = palloc_array(int32, list_length(colTypes));

	foreach(tlistl, input_tlists)
	{
		List	   *subtlist = (List *) lfirst(tlistl);
		ListCell   *subtlistl;

		curColType = list_head(colTypes);
		colindex = 0;
		foreach(subtlistl, subtlist)
		{
			TargetEntry *subtle = (TargetEntry *) lfirst(subtlistl);

			Assert(!subtle->resjunk);
			Assert(curColType != NULL);
			if (exprType((Node *) subtle->expr) == lfirst_oid(curColType))
			{
				/* 如果是第一个子计划则拷贝 typmod；否则比较 */
				int32		subtypmod = exprTypmod((Node *) subtle->expr);

				if (tlistl == list_head(input_tlists))
					colTypmods[colindex] = subtypmod;
				else if (subtypmod != colTypmods[colindex])
					colTypmods[colindex] = -1;
			}
			else
			{
				/* 类型不一致，因此将 typmod 强制设为 -1 */
				colTypmods[colindex] = -1;
			}
			curColType = lnext(colTypes, curColType);
			colindex++;
		}
		Assert(curColType == NULL);
	}

	/*
	 * 现在我们可以为 Append 构建 tlist。
	 */
	colindex = 0;
	forthree(curColType, colTypes, curColCollation, colCollations,
			 ref_tl_item, refnames_tlist)
	{
		Oid			colType = lfirst_oid(curColType);
		int32		colTypmod = colTypmods[colindex++];
		Oid			colColl = lfirst_oid(curColCollation);
		TargetEntry *reftle = (TargetEntry *) lfirst(ref_tl_item);

		Assert(reftle->resno == resno);
		Assert(!reftle->resjunk);
		expr = (Node *) makeVar(0,
								resno,
								colType,
								colTypmod,
								colColl,
								0);
		tle = makeTargetEntry((Expr *) expr,
							  (AttrNumber) resno++,
							  pstrdup(reftle->resname),
							  false);

		/*
		 * 按照约定，集合操作树中的所有输出列其 ressortgroupref 都等于其 resno。
		 * 某些情况下并不需要该引用，但这比稍后再修改 tlist 更整洁。
		 */
		tle->ressortgroupref = tle->resno;

		tlist = lappend(tlist, tle);
	}

	pfree(colTypmods);

	return tlist;
}

/*
 * generate_setop_grouplist
 * 		构建定义集合操作输出列排序/分组属性的 SortGroupClause 列表。
 *
 * 语法分析已经确定了这些属性并构建了合适的列表，只是各项尚未设置
 * sortgroupref，因为解析器的输出表示不包含每个集合操作的 tlist。因此这里
 * 我们需要做的是拷贝该列表并向其中填入合适的 sortgroupref（从目标列表
 * 拷贝）。
 */
static List *
generate_setop_grouplist(SetOperationStmt *op, List *targetlist)
{
	List	   *grouplist = copyObject(op->groupClauses);
	ListCell   *lg;
	ListCell   *lt;

	lg = list_head(grouplist);
	foreach(lt, targetlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(lt);
		SortGroupClause *sgc;

		Assert(!tle->resjunk);

		/* 非 resjunk 列的 sortgroupref 应等于 resno */
		Assert(tle->ressortgroupref == tle->resno);

		/* 非 resjunk 列应具有分组子句 */
		Assert(lg != NULL);
		sgc = (SortGroupClause *) lfirst(lg);
		lg = lnext(grouplist, lg);
		Assert(sgc->tleSortGroupRef == 0);

		sgc->tleSortGroupRef = tle->ressortgroupref;
	}
	Assert(lg == NULL);
	return grouplist;
}

/*
 * create_setop_pathtarget
 * 		执行常规的 create_pathtarget() 工作，并将结果 PathTarget 的宽度设置
 * 		为 child_pathlist 中各路径宽度的平均值（按各路径的估算行数加权）。
 *
 * 注意：这是必需的，因为集合操作目标列表使用 varno==0，这会导致按类型
 * 默认宽度估算，而不是基于来自集合操作子节点的列统计信息。
 */
static PathTarget *
create_setop_pathtarget(PlannerInfo *root, List *tlist, List *child_pathlist)
{
	PathTarget *reltarget;
	ListCell   *lc;
	double		parent_rows = 0;
	double		parent_size = 0;

	reltarget = create_pathtarget(root, tlist);

	/* 计算总行数和总大小。 */
	foreach(lc, child_pathlist)
	{
		Path	   *path = (Path *) lfirst(lc);

		parent_rows += path->rows;
		parent_size += path->parent->reltarget->width * path->rows;
	}

	if (parent_rows > 0)
		reltarget->width = rint(parent_size / parent_rows);

	return reltarget;
}
