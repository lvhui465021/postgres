/*-------------------------------------------------------------------------
 *
 * joinpath.c
 * 	  用于查找处理一组连接的所有可能路径的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/path/joinpath.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "executor/executor.h"
#include "foreign/fdwapi.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/placeholder.h"
#include "optimizer/planmain.h"
#include "optimizer/restrictinfo.h"
#include "utils/lsyscache.h"
#include "utils/typcache.h"

/* 供插件在 add_paths_to_joinrel() 中获取控制权的钩子 */
set_join_pathlist_hook_type set_join_pathlist_hook = NULL;
join_path_setup_hook_type join_path_setup_hook = NULL;

/*
 * 执行分区连接（partitionwise join）时，由父关系参数化的路径可以被视为由其
 * 任意子关系参数化。这些宏简化了对这类情况的检查。注意参数会被多次求值。
 */
#define PATH_PARAM_BY_PARENT(path, rel)	\
	((path)->param_info && bms_overlap(PATH_REQ_OUTER(path),	\
									   (rel)->top_parent_relids))
#define PATH_PARAM_BY_REL_SELF(path, rel)  \
	((path)->param_info && bms_overlap(PATH_REQ_OUTER(path), (rel)->relids))

#define PATH_PARAM_BY_REL(path, rel)	\
	(PATH_PARAM_BY_REL_SELF(path, rel) || PATH_PARAM_BY_PARENT(path, rel))

static void try_partial_mergejoin_path(PlannerInfo *root,
									   RelOptInfo *joinrel,
									   Path *outer_path,
									   Path *inner_path,
									   List *pathkeys,
									   List *mergeclauses,
									   List *outersortkeys,
									   List *innersortkeys,
									   JoinType jointype,
									   JoinPathExtraData *extra);
static void sort_inner_and_outer(PlannerInfo *root, RelOptInfo *joinrel,
								 RelOptInfo *outerrel, RelOptInfo *innerrel,
								 JoinType jointype, JoinPathExtraData *extra);
static void match_unsorted_outer(PlannerInfo *root, RelOptInfo *joinrel,
								 RelOptInfo *outerrel, RelOptInfo *innerrel,
								 JoinType jointype, JoinPathExtraData *extra);
static void consider_parallel_nestloop(PlannerInfo *root,
									   RelOptInfo *joinrel,
									   RelOptInfo *outerrel,
									   RelOptInfo *innerrel,
									   JoinType jointype,
									   JoinPathExtraData *extra);
static void consider_parallel_mergejoin(PlannerInfo *root,
										RelOptInfo *joinrel,
										RelOptInfo *outerrel,
										RelOptInfo *innerrel,
										JoinType jointype,
										JoinPathExtraData *extra,
										Path *inner_cheapest_total);
static void hash_inner_and_outer(PlannerInfo *root, RelOptInfo *joinrel,
								 RelOptInfo *outerrel, RelOptInfo *innerrel,
								 JoinType jointype, JoinPathExtraData *extra);
static List *select_mergejoin_clauses(PlannerInfo *root,
									  RelOptInfo *joinrel,
									  RelOptInfo *outerrel,
									  RelOptInfo *innerrel,
									  List *restrictlist,
									  JoinType jointype,
									  bool *mergejoin_allowed);
static void generate_mergejoin_paths(PlannerInfo *root,
									 RelOptInfo *joinrel,
									 RelOptInfo *innerrel,
									 Path *outerpath,
									 JoinType jointype,
									 JoinPathExtraData *extra,
									 bool useallclauses,
									 Path *inner_cheapest_total,
									 List *merge_pathkeys,
									 bool is_partial);


/*
 * add_paths_to_joinrel
 * 	  给定一个连接关系以及可构成它的两个组成关系，分别以这两个组成关系作为
 * 	  外侧和内侧关系，考虑所有可能的路径。如果这些路径在与现有路径的比较中
 * 	  胜出，就将其添加到连接关系的 pathlist 中（并移除被这些路径支配的任何
 * 	  现有路径）。
 *
 * 修改 joinrel 节点的 pathlist 字段，使其包含截至目前找到的最佳路径。
 *
 * jointype 不一定与 sjinfo->jointype 相同；如果我们正在考虑以 sjinfo 中指示
 * 的相反方向连接两个关系，它可能会被"翻转"。
 *
 * 此外，本例程接受特殊的 JoinType 值 JOIN_UNIQUE_OUTER 和 JOIN_UNIQUE_INNER，
 * 以指示外侧或内侧关系已去重，随后应执行常规内连接。然而，不允许这些值传播到
 * 本例程之外。路径代价估算代码以及 match_unsorted_outer 可能需要识别它正在
 * 处理此类情况——名义上的连接类型 INNER 与 sjinfo->jointype == JOIN_SEMI
 * 的组合即表明这一点。
 */
void
add_paths_to_joinrel(PlannerInfo *root,
					 RelOptInfo *joinrel,
					 RelOptInfo *outerrel,
					 RelOptInfo *innerrel,
					 JoinType jointype,
					 SpecialJoinInfo *sjinfo,
					 List *restrictlist)
{
	JoinType	save_jointype = jointype;
	JoinPathExtraData extra;
	bool		mergejoin_allowed = true;
	ListCell   *lc;
	Relids		joinrelids;

	/*
	 * PlannerInfo 不包含为子关系之间的连接创建的 SpecialJoinInfo，即使顶层
	 * 父关系之间的连接存在 SpecialJoinInfo 节点。因此，在计算表示约束的
	 * Relids 集合时，应考虑分区的顶层父关系的 relids。
	 */
	if (joinrel->reloptkind == RELOPT_OTHER_JOINREL)
		joinrelids = joinrel->top_parent_relids;
	else
		joinrelids = joinrel->relids;

	extra.restrictlist = restrictlist;
	extra.mergeclause_list = NIL;
	extra.sjinfo = sjinfo;
	extra.param_source_rels = NULL;
	extra.pgs_mask = joinrel->pgs_mask;

	/*
	 * 给扩展一个接管控制权的机会。特别是，扩展可能希望修改 extra.pgs_mask。
	 * 虽然可以使用 join_search_hook 在整个查询范围内覆写 pgs_mask，或使用
	 * joinrel_setup_hook 针对特定关系覆写，但希望针对同一 joinrel 根据 innerrel
	 * 和 outerrel 的选择提供不同建议的扩展需要使用此钩子。
	 *
	 * 如果扩展只是不希望这次调用 add_paths_to_joinrel() 生成的任何路径被选中，
	 * 一个非常简单的用法是设置 extra.pgs_mask &= ~PGS_JOIN_ANY。扩展可以利用
	 * 此技术来约束连接顺序，因为它可以借此安排拒绝所有来自不希望的连接顺序的
	 * 路径。扩展还可以有选择地清除 extra.pgs_mask 中的位，以排除特定连接的
	 * 特定技术，甚至可以设置额外的位来重新允许在某个更高层级被禁用的方法。
	 *
	 * 注意：在此位置以下，此函数应小心引用 extra.pgs_mask 而非 rel->pgs_mask，
	 * 以避免忽略我们即将调用的钩子所做的任何更改。
	 */
	if (join_path_setup_hook)
		join_path_setup_hook(root, joinrel, outerrel, innerrel,
							 jointype, &extra);

	/*
	 * 检查内侧关系对于此外侧关系是否可证明唯一。
	 *
	 * 这里有一些特殊情况：对于 JOIN_SEMI，这无关紧要，因为执行器无论如何都能
	 * 执行等效优化。它也无助于启用 Memoize，因为在这种情况下内侧可证明唯一的
	 * 半连接本应已被化简为内连接。因此，我们无需在此花费规划器周期做证明。
	 * （对于 JOIN_ANTI，虽然出于相同原因它对执行器没有帮助，但它能使 Memoize
	 * 路径受益。）对于 JOIN_UNIQUE_INNER，我们考虑的一定是内侧不可证明唯一的
	 * 半连接（否则 reduce_unique_semijoins 早已将其化简），因此调用
	 * innerrel_is_unique 没有意义。不过，如果左侧覆盖了半连接的全部 min_lefthand，
	 * 那么设置 inner_unique 是合适的，因为 create_unique_paths 生成的唯一关系
	 * 相对于左侧是唯一的。（如果我们拥有的左侧只是 min_lefthand 的一部分，那这
	 * 就*不*成立。）对于 JOIN_UNIQUE_OUTER，传入 JOIN_INNER 以避免该值逸出
	 * 本模块。
	 */
	switch (jointype)
	{
		case JOIN_SEMI:
			extra.inner_unique = false; /* 好吧，未能证明 */
			break;
		case JOIN_UNIQUE_INNER:
			extra.inner_unique = bms_is_subset(sjinfo->min_lefthand,
											   outerrel->relids);
			break;
		case JOIN_UNIQUE_OUTER:
			extra.inner_unique = innerrel_is_unique(root,
													joinrel->relids,
													outerrel->relids,
													innerrel,
													JOIN_INNER,
													restrictlist,
													false);
			break;
		default:
			extra.inner_unique = innerrel_is_unique(root,
													joinrel->relids,
													outerrel->relids,
													innerrel,
													jointype,
													restrictlist,
													false);
			break;
	}

	/*
	 * 如果外侧或内侧关系已去重，则作为普通内连接处理。
	 */
	if (jointype == JOIN_UNIQUE_OUTER || jointype == JOIN_UNIQUE_INNER)
		jointype = JOIN_INNER;

	/*
	 * 查找潜在的归并连接子句。如果我们无意执行归并连接，可以跳过此步骤。
	 * 不过，归并连接可能是我们实现全外连接的唯一方式，因此在那种情况下我们
	 * 不关心归并连接是否被禁用。
	 */
	if ((extra.pgs_mask & PGS_MERGEJOIN_ANY) != 0 || jointype == JOIN_FULL)
		extra.mergeclause_list = select_mergejoin_clauses(root,
														  joinrel,
														  outerrel,
														  innerrel,
														  restrictlist,
														  jointype,
														  &mergejoin_allowed);

	/*
	 * 如果是 SEMI、ANTI 或 inner_unique 连接，则计算代价估算的修正因子。
	 * 这些值对所有路径都相同。
	 */
	if (jointype == JOIN_SEMI || jointype == JOIN_ANTI || extra.inner_unique)
		compute_semi_anti_join_factors(root, joinrel, outerrel, innerrel,
									   jointype, sjinfo, restrictlist,
									   &extra.semifactors);

	/*
	 * 决定是否应该为该 joinrel 生成参数化路径，如果是，此类路径应当需要哪些
	 * 关系。通常没有必要创建参数化的结果路径，除非存在连接顺序限制，阻止将
	 * 我们的某个输入关系直接连接到参数来源关系而不是连接到另一个输入关系。
	 * （不过参见 allow_star_schema_join()。）此限制减少了在更高连接层级需要
	 * 处理的参数化路径数量，同时不会损害最终计划的质量。我们将该限制表示为
	 * 一个 Relids 集合，它必须与任何拟议连接路径的参数化集合有重叠。注意：
	 * param_source_rels 应只包含基关系而不包含外连接（OJ）relids，因此从
	 * all_baserels 而非 all_query_rels 开始是正确的。
	 */
	foreach(lc, root->join_info_list)
	{
		SpecialJoinInfo *sjinfo2 = (SpecialJoinInfo *) lfirst(lc);

		/*
		 * 如果我们拥有某个特殊连接（SJ）右侧的一部分（可能不是全部），且尚未连接
		 * 到其左侧，则该 SJ 与当前连接相关。（此测试相当简单，但考虑到该连接已被
		 * 证明合法，应当足够了。）如果该 SJ 相关，它会施加对连接到任何不在其右侧
		 * 的关系的约束。
		 */
		if (bms_overlap(joinrelids, sjinfo2->min_righthand) &&
			!bms_overlap(joinrelids, sjinfo2->min_lefthand))
			extra.param_source_rels = bms_join(extra.param_source_rels,
											   bms_difference(root->all_baserels,
															  sjinfo2->min_righthand));

		/* 全连接对称地约束两侧 */
		if (sjinfo2->jointype == JOIN_FULL &&
			bms_overlap(joinrelids, sjinfo2->min_lefthand) &&
			!bms_overlap(joinrelids, sjinfo2->min_righthand))
			extra.param_source_rels = bms_join(extra.param_source_rels,
											   bms_difference(root->all_baserels,
															  sjinfo2->min_lefthand));
	}

	/*
	 * 不过，当涉及 LATERAL 子查询时，除非其参数化在 joinrel 内得到解决，否则
	 * 该 joinrel 根本不会有任何未被该子查询参数化依赖所参数化的路径。因此，
	 * 我们不妨也允许对 joinrel 将具有的任何残留 lateral 依赖的额外依赖。
	 */
	extra.param_source_rels = bms_add_members(extra.param_source_rels,
											  joinrel->lateral_relids);

	/*
	 * 1. 考虑两个关系都必须显式排序的归并连接路径。如果我们无法执行归并连接，
	 * 则跳过此步骤。
	 */
	if (mergejoin_allowed)
		sort_inner_and_outer(root, joinrel, outerrel, innerrel,
							 jointype, &extra);

	/*
	 * 2. 考虑外侧关系无需显式排序的路径。这包括嵌套循环连接以及外侧路径已然
	 * 有序的归并连接。同样，如果不能执行归并连接则跳过此步骤。（这没关系，
	 * 因为我们知道嵌套循环连接完全无法处理 right/right-anti/right-semi/full
	 * 连接，因此在被禁止的情况下它也无法工作。）
	 */
	if (mergejoin_allowed)
		match_unsorted_outer(root, joinrel, outerrel, innerrel,
							 jointype, &extra);

#ifdef NOT_USED

	/*
	 * 3. 考虑内侧关系无需显式排序的路径。这仅包括归并连接（嵌套循环连接已在
	 * match_unsorted_outer 中构建）。
	 *
	 * 已于 2000-02-13 作为冗余代码删除 -- tgl。归并连接的内侧和外侧之间没有
	 * 任何真正显著的差异，因此以相反顺序传入两个关系调用
	 * add_paths_to_joinrel() 时，match_unsorted_inner 生成的路径都与
	 * match_unsorted_outer 生成的路径等价。
	 */
	if (mergejoin_allowed)
		match_unsorted_inner(root, joinrel, outerrel, innerrel,
							 jointype, &extra);
#endif

	/*
	 * 4. 考虑在连接前必须对内外两个关系都进行哈希的路径。同上，当它是全连接
	 * 时，即使该路径类型被禁用也必须尝试，因为它可能是我们唯一的选择。
	 */
	if ((extra.pgs_mask & PGS_HASHJOIN) != 0 || jointype == JOIN_FULL)
		hash_inner_and_outer(root, joinrel, outerrel, innerrel,
							 jointype, &extra);

	/*
	 * 5. 如果内外关系是属于同一服务器、且指定以相同用户检查访问权限的外部表
	 * （或外部连接），则给 FDW 一个下推连接的机会。
	 */
	if ((extra.pgs_mask & PGS_FOREIGNJOIN) != 0 && joinrel->fdwroutine &&
		joinrel->fdwroutine->GetForeignJoinPaths)
		joinrel->fdwroutine->GetForeignJoinPaths(root, joinrel,
												 outerrel, innerrel,
												 save_jointype, &extra);

	/*
	 * 6. 最后，给扩展一个操作路径列表的机会。它们可以通过调用 add_path()
	 * 添加新路径（如 CustomPath），如果是并行感知的，则调用 add_partial_path()。
	 *
	 * 理论上，扩展也可以使用此钩子删除或修改核心代码添加的路径，但在实践中
	 * 这很难奏效，因为已经被 add_path() 或 add_partial_path() 丢弃的路径无法
	 * 再找回。如果你想抑制某些路径，请考虑改用 join_path_setup_hook。
	 */
	if (set_join_pathlist_hook)
		set_join_pathlist_hook(root, joinrel, outerrel, innerrel,
							   save_jointype, &extra);
}

/*
 * 我们覆写 param_source_rels 启发式规则，以接受外侧关系满足了内侧路径
 * 部分（但非全部）参数化的嵌套循环路径。这对于在星型模式场景中获得良好
 * 计划是必需的；在该场景中，某张大表的参数化路径可能需要来自多张不会直接
 * 相互连接的小表的参数。我们可以通过堆叠外侧为这些小表的嵌套循环来处理
 * 这种情况；但这打破了 param_source_rels 启发式规则所依据的准则，即除非
 * 存在基于连接顺序约束的理由，否则不应跨连接向下传递参数。因此，当此情况
 * 适用时，我们忽略 param_source_rels 限制。
 *
 * 如果应覆写 param_source_rels 限制（即允许执行该连接），
 * allow_star_schema_join() 返回 true。
 */
static inline bool
allow_star_schema_join(PlannerInfo *root,
					   Relids outerrelids,
					   Relids inner_paramrels)
{
	/*
	 * 如果外侧关系提供了内侧关系的部分（但非全部）参数化，则为星型模式情况。
	 */
	return (bms_overlap(inner_paramrels, outerrelids) &&
			bms_nonempty_difference(inner_paramrels, outerrelids));
}

/*
 * 如果参数化仅被外侧关系部分满足，则未满足的部分不能包含任何可将已满足
 * 部分中的关系置为 NULL 的外连接 relids。那将意味着我们正试图在某个尚无法
 * 计算该值的连接层级上使用包含非空 varnullingrels 的 Var 的子句。
 *
 * 在实践中，此测试从不会发现问题，因为更早的连接顺序限制会阻止我们尝试
 * 会产生问题的连接。（这不足为奇，因为在我们向外连接表达式 relids 添加
 * 外连接 relids 之前，这段代码就能正常工作。）它似乎仍值得作为兜底检查，
 * 但我们仅在启用断言的构建中执行它。
 */
#ifdef USE_ASSERT_CHECKING
static inline bool
have_unsafe_outer_join_ref(PlannerInfo *root,
						   Relids outerrelids,
						   Relids inner_paramrels)
{
	bool		result = false;
	Relids		unsatisfied = bms_difference(inner_paramrels, outerrelids);
	Relids		satisfied = bms_intersect(inner_paramrels, outerrelids);

	if (bms_overlap(unsatisfied, root->outer_join_rels))
	{
		ListCell   *lc;

		foreach(lc, root->join_info_list)
		{
			SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(lc);

			if (!bms_is_member(sjinfo->ojrelid, unsatisfied))
				continue;		/* 不相关 */
			if (bms_overlap(satisfied, sjinfo->min_righthand) ||
				(sjinfo->jointype == JOIN_FULL &&
				 bms_overlap(satisfied, sjinfo->min_lefthand)))
			{
				result = true;	/* 不可行 */
				break;
			}
		}
	}

	/* 在此拒绝路径时不要浪费内存 */
	bms_free(unsatisfied);
	bms_free(satisfied);

	return result;
}
#endif							/* USE_ASSERT_CHECKING */

/*
 * paraminfo_get_equal_hashops
 * 		确定 param_info 中的子句以及 innerrel 的 lateral 变量是否可被哈希。
 * 		如果可以哈希则返回 true，否则返回 false。
 *
 * 此外，成功时我们还会收集外侧表达式，以及 innerrel 的每个可哈希参数对应
 * 的合适相等操作符。它们以平行列表的形式在 *param_exprs 和 *operators 中
 * 返回。我们还会设置 *binary_mode 以指示是否需要严格的二进制匹配。
 */
static bool
paraminfo_get_equal_hashops(PlannerInfo *root, ParamPathInfo *param_info,
							RelOptInfo *outerrel, RelOptInfo *innerrel,
							List *ph_lateral_vars, List **param_exprs,
							List **operators, bool *binary_mode)

{
	List	   *lateral_vars;
	ListCell   *lc;

	*param_exprs = NIL;
	*operators = NIL;
	*binary_mode = false;

	/* 将来自 param_info 的连接子句添加到哈希键 */
	if (param_info != NULL)
	{
		List	   *clauses = param_info->ppi_clauses;

		foreach(lc, clauses)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);
			OpExpr	   *opexpr;
			Node	   *expr;
			Oid			hasheqoperator;

			opexpr = (OpExpr *) rinfo->clause;

			/*
			 * 如果 rinfo 不兼容则退出。我们需要一个具有 2 个参数的连接 OpExpr。
			 */
			if (!IsA(opexpr, OpExpr) || list_length(opexpr->args) != 2 ||
				!clause_sides_match_join(rinfo, outerrel->relids,
										 innerrel->relids))
			{
				list_free(*operators);
				list_free(*param_exprs);
				return false;
			}

			if (rinfo->outer_is_left)
			{
				expr = (Node *) linitial(opexpr->args);
				hasheqoperator = rinfo->left_hasheqoperator;
			}
			else
			{
				expr = (Node *) lsecond(opexpr->args);
				hasheqoperator = rinfo->right_hasheqoperator;
			}

			/* 如果无法哈希外侧类型，则无法执行记忆化（memoize） */
			if (!OidIsValid(hasheqoperator))
			{
				list_free(*operators);
				list_free(*param_exprs);
				return false;
			}

			/*
			 * 'expr' 可能已作为 ppi_clauses 中前一项的参数存在。无需再次包含它，
			 * 但如果需要，我们最好确保切换到二进制模式。见下文。
			 */
			if (!list_member(*param_exprs, expr))
			{
				*operators = lappend_oid(*operators, hasheqoperator);
				*param_exprs = lappend(*param_exprs, expr);
			}

			/*
			 * 当连接操作符不可哈希时，该操作符可能能够区分哈希相等操作符无法区分的
			 * 值。例如，对于浮点类型，哈希函数和相等函数会将 -0.0 和 +0.0 归为相等，
			 * 但某些其他操作符可能能够区分这两个值。这意味着我们必须将记忆化（memoize）
			 * 置于二进制比较模式，使其执行逐位比较，而非像使用哈希相等操作符那样执行
			 * "逻辑"比较。
			 */
			if (!OidIsValid(rinfo->hashjoinoperator))
				*binary_mode = true;
		}
	}

	/* 现在也将任何 lateral 变量添加到缓存键中 */
	lateral_vars = list_concat(ph_lateral_vars, innerrel->lateral_vars);
	foreach(lc, lateral_vars)
	{
		Node	   *expr = (Node *) lfirst(lc);
		TypeCacheEntry *typentry;

		/* 如果 lateral 变量中存在任何易失函数，则拒绝 */
		if (contain_volatile_functions(expr))
		{
			list_free(*operators);
			list_free(*param_exprs);
			return false;
		}

		typentry = lookup_type_cache(exprType(expr),
									 TYPECACHE_HASH_PROC | TYPECACHE_EQ_OPR);

		/* 没有有效的哈希函数和相等操作符时无法使用记忆化（memoize） */
		if (!OidIsValid(typentry->hash_proc) || !OidIsValid(typentry->eq_opr))
		{
			list_free(*operators);
			list_free(*param_exprs);
			return false;
		}

		/*
		 * 'expr' 可能已作为来自 ppi_clauses 的参数存在。无需再次包含它，
		 * 但我们最好确保切换到二进制模式。
		 */
		if (!list_member(*param_exprs, expr))
		{
			*operators = lappend_oid(*operators, typentry->eq_opr);
			*param_exprs = lappend(*param_exprs, expr);
		}

		/*
		 * 我们必须进入二进制模式，因为我们不太清楚这些 lateral Var 会如何被使用。
		 * 参见上方为非 lateral Var 情况设置 *binary_mode 时的注释。如果我们拥有
		 * RestrictInfo 并知道正在使用的操作符，这一限制可以适当放宽；然而对于
		 * 作为函数参数的 Var 等情况，由于我们无法窥见函数如何处理这些 Var，
		 * 必须以二进制模式运行。
		 */
		*binary_mode = true;
	}

	/* 可以使用记忆化（memoize） */
	return true;
}

/*
 * extract_lateral_vars_from_PHVs
 * 	  提取预定在 'innerrelids' 处求值的 PlaceHolderVar 中的 lateral 引用。
 */
static List *
extract_lateral_vars_from_PHVs(PlannerInfo *root, Relids innerrelids)
{
	List	   *ph_lateral_vars = NIL;
	ListCell   *lc;

	/* 如果查询不包含 LATERAL RTE，则不可能找到任何结果 */
	if (!root->hasLateralRTEs)
		return NIL;

	/*
	 * 无需考虑预定在连接关系处求值的 PHV，因为我们不会在连接关系路径之上
	 * 添加 Memoize 节点。
	 */
	if (bms_membership(innerrelids) == BMS_MULTIPLE)
		return NIL;

	foreach(lc, root->placeholder_list)
	{
		PlaceHolderInfo *phinfo = (PlaceHolderInfo *) lfirst(lc);
		List	   *vars;
		ListCell   *cell;

		/* 如果没有 lateral 引用，则该 PHV 不值得关注 */
		if (phinfo->ph_lateral == NULL)
			continue;

		/* 如果该 PHV 不预定在 innerrelids 处求值，则不值得关注 */
		if (!bms_equal(phinfo->ph_eval_at, innerrelids))
			continue;

		/*
		 * 如果 PHV 不引用 innerrelids 中的任何关系，则直接将其包含的表达式用作
		 * 缓存键，而不是从中提取 Var/PHV 再使用它们。在表达式产生更少不同值
		 * 用于缓存元组的情况下，这样做可能更有益。
		 */
		if (!bms_overlap(pull_varnos(root, (Node *) phinfo->ph_var->phexpr),
						 innerrelids))
		{
			ph_lateral_vars = lappend(ph_lateral_vars, phinfo->ph_var->phexpr);
			continue;
		}

		/* 获取 PlaceHolderVar 中 lateral 引用的 Var 和 PHV */
		vars = pull_vars_of_level((Node *) phinfo->ph_var->phexpr, 0);
		foreach(cell, vars)
		{
			Node	   *node = (Node *) lfirst(cell);

			if (IsA(node, Var))
			{
				Var		   *var = (Var *) node;

				Assert(var->varlevelsup == 0);

				if (bms_is_member(var->varno, phinfo->ph_lateral))
					ph_lateral_vars = lappend(ph_lateral_vars, node);
			}
			else if (IsA(node, PlaceHolderVar))
			{
				PlaceHolderVar *phv = (PlaceHolderVar *) node;

				Assert(phv->phlevelsup == 0);

				if (bms_is_subset(find_placeholder_info(root, phv)->ph_eval_at,
								  phinfo->ph_lateral))
					ph_lateral_vars = lappend(ph_lateral_vars, node);
			}
			else
				Assert(false);
		}

		list_free(vars);
	}

	return ph_lateral_vars;
}

/*
 * get_memoize_path
 * 		如果可能，在 'inner_path' 之上构建并返回一条 Memoize 路径。
 * 		否则返回 NULL。
 *
 * 注意，目前我们不会在连接关系路径之上添加 Memoize 节点。这是因为连接关系
 * 路径的 ParamPathInfo 不维护 ppi_clauses，因为相关子句集合会随连接的构成
 * 方式而变化。此外，连接关系不维护 lateral_vars。因此我们无法从连接关系中
 * 提取缓存键。
 */
static Path *
get_memoize_path(PlannerInfo *root, RelOptInfo *innerrel,
				 RelOptInfo *outerrel, Path *inner_path,
				 Path *outer_path, JoinType jointype,
				 JoinPathExtraData *extra)
{
	List	   *param_exprs;
	List	   *hash_operators;
	ListCell   *lc;
	bool		binary_mode;
	List	   *ph_lateral_vars;

	/* 如果已禁用，显然不创建 */
	if ((extra->pgs_mask & PGS_NESTLOOP_MEMOIZE) == 0)
		return NULL;

	/*
	 * 除非预期要执行超过一次内侧扫描，否则我们完全可以不费这个事。第一次扫描
	 * 总是会发生缓存未命中。基于代价这多半稍后也会失败，所以这里只是为了节省
	 * 一些无用功。
	 *
	 * 但是，如果"普通嵌套循环"策略已被禁用，那么就不再能确定我们在此构造的
	 * 路径在代价上一定会落败。因此，在那种情况下继续处理，交给代价比较去决定。
	 */
	if (outer_path->parent->rows < 2 &&
		(extra->pgs_mask & PGS_NESTLOOP_PLAIN) != 0)
		return NULL;

	/*
	 * 提取预定在 innerrel 处求值的 PlaceHolderVar 中的 lateral Var/PHV。
	 * 这些 lateral Var/PHV 可用作记忆化（memoize）缓存键。
	 */
	ph_lateral_vars = extract_lateral_vars_from_PHVs(root, innerrel->relids);

	/*
	 * 只有当存在某种缓存键（无论是参数化路径子句还是 lateral Var）时，
	 * 我们才能使用 Memoize 节点。没有缓存键听起来更像是 Materialize 节点
	 * 更能派上用场的场景。
	 */
	if ((inner_path->param_info == NULL ||
		 inner_path->param_info->ppi_clauses == NIL) &&
		innerrel->lateral_vars == NIL &&
		ph_lateral_vars == NIL)
		return NULL;

	/*
	 * 目前我们不对 SEMI 和 ANTI 连接这样做，因为嵌套循环 SEMI/ANTI 连接不会
	 * 将内侧节点扫描完毕，这意味着 Memoize 无法将缓存条目标记为已完成。
	 * 我们也不能在获取第一条内侧元组后就将缓存条目标记为已完成，因为如果该元组
	 * 与当前外侧元组不满足连接子句，第二条满足参数的内侧元组将会发现缓存条目
	 * 已被标记为已完成。唯一例外是内侧关系可被证明唯一时，因为在那种情况下
	 * 不会有第二条匹配元组，我们可以安全地在获取第一条内侧元组后将缓存条目
	 * 标记为已完成。注意，在这种情况下，SEMI 连接本应已被 reduce_unique_semijoins
	 * 化简为内连接。
	 */
	if ((jointype == JOIN_SEMI || jointype == JOIN_ANTI) &&
		!extra->inner_unique)
		return NULL;

	/*
	 * Memoize 通常在从其子计划读完所有元组时将缓存条目标记为已完成。但是，
	 * 对于唯一连接，嵌套循环在找到第一条匹配的内侧元组后会直接跳到下一条外侧
	 * 元组。这意味着我们可能不会将连接内侧读完，从而没有机会将缓存条目标记为
	 * 已完成。为规避这一点，当连接是唯一连接时，我们会在获取第一条元组后自动
	 * 将缓存条目标记为已完成。这在整个连接条件都被参数化时有效。否则，当参数化
	 * 仅覆盖连接条件的一个子集时，我们无法确定是哪一部分使连接保持唯一。
	 * 这意味着无法保证只会读取 1 条元组。没有该保证，我们就不能在读取第一条
	 * 元组后将缓存条目标记为已完成。这意味着 Memoize 节点的可用范围仅限于
	 * 没有连接伙伴的外侧行，因为这是嵌套循环唯一会耗尽唯一连接内侧扫描的情况。
	 * 既然范围仅限于此，这种情况下我们干脆不费心创建 Memoize 路径。
	 *
	 * 这里无需考虑 lateral 变量，因为在判断连接是否唯一时不会考虑它们。
	 */
	if (extra->inner_unique)
	{
		Bitmapset  *ppi_serials;

		if (inner_path->param_info == NULL)
			return NULL;

		ppi_serials = inner_path->param_info->ppi_serials;

		foreach_node(RestrictInfo, rinfo, extra->restrictlist)
		{
			if (!bms_is_member(rinfo->rinfo_serial, ppi_serials))
				return NULL;
		}
	}

	/*
	 * 如果内侧关系的目标列表或约束列表中存在易失函数，我们就不能使用
	 * Memoize 节点。缓存命中可能会减少这些函数的调用次数。
	 */
	if (contain_volatile_functions((Node *) innerrel->reltarget))
		return NULL;

	foreach(lc, innerrel->baserestrictinfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		if (contain_volatile_functions((Node *) rinfo))
			return NULL;
	}

	/*
	 * 同时检查参数化路径的约束信息中是否包含易失函数。被索引的函数必须是
	 * 不可变的（immutable），因此不应包含任何易失函数；然而，对于 lateral
	 * 连接，内侧扫描可能不是索引扫描。
	 */
	if (inner_path->param_info != NULL)
	{
		foreach(lc, inner_path->param_info->ppi_clauses)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

			if (contain_volatile_functions((Node *) rinfo))
				return NULL;
		}
	}

	/* 检查该路径的每个参数是否都有对应的哈希操作符 */
	if (paraminfo_get_equal_hashops(root,
									inner_path->param_info,
									outerrel->top_parent ?
									outerrel->top_parent : outerrel,
									innerrel,
									ph_lateral_vars,
									&param_exprs,
									&hash_operators,
									&binary_mode))
	{
		return (Path *) create_memoize_path(root,
											innerrel,
											inner_path,
											param_exprs,
											hash_operators,
											extra->inner_unique,
											binary_mode,
											outer_path->rows);
	}

	return NULL;
}

/*
 * try_nestloop_path
 * 	  考虑一条嵌套循环连接路径；如果看起来有价值，则通过 add_path()
 * 	  将其推入 joinrel 的 pathlist。
 */
static void
try_nestloop_path(PlannerInfo *root,
				  RelOptInfo *joinrel,
				  Path *outer_path,
				  Path *inner_path,
				  List *pathkeys,
				  JoinType jointype,
				  uint64 nestloop_subtype,
				  JoinPathExtraData *extra)
{
	Relids		required_outer;
	JoinCostWorkspace workspace;
	RelOptInfo *innerrel = inner_path->parent;
	RelOptInfo *outerrel = outer_path->parent;
	Relids		innerrelids;
	Relids		outerrelids;
	Relids		inner_paramrels = PATH_REQ_OUTER(inner_path);
	Relids		outer_paramrels = PATH_REQ_OUTER(outer_path);

	/*
	 * 如果我们正在此连接处构建一个外连接，使用将该外连接作为其参数化一部分的
	 * 输入路径是毫无意义的。（尽管有连接顺序限制，这仍可能发生，因为这些限制
	 * 约束的是输入关系中包含什么，而不是它的参数是什么。）
	 */
	if (extra->sjinfo->ojrelid != 0 &&
		(bms_is_member(extra->sjinfo->ojrelid, inner_paramrels) ||
		 bms_is_member(extra->sjinfo->ojrelid, outer_paramrels)))
		return;

	/*
	 * 输入路径的任何参数化都引用相关关系的顶层父关系，因为
	 * reparameterize_path_by_child() 尚未被调用。因此，在确定结果的参数化以及
	 * 检查禁止的参数化情况时，我们也必须考虑被连接关系的顶层父关系。
	 */
	if (innerrel->top_parent_relids)
		innerrelids = innerrel->top_parent_relids;
	else
		innerrelids = innerrel->relids;

	if (outerrel->top_parent_relids)
		outerrelids = outerrel->top_parent_relids;
	else
		outerrelids = outerrel->relids;

	/*
	 * 检查拟议路径是否仍为参数化路径；如果该参数化不合理，则予以拒绝——
	 * 除非 allow_star_schema_join 表示无论如何都允许它。
	 */
	required_outer = calc_nestloop_required_outer(outerrelids, outer_paramrels,
												  innerrelids, inner_paramrels);
	if (required_outer &&
		!bms_overlap(required_outer, extra->param_source_rels) &&
		!allow_star_schema_join(root, outerrelids, inner_paramrels))
	{
		/* 在此拒绝路径时不要浪费内存 */
		bms_free(required_outer);
		return;
	}

	/* 如果通过了该检查，就不应存在任何不安全的外连接引用 */
	Assert(!have_unsafe_outer_join_ref(root, outerrelids, inner_paramrels));

	/*
	 * 如果内侧路径是参数化的，它是由外侧关系的顶层父关系而非外侧关系本身
	 * 参数化的。如果选中了此路径，我们将需要在 create_plan() 期间转换该
	 * 参数化。此处我们只检查是否能够执行该转换，如果不能则避免创建嵌套循环路径。
	 */
	if (PATH_PARAM_BY_PARENT(inner_path, outer_path->parent) &&
		!path_is_reparameterizable_by_child(inner_path, outer_path->parent))
	{
		bms_free(required_outer);
		return;
	}

	/*
	 * 执行预检查以快速淘汰明显劣质的路径。我们计算路径代价的一个低开销下界，
	 * 然后使用 add_path_precheck() 查看该路径是否明显会被 joinrel 的某条现有
	 * 路径支配。如果不是，再执行完整的创建流程：构建完全有效的路径结构并
	 * 提交给 add_path()。后两步开销足够大，值得采用这种两阶段方法。
	 */
	initial_cost_nestloop(root, &workspace, jointype,
						  nestloop_subtype | PGS_CONSIDER_NONPARTIAL,
						  outer_path, inner_path, extra);

	if (add_path_precheck(joinrel, workspace.disabled_nodes,
						  workspace.startup_cost, workspace.total_cost,
						  pathkeys, required_outer))
	{
		add_path(joinrel, (Path *)
				 create_nestloop_path(root,
									  joinrel,
									  jointype,
									  &workspace,
									  extra,
									  outer_path,
									  inner_path,
									  extra->restrictlist,
									  pathkeys,
									  required_outer));
	}
	else
	{
		/* 在此拒绝路径时不要浪费内存 */
		bms_free(required_outer);
	}
}

/*
 * try_partial_nestloop_path
 * 	  考虑一条部分嵌套循环连接路径；如果看起来有价值，则通过 add_partial_path()
 * 	  将其推入 joinrel 的 partial_pathlist。
 */
static void
try_partial_nestloop_path(PlannerInfo *root,
						  RelOptInfo *joinrel,
						  Path *outer_path,
						  Path *inner_path,
						  List *pathkeys,
						  JoinType jointype,
						  uint64 nestloop_subtype,
						  JoinPathExtraData *extra)
{
	JoinCostWorkspace workspace;

	/*
	 * 如果内侧路径是参数化的，该参数化必须由拟议的外侧路径完全满足。
	 * 不支持参数化的部分路径。调用方应已验证此处不需要任何 lateral 关系。
	 */
	Assert(bms_is_empty(joinrel->lateral_relids));
	Assert(bms_is_empty(PATH_REQ_OUTER(outer_path)));
	if (inner_path->param_info != NULL)
	{
		Relids		inner_paramrels = inner_path->param_info->ppi_req_outer;
		RelOptInfo *outerrel = outer_path->parent;
		Relids		outerrelids;

		/*
		 * 如果内侧和外侧路径存在参数化，它们是由顶层父关系而非子关系参数化的，
		 * 因此我们在参数化测试中必须使用那些 relids。
		 */
		if (outerrel->top_parent_relids)
			outerrelids = outerrel->top_parent_relids;
		else
			outerrelids = outerrel->relids;

		if (!bms_is_subset(inner_paramrels, outerrelids))
			return;
	}

	/*
	 * 如果内侧路径是参数化的，它是由外侧关系的顶层父关系而非外侧关系本身
	 * 参数化的。如果选中了此路径，我们将需要在 create_plan() 期间转换该
	 * 参数化。此处我们只检查是否能够执行该转换，如果不能则避免创建嵌套循环路径。
	 */
	if (PATH_PARAM_BY_PARENT(inner_path, outer_path->parent) &&
		!path_is_reparameterizable_by_child(inner_path, outer_path->parent))
		return;

	/*
	 * 在创建路径之前，先快速估算它可能的代价下界。如果看起来太差，立即退出。
	 */
	initial_cost_nestloop(root, &workspace, jointype, nestloop_subtype,
						  outer_path, inner_path, extra);
	if (!add_partial_path_precheck(joinrel, workspace.disabled_nodes,
								   workspace.startup_cost,
								   workspace.total_cost, pathkeys))
		return;

	/* 可能足够好，值得尝试，那就试试。 */
	add_partial_path(joinrel, (Path *)
					 create_nestloop_path(root,
										  joinrel,
										  jointype,
										  &workspace,
										  extra,
										  outer_path,
										  inner_path,
										  extra->restrictlist,
										  pathkeys,
										  NULL));
}

/*
 * try_mergejoin_path
 * 	  考虑一条归并连接路径；如果看起来有价值，则通过 add_path()
 * 	  将其推入 joinrel 的 pathlist。
 */
static void
try_mergejoin_path(PlannerInfo *root,
				   RelOptInfo *joinrel,
				   Path *outer_path,
				   Path *inner_path,
				   List *pathkeys,
				   List *mergeclauses,
				   List *outersortkeys,
				   List *innersortkeys,
				   JoinType jointype,
				   JoinPathExtraData *extra,
				   bool is_partial)
{
	Relids		required_outer;
	int			outer_presorted_keys = 0;
	JoinCostWorkspace workspace;

	if (is_partial)
	{
		try_partial_mergejoin_path(root,
								   joinrel,
								   outer_path,
								   inner_path,
								   pathkeys,
								   mergeclauses,
								   outersortkeys,
								   innersortkeys,
								   jointype,
								   extra);
		return;
	}

	/*
	 * 如果我们正在此连接处构建一个外连接，使用将该外连接作为其参数化一部分的
	 * 输入路径是毫无意义的。（尽管有连接顺序限制，这仍可能发生，因为这些限制
	 * 约束的是输入关系中包含什么，而不是它的参数是什么。）
	 */
	if (extra->sjinfo->ojrelid != 0 &&
		(bms_is_member(extra->sjinfo->ojrelid, PATH_REQ_OUTER(inner_path)) ||
		 bms_is_member(extra->sjinfo->ojrelid, PATH_REQ_OUTER(outer_path))))
		return;

	/*
	 * 检查拟议路径是否仍为参数化路径；如果该参数化不合理，则予以拒绝。
	 */
	required_outer = calc_non_nestloop_required_outer(outer_path,
													  inner_path);
	if (required_outer &&
		!bms_overlap(required_outer, extra->param_source_rels))
	{
		/* 在此拒绝路径时不要浪费内存 */
		bms_free(required_outer);
		return;
	}

	/*
	 * 如果给定路径的有序程度已经足够好，我们可以跳过显式排序。
	 *
	 * 当 outersortkeys 非 NIL 时，我们需要确定外侧路径的预排序键数量，以决定
	 * 是否可以应用显式增量排序。不过，我们不需要对内侧路径做同样的处理，因为
	 * 增量排序目前不支持 mark/restore。
	 */
	if (outersortkeys &&
		pathkeys_count_contained_in(outersortkeys, outer_path->pathkeys,
									&outer_presorted_keys))
		outersortkeys = NIL;
	if (innersortkeys &&
		pathkeys_contained_in(innersortkeys, inner_path->pathkeys))
		innersortkeys = NIL;

	/*
	 * 参见 try_nestloop_path() 中的注释。
	 */
	initial_cost_mergejoin(root, &workspace, jointype, mergeclauses,
						   outer_path, inner_path,
						   outersortkeys, innersortkeys,
						   outer_presorted_keys,
						   extra);

	if (add_path_precheck(joinrel, workspace.disabled_nodes,
						  workspace.startup_cost, workspace.total_cost,
						  pathkeys, required_outer))
	{
		add_path(joinrel, (Path *)
				 create_mergejoin_path(root,
									   joinrel,
									   jointype,
									   &workspace,
									   extra,
									   outer_path,
									   inner_path,
									   extra->restrictlist,
									   pathkeys,
									   required_outer,
									   mergeclauses,
									   outersortkeys,
									   innersortkeys,
									   outer_presorted_keys));
	}
	else
	{
		/* 在此拒绝路径时不要浪费内存 */
		bms_free(required_outer);
	}
}

/*
 * try_partial_mergejoin_path
 * 	  考虑一条部分归并连接路径；如果看起来有价值，则通过 add_partial_path()
 * 	  将其推入 joinrel 的 partial_pathlist。
 */
static void
try_partial_mergejoin_path(PlannerInfo *root,
						   RelOptInfo *joinrel,
						   Path *outer_path,
						   Path *inner_path,
						   List *pathkeys,
						   List *mergeclauses,
						   List *outersortkeys,
						   List *innersortkeys,
						   JoinType jointype,
						   JoinPathExtraData *extra)
{
	int			outer_presorted_keys = 0;
	JoinCostWorkspace workspace;

	/*
	 * 参见 try_partial_hashjoin_path() 中的注释。
	 */
	Assert(bms_is_empty(joinrel->lateral_relids));
	Assert(bms_is_empty(PATH_REQ_OUTER(outer_path)));
	if (!bms_is_empty(PATH_REQ_OUTER(inner_path)))
		return;

	/*
	 * 如果给定路径的有序程度已经足够好，我们可以跳过显式排序。
	 *
	 * 当 outersortkeys 非 NIL 时，我们需要确定外侧路径的预排序键数量，以决定
	 * 是否可以应用显式增量排序。不过，我们不需要对内侧路径做同样的处理，因为
	 * 增量排序目前不支持 mark/restore。
	 */
	if (outersortkeys &&
		pathkeys_count_contained_in(outersortkeys, outer_path->pathkeys,
									&outer_presorted_keys))
		outersortkeys = NIL;
	if (innersortkeys &&
		pathkeys_contained_in(innersortkeys, inner_path->pathkeys))
		innersortkeys = NIL;

	/*
	 * 参见 try_partial_nestloop_path() 中的注释。
	 */
	initial_cost_mergejoin(root, &workspace, jointype, mergeclauses,
						   outer_path, inner_path,
						   outersortkeys, innersortkeys,
						   outer_presorted_keys,
						   extra);

	if (!add_partial_path_precheck(joinrel, workspace.disabled_nodes,
								   workspace.startup_cost,
								   workspace.total_cost, pathkeys))
		return;

	/* 可能足够好，值得尝试，那就试试。 */
	add_partial_path(joinrel, (Path *)
					 create_mergejoin_path(root,
										   joinrel,
										   jointype,
										   &workspace,
										   extra,
										   outer_path,
										   inner_path,
										   extra->restrictlist,
										   pathkeys,
										   NULL,
										   mergeclauses,
										   outersortkeys,
										   innersortkeys,
										   outer_presorted_keys));
}

/*
 * try_hashjoin_path
 * 	  考虑一条哈希连接路径；如果看起来有价值，则通过 add_path()
 * 	  将其推入 joinrel 的 pathlist。
 */
static void
try_hashjoin_path(PlannerInfo *root,
				  RelOptInfo *joinrel,
				  Path *outer_path,
				  Path *inner_path,
				  List *hashclauses,
				  JoinType jointype,
				  JoinPathExtraData *extra)
{
	Relids		required_outer;
	JoinCostWorkspace workspace;

	/*
	 * 如果我们正在此连接处构建一个外连接，使用将该外连接作为其参数化一部分的
	 * 输入路径是毫无意义的。（尽管有连接顺序限制，这仍可能发生，因为这些限制
	 * 约束的是输入关系中包含什么，而不是它的参数是什么。）
	 */
	if (extra->sjinfo->ojrelid != 0 &&
		(bms_is_member(extra->sjinfo->ojrelid, PATH_REQ_OUTER(inner_path)) ||
		 bms_is_member(extra->sjinfo->ojrelid, PATH_REQ_OUTER(outer_path))))
		return;

	/*
	 * 检查拟议路径是否仍为参数化路径；如果该参数化不合理，则予以拒绝。
	 */
	required_outer = calc_non_nestloop_required_outer(outer_path,
													  inner_path);
	if (required_outer &&
		!bms_overlap(required_outer, extra->param_source_rels))
	{
		/* 在此拒绝路径时不要浪费内存 */
		bms_free(required_outer);
		return;
	}

	/*
	 * 参见 try_nestloop_path() 中的注释。此外请注意，根据 create_hashjoin_path
	 * 中的注释，哈希连接路径绝不会有任何输出路径键。
	 */
	initial_cost_hashjoin(root, &workspace, jointype, hashclauses,
						  outer_path, inner_path, extra, false);

	if (add_path_precheck(joinrel, workspace.disabled_nodes,
						  workspace.startup_cost, workspace.total_cost,
						  NIL, required_outer))
	{
		add_path(joinrel, (Path *)
				 create_hashjoin_path(root,
									  joinrel,
									  jointype,
									  &workspace,
									  extra,
									  outer_path,
									  inner_path,
									  false,	/* parallel_hash */
									  extra->restrictlist,
									  required_outer,
									  hashclauses));
	}
	else
	{
		/* 在此拒绝路径时不要浪费内存 */
		bms_free(required_outer);
	}
}

/*
 * try_partial_hashjoin_path
 * 	  考虑一条部分哈希连接路径；如果看起来有价值，则通过 add_partial_path()
 * 	  将其推入 joinrel 的 partial_pathlist。
 * 	  外侧是部分路径。如果 parallel_hash 为 true，则内侧路径也必须是部分路径，
 * 	  并将并行运行以创建一个或多个共享哈希表；否则内侧路径必须是完整路径，
 * 	  并在每个进程中各运行一份副本以创建相互独立的相同私有哈希表。
 */
static void
try_partial_hashjoin_path(PlannerInfo *root,
						  RelOptInfo *joinrel,
						  Path *outer_path,
						  Path *inner_path,
						  List *hashclauses,
						  JoinType jointype,
						  JoinPathExtraData *extra,
						  bool parallel_hash)
{
	JoinCostWorkspace workspace;

	/*
	 * 如果内侧路径是参数化的，我们不能使用部分哈希连接。不支持参数化的
	 * 部分路径。调用方应已验证此处不需要任何 lateral 关系。
	 */
	Assert(bms_is_empty(joinrel->lateral_relids));
	Assert(bms_is_empty(PATH_REQ_OUTER(outer_path)));
	if (!bms_is_empty(PATH_REQ_OUTER(inner_path)))
		return;

	/*
	 * 在创建路径之前，先快速估算它可能的代价下界。如果看起来太差，立即退出。
	 */
	initial_cost_hashjoin(root, &workspace, jointype, hashclauses,
						  outer_path, inner_path, extra, parallel_hash);
	if (!add_partial_path_precheck(joinrel, workspace.disabled_nodes,
								   workspace.startup_cost,
								   workspace.total_cost, NIL))
		return;

	/* 可能足够好，值得尝试，那就试试。 */
	add_partial_path(joinrel, (Path *)
					 create_hashjoin_path(root,
										  joinrel,
										  jointype,
										  &workspace,
										  extra,
										  outer_path,
										  inner_path,
										  parallel_hash,
										  extra->restrictlist,
										  NULL,
										  hashclauses));
}

/*
 * sort_inner_and_outer
 * 	  通过按每种可用的归并顺序显式排序外侧和内侧连接关系，创建归并连接路径。
 *
 * 'joinrel' 是连接关系
 * 'outerrel' 是外侧连接关系
 * 'innerrel' 是内侧连接关系
 * 'jointype' 是要执行的连接类型
 * 'extra' 包含额外的输入值
 */
static void
sort_inner_and_outer(PlannerInfo *root,
					 RelOptInfo *joinrel,
					 RelOptInfo *outerrel,
					 RelOptInfo *innerrel,
					 JoinType jointype,
					 JoinPathExtraData *extra)
{
	Path	   *outer_path;
	Path	   *inner_path;
	Path	   *cheapest_partial_outer = NULL;
	Path	   *cheapest_safe_inner = NULL;
	List	   *all_pathkeys;
	ListCell   *l;

	/* 如果没有可用的归并连接子句，则无事可做 */
	if (extra->mergeclause_list == NIL)
		return;

	/*
	 * 这里我们假设需要排序，因此仅考虑总代价最低的输入路径。我们稍后再考虑
	 * 启动代价最低的输入路径，且仅当它们无需排序时才考虑。
	 *
	 * 本函数有意不考虑参数化输入路径，除非总代价最低的路径本身就是参数化的。
	 * 如果考虑它们，将会导致价值存疑的归并连接路径出现组合爆炸。这与其他地方
	 * 同样排斥带参数化输入的归并连接的决策相互作用；参见
	 * src/backend/optimizer/README 中的注释。
	 */
	outer_path = outerrel->cheapest_total_path;
	inner_path = innerrel->cheapest_total_path;

	/*
	 * 如果任一总代价最低路径由另一个关系参数化，我们就不能使用归并连接。
	 * （没有必要查找备选输入路径，因为这些路径应当已经是参数化程度最低的
	 * 可用路径了。）
	 */
	if (PATH_PARAM_BY_REL(outer_path, innerrel) ||
		PATH_PARAM_BY_REL(inner_path, outerrel))
		return;

	/*
	 * 如果 joinrel 是并行安全的，我们也许可以考虑部分归并连接。但是，我们无法
	 * 处理 JOIN_FULL、JOIN_RIGHT 和 JOIN_RIGHT_ANTI，因为它们可能产生错误的
	 * NULL 填充行。此外，结果路径不得是参数化的。
	 */
	if (joinrel->consider_parallel &&
		jointype != JOIN_FULL &&
		jointype != JOIN_RIGHT &&
		jointype != JOIN_RIGHT_ANTI &&
		outerrel->partial_pathlist != NIL &&
		bms_is_empty(joinrel->lateral_relids))
	{
		cheapest_partial_outer = (Path *) linitial(outerrel->partial_pathlist);

		if (inner_path->parallel_safe)
			cheapest_safe_inner = inner_path;
		else
			cheapest_safe_inner =
				get_cheapest_parallel_safe_total_inner(innerrel->pathlist);
	}

	/*
	 * 可用归并连接子句的每种可能顺序，都会以基本相同的代价生成一条排序方式
	 * 不同的结果路径。在这一连接层级上，我们没有依据在它们之间做出取舍，但某些
	 * 排序顺序对更高层级的归并连接可能比其他顺序更有用，因此值得考虑多种顺序。
	 *
	 * 实际上，并非每种归并子句顺序都会生成不同的路径顺序，因为某些子句可能
	 * 部分冗余（引用了相同的等价类）。因此，我们的做法是将归并子句列表转换为
	 * 规范路径键列表，然后考虑这些路径键的不同排列顺序。
	 *
	 * 为路径键的*每一种*排列都生成一条路径似乎并不是好策略；规划时间的代价
	 * 过高。目前，我们为每个路径键各生成一条路径，将该路径键排在首位，其余按
	 * 任意顺序排列。这应该至少允许在无需重新排序的情况下，针对任何其他可能的
	 * 归并连接伙伴路径执行单子句归并连接。不过，如果我们没有猜对次要键的顺序，
	 * 最终可能会将本可作为归并子句处理的子句作为 qpqual 来求值。（在实践中，
	 * 很少有超过两三个归并子句的情况，因此为此耗费大量心思可能不值得。）
	 *
	 * select_outer_pathkeys_for_merge() 返回的路径键顺序背后包含一些启发式
	 * 规则（参见该函数），因此请务必既原样尝试它，也生成一些变体。
	 */
	all_pathkeys = select_outer_pathkeys_for_merge(root,
												   extra->mergeclause_list,
												   joinrel);

	foreach(l, all_pathkeys)
	{
		PathKey    *front_pathkey = (PathKey *) lfirst(l);
		List	   *cur_mergeclauses;
		List	   *outerkeys;
		List	   *innerkeys;
		List	   *merge_pathkeys;

		/* 构建一个将该项排在首位的路径键列表 */
		if (l != list_head(all_pathkeys))
			outerkeys = lcons(front_pathkey,
							  list_delete_nth_cell(list_copy(all_pathkeys),
												   foreach_current_index(l)));
		else
			outerkeys = all_pathkeys;	/* 第一个无需额外工作... */

		/* 将归并子句按对应顺序排序 */
		cur_mergeclauses =
			find_mergeclauses_for_outer_pathkeys(root,
												 outerkeys,
												 extra->mergeclause_list);

		/* 应该已经用上了所有子句... */
		Assert(list_length(cur_mergeclauses) == list_length(extra->mergeclause_list));

		/* 为内侧构建排序路径键 */
		innerkeys = make_inner_pathkeys_for_merge(root,
												  cur_mergeclauses,
												  outerkeys);

		/* 构建表示输出排序顺序的路径键 */
		merge_pathkeys = build_join_pathkeys(root, joinrel, jointype,
											 outerkeys);

		/*
		 * 现在就可以构建路径了。
		 *
		 * 注意：代价最低的路径可能已经正确排好序。try_mergejoin_path 会检测到
		 * 这种情况并省略显式排序步骤，因此我们无需在此处理。
		 */
		try_mergejoin_path(root,
						   joinrel,
						   outer_path,
						   inner_path,
						   merge_pathkeys,
						   cur_mergeclauses,
						   outerkeys,
						   innerkeys,
						   jointype,
						   extra,
						   false);

		/*
		 * 如果我们有部分外侧路径和并行安全的内侧路径，则尝试部分归并连接路径。
		 */
		if (cheapest_partial_outer && cheapest_safe_inner)
			try_partial_mergejoin_path(root,
									   joinrel,
									   cheapest_partial_outer,
									   cheapest_safe_inner,
									   merge_pathkeys,
									   cur_mergeclauses,
									   outerkeys,
									   innerkeys,
									   jointype,
									   extra);
	}
}

/*
 * generate_mergejoin_paths
 * 	为输入 outerpath 创建可能的归并连接路径。
 *
 * 如果存在可用的归并连接子句，我们就生成归并连接。我们有两种方法为归并
 * 连接生成内侧路径：对代价最低的内侧路径排序，或者使用已经为归并排好序的
 * 内侧路径。如果我们有多个归并子句，可能出现对于完整归并子句列表没有内侧
 * 路径（或只有代价非常高的路径），但如果截断归并子句列表（从而丢弃某些
 * 排序键要求）却存在更好的路径。因此，除了完整列表之外，我们还会考虑归并
 * 子句列表的截断版本。（理想情况下我们会考虑归并子句列表的所有子集，但那
 * 看起来代价实在太高。）
 */
static void
generate_mergejoin_paths(PlannerInfo *root,
						 RelOptInfo *joinrel,
						 RelOptInfo *innerrel,
						 Path *outerpath,
						 JoinType jointype,
						 JoinPathExtraData *extra,
						 bool useallclauses,
						 Path *inner_cheapest_total,
						 List *merge_pathkeys,
						 bool is_partial)
{
	List	   *mergeclauses;
	List	   *innersortkeys;
	List	   *trialsortkeys;
	Path	   *cheapest_startup_inner;
	Path	   *cheapest_total_inner;
	int			num_sortkeys;
	int			sortkeycnt;

	/* 查找有用的归并子句（如果有） */
	mergeclauses =
		find_mergeclauses_for_outer_pathkeys(root,
											 outerpath->pathkeys,
											 extra->mergeclause_list);

	/*
	 * 如果没有机会做归并连接，则结束对该外侧路径的处理。
	 *
	 * 特殊边界情况：对于 "x FULL JOIN y ON true"，根本不会有任何连接子句。
	 * 通常我们会生成无子句的嵌套循环路径，但由于归并连接是我们唯一支持无连接
	 * 子句的 FULL JOIN 的连接类型，因此改为必须生成无子句的归并连接路径。
	 */
	if (mergeclauses == NIL)
	{
		if (jointype == JOIN_FULL)
			 /* 允许尝试归并连接 */ ;
		else
			return;
	}
	if (useallclauses &&
		list_length(mergeclauses) != list_length(extra->mergeclause_list))
		return;

	/* 计算内侧路径所需的排序顺序 */
	innersortkeys = make_inner_pathkeys_for_merge(root,
												  mergeclauses,
												  outerpath->pathkeys);

	/*
	 * 在对代价最低的内侧路径排序的基础上生成归并连接。由于需要排序，只有最低
	 * 总代价重要。（不过如果 inner_cheapest_total 已经正确排好序，
	 * try_mergejoin_path 会做正确处理。）
	 */
	try_mergejoin_path(root,
					   joinrel,
					   outerpath,
					   inner_cheapest_total,
					   merge_pathkeys,
					   mergeclauses,
					   NIL,
					   innersortkeys,
					   jointype,
					   extra,
					   is_partial);

	/*
	 * 查找满足 innersortkey 列表（或者如果我们允许使用归并子句的子集构建归并
	 * 连接，则是其任意截断版本）的预排序内侧路径。这里我们同时考虑低启动代价
	 * 和低总代价。
	 *
	 * 目前我们在这里不考虑参数化的内侧路径。这与其他地方同样排斥带参数化输入
	 * 的归并连接的决策相互作用；参见 src/backend/optimizer/README 中的注释。
	 *
	 * 当我们缩短排序键列表时，应当只考虑严格比之前迭代中找到的任何路径更便宜
	 * （特别是不能相同）的路径。否则，我们就会有意使用比给定路径允许的更少的
	 * 归并键（将其余键作为普通连接过滤条件处理），这不太可能是一个好主意。
	 * 此外，在此基于 compare_path_costs 淘汰路径，比先构建归并连接路径再将其
	 * 丢弃要便宜得多。
	 *
	 * 如果 inner_cheapest_total 的有序程度已经足够好，使得上面生成的路径无需
	 * 排序，我们也不应再用它生成一条重复路径。我们通过正确初始化跟踪"截至目前
	 * 最便宜"的变量，用与上一条考量相同的逻辑来处理该情况。注意：如果发现
	 * inner_cheapest_total 匹配某个更短的路径键集合，我们*不会*拒绝它。那种
	 * 情况对应于使用更少的归并键来避免排序 inner_cheapest_total，而我们在上面
	 * 确实对它排了序，因此正在考虑的计划是不同的。
	 */
	if (pathkeys_contained_in(innersortkeys,
							  inner_cheapest_total->pathkeys))
	{
		/* inner_cheapest_total 无需排序 */
		cheapest_startup_inner = inner_cheapest_total;
		cheapest_total_inner = inner_cheapest_total;
	}
	else
	{
		/* 至少对于完整的键集合，它确实需要排序 */
		cheapest_startup_inner = NULL;
		cheapest_total_inner = NULL;
	}
	num_sortkeys = list_length(innersortkeys);
	if (num_sortkeys > 1 && !useallclauses)
		trialsortkeys = list_copy(innersortkeys);	/* 需要可修改的副本 */
	else
		trialsortkeys = innersortkeys;	/* 不会真正截断 */

	for (sortkeycnt = num_sortkeys; sortkeycnt > 0; sortkeycnt--)
	{
		Path	   *innerpath;
		List	   *newclauses = NIL;

		/*
		 * 查找对于前 'sortkeycnt' 个 innersortkeys 已有足够顺序的内侧路径。
		 * 注意：trialsortkeys 列表会被破坏性修改，这就是我们创建副本的原因...
		 */
		trialsortkeys = list_truncate(trialsortkeys, sortkeycnt);
		innerpath = get_cheapest_path_for_pathkeys(innerrel->pathlist,
												   trialsortkeys,
												   NULL,
												   TOTAL_COST,
												   is_partial);
		if (innerpath != NULL &&
			(cheapest_total_inner == NULL ||
			 compare_path_costs(innerpath, cheapest_total_inner,
								TOTAL_COST) < 0))
		{
			/* 找到一条更便宜（或同样便宜）的排序路径 */
			/* 如果尚未选择，则选出正确的归并子句 */
			if (sortkeycnt < num_sortkeys)
			{
				newclauses =
					trim_mergeclauses_for_inner_pathkeys(root,
														 mergeclauses,
														 trialsortkeys);
				Assert(newclauses != NIL);
			}
			else
				newclauses = mergeclauses;
			try_mergejoin_path(root,
							   joinrel,
							   outerpath,
							   innerpath,
							   merge_pathkeys,
							   newclauses,
							   NIL,
							   NIL,
							   jointype,
							   extra,
							   is_partial);
			cheapest_total_inner = innerpath;
		}
		/* 基于最低启动代价做同样的处理 ... */
		innerpath = get_cheapest_path_for_pathkeys(innerrel->pathlist,
												   trialsortkeys,
												   NULL,
												   STARTUP_COST,
												   is_partial);
		if (innerpath != NULL &&
			(cheapest_startup_inner == NULL ||
			 compare_path_costs(innerpath, cheapest_startup_inner,
								STARTUP_COST) < 0))
		{
			/* 找到一条更便宜（或同样便宜）的排序路径 */
			if (innerpath != cheapest_total_inner)
			{
				/*
				 * 如果已经构建过子句列表就避免重建；在大型连接树中可节省内存...
				 */
				if (newclauses == NIL)
				{
					if (sortkeycnt < num_sortkeys)
					{
						newclauses =
							trim_mergeclauses_for_inner_pathkeys(root,
																 mergeclauses,
																 trialsortkeys);
						Assert(newclauses != NIL);
					}
					else
						newclauses = mergeclauses;
				}
				try_mergejoin_path(root,
								   joinrel,
								   outerpath,
								   innerpath,
								   merge_pathkeys,
								   newclauses,
								   NIL,
								   NIL,
								   jointype,
								   extra,
								   is_partial);
			}
			cheapest_startup_inner = innerpath;
		}

		/*
		 * 如果我们需要所有子句，则不要考虑截断的排序键。
		 */
		if (useallclauses)
			break;
	}
}

/*
 * match_unsorted_outer
 * 	  通过对其每条可能的外侧路径应用迭代替换或归并连接（仅考虑已为归并
 * 	  排好足够顺序的外侧路径），为处理单个连接关系 'joinrel' 创建可能的
 * 	  连接路径。
 *
 * 我们总是为每条可用的外侧路径生成一条嵌套循环路径。实际上我们最多可能
 * 生成五条：一条使用总代价最低的内侧路径，一条使用同一路径并加物化，一条
 * 使用启动代价最低的内侧路径（如果不同），一条使用总代价最低的内侧索引
 * 扫描路径（如果有），以及一条使用启动代价最低的内侧索引扫描路径（如果不同）。
 *
 * 如果有可用的归并连接子句，我们也会考虑归并连接。详细注释见
 * generate_mergejoin_paths。
 *
 * 'joinrel' 是连接关系
 * 'outerrel' 是外侧连接关系
 * 'innerrel' 是内侧连接关系
 * 'jointype' 是要执行的连接类型
 * 'extra' 包含额外的输入值
 */
static void
match_unsorted_outer(PlannerInfo *root,
					 RelOptInfo *joinrel,
					 RelOptInfo *outerrel,
					 RelOptInfo *innerrel,
					 JoinType jointype,
					 JoinPathExtraData *extra)
{
	bool		nestjoinOK;
	bool		useallclauses;
	Path	   *inner_cheapest_total = innerrel->cheapest_total_path;
	Path	   *matpath = NULL;
	ListCell   *lc1;

	/*
	 * 目前我们在归并连接或嵌套循环连接中不支持 RIGHT_SEMI 连接。
	 */
	if (jointype == JOIN_RIGHT_SEMI)
		return;

	/*
	 * 嵌套循环连接只支持 inner、left、semi 和 anti 连接。此外，如果我们在
	 * 执行 right、right-anti 或 full 归并连接，必须将*所有*归并子句都用作
	 * 连接子句，否则计划将无效。（虽然这两个标志目前互为取反，但为了清晰起见
	 * 以及便于将来可能的变化，将它们分开保留。）
	 */
	switch (jointype)
	{
		case JOIN_INNER:
		case JOIN_LEFT:
		case JOIN_SEMI:
		case JOIN_ANTI:
			nestjoinOK = true;
			useallclauses = false;
			break;
		case JOIN_RIGHT:
		case JOIN_RIGHT_ANTI:
		case JOIN_FULL:
			nestjoinOK = false;
			useallclauses = true;
			break;
		default:
			elog(ERROR, "unrecognized join type: %d",
				 (int) jointype);
			nestjoinOK = false; /* 保持编译器安静（避免未初始化警告） */
			useallclauses = false;
			break;
	}

	/*
	 * 如果 inner_cheapest_total 由外侧关系参数化，则忽略它；我们将在下文把它
	 * 作为 cheapest_parameterized_paths 的成员加以考虑，但本例程中考虑的其他
	 * 可能性并不可用。
	 *
	 * 此外，如果内侧是一个已去重的关系，我们在这里无法生成任何有效路径，因为
	 * 内侧关系对外侧关系的依赖会使去重失去意义。
	 */
	if (PATH_PARAM_BY_REL(inner_cheapest_total, outerrel))
	{
		inner_cheapest_total = NULL;

		if (RELATION_WAS_MADE_UNIQUE(innerrel, extra->sjinfo, jointype))
			return;
	}

	if (nestjoinOK)
	{
		/*
		 * 考虑物化代价最低的内侧路径，除非物化已被禁用，或者该路径无论如何都会
		 * 物化其输出。
		 *
		 * 目前，我们只对非部分外侧路径考虑物化，因此在此测试 PGS_CONSIDER_NONPARTIAL
		 * 是正确的。如果以后想为部分路径考虑物化，就需要在设置了
		 * PGS_NESTLOOP_MATERIALIZE 时就创建 matpath，对部分路径无论如何都使用它，
		 * 而对非部分路径仅在同时设置了 PGS_CONSIDER_NONPARTIAL 时才使用。
		 */
		if ((extra->pgs_mask &
			 (PGS_NESTLOOP_MATERIALIZE | PGS_CONSIDER_NONPARTIAL)) ==
			(PGS_NESTLOOP_MATERIALIZE | PGS_CONSIDER_NONPARTIAL) &&
			inner_cheapest_total != NULL &&
			!ExecMaterializesOutput(inner_cheapest_total->pathtype))
			matpath = (Path *)
				create_material_path(innerrel, inner_cheapest_total, true);
	}

	foreach(lc1, outerrel->pathlist)
	{
		Path	   *outerpath = (Path *) lfirst(lc1);
		List	   *merge_pathkeys;

		/*
		 * 我们不能使用由内侧关系参数化的外侧路径。
		 */
		if (PATH_PARAM_BY_REL(outerpath, innerrel))
			continue;

		/*
		 * 结果将具有此排序顺序（即使它实现为嵌套循环，且即使某些归并子句由 qpqual
		 * 而非真正的归并子句实现）：
		 */
		merge_pathkeys = build_join_pathkeys(root, joinrel, jointype,
											 outerpath->pathkeys);

		if (nestjoinOK)
		{
			/*
			 * 考虑使用此外侧路径以及内侧关系各种可用路径的嵌套循环连接。我们考虑
			 * 内侧关系每种可用参数化方案（包括非参数化情况）下总代价最低的路径。
			 */
			ListCell   *lc2;

			foreach(lc2, innerrel->cheapest_parameterized_paths)
			{
				Path	   *innerpath = (Path *) lfirst(lc2);
				Path	   *mpath;

				try_nestloop_path(root,
								  joinrel,
								  outerpath,
								  innerpath,
								  merge_pathkeys,
								  jointype,
								  PGS_NESTLOOP_PLAIN,
								  extra);

				/*
				 * 尝试生成一条 Memoize 路径，看这是否能使嵌套循环变得更便宜。
				 */
				mpath = get_memoize_path(root, innerrel, outerrel,
										 innerpath, outerpath, jointype,
										 extra);
				if (mpath != NULL)
					try_nestloop_path(root,
									  joinrel,
									  outerpath,
									  mpath,
									  merge_pathkeys,
									  jointype,
									  PGS_NESTLOOP_MEMOIZE,
									  extra);
			}

			/* 同时也考虑代价最低内侧路径的物化形式 */
			if (matpath != NULL)
				try_nestloop_path(root,
								  joinrel,
								  outerpath,
								  matpath,
								  merge_pathkeys,
								  jointype,
								  PGS_NESTLOOP_MATERIALIZE,
								  extra);
		}

		/* 如果内侧关系由外侧参数化，则无法做其他任何事 */
		if (inner_cheapest_total == NULL)
			continue;

		/* 生成归并连接路径 */
		generate_mergejoin_paths(root, joinrel, innerrel, outerpath,
								 jointype, extra, useallclauses,
								 inner_cheapest_total, merge_pathkeys,
								 false);
	}

	/*
	 * 如果 outerrel 有任何部分路径且 joinrel 是并行安全的，则考虑部分嵌套循环
	 * 和部分归并连接计划。然而，我们无法处理需要 lateral 关系的连接，因为
	 * 部分路径不得被参数化。同样，我们无法处理 JOIN_FULL、JOIN_RIGHT 和
	 * JOIN_RIGHT_ANTI，因为它们可能产生错误的 NULL 填充行。
	 */
	if (joinrel->consider_parallel &&
		jointype != JOIN_FULL &&
		jointype != JOIN_RIGHT &&
		jointype != JOIN_RIGHT_ANTI &&
		outerrel->partial_pathlist != NIL &&
		bms_is_empty(joinrel->lateral_relids))
	{
		if (nestjoinOK)
			consider_parallel_nestloop(root, joinrel, outerrel, innerrel,
									   jointype, extra);

		/*
		 * 如果 inner_cheapest_total 为 NULL 或非并行安全，则查找总代价最低的并行
		 * 安全路径。
		 */
		if (inner_cheapest_total == NULL ||
			!inner_cheapest_total->parallel_safe)
		{
			inner_cheapest_total =
				get_cheapest_parallel_safe_total_inner(innerrel->pathlist);
		}

		if (inner_cheapest_total)
			consider_parallel_mergejoin(root, joinrel, outerrel, innerrel,
										jointype, extra,
										inner_cheapest_total);
	}
}

/*
 * consider_parallel_mergejoin
 * 	  尝试通过将外侧关系的部分路径与内侧关系的完整路径连接，为 joinrel
 * 	  构建部分路径。
 *
 * 'joinrel' 是连接关系
 * 'outerrel' 是外侧连接关系
 * 'innerrel' 是内侧连接关系
 * 'jointype' 是要执行的连接类型
 * 'extra' 包含额外的输入值
 * 'inner_cheapest_total' 是 innerrel 总代价最低的路径
 */
static void
consider_parallel_mergejoin(PlannerInfo *root,
							RelOptInfo *joinrel,
							RelOptInfo *outerrel,
							RelOptInfo *innerrel,
							JoinType jointype,
							JoinPathExtraData *extra,
							Path *inner_cheapest_total)
{
	ListCell   *lc1;

	/* 为每条部分外侧路径生成归并连接路径 */
	foreach(lc1, outerrel->partial_pathlist)
	{
		Path	   *outerpath = (Path *) lfirst(lc1);
		List	   *merge_pathkeys;

		/*
		 * 确定我们创建的任何路径将具有什么有用的排序顺序。
		 */
		merge_pathkeys = build_join_pathkeys(root, joinrel, jointype,
											 outerpath->pathkeys);

		generate_mergejoin_paths(root, joinrel, innerrel, outerpath, jointype,
								 extra, false, inner_cheapest_total,
								 merge_pathkeys, true);
	}
}

/*
 * consider_parallel_nestloop
 * 	  尝试通过将外侧关系的部分路径与内侧关系的完整路径连接，为 joinrel
 * 	  构建部分路径。
 *
 * 'joinrel' 是连接关系
 * 'outerrel' 是外侧连接关系
 * 'innerrel' 是内侧连接关系
 * 'jointype' 是要执行的连接类型
 * 'extra' 包含额外的输入值
 */
static void
consider_parallel_nestloop(PlannerInfo *root,
						   RelOptInfo *joinrel,
						   RelOptInfo *outerrel,
						   RelOptInfo *innerrel,
						   JoinType jointype,
						   JoinPathExtraData *extra)
{
	Path	   *inner_cheapest_total = innerrel->cheapest_total_path;
	Path	   *matpath = NULL;
	ListCell   *lc1;

	/*
	 * 考虑物化代价最低的内侧路径，除非：1) 此处已禁用物化，2) 代价最低的
	 * 内侧路径非并行安全，3) 代价最低的内侧路径由外侧关系参数化，或者
	 * 4) 代价最低的内侧路径无论如何都会物化其输出。
	 */
	if ((extra->pgs_mask & PGS_NESTLOOP_MATERIALIZE) != 0 &&
		inner_cheapest_total->parallel_safe &&
		!PATH_PARAM_BY_REL(inner_cheapest_total, outerrel) &&
		!ExecMaterializesOutput(inner_cheapest_total->pathtype))
	{
		matpath = (Path *)
			create_material_path(innerrel, inner_cheapest_total, true);
		Assert(matpath->parallel_safe);
	}

	foreach(lc1, outerrel->partial_pathlist)
	{
		Path	   *outerpath = (Path *) lfirst(lc1);
		List	   *pathkeys;
		ListCell   *lc2;

		/* 确定我们创建的任何路径将具有什么有用的排序顺序。 */
		pathkeys = build_join_pathkeys(root, joinrel, jointype,
									   outerpath->pathkeys);

		/*
		 * 尝试参数化路径中代价最低的路径；只有那些在连接到此 outerrel 时会产生
		 * 非参数化路径的路径才会通过 try_partial_nestloop_path。代价最低的非参数化
		 * 路径也在此列表中。
		 */
		foreach(lc2, innerrel->cheapest_parameterized_paths)
		{
			Path	   *innerpath = (Path *) lfirst(lc2);
			Path	   *mpath;

			/* 不能连接到非并行安全的内侧路径 */
			if (!innerpath->parallel_safe)
				continue;

			try_partial_nestloop_path(root, joinrel, outerpath, innerpath,
									  pathkeys, jointype,
									  PGS_NESTLOOP_PLAIN, extra);

			/*
			 * 尝试生成一条 Memoize 路径，看这是否能使嵌套循环变得更便宜。
			 */
			mpath = get_memoize_path(root, innerrel, outerrel,
									 innerpath, outerpath, jointype,
									 extra);
			if (mpath != NULL)
				try_partial_nestloop_path(root, joinrel, outerpath, mpath,
										  pathkeys, jointype,
										  PGS_NESTLOOP_MEMOIZE, extra);
		}

		/* 同时也考虑代价最低内侧路径的物化形式 */
		if (matpath != NULL)
			try_partial_nestloop_path(root, joinrel, outerpath, matpath,
									  pathkeys, jointype,
									  PGS_NESTLOOP_MATERIALIZE, extra);
	}
}

/*
 * hash_inner_and_outer
 * 	  通过显式哈希每个可用哈希子句的外侧和内侧键，创建哈希连接路径。
 *
 * 'joinrel' 是连接关系
 * 'outerrel' 是外侧连接关系
 * 'innerrel' 是内侧连接关系
 * 'jointype' 是要执行的连接类型
 * 'extra' 包含额外的输入值
 */
static void
hash_inner_and_outer(PlannerInfo *root,
					 RelOptInfo *joinrel,
					 RelOptInfo *outerrel,
					 RelOptInfo *innerrel,
					 JoinType jointype,
					 JoinPathExtraData *extra)
{
	bool		isouterjoin = IS_OUTER_JOIN(jointype);
	List	   *hashclauses;
	ListCell   *l;

	/*
	 * 对于任意给定的外侧和内侧关系对，我们只需构建一个 hashclauses 列表；
	 * 所有可哈希的子句都将用作键。
	 *
	 * 扫描该连接的 restrictinfo 列表，查找可用于这对子关系的可哈希连接子句。
	 */
	hashclauses = NIL;
	foreach(l, extra->restrictlist)
	{
		RestrictInfo *restrictinfo = (RestrictInfo *) lfirst(l);

		/*
		 * 如果正在处理外连接，则仅使用其自身的连接子句进行哈希。对于内连接，
		 * 无需如此挑剔。
		 */
		if (isouterjoin && RINFO_IS_PUSHED_DOWN(restrictinfo, joinrel->relids))
			continue;

		if (!restrictinfo->can_join ||
			restrictinfo->hashjoinoperator == InvalidOid)
			continue;			/* 不可哈希连接 */

		/*
		 * 检查子句是否形如 "outer op inner" 或 "inner op outer"。
		 */
		if (!clause_sides_match_join(restrictinfo, outerrel->relids,
									 innerrel->relids))
			continue;			/* 不适用于这些输入关系 */

		/*
		 * 如果子句形如 "inner op outer"，检查其操作符是否具有有效的交换子操作符。
		 * 这是必需的，因为此类形式的 hashclauses 会在 createplan.c 中被交换，以将
		 * 外侧 Var 放到左侧（参见 get_switched_clauses）。这大概绝不会失败，因为
		 * 可哈希操作符应当有交换子操作符，但仍需保持谨慎。
		 *
		 * 该子句可哈希连接，表明它是一个 OpExpr。
		 */
		if (!restrictinfo->outer_is_left &&
			!OidIsValid(get_commutator(castNode(OpExpr, restrictinfo->clause)->opno)))
			continue;

		hashclauses = lappend(hashclauses, restrictinfo);
	}

	/* 如果找到任何可用的 hashclauses，则创建路径 */
	if (hashclauses)
	{
		/*
		 * 我们同时考虑总代价最低和启动代价最低的外侧路径。不过，无需考虑除
		 * 总代价最低之外的任何内侧路径。
		 */
		Path	   *cheapest_startup_outer = outerrel->cheapest_startup_path;
		Path	   *cheapest_total_outer = outerrel->cheapest_total_path;
		Path	   *cheapest_total_inner = innerrel->cheapest_total_path;
		ListCell   *lc1;
		ListCell   *lc2;

		/*
		 * 如果任一总代价最低路径由另一个关系参数化，我们就不能使用哈希连接。
		 * （没有必要查找备选输入路径，因为这些路径应当已经是参数化程度最低的
		 * 可用路径了。）
		 */
		if (PATH_PARAM_BY_REL(cheapest_total_outer, innerrel) ||
			PATH_PARAM_BY_REL(cheapest_total_inner, outerrel))
			return;

		/*
		 * 将启动代价最低的外侧路径与总代价最低的内侧路径配对考虑，然后再考虑
		 * 包括参数化路径在内的总代价最低路径的配对。没有必要基于可能较低的启动
		 * 代价来生成参数化路径，因此这样做已经足够。
		 */
		if (cheapest_startup_outer != NULL)
			try_hashjoin_path(root,
							  joinrel,
							  cheapest_startup_outer,
							  cheapest_total_inner,
							  hashclauses,
							  jointype,
							  extra);

		foreach(lc1, outerrel->cheapest_parameterized_paths)
		{
			Path	   *outerpath = (Path *) lfirst(lc1);

			/*
			 * 我们不能使用由内侧关系参数化的外侧路径。
			 */
			if (PATH_PARAM_BY_REL(outerpath, innerrel))
				continue;

			foreach(lc2, innerrel->cheapest_parameterized_paths)
			{
				Path	   *innerpath = (Path *) lfirst(lc2);

				/*
				 * 我们也不能使用由外侧关系参数化的内侧路径。
				 */
				if (PATH_PARAM_BY_REL(innerpath, outerrel))
					continue;

				if (outerpath == cheapest_startup_outer &&
					innerpath == cheapest_total_inner)
					continue;	/* 已经尝试过了 */

				try_hashjoin_path(root,
								  joinrel,
								  outerpath,
								  innerpath,
								  hashclauses,
								  jointype,
								  extra);
			}
		}

		/*
		 * 如果 joinrel 是并行安全的，我们也许可以考虑部分哈希连接。
		 *
		 * 但是，我们无法处理 JOIN_RIGHT_SEMI，因为哈希表要么是共享哈希表，要么是
		 * 每个后端私有的哈希表。在共享情况下，对匹配标志没有并发保护，因此多个
		 * 工作进程可能并发地检查和设置这些标志，从而可能产生错误结果。在私有情况
		 * 下，每个工作进程拥有自己的一份哈希表副本，因此没有任何单一进程拥有所有
		 * 匹配标志。
		 *
		 * 此外，结果路径不得是参数化的。
		 */
		if (joinrel->consider_parallel &&
			jointype != JOIN_RIGHT_SEMI &&
			outerrel->partial_pathlist != NIL &&
			bms_is_empty(joinrel->lateral_relids))
		{
			Path	   *cheapest_partial_outer;
			Path	   *cheapest_partial_inner = NULL;
			Path	   *cheapest_safe_inner = NULL;

			cheapest_partial_outer =
				(Path *) linitial(outerrel->partial_pathlist);

			/*
			 * 我们能否也使用部分内侧计划，以便并行构建共享哈希表？
			 */
			if (innerrel->partial_pathlist != NIL &&
				enable_parallel_hash)
			{
				cheapest_partial_inner =
					(Path *) linitial(innerrel->partial_pathlist);
				try_partial_hashjoin_path(root, joinrel,
										  cheapest_partial_outer,
										  cheapest_partial_inner,
										  hashclauses, jointype, extra,
										  true /* parallel_hash */ );
			}

			/*
			 * 通常，只要 joinrel 是并行安全的，总代价最低的内侧路径也会是并行安全的，
			 * 但如果不是，我们就必须搜索总代价最低、并行安全且非参数化的内侧路径。
			 * 如果是 full、right 或 right-anti 连接，我们不能使用并行（在每个后端构建
			 * 哈希表），因为没有任何单一进程拥有所有匹配位。
			 */
			if (jointype == JOIN_FULL ||
				jointype == JOIN_RIGHT ||
				jointype == JOIN_RIGHT_ANTI)
				cheapest_safe_inner = NULL;
			else if (cheapest_total_inner->parallel_safe)
				cheapest_safe_inner = cheapest_total_inner;
			else
				cheapest_safe_inner =
					get_cheapest_parallel_safe_total_inner(innerrel->pathlist);

			if (cheapest_safe_inner != NULL)
				try_partial_hashjoin_path(root, joinrel,
										  cheapest_partial_outer,
										  cheapest_safe_inner,
										  hashclauses, jointype, extra,
										  false /* parallel_hash */ );
		}
	}
}

/*
 * select_mergejoin_clauses
 * 	  选择可用于特定连接的归并连接子句。
 * 	  返回这些子句的 RestrictInfo 节点列表。
 *
 * *mergejoin_allowed 通常设为 true，但如果这是 right-semi 连接，或者这是
 * right/right-anti/full 连接且存在不可归并连接的连接子句，则将其设为 false。
 * 执行器的归并连接机制无法处理此类情况，因此我们必须避免生成归并连接计划。
 * （注意，此标志*不*检查是否实际存在任何可归并连接的子句。这是正确的，
 * 因为在某些情况下我们需要构建无子句的归并连接。因此，仅返回 NIL 不足以
 * 区分安全情况与不安全情况。）
 *
 * 我们还会标记每个选中的 RestrictInfo，以指示哪一侧当前被视为外侧。
 * 这些是临时标记，仅在当前 add_paths_to_joinrel() 调用期间有效！
 *
 * 我们检查该连接已知的每个 restrictinfo 子句，看它是否可归并连接，并涉及
 * 当前关注的两个子关系中的变量。
 */
static List *
select_mergejoin_clauses(PlannerInfo *root,
						 RelOptInfo *joinrel,
						 RelOptInfo *outerrel,
						 RelOptInfo *innerrel,
						 List *restrictlist,
						 JoinType jointype,
						 bool *mergejoin_allowed)
{
	List	   *result_list = NIL;
	bool		isouterjoin = IS_OUTER_JOIN(jointype);
	bool		have_nonmergeable_joinclause = false;
	ListCell   *l;

	/*
	 * 目前我们在归并连接中不支持 RIGHT_SEMI 连接：在此处交换输入带来的收益往往较小。
	 */
	if (jointype == JOIN_RIGHT_SEMI)
	{
		*mergejoin_allowed = false;
		return NIL;
	}

	foreach(l, restrictlist)
	{
		RestrictInfo *restrictinfo = (RestrictInfo *) lfirst(l);

		/*
		 * 如果正在处理外连接，则仅在归并中使用其自身的连接子句。对于内连接，我们
		 * 也可以使用下推的子句。（注意：此处不设置 have_nonmergeable_joinclause，
		 * 因为下推的子句将成为 otherquals 而非 joinquals。）
		 */
		if (isouterjoin && RINFO_IS_PUSHED_DOWN(restrictinfo, joinrel->relids))
			continue;

		/* 检查该子句是否为可归并的操作符子句 */
		if (!restrictinfo->can_join ||
			restrictinfo->mergeopfamilies == NIL)
		{
			/*
			 * 执行 right/right-anti/full 归并连接时，执行器可以处理作为常量的额外
			 * joinqual，但不能处理其他任何形式。（支持常量的原因是为了能够执行
			 * FULL JOIN ON FALSE。）
			 */
			if (!restrictinfo->clause || !IsA(restrictinfo->clause, Const))
				have_nonmergeable_joinclause = true;
			continue;			/* 不可归并连接 */
		}

		/*
		 * 检查子句是否形如 "outer op inner" 或 "inner op outer"。
		 */
		if (!clause_sides_match_join(restrictinfo, outerrel->relids,
									 innerrel->relids))
		{
			have_nonmergeable_joinclause = true;
			continue;			/* 不适用于这些输入关系 */
		}

		/*
		 * 如果子句形如 "inner op outer"，检查其操作符是否具有有效的交换子操作符。
		 * 这是必需的，因为此类形式的归并连接子句会在 createplan.c 中被交换，以将
		 * 外侧 Var 放到左侧（参见 get_switched_clauses）。这大概绝不会失败，因为
		 * 可归并连接的操作符应当有交换子操作符，但仍需保持谨慎。
		 *
		 * 该子句可归并连接，表明它是一个 OpExpr。
		 */
		if (!restrictinfo->outer_is_left &&
			!OidIsValid(get_commutator(castNode(OpExpr, restrictinfo->clause)->opno)))
		{
			have_nonmergeable_joinclause = true;
			continue;
		}

		/*
		 * 要求每一侧都具有非冗余等价类。这一限制是必需的，因为规划器的多个部分
		 * 都预期归并中的每个子句都能与规范路径键列表中的某个路径键相关联，而冗余
		 * 等价类不能出现在规范排序顺序中。（XXX 放宽此限制或许值得，但在 8.3 时
		 * 没有足够时间处理。）
		 */
		update_mergeclause_eclasses(root, restrictinfo);

		if (EC_MUST_BE_REDUNDANT(restrictinfo->left_ec) ||
			EC_MUST_BE_REDUNDANT(restrictinfo->right_ec))
		{
			have_nonmergeable_joinclause = true;
			continue;			/* 无法处理冗余等价类 */
		}

		result_list = lappend(result_list, restrictinfo);
	}

	/*
	 * 报告是否允许归并连接（参见函数顶部的注释）。
	 */
	switch (jointype)
	{
		case JOIN_RIGHT:
		case JOIN_RIGHT_ANTI:
		case JOIN_FULL:
			*mergejoin_allowed = !have_nonmergeable_joinclause;
			break;
		default:
			*mergejoin_allowed = true;
			break;
	}

	return result_list;
}
