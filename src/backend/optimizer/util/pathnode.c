/*-------------------------------------------------------------------------
 *
 * pathnode.c
 * 	  操作路径列表和创建路径节点的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/pathnode.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/htup_details.h"
#include "executor/nodeSetOp.h"
#include "foreign/fdwapi.h"
#include "miscadmin.h"
#include "nodes/extensible.h"
#include "optimizer/appendinfo.h"
#include "optimizer/clauses.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/planmain.h"
#include "optimizer/tlist.h"
#include "parser/parsetree.h"
#include "utils/memutils.h"
#include "utils/selfuncs.h"

typedef enum
{
	COSTS_EQUAL,				/* 路径代价在模糊意义上相等 */
	COSTS_BETTER1,				/* 第一条路径比第二条更便宜 */
	COSTS_BETTER2,				/* 第二条路径比第一条更便宜 */
	COSTS_DIFFERENT,			/* 两条路径在代价上互不支配 */
} PathCostComparison;

/*
 * STD_FUZZ_FACTOR 是 compare_path_costs_fuzzily 使用的标准模糊因子。
 * XXX 是否值得使其由用户控制？它在规划器运行时间与路径代价比较精度之间
 * 提供权衡。
 */
#define STD_FUZZ_FACTOR 1.01

static int	append_total_cost_compare(const ListCell *a, const ListCell *b);
static int	append_startup_cost_compare(const ListCell *a, const ListCell *b);
static List *reparameterize_pathlist_by_child(PlannerInfo *root,
											  List *pathlist,
											  RelOptInfo *child_rel);
static bool pathlist_is_reparameterizable_by_child(List *pathlist,
												   RelOptInfo *child_rel);


/*****************************************************************************
 * 		杂项路径工具函数
 *****************************************************************************/

/*
 * compare_path_costs
 * 	  根据指定准则，若 path1 比 path2 更便宜、代价相同或更昂贵，则分别返回
 * 	  -1、0 或 +1。
 */
int
compare_path_costs(Path *path1, Path *path2, CostSelector criterion)
{
	/* 禁用节点数若不同，则优先于其他一切条件。 */
	if (unlikely(path1->disabled_nodes != path2->disabled_nodes))
	{
		if (path1->disabled_nodes < path2->disabled_nodes)
			return -1;
		else
			return +1;
	}

	if (criterion == STARTUP_COST)
	{
		if (path1->startup_cost < path2->startup_cost)
			return -1;
		if (path1->startup_cost > path2->startup_cost)
			return +1;

		/*
		 * 如果两条路径的启动代价相同（这并不少见），则按总代价排序。
		 */
		if (path1->total_cost < path2->total_cost)
			return -1;
		if (path1->total_cost > path2->total_cost)
			return +1;
	}
	else
	{
		if (path1->total_cost < path2->total_cost)
			return -1;
		if (path1->total_cost > path2->total_cost)
			return +1;

		/*
		 * 如果两条路径的总代价相同，则按启动代价排序。
		 */
		if (path1->startup_cost < path2->startup_cost)
			return -1;
		if (path1->startup_cost > path2->startup_cost)
			return +1;
	}
	return 0;
}

/*
 * compare_fractional_path_costs
 * 	  根据获取总元组的指定比例时 path1 比 path2 更便宜、代价相同或更昂贵，
 * 	  分别返回 -1、0 或 +1。
 *
 * 如果 fraction <= 0 或 > 1，则将其解释为 1，即选择 total_cost 更低的路径。
 */
int
compare_fractional_path_costs(Path *path1, Path *path2,
							  double fraction)
{
	Cost		cost1,
				cost2;

	/* 禁用节点数若不同，则优先于其他一切条件。 */
	if (unlikely(path1->disabled_nodes != path2->disabled_nodes))
	{
		if (path1->disabled_nodes < path2->disabled_nodes)
			return -1;
		else
			return +1;
	}

	if (fraction <= 0.0 || fraction >= 1.0)
		return compare_path_costs(path1, path2, TOTAL_COST);
	cost1 = path1->startup_cost +
		fraction * (path1->total_cost - path1->startup_cost);
	cost2 = path2->startup_cost +
		fraction * (path2->total_cost - path2->startup_cost);
	if (cost1 < cost2)
		return -1;
	if (cost1 > cost2)
		return +1;
	return 0;
}

/*
 * compare_path_costs_fuzzily
 * 	  比较两条路径的代价，判断其中一条是否可以说支配另一条。
 *
 * 我们使用模糊比较，以便 add_path() 可以避免同时保留一对代价差异微不足道
 * 的路径。
 *
 * fuzz_factor 参数必须为 1.0 加 delta，其中 delta 是被视为显著差异的较小
 * 代价的比例。例如，fuzz_factor = 1.01 使模糊容限为较小代价的 1%。
 *
 * 如果启动代价和总代价在模糊意义上都相同，则称两条路径代价 "相等"。如果
 * path1 具有模糊意义上更优的启动代价且总代价模糊不劣，或总代价模糊更优且
 * 启动代价模糊不劣，则称 path1 优于 path2。反向成立时 path2 优于 path1。
 * 最后，如果一条路径在启动代价上模糊优于另一条，而在总代价上模糊劣于另一
 * 条，我们只说它们的代价 "不同"，因为在整个性能谱上谁也不支配谁。
 *
 * 此函数还强制执行一项策略规则：当 parent->consider_startup 和
 * parent->consider_param_startup 中相关的那个为 false 时，路径不能仅凭良好
 * 的启动代价在比较中存活，因此当总代价落败方的该标志为 false 时，我们绝不
 * 返回 COSTS_DIFFERENT。（但如果总代价在模糊意义上相等，我们仍会比较启动
 * 代价，以期淘汰其中一条路径。）
 */
static PathCostComparison
compare_path_costs_fuzzily(Path *path1, Path *path2, double fuzz_factor)
{
#define CONSIDER_PATH_STARTUP_COST(p)  \
	((p)->param_info == NULL ? (p)->parent->consider_startup : (p)->parent->consider_param_startup)

	/* 禁用节点数若不同，则优先于其他一切条件。 */
	if (unlikely(path1->disabled_nodes != path2->disabled_nodes))
	{
		if (path1->disabled_nodes < path2->disabled_nodes)
			return COSTS_BETTER1;
		else
			return COSTS_BETTER2;
	}

	/*
	 * 先检查总代价，因为它更可能不同；许多路径的启动代价为零。
	 */
	if (path1->total_cost > path2->total_cost * fuzz_factor)
	{
		/* path1 在总代价上模糊更差 */
		if (CONSIDER_PATH_STARTUP_COST(path1) &&
			path2->startup_cost > path1->startup_cost * fuzz_factor)
		{
			/* ……但 path2 在启动代价上模糊更差，因此返回 DIFFERENT */
			return COSTS_DIFFERENT;
		}
		/* 否则 path2 支配 */
		return COSTS_BETTER2;
	}
	if (path2->total_cost > path1->total_cost * fuzz_factor)
	{
		/* path2 在总代价上模糊更差 */
		if (CONSIDER_PATH_STARTUP_COST(path2) &&
			path1->startup_cost > path2->startup_cost * fuzz_factor)
		{
			/* ……但 path1 在启动代价上模糊更差，因此返回 DIFFERENT */
			return COSTS_DIFFERENT;
		}
		/* 否则 path1 支配 */
		return COSTS_BETTER1;
	}
	/* 总代价在模糊意义上相同…… */
	if (path1->startup_cost > path2->startup_cost * fuzz_factor)
	{
		/* ……但 path1 在启动代价上模糊更差，因此 path2 胜出 */
		return COSTS_BETTER2;
	}
	if (path2->startup_cost > path1->startup_cost * fuzz_factor)
	{
		/* ……但 path2 在启动代价上模糊更差，因此 path1 胜出 */
		return COSTS_BETTER1;
	}
	/* 两个代价在模糊意义上都相同 */
	return COSTS_EQUAL;

#undef CONSIDER_PATH_STARTUP_COST
}

/*
 * set_cheapest
 * 	  从关系的所有路径中找出代价最低的路径，并保存在关系的 cheapest-path
 * 	  字段中。
 *
 * cheapest_total_path 通常是总代价最低的非参数化路径；但如果没有非参数化
 * 路径，则将其设为最佳（参数化程度最低且最便宜）的参数化路径。然而，只有
 * 非参数化路径才被视为 cheapest_startup_path 的候选，因此如果没有非参数化
 * 路径，cheapest_startup_path 将为 NULL。
 *
 * cheapest_parameterized_paths 列表收集所有在该关系的 add_path() 竞赛中
 * 存活下来的参数化路径。（由于 add_path 对参数化路径忽略 pathkey，这些路径
 * 将是在各自参数化下具有最佳代价或最佳行数的路径。某些情况下同一参数化可能
 * 同时拥有并行安全和非并行安全路径，但这应该相对罕见，因为最典型的情况是
 * 同一关系的所有路径要么都是并行安全的，要么都不是。）
 *
 * 如果存在总代价最低的非参数化路径，cheapest_parameterized_paths 始终也会
 * 包含它；该列表的调用方发现包含它会更方便。
 *
 * 此函数通常仅在完成 rel 节点路径列表的构建后调用。
 */
void
set_cheapest(RelOptInfo *parent_rel)
{
	Path	   *cheapest_startup_path;
	Path	   *cheapest_total_path;
	Path	   *best_param_path;
	List	   *parameterized_paths;
	ListCell   *p;

	Assert(IsA(parent_rel, RelOptInfo));

	if (parent_rel->pathlist == NIL)
		elog(ERROR, "could not devise a query plan for the given query");

	cheapest_startup_path = cheapest_total_path = best_param_path = NULL;
	parameterized_paths = NIL;

	foreach(p, parent_rel->pathlist)
	{
		Path	   *path = (Path *) lfirst(p);
		int			cmp;

		if (path->param_info)
		{
			/* 参数化路径，因此添加到 parameterized_paths */
			parameterized_paths = lappend(parameterized_paths, path);

			/*
			 * 如果已经有了非参数化的 cheapest-total 路径，就不再关心查找最佳参数化
			 * 路径，直接继续。
			 */
			if (cheapest_total_path)
				continue;

			/*
			 * 否则，跟踪最佳参数化路径，即在最小参数化的路径中总代价最低的那一条。
			 */
			if (best_param_path == NULL)
				best_param_path = path;
			else
			{
				switch (bms_subset_compare(PATH_REQ_OUTER(path),
										   PATH_REQ_OUTER(best_param_path)))
				{
					case BMS_EQUAL:
						/* 保留更便宜的那个 */
						if (compare_path_costs(path, best_param_path,
											   TOTAL_COST) < 0)
							best_param_path = path;
						break;
					case BMS_SUBSET1:
						/* 新路径参数化程度更低 */
						best_param_path = path;
						break;
					case BMS_SUBSET2:
						/* 旧路径参数化程度更低，保留它 */
						break;
					case BMS_DIFFERENT:

						/*
						 * 这意味着两条路径都不具有该关系的最小可能参数化。我们暂时保留旧路径，
						 * 直到遇到更好的路径。
						 */
						break;
				}
			}
		}
		else
		{
			/* 非参数化路径，因此考虑用于 cheapest 槽 */
			if (cheapest_total_path == NULL)
			{
				cheapest_startup_path = cheapest_total_path = path;
				continue;
			}

			/*
			 * 如果找到两条代价完全相同的路径，尽量保留排序更好的一条。这两条路径可能
			 * 具有不相关的排序顺序，这种情况下我们只能猜测哪一条可能更好保留，但如
			 * 果其中一条明显更优，我们绝对应该保留它。
			 */
			cmp = compare_path_costs(cheapest_startup_path, path, STARTUP_COST);
			if (cmp > 0 ||
				(cmp == 0 &&
				 compare_pathkeys(cheapest_startup_path->pathkeys,
								  path->pathkeys) == PATHKEYS_BETTER2))
				cheapest_startup_path = path;

			cmp = compare_path_costs(cheapest_total_path, path, TOTAL_COST);
			if (cmp > 0 ||
				(cmp == 0 &&
				 compare_pathkeys(cheapest_total_path->pathkeys,
								  path->pathkeys) == PATHKEYS_BETTER2))
				cheapest_total_path = path;
		}
	}

	/* 将最便宜的非参数化路径（如有）添加到 parameterized_paths */
	if (cheapest_total_path)
		parameterized_paths = lcons(cheapest_total_path, parameterized_paths);

	/*
	 * 如果没有非参数化路径，则将最佳参数化路径用作 cheapest_total_path（但
	 * 不用作 cheapest_startup_path）。
	 */
	if (cheapest_total_path == NULL)
		cheapest_total_path = best_param_path;
	Assert(cheapest_total_path != NULL);

	parent_rel->cheapest_startup_path = cheapest_startup_path;
	parent_rel->cheapest_total_path = cheapest_total_path;
	parent_rel->cheapest_parameterized_paths = parameterized_paths;
}

/*
 * add_path
 * 	  为指定的父关系考虑一条潜在的实现路径，如果它值得考虑，则将其添加到
 * 	  该关系的 pathlist 中。
 *
 * 	  如果一条路径比具有相同或超集参数化关系的任何现有路径拥有更好的排序
 * 	  顺序（更好的 pathkey）、更低的代价（见下文定义）或生成更少的行，则
 * 	  它值得考虑。我们也认为并行安全的路径比其他路径更值得保留。
 *
 *    更低的代价可以指更低的总代价或更低的启动代价；如果一条路径在一方面
 *    更便宜而另一条在另一方面更便宜，则两者都保留。然而，当某些路径类型
 *    被禁用时（例如由于 enable_seqscan=false），使用禁用路径类型的次数被
 *    视为代价中更高阶的分量。因此，如果路径 A 不使用任何禁用路径类型，而
 *    路径 B 使用 1 个或多个禁用路径类型，那么无论估算的启动代价和总代价
 *    如何，A 都更便宜。在比较使用相同数量禁用路径节点的路径时，启动代价和
 *    总代价本质上充当平局裁决者；但在实践中几乎总是会用到这一裁决，因为
 *    通常没有路径类型被禁用。
 *
 * 	  除了可能添加 new_path 之外，我们还会从该关系的 pathlist 中移除任何
 *    被 new_path 支配的旧路径——即 new_path 更便宜、排序至少同样好、生成
 *    的行数不多于旧路径、不需要旧路径所不需要的外层关系，且并行安全性不低
 *    于旧路径。
 *
 * 	  在大多数情况下，具有超集参数化的路径会生成更少的行（因为它有更多
 * 	  连接子句要应用），因此这两个衡量指标会朝相反方向变化；这意味着一种
 * 	  参数化的路径很少能支配另一种参数化的路径。但此类情况确实会出现，
 * 	  因此我们无论如何都执行全套检查。
 *
 * 	  本函数及其兄弟函数 add_path_precheck 中嵌入了两项策略决策。首先，
 * 	  我们将所有参数化路径视为具有 NIL pathkey，使它们不能凭排序顺序在
 * 	  比较中胜出。这是为了减少保留的参数化路径数量；参见
 * 	  src/backend/optimizer/README 中的讨论。
 *
 * 	  其次，只有对于非参数化路径 parent_rel->consider_startup 为 true，或
 * 	  对于参数化路径 parent_rel->consider_param_startup 为 true 时，我们才
 * 	  认为低启动代价是有意义的。同样，这允许更早地丢弃无用路径。
 *
 * 	  pathlist 按 disabled_nodes 和随后的 total_cost 排序，更便宜的路径在
 * 	  前面。在此例程内，这只是个提速技巧：这样做使我们更有可能在几次比较
 * 	  而不是许多次比较后拒绝劣质路径。然而，add_path_precheck 依赖此顺序
 * 	  以便在可能时提前退出。
 *
 * 	  注意：被丢弃的 Path 对象会立即被 pfree，以减少规划器内存消耗。我们
 * 	  不敢尝试释放 Path 的子结构，因为其中很大一部分可能与其他 Path 或
 * 	  查询树本身共享；但仅回收被丢弃的 Path 节点在大型连接树中就是非常有
 * 	  用的节省。我们也可以回收 pathlist 的 List 节点。
 *
 * 	  正如 optimizer/README 中所述，删除先前接受的 Path 是安全的，因为我们
 * 	  知道该关系的路径目前不可能被任何其他关系（如更高层连接）引用。然而，
 * 	  某些情况下某条 Path 可能被同一关系的另一条 Path 引用；我们不得删除
 * 	  此类 Path，即使它被新路径支配。目前这仅发生在 IndexPath 对象上，它们
 * 	  可能作为 BitmapHeapPath 的子节点被引用，同时自身也是一条路径。因此，
 * 	  在拒绝 IndexPath 时我们不会 pfree 它。
 *
 * "parent_rel" 是该路径对应的关系项。
 * "new_path" 是 parent_rel 的一条潜在路径。
 *
 * 无返回值，但会修改 parent_rel->pathlist。
 */
void
add_path(RelOptInfo *parent_rel, Path *new_path)
{
	bool		accept_new = true;	/* 除非找到更优的旧路径 */
	int			insert_at = 0;	/* 新项插入位置 */
	List	   *new_path_pathkeys;
	ListCell   *p1;

	/*
	 * 这是检查查询取消的方便位置——规划器的任何部分都不会长时间不调用
	 * add_path()。
	 */
	CHECK_FOR_INTERRUPTS();

	/* 按上述注释，假定参数化路径没有 pathkey */
	new_path_pathkeys = new_path->param_info ? NIL : new_path->pathkeys;

	/*
	 * 循环检查拟议的新路径与旧路径。注意可能有不止一条旧路径因被 new_path
	 * 支配而被丢弃。
	 */
	foreach(p1, parent_rel->pathlist)
	{
		Path	   *old_path = (Path *) lfirst(p1);
		bool		remove_old = false; /* 除非新路径被证明更优 */
		PathCostComparison costcmp;
		PathKeysComparison keyscmp;
		BMS_Comparison outercmp;

		/*
		 * 使用标准模糊容限执行模糊代价比较。
		 */
		costcmp = compare_path_costs_fuzzily(new_path, old_path,
											 STD_FUZZ_FACTOR);

		/*
		 * 如果两条路径在启动代价和总代价上的比较结果相反，则我们希望同时保留
		 * 两者，并且可以跳过比较 pathkey 和 required_outer 关系。如果比较方向
		 * 相同，则继续执行其他比较。行数最后检查。（我们按此顺序执行测试，是因为
		 * 代价比较最可能得出 "不同"，其次是 pathkey 比较。如上所述，行数很少产生
		 * 差异，因此尽管比较起来代价低廉，也没有必要更早检查。）
		 */
		if (costcmp != COSTS_DIFFERENT)
		{
			/* 同样检查两者中是否有任一方在 pathkey 上支配另一方 */
			List	   *old_path_pathkeys;

			old_path_pathkeys = old_path->param_info ? NIL : old_path->pathkeys;
			keyscmp = compare_pathkeys(new_path_pathkeys,
									   old_path_pathkeys);
			if (keyscmp != PATHKEYS_DIFFERENT)
			{
				switch (costcmp)
				{
					case COSTS_EQUAL:
						outercmp = bms_subset_compare(PATH_REQ_OUTER(new_path),
													  PATH_REQ_OUTER(old_path));
						if (keyscmp == PATHKEYS_BETTER1)
						{
							if ((outercmp == BMS_EQUAL ||
								 outercmp == BMS_SUBSET1) &&
								new_path->rows <= old_path->rows &&
								new_path->parallel_safe >= old_path->parallel_safe)
								remove_old = true;	/* new 支配 old */
						}
						else if (keyscmp == PATHKEYS_BETTER2)
						{
							if ((outercmp == BMS_EQUAL ||
								 outercmp == BMS_SUBSET2) &&
								new_path->rows >= old_path->rows &&
								new_path->parallel_safe <= old_path->parallel_safe)
								accept_new = false; /* old 支配 new */
						}
						else	/* keyscmp == PATHKEYS_EQUAL */
						{
							if (outercmp == BMS_EQUAL)
							{
								/*
								 * 相同的 pathkey 和外层关系，且代价在模糊意义上相同，因此只保留一条；为
								 * 决定保留哪一条，先检查并行安全性，再检查行数，再使用非常小的模糊容限
								 * 执行模糊代价比较。（我们过去使用精确代价比较，但这会因代价估算中的
								 * 舍入误差导致令人恼火的特定平台计划差异。）如果仍然平局，则随意仅保留
								 * 旧路径。注意即使较不模糊的比较判定启动代价和总代价比较结果相反，我们
								 * 仍将仅保留旧路径。
								 */
								if (new_path->parallel_safe >
									old_path->parallel_safe)
									remove_old = true;	/* new 支配 old */
								else if (new_path->parallel_safe <
										 old_path->parallel_safe)
									accept_new = false; /* old 支配 new */
								else if (new_path->rows < old_path->rows)
									remove_old = true;	/* new 支配 old */
								else if (new_path->rows > old_path->rows)
									accept_new = false; /* old 支配 new */
								else if (compare_path_costs_fuzzily(new_path,
																	old_path,
																	1.0000000001) == COSTS_BETTER1)
									remove_old = true;	/* new 支配 old */
								else
									accept_new = false; /* old 等于或支配 new */
							}
							else if (outercmp == BMS_SUBSET1 &&
									 new_path->rows <= old_path->rows &&
									 new_path->parallel_safe >= old_path->parallel_safe)
								remove_old = true;	/* new 支配 old */
							else if (outercmp == BMS_SUBSET2 &&
									 new_path->rows >= old_path->rows &&
									 new_path->parallel_safe <= old_path->parallel_safe)
								accept_new = false; /* old 支配 new */
							/* 否则参数化不同，保留两者 */
						}
						break;
					case COSTS_BETTER1:
						if (keyscmp != PATHKEYS_BETTER2)
						{
							outercmp = bms_subset_compare(PATH_REQ_OUTER(new_path),
														  PATH_REQ_OUTER(old_path));
							if ((outercmp == BMS_EQUAL ||
								 outercmp == BMS_SUBSET1) &&
								new_path->rows <= old_path->rows &&
								new_path->parallel_safe >= old_path->parallel_safe)
								remove_old = true;	/* new 支配 old */
						}
						break;
					case COSTS_BETTER2:
						if (keyscmp != PATHKEYS_BETTER1)
						{
							outercmp = bms_subset_compare(PATH_REQ_OUTER(new_path),
														  PATH_REQ_OUTER(old_path));
							if ((outercmp == BMS_EQUAL ||
								 outercmp == BMS_SUBSET2) &&
								new_path->rows >= old_path->rows &&
								new_path->parallel_safe <= old_path->parallel_safe)
								accept_new = false; /* old 支配 new */
						}
						break;
					case COSTS_DIFFERENT:

						/*
						 * 无法到达此处，但保留此 case 以避免编译器告警
						 */
						break;
				}
			}
		}

		/*
		 * 如果被 new 支配，则从 pathlist 中移除当前元素。
		 */
		if (remove_old)
		{
			parent_rel->pathlist = foreach_delete_current(parent_rel->pathlist,
														  p1);

			/*
			 * 尽可能删除已删除单元格指向的数据
			 */
			if (!IsA(old_path, IndexPath))
				pfree(old_path);
		}
		else
		{
			/*
			 * 如果 new 拥有更多禁用节点，或节点数相同但总代价更大，则它属于该旧路径
			 * 之后
			 */
			if (new_path->disabled_nodes > old_path->disabled_nodes ||
				(new_path->disabled_nodes == old_path->disabled_nodes &&
				 new_path->total_cost >= old_path->total_cost))
				insert_at = foreach_current_index(p1) + 1;
		}

		/*
		 * 如果找到支配 new_path 的旧路径，我们可以停止扫描 pathlist；我们不会
		 * 添加 new_path，并且假设 new_path 不能支配 pathlist 中的任何其他元素。
		 */
		if (!accept_new)
			break;
	}

	if (accept_new)
	{
		/* 接受新路径：将其插入 pathlist 中的适当位置 */
		parent_rel->pathlist =
			list_insert_nth(parent_rel->pathlist, insert_at, new_path);
	}
	else
	{
		/* 拒绝并回收新路径 */
		if (!IsA(new_path, IndexPath))
			pfree(new_path);
	}
}

/*
 * add_path_precheck
 * 	  检查拟议的新路径是否有可能被接受。我们假设已准确得知该路径的
 * 	  pathkey 和参数化，并且拥有其代价的下界。
 *
 * 注意我们不知道该路径的行数，因为在预检查前估算行数开销过高。这里我们
 * 假设具有超集参数化的路径将生成更少的行；如果这成立，则具有不同参数化
 * 的路径无法相互支配，因此我们可以直接忽略具有其他参数化的现有路径。
 * （在少数该经验法则失效的情况下，add_path 会去除较劣路径。）
 *
 * 调用此函数时，我们尚未实际构建 Path 结构体，因此所需信息必须分项传入。
 */
bool
add_path_precheck(RelOptInfo *parent_rel, int disabled_nodes,
				  Cost startup_cost, Cost total_cost,
				  List *pathkeys, Relids required_outer)
{
	List	   *new_path_pathkeys;
	bool		consider_startup;
	ListCell   *p1;

	/* 按 add_path 策略，假定参数化路径没有 pathkey */
	new_path_pathkeys = required_outer ? NIL : pathkeys;

	/* 决定新路径的启动代价是否值得关注 */
	consider_startup = required_outer ? parent_rel->consider_param_startup : parent_rel->consider_startup;

	foreach(p1, parent_rel->pathlist)
	{
		Path	   *old_path = (Path *) lfirst(p1);
		PathKeysComparison keyscmp;

		/*
		 * 由于 pathlist 按 disabled_nodes 然后按 total_cost 排序，一旦到达禁用
		 * 节点更多或禁用节点数相同但 total_cost 大于新路径的路径，就可以停止
		 * 查找。
		 */
		if (unlikely(old_path->disabled_nodes != disabled_nodes))
		{
			if (disabled_nodes < old_path->disabled_nodes)
				break;
		}
		else if (total_cost <= old_path->total_cost * STD_FUZZ_FACTOR)
			break;

		/*
		 * 我们正在寻找具有相同参数化（并假设行数相同）且在 pathkey 及两个代价
		 * 指标上都支配新路径的 old_path。如果找到，就可以拒绝新路径。
		 *
		 * 此处的代价比较应与 compare_path_costs_fuzzily 匹配。
		 */
		/* 仅当 consider_startup 为 true 时新路径才能在启动代价上胜出 */
		if (startup_cost > old_path->startup_cost * STD_FUZZ_FACTOR ||
			!consider_startup)
		{
			/* 新路径在代价上落败，因此检查 pathkey…… */
			List	   *old_path_pathkeys;

			old_path_pathkeys = old_path->param_info ? NIL : old_path->pathkeys;
			keyscmp = compare_pathkeys(new_path_pathkeys,
									   old_path_pathkeys);
			if (keyscmp == PATHKEYS_EQUAL ||
				keyscmp == PATHKEYS_BETTER2)
			{
				/* 新路径在 pathkey 上未胜出…… */
				if (bms_equal(required_outer, PATH_REQ_OUTER(old_path)))
				{
					/* 找到支配新路径的旧路径 */
					return false;
				}
			}
		}
	}

	return true;
}

/*
 * add_partial_path
 * 	  与 add_path 类似，我们的目标是考虑一条路径是否值得保留，但这里的
 * 	  考量略有不同。部分路径是指可以在任意数量的工作进程中并行执行的
 * 	  路径，使得每个工作进程生成该路径整体结果的一个子集。
 *
 * 	  与 add_path 一样，partial_pathlist 首先按禁用节点数从小到大排序，
 *    然后按总代价从低到高排序。多个地方依赖这一点，直接取首项作为最便宜
 *    的路径而不再搜索。
 *
 * 	  出于若干原因，我们不生成参数化部分路径。最重要的是，它们执行起来不
 * 	  安全，因为没有任何机制确保该计划参数化部分中的并行扫描在每个工作
 * 	  进程中同时以相同的值运行。幸运的是，这样做似乎也不太可能值得，因为
 * 	  让每个工作进程扫描整个外层关系和内层关系的一个子集通常是一个糟糕的
 * 	  计划。计划的内层（参数化）一侧无论如何都会很小。可能存在极少数情况
 * 	  下这会带来巨大收益——例如连接顺序约束将 1 行的关系放在最顶层连接的
 * 	  外侧，而参数化计划在内侧——但我们只能暂不处理此类情况，直到有人构建
 * 	  出能够应对它们的执行器基础设施。
 *
 * 	  由于我们不考虑参数化路径，也无需将行数作为质量衡量标准：每条路径
 * 	  都会生成相同的行数。然而，我们确实需要考虑启动代价：该部分路径可能
 * 	  用于 Limit 节点之下，因此快速启动计划可能是正确的选择。
 *
 * 	  与 add_path 一样，我们 pfree 被发现受另一条部分路径支配的路径；这
 * 	  要求尚无对这些路径的其他引用。因此，在完成一个关系的全部部分路径
 * 	  创建之前，不得为其创建 GatherPath。与 add_path 不同，我们不对
 * 	  IndexPath 做例外处理，因为部分索引路径不会被部分 BitmapHeapPath
 * 	  引用。
 */
void
add_partial_path(RelOptInfo *parent_rel, Path *new_path)
{
	bool		accept_new = true;	/* 除非找到更优的旧路径 */
	int			insert_at = 0;	/* 新项插入位置 */
	ListCell   *p1;

	/* 检查查询取消。 */
	CHECK_FOR_INTERRUPTS();

	/* 待添加的路径必须是并行安全的。 */
	Assert(new_path->parallel_safe);

	/* 关系也应该适合并行执行。 */
	Assert(parent_rel->consider_parallel);

	/*
	 * 与 add_path 一样，丢弃任何被新路径支配的路径，但如果某条现有路径支配了
	 * 新路径，则丢弃新路径。
	 */
	foreach(p1, parent_rel->partial_pathlist)
	{
		Path	   *old_path = (Path *) lfirst(p1);
		bool		remove_old = false; /* 除非新路径被证明更优 */
		PathKeysComparison keyscmp;

		/* 比较 pathkey。 */
		keyscmp = compare_pathkeys(new_path->pathkeys, old_path->pathkeys);

		/*
		 * 除非 pathkey 不兼容，否则检查是否有一条路径在启动代价和总代价上都支配
		 * 另一条。可能出现一条路径启动代价更低、而另一条总代价更低的情况。
		 */
		if (keyscmp != PATHKEYS_DIFFERENT)
		{
			PathCostComparison costcmp;

			/*
			 * 使用标准模糊容限执行模糊代价比较。
			 */
			costcmp = compare_path_costs_fuzzily(new_path, old_path,
												 STD_FUZZ_FACTOR);
			if (costcmp == COSTS_BETTER1)
			{
				if (keyscmp != PATHKEYS_BETTER2)
					remove_old = true;
			}
			else if (costcmp == COSTS_BETTER2)
			{
				if (keyscmp != PATHKEYS_BETTER1)
					accept_new = false;
			}
			else if (costcmp == COSTS_EQUAL)
			{
				if (keyscmp == PATHKEYS_BETTER1)
					remove_old = true;
				else if (keyscmp == PATHKEYS_BETTER2)
					accept_new = false;
				else if (compare_path_costs_fuzzily(new_path, old_path,
													1.0000000001) == COSTS_BETTER1)
					remove_old = true;
				else
					accept_new = false;
			}
		}

		/*
		 * 如果被 new 支配，则从 partial_pathlist 中移除当前元素。
		 */
		if (remove_old)
		{
			parent_rel->partial_pathlist =
				foreach_delete_current(parent_rel->partial_pathlist, p1);
			pfree(old_path);
		}
		else
		{
			/*
			 * 如果 new 拥有更多禁用节点，或节点数相同但总代价更大，则它属于该旧路径
			 * 之后
			 */
			if (new_path->disabled_nodes > old_path->disabled_nodes ||
				(new_path->disabled_nodes == old_path->disabled_nodes &&
				 new_path->total_cost >= old_path->total_cost))
				insert_at = foreach_current_index(p1) + 1;
		}

		/*
		 * 如果找到支配 new_path 的旧路径，我们可以停止扫描 partial_pathlist；我们
		 * 不会添加 new_path，并且假设 new_path 不能支配任何后续路径。
		 */
		if (!accept_new)
			break;
	}

	if (accept_new)
	{
		/* 接受新路径：将其插入到适当位置 */
		parent_rel->partial_pathlist =
			list_insert_nth(parent_rel->partial_pathlist, insert_at, new_path);
	}
	else
	{
		/* 拒绝并回收新路径 */
		pfree(new_path);
	}
}

/*
 * add_partial_path_precheck
 * 	  检查拟议的新部分路径是否有可能被接受。
 *
 * 与 add_path_precheck 不同，我们可以忽略参数化，因为这对部分路径没有影响
 * （参见 add_partial_path）。但我们确实需要确保如果已经存在支配它的完整
 * 路径，就不要再添加部分路径，因为那种情况下拟议的路径必然落败。
 */
bool
add_partial_path_precheck(RelOptInfo *parent_rel, int disabled_nodes,
						  Cost startup_cost, Cost total_cost, List *pathkeys)
{
	bool		consider_startup = parent_rel->consider_startup;
	ListCell   *p1;

	/*
	 * 我们的目标有两个。首先，我们希望确定该路径是否明显劣于某条现有部分
	 * 路径。如果是，就立即拒绝它。其次，我们希望确定该路径是否明显优于某条
	 * 现有部分路径——至少在忽略最终代价计算的情况下。如果是，我们绝对希望
	 * 考虑它。
	 *
	 * 与 add_path() 不同，我们从不尝试提前退出此循环。这是因为我们预期
	 * partial_pathlist 非常短，并且在此阶段得到明确答案可以避免调用
	 * add_path_precheck。
	 */
	foreach(p1, parent_rel->partial_pathlist)
	{
		Path	   *old_path = (Path *) lfirst(p1);
		PathCostComparison costcmp;
		PathKeysComparison keyscmp;

		/*
		 * 首先比较代价和禁用节点数。此逻辑应与 compare_path_costs_fuzzily 相同，
		 * 只不过其中一条路径尚未创建，且模糊因子始终为 STD_FUZZ_FACTOR。
		 */
		if (unlikely(old_path->disabled_nodes != disabled_nodes))
		{
			if (disabled_nodes < old_path->disabled_nodes)
				costcmp = COSTS_BETTER1;
			else
				costcmp = COSTS_BETTER2;
		}
		else if (total_cost > old_path->total_cost * STD_FUZZ_FACTOR)
		{
			if (consider_startup &&
				old_path->startup_cost > startup_cost * STD_FUZZ_FACTOR)
				costcmp = COSTS_DIFFERENT;
			else
				costcmp = COSTS_BETTER2;
		}
		else if (old_path->total_cost > total_cost * STD_FUZZ_FACTOR)
		{
			if (consider_startup &&
				startup_cost > old_path->startup_cost * STD_FUZZ_FACTOR)
				costcmp = COSTS_DIFFERENT;
			else
				costcmp = COSTS_BETTER1;
		}
		else if (startup_cost > old_path->startup_cost * STD_FUZZ_FACTOR)
			costcmp = COSTS_BETTER2;
		else if (old_path->startup_cost > startup_cost * STD_FUZZ_FACTOR)
			costcmp = COSTS_BETTER1;
		else
			costcmp = COSTS_EQUAL;

		/*
		 * 如果一条路径在启动代价上胜出而另一条在总代价上胜出，我们无法确定哪条
		 * 更优。
		 */
		if (costcmp == COSTS_DIFFERENT)
			continue;

		/*
		 * 如果两条路径具有不同的 pathkey，我们无法确定哪条更优。
		 */
		keyscmp = compare_pathkeys(pathkeys, old_path->pathkeys);
		if (keyscmp == PATHKEYS_DIFFERENT)
			continue;

		/*
		 * 如果现有路径更便宜且 pathkey 相同或更差，则新路径不值得关注。
		 */
		if (costcmp == COSTS_BETTER2 && keyscmp != PATHKEYS_BETTER1)
			return false;

		/*
		 * 如果新路径更便宜且 pathkey 相同或更优，则它绝对值得关注。
		 */
		if (costcmp == COSTS_BETTER1 && keyscmp != PATHKEYS_BETTER2)
			return true;
	}

	/*
	 * 此路径既不明显劣于现有部分路径，也不明显足够优秀以替代其中一条。将其
	 * 与非并行计划进行比较。如果甚至在尚未计入 Gather 节点代价之前就已经落败，
	 * 我们就绝对应该拒绝它。
	 */
	if (!add_path_precheck(parent_rel, disabled_nodes, startup_cost,
						   total_cost, pathkeys, NULL))
		return false;

	return true;
}


/*****************************************************************************
 * 		路径节点创建例程
 *****************************************************************************/

/*
 * create_seqscan_path
 * 	  创建与顺序扫描对应的路径并返回该路径节点。
 */
Path *
create_seqscan_path(PlannerInfo *root, RelOptInfo *rel,
					Relids required_outer, int parallel_workers)
{
	Path	   *pathnode = makeNode(Path);

	pathnode->pathtype = T_SeqScan;
	pathnode->parent = rel;
	pathnode->pathtarget = rel->reltarget;
	pathnode->param_info = get_baserel_parampathinfo(root, rel,
													 required_outer);
	pathnode->parallel_aware = (parallel_workers > 0);
	pathnode->parallel_safe = rel->consider_parallel;
	pathnode->parallel_workers = parallel_workers;
	pathnode->pathkeys = NIL;	/* seqscan 的结果无序 */

	cost_seqscan(pathnode, root, rel, pathnode->param_info);

	return pathnode;
}

/*
 * create_samplescan_path
 * 	  为采样表扫描创建路径节点。
 */
Path *
create_samplescan_path(PlannerInfo *root, RelOptInfo *rel, Relids required_outer)
{
	Path	   *pathnode = makeNode(Path);

	pathnode->pathtype = T_SampleScan;
	pathnode->parent = rel;
	pathnode->pathtarget = rel->reltarget;
	pathnode->param_info = get_baserel_parampathinfo(root, rel,
													 required_outer);
	pathnode->parallel_aware = false;
	pathnode->parallel_safe = rel->consider_parallel;
	pathnode->parallel_workers = 0;
	pathnode->pathkeys = NIL;	/* samplescan 的结果无序 */

	cost_samplescan(pathnode, root, rel, pathnode->param_info);

	return pathnode;
}

/*
 * create_index_path
 * 	  为索引扫描创建路径节点。
 *
 * "index" 是可用索引。
 * "indexclauses" 是 IndexClause 节点列表，表示要在扫描中作为过滤条件强制
 * 			执行的子句。
 * "indexorderbys" 是裸表达式（无 RestrictInfo）列表，用作扫描中的索引排序
 * 			操作符。
 * "indexorderbycols" 是可配合排序操作符使用的索引列号（从零开始）的整数
 * 			列表。
 * "pathkeys" 描述路径的排序顺序。
 * "indexscandir" 是 ForwardScanDirection 或 BackwardScanDirection。
 * "indexonly" 在需要仅索引扫描时为 true。
 * "required_outer" 是参数化路径的外层 relid 集合。
 * "loop_count" 是索引扫描的重复次数，用于计入缓存行为的估算。
 * "partial_path" 在构建并行索引扫描路径时为 true。
 *
 * 返回新的路径节点。
 */
IndexPath *
create_index_path(PlannerInfo *root,
				  IndexOptInfo *index,
				  List *indexclauses,
				  List *indexorderbys,
				  List *indexorderbycols,
				  List *pathkeys,
				  ScanDirection indexscandir,
				  bool indexonly,
				  Relids required_outer,
				  double loop_count,
				  bool partial_path)
{
	IndexPath  *pathnode = makeNode(IndexPath);
	RelOptInfo *rel = index->rel;

	pathnode->path.pathtype = indexonly ? T_IndexOnlyScan : T_IndexScan;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;
	pathnode->path.param_info = get_baserel_parampathinfo(root, rel,
														  required_outer);
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = 0;
	pathnode->path.pathkeys = pathkeys;

	pathnode->indexinfo = index;
	pathnode->indexclauses = indexclauses;
	pathnode->indexorderbys = indexorderbys;
	pathnode->indexorderbycols = indexorderbycols;
	pathnode->indexscandir = indexscandir;

	cost_index(pathnode, root, loop_count, partial_path);

	/*
	 * 如果此关系通常不允许使用索引扫描，cost_index 会将 disabled_nodes 设为 1，
	 * 但它没有 IndexOptInfo 来知晓此特定索引是否已被禁用。
	 */
	if (index->disabled)
		pathnode->path.disabled_nodes = 1;

	return pathnode;
}

/*
 * create_bitmap_heap_path
 * 	  为位图扫描创建路径节点。
 *
 * "bitmapqual" 是由 IndexPath、BitmapAndPath 和 BitmapOrPath 节点组成的树。
 * "required_outer" 是参数化路径的外层 relid 集合。
 * "loop_count" 是索引扫描的重复次数，用于计入缓存行为的估算。
 *
 * loop_count 应与创建组成 IndexPath 时使用的值匹配。
 */
BitmapHeapPath *
create_bitmap_heap_path(PlannerInfo *root,
						RelOptInfo *rel,
						Path *bitmapqual,
						Relids required_outer,
						double loop_count,
						int parallel_degree)
{
	BitmapHeapPath *pathnode = makeNode(BitmapHeapPath);

	pathnode->path.pathtype = T_BitmapHeapScan;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;
	pathnode->path.param_info = get_baserel_parampathinfo(root, rel,
														  required_outer);
	pathnode->path.parallel_aware = (parallel_degree > 0);
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = parallel_degree;
	pathnode->path.pathkeys = NIL;	/* 始终无序 */

	pathnode->bitmapqual = bitmapqual;

	cost_bitmap_heap_scan(&pathnode->path, root, rel,
						  pathnode->path.param_info,
						  bitmapqual, loop_count);

	return pathnode;
}

/*
 * create_bitmap_and_path
 * 	  创建表示 BitmapAnd 的路径节点。
 */
BitmapAndPath *
create_bitmap_and_path(PlannerInfo *root,
					   RelOptInfo *rel,
					   List *bitmapquals)
{
	BitmapAndPath *pathnode = makeNode(BitmapAndPath);
	Relids		required_outer = NULL;
	ListCell   *lc;

	pathnode->path.pathtype = T_BitmapAnd;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;

	/*
	 * 将所需的 outer rel 确定为子路径所依赖关系的并集。（或者我们也可以要求
	 * 调用方传入此值，但在这里计算更方便且可靠。）
	 */
	foreach(lc, bitmapquals)
	{
		Path	   *bitmapqual = (Path *) lfirst(lc);

		required_outer = bms_add_members(required_outer,
										 PATH_REQ_OUTER(bitmapqual));
	}
	pathnode->path.param_info = get_baserel_parampathinfo(root, rel,
														  required_outer);

	/*
	 * 目前，BitmapHeapPath、BitmapAndPath 或 BitmapOrPath 是并行安全的当且仅当
	 * rel->consider_parallel 已设置。因此，我们可以仅根据关系级标志设置此路径
	 * 的标志，而无需实际遍历子节点列表。
	 */
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = 0;

	pathnode->path.pathkeys = NIL;	/* 始终无序 */

	pathnode->bitmapquals = bitmapquals;

	/* 此处会设置 bitmapselectivity 以及常规代价字段： */
	cost_bitmap_and_node(pathnode, root);

	return pathnode;
}

/*
 * create_bitmap_or_path
 * 	  创建表示 BitmapOr 的路径节点。
 */
BitmapOrPath *
create_bitmap_or_path(PlannerInfo *root,
					  RelOptInfo *rel,
					  List *bitmapquals)
{
	BitmapOrPath *pathnode = makeNode(BitmapOrPath);
	Relids		required_outer = NULL;
	ListCell   *lc;

	pathnode->path.pathtype = T_BitmapOr;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;

	/*
	 * 将所需的 outer rel 确定为子路径所依赖关系的并集。（或者我们也可以要求
	 * 调用方传入此值，但在这里计算更方便且可靠。）
	 */
	foreach(lc, bitmapquals)
	{
		Path	   *bitmapqual = (Path *) lfirst(lc);

		required_outer = bms_add_members(required_outer,
										 PATH_REQ_OUTER(bitmapqual));
	}
	pathnode->path.param_info = get_baserel_parampathinfo(root, rel,
														  required_outer);

	/*
	 * 目前，BitmapHeapPath、BitmapAndPath 或 BitmapOrPath 是并行安全的当且仅当
	 * rel->consider_parallel 已设置。因此，我们可以仅根据关系级标志设置此路径
	 * 的标志，而无需实际遍历子节点列表。
	 */
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = 0;

	pathnode->path.pathkeys = NIL;	/* 始终无序 */

	pathnode->bitmapquals = bitmapquals;

	/* 此处会设置 bitmapselectivity 以及常规代价字段： */
	cost_bitmap_or_node(pathnode, root);

	return pathnode;
}

/*
 * create_tidscan_path
 * 	  创建与按 TID 扫描对应的路径并返回该路径节点。
 */
TidPath *
create_tidscan_path(PlannerInfo *root, RelOptInfo *rel, List *tidquals,
					Relids required_outer)
{
	TidPath    *pathnode = makeNode(TidPath);

	pathnode->path.pathtype = T_TidScan;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;
	pathnode->path.param_info = get_baserel_parampathinfo(root, rel,
														  required_outer);
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = 0;
	pathnode->path.pathkeys = NIL;	/* 始终无序 */

	pathnode->tidquals = tidquals;

	cost_tidscan(&pathnode->path, root, rel, tidquals,
				 pathnode->path.param_info);

	return pathnode;
}

/*
 * create_tidrangescan_path
 * 	  创建与按 TID 范围扫描对应的路径并返回该路径节点。
 */
TidRangePath *
create_tidrangescan_path(PlannerInfo *root, RelOptInfo *rel,
						 List *tidrangequals, Relids required_outer,
						 int parallel_workers)
{
	TidRangePath *pathnode = makeNode(TidRangePath);

	pathnode->path.pathtype = T_TidRangeScan;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;
	pathnode->path.param_info = get_baserel_parampathinfo(root, rel,
														  required_outer);
	pathnode->path.parallel_aware = (parallel_workers > 0);
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = parallel_workers;
	pathnode->path.pathkeys = NIL;	/* 始终无序 */

	pathnode->tidrangequals = tidrangequals;

	cost_tidrangescan(&pathnode->path, root, rel, tidrangequals,
					  pathnode->path.param_info);

	return pathnode;
}

/*
 * create_append_path
 * 	  创建与 Append 计划对应的路径并返回该路径节点。
 *
 * 注意我们必须处理 subpaths = NIL 的情况，它代表哑（dummy）访问路径。
 * 另外，有些调用方会传入 root = NULL。
 *
 * 当 "rows" 传入非负数时，将用于覆盖返回路径的行数估算值。否则，通过累加
 * "subpaths" 列表中的行数估算值来计算行数估算值。
 */
AppendPath *
create_append_path(PlannerInfo *root,
				   RelOptInfo *rel,
				   AppendPathInput input,
				   List *pathkeys, Relids required_outer,
				   int parallel_workers, bool parallel_aware,
				   double rows)
{
	AppendPath *pathnode = makeNode(AppendPath);
	ListCell   *l;

	Assert(!parallel_aware || parallel_workers > 0);

	pathnode->child_append_relid_sets = input.child_append_relid_sets;
	pathnode->path.pathtype = T_Append;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;

	/*
	 * 如果这用于基表关系（而非连接或非叶子分区），我们倾向于应用
	 * get_baserel_parampathinfo 来为路径构造完整的 ParamPathInfo。这支持在该
	 * 路径之上构建 Memoize 路径，而且如果这是分区表，该信息可能对运行时剪枝
	 * 有用（参见 make_partition_pruneinfo()）。
	 *
	 * 然而，如果没有 "root"，那么该方案无法工作，我们会回退到更简单的
	 * get_appendrel_parampathinfo。对于哑路径也没必要执行更昂贵的操作。
	 */
	if (rel->reloptkind == RELOPT_BASEREL && root && input.subpaths != NIL)
		pathnode->path.param_info = get_baserel_parampathinfo(root,
															  rel,
															  required_outer);
	else
		pathnode->path.param_info = get_appendrel_parampathinfo(rel,
																required_outer);

	pathnode->path.parallel_aware = parallel_aware;
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = parallel_workers;
	pathnode->path.pathkeys = pathkeys;

	/*
	 * 对于并行追加，非部分路径按总代价降序排序。这样，完成所有非部分路径的总
	 * 时间可以最小化。此外，部分路径按启动代价降序排序。可能存在某些路径需要
	 * 由单个工作进程执行启动工作。这种情况下，工作进程最好先选择代价更高的
	 * 路径，而领导进程应选择启动代价最低的计划。
	 */
	if (pathnode->path.parallel_aware)
	{
		/*
		 * 当 Append 具有 pathkey 时，我们不得改动 subpaths 的顺序。它们的排列
		 * 顺序对于保持 pathkey 有效至关重要。
		 */
		Assert(pathkeys == NIL);

		list_sort(input.subpaths, append_total_cost_compare);
		list_sort(input.partial_subpaths, append_startup_cost_compare);
	}
	pathnode->first_partial_path = list_length(input.subpaths);
	pathnode->subpaths = list_concat(input.subpaths, input.partial_subpaths);

	/*
	 * 如果已知且该路径用于唯一的基表关系，则应用查询级 LIMIT。（在如此底层
	 * 处理这一点有些权宜。）
	 */
	if (root != NULL && bms_equal(rel->relids, root->all_query_rels))
		pathnode->limit_tuples = root->limit_tuples;
	else
		pathnode->limit_tuples = -1.0;

	foreach(l, pathnode->subpaths)
	{
		Path	   *subpath = (Path *) lfirst(l);

		pathnode->path.parallel_safe = pathnode->path.parallel_safe &&
			subpath->parallel_safe;

		/* 所有子路径必须具有相同的参数化 */
		Assert(bms_equal(PATH_REQ_OUTER(subpath), required_outer));
	}

	Assert(!parallel_aware || pathnode->path.parallel_safe);

	/*
	 * 如果恰好只有一条子路径，那么 Append 的输出必然与子节点的排序相同，因此
	 * 我们可以继承子节点的 pathkey（如有），覆盖调用方可能传入的任何值。
	 * 此外，如果子节点的并行感知属性与 Append 一致，那么该 Append 是空操作，
	 * 稍后（在 setrefs.c 中）将被丢弃。那时我们也可以继承子节点的大小、代价
	 * 和禁用节点数，相当于给 Append 计零代价。否则，我们必须执行常规的
	 * costsize 计算。
	 */
	if (list_length(pathnode->subpaths) == 1)
	{
		Path	   *child = (Path *) linitial(pathnode->subpaths);

		if (child->parallel_aware == parallel_aware)
		{
			pathnode->path.rows = child->rows;
			pathnode->path.disabled_nodes = child->disabled_nodes;
			pathnode->path.startup_cost = child->startup_cost;
			pathnode->path.total_cost = child->total_cost;
		}
		else
			cost_append(pathnode, root);
		/* 必须最后执行此操作，否则 cost_append 会报错 */
		pathnode->path.pathkeys = child->pathkeys;
	}
	else
		cost_append(pathnode, root);

	/* 如果调用方提供了行数估算值，则覆盖计算出的值。 */
	if (rows >= 0)
		pathnode->path.rows = rows;

	return pathnode;
}

/*
 * append_total_cost_compare
 * 	  用于按 total_cost 降序排序 append 子路径的 list_sort 比较函数
 *
 * 对于相同的总代价，我们回退到比较启动代价；如果启动代价也相同，则对路径
 * 的 relid 使用 bms_compare 来打破平局。（这是为了避免从 list_sort 得到
 * 不可预测的结果。）
 */
static int
append_total_cost_compare(const ListCell *a, const ListCell *b)
{
	Path	   *path1 = (Path *) lfirst(a);
	Path	   *path2 = (Path *) lfirst(b);
	int			cmp;

	cmp = compare_path_costs(path1, path2, TOTAL_COST);
	if (cmp != 0)
		return -cmp;
	return bms_compare(path1->parent->relids, path2->parent->relids);
}

/*
 * append_startup_cost_compare
 * 	  用于按 startup_cost 降序排序 append 子路径的 list_sort 比较函数
 *
 * 对于相同的启动代价，我们回退到比较总代价；如果总代价也相同，则对路径
 * 的 relid 使用 bms_compare 来打破平局。（这是为了避免从 list_sort 得到
 * 不可预测的结果。）
 */
static int
append_startup_cost_compare(const ListCell *a, const ListCell *b)
{
	Path	   *path1 = (Path *) lfirst(a);
	Path	   *path2 = (Path *) lfirst(b);
	int			cmp;

	cmp = compare_path_costs(path1, path2, STARTUP_COST);
	if (cmp != 0)
		return -cmp;
	return bms_compare(path1->parent->relids, path2->parent->relids);
}

/*
 * create_merge_append_path
 * 	  创建与 MergeAppend 计划对应的路径并返回该路径节点。
 */
MergeAppendPath *
create_merge_append_path(PlannerInfo *root,
						 RelOptInfo *rel,
						 List *subpaths,
						 List *child_append_relid_sets,
						 List *pathkeys,
						 Relids required_outer)
{
	MergeAppendPath *pathnode = makeNode(MergeAppendPath);
	int			input_disabled_nodes;
	Cost		input_startup_cost;
	Cost		input_total_cost;
	ListCell   *l;

	/*
	 * 我们目前不支持参数化的 MergeAppend 路径，正如
	 * generate_orderedappend_paths 的注释所解释的那样。
	 */
	Assert(bms_is_empty(rel->lateral_relids) && bms_is_empty(required_outer));

	pathnode->child_append_relid_sets = child_append_relid_sets;
	pathnode->path.pathtype = T_MergeAppend;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = 0;
	pathnode->path.pathkeys = pathkeys;
	pathnode->subpaths = subpaths;

	/*
	 * 如果已知且该路径用于唯一的基表关系，则应用查询级 LIMIT。（在如此底层
	 * 处理这一点有些权宜。）
	 */
	if (bms_equal(rel->relids, root->all_query_rels))
		pathnode->limit_tuples = root->limit_tuples;
	else
		pathnode->limit_tuples = -1.0;

	/*
	 * 累加输入路径的大小和代价。
	 */
	pathnode->path.rows = 0;
	input_disabled_nodes = 0;
	input_startup_cost = 0;
	input_total_cost = 0;
	foreach(l, subpaths)
	{
		Path	   *subpath = (Path *) lfirst(l);
		int			presorted_keys;
		Path		sort_path;	/* cost_sort/cost_incremental_sort 结果的哑变量 */

		/* 所有子路径都应是非参数化的 */
		Assert(bms_is_empty(PATH_REQ_OUTER(subpath)));

		pathnode->path.rows += subpath->rows;
		pathnode->path.parallel_safe = pathnode->path.parallel_safe &&
			subpath->parallel_safe;

		if (!pathkeys_count_contained_in(pathkeys, subpath->pathkeys,
										 &presorted_keys))
		{
			/*
			 * 我们需要插入一个 Sort 节点，因此计入其代价。如果启用了增量排序且存在
			 * 预排序键，我们选择使用增量排序；否则使用完全排序。
			 *
			 * 我们可以使用父节点的 LIMIT（如有），因为我们肯定不会从任何子节点拉取
			 * 超过该数量的元组。
			 */
			if (enable_incremental_sort && presorted_keys > 0)
			{
				cost_incremental_sort(&sort_path,
									  root,
									  pathkeys,
									  presorted_keys,
									  subpath->disabled_nodes,
									  subpath->startup_cost,
									  subpath->total_cost,
									  subpath->rows,
									  subpath->pathtarget->width,
									  0.0,
									  work_mem,
									  pathnode->limit_tuples);
			}
			else
			{
				cost_sort(&sort_path,
						  root,
						  pathkeys,
						  subpath->disabled_nodes,
						  subpath->total_cost,
						  subpath->rows,
						  subpath->pathtarget->width,
						  0.0,
						  work_mem,
						  pathnode->limit_tuples);
			}

			subpath = &sort_path;
		}

		input_disabled_nodes += subpath->disabled_nodes;
		input_startup_cost += subpath->startup_cost;
		input_total_cost += subpath->total_cost;
	}

	/*
	 * 现在我们可以计算 MergeAppend 的总代价。如果恰好只有一条子路径，且其
	 * 并行感知属性与 MergeAppend 一致，那么该 MergeAppend 是空操作，稍后
	 * （在 setrefs.c 中）将被丢弃；否则我们执行常规代价计算。
	 */
	if (list_length(subpaths) == 1 &&
		((Path *) linitial(subpaths))->parallel_aware ==
		pathnode->path.parallel_aware)
	{
		pathnode->path.disabled_nodes = input_disabled_nodes;
		pathnode->path.startup_cost = input_startup_cost;
		pathnode->path.total_cost = input_total_cost;
	}
	else
		cost_merge_append(&pathnode->path, root,
						  pathkeys, list_length(subpaths),
						  input_disabled_nodes,
						  input_startup_cost, input_total_cost,
						  pathnode->path.rows);

	return pathnode;
}

/*
 * create_group_result_path
 * 	  创建表示仅含 Result 而无其他节点的计划的路径。
 *
 * 这仅用于退化的分组情况，其中我们知道需要生成一行结果，可能会经过
 * HAVING 过滤条件（qual）过滤。
 */
GroupResultPath *
create_group_result_path(PlannerInfo *root, RelOptInfo *rel,
						 PathTarget *target, List *havingqual)
{
	GroupResultPath *pathnode = makeNode(GroupResultPath);

	pathnode->path.pathtype = T_Result;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target;
	pathnode->path.param_info = NULL;	/* 没有其他关系…… */
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = 0;
	pathnode->path.pathkeys = NIL;
	pathnode->quals = havingqual;

	/*
	 * 我们不太能使用 cost_resultscan()，因为要计入的过滤条件不是该关系的
	 * baserestrict qual。不如直接在这里简单处理。
	 */
	pathnode->path.rows = 1;
	pathnode->path.startup_cost = target->cost.startup;
	pathnode->path.total_cost = target->cost.startup +
		cpu_tuple_cost + target->cost.per_tuple;

	/*
	 * 添加过滤条件的代价（如有）——但我们忽略其选择率，因为无论过滤条件是什么，
	 * 我们的行数估算值都应为 1。
	 */
	if (havingqual)
	{
		QualCost	qual_cost;

		cost_qual_eval(&qual_cost, havingqual, root);
		/* havingqual 在启动时求值一次 */
		pathnode->path.startup_cost += qual_cost.startup + qual_cost.per_tuple;
		pathnode->path.total_cost += qual_cost.startup + qual_cost.per_tuple;
	}

	return pathnode;
}

/*
 * create_material_path
 * 	  创建与 Material 计划对应的路径并返回该路径节点。
 */
MaterialPath *
create_material_path(RelOptInfo *rel, Path *subpath, bool enabled)
{
	MaterialPath *pathnode = makeNode(MaterialPath);

	Assert(subpath->parent == rel);

	pathnode->path.pathtype = T_Material;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;
	pathnode->path.param_info = subpath->param_info;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;
	pathnode->path.pathkeys = subpath->pathkeys;

	pathnode->subpath = subpath;

	cost_material(&pathnode->path,
				  enabled,
				  subpath->disabled_nodes,
				  subpath->startup_cost,
				  subpath->total_cost,
				  subpath->rows,
				  subpath->pathtarget->width);

	return pathnode;
}

/*
 * create_memoize_path
 * 	  创建与 Memoize 计划对应的路径并返回该路径节点。
 */
MemoizePath *
create_memoize_path(PlannerInfo *root, RelOptInfo *rel, Path *subpath,
					List *param_exprs, List *hash_operators,
					bool singlerow, bool binary_mode, Cardinality est_calls)
{
	MemoizePath *pathnode = makeNode(MemoizePath);

	Assert(subpath->parent == rel);

	pathnode->path.pathtype = T_Memoize;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;
	pathnode->path.param_info = subpath->param_info;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;
	pathnode->path.pathkeys = subpath->pathkeys;

	pathnode->subpath = subpath;
	pathnode->hash_operators = hash_operators;
	pathnode->param_exprs = param_exprs;
	pathnode->singlerow = singlerow;
	pathnode->binary_mode = binary_mode;

	/*
	 * 目前我们将 est_entries 设为 0。cost_memoize_rescan() 完成了确定可能存在
	 * 多少缓存项的全部繁重工作，因此似乎最好留给该函数填充此字段。如果保留为
	 * 0，执行器会猜测一个合适的值。
	 */
	pathnode->est_entries = 0;

	pathnode->est_calls = clamp_row_est(est_calls);

	/* 这些也将在稍后的 cost_memoize_rescan() 中设置 */
	pathnode->est_unique_keys = 0.0;
	pathnode->est_hit_ratio = 0.0;

	/*
	 * 当记忆化被禁用时，不应要求我们生成此路径类型，因此将禁用节点数设为与
	 * 子路径的计数相同。
	 *
	 * 如果也能断言记忆化已启用就好了，但 enable_memoize 的值并不起决定作用：
	 * 我们需要检查的是 JoinPathExtraData 的 pgs_mask 是否包含
	 * PGS_NESTLOOP_MEMOIZE。
	 */
	pathnode->path.disabled_nodes = subpath->disabled_nodes;

	/*
	 * 为缓存第一个条目增加少量额外开销。重新扫描的所有更复杂计算都在
	 * cost_memoize_rescan() 中执行。
	 */
	pathnode->path.startup_cost = subpath->startup_cost + cpu_tuple_cost;
	pathnode->path.total_cost = subpath->total_cost + cpu_tuple_cost;
	pathnode->path.rows = subpath->rows;

	return pathnode;
}

/*
 * create_gather_merge_path
 *
 * 	  创建与归并汇总扫描对应的路径并返回该路径节点。
 */
GatherMergePath *
create_gather_merge_path(PlannerInfo *root, RelOptInfo *rel, Path *subpath,
						 PathTarget *target, List *pathkeys,
						 Relids required_outer, double *rows)
{
	GatherMergePath *pathnode = makeNode(GatherMergePath);
	int			input_disabled_nodes = 0;
	Cost		input_startup_cost = 0;
	Cost		input_total_cost = 0;

	Assert(subpath->parallel_safe);
	Assert(pathkeys);

	/*
	 * 子路径应通过添加显式排序节点或使用预排序输入，保证自身具有足够的顺序。
	 * 我们不能在 createplan.c 中根据额外的 pathkey 为子路径添加显式 Sort
	 * 节点，因为无法保证该排序是安全的。例如，表达式可能是易变的（volatile）
	 * 或以其他方式并行不安全。
	 */
	if (!pathkeys_contained_in(pathkeys, subpath->pathkeys))
		elog(ERROR, "gather merge input not sufficiently sorted");

	pathnode->path.pathtype = T_GatherMerge;
	pathnode->path.parent = rel;
	pathnode->path.param_info = get_baserel_parampathinfo(root, rel,
														  required_outer);
	pathnode->path.parallel_aware = false;

	pathnode->subpath = subpath;
	pathnode->num_workers = subpath->parallel_workers;
	pathnode->path.pathkeys = pathkeys;
	pathnode->path.pathtarget = target ? target : rel->reltarget;

	input_disabled_nodes += subpath->disabled_nodes;
	input_startup_cost += subpath->startup_cost;
	input_total_cost += subpath->total_cost;

	cost_gather_merge(pathnode, root, rel, pathnode->path.param_info,
					  input_disabled_nodes, input_startup_cost,
					  input_total_cost, rows);

	return pathnode;
}

/*
 * create_gather_path
 * 	  创建与汇总扫描对应的路径并返回该路径节点。
 *
 * "rows" 可选地用于覆盖来自其他来源的行数估算值。
 */
GatherPath *
create_gather_path(PlannerInfo *root, RelOptInfo *rel, Path *subpath,
				   PathTarget *target, Relids required_outer, double *rows)
{
	GatherPath *pathnode = makeNode(GatherPath);

	Assert(subpath->parallel_safe);

	pathnode->path.pathtype = T_Gather;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target;
	pathnode->path.param_info = get_baserel_parampathinfo(root, rel,
														  required_outer);
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = false;
	pathnode->path.parallel_workers = 0;
	pathnode->path.pathkeys = NIL;	/* Gather 的结果无序 */

	pathnode->subpath = subpath;
	pathnode->num_workers = subpath->parallel_workers;
	pathnode->single_copy = false;

	if (pathnode->num_workers == 0)
	{
		pathnode->path.pathkeys = subpath->pathkeys;
		pathnode->num_workers = 1;
		pathnode->single_copy = true;
	}

	cost_gather(pathnode, root, rel, pathnode->path.param_info, rows);

	return pathnode;
}

/*
 * create_subqueryscan_path
 * 	  创建与子查询扫描对应的路径并返回该路径节点。
 *
 * 如果调用方认为 rel->reltarget 是平凡的（即只是按顺序获取子查询的所有
 * 输出列），则必须传入 trivial_pathtarget = true。虽然我们也可以在此处
 * 判断这一点，但调用方通常可以更高效地完成（或者至少在多次调用间摊销
 * 开销）。
 */
SubqueryScanPath *
create_subqueryscan_path(PlannerInfo *root, RelOptInfo *rel, Path *subpath,
						 bool trivial_pathtarget,
						 List *pathkeys, Relids required_outer)
{
	SubqueryScanPath *pathnode = makeNode(SubqueryScanPath);

	pathnode->path.pathtype = T_SubqueryScan;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;
	pathnode->path.param_info = get_baserel_parampathinfo(root, rel,
														  required_outer);
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;
	pathnode->path.pathkeys = pathkeys;
	pathnode->subpath = subpath;

	cost_subqueryscan(pathnode, root, rel, pathnode->path.param_info,
					  trivial_pathtarget);

	return pathnode;
}

/*
 * create_functionscan_path
 * 	  创建与函数顺序扫描对应的路径并返回该路径节点。
 */
Path *
create_functionscan_path(PlannerInfo *root, RelOptInfo *rel,
						 List *pathkeys, Relids required_outer)
{
	Path	   *pathnode = makeNode(Path);

	pathnode->pathtype = T_FunctionScan;
	pathnode->parent = rel;
	pathnode->pathtarget = rel->reltarget;
	pathnode->param_info = get_baserel_parampathinfo(root, rel,
													 required_outer);
	pathnode->parallel_aware = false;
	pathnode->parallel_safe = rel->consider_parallel;
	pathnode->parallel_workers = 0;
	pathnode->pathkeys = pathkeys;

	cost_functionscan(pathnode, root, rel, pathnode->param_info);

	return pathnode;
}

/*
 * create_tablefuncscan_path
 * 	  创建与表函数顺序扫描对应的路径并返回该路径节点。
 */
Path *
create_tablefuncscan_path(PlannerInfo *root, RelOptInfo *rel,
						  Relids required_outer)
{
	Path	   *pathnode = makeNode(Path);

	pathnode->pathtype = T_TableFuncScan;
	pathnode->parent = rel;
	pathnode->pathtarget = rel->reltarget;
	pathnode->param_info = get_baserel_parampathinfo(root, rel,
													 required_outer);
	pathnode->parallel_aware = false;
	pathnode->parallel_safe = rel->consider_parallel;
	pathnode->parallel_workers = 0;
	pathnode->pathkeys = NIL;	/* 结果始终无序 */

	cost_tablefuncscan(pathnode, root, rel, pathnode->param_info);

	return pathnode;
}

/*
 * create_valuesscan_path
 * 	  创建与 VALUES 列表扫描对应的路径并返回该路径节点。
 */
Path *
create_valuesscan_path(PlannerInfo *root, RelOptInfo *rel,
					   Relids required_outer)
{
	Path	   *pathnode = makeNode(Path);

	pathnode->pathtype = T_ValuesScan;
	pathnode->parent = rel;
	pathnode->pathtarget = rel->reltarget;
	pathnode->param_info = get_baserel_parampathinfo(root, rel,
													 required_outer);
	pathnode->parallel_aware = false;
	pathnode->parallel_safe = rel->consider_parallel;
	pathnode->parallel_workers = 0;
	pathnode->pathkeys = NIL;	/* 结果始终无序 */

	cost_valuesscan(pathnode, root, rel, pathnode->param_info);

	return pathnode;
}

/*
 * create_ctescan_path
 * 	  创建与非自引用 CTE 扫描对应的路径并返回该路径节点。
 */
Path *
create_ctescan_path(PlannerInfo *root, RelOptInfo *rel,
					List *pathkeys, Relids required_outer)
{
	Path	   *pathnode = makeNode(Path);

	pathnode->pathtype = T_CteScan;
	pathnode->parent = rel;
	pathnode->pathtarget = rel->reltarget;
	pathnode->param_info = get_baserel_parampathinfo(root, rel,
													 required_outer);
	pathnode->parallel_aware = false;
	pathnode->parallel_safe = rel->consider_parallel;
	pathnode->parallel_workers = 0;
	pathnode->pathkeys = pathkeys;

	cost_ctescan(pathnode, root, rel, pathnode->param_info);

	return pathnode;
}

/*
 * create_namedtuplestorescan_path
 * 	  创建与命名元组存储扫描对应的路径并返回该路径节点。
 */
Path *
create_namedtuplestorescan_path(PlannerInfo *root, RelOptInfo *rel,
								Relids required_outer)
{
	Path	   *pathnode = makeNode(Path);

	pathnode->pathtype = T_NamedTuplestoreScan;
	pathnode->parent = rel;
	pathnode->pathtarget = rel->reltarget;
	pathnode->param_info = get_baserel_parampathinfo(root, rel,
													 required_outer);
	pathnode->parallel_aware = false;
	pathnode->parallel_safe = rel->consider_parallel;
	pathnode->parallel_workers = 0;
	pathnode->pathkeys = NIL;	/* 结果始终无序 */

	cost_namedtuplestorescan(pathnode, root, rel, pathnode->param_info);

	return pathnode;
}

/*
 * create_resultscan_path
 * 	  创建与 RTE_RESULT 关系扫描对应的路径并返回该路径节点。
 */
Path *
create_resultscan_path(PlannerInfo *root, RelOptInfo *rel,
					   Relids required_outer)
{
	Path	   *pathnode = makeNode(Path);

	pathnode->pathtype = T_Result;
	pathnode->parent = rel;
	pathnode->pathtarget = rel->reltarget;
	pathnode->param_info = get_baserel_parampathinfo(root, rel,
													 required_outer);
	pathnode->parallel_aware = false;
	pathnode->parallel_safe = rel->consider_parallel;
	pathnode->parallel_workers = 0;
	pathnode->pathkeys = NIL;	/* 结果始终无序 */

	cost_resultscan(pathnode, root, rel, pathnode->param_info);

	return pathnode;
}

/*
 * create_worktablescan_path
 * 	  创建与自引用 CTE 扫描对应的路径并返回该路径节点。
 */
Path *
create_worktablescan_path(PlannerInfo *root, RelOptInfo *rel,
						  Relids required_outer)
{
	Path	   *pathnode = makeNode(Path);

	pathnode->pathtype = T_WorkTableScan;
	pathnode->parent = rel;
	pathnode->pathtarget = rel->reltarget;
	pathnode->param_info = get_baserel_parampathinfo(root, rel,
													 required_outer);
	pathnode->parallel_aware = false;
	pathnode->parallel_safe = rel->consider_parallel;
	pathnode->parallel_workers = 0;
	pathnode->pathkeys = NIL;	/* 结果始终无序 */

	/* 代价与常规 CTE 扫描相同 */
	cost_ctescan(pathnode, root, rel, pathnode->param_info);

	return pathnode;
}

/*
 * create_foreignscan_path
 * 	  创建与外部基表扫描对应的路径并返回该路径节点。
 *
 * 此函数从不被核心 Postgres 调用；而是预期由外部数据包装器（FDW）的
 * GetForeignPaths 函数调用。我们让 FDW 提供路径的所有字段，因为核心中
 * 没有任何办法计算它们。不过，pathtarget 有一个通常合理的默认值
 * （rel->reltarget），因此允许为 "target" 传入 NULL 来选择该默认值。
 */
ForeignPath *
create_foreignscan_path(PlannerInfo *root, RelOptInfo *rel,
						PathTarget *target,
						double rows, int disabled_nodes,
						Cost startup_cost, Cost total_cost,
						List *pathkeys,
						Relids required_outer,
						Path *fdw_outerpath,
						List *fdw_restrictinfo,
						List *fdw_private)
{
	ForeignPath *pathnode = makeNode(ForeignPath);

	/* 历史上某些 FDW 曾对何时使用此函数感到困惑 */
	Assert(IS_SIMPLE_REL(rel));

	pathnode->path.pathtype = T_ForeignScan;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target ? target : rel->reltarget;
	pathnode->path.param_info = get_baserel_parampathinfo(root, rel,
														  required_outer);
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = 0;
	pathnode->path.rows = rows;
	pathnode->path.disabled_nodes = disabled_nodes;
	pathnode->path.startup_cost = startup_cost;
	pathnode->path.total_cost = total_cost;
	pathnode->path.pathkeys = pathkeys;

	pathnode->fdw_outerpath = fdw_outerpath;
	pathnode->fdw_restrictinfo = fdw_restrictinfo;
	pathnode->fdw_private = fdw_private;

	return pathnode;
}

/*
 * create_foreign_join_path
 * 	  创建与外部连接扫描对应的路径并返回该路径节点。
 *
 * 此函数从不被核心 Postgres 调用；而是预期由外部数据包装器（FDW）的
 * GetForeignJoinPaths 函数调用。我们让 FDW 提供路径的所有字段，因为核心中
 * 没有任何办法计算它们。不过，pathtarget 有一个通常合理的默认值
 * （rel->reltarget），因此允许为 "target" 传入 NULL 来选择该默认值。
 */
ForeignPath *
create_foreign_join_path(PlannerInfo *root, RelOptInfo *rel,
						 PathTarget *target,
						 double rows, int disabled_nodes,
						 Cost startup_cost, Cost total_cost,
						 List *pathkeys,
						 Relids required_outer,
						 Path *fdw_outerpath,
						 List *fdw_restrictinfo,
						 List *fdw_private)
{
	ForeignPath *pathnode = makeNode(ForeignPath);

	/*
	 * 我们应该使用 get_joinrel_parampathinfo 来处理参数化路径，但此函数的 API
	 * 不支持它，而且现有扩展无论如何也尚未尝试构建此类路径。目前如果有人尝试
	 * 这样做就直接抛出错误；最终我们应该重新审视这一点。
	 */
	if (!bms_is_empty(required_outer) || !bms_is_empty(rel->lateral_relids))
		elog(ERROR, "parameterized foreign joins are not supported yet");

	pathnode->path.pathtype = T_ForeignScan;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target ? target : rel->reltarget;
	pathnode->path.param_info = NULL;	/* XXX 见上文 */
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = 0;
	pathnode->path.rows = rows;
	pathnode->path.disabled_nodes = disabled_nodes;
	pathnode->path.startup_cost = startup_cost;
	pathnode->path.total_cost = total_cost;
	pathnode->path.pathkeys = pathkeys;

	pathnode->fdw_outerpath = fdw_outerpath;
	pathnode->fdw_restrictinfo = fdw_restrictinfo;
	pathnode->fdw_private = fdw_private;

	return pathnode;
}

/*
 * create_foreign_upper_path
 * 	  创建与直接由 FDW 计算的上层关系对应的路径并返回该路径节点。
 *
 * 此函数从不被核心 Postgres 调用；而是预期由外部数据包装器（FDW）的
 * GetForeignUpperPaths 函数调用。我们让 FDW 提供路径的所有字段，因为核心中
 * 没有任何办法计算它们。不过，pathtarget 有一个通常合理的默认值
 * （rel->reltarget），因此允许为 "target" 传入 NULL 来选择该默认值。
 */
ForeignPath *
create_foreign_upper_path(PlannerInfo *root, RelOptInfo *rel,
						  PathTarget *target,
						  double rows, int disabled_nodes,
						  Cost startup_cost, Cost total_cost,
						  List *pathkeys,
						  Path *fdw_outerpath,
						  List *fdw_restrictinfo,
						  List *fdw_private)
{
	ForeignPath *pathnode = makeNode(ForeignPath);

	/*
	 * 上层关系绝不应具有任何 LATERAL 引用，因为连接已完成。
	 */
	Assert(bms_is_empty(rel->lateral_relids));

	pathnode->path.pathtype = T_ForeignScan;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target ? target : rel->reltarget;
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel;
	pathnode->path.parallel_workers = 0;
	pathnode->path.rows = rows;
	pathnode->path.disabled_nodes = disabled_nodes;
	pathnode->path.startup_cost = startup_cost;
	pathnode->path.total_cost = total_cost;
	pathnode->path.pathkeys = pathkeys;

	pathnode->fdw_outerpath = fdw_outerpath;
	pathnode->fdw_restrictinfo = fdw_restrictinfo;
	pathnode->fdw_private = fdw_private;

	return pathnode;
}

/*
 * calc_nestloop_required_outer
 * 	  计算嵌套循环连接路径的 required_outer 集合
 *
 * 注意：考虑子连接时，输入依然使用顶层父关系的 relid
 *
 * 注意：结果不得与任一输入共享存储空间
 */
Relids
calc_nestloop_required_outer(Relids outerrelids,
							 Relids outer_paramrels,
							 Relids innerrelids,
							 Relids inner_paramrels)
{
	Relids		required_outer;

	/* inner_path 可以依赖来自 outer 路径的关系，但反之不行 */
	Assert(!bms_overlap(outer_paramrels, innerrelids));
	/* 如果内路径非参数化，这是简单情况 */
	if (!inner_paramrels)
		return bms_copy(outer_paramrels);
	/* 否则求并集…… */
	required_outer = bms_union(outer_paramrels, inner_paramrels);
	/* ……并移除所有对已满足外层关系的引用 */
	required_outer = bms_del_members(required_outer,
									 outerrelids);
	return required_outer;
}

/*
 * calc_non_nestloop_required_outer
 * 	  计算归并或哈希连接路径的 required_outer 集合
 *
 * 注意：结果不得与任一输入共享存储空间
 */
Relids
calc_non_nestloop_required_outer(Path *outer_path, Path *inner_path)
{
	Relids		outer_paramrels = PATH_REQ_OUTER(outer_path);
	Relids		inner_paramrels = PATH_REQ_OUTER(inner_path);
	Relids		innerrelids PG_USED_FOR_ASSERTS_ONLY;
	Relids		outerrelids PG_USED_FOR_ASSERTS_ONLY;
	Relids		required_outer;

	/*
	 * 输入路径的任何参数化都引用相关关系的最顶层父关系，因为
	 * reparameterize_path_by_child() 尚未调用。因此，在检查不允许的参数化
	 * 情况时，我们也必须考虑正在连接的关系的最顶层父关系。
	 */
	if (inner_path->parent->top_parent_relids)
		innerrelids = inner_path->parent->top_parent_relids;
	else
		innerrelids = inner_path->parent->relids;

	if (outer_path->parent->top_parent_relids)
		outerrelids = outer_path->parent->top_parent_relids;
	else
		outerrelids = outer_path->parent->relids;

	/* 两条路径都不能依赖对方中的关系 */
	Assert(!bms_overlap(outer_paramrels, innerrelids));
	Assert(!bms_overlap(inner_paramrels, outerrelids));
	/* 求并集…… */
	required_outer = bms_union(outer_paramrels, inner_paramrels);
	/* 无需显式测试是否为空；bms_union 会正确处理 */
	return required_outer;
}

/*
 * create_nestloop_path
 * 	  创建与两个关系之间的嵌套循环连接对应的路径节点。
 *
 * "joinrel" 是连接关系。
 * "jointype" 是所需的连接类型
 * "workspace" 是 initial_cost_nestloop 的结果
 * "extra" 包含关于该连接的各种信息
 * "outer_path" 是外层路径
 * "inner_path" 是内层路径
 * "restrict_clauses" 是要在该连接处应用的 RestrictInfo 节点
 * "pathkeys" 是新连接路径的 pathkey
 * "required_outer" 是所需外层关系的集合
 *
 * 返回生成的路径节点。
 */
NestPath *
create_nestloop_path(PlannerInfo *root,
					 RelOptInfo *joinrel,
					 JoinType jointype,
					 JoinCostWorkspace *workspace,
					 JoinPathExtraData *extra,
					 Path *outer_path,
					 Path *inner_path,
					 List *restrict_clauses,
					 List *pathkeys,
					 Relids required_outer)
{
	NestPath   *pathnode = makeNode(NestPath);
	Relids		inner_req_outer = PATH_REQ_OUTER(inner_path);
	Relids		outerrelids;

	/*
	 * 路径按顶层父关系参数化，因此在父 relid 上执行参数化测试。
	 */
	if (outer_path->parent->top_parent_relids)
		outerrelids = outer_path->parent->top_parent_relids;
	else
		outerrelids = outer_path->parent->relids;

	/*
	 * 如果内路径被外路径参数化，我们必须丢弃任何即将移入内路径的
	 * restrict_clauses。我们必须现在就这样做，而不是推迟到 createplan 阶段，
	 * 因为 restrict_clauses 列表会影响此路径的大小和代价估算。我们通过检查
	 * 与内路径中已强制执行子句的序列号匹配来检测此类子句。
	 */
	if (bms_overlap(inner_req_outer, outerrelids))
	{
		Bitmapset  *enforced_serials = get_param_path_clause_serials(inner_path);
		List	   *jclauses = NIL;
		ListCell   *lc;

		foreach(lc, restrict_clauses)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

			if (!bms_is_member(rinfo->rinfo_serial, enforced_serials))
				jclauses = lappend(jclauses, rinfo);
		}
		restrict_clauses = jclauses;
	}

	pathnode->jpath.path.pathtype = T_NestLoop;
	pathnode->jpath.path.parent = joinrel;
	pathnode->jpath.path.pathtarget = joinrel->reltarget;
	pathnode->jpath.path.param_info =
		get_joinrel_parampathinfo(root,
								  joinrel,
								  outer_path,
								  inner_path,
								  extra->sjinfo,
								  required_outer,
								  &restrict_clauses);
	pathnode->jpath.path.parallel_aware = false;
	pathnode->jpath.path.parallel_safe = joinrel->consider_parallel &&
		outer_path->parallel_safe && inner_path->parallel_safe;
	/* 这是一种粗糙的 parallel_workers 估算方式，但暂且如此…… */
	pathnode->jpath.path.parallel_workers = outer_path->parallel_workers;
	pathnode->jpath.path.pathkeys = pathkeys;
	pathnode->jpath.jointype = jointype;
	pathnode->jpath.inner_unique = extra->inner_unique;
	pathnode->jpath.outerjoinpath = outer_path;
	pathnode->jpath.innerjoinpath = inner_path;
	pathnode->jpath.joinrestrictinfo = restrict_clauses;

	final_cost_nestloop(root, pathnode, workspace, extra);

	return pathnode;
}

/*
 * create_mergejoin_path
 * 	  创建与两个关系之间的归并连接对应的路径节点
 *
 * "joinrel" 是连接关系
 * "jointype" 是所需的连接类型
 * "workspace" 是 initial_cost_mergejoin 的结果
 * "extra" 包含关于该连接的各种信息
 * "outer_path" 是外层路径
 * "inner_path" 是内层路径
 * "restrict_clauses" 是要在该连接处应用的 RestrictInfo 节点
 * "pathkeys" 是新连接路径的 pathkey
 * "required_outer" 是所需外层关系的集合
 * "mergeclauses" 是用作归并子句的 RestrictInfo 节点
 * 		（这应该是 restrict_clauses 列表的子集）
 * "outersortkeys" 是外关系的排序键（varkey）
 * "innersortkeys" 是内关系的排序键（varkey）
 * "outer_presorted_keys" 是外路径的预排序键数量
 */
MergePath *
create_mergejoin_path(PlannerInfo *root,
					  RelOptInfo *joinrel,
					  JoinType jointype,
					  JoinCostWorkspace *workspace,
					  JoinPathExtraData *extra,
					  Path *outer_path,
					  Path *inner_path,
					  List *restrict_clauses,
					  List *pathkeys,
					  Relids required_outer,
					  List *mergeclauses,
					  List *outersortkeys,
					  List *innersortkeys,
					  int outer_presorted_keys)
{
	MergePath  *pathnode = makeNode(MergePath);

	pathnode->jpath.path.pathtype = T_MergeJoin;
	pathnode->jpath.path.parent = joinrel;
	pathnode->jpath.path.pathtarget = joinrel->reltarget;
	pathnode->jpath.path.param_info =
		get_joinrel_parampathinfo(root,
								  joinrel,
								  outer_path,
								  inner_path,
								  extra->sjinfo,
								  required_outer,
								  &restrict_clauses);
	pathnode->jpath.path.parallel_aware = false;
	pathnode->jpath.path.parallel_safe = joinrel->consider_parallel &&
		outer_path->parallel_safe && inner_path->parallel_safe;
	/* 这是一种粗糙的 parallel_workers 估算方式，但暂且如此…… */
	pathnode->jpath.path.parallel_workers = outer_path->parallel_workers;
	pathnode->jpath.path.pathkeys = pathkeys;
	pathnode->jpath.jointype = jointype;
	pathnode->jpath.inner_unique = extra->inner_unique;
	pathnode->jpath.outerjoinpath = outer_path;
	pathnode->jpath.innerjoinpath = inner_path;
	pathnode->jpath.joinrestrictinfo = restrict_clauses;
	pathnode->path_mergeclauses = mergeclauses;
	pathnode->outersortkeys = outersortkeys;
	pathnode->innersortkeys = innersortkeys;
	pathnode->outer_presorted_keys = outer_presorted_keys;
	/* pathnode->skip_mark_restore 将由 final_cost_mergejoin 设置 */
	/* pathnode->materialize_inner 将由 final_cost_mergejoin 设置 */

	final_cost_mergejoin(root, pathnode, workspace, extra);

	return pathnode;
}

/*
 * create_hashjoin_path
 * 	  创建与两个关系之间的哈希连接对应的路径节点。
 *
 * "joinrel" 是连接关系
 * "jointype" 是所需的连接类型
 * "workspace" 是 initial_cost_hashjoin 的结果
 * "extra" 包含关于该连接的各种信息
 * "outer_path" 是最便宜的外层路径
 * "inner_path" 是最便宜的内层路径
 * "parallel_hash" 用于选择内路径的并行哈希（共享哈希表）
 * "restrict_clauses" 是要在该连接处应用的 RestrictInfo 节点
 * "required_outer" 是所需外层关系的集合
 * "hashclauses" 是用作哈希子句的 RestrictInfo 节点
 * 		（这应该是 restrict_clauses 列表的子集）
 */
HashPath *
create_hashjoin_path(PlannerInfo *root,
					 RelOptInfo *joinrel,
					 JoinType jointype,
					 JoinCostWorkspace *workspace,
					 JoinPathExtraData *extra,
					 Path *outer_path,
					 Path *inner_path,
					 bool parallel_hash,
					 List *restrict_clauses,
					 Relids required_outer,
					 List *hashclauses)
{
	HashPath   *pathnode = makeNode(HashPath);

	pathnode->jpath.path.pathtype = T_HashJoin;
	pathnode->jpath.path.parent = joinrel;
	pathnode->jpath.path.pathtarget = joinrel->reltarget;
	pathnode->jpath.path.param_info =
		get_joinrel_parampathinfo(root,
								  joinrel,
								  outer_path,
								  inner_path,
								  extra->sjinfo,
								  required_outer,
								  &restrict_clauses);
	pathnode->jpath.path.parallel_aware =
		joinrel->consider_parallel && parallel_hash;
	pathnode->jpath.path.parallel_safe = joinrel->consider_parallel &&
		outer_path->parallel_safe && inner_path->parallel_safe;
	/* 这是一种粗糙的 parallel_workers 估算方式，但暂且如此…… */
	pathnode->jpath.path.parallel_workers = outer_path->parallel_workers;

	/*
	 * 哈希连接绝不会具有 pathkey，因为由于可能分批处理，其输出顺序是不可
	 * 预测的。XXX 如果内关系足够小，我们可以指示执行器不得分批，然后假设
	 * 输出继承外关系的顺序，这也许可以省去一个排序步骤。然而，如果我们对
	 * 内关系大小的估算严重偏低，将会带来相当大的负面影响。目前我们不冒这个
	 * 险。（另外请注意，如果我们要认真考虑这一点，joinpath.c 就必须为外关系
	 * 考虑比现在多得多的路径。）
	 */
	pathnode->jpath.path.pathkeys = NIL;
	pathnode->jpath.jointype = jointype;
	pathnode->jpath.inner_unique = extra->inner_unique;
	pathnode->jpath.outerjoinpath = outer_path;
	pathnode->jpath.innerjoinpath = inner_path;
	pathnode->jpath.joinrestrictinfo = restrict_clauses;
	pathnode->path_hashclauses = hashclauses;
	/* final_cost_hashjoin 将填充 pathnode->num_batches */

	final_cost_hashjoin(root, pathnode, workspace, extra);

	return pathnode;
}

/*
 * create_projection_path
 * 	  创建表示执行投影的路径节点。
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "target" 是待计算的 PathTarget
 */
ProjectionPath *
create_projection_path(PlannerInfo *root,
					   RelOptInfo *rel,
					   Path *subpath,
					   PathTarget *target)
{
	ProjectionPath *pathnode = makeNode(ProjectionPath);
	PathTarget *oldtarget;

	/*
	 * 我们不得将一个 ProjectionPath 直接放在另一个之上；这毫无用处，还会混淆
	 * create_projection_plan。与其确保所有调用方都处理这一点，不如在此处实现，
	 * 剥离传入路径中的任何 ProjectionPath。有此规则，就不会超过一个。
	 */
	if (IsA(subpath, ProjectionPath))
	{
		ProjectionPath *subpp = (ProjectionPath *) subpath;

		Assert(subpp->path.parent == rel);
		subpath = subpp->subpath;
		Assert(!IsA(subpath, ProjectionPath));
	}

	pathnode->path.pathtype = T_Result;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target;
	pathnode->path.param_info = subpath->param_info;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe &&
		is_parallel_safe(root, (Node *) target->exprs);
	pathnode->path.parallel_workers = subpath->parallel_workers;
	/* 投影不会改变排序顺序 */
	pathnode->path.pathkeys = subpath->pathkeys;

	pathnode->subpath = subpath;

	/*
	 * 我们可能不需要单独的 Result 节点。如果输入计划节点类型支持投影，我们
	 * 可以直接告诉它投影其他内容。或者，如果它不支持投影，但所需目标与输入
	 * 无论如何都会生成的表达式列表相同，我们仍然可以给它所需的 tlist（可能
	 * 更改其 ressortgroupref 标签，除此之外别无改动）。注意：在后一种情况下，
	 * create_projection_plan 必须重新检查我们的结论；参见其中的注释。
	 */
	oldtarget = subpath->pathtarget;
	if (is_projection_capable_path(subpath) ||
		equal(oldtarget->exprs, target->exprs))
	{
		/* 无需单独的 Result 节点 */
		pathnode->dummypp = true;

		/*
		 * 将计划代价设为 subpath 的代价，并针对 tlist 替换进行调整。
		 */
		pathnode->path.rows = subpath->rows;
		pathnode->path.disabled_nodes = subpath->disabled_nodes;
		pathnode->path.startup_cost = subpath->startup_cost +
			(target->cost.startup - oldtarget->cost.startup);
		pathnode->path.total_cost = subpath->total_cost +
			(target->cost.startup - oldtarget->cost.startup) +
			(target->cost.per_tuple - oldtarget->cost.per_tuple) * subpath->rows;
	}
	else
	{
		/* 确实需要 Result 节点 */
		pathnode->dummypp = false;

		/*
		 * Result 节点的代价是每行 cpu_tuple_cost，加上求值 tlist 的代价。没有
		 * 需要担心的过滤条件（qual）。
		 */
		pathnode->path.rows = subpath->rows;
		pathnode->path.disabled_nodes = subpath->disabled_nodes;
		pathnode->path.startup_cost = subpath->startup_cost +
			target->cost.startup;
		pathnode->path.total_cost = subpath->total_cost +
			target->cost.startup +
			(cpu_tuple_cost + target->cost.per_tuple) * subpath->rows;
	}

	return pathnode;
}

/*
 * apply_projection_to_path
 * 	  添加投影步骤，或直接将目标应用于给定路径。
 *
 * 这与 create_projection_path() 具有相同的净效应，只不过如果不需要单独的
 * Result 计划节点，我们就直接将给定路径的 pathtarget 替换为所需目标。
 * 仅当调用方确知给定路径未被别处引用、因此可以原地修改时，才能使用此函数。
 *
 * 如果输入路径是 GatherPath 或 GatherMergePath，我们也会尝试将新目标下推
 * 至其输入；这是对输入路径更具侵入性的修改，create_projection_path()
 * 无法完成。
 *
 * 注意我们不得更改源路径的 parent 链接；因此当它被 add_path 到 "rel" 时，
 * 情况会有一点不一致。到目前为止这尚未引发任何问题。
 *
 * "rel" 是与结果关联的父关系
 * "path" 是表示数据来源的路径
 * "target" 是待计算的 PathTarget
 */
Path *
apply_projection_to_path(PlannerInfo *root,
						 RelOptInfo *rel,
						 Path *path,
						 PathTarget *target)
{
	QualCost	oldcost;

	/*
	 * 如果给定路径不支持投影，我们可能需要一个 Result 节点，因此创建一个单独
	 * 的 ProjectionPath。
	 */
	if (!is_projection_capable_path(path))
		return (Path *) create_projection_path(root, rel, path, target);

	/*
	 * 我们可以直接将所需的 tlist 塞进现有路径中，并确保适当更新其代价估算。
	 */
	oldcost = path->pathtarget->cost;
	path->pathtarget = target;

	path->startup_cost += target->cost.startup - oldcost.startup;
	path->total_cost += target->cost.startup - oldcost.startup +
		(target->cost.per_tuple - oldcost.per_tuple) * path->rows;

	/*
	 * 如果该路径恰好是 Gather 或 GatherMerge 路径，我们希望安排子路径返回所需
	 * 的目标列表，以便工作进程协助投影。但如果目标表达式中存在非并行安全的
	 * 内容，则无法这样做。
	 */
	if ((IsA(path, GatherPath) || IsA(path, GatherMergePath)) &&
		is_parallel_safe(root, (Node *) target->exprs))
	{
		/*
		 * 这里我们始终使用 create_projection_path，即使子路径支持投影，以避免原地
		 * 修改子路径。目前似乎不太可能存在对子路径的其他引用，但小心驶得万年船。
		 *
		 * 注意我们不更改并行路径的代价估算；这样做也许是合适的，以反映大部分目标
		 * 求值将在工作进程中进行的事实。
		 */
		if (IsA(path, GatherPath))
		{
			GatherPath *gpath = (GatherPath *) path;

			gpath->subpath = (Path *)
				create_projection_path(root,
									   gpath->subpath->parent,
									   gpath->subpath,
									   target);
		}
		else
		{
			GatherMergePath *gmpath = (GatherMergePath *) path;

			gmpath->subpath = (Path *)
				create_projection_path(root,
									   gmpath->subpath->parent,
									   gmpath->subpath,
									   target);
		}
	}
	else if (path->parallel_safe &&
			 !is_parallel_safe(root, (Node *) target->exprs))
	{
		/*
		 * 我们正在向当前标记为并行安全的路径中插入一个并行受限的目标列表，因此
		 * 必须将其标记为不再安全。
		 */
		path->parallel_safe = false;
	}

	return path;
}

/*
 * create_set_projection_path
 * 	  创建表示执行包含集合返回函数的投影的路径节点。
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "target" 是待计算的 PathTarget
 */
ProjectSetPath *
create_set_projection_path(PlannerInfo *root,
						   RelOptInfo *rel,
						   Path *subpath,
						   PathTarget *target)
{
	ProjectSetPath *pathnode = makeNode(ProjectSetPath);
	double		tlist_rows;
	ListCell   *lc;

	pathnode->path.pathtype = T_ProjectSet;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target;
	/* 目前假定我们位于所有连接之上，因此无参数化 */
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe &&
		is_parallel_safe(root, (Node *) target->exprs);
	pathnode->path.parallel_workers = subpath->parallel_workers;
	/* 投影不会改变排序顺序 XXX？ */
	pathnode->path.pathkeys = subpath->pathkeys;

	pathnode->subpath = subpath;

	/*
	 * 估算 SRF 为每行输入产生的行数；如果此节点中有多个 SRF，则取最大值。
	 */
	tlist_rows = 1;
	foreach(lc, target->exprs)
	{
		Node	   *node = (Node *) lfirst(lc);
		double		itemrows;

		itemrows = expression_returns_set_rows(root, node);
		if (tlist_rows < itemrows)
			tlist_rows = itemrows;
	}

	/*
	 * 除了求值 tlist 的代价外，对每行输入计收 cpu_tuple_cost，并对每增加一行
	 * 输出计收一半的 cpu_tuple_cost。这也许有些奇怪，但 9.6 就是这么做的；
	 * 以后我们可能会重新审视这一估算。
	 */
	pathnode->path.disabled_nodes = subpath->disabled_nodes;
	pathnode->path.rows = subpath->rows * tlist_rows;
	pathnode->path.startup_cost = subpath->startup_cost +
		target->cost.startup;
	pathnode->path.total_cost = subpath->total_cost +
		target->cost.startup +
		(cpu_tuple_cost + target->cost.per_tuple) * subpath->rows +
		(pathnode->path.rows - subpath->rows) * cpu_tuple_cost / 2;

	return pathnode;
}

/*
 * create_incremental_sort_path
 * 	  创建表示执行增量排序的路径节点。
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "pathkeys" 表示所需的排序顺序
 * "presorted_keys" 是输入路径已按其排好序的键数量
 * "limit_tuples" 是输出元组数的估算上限，若无 LIMIT 或无法估算则为 -1
 */
IncrementalSortPath *
create_incremental_sort_path(PlannerInfo *root,
							 RelOptInfo *rel,
							 Path *subpath,
							 List *pathkeys,
							 int presorted_keys,
							 double limit_tuples)
{
	IncrementalSortPath *sort = makeNode(IncrementalSortPath);
	SortPath   *pathnode = &sort->spath;

	pathnode->path.pathtype = T_IncrementalSort;
	pathnode->path.parent = rel;
	/* Sort 不执行投影，因此使用源路径的 pathtarget */
	pathnode->path.pathtarget = subpath->pathtarget;
	pathnode->path.param_info = subpath->param_info;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;
	pathnode->path.pathkeys = pathkeys;

	pathnode->subpath = subpath;

	cost_incremental_sort(&pathnode->path,
						  root, pathkeys, presorted_keys,
						  subpath->disabled_nodes,
						  subpath->startup_cost,
						  subpath->total_cost,
						  subpath->rows,
						  subpath->pathtarget->width,
						  0.0,	/* XXX comparison_cost 不应为 0？ */
						  work_mem, limit_tuples);

	sort->nPresortedCols = presorted_keys;

	return sort;
}

/*
 * create_sort_path
 * 	  创建表示执行显式排序的路径节点。
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "pathkeys" 表示所需的排序顺序
 * "limit_tuples" 是输出元组数的估算上限，若无 LIMIT 或无法估算则为 -1
 */
SortPath *
create_sort_path(PlannerInfo *root,
				 RelOptInfo *rel,
				 Path *subpath,
				 List *pathkeys,
				 double limit_tuples)
{
	SortPath   *pathnode = makeNode(SortPath);

	pathnode->path.pathtype = T_Sort;
	pathnode->path.parent = rel;
	/* Sort 不执行投影，因此使用源路径的 pathtarget */
	pathnode->path.pathtarget = subpath->pathtarget;
	pathnode->path.param_info = subpath->param_info;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;
	pathnode->path.pathkeys = pathkeys;

	pathnode->subpath = subpath;

	cost_sort(&pathnode->path, root, pathkeys,
			  subpath->disabled_nodes,
			  subpath->total_cost,
			  subpath->rows,
			  subpath->pathtarget->width,
			  0.0,				/* XXX comparison_cost 不应为 0？ */
			  work_mem, limit_tuples);

	return pathnode;
}

/*
 * create_group_path
 * 	  创建表示对预排序输入执行分组的路径节点
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "target" 是待计算的 PathTarget
 * "groupClause" 是表示分组的 SortGroupClause 列表
 * "qual" 是 HAVING 过滤条件（如有）
 * "numGroups" 是估算的分组数
 */
GroupPath *
create_group_path(PlannerInfo *root,
				  RelOptInfo *rel,
				  Path *subpath,
				  List *groupClause,
				  List *qual,
				  double numGroups)
{
	GroupPath  *pathnode = makeNode(GroupPath);
	PathTarget *target = rel->reltarget;

	pathnode->path.pathtype = T_Group;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target;
	/* 目前假定我们位于所有连接之上，因此无参数化 */
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;
	/* Group 不会改变排序顺序 */
	pathnode->path.pathkeys = subpath->pathkeys;

	pathnode->subpath = subpath;

	pathnode->groupClause = groupClause;
	pathnode->qual = qual;

	cost_group(&pathnode->path, root,
			   list_length(groupClause),
			   numGroups,
			   qual,
			   subpath->disabled_nodes,
			   subpath->startup_cost, subpath->total_cost,
			   subpath->rows);

	/* 为每行输出添加 tlist 求值代价 */
	pathnode->path.startup_cost += target->cost.startup;
	pathnode->path.total_cost += target->cost.startup +
		target->cost.per_tuple * pathnode->path.rows;

	return pathnode;
}

/*
 * create_unique_path
 * 	  创建表示在预排序输入上执行显式 Unique 步骤的路径节点。
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "numCols" 是分组列数量
 * "numGroups" 是估算的分组数
 *
 * 输入路径必须按分组列（可能再加上额外的列）排序；因此前 numCols 个
 * pathkey 即为分组列
 */
UniquePath *
create_unique_path(PlannerInfo *root,
				   RelOptInfo *rel,
				   Path *subpath,
				   int numCols,
				   double numGroups)
{
	UniquePath *pathnode = makeNode(UniquePath);

	pathnode->path.pathtype = T_Unique;
	pathnode->path.parent = rel;
	/* Unique 不执行投影，因此使用源路径的 pathtarget */
	pathnode->path.pathtarget = subpath->pathtarget;
	pathnode->path.param_info = subpath->param_info;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;
	/* Unique 不会改变输入顺序 */
	pathnode->path.pathkeys = subpath->pathkeys;

	pathnode->subpath = subpath;
	pathnode->numkeys = numCols;

	/*
	 * 每次输入元组的每次比较计收一个 cpu_operator_cost。我们假设在大多数元组
	 * 上所有列都会被比较。（XXX 这可能是高估。）
	 */
	pathnode->path.disabled_nodes = subpath->disabled_nodes;
	pathnode->path.startup_cost = subpath->startup_cost;
	pathnode->path.total_cost = subpath->total_cost +
		cpu_operator_cost * subpath->rows * numCols;
	pathnode->path.rows = numGroups;

	return pathnode;
}

/*
 * create_agg_path
 * 	  创建表示执行聚合/分组的路径节点
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "target" 是待计算的 PathTarget
 * "aggstrategy" 是 Agg 节点的基本实现策略
 * "aggsplit" 是 Agg 节点的聚合拆分模式
 * "groupClause" 是表示分组的 SortGroupClause 列表
 * "qual" 是 HAVING 过滤条件（如有）
 * "aggcosts" 包含待计算聚合函数的代价信息
 * "numGroups" 是估算的分组数（如果不分组则为 1）
 */
AggPath *
create_agg_path(PlannerInfo *root,
				RelOptInfo *rel,
				Path *subpath,
				PathTarget *target,
				AggStrategy aggstrategy,
				AggSplit aggsplit,
				List *groupClause,
				List *qual,
				const AggClauseCosts *aggcosts,
				double numGroups)
{
	AggPath    *pathnode = makeNode(AggPath);

	pathnode->path.pathtype = T_Agg;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target;
	pathnode->path.param_info = subpath->param_info;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;

	if (aggstrategy == AGG_SORTED)
	{
		/*
		 * 尝试保留子路径的顺序。adjust_group_pathkeys_for_groupagg() 中可能添加了
		 * 额外的 pathkey 以支持 ORDER BY / DISTINCT 聚合。那里添加的 pathkey 属于
		 * 聚合函数内部的列，因此我们必须剥离这些额外的 pathkey，因为这些列在聚合
		 * 节点之上不可用。
		 */
		if (list_length(subpath->pathkeys) > root->num_groupby_pathkeys)
			pathnode->path.pathkeys = list_copy_head(subpath->pathkeys,
													 root->num_groupby_pathkeys);
		else
			pathnode->path.pathkeys = subpath->pathkeys;	/* 保留顺序 */
	}
	else
		pathnode->path.pathkeys = NIL;	/* 输出无序 */

	pathnode->subpath = subpath;

	pathnode->aggstrategy = aggstrategy;
	pathnode->aggsplit = aggsplit;
	pathnode->numGroups = numGroups;
	pathnode->transitionSpace = aggcosts ? aggcosts->transitionSpace : 0;
	pathnode->groupClause = groupClause;
	pathnode->qual = qual;

	cost_agg(&pathnode->path, root,
			 aggstrategy, aggcosts,
			 list_length(groupClause), numGroups,
			 qual,
			 subpath->disabled_nodes,
			 subpath->startup_cost, subpath->total_cost,
			 subpath->rows, subpath->pathtarget->width);

	/* 为每行输出添加 tlist 求值代价 */
	pathnode->path.startup_cost += target->cost.startup;
	pathnode->path.total_cost += target->cost.startup +
		target->cost.per_tuple * pathnode->path.rows;

	return pathnode;
}

/*
 * create_groupingsets_path
 * 	  创建表示执行 GROUPING SETS 聚合的路径节点
 *
 * GroupingSetsPath 表示带有一个或多个分组集的排序分组。输入路径的结果
 * 必须排序以匹配 rollup_groupclauses 中的最后一项。
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "target" 是待计算的 PathTarget
 * "having_qual" 是 HAVING 过滤条件（如有）
 * "rollups" 是 RollupData 节点列表
 * "agg_costs" 包含待计算聚合函数的代价信息
 */
GroupingSetsPath *
create_groupingsets_path(PlannerInfo *root,
						 RelOptInfo *rel,
						 Path *subpath,
						 List *having_qual,
						 AggStrategy aggstrategy,
						 List *rollups,
						 const AggClauseCosts *agg_costs)
{
	GroupingSetsPath *pathnode = makeNode(GroupingSetsPath);
	PathTarget *target = rel->reltarget;
	ListCell   *lc;
	bool		is_first = true;
	bool		is_first_sort = true;

	/* 生成的最顶层 Plan 节点将是一个 Agg */
	pathnode->path.pathtype = T_Agg;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target;
	pathnode->path.param_info = subpath->param_info;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;
	pathnode->subpath = subpath;

	/*
	 * 如果可能，在此将 AGG_SORTED 降级为 AGG_PLAIN，将 AGG_MIXED 降级为
	 * AGG_HASHED，以简化调用方逻辑。
	 */
	if (aggstrategy == AGG_SORTED &&
		list_length(rollups) == 1 &&
		((RollupData *) linitial(rollups))->groupClause == NIL)
		aggstrategy = AGG_PLAIN;

	if (aggstrategy == AGG_MIXED &&
		list_length(rollups) == 1)
		aggstrategy = AGG_HASHED;

	/*
	 * 当且仅当在非空分组表达式列表上只有单个 rollup 操作时，输出才会按
	 * group_pathkeys 排序。
	 */
	if (aggstrategy == AGG_SORTED && list_length(rollups) == 1)
		pathnode->path.pathkeys = root->group_pathkeys;
	else
		pathnode->path.pathkeys = NIL;

	pathnode->aggstrategy = aggstrategy;
	pathnode->rollups = rollups;
	pathnode->qual = having_qual;
	pathnode->transitionSpace = agg_costs ? agg_costs->transitionSpace : 0;

	Assert(rollups != NIL);
	Assert(aggstrategy != AGG_PLAIN || list_length(rollups) == 1);
	Assert(aggstrategy != AGG_MIXED || list_length(rollups) > 1);

	foreach(lc, rollups)
	{
		RollupData *rollup = lfirst(lc);
		List	   *gsets = rollup->gsets;
		int			numGroupCols = list_length(linitial(gsets));

		/*
		 * 在 AGG_SORTED 或 AGG_PLAIN 模式下，第一个 rollup 接收（已排序的）输入，
		 * 后续 rollup 执行各自的排序。
		 *
		 * 在 AGG_HASHED 模式下，每个分组集对应一个 rollup。
		 *
		 * 在 AGG_MIXED 模式下，前面的 rollup 使用哈希，第一个非哈希的 rollup 接收
		 * （已排序的）输入，后续 rollup 执行各自的排序。
		 */
		if (is_first)
		{
			cost_agg(&pathnode->path, root,
					 aggstrategy,
					 agg_costs,
					 numGroupCols,
					 rollup->numGroups,
					 having_qual,
					 subpath->disabled_nodes,
					 subpath->startup_cost,
					 subpath->total_cost,
					 subpath->rows,
					 subpath->pathtarget->width);
			is_first = false;
			if (!rollup->is_hashed)
				is_first_sort = false;
		}
		else
		{
			Path		sort_path;	/* cost_sort 结果的哑变量 */
			Path		agg_path;	/* cost_agg 结果的哑变量 */

			if (rollup->is_hashed || is_first_sort)
			{
				/*
				 * 计入聚合代价，但不重复计收输入代价
				 */
				cost_agg(&agg_path, root,
						 rollup->is_hashed ? AGG_HASHED : AGG_SORTED,
						 agg_costs,
						 numGroupCols,
						 rollup->numGroups,
						 having_qual,
						 0, 0.0, 0.0,
						 subpath->rows,
						 subpath->pathtarget->width);
				if (!rollup->is_hashed)
					is_first_sort = false;
			}
			else
			{
				/* 计入排序代价，但不重复计收输入代价 */
				cost_sort(&sort_path, root, NIL, 0,
						  0.0,
						  subpath->rows,
						  subpath->pathtarget->width,
						  0.0,
						  work_mem,
						  -1.0);

				/* 计入聚合代价 */

				cost_agg(&agg_path, root,
						 AGG_SORTED,
						 agg_costs,
						 numGroupCols,
						 rollup->numGroups,
						 having_qual,
						 sort_path.disabled_nodes,
						 sort_path.startup_cost,
						 sort_path.total_cost,
						 sort_path.rows,
						 subpath->pathtarget->width);
			}

			pathnode->path.disabled_nodes += agg_path.disabled_nodes;
			pathnode->path.total_cost += agg_path.total_cost;
			pathnode->path.rows += agg_path.rows;
		}
	}

	/* 为每行输出添加 tlist 求值代价 */
	pathnode->path.startup_cost += target->cost.startup;
	pathnode->path.total_cost += target->cost.startup +
		target->cost.per_tuple * pathnode->path.rows;

	return pathnode;
}

/*
 * create_minmaxagg_path
 * 	  创建表示计算 MIN/MAX 聚合的路径节点
 *
 * "rel" 是与结果关联的父关系
 * "target" 是待计算的 PathTarget
 * "mmaggregates" 是 MinMaxAggInfo 结构体列表
 * "quals" 是 HAVING 过滤条件（如有）
 */
MinMaxAggPath *
create_minmaxagg_path(PlannerInfo *root,
					  RelOptInfo *rel,
					  PathTarget *target,
					  List *mmaggregates,
					  List *quals)
{
	MinMaxAggPath *pathnode = makeNode(MinMaxAggPath);
	Cost		initplan_cost;
	int			initplan_disabled_nodes = 0;
	ListCell   *lc;

	/* 生成的最顶层 Plan 节点将是一个 Result */
	pathnode->path.pathtype = T_Result;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target;
	/* 目前假定我们位于所有连接之上，因此无参数化 */
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = true;	/* 下文可能会更改 */
	pathnode->path.parallel_workers = 0;
	/* Result 是一行无序结果 */
	pathnode->path.rows = 1;
	pathnode->path.pathkeys = NIL;

	pathnode->mmaggregates = mmaggregates;
	pathnode->quals = quals;

	/* 计算所有 initplan 的代价，并检查并行安全性 */
	initplan_cost = 0;
	foreach(lc, mmaggregates)
	{
		MinMaxAggInfo *mminfo = (MinMaxAggInfo *) lfirst(lc);

		initplan_disabled_nodes += mminfo->path->disabled_nodes;
		initplan_cost += mminfo->pathcost;
		if (!mminfo->path->parallel_safe)
			pathnode->path.parallel_safe = false;
	}

	/* 为每行输出添加 tlist 求值代价，再加上 cpu_tuple_cost */
	pathnode->path.disabled_nodes = initplan_disabled_nodes;
	pathnode->path.startup_cost = initplan_cost + target->cost.startup;
	pathnode->path.total_cost = initplan_cost + target->cost.startup +
		target->cost.per_tuple + cpu_tuple_cost;

	/*
	 * 添加过滤条件的代价（如有）——但我们忽略其选择率，因为无论过滤条件是什么，
	 * 我们的行数估算值都应为 1。
	 */
	if (quals)
	{
		QualCost	qual_cost;

		cost_qual_eval(&qual_cost, quals, root);
		pathnode->path.startup_cost += qual_cost.startup;
		pathnode->path.total_cost += qual_cost.startup + qual_cost.per_tuple;
	}

	/*
	 * 如果所有 initplan 都是并行安全的，也检查目标列表和过滤条件的安全性。
	 * （Result 节点本身不可并行化，但如果处于子查询中，让外层查询知道该子查询
	 * 是并行安全的可能会有用。）
	 */
	if (pathnode->path.parallel_safe)
		pathnode->path.parallel_safe =
			is_parallel_safe(root, (Node *) target->exprs) &&
			is_parallel_safe(root, (Node *) quals);

	return pathnode;
}

/*
 * create_windowagg_path
 * 	  创建表示计算窗口函数的路径节点
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "target" 是待计算的 PathTarget
 * "windowFuncs" 是 WindowFunc 结构体列表
 * "runCondition" 是用于短路 WindowAgg 执行的 OpExpr 列表
 * "winclause" 是所有 WindowFunc 共用的 WindowClause
 * "qual" 是来自较低层 WindowAggPath 的 WindowClause.runconditions。
 * 		当 topwindow == false 时必须始终为 NIL
 * "topwindow" 仅对最顶层 WindowAgg 传入 true。所有中间 WindowAgg 传入 false。
 *
 * 输入必须按 WindowClause 的 PARTITION 键加上 ORDER BY 键排序。
 */
WindowAggPath *
create_windowagg_path(PlannerInfo *root,
					  RelOptInfo *rel,
					  Path *subpath,
					  PathTarget *target,
					  List *windowFuncs,
					  List *runCondition,
					  WindowClause *winclause,
					  List *qual,
					  bool topwindow)
{
	WindowAggPath *pathnode = makeNode(WindowAggPath);

	/* qual 只能为 topwindow 设置 */
	Assert(qual == NIL || topwindow);

	pathnode->path.pathtype = T_WindowAgg;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target;
	/* 目前假定我们位于所有连接之上，因此无参数化 */
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;
	/* WindowAgg 保留输入排序顺序 */
	pathnode->path.pathkeys = subpath->pathkeys;

	pathnode->subpath = subpath;
	pathnode->winclause = winclause;
	pathnode->qual = qual;
	pathnode->runCondition = runCondition;
	pathnode->topwindow = topwindow;

	/*
	 * 出于代价估算目的，假定没有冗余的分区列或排序列；没必要为此边界情况
	 * 费事。因此我们直接将未修改的列表长度传给 cost_windowagg。
	 */
	cost_windowagg(&pathnode->path, root,
				   windowFuncs,
				   winclause,
				   subpath->disabled_nodes,
				   subpath->startup_cost,
				   subpath->total_cost,
				   subpath->rows);

	/* 为每行输出添加 tlist 求值代价 */
	pathnode->path.startup_cost += target->cost.startup;
	pathnode->path.total_cost += target->cost.startup +
		target->cost.per_tuple * pathnode->path.rows;

	return pathnode;
}

/*
 * create_setop_path
 * 	  创建表示计算 INTERSECT 或 EXCEPT 的路径节点
 *
 * "rel" 是与结果关联的父关系
 * "leftpath" 是表示左侧数据来源的路径
 * "rightpath" 是表示右侧数据来源的路径
 * "cmd" 是具体语义（INTERSECT 或 EXCEPT，带或不带 ALL）
 * "strategy" 是实现策略（排序或哈希）
 * "groupList" 是表示分组的 SortGroupClause 列表
 * "numGroups" 是左输入中非重复分组数的估算值
 * "outputRows" 是输出行数的估算值
 *
 * leftpath 和 rightpath 必须生成相同的列。此外，如果策略是 SETOP_SORTED，
 * leftpath 和 rightpath 都必须按所有分组列排序。
 */
SetOpPath *
create_setop_path(PlannerInfo *root,
				  RelOptInfo *rel,
				  Path *leftpath,
				  Path *rightpath,
				  SetOpCmd cmd,
				  SetOpStrategy strategy,
				  List *groupList,
				  double numGroups,
				  double outputRows)
{
	SetOpPath  *pathnode = makeNode(SetOpPath);

	pathnode->path.pathtype = T_SetOp;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = rel->reltarget;
	/* 目前假定我们位于所有连接之上，因此无参数化 */
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		leftpath->parallel_safe && rightpath->parallel_safe;
	pathnode->path.parallel_workers =
		leftpath->parallel_workers + rightpath->parallel_workers;
	/* 排序模式下 SetOp 保留输入排序顺序 */
	pathnode->path.pathkeys =
		(strategy == SETOP_SORTED) ? leftpath->pathkeys : NIL;

	pathnode->leftpath = leftpath;
	pathnode->rightpath = rightpath;
	pathnode->cmd = cmd;
	pathnode->strategy = strategy;
	pathnode->groupList = groupList;
	pathnode->numGroups = numGroups;

	/*
	 * 计算代价估算值。按目前情况，排序和哈希方法在该节点中最终得到相同的总代价，
	 * 但启动代价不同。这也许可以改进，但暂且如此。
	 */
	pathnode->path.disabled_nodes =
		leftpath->disabled_nodes + rightpath->disabled_nodes;
	if (strategy == SETOP_SORTED)
	{
		/*
		 * 在排序模式下，我们可以增量输出。每次输入元组的每次比较计收一个
		 * cpu_operator_cost。与 cost_group 一样，我们假设在大多数元组上所有列
		 * 都会被比较。
		 */
		pathnode->path.startup_cost =
			leftpath->startup_cost + rightpath->startup_cost;
		pathnode->path.total_cost =
			leftpath->total_cost + rightpath->total_cost +
			cpu_operator_cost * (leftpath->rows + rightpath->rows) * list_length(groupList);

		/*
		 * 还要对每个提取出的元组计收少量代价。与 cost_sort 一样，仅计收操作符
		 * 代价而不计收 cpu_tuple_cost，因为 SetOp 不执行过滤条件检查或投影。
		 */
		pathnode->path.total_cost += cpu_operator_cost * outputRows;
	}
	else
	{
		Size		hashtablesize;

		/*
		 * 在哈希模式下，我们必须读完所有输入才能输出任何内容。同时计收比较代价
		 * 以表示哈希表查找的代价。
		 */
		pathnode->path.startup_cost =
			leftpath->total_cost + rightpath->total_cost +
			cpu_operator_cost * (leftpath->rows + rightpath->rows) * list_length(groupList);
		pathnode->path.total_cost = pathnode->path.startup_cost;

		/*
		 * 还要对每个提取出的元组计收少量代价。与 cost_sort 一样，仅计收操作符
		 * 代价而不计收 cpu_tuple_cost，因为 SetOp 不执行过滤条件检查或投影。
		 */
		pathnode->path.total_cost += cpu_operator_cost * outputRows;

		/*
		 * 如果 enable_hashagg 关闭，则将该路径标记为禁用。虽然它并非严格意义上的
		 * HashAgg 节点，但似乎足够相似，值得让该开关控制它。
		 */
		if (!enable_hashagg)
			pathnode->path.disabled_nodes++;

		/*
		 * 如果哈希表看起来无法装入 hash_mem，也予以禁用。（注意：相等时也拒绝，
		 * 以确保无论 hash_mem 限制如何，SIZE_MAX 的估算值都会禁用哈希。）
		 */
		hashtablesize = EstimateSetOpHashTableSpace(numGroups,
													leftpath->pathtarget->width);
		if (hashtablesize >= get_hash_memory_limit())
			pathnode->path.disabled_nodes++;
	}
	pathnode->path.rows = outputRows;

	return pathnode;
}

/*
 * create_recursiveunion_path
 * 	  创建表示递归 UNION 节点的路径节点
 *
 * "rel" 是与结果关联的父关系
 * "leftpath" 是非递归项的数据来源
 * "rightpath" 是递归项的数据来源
 * "target" 是待计算的 PathTarget
 * "distinctList" 是表示分组的 SortGroupClause 列表
 * "wtParam" 是表示工作表的 Param 的 ID
 * "numGroups" 是估算的分组数
 *
 * 对于递归 UNION ALL，distinctList 为空且 numGroups 为零
 */
RecursiveUnionPath *
create_recursiveunion_path(PlannerInfo *root,
						   RelOptInfo *rel,
						   Path *leftpath,
						   Path *rightpath,
						   PathTarget *target,
						   List *distinctList,
						   int wtParam,
						   double numGroups)
{
	RecursiveUnionPath *pathnode = makeNode(RecursiveUnionPath);

	pathnode->path.pathtype = T_RecursiveUnion;
	pathnode->path.parent = rel;
	pathnode->path.pathtarget = target;
	/* 目前假定我们位于所有连接之上，因此无参数化 */
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		leftpath->parallel_safe && rightpath->parallel_safe;
	/* 做法有些粗糙，但暂且像连接那样处理： */
	pathnode->path.parallel_workers = leftpath->parallel_workers;
	/* RecursiveUnion 的结果始终无序 */
	pathnode->path.pathkeys = NIL;

	pathnode->leftpath = leftpath;
	pathnode->rightpath = rightpath;
	pathnode->distinctList = distinctList;
	pathnode->wtParam = wtParam;
	pathnode->numGroups = numGroups;

	cost_recursive_union(&pathnode->path, leftpath, rightpath);

	return pathnode;
}

/*
 * create_lockrows_path
 * 	  创建表示获取行锁的路径节点
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "rowMarks" 是 PlanRowMark 列表
 * "epqParam" 是用于 EvalPlanQual 重新求值的 Param 的 ID
 */
LockRowsPath *
create_lockrows_path(PlannerInfo *root, RelOptInfo *rel,
					 Path *subpath, List *rowMarks, int epqParam)
{
	LockRowsPath *pathnode = makeNode(LockRowsPath);

	pathnode->path.pathtype = T_LockRows;
	pathnode->path.parent = rel;
	/* LockRows 不执行投影，因此使用源路径的 pathtarget */
	pathnode->path.pathtarget = subpath->pathtarget;
	/* 目前假定我们位于所有连接之上，因此无参数化 */
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = false;
	pathnode->path.parallel_workers = 0;
	pathnode->path.rows = subpath->rows;

	/*
	 * 不能假设结果有序，因为加锁可能导致排序键列被替换为新值。
	 */
	pathnode->path.pathkeys = NIL;

	pathnode->subpath = subpath;
	pathnode->rowMarks = rowMarks;
	pathnode->epqParam = epqParam;

	/*
	 * 我们应该为行加锁和可能的重新获取计收一些额外代价，但很难说该计收多少。
	 * 目前使用每行 cpu_tuple_cost。
	 */
	pathnode->path.disabled_nodes = subpath->disabled_nodes;
	pathnode->path.startup_cost = subpath->startup_cost;
	pathnode->path.total_cost = subpath->total_cost +
		cpu_tuple_cost * subpath->rows;

	return pathnode;
}

/*
 * create_modifytable_path
 * 	  创建表示执行 INSERT/UPDATE/DELETE/MERGE 修改的路径节点
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是生成源数据的 Path
 * "operation" 是操作类型
 * "canSetTag" 在需要设置命令标签/es_processed 时为 true
 * "nominalRelation" 是供 EXPLAIN 使用的父 RT 索引
 * "rootRelation" 是分区表/继承表的根 RTI，若无则为 0
 * "resultRelations" 是目标关系实际 RT 索引的整数列表
 * "updateColnosLists" 是 UPDATE 目标列号列表的列表（每个关系一个子列表）；
 * 		如果不是 UPDATE 则为 NIL
 * "withCheckOptionLists" 是 WCO 列表的列表（每个关系一个）
 * "returningLists" 是 RETURNING tlist 的列表（每个关系一个）
 * "rowMarks" 是 PlanRowMark 列表（仅限非锁定行标记）
 * "onconflict" 是 ON CONFLICT 子句，或为 NULL
 * "epqParam" 是用于 EvalPlanQual 重新求值的 Param 的 ID
 * "mergeActionLists" 是 MERGE 动作列表的列表（每个关系一个）
 * "mergeJoinConditions" 是 MERGE 连接条件的列表（每个关系一个）
 */
ModifyTablePath *
create_modifytable_path(PlannerInfo *root, RelOptInfo *rel,
						Path *subpath,
						CmdType operation, bool canSetTag,
						Index nominalRelation, Index rootRelation,
						List *resultRelations,
						List *updateColnosLists,
						List *withCheckOptionLists, List *returningLists,
						List *rowMarks, OnConflictExpr *onconflict,
						List *mergeActionLists, List *mergeJoinConditions,
						int epqParam)
{
	ModifyTablePath *pathnode = makeNode(ModifyTablePath);

	Assert(operation == CMD_MERGE ||
		   (operation == CMD_UPDATE ?
			list_length(resultRelations) == list_length(updateColnosLists) :
			updateColnosLists == NIL));
	Assert(withCheckOptionLists == NIL ||
		   list_length(resultRelations) == list_length(withCheckOptionLists));
	Assert(returningLists == NIL ||
		   list_length(resultRelations) == list_length(returningLists));

	pathnode->path.pathtype = T_ModifyTable;
	pathnode->path.parent = rel;
	/* pathtarget 并不重要，只需使其最低限度有效 */
	pathnode->path.pathtarget = rel->reltarget;
	/* 目前假定我们位于所有连接之上，因此无参数化 */
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = false;
	pathnode->path.parallel_workers = 0;
	pathnode->path.pathkeys = NIL;

	/*
	 * 按子路径的代价和行数计算代价与行数（如果有 RETURNING）
	 *
	 * 目前，我们不对实际的表修改工作、WITH CHECK OPTION 或 RETURNING 表达式
	 * （如有）计收任何额外代价。这样做也只是门面功夫，因为 ModifyTable 始终是
	 * 顶层节点，代价不可能改变任何更高层的规划选择。不过将来某天我们也许会
	 * 让它看起来更合理一些。
	 */
	pathnode->path.disabled_nodes = subpath->disabled_nodes;
	pathnode->path.startup_cost = subpath->startup_cost;
	pathnode->path.total_cost = subpath->total_cost;
	if (returningLists != NIL)
	{
		pathnode->path.rows = subpath->rows;

		/*
		 * 将宽度设为匹配子路径输出。XXX 这完全不对：我们应该返回 RETURNING tlist
		 * 宽度的平均值。但这是历史行为，改进它是留待他日的任务。（同样，这主要是
		 * 门面功夫。）
		 */
		pathnode->path.pathtarget->width = subpath->pathtarget->width;
	}
	else
	{
		pathnode->path.rows = 0;
		pathnode->path.pathtarget->width = 0;
	}

	pathnode->subpath = subpath;
	pathnode->operation = operation;
	pathnode->canSetTag = canSetTag;
	pathnode->nominalRelation = nominalRelation;
	pathnode->rootRelation = rootRelation;
	pathnode->resultRelations = resultRelations;
	pathnode->updateColnosLists = updateColnosLists;
	pathnode->withCheckOptionLists = withCheckOptionLists;
	pathnode->returningLists = returningLists;
	pathnode->rowMarks = rowMarks;
	pathnode->onconflict = onconflict;
	pathnode->epqParam = epqParam;
	pathnode->mergeActionLists = mergeActionLists;
	pathnode->mergeJoinConditions = mergeJoinConditions;

	return pathnode;
}

/*
 * create_limit_path
 * 	  创建表示执行 LIMIT/OFFSET 的路径节点
 *
 * 除了提供实际的 OFFSET 和 LIMIT 表达式外，调用方还必须提供它们的值估算
 * 以用于代价计算。估算值由 preprocess_limit() 计算，即 0 表示不存在该
 * 子句，-1 表示存在但无法估算其值。
 *
 * "rel" 是与结果关联的父关系
 * "subpath" 是表示数据来源的路径
 * "limitOffset" 是实际的 OFFSET 表达式，或为 NULL
 * "limitCount" 是实际的 LIMIT 表达式，或为 NULL
 * "offset_est" 是 OFFSET 表达式的估算值
 * "count_est" 是 LIMIT 表达式的估算值
 */
LimitPath *
create_limit_path(PlannerInfo *root, RelOptInfo *rel,
				  Path *subpath,
				  Node *limitOffset, Node *limitCount,
				  LimitOption limitOption,
				  int64 offset_est, int64 count_est)
{
	LimitPath  *pathnode = makeNode(LimitPath);

	pathnode->path.pathtype = T_Limit;
	pathnode->path.parent = rel;
	/* Limit 不执行投影，因此使用源路径的 pathtarget */
	pathnode->path.pathtarget = subpath->pathtarget;
	/* 目前假定我们位于所有连接之上，因此无参数化 */
	pathnode->path.param_info = NULL;
	pathnode->path.parallel_aware = false;
	pathnode->path.parallel_safe = rel->consider_parallel &&
		subpath->parallel_safe;
	pathnode->path.parallel_workers = subpath->parallel_workers;
	pathnode->path.rows = subpath->rows;
	pathnode->path.disabled_nodes = subpath->disabled_nodes;
	pathnode->path.startup_cost = subpath->startup_cost;
	pathnode->path.total_cost = subpath->total_cost;
	pathnode->path.pathkeys = subpath->pathkeys;
	pathnode->subpath = subpath;
	pathnode->limitOffset = limitOffset;
	pathnode->limitCount = limitCount;
	pathnode->limitOption = limitOption;

	/*
	 * 根据 offset/limit 调整输出行数和代价。
	 */
	adjust_limit_rows_costs(&pathnode->path.rows,
							&pathnode->path.startup_cost,
							&pathnode->path.total_cost,
							offset_est, count_est);

	return pathnode;
}

/*
 * adjust_limit_rows_costs
 * 	  根据 offset/limit 调整 LimitPath 节点的大小和代价估算。
 *
 * 如果我们位于顶层，这只是外观问题，但如果正在构建子查询，向外部规划器
 * 报告正确的信息就很重要。
 *
 * 当无法估算 offset 或 count 时，使用子路径输出估算行数的 10%。
 *
 * XXX 我们不费事将 offset/limit 表达式本身的求值代价加到路径代价中。理论上
 * 应该加上，但大多数情况下这些表达式是平凡的，不值得这么麻烦。
 */
void
adjust_limit_rows_costs(double *rows,	/* 输入/输出参数 */
						Cost *startup_cost, /* 输入/输出参数 */
						Cost *total_cost,	/* 输入/输出参数 */
						int64 offset_est,
						int64 count_est)
{
	double		input_rows = *rows;
	Cost		input_startup_cost = *startup_cost;
	Cost		input_total_cost = *total_cost;

	if (offset_est != 0)
	{
		double		offset_rows;

		if (offset_est > 0)
			offset_rows = (double) offset_est;
		else
			offset_rows = clamp_row_est(input_rows * 0.10);
		if (offset_rows > *rows)
			offset_rows = *rows;
		if (input_rows > 0)
			*startup_cost +=
				(input_total_cost - input_startup_cost)
				* offset_rows / input_rows;
		*rows -= offset_rows;
		if (*rows < 1)
			*rows = 1;
	}

	if (count_est != 0)
	{
		double		count_rows;

		if (count_est > 0)
			count_rows = (double) count_est;
		else
			count_rows = clamp_row_est(input_rows * 0.10);
		if (count_rows > *rows)
			count_rows = *rows;
		if (input_rows > 0)
			*total_cost = *startup_cost +
				(input_total_cost - input_startup_cost)
				* count_rows / input_rows;
		*rows = count_rows;
		if (*rows < 1)
			*rows = 1;
	}
}


/*
 * reparameterize_path
 * 		尝试修改 Path 使其具有更大程度的参数化
 *
 * 我们用它来尝试将追加关系的所有子路径统一到同一参数化层级，确保它们都
 * 强制执行同一组连接过滤条件（从而该参数化可以归属到由这些路径构建的追加
 * 路径）。目前这里仅支持少数几种路径类型，不过可以按需添加更多。如果无法
 * 重新参数化给定路径，则返回 NULL。
 *
 * 注意：我们刻意不将创建的路径传递给 add_path()；它可能会以代价劣于原
 * 路径为由尝试删除它们，而我们不希望这样。此处创建的路径未必具有通用
 * 用途，但作为追加路径的成员可能很有用。
 */
Path *
reparameterize_path(PlannerInfo *root, Path *path,
					Relids required_outer,
					double loop_count)
{
	RelOptInfo *rel = path->parent;

	/* 只能增加而不能减少路径的参数化程度 */
	if (!bms_is_subset(PATH_REQ_OUTER(path), required_outer))
		return NULL;
	switch (path->pathtype)
	{
		case T_SeqScan:
			return create_seqscan_path(root, rel, required_outer, 0);
		case T_SampleScan:
			return create_samplescan_path(root, rel, required_outer);
		case T_IndexScan:
		case T_IndexOnlyScan:
			{
				IndexPath  *ipath = (IndexPath *) path;
				IndexPath  *newpath = makeNode(IndexPath);

				/*
				 * 我们不能直接使用 create_index_path，也不想这样做，因为它会重新计算
				 * indexqual 条件，那是浪费工作。这里我们稍微变通一下：浅拷贝该路径节点，
				 * 修改其 param_info，并重新估算代价。
				 */
				memcpy(newpath, ipath, sizeof(IndexPath));
				newpath->path.param_info =
					get_baserel_parampathinfo(root, rel, required_outer);
				cost_index(newpath, root, loop_count, false);
				return (Path *) newpath;
			}
		case T_BitmapHeapScan:
			{
				BitmapHeapPath *bpath = (BitmapHeapPath *) path;

				return (Path *) create_bitmap_heap_path(root,
														rel,
														bpath->bitmapqual,
														required_outer,
														loop_count, 0);
			}
		case T_SubqueryScan:
			{
				SubqueryScanPath *spath = (SubqueryScanPath *) path;
				Path	   *subpath = spath->subpath;
				bool		trivial_pathtarget;

				/*
				 * 如果现有节点的额外代价为零，我们一定判定其目标是平凡的。（反之不成立，
				 * 因为它可能具有平凡的目标但带有要强制执行的过滤条件；但那种情况下新节点
				 * 也同样如此，所以这里得到什么答案都无所谓。）
				 */
				trivial_pathtarget =
					(subpath->total_cost == spath->path.total_cost);

				return (Path *) create_subqueryscan_path(root,
														 rel,
														 subpath,
														 trivial_pathtarget,
														 spath->path.pathkeys,
														 required_outer);
			}
		case T_Result:
			/* 仅支持 RTE_RESULT 扫描路径 */
			if (IsA(path, Path))
				return create_resultscan_path(root, rel, required_outer);
			break;
		case T_Append:
			{
				AppendPath *apath = (AppendPath *) path;
				AppendPathInput new_append = {0};
				int			i;
				ListCell   *lc;

				new_append.child_append_relid_sets = apath->child_append_relid_sets;

				/* 重新参数化子节点 */
				i = 0;
				foreach(lc, apath->subpaths)
				{
					Path	   *spath = (Path *) lfirst(lc);

					spath = reparameterize_path(root, spath,
												required_outer,
												loop_count);
					if (spath == NULL)
						return NULL;
					/* 我们必须重新拆分常规路径和部分路径 */
					if (i < apath->first_partial_path)
						new_append.subpaths = lappend(new_append.subpaths, spath);
					else
						new_append.partial_subpaths = lappend(new_append.partial_subpaths, spath);
					i++;
				}
				return (Path *)
					create_append_path(root, rel, new_append,
									   apath->path.pathkeys, required_outer,
									   apath->path.parallel_workers,
									   apath->path.parallel_aware,
									   -1);
			}
		case T_Material:
			{
				MaterialPath *mpath = (MaterialPath *) path;
				Path	   *spath = mpath->subpath;
				bool		enabled;

				spath = reparameterize_path(root, spath,
											required_outer,
											loop_count);
				if (spath == NULL)
					return NULL;
				enabled =
					(mpath->path.disabled_nodes <= spath->disabled_nodes);
				return (Path *) create_material_path(rel, spath, enabled);
			}
		case T_Memoize:
			{
				MemoizePath *mpath = (MemoizePath *) path;
				Path	   *spath = mpath->subpath;

				spath = reparameterize_path(root, spath,
											required_outer,
											loop_count);
				if (spath == NULL)
					return NULL;
				return (Path *) create_memoize_path(root, rel,
													spath,
													mpath->param_exprs,
													mpath->hash_operators,
													mpath->singlerow,
													mpath->binary_mode,
													mpath->est_calls);
			}
		default:
			break;
	}
	return NULL;
}

/*
 * reparameterize_path_by_child
 * 		给定由给定子关系的父关系参数化的路径，将该路径转换为由该子关系参数化。
 *
 * 路径中的大多数字段保持不变，但任何表达式都必须调整以引用正确的 varno，
 * 任何子路径都必须递归重新参数化。引用特定 relid 的其他字段也需要调整。
 *
 * 代价、行数、宽度和并行路径属性取决于 path->parent，而它在转换期间不会
 * 变化，因此我们无需修改这些属性。
 *
 * 目前这里仅支持少数几种路径类型，不过可以按需添加更多。如果无法重新
 * 参数化给定路径，则返回 NULL。
 *
 * 注意此函数可能会修改引用的 RangeTblEntry、RelOptInfo 和 IndexOptInfo
 * 以及 Path 结构体。因此，只有在 create_plan() 期间（此时我们已为每个
 * RangeTblEntry/RelOptInfo/IndexOptInfo 最终选定要使用的 Path）调用它
 * 才是安全的。
 *
 * 请使此代码与 path_is_reparameterizable_by_child() 保持同步！
 */
Path *
reparameterize_path_by_child(PlannerInfo *root, Path *path,
							 RelOptInfo *child_rel)
{
	Path	   *new_path;
	ParamPathInfo *new_ppi;
	ParamPathInfo *old_ppi;
	Relids		required_outer;

#define ADJUST_CHILD_ATTRS(node) \
	((node) = (void *) adjust_appendrel_attrs_multilevel(root, \
														 (Node *) (node), \
														 child_rel, \
														 child_rel->top_parent))

#define REPARAMETERIZE_CHILD_PATH(path) \
do { \
	(path) = reparameterize_path_by_child(root, (path), child_rel); \
	if ((path) == NULL) \
		return NULL; \
} while(0)

#define REPARAMETERIZE_CHILD_PATH_LIST(pathlist) \
do { \
	if ((pathlist) != NIL) \
	{ \
		(pathlist) = reparameterize_pathlist_by_child(root, (pathlist), \
													  child_rel); \
		if ((pathlist) == NIL) \
			return NULL; \
	} \
} while(0)

	/*
	 * 如果该路径不是由给定关系的父关系参数化的，则无需重新参数化。
	 */
	if (!path->param_info ||
		!bms_overlap(PATH_REQ_OUTER(path), child_rel->top_parent_relids))
		return path;

	/*
	 * 如果可能，重新参数化给定路径。
	 *
	 * 此函数目前仅应用于正在被按分区连接代码分区的嵌套循环连接的内侧。因此，
	 * 我们只需支持在该上下文中可能出现的路径类型。（特别是，支持已排序路径
	 * 类型将是代码和计算周期的浪费：即使在这里转换了它们，它们在随后的代价
	 * 比较中也会落败。）如果确实遇到不支持的路径类型，那只意味着我们无法
	 * 使用该路径类型生成按分区连接计划。
	 */
	switch (nodeTag(path))
	{
		case T_Path:
			new_path = path;
			ADJUST_CHILD_ATTRS(new_path->parent->baserestrictinfo);
			if (path->pathtype == T_SampleScan)
			{
				Index		scan_relid = path->parent->relid;
				RangeTblEntry *rte;

				/* 它应该是一个带有 tablesample 子句的基表关系…… */
				Assert(scan_relid > 0);
				rte = planner_rt_fetch(scan_relid, root);
				Assert(rte->rtekind == RTE_RELATION);
				Assert(rte->tablesample != NULL);

				ADJUST_CHILD_ATTRS(rte->tablesample);
			}
			break;

		case T_IndexPath:
			{
				IndexPath  *ipath = (IndexPath *) path;

				ADJUST_CHILD_ATTRS(ipath->indexinfo->indrestrictinfo);
				ADJUST_CHILD_ATTRS(ipath->indexclauses);
				new_path = (Path *) ipath;
			}
			break;

		case T_BitmapHeapPath:
			{
				BitmapHeapPath *bhpath = (BitmapHeapPath *) path;

				ADJUST_CHILD_ATTRS(bhpath->path.parent->baserestrictinfo);
				REPARAMETERIZE_CHILD_PATH(bhpath->bitmapqual);
				new_path = (Path *) bhpath;
			}
			break;

		case T_BitmapAndPath:
			{
				BitmapAndPath *bapath = (BitmapAndPath *) path;

				REPARAMETERIZE_CHILD_PATH_LIST(bapath->bitmapquals);
				new_path = (Path *) bapath;
			}
			break;

		case T_BitmapOrPath:
			{
				BitmapOrPath *bopath = (BitmapOrPath *) path;

				REPARAMETERIZE_CHILD_PATH_LIST(bopath->bitmapquals);
				new_path = (Path *) bopath;
			}
			break;

		case T_ForeignPath:
			{
				ForeignPath *fpath = (ForeignPath *) path;
				ReparameterizeForeignPathByChild_function rfpc_func;

				ADJUST_CHILD_ATTRS(fpath->path.parent->baserestrictinfo);
				if (fpath->fdw_outerpath)
					REPARAMETERIZE_CHILD_PATH(fpath->fdw_outerpath);
				if (fpath->fdw_restrictinfo)
					ADJUST_CHILD_ATTRS(fpath->fdw_restrictinfo);

				/* 如有需要，移交给 FDW。 */
				rfpc_func =
					path->parent->fdwroutine->ReparameterizeForeignPathByChild;
				if (rfpc_func)
					fpath->fdw_private = rfpc_func(root, fpath->fdw_private,
												   child_rel);
				new_path = (Path *) fpath;
			}
			break;

		case T_CustomPath:
			{
				CustomPath *cpath = (CustomPath *) path;

				ADJUST_CHILD_ATTRS(cpath->path.parent->baserestrictinfo);
				REPARAMETERIZE_CHILD_PATH_LIST(cpath->custom_paths);
				if (cpath->custom_restrictinfo)
					ADJUST_CHILD_ATTRS(cpath->custom_restrictinfo);
				if (cpath->methods &&
					cpath->methods->ReparameterizeCustomPathByChild)
					cpath->custom_private =
						cpath->methods->ReparameterizeCustomPathByChild(root,
																		cpath->custom_private,
																		child_rel);
				new_path = (Path *) cpath;
			}
			break;

		case T_NestPath:
			{
				NestPath   *npath = (NestPath *) path;
				JoinPath   *jpath = (JoinPath *) npath;

				REPARAMETERIZE_CHILD_PATH(jpath->outerjoinpath);
				REPARAMETERIZE_CHILD_PATH(jpath->innerjoinpath);
				ADJUST_CHILD_ATTRS(jpath->joinrestrictinfo);
				new_path = (Path *) npath;
			}
			break;

		case T_MergePath:
			{
				MergePath  *mpath = (MergePath *) path;
				JoinPath   *jpath = (JoinPath *) mpath;

				REPARAMETERIZE_CHILD_PATH(jpath->outerjoinpath);
				REPARAMETERIZE_CHILD_PATH(jpath->innerjoinpath);
				ADJUST_CHILD_ATTRS(jpath->joinrestrictinfo);
				ADJUST_CHILD_ATTRS(mpath->path_mergeclauses);
				new_path = (Path *) mpath;
			}
			break;

		case T_HashPath:
			{
				HashPath   *hpath = (HashPath *) path;
				JoinPath   *jpath = (JoinPath *) hpath;

				REPARAMETERIZE_CHILD_PATH(jpath->outerjoinpath);
				REPARAMETERIZE_CHILD_PATH(jpath->innerjoinpath);
				ADJUST_CHILD_ATTRS(jpath->joinrestrictinfo);
				ADJUST_CHILD_ATTRS(hpath->path_hashclauses);
				new_path = (Path *) hpath;
			}
			break;

		case T_AppendPath:
			{
				AppendPath *apath = (AppendPath *) path;

				REPARAMETERIZE_CHILD_PATH_LIST(apath->subpaths);
				new_path = (Path *) apath;
			}
			break;

		case T_MaterialPath:
			{
				MaterialPath *mpath = (MaterialPath *) path;

				REPARAMETERIZE_CHILD_PATH(mpath->subpath);
				new_path = (Path *) mpath;
			}
			break;

		case T_MemoizePath:
			{
				MemoizePath *mpath = (MemoizePath *) path;

				REPARAMETERIZE_CHILD_PATH(mpath->subpath);
				ADJUST_CHILD_ATTRS(mpath->param_exprs);
				new_path = (Path *) mpath;
			}
			break;

		case T_GatherPath:
			{
				GatherPath *gpath = (GatherPath *) path;

				REPARAMETERIZE_CHILD_PATH(gpath->subpath);
				new_path = (Path *) gpath;
			}
			break;

		default:
			/* 我们不知道如何重新参数化该路径。 */
			return NULL;
	}

	/*
	 * 调整引用最顶层父关系的参数化信息。最顶层父关系可能与给定子关系相隔
	 * 多个层级，因此使用多层级表达式调整例程。
	 */
	old_ppi = new_path->param_info;
	required_outer =
		adjust_child_relids_multilevel(root, old_ppi->ppi_req_outer,
									   child_rel,
									   child_rel->top_parent);

	/* 如果已经存在针对该参数化的 PPI，直接返回它 */
	new_ppi = find_param_path_info(new_path->parent, required_outer);

	/*
	 * 如果不存在，则构建一个新的并将其链接到 PPI 列表中。出于与
	 * mark_dummy_rel() 中解释的相同原因，在与给定 RelOptInfo 相同的内存上下文
	 * 中分配新 PPI。
	 */
	if (new_ppi == NULL)
	{
		MemoryContext oldcontext;
		RelOptInfo *rel = path->parent;

		oldcontext = MemoryContextSwitchTo(GetMemoryChunkContext(rel));

		new_ppi = makeNode(ParamPathInfo);
		new_ppi->ppi_req_outer = bms_copy(required_outer);
		new_ppi->ppi_rows = old_ppi->ppi_rows;
		new_ppi->ppi_clauses = old_ppi->ppi_clauses;
		ADJUST_CHILD_ATTRS(new_ppi->ppi_clauses);
		new_ppi->ppi_serials = bms_copy(old_ppi->ppi_serials);
		rel->ppilist = lappend(rel->ppilist, new_ppi);

		MemoryContextSwitchTo(oldcontext);
	}
	bms_free(required_outer);

	new_path->param_info = new_ppi;

	/*
	 * 如果外关系的父关系在目标列表中被引用，则调整路径目标。当仅外关系的父
	 * 关系在该关系中被横向（LATERAL）引用时，可能会发生这种情况。
	 */
	if (bms_overlap(path->parent->lateral_relids,
					child_rel->top_parent_relids))
	{
		new_path->pathtarget = copy_pathtarget(new_path->pathtarget);
		ADJUST_CHILD_ATTRS(new_path->pathtarget->exprs);
	}

	return new_path;
}

/*
 * path_is_reparameterizable_by_child
 * 		给定由给定子关系的父关系参数化的路径，查看它是否可以转换为由该子关系
 * 		参数化。
 *
 * 当且仅当 reparameterize_path_by_child() 在此路径上能够成功时，此函数才
 * 必须返回 true。目前，只需验证该路径及其所有子路径（如有）都属于该函数
 * 处理的类型即可。不过，非参数化的子路径可以忽略，因为它们不需要转换。
 */
bool
path_is_reparameterizable_by_child(Path *path, RelOptInfo *child_rel)
{
#define REJECT_IF_PATH_NOT_REPARAMETERIZABLE(path) \
do { \
	if (!path_is_reparameterizable_by_child(path, child_rel)) \
		return false; \
} while(0)

#define REJECT_IF_PATH_LIST_NOT_REPARAMETERIZABLE(pathlist) \
do { \
	if (!pathlist_is_reparameterizable_by_child(pathlist, child_rel)) \
		return false; \
} while(0)

	/*
	 * 如果该路径不是由给定关系的父关系参数化的，则无需重新参数化。
	 */
	if (!path->param_info ||
		!bms_overlap(PATH_REQ_OUTER(path), child_rel->top_parent_relids))
		return true;

	/*
	 * 检查该路径类型是否是 reparameterize_path_by_child() 能够处理的类型，并
	 * 递归检查子路径。
	 */
	switch (nodeTag(path))
	{
		case T_Path:
		case T_IndexPath:
			break;

		case T_BitmapHeapPath:
			{
				BitmapHeapPath *bhpath = (BitmapHeapPath *) path;

				REJECT_IF_PATH_NOT_REPARAMETERIZABLE(bhpath->bitmapqual);
			}
			break;

		case T_BitmapAndPath:
			{
				BitmapAndPath *bapath = (BitmapAndPath *) path;

				REJECT_IF_PATH_LIST_NOT_REPARAMETERIZABLE(bapath->bitmapquals);
			}
			break;

		case T_BitmapOrPath:
			{
				BitmapOrPath *bopath = (BitmapOrPath *) path;

				REJECT_IF_PATH_LIST_NOT_REPARAMETERIZABLE(bopath->bitmapquals);
			}
			break;

		case T_ForeignPath:
			{
				ForeignPath *fpath = (ForeignPath *) path;

				if (fpath->fdw_outerpath)
					REJECT_IF_PATH_NOT_REPARAMETERIZABLE(fpath->fdw_outerpath);
			}
			break;

		case T_CustomPath:
			{
				CustomPath *cpath = (CustomPath *) path;

				REJECT_IF_PATH_LIST_NOT_REPARAMETERIZABLE(cpath->custom_paths);
			}
			break;

		case T_NestPath:
		case T_MergePath:
		case T_HashPath:
			{
				JoinPath   *jpath = (JoinPath *) path;

				REJECT_IF_PATH_NOT_REPARAMETERIZABLE(jpath->outerjoinpath);
				REJECT_IF_PATH_NOT_REPARAMETERIZABLE(jpath->innerjoinpath);
			}
			break;

		case T_AppendPath:
			{
				AppendPath *apath = (AppendPath *) path;

				REJECT_IF_PATH_LIST_NOT_REPARAMETERIZABLE(apath->subpaths);
			}
			break;

		case T_MaterialPath:
			{
				MaterialPath *mpath = (MaterialPath *) path;

				REJECT_IF_PATH_NOT_REPARAMETERIZABLE(mpath->subpath);
			}
			break;

		case T_MemoizePath:
			{
				MemoizePath *mpath = (MemoizePath *) path;

				REJECT_IF_PATH_NOT_REPARAMETERIZABLE(mpath->subpath);
			}
			break;

		case T_GatherPath:
			{
				GatherPath *gpath = (GatherPath *) path;

				REJECT_IF_PATH_NOT_REPARAMETERIZABLE(gpath->subpath);
			}
			break;

		default:
			/* 我们不知道如何重新参数化该路径。 */
			return false;
	}

	return true;
}

/*
 * reparameterize_pathlist_by_child
 * 		辅助函数，用于按给定子关系重新参数化路径列表。
 *
 * 返回 NIL 表示失败，因此 pathlist 最好不要为 NIL。
 */
static List *
reparameterize_pathlist_by_child(PlannerInfo *root,
								 List *pathlist,
								 RelOptInfo *child_rel)
{
	ListCell   *lc;
	List	   *result = NIL;

	foreach(lc, pathlist)
	{
		Path	   *path = reparameterize_path_by_child(root, lfirst(lc),
														child_rel);

		if (path == NULL)
		{
			list_free(result);
			return NIL;
		}

		result = lappend(result, path);
	}

	return result;
}

/*
 * pathlist_is_reparameterizable_by_child
 * 		辅助函数，用于检查路径列表是否可以重新参数化。
 */
static bool
pathlist_is_reparameterizable_by_child(List *pathlist, RelOptInfo *child_rel)
{
	ListCell   *lc;

	foreach(lc, pathlist)
	{
		Path	   *path = (Path *) lfirst(lc);

		if (!path_is_reparameterizable_by_child(path, child_rel))
			return false;
	}

	return true;
}
