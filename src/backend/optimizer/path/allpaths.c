/*-------------------------------------------------------------------------
 *
 * allpaths.c
 * 	  用于查找处理查询的可能搜索路径的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/path/allpaths.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include <limits.h>
#include <math.h>

#include "access/sysattr.h"
#include "access/tsmapi.h"
#include "catalog/pg_class.h"
#include "catalog/pg_operator.h"
#include "catalog/pg_proc.h"
#include "foreign/fdwapi.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "nodes/supportnodes.h"
#ifdef OPTIMIZER_DEBUG
#include "nodes/print.h"
#endif
#include "optimizer/appendinfo.h"
#include "optimizer/clauses.h"
#include "optimizer/cost.h"
#include "optimizer/geqo.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/plancat.h"
#include "optimizer/planner.h"
#include "optimizer/prep.h"
#include "optimizer/tlist.h"
#include "parser/parse_clause.h"
#include "parser/parsetree.h"
#include "partitioning/partbounds.h"
#include "port/pg_bitutils.h"
#include "rewrite/rewriteManip.h"
#include "utils/lsyscache.h"
#include "utils/selfuncs.h"


/* pushdown_safety_info.unsafeFlags 的位掩码标志 */
#define UNSAFE_HAS_VOLATILE_FUNC		(1 << 0)
#define UNSAFE_HAS_SET_FUNC				(1 << 1)
#define UNSAFE_NOTIN_DISTINCTON_CLAUSE	(1 << 2)
#define UNSAFE_NOTIN_PARTITIONBY_CLAUSE	(1 << 3)
#define UNSAFE_TYPE_MISMATCH			(1 << 4)

/* subquery_is_pushdown_safe 的结果 */
typedef struct pushdown_safety_info
{
	unsigned char *unsafeFlags; /* 表示该目标列表列对于过滤条件下推不安全的原因的位掩码；
 * 如果没有原因，则为 0。 */
	bool		unsafeVolatile; /* 不要下推易变（volatile）过滤条件 */
	bool		unsafeLeaky;	/* 不要下推泄漏（leaky）过滤条件 */
} pushdown_safety_info;

/* qual_is_pushdown_safe 的返回类型 */
typedef enum pushdown_safe_type
{
	PUSHDOWN_UNSAFE,			/* 将过滤条件下推到子查询不安全 */
	PUSHDOWN_SAFE,				/* 将过滤条件下推到子查询是安全的 */
	PUSHDOWN_WINDOWCLAUSE_RUNCOND,	/* 不安全，但或许可以作为 WindowClause
 * 的运行条件（run condition） */
} pushdown_safe_type;

/* 这些参数由 GUC 设置 */
bool		enable_geqo = false;	/* 以防 GUC 未设置该参数 */
bool		enable_eager_aggregate = true;
int			geqo_threshold;
double		min_eager_agg_group_size;
int			min_parallel_table_scan_size;
int			min_parallel_index_scan_size;

/* 供插件在 set_rel_pathlist() 中获取控制权的钩子 */
set_rel_pathlist_hook_type set_rel_pathlist_hook = NULL;

/* 供插件替换 standard_join_search() 的钩子 */
join_search_hook_type join_search_hook = NULL;


static void set_base_rel_consider_startup(PlannerInfo *root);
static void set_base_rel_sizes(PlannerInfo *root);
static void setup_simple_grouped_rels(PlannerInfo *root);
static void set_base_rel_pathlists(PlannerInfo *root);
static void set_rel_size(PlannerInfo *root, RelOptInfo *rel,
						 Index rti, RangeTblEntry *rte);
static void set_rel_pathlist(PlannerInfo *root, RelOptInfo *rel,
							 Index rti, RangeTblEntry *rte);
static void set_plain_rel_size(PlannerInfo *root, RelOptInfo *rel,
							   RangeTblEntry *rte);
static void create_plain_partial_paths(PlannerInfo *root, RelOptInfo *rel);
static void set_rel_consider_parallel(PlannerInfo *root, RelOptInfo *rel,
									  RangeTblEntry *rte);
static void set_plain_rel_pathlist(PlannerInfo *root, RelOptInfo *rel,
								   RangeTblEntry *rte);
static void set_tablesample_rel_size(PlannerInfo *root, RelOptInfo *rel,
									 RangeTblEntry *rte);
static void set_tablesample_rel_pathlist(PlannerInfo *root, RelOptInfo *rel,
										 RangeTblEntry *rte);
static void set_foreign_size(PlannerInfo *root, RelOptInfo *rel,
							 RangeTblEntry *rte);
static void set_foreign_pathlist(PlannerInfo *root, RelOptInfo *rel,
								 RangeTblEntry *rte);
static void set_append_rel_size(PlannerInfo *root, RelOptInfo *rel,
								Index rti, RangeTblEntry *rte);
static void set_append_rel_pathlist(PlannerInfo *root, RelOptInfo *rel,
									Index rti, RangeTblEntry *rte);
static void set_grouped_rel_pathlist(PlannerInfo *root, RelOptInfo *rel);
static void generate_orderedappend_paths(PlannerInfo *root, RelOptInfo *rel,
										 List *live_childrels,
										 List *all_child_pathkeys);
static Path *get_cheapest_parameterized_child_path(PlannerInfo *root,
												   RelOptInfo *rel,
												   Relids required_outer);
static void accumulate_append_subpath(Path *path,
									  List **subpaths,
									  List **special_subpaths,
									  List **child_append_relid_sets);
static Path *get_singleton_append_subpath(Path *path,
										  List **child_append_relid_sets);
static void set_dummy_rel_pathlist(RelOptInfo *rel);
static void set_subquery_pathlist(PlannerInfo *root, RelOptInfo *rel,
								  Index rti, RangeTblEntry *rte);
static void set_function_pathlist(PlannerInfo *root, RelOptInfo *rel,
								  RangeTblEntry *rte);
static void set_values_pathlist(PlannerInfo *root, RelOptInfo *rel,
								RangeTblEntry *rte);
static void set_tablefunc_pathlist(PlannerInfo *root, RelOptInfo *rel,
								   RangeTblEntry *rte);
static void set_cte_pathlist(PlannerInfo *root, RelOptInfo *rel,
							 RangeTblEntry *rte);
static void set_namedtuplestore_pathlist(PlannerInfo *root, RelOptInfo *rel,
										 RangeTblEntry *rte);
static void set_result_pathlist(PlannerInfo *root, RelOptInfo *rel,
								RangeTblEntry *rte);
static void set_worktable_pathlist(PlannerInfo *root, RelOptInfo *rel,
								   RangeTblEntry *rte);
static RelOptInfo *make_rel_from_joinlist(PlannerInfo *root, List *joinlist);
static bool subquery_is_pushdown_safe(Query *subquery, Query *topquery,
									  pushdown_safety_info *safetyInfo);
static bool recurse_pushdown_safe(Node *setOp, Query *topquery,
								  pushdown_safety_info *safetyInfo);
static void check_output_expressions(Query *subquery,
									 pushdown_safety_info *safetyInfo);
static void compare_tlist_datatypes(List *tlist, List *colTypes,
									pushdown_safety_info *safetyInfo);
static bool targetIsInAllPartitionLists(TargetEntry *tle, Query *query);
static pushdown_safe_type qual_is_pushdown_safe(Query *subquery, Index rti,
												RestrictInfo *rinfo,
												pushdown_safety_info *safetyInfo);
static Oid	pushdown_var_grouping_eqop(Var *var, void *context);
static Oid	subquery_column_grouping_eqop(Query *subquery, AttrNumber attno);
static Oid	setop_column_grouping_eqop(Node *setop, AttrNumber attno);
static bool setop_has_grouping(Node *setop);
static void subquery_push_qual(Query *subquery,
							   RangeTblEntry *rte, Index rti, Node *qual);
static void recurse_push_qual(Node *setOp, Query *topquery,
							  RangeTblEntry *rte, Index rti, Node *qual);
static void remove_unused_subquery_outputs(Query *subquery, RelOptInfo *rel,
										   Bitmapset *extra_used_attrs);


/*
 * make_one_rel
 * 	  查找执行查询的所有可能访问路径，返回表示查询中全部基关系连接结果的
 * 	  单一关系。
 */
RelOptInfo *
make_one_rel(PlannerInfo *root, List *joinlist)
{
	RelOptInfo *rel;
	Index		rti;
	double		total_pages;

	/* 标记基关系是否关心快速启动计划 */
	set_base_rel_consider_startup(root);

	/*
	 * 计算每个基关系的规模估算以及 consider_parallel 标志。
	 */
	set_base_rel_sizes(root);

	/*
	 * 在可能的情况下，为简单关系（即基关系或 "other" 成员关系）构建分组关系。
	 */
	setup_simple_grouped_rels(root);

	/*
	 * 此时我们应当已经拥有查询中涉及的每个实际表的规模估算，并且也知道哪些表
	 * （如果有）已通过连接消除从查询中删除、通过分区剪枝被剪除，或通过约束排除
	 * 被消除。因此现在可以计算 total_table_pages。
	 *
	 * 注意这里不会重复统计 appendrel，尽管我们没有特意区分 appendrel 父关系的
	 * RelOptInfo，因为父关系的 pages = 0。
	 *
	 * XXX 如果表进行了自连接，我们会在每次出现时统计一次，这或许是不合适的……
	 * 但这一点并不完全清楚，而且在这里检测自连接比较困难，因此暂时忽略。
	 */
	total_pages = 0;
	for (rti = 1; rti < root->simple_rel_array_size; rti++)
	{
		RelOptInfo *brel = root->simple_rel_array[rti];

		/* 可能存在对应于非基关系 RTE 的空槽 */
		if (brel == NULL)
			continue;

		Assert(brel->relid == rti); /* 数组健全性检查 */

		if (IS_DUMMY_REL(brel))
			continue;

		if (IS_SIMPLE_REL(brel))
			total_pages += (double) brel->pages;
	}
	root->total_table_pages = total_pages;

	/*
	 * 为每个基关系生成访问路径。
	 */
	set_base_rel_pathlists(root);

	/*
	 * 为整个连接树生成访问路径。
	 */
	rel = make_rel_from_joinlist(root, joinlist);

	/*
	 * 结果应当连接查询中的全部且仅包含查询的基关系与外连接关系。
	 */
	Assert(bms_equal(rel->relids, root->all_query_rels));

	return rel;
}

/*
 * set_base_rel_consider_startup
 * 	  为每个基关系条目设置 consider_[param_]startup 标志。
 *
 * 目前，我们在这里只处理 consider_param_startup；因为 consider_startup 的逻辑
 * 相当简单，且对每个基关系都相同，所以我们直接让 build_simple_rel() 在一开始
 * 就正确初始化该标志。如果该逻辑以后变得更复杂，最好把它移到这里。
 */
static void
set_base_rel_consider_startup(PlannerInfo *root)
{
	/*
	 * 由于参数化路径只能用于嵌套循环连接计划的内侧，因此通常很少有必要为它们
	 * 考虑快速启动计划。不过，对于位于 SEMI 或 ANTI 连接右侧的关系，快速启动
	 * 计划可能会很有用，因为无论如何我们只关心获取一条元组。
	 *
	 * 为了尽量减少规划时间的增长，我们目前将其限制在右侧为单个基关系而非连接的
	 * 情况；完全没有为 joinrel 设置 consider_param_startup 的机制。另外我们也不
	 * 处理 appendrel。costsize.c 中嵌套循环半连接/反连接的代价规则也不考虑这类情况。
	 */
	ListCell   *lc;

	foreach(lc, root->join_info_list)
	{
		SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(lc);
		int			varno;

		if ((sjinfo->jointype == JOIN_SEMI || sjinfo->jointype == JOIN_ANTI) &&
			bms_get_singleton_member(sjinfo->syn_righthand, &varno))
		{
			RelOptInfo *rel = find_base_rel(root, varno);

			rel->consider_param_startup = true;
		}
	}
}

/*
 * set_base_rel_sizes
 * 	  为每个基关系条目设置规模估算（行数和宽度）。
 * 	  同时确定是否为基关系考虑并行路径。
 *
 * 我们在对基关系的独立一遍遍历中完成此操作，以便在生成参数化路径时行数估算
 * 已经可用，同时也确保在开始生成路径之前每个关系的 consider_parallel 标志
 * 已正确设置。
 */
static void
set_base_rel_sizes(PlannerInfo *root)
{
	Index		rti;

	for (rti = 1; rti < root->simple_rel_array_size; rti++)
	{
		RelOptInfo *rel = root->simple_rel_array[rti];
		RangeTblEntry *rte;

		/* 可能存在对应于非基关系 RTE 的空槽 */
		if (rel == NULL)
			continue;

		Assert(rel->relid == rti);	/* 数组健全性检查 */

		/* 忽略属于 "other rels" 的 RTE */
		if (rel->reloptkind != RELOPT_BASEREL)
			continue;

		rte = root->simple_rte_array[rti];

		/*
		 * 如果该查询总体上允许并行执行，则检查此关系是否特别允许并行。我们必须在
		 * set_rel_size() 之前执行此操作，因为（a）如果该关系是继承父关系，
		 * set_append_rel_size() 将使用并可能修改该关系的 consider_parallel 标志，
		 * 以及（b）对于某些 RTE 类型，set_rel_size() 会直接继续生成路径。
		 */
		if (root->glob->parallelModeOK)
			set_rel_consider_parallel(root, rel, rte);

		set_rel_size(root, rel, rti, rte);
	}
}

/*
 * setup_simple_grouped_rels
 * 	  对于每个简单关系，如果可以进行急切聚合（eager aggregation）且该关系
 * 	  能够生成分组路径，则构建一个分组简单关系。
 */
static void
setup_simple_grouped_rels(PlannerInfo *root)
{
	Index		rti;

	/*
	 * 如果没有聚合表达式或分组表达式，则无法进行急切聚合。
	 */
	if (root->agg_clause_list == NIL ||
		root->group_expr_list == NIL)
		return;

	for (rti = 1; rti < root->simple_rel_array_size; rti++)
	{
		RelOptInfo *rel = root->simple_rel_array[rti];

		/* 可能存在对应于非基关系 RTE 的空槽 */
		if (rel == NULL)
			continue;

		Assert(rel->relid == rti);	/* 数组健全性检查 */
		Assert(IS_SIMPLE_REL(rel)); /* 关系的健全性检查 */

		(void) build_simple_grouped_rel(root, rel);
	}
}

/*
 * set_base_rel_pathlists
 * 	  查找用于扫描每个基关系条目的所有可用路径。
 * 	  会考虑顺序扫描以及所有可用索引。
 * 	  每条有用的路径都会附加到其关系的 "pathlist" 字段上。
 */
static void
set_base_rel_pathlists(PlannerInfo *root)
{
	Index		rti;

	for (rti = 1; rti < root->simple_rel_array_size; rti++)
	{
		RelOptInfo *rel = root->simple_rel_array[rti];

		/* 可能存在对应于非基关系 RTE 的空槽 */
		if (rel == NULL)
			continue;

		Assert(rel->relid == rti);	/* 数组健全性检查 */

		/* 忽略属于 "other rels" 的 RTE */
		if (rel->reloptkind != RELOPT_BASEREL)
			continue;

		set_rel_pathlist(root, rel, rti, root->simple_rte_array[rti]);
	}
}

/*
 * set_rel_size
 * 	  为基关系设置规模估算
 */
static void
set_rel_size(PlannerInfo *root, RelOptInfo *rel,
			 Index rti, RangeTblEntry *rte)
{
	if (rel->reloptkind == RELOPT_BASEREL &&
		relation_excluded_by_constraints(root, rel, rte))
	{
		/*
		 * 我们已通过约束排除证明无需扫描该关系，因此为它设置一条单一的哑路径。
		 * 这里我们仅对常规基关系检查此项；如果是 otherrel，则在 set_append_rel_size()
		 * 中已经检查过约束排除。
		 *
		 * 在这种情况下，我们立即继续设置该关系的路径，而不是留给 set_rel_pathlist
		 * 处理。这是因为除了给关系赋予哑路径之外，我们没有将关系标记为哑关系的约定。
		 */
		set_dummy_rel_pathlist(rel);
	}
	else if (rte->inh)
	{
		/* 这是一个 "append relation"，按相应方式处理 */
		set_append_rel_size(root, rel, rti, rte);
	}
	else
	{
		switch (rel->rtekind)
		{
			case RTE_RELATION:
				if (rte->relkind == RELKIND_FOREIGN_TABLE)
				{
					/* 外部表 */
					set_foreign_size(root, rel, rte);
				}
				else if (rte->relkind == RELKIND_PARTITIONED_TABLE)
				{
					/*
					 * 如果要求使用 ONLY 扫描分区表，就会到达这里。在这种情况下，我们不应扫描
					 * 任何分区，因此将其标记为哑关系。
					 */
					set_dummy_rel_pathlist(rel);
				}
				else if (rte->tablesample != NULL)
				{
					/* 采样关系 */
					set_tablesample_rel_size(root, rel, rte);
				}
				else
				{
					/* 普通关系 */
					set_plain_rel_size(root, rel, rte);
				}
				break;
			case RTE_SUBQUERY:

				/*
				 * 子查询不支持在参数化路径与非参数化路径之间做选择，因此直接立即构建
				 * 其路径。
				 */
				set_subquery_pathlist(root, rel, rti, rte);
				break;
			case RTE_FUNCTION:
				set_function_size_estimates(root, rel);
				break;
			case RTE_TABLEFUNC:
				set_tablefunc_size_estimates(root, rel);
				break;
			case RTE_VALUES:
				set_values_size_estimates(root, rel);
				break;
			case RTE_CTE:

				/*
				 * CTE 不支持在参数化路径与非参数化路径之间做选择，因此直接立即构建
				 * 其路径。
				 */
				if (rte->self_reference)
					set_worktable_pathlist(root, rel, rte);
				else
					set_cte_pathlist(root, rel, rte);
				break;
			case RTE_NAMEDTUPLESTORE:
				/* 不妨直接立即构建该路径 */
				set_namedtuplestore_pathlist(root, rel, rte);
				break;
			case RTE_RESULT:
				/* 不妨直接立即构建该路径 */
				set_result_pathlist(root, rel, rte);
				break;
			default:
				elog(ERROR, "unexpected rtekind: %d", (int) rel->rtekind);
				break;
		}
	}

	/*
	 * 我们要求所有非哑关系都必须有非零的行数估算值。
	 */
	Assert(rel->rows > 0 || IS_DUMMY_REL(rel));
}

/*
 * set_rel_pathlist
 * 	  为基关系构建访问路径
 */
static void
set_rel_pathlist(PlannerInfo *root, RelOptInfo *rel,
				 Index rti, RangeTblEntry *rte)
{
	if (IS_DUMMY_REL(rel))
	{
		/* 我们已证明该关系为空，因此无需再做处理 */
	}
	else if (rte->inh)
	{
		/* 这是一个 "append relation"，按相应方式处理 */
		set_append_rel_pathlist(root, rel, rti, rte);
	}
	else
	{
		switch (rel->rtekind)
		{
			case RTE_RELATION:
				if (rte->relkind == RELKIND_FOREIGN_TABLE)
				{
					/* 外部表 */
					set_foreign_pathlist(root, rel, rte);
				}
				else if (rte->tablesample != NULL)
				{
					/* 采样关系 */
					set_tablesample_rel_pathlist(root, rel, rte);
				}
				else
				{
					/* 普通关系 */
					set_plain_rel_pathlist(root, rel, rte);
				}
				break;
			case RTE_SUBQUERY:
				/* 子查询 —— 在 set_rel_size 期间已完全处理 */
				break;
			case RTE_FUNCTION:
				/* RangeFunction */
				set_function_pathlist(root, rel, rte);
				break;
			case RTE_TABLEFUNC:
				/* 表函数 */
				set_tablefunc_pathlist(root, rel, rte);
				break;
			case RTE_VALUES:
				/* 值列表 */
				set_values_pathlist(root, rel, rte);
				break;
			case RTE_CTE:
				/* CTE 引用 —— 在 set_rel_size 期间已完全处理 */
				break;
			case RTE_NAMEDTUPLESTORE:
				/* tuplestore 引用 —— 在 set_rel_size 期间已完全处理 */
				break;
			case RTE_RESULT:
				/* 简单 Result —— 在 set_rel_size 期间已完全处理 */
				break;
			default:
				elog(ERROR, "unexpected rtekind: %d", (int) rel->rtekind);
				break;
		}
	}

	/*
	 * 允许插件对这个基关系的路径集合进行修改。它可以通过调用 add_path()
	 * 添加新路径（例如 CustomPath），或者如果支持并行感知则调用 add_partial_path()。
	 * 它也可以删除或修改核心代码添加的路径。
	 */
	if (set_rel_pathlist_hook)
		(*set_rel_pathlist_hook) (root, rel, rti, rte);

	/*
	 * 如果这是一个基关系，我们通常应当考虑汇总（gather）为它创建的任何部分路径。
	 * 我们必须在调用 set_rel_pathlist_hook 之后执行此操作，否则插件无法添加要包含在
	 * 这里的部分路径。
	 *
	 * 不过，如果这是一个继承子关系，则跳过此步骤。否则，我们最终可能会产生大量
	 * Gather 节点，每个节点都试图获取自己的工作进程池。相反，我们将在父 appendrel
	 * 上考虑汇总部分路径。
	 *
	 * 另外，如果这是最顶层的扫描/连接关系，我们会将汇总推迟到最终的扫描/连接目标列表
	 * 可用之时（参见 grouping_planner）。
	 */
	if (rel->reloptkind == RELOPT_BASEREL &&
		!bms_equal(rel->relids, root->all_query_rels))
		generate_useful_gather_paths(root, rel, false);

	/* 现在找出此关系代价最低的路径 */
	set_cheapest(rel);

	/*
	 * 如果该关系存在分组关系，则为其构建部分聚合路径。
	 *
	 * 注意这只能在为该基关系调用过 set_cheapest() 之后进行，因为我们需要它代价
	 * 最低的路径。
	 */
	set_grouped_rel_pathlist(root, rel);

#ifdef OPTIMIZER_DEBUG
	pprint(rel);
#endif
}

/*
 * set_plain_rel_size
 * 	  为普通关系（无子查询、无继承）设置规模估算
 */
static void
set_plain_rel_size(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	/*
	 * 测试该关系上任何部分索引的适用性。我们必须先执行此操作，因为部分唯一索引
	 * 可能会影响规模估算。
	 */
	check_index_predicates(root, rel);

	/* 为关系标记估算的输出行数、宽度等 */
	set_baserel_size_estimates(root, rel);
}

/*
 * 如果该关系可能从工作进程内部被扫描，则设置其 consider_parallel 标志。
 */
static void
set_rel_consider_parallel(PlannerInfo *root, RelOptInfo *rel,
						  RangeTblEntry *rte)
{
	/*
	 * 该标志此前已初始化为 false，因此如果明确无法安全地设置它，我们直接返回即可。
	 */
	Assert(!rel->consider_parallel);

	/* 如果整个查询禁止并行执行，不要调用此函数。 */
	Assert(root->glob->parallelModeOK);

	/* 此函数仅应对基关系和 appendrel 子关系调用。 */
	Assert(IS_SIMPLE_REL(rel));

	/* 根据 rtekind 进行各类检查。 */
	switch (rte->rtekind)
	{
		case RTE_RELATION:

			/*
			 * 目前，并行工作进程无法访问主进程（leader）的临时表。如果我们能在查询开始时
			 * 将其全部本地缓冲区写出且此后不再做修改（也许可以允许提示位修改），并教会
			 * 工作进程如何读取它们，那么或许可以放宽此限制。不过写出大量临时缓冲区可能
			 * 代价很高，而且我们目前也没有其余必要的基础设施。因此目前看到临时表就直接放弃。
			 */
			if (get_rel_persistence(rte->relid) == RELPERSISTENCE_TEMP)
				return;

			/*
			 * 如果采样函数及其参数是安全的，可以将表采样下推到工作进程。
			 */
			if (rte->tablesample != NULL)
			{
				char		proparallel = func_parallel(rte->tablesample->tsmhandler);

				if (proparallel != PROPARALLEL_SAFE)
					return;
				if (!is_parallel_safe(root, (Node *) rte->tablesample->args))
					return;
			}

			/*
			 * 询问 FDW 是否支持在工作进程内执行 ForeignScan。大多数情况下答案都是否定的。
			 * 例如，如果 FDW 的本质是与远程服务器打开一个 TCP 连接，那么每个并行工作进程
			 * 最终都会建立一个单独的连接，而且这些连接在工作进程与主进程之间可能无法得到
			 * 适当协调。
			 */
			if (rte->relkind == RELKIND_FOREIGN_TABLE)
			{
				Assert(rel->fdwroutine);
				if (!rel->fdwroutine->IsForeignScanParallelSafe)
					return;
				if (!rel->fdwroutine->IsForeignScanParallelSafe(root, rel, rte))
					return;
			}

			/*
			 * 对于 appendrel 还有一些额外考虑，我们将在 set_append_rel_size 和
			 * set_append_rel_pathlist 中处理。目前只需根据关系自身的过滤条件和目标列表
			 * 来设置 consider_parallel。
			 */
			break;

		case RTE_SUBQUERY:

			/*
			 * 在并行工作进程中扫描 FROM 中的子查询（与 SubPlan 或 InitPlan 不同）本身
			 * 没有本质问题。如果该子查询碰巧没有任何并行安全路径，将其标记为
			 * consider_parallel 不会产生任何影响，但普通表也是如此。我们必须根据关系自身
			 * 的过滤条件和目标列表来设置 consider_parallel，这样当子查询路径是并行安全的，
			 * 但我们附加到其上的过滤条件和投影不是并行安全时，才能正确地将 SubqueryScanPath
			 * 标记为非并行安全。（注意 set_subquery_pathlist() 可能会将其中部分过滤条件
			 * 下推到子查询内部，但这不会改变任何情况。）
			 *
			 * 我们无法将包含 LIMIT/OFFSET 的子选择下推到工作进程，因为无法保证行顺序完全
			 * 确定，应用 LIMIT/OFFSET 会导致顶层结果不一致。（在某些结果有序的情况下，
			 * 可以放宽这一限制；但目前看来为此付出额外工作量并不值得。）
			 */
			{
				Query	   *subquery = castNode(Query, rte->subquery);

				if (limit_needed(subquery))
					return;
			}
			break;

		case RTE_JOIN:
			/* 不应发生；这里只考虑基关系。 */
			Assert(false);
			return;

		case RTE_FUNCTION:
			/* 检查并行受限函数。 */
			if (!is_parallel_safe(root, (Node *) rte->functions))
				return;
			break;

		case RTE_TABLEFUNC:
			/* 非并行安全 */
			return;

		case RTE_VALUES:
			/* 检查并行受限函数。 */
			if (!is_parallel_safe(root, (Node *) rte->values_lists))
				return;
			break;

		case RTE_CTE:

			/*
			 * CTE tuplestore 不会在并行工作进程之间共享，因此我们强制所有 CTE 扫描都在
			 * 主进程中执行。此外，填充 CTE 需要执行一个工作进程中不可用、可能是并行受限、
			 * 且必须仅执行一次的子计划。
			 */
			return;

		case RTE_NAMEDTUPLESTORE:

			/*
			 * tuplestore 无法共享，至少在没有更多基础设施支持之前是如此。
			 */
			return;

		case RTE_RESULT:
			/* RESULT RTE 本身没有问题。 */
			break;
		case RTE_GROUP:
			/* 不应发生；这里只考虑基关系。 */
			Assert(false);
			return;
	}

	/*
	 * 如果 baserestrictinfo 中存在任何并行受限的内容，我们就放弃对该关系的访问
	 * 进行并行化。我们也可以考虑把受限过滤条件推迟到计划树中所有并行节点之上再
	 * 应用，但不清楚在多少情况下这会带来收益，而且让外连接子句正确工作可能很棘手，
	 * 也很可能会破坏等价类。
	 */
	if (!is_parallel_safe(root, (Node *) rel->baserestrictinfo))
		return;

	/*
	 * 同样，如果该关系的输出不是并行安全的，也放弃。（通常它们只是 Var，但有时
	 * 并非如此。）
	 */
	if (!is_parallel_safe(root, (Node *) rel->reltarget->exprs))
		return;

	/* 可以并行化。 */
	rel->consider_parallel = true;
}

/*
 * set_plain_rel_pathlist
 * 	  为普通关系（无子查询、无继承）构建访问路径
 */
static void
set_plain_rel_pathlist(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	Relids		required_outer;

	/*
	 * 我们不支持将连接子句下推到顺序扫描的过滤条件中，但由于其目标列表中的
	 * LATERAL 引用，它仍可能需要参数化。
	 */
	required_outer = rel->lateral_relids;

	/*
	 * 考虑 TID 扫描。
	 *
	 * 如果 create_tidscan_paths 返回 true，则强制使用 TID 扫描路径。这会在
	 * rel->baserestrictinfo 包含 CurrentOfExpr 时发生，因为执行器无法为此类
	 * 查询处理任何其他类型的路径。因此，我们直接返回而不再添加其他路径。
	 */
	if (create_tidscan_paths(root, rel))
		return;

	/* 考虑顺序扫描 */
	add_path(rel, create_seqscan_path(root, rel, required_outer, 0));

	/* 如果合适，考虑并行顺序扫描 */
	if (rel->consider_parallel && required_outer == NULL)
		create_plain_partial_paths(root, rel);

	/* 考虑索引扫描 */
	create_index_paths(root, rel);
}

/*
 * create_plain_partial_paths
 * 	  为普通关系的并行扫描构建部分访问路径
 */
static void
create_plain_partial_paths(PlannerInfo *root, RelOptInfo *rel)
{
	int			parallel_workers;

	parallel_workers = compute_parallel_worker(rel, rel->pages, -1,
											   max_parallel_workers_per_gather);

	/* 如果任何限制被设为零，说明用户不希望进行并行扫描。 */
	if (parallel_workers <= 0)
		return;

	/* 添加一条基于并行顺序扫描的无序部分路径。 */
	add_partial_path(rel, create_seqscan_path(root, rel, NULL, parallel_workers));
}

/*
 * set_tablesample_rel_size
 * 	  为采样关系设置规模估算
 */
static void
set_tablesample_rel_size(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	TableSampleClause *tsc = rte->tablesample;
	TsmRoutine *tsm;
	BlockNumber pages;
	double		tuples;

	/*
	 * 测试该关系上任何部分索引的适用性。我们必须先执行此操作，因为部分唯一索引
	 * 可能会影响规模估算。
	 */
	check_index_predicates(root, rel);

	/*
	 * 调用采样方法的估算函数来估算它将读取的页数和返回的元组数。（注意：我们
	 * 假定该函数返回合理的值。）
	 */
	tsm = GetTsmRoutine(tsc->tsmhandler);
	tsm->SampleScanGetSampleSize(root, rel, tsc->args,
								 &pages, &tuples);

	/*
	 * 目前，由于我们只为该关系考虑 SampleScan 路径，因此直接覆盖整个关系的页数和
	 * 元组数估算没有问题。如果以后要为采样关系考虑多种路径类型，就需要更复杂的处理。
	 */
	rel->pages = pages;
	rel->tuples = tuples;

	/* 为关系标记估算的输出行数、宽度等 */
	set_baserel_size_estimates(root, rel);
}

/*
 * set_tablesample_rel_pathlist
 * 	  为采样关系构建访问路径
 */
static void
set_tablesample_rel_pathlist(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	Relids		required_outer;
	Path	   *path;

	/*
	 * 我们不支持将连接子句下推到采样扫描的过滤条件中，但由于其目标列表或
	 * TABLESAMPLE 参数中的 LATERAL 引用，它仍可能需要参数化。
	 */
	required_outer = rel->lateral_relids;

	/* 考虑采样扫描 */
	path = create_samplescan_path(root, rel, required_outer);

	/*
	 * 如果采样方法不支持可重复扫描，我们必须避免会多次扫描该关系的计划。理想情况下，
	 * 我们只需避免将该关系放在嵌套循环连接的内侧；但向规划器添加这种考虑似乎太过复杂，
	 * 只为支持劣质采样方法的不常见用法不划算。相反，如果查询存在执行不安全连接的风险，
	 * 只需将 SampleScan 包裹在 Materialize 节点中即可。我们可以通过统计
	 * all_query_rels 的成员数来检查是否存在连接（注意这会正确地将继承树统计为单个
	 * 关系）。如果当前在子查询内部，我们无法轻松检查外层查询中是否可能发生连接，因此
	 * 直接假定可能存在。
	 *
	 * 与这里的其他测试相比，GetTsmRoutine 的开销相对较高，因此最后再检查
	 * repeatable_across_scans，尽管顺序看起来有点奇怪。
	 */
	if ((root->query_level > 1 ||
		 bms_membership(root->all_query_rels) != BMS_SINGLETON) &&
		!(GetTsmRoutine(rte->tablesample->tsmhandler)->repeatable_across_scans))
	{
		path = (Path *) create_material_path(rel, path, true);
	}

	add_path(rel, path);

	/* 至少目前没有其他路径需要考虑 */
}

/*
 * set_foreign_size
 * 		为外部表 RTE 设置规模估算
 */
static void
set_foreign_size(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	/* 为关系标记估算的输出行数、宽度等 */
	set_foreign_size_estimates(root, rel);

	/* 如果 FDW 可以，允许其调整规模估算 */
	rel->fdwroutine->GetForeignRelSize(root, rel, rte->relid);

	/* ……但不要让它将行数估算设为零 */
	rel->rows = clamp_row_est(rel->rows);

	/*
	 * 另外，确保 rel->tuples 相对于 rel->rows 不是不合理的。特别是，这能保证当
	 * pg_class.reltuples 包含 -1 且 FDW 未做任何替换处理时结果仍然合理。
	 */
	rel->tuples = Max(rel->tuples, rel->rows);
}

/*
 * set_foreign_pathlist
 * 		为外部表 RTE 构建访问路径
 */
static void
set_foreign_pathlist(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	/* 调用 FDW 的 GetForeignPaths 函数生成路径 */
	rel->fdwroutine->GetForeignPaths(root, rel, rte->relid);
}

/*
 * set_append_rel_size
 * 	  为简单 "append relation" 设置规模估算
 *
 * 传入的 rel 和 RTE 表示整个 append 关系。该关系的内容通过追加各个成员关系
 * 的输出得到。注意在非分区继承的情况下，第一个成员关系实际上与父 RTE 中提到的
 * 是同一张表……但它拥有不同的 RTE 和 RelOptInfo。这是好事，因为它们的输出规模
 * 并不相同。
 */
static void
set_append_rel_size(PlannerInfo *root, RelOptInfo *rel,
					Index rti, RangeTblEntry *rte)
{
	int			parentRTindex = rti;
	bool		has_live_children;
	double		parent_tuples;
	double		parent_rows;
	double		parent_size;
	double	   *parent_attrsizes;
	int			nattrs;
	ListCell   *l;

	/* 防止因继承树过深导致的栈溢出。 */
	check_stack_depth();

	Assert(IS_SIMPLE_REL(rel));

	/*
	 * 如果这是分区基关系，则设置 consider_partitionwise_join 标志；目前仅当该
	 * 基关系的目标列表不包含整行 Var 时，才考虑对它执行分区连接。
	 */
	if (enable_partitionwise_join &&
		rel->reloptkind == RELOPT_BASEREL &&
		rte->relkind == RELKIND_PARTITIONED_TABLE &&
		bms_is_empty(rel->attr_needed[InvalidAttrNumber - rel->min_attr]))
		rel->consider_partitionwise_join = true;

	/*
	 * 初始化以计算整个 append 关系的规模估算。
	 *
	 * 我们处理 tuples 估算的方式是将 "tuples" 设为从每个存活子关系累加得到的总元组
	 * 数，而不是使用 "rows"。虽然 appendrel 本身不直接强制任何过滤条件，但其子关系
	 * 可能会。因此，对 appendrel 将 "tuples" 设为等于 "rows" 并不总是合适的，且
	 * 可能导致不准确的代价估算。例如，当估算 appendrel 的非重复值数量时，我们将无法
	 * 根据约束选择率调整估算值（参见 estimate_num_groups）。
	 *
	 * 我们处理宽度估算的方式是按各子关系的行数比例对宽度进行加权。这是合理的，因为
	 * 宽度估算主要用于在需要排序或哈希时计算关系的总 "footprint"。为此，我们（以
	 * "double" 算术）对总等效大小求和，然后再除以总行数估算。这一计算对关系总宽度
	 * 和每个属性分别进行。
	 *
	 * 注意：如果你考虑修改此逻辑，请注意如果子关系被约束排除，它们的行数和/或宽度
	 * 可能为零。
	 */
	has_live_children = false;
	parent_tuples = 0;
	parent_rows = 0;
	parent_size = 0;
	nattrs = rel->max_attr - rel->min_attr + 1;
	parent_attrsizes = (double *) palloc0(nattrs * sizeof(double));

	foreach(l, root->append_rel_list)
	{
		AppendRelInfo *appinfo = (AppendRelInfo *) lfirst(l);
		int			childRTindex;
		RangeTblEntry *childRTE;
		RelOptInfo *childrel;
		List	   *childrinfos;
		ListCell   *parentvars;
		ListCell   *childvars;
		ListCell   *lc;

		/* append_rel_list 包含全部 append 关系；忽略其他关系 */
		if (appinfo->parent_relid != parentRTindex)
			continue;

		childRTindex = appinfo->child_relid;
		childRTE = root->simple_rte_array[childRTindex];

		/*
		 * 子关系的 RelOptInfo 在 add_other_rels_to_query 期间已经创建。
		 */
		childrel = find_base_rel(root, childRTindex);
		Assert(childrel->reloptkind == RELOPT_OTHER_MEMBER_REL);

		/* 我们可能已经证明该子关系是哑关系。 */
		if (IS_DUMMY_REL(childrel))
			continue;

		/*
		 * 我们必须将父关系的目标列表和过滤条件复制到子关系，并进行适当的变量替换。
		 * 不过，在构建子关系的 RelOptInfo 时，baserestrictinfo 过滤条件已经完成复制/
		 * 替换。因此在应用约束排除之前无需进行额外准备。
		 */
		if (relation_excluded_by_constraints(root, childrel, childRTE))
		{
			/*
			 * 无需扫描此子关系，因此我们可以将其从 appendrel 中省略。
			 */
			set_dummy_rel_pathlist(childrel);
			continue;
		}

		/*
		 * 约束排除失败，因此将父关系的连接过滤条件和目标列表复制到子关系，并进行适当的
		 * 变量替换。
		 *
		 * 我们跳过来自能够将该关系置空的更高层外连接的连接过滤条件，因为它们在为子关系
		 * 生成路径时没有价值。这在处理子关系时节省了一些工作，同时也避免了
		 * adjust_appendrel_attrs 中的一个实现限制（它无法对非 Var 应用 nullingrels）。
		 */
		childrinfos = NIL;
		foreach(lc, rel->joininfo)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

			if (!bms_overlap(rinfo->clause_relids, rel->nulling_relids))
				childrinfos = lappend(childrinfos,
									  adjust_appendrel_attrs(root,
															 (Node *) rinfo,
															 1, &appinfo));
		}
		childrel->joininfo = childrinfos;

		/*
		 * 接下来处理子关系的目标列表。
		 *
		 * 注意：生成的 childrel->reltarget->exprs 可能包含任意表达式，而在其他情况下
		 * 关系的 targetlist 中不会出现这些表达式。可能查看 appendrel 子关系的代码必须
		 * 能够处理这种情况。（通常，关系的 targetlist 只会包含 Var 和 PlaceHolderVar。）
		 * XXX 我们没有特意更新 childrel->reltarget 的 cost 或 width 字段；不清楚这样
		 * 做是否有用。
		 */
		childrel->reltarget->exprs = (List *)
			adjust_appendrel_attrs(root,
								   (Node *) rel->reltarget->exprs,
								   1, &appinfo);

		/*
		 * 我们还必须在 EquivalenceClass 数据结构中创建子条目。如果父关系参与了某些等价类
		 * 连接（因为我们希望考虑对各子关系进行内侧索引扫描连接），或者父关系拥有有用的
		 * 路径键（因为我们应该尝试构建产生这些排序顺序的 MergeAppend 路径），就需要这样做。
		 */
		if (rel->has_eclass_joins || has_useful_pathkeys(root, rel))
			add_child_rel_equivalences(root, appinfo, rel, childrel);
		childrel->has_eclass_joins = rel->has_eclass_joins;

		/*
		 * 注意：我们可以通过 translated_vars 映射转换父关系的 attr_needed，来为子关系
		 * 的变量计算适当的 attr_needed 数据。不过目前没有这个必要，因为 attr_needed 仅
		 * 针对基关系而非 otherrel 进行检查。因此我们直接将子关系的 attr_needed 留空。
		 */

		/*
		 * 如果对父关系考虑分区连接，则对分区的子关系也做同样处理。
		 *
		 * 注意：这里我们借用了 consider_partitionwise_join 标志，为本身并非分区表的
		 * 子关系也设置了该标志。这样做是为了告诉 try_partitionwise_join() 该子关系已经
		 * 足够有效，可以作为按分区输入使用，即使它后来被证明是哑关系。（在我们刚刚完成
		 * reltarget 和 EC 条目的设置之前，它是不可用的。）
		 */
		if (rel->consider_partitionwise_join)
			childrel->consider_partitionwise_join = true;

		/*
		 * 如果该查询总体上允许并行执行，则检查此子关系是否特别允许并行。但如果已经确定
		 * 该 appendrel 整体不是并行安全的，就没有必要再为此子关系考虑并行。为保持一致，
		 * 请在为子关系调用 set_rel_size() 之前执行此操作。
		 */
		if (root->glob->parallelModeOK && rel->consider_parallel)
			set_rel_consider_parallel(root, childrel, childRTE);

		/*
		 * 计算子关系的规模。
		 */
		set_rel_size(root, childrel, childRTindex, childRTE);

		/*
		 * 尽管我们上面没能证明存在矛盾，但约束排除仍可能在子查询内部检测到矛盾。如果是
		 * 这样，我们可以跳过此子关系。
		 */
		if (IS_DUMMY_REL(childrel))
			continue;

		/* 我们至少有一个存活的子关系。 */
		has_live_children = true;

		/*
		 * 如果任何存活子关系不是并行安全的，就将整个 appendrel 视为非并行安全。将来我们
		 * 也许能够生成将部分子关系交给工作进程执行而其余子关系不交给工作进程的计划；但
		 * 目前还没有这个能力，因此除非整个 appendrel 都安全，否则在其中任何地方考虑部分
		 * 路径都是浪费。（在此之前访问过的子关系将在 set_append_rel_pathlist() 中取消
		 * 标记。）
		 */
		if (!childrel->consider_parallel)
			rel->consider_parallel = false;

		/*
		 * 累加每个存活子关系的规模信息。
		 */
		Assert(childrel->rows > 0);

		parent_tuples += childrel->tuples;
		parent_rows += childrel->rows;
		parent_size += childrel->reltarget->width * childrel->rows;

		/*
		 * 同时累加各列的估算值。对于父列表中的 PlaceHolderVar 无需做任何处理。如果子
		 * 表达式不是 Var，或者我们没有为其记录宽度估算值，就必须回退到基于数据类型的估算。
		 *
		 * 按构造方式，子关系的目标列表与父关系是 1-to-1 对应的。
		 */
		forboth(parentvars, rel->reltarget->exprs,
				childvars, childrel->reltarget->exprs)
		{
			Var		   *parentvar = (Var *) lfirst(parentvars);
			Node	   *childvar = (Node *) lfirst(childvars);

			if (IsA(parentvar, Var) && parentvar->varno == parentRTindex)
			{
				int			pndx = parentvar->varattno - rel->min_attr;
				int32		child_width = 0;

				if (IsA(childvar, Var) &&
					((Var *) childvar)->varno == childrel->relid)
				{
					int			cndx = ((Var *) childvar)->varattno - childrel->min_attr;

					child_width = childrel->attr_widths[cndx];
				}
				if (child_width <= 0)
					child_width = get_typavgwidth(exprType(childvar),
												  exprTypmod(childvar));
				Assert(child_width > 0);
				parent_attrsizes[pndx] += child_width * childrel->rows;
			}
		}
	}

	if (has_live_children)
	{
		/*
		 * 保存完成的规模估算。
		 */
		int			i;

		Assert(parent_rows > 0);
		rel->tuples = parent_tuples;
		rel->rows = parent_rows;
		rel->reltarget->width = rint(parent_size / parent_rows);
		for (i = 0; i < nattrs; i++)
			rel->attr_widths[i] = rint(parent_attrsizes[i] / parent_rows);

		/*
		 * 注意我们将 rel->pages 留为零；这对于避免在 total_table_pages 中重复统计
		 * appendrel 树非常重要。
		 */
	}
	else
	{
		/*
		 * 所有子关系均已被约束排除，因此将整个 appendrel 标记为哑关系。我们必须在这个
		 * 阶段完成此操作，以便在为其他关系生成路径时能看到该关系的哑关系状态。
		 */
		set_dummy_rel_pathlist(rel);
	}

	pfree(parent_attrsizes);
}

/*
 * set_append_rel_pathlist
 * 	  为 "append relation" 构建访问路径
 */
static void
set_append_rel_pathlist(PlannerInfo *root, RelOptInfo *rel,
						Index rti, RangeTblEntry *rte)
{
	int			parentRTindex = rti;
	List	   *live_childrels = NIL;
	ListCell   *l;

	/*
	 * 为每个成员关系生成访问路径，并记住非哑子关系。
	 */
	foreach(l, root->append_rel_list)
	{
		AppendRelInfo *appinfo = (AppendRelInfo *) lfirst(l);
		int			childRTindex;
		RangeTblEntry *childRTE;
		RelOptInfo *childrel;

		/* append_rel_list 包含全部 append 关系；忽略其他关系 */
		if (appinfo->parent_relid != parentRTindex)
			continue;

		/* 重新定位子关系的 RTE 和 RelOptInfo */
		childRTindex = appinfo->child_relid;
		childRTE = root->simple_rte_array[childRTindex];
		childrel = root->simple_rel_array[childRTindex];

		/*
		 * 如果 set_append_rel_size() 在访问该子关系之后的某个时刻决定父 appendrel 是
		 * 并行不安全的，我们需要将该不安全标记向下传播给子关系，以免为它生成无用的部分
		 * 路径。
		 */
		if (!rel->consider_parallel)
			childrel->consider_parallel = false;

		/*
		 * 计算子关系的访问路径。
		 */
		set_rel_pathlist(root, childrel, childRTindex, childRTE);

		/*
		 * 如果子关系是哑关系，则忽略它。
		 */
		if (IS_DUMMY_REL(childrel))
			continue;

		/*
		 * 子关系存活，因此将其加入 live_childrels 列表以供下文使用。
		 */
		live_childrels = lappend(live_childrels, childrel);
	}

	/* 向 append 关系添加路径。 */
	add_paths_to_append_rel(root, rel, live_childrels);
}

/*
 * set_grouped_rel_pathlist
 * 	  如果给定的 "rel" 存在分组关系，则为其构建部分聚合路径。
 */
static void
set_grouped_rel_pathlist(PlannerInfo *root, RelOptInfo *rel)
{
	RelOptInfo *grouped_rel;

	/*
	 * 如果没有聚合表达式或分组表达式，则无法进行急切聚合。
	 */
	if (root->agg_clause_list == NIL ||
		root->group_expr_list == NIL)
		return;

	/* 如果存在分组基关系，则向其添加路径。 */
	grouped_rel = rel->grouped_rel;
	if (grouped_rel)
	{
		Assert(IS_GROUPED_REL(grouped_rel));

		generate_grouped_paths(root, grouped_rel, rel);
		set_cheapest(grouped_rel);
	}
}


/*
 * add_paths_to_append_rel
 * 		根据非哑子关系集合为给定的 append 关系生成路径。
 *
 * 该函数收集非哑子关系支持的所有参数化和排序方式。对于每一种这样的参数化或
 * 排序方式，它创建一条 append 路径，从每个非哑子关系中收集具有该参数化或排序
 * 方式的一条路径。同样，它从非哑子关系中收集部分路径以创建部分 append 路径。
 */
void
add_paths_to_append_rel(PlannerInfo *root, RelOptInfo *rel,
						List *live_childrels)
{
	AppendPathInput unparameterized = {0};
	AppendPathInput startup = {0};
	AppendPathInput partial_only = {0};
	AppendPathInput parallel_append = {0};
	bool		unparameterized_valid = true;
	bool		startup_valid = true;
	bool		partial_only_valid = true;
	bool		parallel_append_valid = true;
	List	   *all_child_pathkeys = NIL;
	List	   *all_child_outers = NIL;
	ListCell   *l;
	double		partial_rows = -1;

	/* 如果合适，考虑并行追加（Parallel Append） */
	parallel_append_valid = enable_parallel_append && rel->consider_parallel;

	/*
	 * 对于每个非哑子关系，记住代价最低的路径。同时识别非哑成员关系可用的所有
	 * 路径键（排序方式）和参数化（required_outer 集合）。
	 */
	foreach(l, live_childrels)
	{
		RelOptInfo *childrel = lfirst(l);
		ListCell   *lcp;
		Path	   *cheapest_partial_path = NULL;

		/*
		 * 如果子关系具有非参数化的总代价最低路径，则将其加入我们正在为父关系构造的
		 * 非参数化 Append 路径中。否则，就没有可用的非参数化路径。
		 *
		 * 使用分区聚合时，子关系的 pathlist 可能为空，因此不要假定这里一定存在路径。
		 */
		if (childrel->pathlist != NIL &&
			childrel->cheapest_total_path->param_info == NULL)
			accumulate_append_subpath(childrel->cheapest_total_path,
									  &unparameterized.subpaths, NULL, &unparameterized.child_append_relid_sets);
		else
			unparameterized_valid = false;

		/*
		 * 当规划器考虑低启动代价计划时，我们也会收集全部 cheapest_startup_path（如果
		 * 已设置），并构建一个包含这些路径作为子路径的 AppendPath。
		 */
		if (rel->consider_startup && childrel->cheapest_startup_path != NULL)
		{
			Path	   *cheapest_path;

			/*
			 * 当有查询需要提供的元组数量提示时，规划器会尝试为该特定元组数量选择最优路径。
			 */
			if (root->tuple_fraction > 0.0)
				cheapest_path =
					get_cheapest_fractional_path(childrel,
												 root->tuple_fraction);
			else
				cheapest_path = childrel->cheapest_startup_path;

			/* cheapest_startup_path 不得是参数化路径。 */
			Assert(cheapest_path->param_info == NULL);
			accumulate_append_subpath(cheapest_path,
									  &startup.subpaths,
									  NULL,
									  &startup.child_append_relid_sets);
		}
		else
			startup_valid = false;


		/* 同样的思路，但用于部分计划。 */
		if (childrel->partial_pathlist != NIL)
		{
			cheapest_partial_path = linitial(childrel->partial_pathlist);
			accumulate_append_subpath(cheapest_partial_path,
									  &partial_only.partial_subpaths, NULL,
									  &partial_only.child_append_relid_sets);
		}
		else
			partial_only_valid = false;

		/*
		 * 同样的思路，但用于混合部分路径和非部分路径的并行追加。
		 */
		if (parallel_append_valid)
		{
			Path	   *nppath = NULL;

			nppath =
				get_cheapest_parallel_safe_total_inner(childrel->pathlist);

			if (cheapest_partial_path == NULL && nppath == NULL)
			{
				/* 既不是部分路径也不是并行安全路径？放弃。 */
				parallel_append_valid = false;
			}
			else if (nppath == NULL ||
					 (cheapest_partial_path != NULL &&
					  cheapest_partial_path->total_cost < nppath->total_cost))
			{
				/* 部分路径代价更低，或者是唯一选项。 */
				Assert(cheapest_partial_path != NULL);
				accumulate_append_subpath(cheapest_partial_path,
										  &parallel_append.partial_subpaths,
										  &parallel_append.subpaths,
										  &parallel_append.child_append_relid_sets);
			}
			else
			{
				/*
				 * 要么我们只有一条非部分路径，要么我们认为单个后端执行最佳非部分路径的速度
				 * 比所有并行后端协同执行最佳部分路径更快。
				 *
				 * 这里也许可以更激进一些。即使最佳非部分路径比最佳部分路径代价更高，如果有
				 * 多条这样的路径可以分配给不同的工作进程，选择非部分路径仍然可能更好。目前我们
				 * 不尝试计算这一点。
				 */
				accumulate_append_subpath(nppath,
										  &parallel_append.subpaths,
										  NULL,
										  &parallel_append.child_append_relid_sets);
			}
		}

		/*
		 * 收集所有子关系全部可用的路径排序和参数化列表。我们将这些作为启发式信息，
		 * 以指示应当为哪些排序顺序和参数化构建 Append 和 MergeAppend 路径。
		 */
		foreach(lcp, childrel->pathlist)
		{
			Path	   *childpath = (Path *) lfirst(lcp);
			List	   *childkeys = childpath->pathkeys;
			Relids		childouter = PATH_REQ_OUTER(childpath);

			/* 无序路径对路径键列表没有贡献 */
			if (childkeys != NIL)
			{
				ListCell   *lpk;
				bool		found = false;

				/* 我们是否已经见过这种排序？ */
				foreach(lpk, all_child_pathkeys)
				{
					List	   *existing_pathkeys = (List *) lfirst(lpk);

					if (compare_pathkeys(existing_pathkeys,
										 childkeys) == PATHKEYS_EQUAL)
					{
						found = true;
						break;
					}
				}
				if (!found)
				{
					/* 没有，因此将其添加到 all_child_pathkeys */
					all_child_pathkeys = lappend(all_child_pathkeys,
												 childkeys);
				}
			}

			/* 非参数化路径对参数集合列表没有贡献 */
			if (childouter)
			{
				ListCell   *lco;
				bool		found = false;

				/* 我们是否已经见过这个参数集合？ */
				foreach(lco, all_child_outers)
				{
					Relids		existing_outers = (Relids) lfirst(lco);

					if (bms_equal(existing_outers, childouter))
					{
						found = true;
						break;
					}
				}
				if (!found)
				{
					/* 没有，因此将其添加到 all_child_outers */
					all_child_outers = lappend(all_child_outers,
											   childouter);
				}
			}
		}
	}

	/*
	 * 如果为所有子关系都找到了非参数化路径，则为该关系构建一条无序、非参数化的
	 * Append 路径。（注意：即使由于约束排除只有零条或一条存活子路径，这也是正确的。）
	 */
	if (unparameterized_valid)
		add_path(rel, (Path *) create_append_path(root, rel, unparameterized,
												  NIL, NULL, 0, false,
												  -1));

	/* 如果有效，为低启动代价路径构建一个 AppendPath */
	if (startup_valid)
		add_path(rel, (Path *) create_append_path(root, rel, startup,
												  NIL, NULL, 0, false, -1));

	/*
	 * 考虑由无序、非参数化部分路径组成的 append。如果可能，使其支持并行感知。
	 */
	if (partial_only_valid && partial_only.partial_subpaths != NIL)
	{
		AppendPath *appendpath;
		ListCell   *lc;
		int			parallel_workers = 0;

		/* 找出任何子路径所请求的最高工作进程数。 */
		foreach(lc, partial_only.partial_subpaths)
		{
			Path	   *path = lfirst(lc);

			parallel_workers = Max(parallel_workers, path->parallel_workers);
		}
		Assert(parallel_workers > 0);

		/*
		 * 如果允许使用并行追加，始终至少请求 log2(子关系数) 个工作进程。我们假定在
		 * 这种情况下拥有额外工作进程可能有用，因为它们将被分散到各个子关系上。精确公式
		 * 只是一个猜测，但我们不希望对于有 N 个分区的表与具有相同数据的非分区表得出
		 * 截然不同的答案，因此这里使用某种对数缩放似乎有一定道理。
		 */
		if (enable_parallel_append)
		{
			parallel_workers = Max(parallel_workers,
								   pg_leftmost_one_pos32(list_length(live_childrels)) + 1);
			parallel_workers = Min(parallel_workers,
								   max_parallel_workers_per_gather);
		}
		Assert(parallel_workers > 0);

		/* 生成一条部分 append 路径。 */
		appendpath = create_append_path(root, rel, partial_only,
										NIL, NULL, parallel_workers,
										enable_parallel_append,
										-1);

		/*
		 * 确保后续的任何部分路径使用相同的行数估算值。
		 */
		partial_rows = appendpath->path.rows;

		/* 添加该路径。 */
		add_partial_path(rel, (Path *) appendpath);
	}

	/*
	 * 考虑使用部分路径和非部分路径混合的并行感知追加。（这仅在至少有一个子关系拥有
	 * 比任何部分路径代价显著更低的非部分路径时才有意义；否则，应当使用上一步添加的
	 * append 路径。）
	 */
	if (parallel_append_valid && parallel_append.subpaths != NIL)
	{
		AppendPath *appendpath;
		ListCell   *lc;
		int			parallel_workers = 0;

		/*
		 * 找出任何部分子路径所请求的最高工作进程数。
		 */
		foreach(lc, parallel_append.partial_subpaths)
		{
			Path	   *path = lfirst(lc);

			parallel_workers = Max(parallel_workers, path->parallel_workers);
		}

		/*
		 * 这里采用与上文相同的公式。在这种情况下这一点更加重要，因为非部分路径对
		 * 计划的并行工作进程数没有任何贡献。
		 */
		parallel_workers = Max(parallel_workers,
							   pg_leftmost_one_pos32(list_length(live_childrels)) + 1);
		parallel_workers = Min(parallel_workers,
							   max_parallel_workers_per_gather);
		Assert(parallel_workers > 0);

		appendpath = create_append_path(root, rel, parallel_append,
										NIL, NULL, parallel_workers, true,
										partial_rows);
		add_partial_path(rel, (Path *) appendpath);
	}

	/*
	 * 同时根据收集到的子路径键列表构建非参数化的有序 append 路径。
	 */
	if (unparameterized_valid)
		generate_orderedappend_paths(root, rel, live_childrels,
									 all_child_pathkeys);

	/*
	 * 为在子关系中见到的每种参数化构建 Append 路径。（这看起来可能相当昂贵，但在
	 * 大多数实际感兴趣的情形中，各子关系暴露的参数化大多相同，因此这里实际需要考虑
	 * 的情况并不多。）
	 *
	 * Append 节点本身不能强制过滤条件，因此所有过滤条件检查都必须在子路径中完成。
	 * 这意味着要拥有一条参数化 Append 路径，每个子路径必须具有完全相同的参数化；
	 * 否则某些子关系可能无法检查下移的过滤条件。为了使它们匹配，我们可以尝试增加
	 * 参数化程度较低的路径的参数化。
	 */
	foreach(l, all_child_outers)
	{
		Relids		required_outer = (Relids) lfirst(l);
		ListCell   *lcr;
		AppendPathInput parameterized = {0};
		bool		parameterized_valid = true;

		/* 为此参数化的 Append 选择子路径 */
		foreach(lcr, live_childrels)
		{
			RelOptInfo *childrel = (RelOptInfo *) lfirst(lcr);
			Path	   *subpath;

			if (childrel->pathlist == NIL)
			{
				/* 无法为此子关系生成合适的路径 */
				parameterized_valid = false;
				break;
			}

			subpath = get_cheapest_parameterized_child_path(root,
															childrel,
															required_outer);
			if (subpath == NULL)
			{
				/* 无法为此子关系生成合适的路径 */
				parameterized_valid = false;
				break;
			}
			accumulate_append_subpath(subpath, &parameterized.subpaths, NULL,
									  &parameterized.child_append_relid_sets);
		}

		if (parameterized_valid)
			add_path(rel, (Path *)
					 create_append_path(root, rel, parameterized,
										NIL, required_outer, 0, false,
										-1));
	}

	/*
	 * 当只有一个子关系时，Append 路径可以继承该子关系路径可用的任何排序，因此考虑
	 * 有序部分路径是有用的。上文我们只为每个子关系考虑了代价最低的部分路径，但我们
	 * 也应当使用任何带有路径键的部分路径来构建路径。
	 */
	if (list_length(live_childrels) == 1)
	{
		RelOptInfo *childrel = (RelOptInfo *) linitial(live_childrels);

		/* 跳过代价最低的部分路径，因为上文已经使用过它 */
		for_each_from(l, childrel->partial_pathlist, 1)
		{
			Path	   *path = (Path *) lfirst(l);
			AppendPath *appendpath;
			AppendPathInput append = {0};

			/* 跳过没有路径键的路径。 */
			if (path->pathkeys == NIL)
				continue;

			append.partial_subpaths = list_make1(path);
			appendpath = create_append_path(root, rel, append, NIL, NULL,
											path->parallel_workers, true,
											partial_rows);
			add_partial_path(rel, (Path *) appendpath);
		}
	}
}

/*
 * generate_orderedappend_paths
 * 		为 append 关系生成有序 append 路径
 *
 * 通常我们在这里生成 MergeAppend 路径，但在某些特殊情况下可以生成简单的
 * Append 路径，因为子路径已经能够按所需顺序提供元组。
 *
 * 我们为 all_child_pathkeys 中出现的每种排序（路径键列表）生成一条路径。
 *
 * 我们考虑启动代价最低和总代价最低的情况，在不需要获取全部元组时还会考虑按比例
 * （fractional）代价最低的情况。对于每种感兴趣的排序，我们收集所有启动代价最低
 * 的子路径、所有总代价最低的子路径，以及（若适用）所有按比例代价最低的子路径，
 * 并为每种情况构建合适的路径。
 *
 * 目前我们不在这里生成任何参数化的有序路径。虽然在这里多写一点代码就能做到，但
 * 非常不清楚是否值得花费规划周期去研究这类路径：嵌套循环内侧很少会用到有序路径。
 * 事实上，当前 add_path 的编码很可能直接拒绝这类路径，因为 add_path 不对参数化
 * 路径的排序给予加分，而参数化 MergeAppend 会比对应的参数化 Append 路径代价更高。
 * 如果我们以后更努力地支持参数化归并连接计划，也许值得在这里添加对这类路径的支持，
 * 以便为这种连接提供输入。（不过请参见 optimizer/README 中关于为何这可能永远不会
 * 发生的说明。）
 */
static void
generate_orderedappend_paths(PlannerInfo *root, RelOptInfo *rel,
							 List *live_childrels,
							 List *all_child_pathkeys)
{
	ListCell   *lcp;
	List	   *partition_pathkeys = NIL;
	List	   *partition_pathkeys_desc = NIL;
	bool		partition_pathkeys_partial = true;
	bool		partition_pathkeys_desc_partial = true;

	/*
	 * 某些分区表配置可能允许我们使用 Append 节点代替 MergeAppend。这在 RANGE 分区表
	 * 等情形中是可能的，因为可以保证较早的分区一定包含排序顺序更靠前的行。为了检测
	 * 这是否相关，请同时针对正向和反向扫描构建分区排序的路径键描述。
	 */
	if (rel->part_scheme != NULL && IS_SIMPLE_REL(rel) &&
		partitions_are_ordered(rel->boundinfo, rel->live_parts))
	{
		partition_pathkeys = build_partition_pathkeys(root, rel,
													  ForwardScanDirection,
													  &partition_pathkeys_partial);

		partition_pathkeys_desc = build_partition_pathkeys(root, rel,
														   BackwardScanDirection,
														   &partition_pathkeys_desc_partial);

		/*
		 * 你可能会认为我们应当在这里调用 truncate_useless_pathkeys，但允许作为查询路径键
		 * 子集的分区键往往很有用。例如，考虑按 RANGE (a, b) 分区的表以及带有 ORDER BY a, b, c
		 * 的查询。如果我们有能产生 a, b, c 排序的子路径（也许通过 (a, b, c) 上的索引），
		 * 那么将 appendrel 的输出视为按 a, b, c 有序是可行的。
		 */
	}

	/* 现在考虑每种感兴趣的排序顺序 */
	foreach(lcp, all_child_pathkeys)
	{
		List	   *pathkeys = (List *) lfirst(lcp);
		AppendPathInput startup = {0};
		AppendPathInput total = {0};
		AppendPathInput fractional = {0};
		bool		startup_neq_total = false;
		bool		fraction_neq_total = false;
		bool		match_partition_order;
		bool		match_partition_order_desc;
		int			end_index;
		int			first_index;
		int			direction;

		/*
		 * 确定该排序顺序是否匹配我们拥有的任何分区路径键（包括升序和降序分区顺序）。
		 * 如上所述，如果分区路径键恰好包含在 pathkeys 中，它仍然有效，前提是分区路径键
		 * 是完整的，而不仅仅是分区键的前缀。（在这种情况下，我们将依赖子路径对所需路径键
		 * 中较低顺序的列进行排序。）
		 */
		match_partition_order =
			pathkeys_contained_in(pathkeys, partition_pathkeys) ||
			(!partition_pathkeys_partial &&
			 pathkeys_contained_in(partition_pathkeys, pathkeys));

		match_partition_order_desc = !match_partition_order &&
			(pathkeys_contained_in(pathkeys, partition_pathkeys_desc) ||
			 (!partition_pathkeys_desc_partial &&
			  pathkeys_contained_in(partition_pathkeys_desc, pathkeys)));

		/*
		 * 当所需路径键匹配分区顺序的逆序时，我们必须从最后一个匹配的分区开始反向构建
		 * 路径列表。在这种情况下，只要在下面的循环中反向遍历子关系，就无需为此增加任何
		 * 特殊分支。
		 */
		if (match_partition_order_desc)
		{
			/* 反向循环 */
			first_index = list_length(live_childrels) - 1;
			end_index = -1;
			direction = -1;

			/*
			 * 将其设为 true，以免我们在下面的循环中再去检查 match_partition_order_desc。
			 */
			match_partition_order = true;
		}
		else
		{
			/* 对于所有其他情况，正向循环 */
			first_index = 0;
			end_index = list_length(live_childrels);
			direction = 1;
		}

		/* 为此排序选择子路径…… */
		for (int i = first_index; i != end_index; i += direction)
		{
			RelOptInfo *childrel = list_nth_node(RelOptInfo, live_childrels, i);
			Path	   *cheapest_startup,
					   *cheapest_total,
					   *cheapest_fractional = NULL;

			/* 如果可用，定位合适的路径。 */
			cheapest_startup =
				get_cheapest_path_for_pathkeys(childrel->pathlist,
											   pathkeys,
											   NULL,
											   STARTUP_COST,
											   false);
			cheapest_total =
				get_cheapest_path_for_pathkeys(childrel->pathlist,
											   pathkeys,
											   NULL,
											   TOTAL_COST,
											   false);

			/*
			 * 如果找不到具有正确顺序的路径，就直接使用总代价最低的路径；我们稍后不得不对它排序。
			 */
			if (cheapest_startup == NULL || cheapest_total == NULL)
			{
				cheapest_startup = cheapest_total =
					childrel->cheapest_total_path;
				/* 断言我们确实拥有此子关系的非参数化路径 */
				Assert(cheapest_total->param_info == NULL);
			}

			/*
			 * 构建按比例（fractional）路径时，也要为每个子关系确定按比例代价最低的路径。
			 * 仅查看启动代价和总代价是不够的，因为按比例代价最低的路径可能被两条不同的路径
			 * （一条启动代价最低，一条总代价最低）所支配。
			 *
			 * 在需要时（构建按比例路径），也确定按比例代价最低的路径。
			 */
			if (root->tuple_fraction > 0)
			{
				double		path_fraction = root->tuple_fraction;

				/*
				 * 这里不应该有哑子关系。不过，我们无法使用 childrel->rows 来计算元组比例，因为
				 * childrel 可能是一个行数估算未设置的上层关系。相反，我们使用 cheapest_total
				 * 路径中的行数估算值，该值应该已经被强制为合理值。
				 */
				Assert(cheapest_total->rows > 0);

				/* 将绝对限制转换为路径比例 */
				if (path_fraction >= 1.0)
					path_fraction /= cheapest_total->rows;

				cheapest_fractional =
					get_cheapest_fractional_path_for_pathkeys(childrel->pathlist,
															  pathkeys,
															  NULL,
															  path_fraction);

				/*
				 * 如果找不到路径键匹配的路径，就改用总代价最低的路径。
				 *
				 * XXX 我们也可以考虑部分排序的路径（顶部加一个增量排序）。但那样我们就得构建
				 * 所有增量路径、计算代价等。
				 *
				 * 另外，注意 "fractional" 和 "total" 两种情况下的路径是否实际上不同。这有助于
				 * 避免生成两条完全相同的有序 append 路径。
				 */
				if (cheapest_fractional == NULL)
					cheapest_fractional = cheapest_total;
				else if (cheapest_fractional != cheapest_total)
					fraction_neq_total = true;
			}

			/*
			 * 注意 "cheapest" 和 "total" 两种情况下的路径是否实际上不同。这有助于避免生成
			 * 两条完全相同的有序 append 路径。
			 */
			if (cheapest_startup != cheapest_total)
				startup_neq_total = true;

			/*
			 * 收集合适的子路径。Append 和 MergeAppend 两种情况所需的逻辑有所不同。
			 */
			if (match_partition_order)
			{
				/*
				 * 我们将构建一条普通的 Append 路径。我们不需要 accumulate_append_subpath 所做的
				 * 大部分工作，但确实希望去掉仅含单一子路径（因此没有做任何有用工作）的子 Append
				 * 或 MergeAppend。
				 */
				cheapest_startup =
					get_singleton_append_subpath(cheapest_startup,
												 &startup.child_append_relid_sets);
				cheapest_total =
					get_singleton_append_subpath(cheapest_total,
												 &total.child_append_relid_sets);

				startup.subpaths = lappend(startup.subpaths, cheapest_startup);
				total.subpaths = lappend(total.subpaths, cheapest_total);

				if (cheapest_fractional)
				{
					cheapest_fractional =
						get_singleton_append_subpath(cheapest_fractional,
													 &fractional.child_append_relid_sets);
					fractional.subpaths =
						lappend(fractional.subpaths, cheapest_fractional);
				}
			}
			else
			{
				/*
				 * 否则，依赖 accumulate_append_subpath 为 MergeAppend 收集子路径。
				 */
				accumulate_append_subpath(cheapest_startup,
										  &startup.subpaths, NULL,
										  &startup.child_append_relid_sets);
				accumulate_append_subpath(cheapest_total,
										  &total.subpaths, NULL,
										  &total.child_append_relid_sets);

				if (cheapest_fractional)
					accumulate_append_subpath(cheapest_fractional,
											  &fractional.subpaths, NULL,
											  &fractional.child_append_relid_sets);
			}
		}

		/* ……并构建 Append 或 MergeAppend 路径 */
		if (match_partition_order)
		{
			/* 我们只需要 Append */
			add_path(rel, (Path *) create_append_path(root,
													  rel,
													  startup,
													  pathkeys,
													  NULL,
													  0,
													  false,
													  -1));
			if (startup_neq_total)
				add_path(rel, (Path *) create_append_path(root,
														  rel,
														  total,
														  pathkeys,
														  NULL,
														  0,
														  false,
														  -1));

			if (fractional.subpaths && fraction_neq_total)
				add_path(rel, (Path *) create_append_path(root,
														  rel,
														  fractional,
														  pathkeys,
														  NULL,
														  0,
														  false,
														  -1));
		}
		else
		{
			/* 我们需要 MergeAppend */
			add_path(rel, (Path *) create_merge_append_path(root,
															rel,
															startup.subpaths,
															startup.child_append_relid_sets,
															pathkeys,
															NULL));
			if (startup_neq_total)
				add_path(rel, (Path *) create_merge_append_path(root,
																rel,
																total.subpaths,
																total.child_append_relid_sets,
																pathkeys,
																NULL));

			if (fractional.subpaths && fraction_neq_total)
				add_path(rel, (Path *) create_merge_append_path(root,
																rel,
																fractional.subpaths,
																fractional.child_append_relid_sets,
																pathkeys,
																NULL));
		}
	}
}

/*
 * get_cheapest_parameterized_child_path
 * 		获取该关系上具有完全符合请求参数化的代价最低路径。
 *
 * 如果无法创建这样的路径，则返回 NULL。
 */
static Path *
get_cheapest_parameterized_child_path(PlannerInfo *root, RelOptInfo *rel,
									  Relids required_outer)
{
	Path	   *cheapest;
	ListCell   *lc;

	/*
	 * 查找所需参数化不超过请求范围的代价最低现有路径。如果它恰好具有所需的参数化，
	 * 我们就完成了。
	 */
	cheapest = get_cheapest_path_for_pathkeys(rel->pathlist,
											  NIL,
											  required_outer,
											  TOTAL_COST,
											  false);
	Assert(cheapest != NULL);
	if (bms_equal(PATH_REQ_OUTER(cheapest), required_outer))
		return cheapest;

	/*
	 * 否则，我们可以将现有路径 "reparameterize" 以匹配给定参数化，这实际上意味着下推
	 * 额外的连接过滤条件以在路径扫描期间检查。然而，某些现有路径可能已经检查了可用的
	 * 连接过滤条件，而其他路径可能没有；因此，不清楚哪条现有路径在重新参数化后代价
	 * 最低。我们必须遍历它们全部来找出来。
	 */
	cheapest = NULL;
	foreach(lc, rel->pathlist)
	{
		Path	   *path = (Path *) lfirst(lc);

		/* 如果它需要的参数化超出请求范围，则无法使用 */
		if (!bms_is_subset(PATH_REQ_OUTER(path), required_outer))
			continue;

		/*
		 * 重新参数化只会增加路径的代价，因此如果它已经比当前代价最低的路径更贵，就放弃它。
		 */
		if (cheapest != NULL &&
			compare_path_costs(cheapest, path, TOTAL_COST) <= 0)
			continue;

		/* 如有需要则重新参数化，然后重新检查代价 */
		if (!bms_equal(PATH_REQ_OUTER(path), required_outer))
		{
			path = reparameterize_path(root, path, required_outer, 1.0);
			if (path == NULL)
				continue;		/* 无法重新参数化此路径 */
			Assert(bms_equal(PATH_REQ_OUTER(path), required_outer));

			if (cheapest != NULL &&
				compare_path_costs(cheapest, path, TOTAL_COST) <= 0)
				continue;
		}

		/* 我们找到了一条新的最优路径 */
		cheapest = path;
	}

	/* 返回最优路径，如果未找到合适的候选路径则返回 NULL */
	return cheapest;
}

/*
 * accumulate_append_subpath
 * 		将子路径添加到正在为 Append 或 MergeAppend 构建的列表中。
 *
 * 子路径本身可能是 Append 或 MergeAppend 路径，在这种情况下我们可以 "去掉中间层"，
 * 直接将其子路径添加到我们自己的列表中。（我们不尝试更早执行此操作，因为我们需要
 * 对过滤条件应用两个层级的转换。）
 *
 * 注意如果以这种方式省略子 MergeAppend，我们实际上省略了一个排序步骤，这看起来
 * 没问题：如果父节点是 Append，其结果本来就是无序的；而如果父节点是 MergeAppend，
 * 在子关系上单独排序就没有意义。
 *
 * 通常，要么 path 是部分路径且 subpaths 是部分路径列表，要么 path 是非部分计划
 * 且 subpaths 是非部分计划列表。不过，如果 path 是并行感知的 Append，则将其部分
 * 路径子项添加到 subpaths，其余子项添加到 special_subpaths。如果后者为 NULL，
 * 则我们根本不展平该路径（除非它仅包含部分路径）。
 */
static void
accumulate_append_subpath(Path *path, List **subpaths, List **special_subpaths,
						  List **child_append_relid_sets)
{
	if (IsA(path, AppendPath))
	{
		AppendPath *apath = (AppendPath *) path;

		if (!apath->path.parallel_aware || apath->first_partial_path == 0)
		{
			*subpaths = list_concat(*subpaths, apath->subpaths);
			*child_append_relid_sets =
				lappend(*child_append_relid_sets, path->parent->relids);
			*child_append_relid_sets =
				list_concat(*child_append_relid_sets,
							apath->child_append_relid_sets);
			return;
		}
		else if (special_subpaths != NULL)
		{
			List	   *new_special_subpaths;

			/* 将 Parallel Append 拆分为部分子路径和非部分子路径 */
			*subpaths = list_concat(*subpaths,
									list_copy_tail(apath->subpaths,
												   apath->first_partial_path));
			new_special_subpaths = list_copy_head(apath->subpaths,
												  apath->first_partial_path);
			*special_subpaths = list_concat(*special_subpaths,
											new_special_subpaths);
			*child_append_relid_sets =
				lappend(*child_append_relid_sets, path->parent->relids);
			*child_append_relid_sets =
				list_concat(*child_append_relid_sets,
							apath->child_append_relid_sets);
			return;
		}
	}
	else if (IsA(path, MergeAppendPath))
	{
		MergeAppendPath *mpath = (MergeAppendPath *) path;

		*subpaths = list_concat(*subpaths, mpath->subpaths);
		*child_append_relid_sets =
			lappend(*child_append_relid_sets, path->parent->relids);
		*child_append_relid_sets =
			list_concat(*child_append_relid_sets,
						mpath->child_append_relid_sets);
		return;
	}

	*subpaths = lappend(*subpaths, path);
}

/*
 * get_singleton_append_subpath
 * 		返回 Append/MergeAppend 的单一子路径；如果它不是单子路径的
 * 		Append/MergeAppend，则直接返回 "path"。
 *
 * 作为副作用，每当我们返回单一子路径而非原始路径时，都将原始路径的 relid 集合
 * 添加到 child_append_relid_sets，以便这些 relid 不会从最终计划中完全消失。
 *
 * 注意："path" 不得是并行感知路径。
 */
static Path *
get_singleton_append_subpath(Path *path, List **child_append_relid_sets)
{
	Assert(!path->parallel_aware);

	if (IsA(path, AppendPath))
	{
		AppendPath *apath = (AppendPath *) path;

		if (list_length(apath->subpaths) == 1)
		{
			*child_append_relid_sets =
				lappend(*child_append_relid_sets, path->parent->relids);
			*child_append_relid_sets =
				list_concat(*child_append_relid_sets,
							apath->child_append_relid_sets);
			return (Path *) linitial(apath->subpaths);
		}
	}
	else if (IsA(path, MergeAppendPath))
	{
		MergeAppendPath *mpath = (MergeAppendPath *) path;

		if (list_length(mpath->subpaths) == 1)
		{
			*child_append_relid_sets =
				lappend(*child_append_relid_sets, path->parent->relids);
			*child_append_relid_sets =
				list_concat(*child_append_relid_sets,
							mpath->child_append_relid_sets);
			return (Path *) linitial(mpath->subpaths);
		}
	}

	return path;
}

/*
 * set_dummy_rel_pathlist
 * 	  为已被约束排除的关系构建哑路径
 *
 * 我们没有发明特殊的 "dummy" 路径类型，而是将其表示为没有成员的 AppendPath
 * （另见 IS_DUMMY_APPEND/IS_DUMMY_REL 宏）。
 *
 * （另见 mark_dummy_rel，它做的基本上是同一件事，但通常用于在我们已经为关系生成
 * 路径之后将其改为哑状态。）
 */
static void
set_dummy_rel_pathlist(RelOptInfo *rel)
{
	AppendPathInput in = {0};

	/* 设置哑规模估算 —— 我们将 attr_widths[] 保留为零 */
	rel->rows = 0;
	rel->reltarget->width = 0;

	/* 丢弃任何预先存在的路径；不再需要它们 */
	rel->pathlist = NIL;
	rel->partial_pathlist = NIL;

	/* 设置哑路径 */
	add_path(rel, (Path *) create_append_path(NULL, rel, in,
											  NIL, rel->lateral_relids,
											  0, false, -1));

	/*
	 * 我们立即设置代价最低路径字段，以防它们还指向某条已被丢弃的路径。这在当前用法中
	 * 是冗余的，因为 set_rel_pathlist 稍后会执行它，但代价很低，因此我们保留它以确保
	 * 安全并与 mark_dummy_rel 保持一致。
	 */
	set_cheapest(rel);
}

/*
 * find_window_run_conditions
 * 		确定 "wfunc" 是否确实为 WindowFunc，并调用其 prosupport 函数以确定
 * 		该函数的单调属性。然后查看 "opexpr" 是否可用于短路执行。
 *
 * 例如 row_number() over (order by ...) 总是产生比前一个大 1 的值。如果某人在
 * 子查询中使用了窗口函数，并在外层查询中用 WHERE 子句过滤行号 <= 10，那么一旦
 * 行号达到 11，我们不妨停止处理 windowagg。在这里我们检查 "opexpr" 是否可能帮助
 * 我们停止在 WindowAgg 节点中做无谓的额外处理。
 *
 * 如果调用者也应将 "opexpr" 用于其原始用途，则 "*keep_original" 设为 true。如果
 * 调用者可以假定运行条件将处理全部所需的过滤，则设为 false。
 *
 * 如果发现 "opexpr" 有用并已将其添加到 WindowFunc 的 runCondition，则返回 true。
 * 我们也会相应设置 *keep_original，并将 "attno"（偏移 FirstLowInvalidHeapAttributeNumber）
 * 添加到 *run_cond_attrs。如果无法使用 "opexpr"，则将 *keep_original 设为 true
 * 并返回 false。
 */
static bool
find_window_run_conditions(Query *subquery, AttrNumber attno,
						   WindowFunc *wfunc, OpExpr *opexpr, bool wfunc_left,
						   bool *keep_original, Bitmapset **run_cond_attrs)
{
	Oid			prosupport;
	Expr	   *otherexpr;
	SupportRequestWFuncMonotonic req;
	SupportRequestWFuncMonotonic *res;
	WindowClause *wclause;
	List	   *opinfos;
	OpExpr	   *runopexpr;
	Oid			runoperator;
	ListCell   *lc;

	*keep_original = true;

	while (IsA(wfunc, RelabelType))
		wfunc = (WindowFunc *) ((RelabelType *) wfunc)->arg;

	/* 我们只能处理窗口函数 */
	if (!IsA(wfunc, WindowFunc))
		return false;

	/* 如果 WindowFunc 中包含子计划，则无法使用 */
	if (contain_subplans((Node *) wfunc))
		return false;

	prosupport = get_func_support(wfunc->winfnoid);

	/* 检查 "wfunc" 是否有支持函数 */
	if (!OidIsValid(prosupport))
		return false;

	/* 获取 OpExpr 另一侧的 Expr */
	if (wfunc_left)
		otherexpr = lsecond(opexpr->args);
	else
		otherexpr = linitial(opexpr->args);

	/*
	 * 被比较的值在窗口分区的求值过程中不得变化。
	 */
	if (!is_pseudo_constant_clause((Node *) otherexpr))
		return false;

	/* 查找属于该窗口函数的窗口子句 */
	wclause = (WindowClause *) list_nth(subquery->windowClause,
										wfunc->winref - 1);

	req.type = T_SupportRequestWFuncMonotonic;
	req.window_func = wfunc;
	req.window_clause = wclause;

	/* 调用支持函数 */
	res = (SupportRequestWFuncMonotonic *)
		DatumGetPointer(OidFunctionCall1(prosupport,
										 PointerGetDatum(&req)));

	/*
	 * 如果该函数既非单调递增也非单调递减，则无需处理。
	 */
	if (res == NULL || res->monotonic == MONOTONICFUNC_NONE)
		return false;

	runopexpr = NULL;
	runoperator = InvalidOid;
	opinfos = get_op_index_interpretation(opexpr->opno);

	foreach(lc, opinfos)
	{
		OpIndexInterpretation *opinfo = (OpIndexInterpretation *) lfirst(lc);
		CompareType cmptype = opinfo->cmptype;

		/* handle < / <= */
		if (cmptype == COMPARE_LT || cmptype == COMPARE_LE)
		{
			/*
			 * 对于单调递增函数支持 <wfunc> op <pseudoconst> 形式的 < / <=，
			 * 对于单调递减函数支持 <pseudoconst> op <wfunc> 形式的 < / <=。
			 */
			if ((wfunc_left && (res->monotonic & MONOTONICFUNC_INCREASING)) ||
				(!wfunc_left && (res->monotonic & MONOTONICFUNC_DECREASING)))
			{
				*keep_original = false;
				runopexpr = opexpr;
				runoperator = opexpr->opno;
			}
			break;
		}
		/* handle > / >= */
		else if (cmptype == COMPARE_GT || cmptype == COMPARE_GE)
		{
			/*
			 * 对于单调递减函数支持 <wfunc> op <pseudoconst> 形式的 > / >=，
			 * 对于单调递增函数支持 <pseudoconst> op <wfunc> 形式的 > / >=。
			 */
			if ((wfunc_left && (res->monotonic & MONOTONICFUNC_DECREASING)) ||
				(!wfunc_left && (res->monotonic & MONOTONICFUNC_INCREASING)))
			{
				*keep_original = false;
				runopexpr = opexpr;
				runoperator = opexpr->opno;
			}
			break;
		}
		/* handle = */
		else if (cmptype == COMPARE_EQ)
		{
			CompareType newcmptype;

			/*
			 * 当同时单调递增和递减时，窗口函数的返回值每次都相同。我们可以直接将 "opexpr"
			 * 用作运行条件而无需修改它。
			 */
			if ((res->monotonic & MONOTONICFUNC_BOTH) == MONOTONICFUNC_BOTH)
			{
				*keep_original = false;
				runopexpr = opexpr;
				runoperator = opexpr->opno;
				break;
			}

			/*
			 * 当单调递增时，我们构造一个 <wfunc> <= <value> 或 <value> >= <wfunc> 的过滤条件，
			 * 以过滤掉高于等值条件中该值的结果。对于单调递减函数，我们希望过滤掉低于等值条件
			 * 中该值的结果。
			 */
			if (res->monotonic & MONOTONICFUNC_INCREASING)
				newcmptype = wfunc_left ? COMPARE_LE : COMPARE_GE;
			else
				newcmptype = wfunc_left ? COMPARE_GE : COMPARE_LE;

			/* 我们必须保留原始等值过滤条件 */
			*keep_original = true;
			runopexpr = opexpr;

			/* 确定用于 WindowFuncRunCondition 的操作符 */
			runoperator = get_opfamily_member_for_cmptype(opinfo->opfamily_id,
														  opinfo->oplefttype,
														  opinfo->oprighttype,
														  newcmptype);
			break;
		}
	}

	if (runopexpr != NULL)
	{
		WindowFuncRunCondition *wfuncrc;

		wfuncrc = makeNode(WindowFuncRunCondition);
		wfuncrc->opno = runoperator;
		wfuncrc->inputcollid = runopexpr->inputcollid;
		wfuncrc->wfunc_left = wfunc_left;
		wfuncrc->arg = copyObject(otherexpr);

		wfunc->runCondition = lappend(wfunc->runCondition, wfuncrc);

		/* 记录此 attno 已用于运行条件 */
		*run_cond_attrs = bms_add_member(*run_cond_attrs,
										 attno - FirstLowInvalidHeapAttributeNumber);
		return true;
	}

	/* 不支持的 OpExpr */
	return false;
}

/*
 * check_and_push_window_quals
 * 		检查 "clause" 是否为可以作为 "runCondition" 过滤条件推入 WindowFunc
 * 		的过滤条件。此类条件存在时，可以在执行期间跳过一些不必要的工作。
 *
 * "run_cond_attrs" 将填充我们为其下推了窗口过滤条件的子查询目标的所有目标列表
 * resno（偏移 FirstLowInvalidHeapAttributeNumber）。
 *
 * 如果调用者仍必须保留原始过滤条件则返回 true；如果调用者可以安全地忽略原始
 * 过滤条件（因为 WindowAgg 节点将使用 runCondition 停止返回元组）则返回 false。
 */
static bool
check_and_push_window_quals(Query *subquery, Node *clause,
							Bitmapset **run_cond_attrs)
{
	OpExpr	   *opexpr = (OpExpr *) clause;
	bool		keep_original = true;
	Var		   *var1;
	Var		   *var2;

	/* 我们只能使用带有 2 个操作数的 OpExpr */
	if (!IsA(opexpr, OpExpr))
		return true;

	if (list_length(opexpr->args) != 2)
		return true;

	/*
	 * 目前，我们将此优化限制为严格（strict）的 OpExpr。原因是执行期间一旦
	 * runcondition 变为 false，我们就会停止求值 WindowFunc。为了避免留下陈旧的窗口
	 * 函数结果值，我们将其设为 NULL。这里仅允许严格 OpExpr 可确保我们在顶层 WindowAgg
	 * 中正确过滤掉带有 NULL 的元组。
	 */
	set_opfuncid(opexpr);
	if (!func_strict(opexpr->opfuncid))
		return true;

	/*
	 * 检查引用子查询中窗口函数的普通 Var。如果找到任何此类 Var，我们将询问
	 * find_window_run_conditions() "opexpr" 是否可用作运行条件的一部分。
	 */

	/* 检查 OpExpr 的左侧 */
	var1 = linitial(opexpr->args);
	if (IsA(var1, Var) && var1->varattno > 0)
	{
		TargetEntry *tle = list_nth(subquery->targetList, var1->varattno - 1);
		WindowFunc *wfunc = (WindowFunc *) tle->expr;

		if (find_window_run_conditions(subquery, tle->resno, wfunc, opexpr,
									   true, &keep_original, run_cond_attrs))
			return keep_original;
	}

	/* 并检查右侧 */
	var2 = lsecond(opexpr->args);
	if (IsA(var2, Var) && var2->varattno > 0)
	{
		TargetEntry *tle = list_nth(subquery->targetList, var2->varattno - 1);
		WindowFunc *wfunc = (WindowFunc *) tle->expr;

		if (find_window_run_conditions(subquery, tle->resno, wfunc, opexpr,
									   false, &keep_original, run_cond_attrs))
			return keep_original;
	}

	return true;
}

/*
 * set_subquery_pathlist
 * 		为子查询 RTE 生成 SubqueryScan 访问路径
 *
 * 目前我们不支持通过将连接子句下推到子查询中来为子查询生成参数化路径；多次重新
 * 规划子查询以考虑不同备选方案似乎代价太高。（XXX 既然我们现在使用 Path，这一点
 * 值得重新考虑。）因此这里生成的路径仅在子查询包含 LATERAL 引用时才是参数化的，
 * 否则是非参数化的。只要这一点成立，就不需要独立的 set_subquery_size 阶段：
 * 直接立即生成路径即可。
 */
static void
set_subquery_pathlist(PlannerInfo *root, RelOptInfo *rel,
					  Index rti, RangeTblEntry *rte)
{
	Query	   *parse = root->parse;
	Query	   *subquery = rte->subquery;
	bool		trivial_pathtarget;
	Relids		required_outer;
	pushdown_safety_info safetyInfo;
	double		tuple_fraction;
	RelOptInfo *sub_final_rel;
	Bitmapset  *run_cond_attrs = NULL;
	ListCell   *lc;
	char	   *plan_name;

	/*
	 * 必须复制 Query，以便规划过程不会破坏 RTE 内容（确实非常需要修复规划器，使其
	 * 不要涂改输入……但可以先看看 remove_unused_subquery_outputs）。
	 */
	subquery = copyObject(subquery);

	/*
	 * 如果是 LATERAL 子查询，它可能包含当前查询层的一些 Var，因此即使我们不支持将
	 * 连接过滤条件下推到子查询中，也仍需要将其视为参数化路径。
	 */
	required_outer = rel->lateral_relids;

	/*
	 * 清零 subquery_is_pushdown_safe 的结果区域，以便它在递归时按需设置标志。
	 * 特别是，我们需要一个工作空间来跟踪列为何无法安全引用的原因。当我们发现子查询
	 * 第 i 列不适合用于下推的过滤条件时，这些原因会存储在 unsafeFlags[i] 内的位中。
	 */
	memset(&safetyInfo, 0, sizeof(safetyInfo));
	safetyInfo.unsafeFlags = (unsigned char *)
		palloc0((list_length(subquery->targetList) + 1) * sizeof(unsigned char));

	/*
	 * 如果子查询带有 "security_barrier" 标志，意味着它源自一个必须强制行级安全的
	 * 视图。那么我们不得下推包含泄漏函数的过滤条件。（理想情况下应在
	 * subquery_is_pushdown_safe 内部检查，但由于我们目前未将 RTE 传递给该函数，因此
	 * 必须在这里处理。）
	 */
	safetyInfo.unsafeLeaky = rte->security_barrier;

	/*
	 * 如果存在附加到子查询关系的任何约束子句，考虑将它们下推，使其成为子查询自身的
	 * WHERE 或 HAVING 过滤条件。此转换非常有用，因为与先计算所有子查询输出行再进行
	 * 过滤相比，它或许能让我们为子查询生成更好的计划。
	 *
	 * 有几种情况我们不能下推子句。涉及子查询本身的限制由 subquery_is_pushdown_safe()
	 * 检查；针对单个子句的限制由 qual_is_pushdown_safe() 检查。此外，我们不希望下推
	 * 伪常量（pseudoconstant）子句；最好让门控（gating）节点位于子查询之上。
	 *
	 * 未下推的子句将作为 SubqueryScan 节点的 qpqual 进行求值。
	 *
	 * XXX 是否存在某些情况，我们希望出于策略决策而不下推某个可下推的过滤条件，因为
	 * 那样会导致更差的计划？
	 */
	if (rel->baserestrictinfo != NIL &&
		subquery_is_pushdown_safe(subquery, subquery, &safetyInfo))
	{
		/* 可以考虑下推单个过滤条件 */
		List	   *upperrestrictlist = NIL;
		ListCell   *l;

		foreach(l, rel->baserestrictinfo)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(l);
			Node	   *clause = (Node *) rinfo->clause;

			if (rinfo->pseudoconstant)
			{
				upperrestrictlist = lappend(upperrestrictlist, rinfo);
				continue;
			}

			switch (qual_is_pushdown_safe(subquery, rti, rinfo, &safetyInfo))
			{
				case PUSHDOWN_SAFE:
					/* 将其下推 */
					subquery_push_qual(subquery, rte, rti, clause);
					break;

				case PUSHDOWN_WINDOWCLAUSE_RUNCOND:

					/*
					 * 由于无法将该过滤条件下推到子查询中，检查它是否恰好引用了窗口函数。如果是，
					 * 那么它或许可用于 WindowAgg 的 runCondition。
					 */
					if (!subquery->hasWindowFuncs ||
						check_and_push_window_quals(subquery, clause,
													&run_cond_attrs))
					{
						/*
						 * 子查询没有窗口函数，或者该子句不是合适的窗口运行条件过滤条件，又或者它是，
						 * 但原始子句也必须保留在上层查询中。
						 */
						upperrestrictlist = lappend(upperrestrictlist, rinfo);
					}
					break;

				case PUSHDOWN_UNSAFE:
					upperrestrictlist = lappend(upperrestrictlist, rinfo);
					break;
			}
		}
		rel->baserestrictinfo = upperrestrictlist;
		/* 我们不特意重新计算 baserestrict_min_security */
	}

	pfree(safetyInfo.unsafeFlags);

	/*
	 * 上层查询可能不会使用子查询的所有输出列；如果是这样，我们可以进行简化。传入
	 * 已下推到 WindowAgg 运行条件的属性，以确保不会误认为它们未被使用。
	 */
	remove_unused_subquery_outputs(subquery, rel, run_cond_attrs);

	/*
	 * 如果外层无需执行连接、聚合或排序，我们可以安全地将外层 tuple_fraction 传递给
	 * 子查询。否则，最好告诉子查询按完整获取进行规划。（XXX 这或许可以做得更智能……）
	 */
	if (parse->hasAggs ||
		parse->groupClause ||
		parse->groupingSets ||
		root->hasHavingQual ||
		parse->distinctClause ||
		parse->sortClause ||
		bms_membership(root->all_baserels) == BMS_MULTIPLE)
		tuple_fraction = 0.0;	/* 默认情况 */
	else
		tuple_fraction = root->tuple_fraction;

	/* plan_params 在当前查询层不应处于使用中 */
	Assert(root->plan_params == NIL);

	/* 为子查询生成 subroot 和 Path */
	plan_name = choose_plan_name(root->glob, rte->eref->aliasname, false);
	rel->subroot = subquery_planner(root->glob, subquery, plan_name,
									root, NULL, false, tuple_fraction, NULL);

	/* 隔离出此特定子计划所需的参数 */
	rel->subplan_params = root->plan_params;
	root->plan_params = NIL;

	/*
	 * 约束排除可能已证明该子查询为空。如果是这样，最好生成一条未经修饰的哑路径，
	 * 以便我们在此查询层识别出相应的优化机会。
	 */
	sub_final_rel = fetch_upper_rel(rel->subroot, UPPERREL_FINAL, NULL);

	if (IS_DUMMY_REL(sub_final_rel))
	{
		set_dummy_rel_pathlist(rel);
		return;
	}

	/*
	 * 为关系标记估算的输出行数、宽度等。注意必须在生成外层查询路径之前执行此操作，
	 * 否则 cost_subqueryscan 会报错。
	 */
	set_subquery_size_estimates(root, rel);

	/*
	 * 同时检测 reltarget 是否是平凡（trivial）的，以便我们将该信息传递给
	 * cost_subqueryscan（而不是多次重新推导）。如果它按顺序获取子计划的全部输出列，
	 * 则它是平凡的。
	 */
	if (list_length(rel->reltarget->exprs) != list_length(subquery->targetList))
		trivial_pathtarget = false;
	else
	{
		trivial_pathtarget = true;
		foreach(lc, rel->reltarget->exprs)
		{
			Node	   *node = (Node *) lfirst(lc);
			Var		   *var;

			if (!IsA(node, Var))
			{
				trivial_pathtarget = false;
				break;
			}
			var = (Var *) node;
			if (var->varno != rti ||
				var->varattno != foreach_current_index(lc) + 1)
			{
				trivial_pathtarget = false;
				break;
			}
		}
	}

	/*
	 * 对于 subquery_planner 生成的每条 Path，在外层查询中创建一条 SubqueryScanPath。
	 */
	foreach(lc, sub_final_rel->pathlist)
	{
		Path	   *subpath = (Path *) lfirst(lc);
		List	   *pathkeys;

		/* 将子路径的路径键转换为外层表示 */
		pathkeys = convert_subquery_pathkeys(root,
											 rel,
											 subpath->pathkeys,
											 make_tlist_from_pathtarget(subpath->pathtarget));

		/* 使用此子路径生成外层路径 */
		add_path(rel, (Path *)
				 create_subqueryscan_path(root, rel, subpath,
										  trivial_pathtarget,
										  pathkeys, required_outer));
	}

	/* 如果外层关系允许并行，对部分路径做同样处理。 */
	if (rel->consider_parallel && bms_is_empty(required_outer))
	{
		/* 如果 consider_parallel 为 false，则不应有部分路径。 */
		Assert(sub_final_rel->consider_parallel ||
			   sub_final_rel->partial_pathlist == NIL);

		/* 对部分路径做同样处理。 */
		foreach(lc, sub_final_rel->partial_pathlist)
		{
			Path	   *subpath = (Path *) lfirst(lc);
			List	   *pathkeys;

			/* 将子路径的路径键转换为外层表示 */
			pathkeys = convert_subquery_pathkeys(root,
												 rel,
												 subpath->pathkeys,
												 make_tlist_from_pathtarget(subpath->pathtarget));

			/* 使用此子路径生成外层路径 */
			add_partial_path(rel, (Path *)
							 create_subqueryscan_path(root, rel, subpath,
													  trivial_pathtarget,
													  pathkeys,
													  required_outer));
		}
	}
}

/*
 * set_function_pathlist
 * 		为函数 RTE 构建（单一）访问路径
 */
static void
set_function_pathlist(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	Relids		required_outer;
	List	   *pathkeys = NIL;

	/*
	 * 我们不支持将连接子句下推到函数扫描的过滤条件中，但由于函数表达式中的 LATERAL
	 * 引用，它仍可能需要参数化。
	 */
	required_outer = rel->lateral_relids;

	/*
	 * 除非使用了 ORDINALITY，否则结果被视为无序；如果使用了 ORDINALITY，则按序号列
	 * （最后一列）有序。通过检查等价类中对该 Var 的使用，看看我们是否关心其顺序。
	 */
	if (rte->funcordinality)
	{
		AttrNumber	ordattno = rel->max_attr;
		Var		   *var = NULL;
		ListCell   *lc;

		/*
		 * 关系的目标列表中是否有该列的 Var？如果没有，则查询未引用序号列，或者至少没有以
		 * 对排序有趣的方式引用它。
		 */
		foreach(lc, rel->reltarget->exprs)
		{
			Var		   *node = (Var *) lfirst(lc);

			/* 检查 varno/varlevelsup 只是为了保险 */
			if (IsA(node, Var) &&
				node->varattno == ordattno &&
				node->varno == rel->relid &&
				node->varlevelsup == 0)
			{
				var = node;
				break;
			}
		}

		/*
		 * 尝试使用 int8 排序为此 Var 构建路径键。我们告诉 build_expression_pathkey 不要
		 * 构建任何新的等价类；如果该 Var 尚未出现在某个 EC 中，说明没有地方关心其排序。
		 */
		if (var)
			pathkeys = build_expression_pathkey(root,
												(Expr *) var,
												Int8LessOperator,
												rel->relids,
												false);
	}

	/* 生成合适的路径 */
	add_path(rel, create_functionscan_path(root, rel,
										   pathkeys, required_outer));
}

/*
 * set_values_pathlist
 * 		为 VALUES RTE 构建（单一）访问路径
 */
static void
set_values_pathlist(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	Relids		required_outer;

	/*
	 * 我们不支持将连接子句下推到值扫描的过滤条件中，但由于 values 表达式中的 LATERAL
	 * 引用，它仍可能需要参数化。
	 */
	required_outer = rel->lateral_relids;

	/* 生成合适的路径 */
	add_path(rel, create_valuesscan_path(root, rel, required_outer));
}

/*
 * set_tablefunc_pathlist
 * 		为表函数 RTE 构建（单一）访问路径
 */
static void
set_tablefunc_pathlist(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	Relids		required_outer;

	/*
	 * 我们不支持将连接子句下推到 tablefunc 扫描的过滤条件中，但由于函数表达式中的
	 * LATERAL 引用，它仍可能需要参数化。
	 */
	required_outer = rel->lateral_relids;

	/* 生成合适的路径 */
	add_path(rel, create_tablefuncscan_path(root, rel,
											required_outer));
}

/*
 * set_cte_pathlist
 * 		为非自引用 CTE RTE 构建（单一）访问路径
 *
 * 不需要独立的 set_cte_size 阶段，因为我们不支持为 CTE 构建连接过滤条件参数化路径。
 */
static void
set_cte_pathlist(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	Path	   *ctepath;
	Plan	   *cteplan;
	PlannerInfo *cteroot;
	Index		levelsup;
	List	   *pathkeys;
	int			ndx;
	ListCell   *lc;
	int			plan_id;
	Relids		required_outer;

	/*
	 * 查找被引用的 CTE，并定位此前为它生成的路径和计划。
	 */
	levelsup = rte->ctelevelsup;
	cteroot = root;
	while (levelsup-- > 0)
	{
		cteroot = cteroot->parent_root;
		if (!cteroot)			/* 不应发生 */
			elog(ERROR, "bad levelsup for CTE \"%s\"", rte->ctename);
	}

	/*
	 * 注意：如果仍在规划 CTE（即这是来自另一个 CTE 的侧向引用），cte_plan_ids 可能
	 * 比 cteList 短。因此这里绝不能使用 forboth。
	 */
	ndx = 0;
	foreach(lc, cteroot->parse->cteList)
	{
		CommonTableExpr *cte = (CommonTableExpr *) lfirst(lc);

		if (strcmp(cte->ctename, rte->ctename) == 0)
			break;
		ndx++;
	}
	if (lc == NULL)				/* 不应发生 */
		elog(ERROR, "could not find CTE \"%s\"", rte->ctename);
	if (ndx >= list_length(cteroot->cte_plan_ids))
		elog(ERROR, "could not find plan for CTE \"%s\"", rte->ctename);
	plan_id = list_nth_int(cteroot->cte_plan_ids, ndx);
	if (plan_id <= 0)
		elog(ERROR, "no plan was made for CTE \"%s\"", rte->ctename);

	Assert(list_length(root->glob->subpaths) == list_length(root->glob->subplans));
	ctepath = (Path *) list_nth(root->glob->subpaths, plan_id - 1);
	cteplan = (Plan *) list_nth(root->glob->subplans, plan_id - 1);

	/* 为关系标记估算的输出行数、宽度等 */
	set_cte_size_estimates(root, rel, cteplan->plan_rows);

	/* 将 ctepath 的路径键转换为外层查询表示 */
	pathkeys = convert_subquery_pathkeys(root,
										 rel,
										 ctepath->pathkeys,
										 cteplan->targetlist);

	/*
	 * 我们不支持将连接子句下推到 CTE 扫描的过滤条件中，但由于其目标列表中的 LATERAL
	 * 引用，它仍可能需要参数化。
	 */
	required_outer = rel->lateral_relids;

	/* 生成合适的路径 */
	add_path(rel, create_ctescan_path(root, rel, pathkeys, required_outer));
}

/*
 * set_namedtuplestore_pathlist
 * 		为命名 tuplestore RTE 构建（单一）访问路径
 *
 * 不需要独立的 set_namedtuplestore_size 阶段，因为我们不支持为 tuplestore 构建
 * 连接过滤条件参数化路径。
 */
static void
set_namedtuplestore_pathlist(PlannerInfo *root, RelOptInfo *rel,
							 RangeTblEntry *rte)
{
	Relids		required_outer;

	/* 为关系标记估算的输出行数、宽度等 */
	set_namedtuplestore_size_estimates(root, rel);

	/*
	 * 我们不支持将连接子句下推到 tuplestore 扫描的过滤条件中，但由于其目标列表中的
	 * LATERAL 引用，它仍可能需要参数化。
	 */
	required_outer = rel->lateral_relids;

	/* 生成合适的路径 */
	add_path(rel, create_namedtuplestorescan_path(root, rel, required_outer));
}

/*
 * set_result_pathlist
 * 		为 RTE_RESULT RTE 构建（单一）访问路径
 *
 * 不需要独立的 set_result_size 阶段，因为我们不支持为这些 RTE 构建连接过滤条件
 * 参数化路径。
 */
static void
set_result_pathlist(PlannerInfo *root, RelOptInfo *rel,
					RangeTblEntry *rte)
{
	Relids		required_outer;

	/* 为关系标记估算的输出行数、宽度等 */
	set_result_size_estimates(root, rel);

	/*
	 * 我们不支持将连接子句下推到 Result 扫描的过滤条件中，但由于其目标列表中的
	 * LATERAL 引用，它仍可能需要参数化。
	 */
	required_outer = rel->lateral_relids;

	/* 生成合适的路径 */
	add_path(rel, create_resultscan_path(root, rel, required_outer));
}

/*
 * set_worktable_pathlist
 * 		为自引用 CTE RTE 构建（单一）访问路径
 *
 * 不需要独立的 set_worktable_size 阶段，因为我们不支持为 CTE 构建连接过滤条件
 * 参数化路径。
 */
static void
set_worktable_pathlist(PlannerInfo *root, RelOptInfo *rel, RangeTblEntry *rte)
{
	Path	   *ctepath;
	PlannerInfo *cteroot;
	Index		levelsup;
	Relids		required_outer;

	/*
	 * 我们需要找到非递归项的路径，它位于处理递归 UNION 的规划层中，即比 CTE 来源层
	 * 低 *一层*。
	 */
	levelsup = rte->ctelevelsup;
	if (levelsup == 0)			/* 不应发生 */
		elog(ERROR, "bad levelsup for CTE \"%s\"", rte->ctename);
	levelsup--;
	cteroot = root;
	while (levelsup-- > 0)
	{
		cteroot = cteroot->parent_root;
		if (!cteroot)			/* 不应发生 */
			elog(ERROR, "bad levelsup for CTE \"%s\"", rte->ctename);
	}
	ctepath = cteroot->non_recursive_path;
	if (!ctepath)				/* 不应发生 */
		elog(ERROR, "could not find path for CTE \"%s\"", rte->ctename);

	/* 为关系标记估算的输出行数、宽度等 */
	set_cte_size_estimates(root, rel, ctepath->rows);

	/*
	 * 我们不支持将连接子句下推到工作表（worktable）扫描的过滤条件中，但由于其目标
	 * 列表中的 LATERAL 引用，它仍可能需要参数化。（考虑到对递归引用的限制，我不确定
	 * 这是否真的可能发生，但支持起来很容易。）
	 */
	required_outer = rel->lateral_relids;

	/* 生成合适的路径 */
	add_path(rel, create_worktablescan_path(root, rel, required_outer));
}

/*
 * generate_gather_paths
 * 		通过在部分路径之上压入 Gather 或 Gather Merge，为关系生成并行访问路径。
 *
 * 在完成指定关系所有部分路径的创建之前，不得调用此函数。（否则，add_partial_path
 * 可能会删除某个 GatherPath 或 GatherMergePath 正在引用的路径。）
 *
 * 如果是在为扫描或连接关系生成路径，override_rows 将为 false，我们直接使用关系的
 * 规模估算。不过当为部分分组或部分去重（distinct）路径调用时，我们需要覆盖行数
 * 估算。（这里使用的特定值未必是最优的，但底层关系没有估算值，所以我们必须做点
 * 什么。）
 */
void
generate_gather_paths(PlannerInfo *root, RelOptInfo *rel, bool override_rows)
{
	Path	   *cheapest_partial_path;
	Path	   *simple_gather_path;
	ListCell   *lc;
	double		rows;
	double	   *rowsp = NULL;

	/* 如果没有部分路径，这里无需做任何操作。 */
	if (rel->partial_pathlist == NIL)
		return;

	/* 是否应当覆盖关系的行数估算？ */
	if (override_rows)
		rowsp = &rows;

	/*
	 * Gather 的输出总是无序的，因此只有一条部分路径值得关注：代价最低的那条。由于
	 * add_partial_path 的工作方式，它将位于 partial_pathlist 的最前面。
	 */
	cheapest_partial_path = linitial(rel->partial_pathlist);
	rows = compute_gather_rows(cheapest_partial_path);
	simple_gather_path = (Path *)
		create_gather_path(root, rel, cheapest_partial_path, rel->reltarget,
						   NULL, rowsp);
	add_path(rel, simple_gather_path);

	/*
	 * 对于每种有用的排序，我们都可以考虑一个保序的 Gather Merge。
	 */
	foreach(lc, rel->partial_pathlist)
	{
		Path	   *subpath = (Path *) lfirst(lc);
		GatherMergePath *path;

		if (subpath->pathkeys == NIL)
			continue;

		rows = compute_gather_rows(subpath);
		path = create_gather_merge_path(root, rel, subpath, rel->reltarget,
										subpath->pathkeys, NULL, rowsp);
		add_path(rel, &path->path);
	}
}

/*
 * get_useful_pathkeys_for_relation
 * 		确定关系的哪些排序可能有用。
 *
 * 获取已排序的数据可能很有用，要么是因为请求的顺序匹配我们正在规划的整体查询的
 * 最终输出顺序，要么是因为它能支持高效的归并连接。这里我们尝试找出要考虑哪些
 * 路径键。
 *
 * 这允许我们在 Gather Merge 节点下的索引扫描之上执行增量排序，即并行化的增量
 * 排序。
 *
 * 如果 require_parallel_safe 为 true，我们还要求表达式是并行安全的（这允许将
 * 排序下推到 Gather Merge 下方）。
 *
 * XXX 目前这只会返回包含单一元素的列表，因为它只查看 query_pathkeys。所以我们
 * 或许可以直接返回路径键，但将来似乎很可能会考虑其他排序。例如，我们可能想考虑
 * 对归并连接有用的路径键。
 */
static List *
get_useful_pathkeys_for_relation(PlannerInfo *root, RelOptInfo *rel,
								 bool require_parallel_safe)
{
	List	   *useful_pathkeys_list = NIL;

	/*
	 * 考虑 query_pathkeys 总是值得的，因为当我们有一条部分预排序的路径可用时，它
	 * 可能使我们避免完全排序，或者允许将完全排序推入查询的并行部分。
	 */
	if (root->query_pathkeys)
	{
		ListCell   *lc;
		int			npathkeys = 0;	/* 有用的路径键 */

		foreach(lc, root->query_pathkeys)
		{
			PathKey    *pathkey = (PathKey *) lfirst(lc);
			EquivalenceClass *pathkey_ec = pathkey->pk_eclass;

			/*
			 * 我们只能为包含可从当前关系的 reltarget 计算且可安全提前计算的 EC 成员的路径键
			 * 构建排序，因此一旦发现不含此类成员的路径键，就忽略列表的其余部分。
			 *
			 * 返回满足此要求的 pathkeys 列表的任何前缀仍然值得，因为我们也许能执行增量排序。
			 *
			 * 如果有要求，还要确保排序表达式是并行安全的。
			 */
			if (!relation_can_be_sorted_early(root, rel, pathkey_ec,
											  require_parallel_safe))
				break;

			npathkeys++;
		}

		/*
		 * 整个 query_pathkeys 列表都匹配，因此直接追加它，以便通过比较列表指针来轻松
		 * 比较路径键。但如果不得不截断路径键，就必须进行复制。
		 */
		if (npathkeys == list_length(root->query_pathkeys))
			useful_pathkeys_list = lappend(useful_pathkeys_list,
										   root->query_pathkeys);
		else if (npathkeys > 0)
			useful_pathkeys_list = lappend(useful_pathkeys_list,
										   list_copy_head(root->query_pathkeys,
														  npathkeys));
	}

	return useful_pathkeys_list;
}

/*
 * generate_useful_gather_paths
 * 		通过在部分路径之上压入 Gather 或 Gather Merge，为关系生成并行访问路径。
 *
 * 与普通的 generate_gather_paths 不同，此函数既查看输入路径的路径键（旨在保留
 * 排序），也考虑可能对 Gather Merge 节点上方节点有用的排序，并尝试添加排序
 * （常规排序或增量排序）以提供该顺序。
 */
void
generate_useful_gather_paths(PlannerInfo *root, RelOptInfo *rel, bool override_rows)
{
	ListCell   *lc;
	double		rows;
	double	   *rowsp = NULL;
	List	   *useful_pathkeys_list = NIL;
	Path	   *cheapest_partial_path = NULL;

	/* 如果没有部分路径，这里无需做任何操作。 */
	if (rel->partial_pathlist == NIL)
		return;

	/* 是否应当覆盖关系的行数估算？ */
	if (override_rows)
		rowsp = &rows;

	/* 生成常规的 gather (merge) 路径 */
	generate_gather_paths(root, rel, override_rows);

	/* 为感兴趣的排序考虑增量排序 */
	useful_pathkeys_list = get_useful_pathkeys_for_relation(root, rel, true);

	/* 用于显式（完全）排序路径 */
	cheapest_partial_path = linitial(rel->partial_pathlist);

	/*
	 * 为每种感兴趣的排序考虑已排序路径。我们同时生成增量排序和完全排序。
	 */
	foreach(lc, useful_pathkeys_list)
	{
		List	   *useful_pathkeys = lfirst(lc);
		ListCell   *lc2;
		bool		is_sorted;
		int			presorted_keys;

		foreach(lc2, rel->partial_pathlist)
		{
			Path	   *subpath = (Path *) lfirst(lc2);
			GatherMergePath *path;

			is_sorted = pathkeys_count_contained_in(useful_pathkeys,
													subpath->pathkeys,
													&presorted_keys);

			/*
			 * 我们无需考虑子路径已经完全有序的情况，因为 generate_gather_paths 已经为每条
			 * 带有路径键的子路径创建了 Gather Merge 路径。
			 *
			 * 不过既然子路径已经有序，我们就知道无需考虑在其上添加排序（完全或增量），因此
			 * 可以在这里 continue。
			 */
			if (is_sorted)
				continue;

			/*
			 * 至少尝试对代价最低的路径进行排序，也尝试对任何已经部分有序的路径进行增量排序
			 * （禁用增量排序时，无需处理带有预排序键的路径，除非它是代价最低的输入路径）。
			 */
			if (subpath != cheapest_partial_path &&
				(presorted_keys == 0 || !enable_incremental_sort))
				continue;

			/*
			 * 对于未预排序的任何路径，或在禁用增量排序时，考虑常规排序。我们无需在同一路径
			 * 上同时考虑排序和增量排序。我们假定在存在预排序键时，增量排序总是更快。
			 *
			 * 这与 generate_gather_paths 中创建的 gather 路径并不冗余，因为前者不生成有序
			 * 输出。这里我们添加显式排序以匹配有用的排序顺序。
			 */
			if (presorted_keys == 0 || !enable_incremental_sort)
			{
				subpath = (Path *) create_sort_path(root,
													rel,
													subpath,
													useful_pathkeys,
													-1.0);
			}
			else
				subpath = (Path *) create_incremental_sort_path(root,
																rel,
																subpath,
																useful_pathkeys,
																presorted_keys,
																-1);
			rows = compute_gather_rows(subpath);
			path = create_gather_merge_path(root, rel,
											subpath,
											rel->reltarget,
											subpath->pathkeys,
											NULL,
											rowsp);

			add_path(rel, &path->path);
		}
	}
}

/*
 * generate_grouped_paths
 * 		通过在未分组关系的路径之上添加基于排序和基于哈希的部分聚合路径，为分组
 * 		关系生成路径。
 *
 * 所需信息由存储在 "grouped_rel" 中的 RelAggInfo 结构提供。
 */
void
generate_grouped_paths(PlannerInfo *root, RelOptInfo *grouped_rel,
					   RelOptInfo *rel)
{
	RelAggInfo *agg_info = grouped_rel->agg_info;
	AggClauseCosts agg_costs;
	bool		can_hash;
	bool		can_sort;
	Path	   *cheapest_total_path = NULL;
	Path	   *cheapest_partial_path = NULL;
	double		dNumGroups = 0;
	double		dNumPartialGroups = 0;
	List	   *group_pathkeys = NIL;

	if (IS_DUMMY_REL(rel))
	{
		mark_dummy_rel(grouped_rel);
		return;
	}

	/*
	 * 我们仅将部分聚合下推到连接树中被认为有用的最低可能层级。
	 */
	if (!bms_equal(agg_info->apply_agg_at, rel->relids) ||
		!agg_info->agg_useful)
		return;

	MemSet(&agg_costs, 0, sizeof(AggClauseCosts));
	get_agg_clause_costs(root, AGGSPLIT_INITIAL_SERIAL, &agg_costs);

	/*
	 * 确定是否可以对分组执行基于排序的实现，并在该情况下生成表示分组要求的路径键。
	 */
	can_sort = grouping_is_sortable(agg_info->group_clauses);
	if (can_sort)
	{
		RelOptInfo *top_grouped_rel;
		List	   *top_group_tlist;

		top_grouped_rel = IS_OTHER_REL(rel) ?
			rel->top_parent->grouped_rel : grouped_rel;
		top_group_tlist =
			make_tlist_from_pathtarget(top_grouped_rel->agg_info->target);

		group_pathkeys =
			make_pathkeys_for_sortclauses(root, agg_info->group_clauses,
										  top_group_tlist);
	}

	/*
	 * 确定是否应考虑基于哈希的分组实现。
	 */
	Assert(root->numOrderedAggs == 0);
	can_hash = (agg_info->group_clauses != NIL &&
				grouping_is_hashable(agg_info->group_clauses));

	/*
	 * 考虑是否应生成部分聚合的非部分路径。只有在我们拥有非部分路径时才能这样做。
	 */
	if (rel->pathlist != NIL)
	{
		cheapest_total_path = rel->cheapest_total_path;
		Assert(cheapest_total_path != NULL);
	}

	/*
	 * 如果 grouped_rel 允许并行，则应考虑生成部分分组的部分路径。不过如果未分组关系
	 * 没有部分路径，我们就无法这样做。
	 */
	if (grouped_rel->consider_parallel && rel->partial_pathlist != NIL)
	{
		cheapest_partial_path = linitial(rel->partial_pathlist);
		Assert(cheapest_partial_path != NULL);
	}

	/* 估算部分分组的数量。 */
	if (cheapest_total_path != NULL)
		dNumGroups = estimate_num_groups(root,
										 agg_info->group_exprs,
										 cheapest_total_path->rows,
										 NULL, NULL);
	if (cheapest_partial_path != NULL)
		dNumPartialGroups = estimate_num_groups(root,
												agg_info->group_exprs,
												cheapest_partial_path->rows,
												NULL, NULL);

	if (can_sort && cheapest_total_path != NULL)
	{
		ListCell   *lc;

		/*
		 * 使用任何可用的适当排序的路径作为输入，同时也考虑对总代价最低的路径进行排序，
		 * 以及对任何带有预排序键的路径执行增量排序。
		 *
		 * 为了节省规划时间，除非参数化输入路径是总代价最低的路径，否则我们忽略它们。
		 */
		foreach(lc, rel->pathlist)
		{
			Path	   *input_path = (Path *) lfirst(lc);
			Path	   *path;
			bool		is_sorted;
			int			presorted_keys;

			/*
			 * 忽略不是总代价最低路径的参数化路径。
			 */
			if (input_path->param_info &&
				input_path != cheapest_total_path)
				continue;

			is_sorted = pathkeys_count_contained_in(group_pathkeys,
													input_path->pathkeys,
													&presorted_keys);

			/*
			 * 忽略未适当排序或部分排序的路径，除非它们是总代价最低的路径（禁用增量排序时，
			 * 无需处理带有预排序键的路径）。
			 */
			if (!is_sorted && input_path != cheapest_total_path &&
				(presorted_keys == 0 || !enable_incremental_sort))
				continue;

			/*
			 * 由于该路径源自不知道急切聚合的非分组关系，我们必须确保它为部分聚合提供正确的
			 * 输入。
			 */
			path = (Path *) create_projection_path(root,
												   grouped_rel,
												   input_path,
												   agg_info->agg_input);

			if (!is_sorted)
			{
				/*
				 * 我们无需同时考虑排序和增量排序。没有预排序键时直接做常规排序，有预排序键时
				 * 做增量排序。
				 */
				if (presorted_keys == 0 || !enable_incremental_sort)
					path = (Path *) create_sort_path(root,
													 grouped_rel,
													 path,
													 group_pathkeys,
													 -1.0);
				else
					path = (Path *) create_incremental_sort_path(root,
																 grouped_rel,
																 path,
																 group_pathkeys,
																 presorted_keys,
																 -1.0);
			}

			/*
			 * qual 为 NIL，因为在聚合的最终值已知之前无法对 HAVING 子句求值。
			 */
			path = (Path *) create_agg_path(root,
											grouped_rel,
											path,
											agg_info->target,
											AGG_SORTED,
											AGGSPLIT_INITIAL_SERIAL,
											agg_info->group_clauses,
											NIL,
											&agg_costs,
											dNumGroups);

			add_path(grouped_rel, path);
		}
	}

	if (can_sort && cheapest_partial_path != NULL)
	{
		ListCell   *lc;

		/* 与上述逻辑类似，但用于部分路径。 */
		foreach(lc, rel->partial_pathlist)
		{
			Path	   *input_path = (Path *) lfirst(lc);
			Path	   *path;
			bool		is_sorted;
			int			presorted_keys;

			is_sorted = pathkeys_count_contained_in(group_pathkeys,
													input_path->pathkeys,
													&presorted_keys);

			/*
			 * 忽略未适当排序或部分排序的路径，除非它们是代价最低的部分路径（禁用增量排序时，
			 * 无需处理带有预排序键的路径）。
			 */
			if (!is_sorted && input_path != cheapest_partial_path &&
				(presorted_keys == 0 || !enable_incremental_sort))
				continue;

			/*
			 * 由于该路径源自不知道急切聚合的非分组关系，我们必须确保它为部分聚合提供正确的
			 * 输入。
			 */
			path = (Path *) create_projection_path(root,
												   grouped_rel,
												   input_path,
												   agg_info->agg_input);

			if (!is_sorted)
			{
				/*
				 * 我们无需同时考虑排序和增量排序。没有预排序键时直接做常规排序，有预排序键时
				 * 做增量排序。
				 */
				if (presorted_keys == 0 || !enable_incremental_sort)
					path = (Path *) create_sort_path(root,
													 grouped_rel,
													 path,
													 group_pathkeys,
													 -1.0);
				else
					path = (Path *) create_incremental_sort_path(root,
																 grouped_rel,
																 path,
																 group_pathkeys,
																 presorted_keys,
																 -1.0);
			}

			/*
			 * qual 为 NIL，因为在聚合的最终值已知之前无法对 HAVING 子句求值。
			 */
			path = (Path *) create_agg_path(root,
											grouped_rel,
											path,
											agg_info->target,
											AGG_SORTED,
											AGGSPLIT_INITIAL_SERIAL,
											agg_info->group_clauses,
											NIL,
											&agg_costs,
											dNumPartialGroups);

			add_partial_path(grouped_rel, path);
		}
	}

	/*
	 * 在可能的情况下添加一条部分分组的 HashAgg 路径
	 */
	if (can_hash && cheapest_total_path != NULL)
	{
		Path	   *path;

		/*
		 * 由于该路径源自不知道急切聚合的非分组关系，我们必须确保它为部分聚合提供正确的
		 * 输入。
		 */
		path = (Path *) create_projection_path(root,
											   grouped_rel,
											   cheapest_total_path,
											   agg_info->agg_input);

		/*
		 * qual 为 NIL，因为在聚合的最终值已知之前无法对 HAVING 子句求值。
		 */
		path = (Path *) create_agg_path(root,
										grouped_rel,
										path,
										agg_info->target,
										AGG_HASHED,
										AGGSPLIT_INITIAL_SERIAL,
										agg_info->group_clauses,
										NIL,
										&agg_costs,
										dNumGroups);

		add_path(grouped_rel, path);
	}

	/*
	 * 现在在可能的情况下添加一条部分分组的 HashAgg 部分路径
	 */
	if (can_hash && cheapest_partial_path != NULL)
	{
		Path	   *path;

		/*
		 * 由于该路径源自不知道急切聚合的非分组关系，我们必须确保它为部分聚合提供正确的
		 * 输入。
		 */
		path = (Path *) create_projection_path(root,
											   grouped_rel,
											   cheapest_partial_path,
											   agg_info->agg_input);

		/*
		 * qual 为 NIL，因为在聚合的最终值已知之前无法对 HAVING 子句求值。
		 */
		path = (Path *) create_agg_path(root,
										grouped_rel,
										path,
										agg_info->target,
										AGG_HASHED,
										AGGSPLIT_INITIAL_SERIAL,
										agg_info->group_clauses,
										NIL,
										&agg_costs,
										dNumPartialGroups);

		add_partial_path(grouped_rel, path);
	}
}

/*
 * make_rel_from_joinlist
 * 	  使用 "joinlist" 指导连接路径搜索来构建访问路径。
 *
 * 有关 joinlist 数据结构的定义，参见 deconstruct_jointree() 的注释。
 */
static RelOptInfo *
make_rel_from_joinlist(PlannerInfo *root, List *joinlist)
{
	int			levels_needed;
	List	   *initial_rels;
	ListCell   *jl;

	/*
	 * 统计子 joinlist 节点的数量。这是我们必须用来考虑子结点所有连接方式的动态规划
	 * 算法的深度。
	 */
	levels_needed = list_length(joinlist);

	if (levels_needed <= 0)
		return NULL;			/* 无需操作？ */

	/*
	 * 构造一个与子 joinlist 节点对应的关系列表。其中可能同时包含基关系和根据子
	 * joinlist 构造的关系。
	 */
	initial_rels = NIL;
	foreach(jl, joinlist)
	{
		Node	   *jlnode = (Node *) lfirst(jl);
		RelOptInfo *thisrel;

		if (IsA(jlnode, RangeTblRef))
		{
			int			varno = ((RangeTblRef *) jlnode)->rtindex;

			thisrel = find_base_rel(root, varno);
		}
		else if (IsA(jlnode, List))
		{
			/* 递归处理子问题 */
			thisrel = make_rel_from_joinlist(root, (List *) jlnode);
		}
		else
		{
			elog(ERROR, "unrecognized joinlist node type: %d",
				 (int) nodeTag(jlnode));
			thisrel = NULL;		/* 让编译器保持安静 */
		}

		initial_rels = lappend(initial_rels, thisrel);
	}

	if (levels_needed == 1)
	{
		/*
		 * 只有一个 joinlist 节点，因此我们已经完成。
		 */
		return (RelOptInfo *) linitial(initial_rels);
	}
	else
	{
		/*
		 * 使用插件、GEQO 或常规连接搜索代码来考虑我们可能连接这些关系的不同顺序。
		 *
		 * 我们将 initial_rels 列表放入 PlannerInfo 字段中，因为 has_legal_joinclause()
		 * 需要查看它（真难看 :-(）。
		 */
		root->initial_rels = initial_rels;

		if (join_search_hook)
			return (*join_search_hook) (root, levels_needed, initial_rels);
		else if (enable_geqo && levels_needed >= geqo_threshold)
			return geqo(root, levels_needed, initial_rels);
		else
			return standard_join_search(root, levels_needed, initial_rels);
	}
}

/*
 * standard_join_search
 * 	  通过不断寻找将组件关系连接成连接关系的方法，查找查询的可能连接路径。
 *
 * "levels_needed" 是所需的迭代次数，即查询中独立连接树项的数量。该值 > 1。
 *
 * "initial_rels" 是每个独立连接树项对应的 RelOptInfo 节点列表。这些是要连接在
 * 一起的组件。注意 levels_needed == list_length(initial_rels)。
 *
 * 返回最终层级的连接关系，即把所有原始关系连接在一起的结果关系。必须为该关系及
 * 所有必需的子关系提供至少一条实现路径。
 *
 * 为了支持通过改变连接搜索算法来修改规划器行为的可加载插件，我们提供了一个钩子
 * 变量，允许插件替换或补充此函数。任何此类钩子都必须返回与标准代码相同的最终
 * 连接关系，但它可以附加不同的实现路径集合，并且只需实例化这些路径所需的子
 * joinrel。
 *
 * 插件作者请注意：standard_join_search() 期间调用的函数会修改
 * root->join_rel_list 和 root->join_rel_hash。如果你想执行不止一次连接顺序搜索，
 * 可能需要保存并恢复这些数据结构的原始状态。示例请参见 geqo_eval()。
 */
RelOptInfo *
standard_join_search(PlannerInfo *root, int levels_needed, List *initial_rels)
{
	int			lev;
	RelOptInfo *rel;

	/*
	 * 此函数不能在同一个规划问题中递归调用，因此 join_rel_level[] 不可能已经被使用。
	 */
	Assert(root->join_rel_level == NULL);

	/*
	 * 我们采用一种简单的 "动态规划" 算法：先找出由两个连接树项构建连接的所有方法，
	 * 再找出构建三项连接的所有方法（由两项连接和单项组成），然后是四项连接，依此类推，
	 * 直到考虑完将所有项连接成一个关系的所有方式。
	 *
	 * root->join_rel_level[j] 是所有 j 项关系的列表。最初我们将
	 * root->join_rel_level[1] 设为表示所有单个连接树项关系。
	 */
	root->join_rel_level = (List **) palloc0((levels_needed + 1) * sizeof(List *));

	root->join_rel_level[1] = initial_rels;

	for (lev = 2; lev <= levels_needed; lev++)
	{
		ListCell   *lc;

		/*
		 * 确定此层级上所有可能被连接的关系对，并从每一对可用的低层级关系构建生成它们的
		 * 路径。
		 */
		join_search_one_level(root, lev);

		/*
		 * 对每个刚处理过的 joinrel 运行 generate_partitionwise_join_paths() 和
		 * generate_useful_gather_paths()。我们此前不能执行这些操作，因为在
		 * join_search_one_level 内可能会多次向某个特定 joinrel 添加常规路径和部分路径。
		 *
		 * 此后，我们已完成为该 joinrel 创建路径，因此运行 set_cheapest()。
		 *
		 * 此外，我们还会为每个刚处理过的 joinrel 的分组关系运行
		 * generate_grouped_paths()，并在之后为该分组关系运行 set_cheapest()。
		 */
		foreach(lc, root->join_rel_level[lev])
		{
			bool		is_top_rel;

			rel = (RelOptInfo *) lfirst(lc);

			is_top_rel = bms_equal(rel->relids, root->all_query_rels);

			/* 为分区连接创建路径。 */
			generate_partitionwise_join_paths(root, rel);

			/*
			 * 除最顶层的扫描/连接关系外，考虑汇总部分路径。一旦我们知道了最终目标列表，
			 * 就会对最顶层的扫描/连接关系做同样的处理（参见 grouping_planner 及其对
			 * apply_scanjoin_target_to_paths 的调用）。
			 */
			if (!is_top_rel)
				generate_useful_gather_paths(root, rel, false);

			/* 查找并保存此关系的代价最低路径 */
			set_cheapest(rel);

			/*
			 * 除最顶层的扫描/连接关系外，考虑在此关系的路径之上为分组关系生成部分聚合路径。
			 * 此后我们已完成为该分组关系创建路径，因此运行 set_cheapest()。
			 */
			if (rel->grouped_rel != NULL && !is_top_rel)
			{
				RelOptInfo *grouped_rel = rel->grouped_rel;

				Assert(IS_GROUPED_REL(grouped_rel));

				generate_grouped_paths(root, grouped_rel, rel);
				set_cheapest(grouped_rel);
			}

#ifdef OPTIMIZER_DEBUG
			pprint(rel);
#endif
		}
	}

	/*
	 * 最终层级应该只有一个关系。
	 */
	if (root->join_rel_level[levels_needed] == NIL)
		elog(ERROR, "failed to build any %d-way joins", levels_needed);
	Assert(list_length(root->join_rel_level[levels_needed]) == 1);

	rel = (RelOptInfo *) linitial(root->join_rel_level[levels_needed]);

	root->join_rel_level = NULL;

	return rel;
}

/*****************************************************************************
 * 			将过滤条件下推到子查询中
 *****************************************************************************/

/*
 * subquery_is_pushdown_safe - 子查询是否可以安全地下推过滤条件？
 *
 * subquery 是正在检查的特定组件查询。topquery 是集合操作树的顶层组件（如果不
 * 涉及集合操作，则为同一个 Query）。
 *
 * 这里检查的条件如下：
 *
 * 1. 如果子查询有 LIMIT 子句，我们不得下推任何过滤条件，因为那可能会改变返回
 * 的行集合。
 *
 * 2. 如果子查询包含 EXCEPT 或 EXCEPT ALL 集合操作，我们无法将过滤条件下推到
 * 其中，因为那可能会改变结果。
 *
 * 3. 如果子查询使用 DISTINCT，我们无法将易变过滤条件下推到其中。这是因为从语义
 * 上讲，上层过滤条件应当对每个去重行仅求值一次，而不是对每个原始行求值一次；
 * 如果过滤条件是易变的，额外的求值可能会改变结果。（此问题不适用于 GROUP BY 等
 * 其他聚合形式，因为存在那些形式时我们将条件下推到 HAVING 而不是 WHERE，因此
 * 过滤条件仍在聚合之后应用。）
 *
 * 4. 如果子查询包含窗口函数，我们无法将易变过滤条件下推到其中。这里的问题与
 * DISTINCT 略有不同：易变过滤条件可能对窗口分区中的某些行成立而对另一些行失败，
 * 从而改变分区内容，进而改变其余行上的窗口函数结果。
 *
 * 5. 如果子查询在其目标列表中包含任何集合返回函数（SRF），我们无法将易变过滤
 * 条件下推到其中。那样会将它们推到 SRF 下方，从而改变其求值次数。此外，易变
 * 过滤条件可能对某些 SRF 输出行成立而对另一些行失败，如果它在 SRF 展开之前求值
 * 就不会出现这种行为。
 *
 * 6. 如果子查询有非空分组集，我们无法下推任何过滤条件。这里的担忧是引用 "常量"
 * 分组列的过滤条件可能会被常量折叠，这并不妥当，因为该值在分组集展开时可能为
 * NULL。如果我们拥有一种语法解析树表示法来表明这类分组列并非真正的常量，就可以
 * 移除这一限制。（还有其他思路可以放宽此限制，但这是未来最可能采用的方法。注意
 * 只要 subquery_planner 还不能在此类子查询内将 HAVING 子句移动到 WHERE，收益
 * 就不会太大。）
 *
 * 此外，我们对子查询的输出列进行多项检查，以查看在下推过滤条件中引用它们是否
 * 安全。如果发现输出列 k 引用不安全，就在 safetyInfo->unsafeFlags[k] 中设置
 * 相应原因，但不会整体拒绝该子查询，因为部分或全部过滤条件可能并未引用列 k。
 * unsafeFlags[] 数组稍后将由 qual_is_pushdown_safe() 查阅。这样做比直接在
 * qual_is_pushdown_safe() 中检查更好，因为当子查询涉及集合操作时，我们必须检查
 * 集合操作每个分支中的输出表达式。
 *
 * 注意：向 DISTINCT 子查询下推过滤条件在理论上是值得怀疑的：我们实际上假定了
 * 过滤条件无法区分 DISTINCT 等值操作符视为相等的值，但该假设存在许多反例。不过
 * 无论如何，在 DISTINCT 子查询上使用这样的过滤条件本来就是不安全的，因为无法保证
 * DISTINCT 操作会选择哪个 "相等" 值作为输出值。因此我们不必太担心这一点。另一个
 * 反对意见是，如果过滤条件求值代价很高，对每个原始行运行它所花的代价可能高于在
 * DISTINCT 步骤之前消除行所节省的代价。但在此阶段很难对此进行估算，而且实践中
 * 下推似乎很少让情况变差，所以我们也忽略这个问题。
 *
 * 注意：同样，向包含窗口函数的子查询下推过滤条件也有点可疑：过滤条件可能会移除
 * 窗口分区中的某些行而保留其他行，导致幸存行上的窗口函数结果发生变化。我们坚持
 * 要求此类过滤条件仅引用分区列，但同样，这仅在过滤条件无法区分分区等值操作符
 * 视为相等的值时才能保护我们。这里的风险或许比 DISTINCT 更大，因为没有发生行
 * 去重，因此此类过滤条件在理论上并不存在问题。但我们仍然这样做，因为潜在的性能
 * 收益非常大，而且长期以来 DISTINCT 的类似行为没有收到过现场投诉。
 */
static bool
subquery_is_pushdown_safe(Query *subquery, Query *topquery,
						  pushdown_safety_info *safetyInfo)
{
	SetOperationStmt *topop;

	/* 检查条件 1 */
	if (subquery->limitOffset != NULL || subquery->limitCount != NULL)
		return false;

	/* 检查条件 6 */
	if (subquery->groupClause && subquery->groupingSets)
		return false;

	/* 检查条件 3、4 和 5 */
	if (subquery->distinctClause ||
		subquery->hasWindowFuncs ||
		subquery->hasTargetSRFs)
		safetyInfo->unsafeVolatile = true;

	/*
	 * 如果我们位于叶子查询，检查其目标列表中的不安全表达式，并将它们不安全的任何原因
	 * 标记在 unsafeFlags[] 中。（setop 树中的非叶子节点在其目标列表中仅包含简单 Var，
	 * 因此无需检查它们。）
	 */
	if (subquery->setOperations == NULL)
		check_output_expressions(subquery, safetyInfo);

	/* 我们是在顶层，还是在查看 setop 组件？ */
	if (subquery == topquery)
	{
		/* 顶层，因此检查所有组件查询 */
		if (subquery->setOperations != NULL)
			if (!recurse_pushdown_safe(subquery->setOperations, topquery,
									   safetyInfo))
				return false;
	}
	else
	{
		/* setop 组件不得再包含更多组件（太怪异了） */
		if (subquery->setOperations != NULL)
			return false;
		/* 检查 setop 组件输出类型是否与顶层匹配 */
		topop = castNode(SetOperationStmt, topquery->setOperations);
		Assert(topop);
		compare_tlist_datatypes(subquery->targetList,
								topop->colTypes,
								safetyInfo);
	}
	return true;
}

/*
 * 用于在 setOperations 树中递归的辅助例程
 */
static bool
recurse_pushdown_safe(Node *setOp, Query *topquery,
					  pushdown_safety_info *safetyInfo)
{
	if (IsA(setOp, RangeTblRef))
	{
		RangeTblRef *rtr = (RangeTblRef *) setOp;
		RangeTblEntry *rte = rt_fetch(rtr->rtindex, topquery->rtable);
		Query	   *subquery = rte->subquery;

		Assert(subquery != NULL);
		return subquery_is_pushdown_safe(subquery, topquery, safetyInfo);
	}
	else if (IsA(setOp, SetOperationStmt))
	{
		SetOperationStmt *op = (SetOperationStmt *) setOp;

		/* EXCEPT 不可行（subquery_is_pushdown_safe 的条件 2） */
		if (op->op == SETOP_EXCEPT)
			return false;
		/* 否则继续递归 */
		if (!recurse_pushdown_safe(op->larg, topquery, safetyInfo))
			return false;
		if (!recurse_pushdown_safe(op->rarg, topquery, safetyInfo))
			return false;
	}
	else
	{
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(setOp));
	}
	return true;
}

/*
 * check_output_expressions - 检查子查询的输出表达式是否安全
 *
 * 在几种情况下，如果上层过滤条件引用了子查询的某个特定输出列，则下推该过滤条件
 * 是不安全的。我们检查子查询的每个输出列，当发现某列不适合被下推过滤条件引用时，
 * 就在 unsafeFlags[k] 中设置标志。这里检查的条件如下：
 *
 * 1. 我们不得下推引用返回集合的子选择输出的任何过滤条件，否则会在子查询的
 * WHERE/HAVING 过滤条件中引入集合返回函数。
 *
 * 2. 我们不得下推引用包含易变函数的子选择输出的任何过滤条件，以免因易变函数被
 * 多次求值而产生奇怪的结果。
 *
 * 3. 如果子查询使用 DISTINCT ON，我们不得下推引用非 DISTINCT 输出列的任何过滤
 * 条件，因为那可能会改变返回的行集合。（对于 DISTINCT 此条件是空泛的，因为此时
 * 不存在非 DISTINCT 输出列，所以我们无需检查。注意 subquery_is_pushdown_safe
 * 已经报告过在存在 DISTINCT 或 DISTINCT ON 时无法使用易变过滤条件。）
 *
 * 4. 如果子查询包含任何窗口函数，我们不得下推引用未列在子查询所有窗口
 * PARTITION BY 子句中的任何输出列的过滤条件。我们可以下推仅使用分区列的过滤条件，
 * 因为它们对任一窗口分区中的每一行都应同样成立或同样失败，而整体排除某些分区不会
 * 改变其余分区上的窗口函数结果。（同样，这也要求过滤条件是非易变的，但
 * subquery_is_pushdown_safe 会处理这一点。）出于此原因被标记为不安全的子查询列
 * 仍可以下推 WindowClause 运行条件。
 */
static void
check_output_expressions(Query *subquery, pushdown_safety_info *safetyInfo)
{
	List	   *flattened_targetList = subquery->targetList;
	ListCell   *lc;

	/*
	 * 我们必须小心对待子查询输出中的分组 Var 和连接别名 Var，因为它们隐藏了底层
	 * 表达式。
	 *
	 * 我们需要将分组 Var 展开为其底层表达式（分组子句），因为分组表达式本身可能是
	 * 易变的或返回集合的。不过，我们无需展开连接别名 Var，因为它们的底层结构不会在
	 * 当前层级引入易变函数或集合返回函数。
	 *
	 * 在这两种情况下，我们都无需递归检查这些底层表达式中包含的 Var。即使它们引用了
	 * 更低层子查询（任意深度）的输出，这些引用也保证不会展开为易变函数或集合返回函数，
	 * 因为目标列表中包含此类函数的子查询永远不会被上拉。
	 */
	if (subquery->hasGroupRTE)
	{
		/*
		 * 这里可以安全地为 root 传递 NULL。该函数仅使用展开后的表达式来检查易变函数或
		 * 集合返回函数，这与 Var 的 nullingrels 无关。
		 */
		flattened_targetList = (List *)
			flatten_group_exprs(NULL, subquery, (Node *) subquery->targetList);
	}

	foreach(lc, flattened_targetList)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(lc);

		if (tle->resjunk)
			continue;			/* 忽略 resjunk 列 */

		/* 集合返回函数不安全（条件 1） */
		if (subquery->hasTargetSRFs &&
			(safetyInfo->unsafeFlags[tle->resno] &
			 UNSAFE_HAS_SET_FUNC) == 0 &&
			expression_returns_set((Node *) tle->expr))
		{
			safetyInfo->unsafeFlags[tle->resno] |= UNSAFE_HAS_SET_FUNC;
			continue;
		}

		/* 易变函数不安全（条件 2） */
		if ((safetyInfo->unsafeFlags[tle->resno] &
			 UNSAFE_HAS_VOLATILE_FUNC) == 0 &&
			contain_volatile_functions((Node *) tle->expr))
		{
			safetyInfo->unsafeFlags[tle->resno] |= UNSAFE_HAS_VOLATILE_FUNC;
			continue;
		}

		/* 如果子查询使用 DISTINCT ON，检查条件 3 */
		if (subquery->hasDistinctOn &&
			(safetyInfo->unsafeFlags[tle->resno] &
			 UNSAFE_NOTIN_DISTINCTON_CLAUSE) == 0 &&
			!targetIsInSortList(tle, InvalidOid, subquery->distinctClause))
		{
			/* 非 DISTINCT 列，因此标记为不安全 */
			safetyInfo->unsafeFlags[tle->resno] |= UNSAFE_NOTIN_DISTINCTON_CLAUSE;
			continue;
		}

		/* 如果子查询使用窗口函数，检查条件 4 */
		if (subquery->hasWindowFuncs &&
			(safetyInfo->unsafeFlags[tle->resno] &
			 UNSAFE_NOTIN_PARTITIONBY_CLAUSE) == 0 &&
			!targetIsInAllPartitionLists(tle, subquery))
		{
			/* 未出现在所有 PARTITION BY 子句中，因此标记为不安全 */
			safetyInfo->unsafeFlags[tle->resno] |= UNSAFE_NOTIN_PARTITIONBY_CLAUSE;
			continue;
		}
	}
}

/*
 * 对于使用 UNION/UNION ALL/INTERSECT/INTERSECT ALL 的子查询，我们可以将过滤条件
 * 下推到每个组件查询中，但过滤条件只能引用在集合操作中不经历类型强制转换的子查询
 * 列。否则可能会有语义陷阱。因此，我们检查组件查询，看它们中是否有任何列的输出
 * 类型与顶层 setop 输出不同。如果列 k 在任何组件中具有不同类型，就在
 * unsafeFlags[k] 中设置 UNSAFE_TYPE_MISMATCH 位。
 *
 * 这里无需关心 typmod：集合操作输入与输出 typmod 之间唯一允许的差异是输入为特定
 * typmod 而输出为 -1，这不需要类型强制转换。
 *
 * tlist 是子查询的目标列表。
 * colTypes 是顶层 setop 输出列类型的 OID 列表。
 * safetyInfo 是要为其设置 unsafeFlags[] 的 pushdown_safety_info。
 */
static void
compare_tlist_datatypes(List *tlist, List *colTypes,
						pushdown_safety_info *safetyInfo)
{
	ListCell   *l;
	ListCell   *colType = list_head(colTypes);

	foreach(l, tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);

		if (tle->resjunk)
			continue;			/* 忽略 resjunk 列 */
		if (colType == NULL)
			elog(ERROR, "wrong number of tlist entries");
		if (exprType((Node *) tle->expr) != lfirst_oid(colType))
			safetyInfo->unsafeFlags[tle->resno] |= UNSAFE_TYPE_MISMATCH;
		colType = lnext(colTypes, colType);
	}
	if (colType != NULL)
		elog(ERROR, "wrong number of tlist entries");
}

/*
 * targetIsInAllPartitionLists
 * 		如果 TargetEntry 列在查询中定义的每个窗口的 PARTITION BY 子句中，则
 * 		返回 true。
 *
 * 忽略实际上未被任何窗口函数使用的窗口是安全的，但在此阶段不易获取该信息；而且
 * 未被引用的窗口定义在实践中可能很少见，因此不太可能值得花费额外周期去获取它。
 */
static bool
targetIsInAllPartitionLists(TargetEntry *tle, Query *query)
{
	ListCell   *lc;

	foreach(lc, query->windowClause)
	{
		WindowClause *wc = (WindowClause *) lfirst(lc);

		if (!targetIsInSortList(tle, InvalidOid, wc->partitionClause))
			return false;
	}
	return true;
}

/*
 * qual_is_pushdown_safe - 某个特定的 rinfo 是否可以安全地下推？
 *
 * rinfo 是应用于给定子查询（其 RTE 在父查询中的索引为 rti）的约束子句。
 *
 * 这里检查的条件如下：
 *
 * 1. rinfo 的子句不得包含任何 SubPlan（主要是因为不清楚它是否能正常工作：
 * SubLink 在过滤条件中已经转换为 SubPlan，但在子查询中还没有）。注意会转换为
 * InitPlan 的 SubLink 是安全的，且在这里会被接受，因为我们在过滤条件中看到的
 * 只是一个引用 InitPlan 输出的 Param。
 *
 * 2. 如果设置了 unsafeVolatile，rinfo 的子句不得包含任何易变函数。
 *
 * 3. 如果设置了 unsafeLeaky，rinfo 的子句不得包含任何传入了 Var 节点、从而可能
 * 作为副作用泄漏子查询中值的泄漏函数。
 *
 * 4. rinfo 的子句不得引用子查询的整行输出（因为在子查询内部没有简单的方法来引用
 * 它）。
 *
 * 5. rinfo 的子句不得引用 subquery_is_pushdown_safe() 发现不安全引用的任何子查询
 * 输出列。
 *
 * 6. 如果子查询具有分组层（DISTINCT、DISTINCT ON、窗口 PARTITION BY，或通过等值
 * 对行进行分组的集合操作），rinfo 的子句不得对分组列应用与分组所不同的等价关系；
 * 否则它会区分分组视为相等的行，将该子句推过分组会丢弃组内成员并改变哪一行成为组
 * 的代表（或者对于窗口函数，会改变排名和计数等每个分区的值）。检测到的冲突种类
 * 参见 expression_has_grouping_conflict。
 */
static pushdown_safe_type
qual_is_pushdown_safe(Query *subquery, Index rti, RestrictInfo *rinfo,
					  pushdown_safety_info *safetyInfo)
{
	pushdown_safe_type safe = PUSHDOWN_SAFE;
	Node	   *qual = (Node *) rinfo->clause;
	List	   *vars;
	ListCell   *vl;

	/* 拒绝子选择（条件 1） */
	if (contain_subplans(qual))
		return PUSHDOWN_UNSAFE;

	/* 如果发现易变过滤条件不安全则拒绝（条件 2） */
	if (safetyInfo->unsafeVolatile &&
		contain_volatile_functions((Node *) rinfo))
		return PUSHDOWN_UNSAFE;

	/* 如果被告知则拒绝泄漏过滤条件（条件 3） */
	if (safetyInfo->unsafeLeaky &&
		contain_leaked_vars(qual))
		return PUSHDOWN_UNSAFE;

	/*
	 * 检查子句中使用的所有 Var。由于这是一个约束子句，所有此类 Var 都必须引用子选择
	 * 输出列……除非这是 LATERAL 子查询的一部分，这种情况下可能存在横向引用。
	 *
	 * 通过省略相关标志，这也为我们提供了一项廉价的健全性检查，确保过滤条件中没有出现
	 * 聚合或窗口函数。下推这些函数是不安全的，不过至少目前我们在过滤条件中无论如何
	 * 都不会看到它们。
	 */
	vars = pull_var_clause(qual, PVC_INCLUDE_PLACEHOLDERS);
	foreach(vl, vars)
	{
		Var		   *var = (Var *) lfirst(vl);

		/*
		 * XXX 如果在约束子句中发现任何 PlaceHolderVar，就放弃下推。不清楚 PHV 是否可以
		 * 安全地下推，更不清楚这种情况是否会出现在任何实际感兴趣的案例中。因此目前直接
		 * 拒绝下推。
		 */
		if (!IsA(var, Var))
		{
			safe = PUSHDOWN_UNSAFE;
			break;
		}

		/*
		 * 如果发现任何横向引用，就放弃下推。下推它们本是安全的，但我们必须将其转换为外层
		 * 引用，而 subquery_push_qual 缺乏这样做的基础设施。这种情况出现得很少，似乎不
		 * 值得花大力气处理。
		 */
		if (var->varno != rti)
		{
			safe = PUSHDOWN_UNSAFE;
			break;
		}

		/* 子查询没有系统列 */
		Assert(var->varattno >= 0);

		/* 检查条件 4 */
		if (var->varattno == 0)
		{
			safe = PUSHDOWN_UNSAFE;
			break;
		}

		/* 检查条件 5 */
		if (safetyInfo->unsafeFlags[var->varattno] != 0)
		{
			if (safetyInfo->unsafeFlags[var->varattno] &
				(UNSAFE_HAS_VOLATILE_FUNC | UNSAFE_HAS_SET_FUNC |
				 UNSAFE_NOTIN_DISTINCTON_CLAUSE | UNSAFE_TYPE_MISMATCH))
			{
				safe = PUSHDOWN_UNSAFE;
				break;
			}
			else
			{
				/* UNSAFE_NOTIN_PARTITIONBY_CLAUSE 对于运行条件是允许的 */
				safe = PUSHDOWN_WINDOWCLAUSE_RUNCOND;
				/* 不要 break，我们可能还会发现另一个不安全的 Var */
			}
		}
	}

	list_free(vars);

	/* 检查条件 6 */
	if (safe == PUSHDOWN_SAFE &&
		(subquery->hasWindowFuncs ||
		 subquery->distinctClause != NIL ||
		 (subquery->setOperations != NULL &&
		  setop_has_grouping(subquery->setOperations))))
	{
		if (expression_has_grouping_conflict(qual, pushdown_var_grouping_eqop,
											 subquery))
			safe = PUSHDOWN_UNSAFE;
	}

	return safe;
}

/*
 * pushdown_var_grouping_eqop
 * 		qual_is_pushdown_safe 的 grouping_eqop_callback。
 *
 * 如果 "var" 引用了参与子查询分组层的子查询输出列，则返回其分组等值操作符；
 * 否则返回 InvalidOid。
 *
 * "context" 是我们正在检查下推安全性的子查询 Query。
 */
static Oid
pushdown_var_grouping_eqop(Var *var, void *context)
{
	Query	   *subquery = (Query *) context;
	Oid			eqop;

	if (var->varlevelsup != 0)
		return InvalidOid;

	eqop = subquery_column_grouping_eqop(subquery, var->varattno);

	/*
	 * qual_is_pushdown_safe 确保到达此处的任何第 0 层子查询 Var 都引用一个分组列。
	 */
	Assert(OidIsValid(eqop));

	return eqop;
}

/*
 * subquery_column_grouping_eqop
 * 		返回子查询在给定输出列上用于对行分组的等值操作符；如果该列不参与任何
 * 		分组机制，则返回 InvalidOid。
 *
 * 如果子查询输出列出现在 subquery->distinctClause（涵盖 DISTINCT 和 DISTINCT ON）
 * 中、出现在每个窗口的 PARTITION BY 子句中，或者被集合操作树中的某个节点分组，则
 * 它是与分组相关的。在所有这些情况下，解析器都通过 get_sort_group_operators 使用
 * 该列的类型默认等值操作符构建 SortGroupClause，因此任何匹配的 SortGroupClause
 * 都携带正确的 eqop。
 */
static Oid
subquery_column_grouping_eqop(Query *subquery, AttrNumber attno)
{
	TargetEntry *tle;
	ListCell   *lc;

	if (attno <= 0 || attno > list_length(subquery->targetList))
		return InvalidOid;

	tle = list_nth_node(TargetEntry, subquery->targetList, attno - 1);

	/* DISTINCT 或 DISTINCT ON */
	foreach(lc, subquery->distinctClause)
	{
		SortGroupClause *sgc = lfirst_node(SortGroupClause, lc);

		if (sgc->tleSortGroupRef == tle->ressortgroupref)
			return sgc->eqop;
	}

	/* 窗口函数 PARTITION BY：必须出现在每个窗口的列表中。 */
	if (subquery->hasWindowFuncs && subquery->windowClause != NIL)
	{
		Oid			eqop = InvalidOid;

		foreach(lc, subquery->windowClause)
		{
			WindowClause *wc = (WindowClause *) lfirst(lc);
			ListCell   *lc2;

			foreach(lc2, wc->partitionClause)
			{
				SortGroupClause *sgc = lfirst_node(SortGroupClause, lc2);

				if (sgc->tleSortGroupRef == tle->ressortgroupref)
					break;
			}
			if (lc2 == NULL)
				break;			/* 未出现在此窗口的列表中 */
			eqop = lfirst_node(SortGroupClause, lc2)->eqop;
		}
		if (lc == NULL)
			return eqop;		/* 在每个窗口中都匹配 */
	}

	/* 集合操作 */
	if (subquery->setOperations != NULL)
		return setop_column_grouping_eqop(subquery->setOperations, attno);

	return InvalidOid;
}

/*
 * setop_column_grouping_eqop
 * 		递归搜索 SetOperationStmt 树以查找任何按等值对行分组的节点，并返回给定
 * 		输出列所使用的等值操作符。如果树中没有任何节点分组（即完全由 UNION ALL
 * 		组成的树），则返回 InvalidOid。
 *
 * 对于除 UNION ALL 外的任何集合操作，groupClauses 都是一个按位置排列的
 * SortGroupClause 列表，其中第 N-1 个元素对应第 N 个输出列（参见
 * makeSortGroupClauseForSetOp）。
 */
static Oid
setop_column_grouping_eqop(Node *setop, AttrNumber attno)
{
	SetOperationStmt *op;
	Oid			eqop;

	if (setop == NULL || !IsA(setop, SetOperationStmt))
		return InvalidOid;

	op = (SetOperationStmt *) setop;

	if (op->groupClauses != NIL &&
		attno >= 1 && attno <= list_length(op->groupClauses))
	{
		SortGroupClause *sgc = list_nth_node(SortGroupClause,
											 op->groupClauses, attno - 1);

		return sgc->eqop;
	}

	/* 递归进入子节点以查找任何内部聚合分组 */
	eqop = setop_column_grouping_eqop(op->larg, attno);
	if (OidIsValid(eqop))
		return eqop;
	return setop_column_grouping_eqop(op->rarg, attno);
}

/*
 * setop_has_grouping
 * 		如果 SetOperationStmt 树中的任何节点按等值对行分组（即具有非 NIL 的
 * 		groupClauses），则返回 true。
 */
static bool
setop_has_grouping(Node *setop)
{
	SetOperationStmt *op;

	if (setop == NULL || !IsA(setop, SetOperationStmt))
		return false;

	op = (SetOperationStmt *) setop;
	if (op->groupClauses != NIL)
		return true;

	return setop_has_grouping(op->larg) || setop_has_grouping(op->rarg);
}

/*
 * subquery_push_qual - 下推已确定为安全的过滤条件
 */
static void
subquery_push_qual(Query *subquery, RangeTblEntry *rte, Index rti, Node *qual)
{
	if (subquery->setOperations != NULL)
	{
		/* 递归将其分别下推到每个组件查询 */
		recurse_push_qual(subquery->setOperations, subquery,
						  rte, rti, qual);
	}
	else
	{
		/*
		 * 我们需要将过滤条件中的 Var（必须引用子查询的输出）替换为子查询目标列表表达式
		 * 的副本。注意此时过滤条件中的任何上层 Var 都应已被替换为 Param，因此无需处理。
		 *
		 * 这一步也确保当我们将条件下推到 setop 树中时，每个组件查询都获得过滤条件的独立
		 * 副本。
		 */
		qual = ReplaceVarsFromTargetList(qual, rti, 0, rte,
										 subquery->targetList,
										 subquery->resultRelation,
										 REPLACEVARS_REPORT_ERROR, 0,
										 &subquery->hasSubLinks);

		/*
		 * 现在将过滤条件附加到正确位置：通常是 WHERE，但如果子查询使用分组或聚合，则放入
		 * HAVING（因为该过滤条件实际上引用的是分组结果行）。
		 */
		if (subquery->hasAggs || subquery->groupClause || subquery->groupingSets || subquery->havingQual)
			subquery->havingQual = make_and_qual(subquery->havingQual, qual);
		else
			subquery->jointree->quals =
				make_and_qual(subquery->jointree->quals, qual);

		/*
		 * 我们无需修改子查询的 hasAggs 或 hasSubLinks 标志，因为我们不可能下推此前不存在
		 * 的任何聚合，而且我们根本不下推子选择。
		 */
	}
}

/*
 * 用于在 setOperations 树中递归的辅助例程
 */
static void
recurse_push_qual(Node *setOp, Query *topquery,
				  RangeTblEntry *rte, Index rti, Node *qual)
{
	if (IsA(setOp, RangeTblRef))
	{
		RangeTblRef *rtr = (RangeTblRef *) setOp;
		RangeTblEntry *subrte = rt_fetch(rtr->rtindex, topquery->rtable);
		Query	   *subquery = subrte->subquery;

		Assert(subquery != NULL);
		subquery_push_qual(subquery, rte, rti, qual);
	}
	else if (IsA(setOp, SetOperationStmt))
	{
		SetOperationStmt *op = (SetOperationStmt *) setOp;

		recurse_push_qual(op->larg, topquery, rte, rti, qual);
		recurse_push_qual(op->rarg, topquery, rte, rti, qual);
	}
	else
	{
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(setOp));
	}
}

/*****************************************************************************
 * 			简化子查询目标列表
 *****************************************************************************/

/*
 * remove_unused_subquery_outputs
 * 		移除我们不需要的子查询目标列表项
 *
 * 上层查询可能、甚至很可能不读取子查询的所有输出列。我们可以移除任何此类子查询
 * 自身不需要（例如作为排序/分组列）且不会以其他方式影响语义（例如易变函数不能移除）
 * 的输出。这不仅有用在可能移除计算代价高昂的表达式，还因为删除输出列可能允许在
 * 子查询内部发生连接消除等优化。
 *
 * 可以传入非 NULL 的 extra_used_attrs 来标记不应移除的任何列（偏移
 * FirstLowInvalidHeapAttributeNumber）。此参数会被该函数修改，因此如果调用者在
 * 调用此函数后还需要使用传入的 Bitmapset，必须先制作副本。
 *
 * 为避免影响目标列表中的列编号，我们不物理移除未使用的 tlist 项，而是将其表达式
 * 替换为 NULL 常量。这通过修改 subquery->targetList 实现。
 */
static void
remove_unused_subquery_outputs(Query *subquery, RelOptInfo *rel,
							   Bitmapset *extra_used_attrs)
{
	Bitmapset  *attrs_used;
	ListCell   *lc;

	/*
	 * 直接指向 extra_used_attrs。无需 bms_copy，因为当前调用者中没有谁在调用此函数
	 * 后仍使用该 Bitmapset。
	 */
	attrs_used = extra_used_attrs;

	/*
	 * 如果子查询包含 UNION/INTERSECT/EXCEPT，则什么也不做：原则上我们可以更新所有
	 * 子 SELECT 的目标列表，但目前似乎不值得这么麻烦。
	 */
	if (subquery->setOperations)
		return;

	/*
	 * 如果子查询具有常规 DISTINCT（而非 DISTINCT ON），我们就白费工夫了：它的所有
	 * 输出列都必须在 distinctClause 中使用。
	 */
	if (subquery->distinctClause && !subquery->hasDistinctOn)
		return;

	/*
	 * 收集上层查询使用的所有输出列号的位图。
	 *
	 * 添加连接或最终输出所需的所有属性。注意：我们必须查看关系的目标列表而不是
	 * attr_needed 数据，因为不会为继承子关系计算 attr_needed，参见
	 * set_append_rel_size()。（XXX 也许有时值得改变这一点。）
	 */
	pull_varattnos((Node *) rel->reltarget->exprs, rel->relid, &attrs_used);

	/* 添加未下推的约束子句所使用的所有属性。 */
	foreach(lc, rel->baserestrictinfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		pull_varattnos((Node *) rinfo->clause, rel->relid, &attrs_used);
	}

	/*
	 * 如果存在对子查询的整行引用，我们不能移除任何内容。
	 */
	if (bms_is_member(0 - FirstLowInvalidHeapAttributeNumber, attrs_used))
		return;

	/*
	 * 遍历目标列表并清除不需要的条目。可以就地修改 tlist 项，因为
	 * set_subquery_pathlist 已经制作了子查询的副本。
	 */
	foreach(lc, subquery->targetList)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(lc);
		Node	   *texpr = (Node *) tle->expr;

		/*
		 * 如果它有 sortgroupref 编号，说明它用于某个排序/分组子句，因此最好不要移除它。
		 * 此外不要移除任何 resjunk 列，因为它们存在的理由与任何人读取子查询输出无关。
		 * （子 SELECT 中的 resjunk 列很可能总是设置了 ressortgroupref，但即便没有，移除
		 * 它们似乎也不明智。）
		 */
		if (tle->ressortgroupref || tle->resjunk)
			continue;

		/*
		 * 如果它被上层查询使用，我们不能移除它。
		 */
		if (bms_is_member(tle->resno - FirstLowInvalidHeapAttributeNumber,
						  attrs_used))
			continue;

		/*
		 * 如果它包含集合返回函数，我们不能移除它，因为这可能改变子查询返回的行数。
		 */
		if (subquery->hasTargetSRFs &&
			expression_returns_set(texpr))
			continue;

		/*
		 * 如果它包含易变函数，我们不敢移除它，以免用户正期待它们的副作用发生。
		 */
		if (contain_volatile_functions(texpr))
			continue;

		/*
		 * 好了，我们不需要它。将表达式替换为 NULL 常量。保留表达式的暴露类型，以防某些
		 * 代码查看子查询结果的行类型。
		 */
		tle->expr = (Expr *) makeNullConst(exprType(texpr),
										   exprTypmod(texpr),
										   exprCollation(texpr));
	}
}

/*
 * create_partial_bitmap_paths
 * 	  为该关系构建部分位图堆路径
 */
void
create_partial_bitmap_paths(PlannerInfo *root, RelOptInfo *rel,
							Path *bitmapqual)
{
	int			parallel_workers;
	double		pages_fetched;

	/* 计算位图堆扫描的堆页数 */
	pages_fetched = compute_bitmap_pages(root, rel, bitmapqual, 1.0,
										 NULL, NULL);

	parallel_workers = compute_parallel_worker(rel, pages_fetched, -1,
											   max_parallel_workers_per_gather);

	if (parallel_workers <= 0)
		return;

	add_partial_path(rel, (Path *) create_bitmap_heap_path(root, rel,
														   bitmapqual, rel->lateral_relids, 1.0, parallel_workers));
}

/*
 * 计算应当用于扫描关系的并行工作进程数。我们根据要扫描的堆大小和要扫描的索引大小
 * 分别计算并行工作进程数，然后取两者中的最小值。
 *
 * "heap_pages" 是我们预期要扫描的表页数；如果预期不扫描任何表页，则为 -1。
 *
 * "index_pages" 是我们预期要扫描的索引页数；如果预期不扫描任何索引页，则为 -1。
 *
 * "max_workers" 是调用者对工作进程数的限制。这通常来自一个 GUC。
 */
int
compute_parallel_worker(RelOptInfo *rel, double heap_pages, double index_pages,
						int max_workers)
{
	int			parallel_workers = 0;

	/*
	 * 如果用户设置了 parallel_workers reloption，则使用该值；否则选择默认的工作
	 * 进程数。
	 */
	if (rel->rel_parallel_workers != -1)
		parallel_workers = rel->rel_parallel_workers;
	else
	{
		/*
		 * 如果要扫描的页数不足以证明并行扫描合理，就直接返回零……除非它是继承子关系。
		 * 在这种情况下，我们无论如何都希望在这里生成一条并行路径。单看这个关系可能不值得，
		 * 但与其所有继承兄弟关系结合起来时，很可能会带来收益。
		 */
		if (rel->reloptkind == RELOPT_BASEREL &&
			((heap_pages >= 0 && heap_pages < min_parallel_table_scan_size) ||
			 (index_pages >= 0 && index_pages < min_parallel_index_scan_size)))
			return 0;

		if (heap_pages >= 0)
		{
			int			heap_parallel_threshold;
			int			heap_parallel_workers = 1;

			/*
			 * 根据关系规模的对数选择工作进程数。这可能需要精细得多，但目前我们需要一个可用
			 * 方案。注意 min_parallel_table_scan_size GUC 的上限是为了防止此处溢出而选定的。
			 */
			heap_parallel_threshold = Max(min_parallel_table_scan_size, 1);
			while (heap_pages >= (BlockNumber) (heap_parallel_threshold * 3))
			{
				heap_parallel_workers++;
				heap_parallel_threshold *= 3;
				if (heap_parallel_threshold > INT_MAX / 3)
					break;		/* 避免溢出 */
			}

			parallel_workers = heap_parallel_workers;
		}

		if (index_pages >= 0)
		{
			int			index_parallel_workers = 1;
			int			index_parallel_threshold;

			/* 与上文 heap_pages 相同的计算 */
			index_parallel_threshold = Max(min_parallel_index_scan_size, 1);
			while (index_pages >= (BlockNumber) (index_parallel_threshold * 3))
			{
				index_parallel_workers++;
				index_parallel_threshold *= 3;
				if (index_parallel_threshold > INT_MAX / 3)
					break;		/* 避免溢出 */
			}

			if (parallel_workers > 0)
				parallel_workers = Min(parallel_workers, index_parallel_workers);
			else
				parallel_workers = index_parallel_workers;
		}
	}

	/* 在任何情况下都不使用超过调用者提供的最大工作进程数 */
	parallel_workers = Min(parallel_workers, max_workers);

	return parallel_workers;
}

/*
 * generate_partitionwise_join_paths
 * 		为给定的分区连接关系创建表示分区连接的路径。
 *
 * 在完成所有子连接的路径添加之前，不得调用此函数。否则，add_path 可能会删除这里
 * 生成的某条路径所引用的路径。
 */
void
generate_partitionwise_join_paths(PlannerInfo *root, RelOptInfo *rel)
{
	List	   *live_children = NIL;
	int			cnt_parts;
	int			num_parts;
	RelOptInfo **part_rels;

	/* 这里仅处理连接关系。 */
	if (!IS_JOIN_REL(rel))
		return;

	/* 如果该关系未分区，我们无需做任何操作。 */
	if (!IS_PARTITIONED_REL(rel))
		return;

	/* 该关系应已设置 consider_partitionwise_join。 */
	Assert(rel->consider_partitionwise_join);

	/* 防止因分区层次过深导致的栈溢出。 */
	check_stack_depth();

	num_parts = rel->nparts;
	part_rels = rel->part_rels;

	/* 收集非哑子连接。 */
	for (cnt_parts = 0; cnt_parts < num_parts; cnt_parts++)
	{
		RelOptInfo *child_rel = part_rels[cnt_parts];

		/* 如果已被完全剪枝，它肯定是哑关系。 */
		if (child_rel == NULL)
			continue;

		/* 为此分区子连接生成分区连接路径。 */
		generate_partitionwise_join_paths(root, child_rel);

		/* 如果未能为此子关系生成任何路径，我们必须放弃。 */
		if (child_rel->pathlist == NIL)
		{
			/*
			 * 将父 joinrel 标记为未分区，以便后续函数正确处理它。
			 */
			rel->nparts = 0;
			return;
		}

		/* 否则，识别出它的代价最低路径。 */
		set_cheapest(child_rel);

		/* 哑子关系无需扫描，因此忽略它们。 */
		if (IS_DUMMY_REL(child_rel))
			continue;

		/*
		 * 除最顶层的扫描/连接关系外，考虑在此分区子连接的路径之上为分组关系生成部分
		 * 聚合路径。此后我们已完成为该分组关系创建路径，因此运行 set_cheapest()。
		 */
		if (child_rel->grouped_rel != NULL &&
			!bms_equal(IS_OTHER_REL(rel) ?
					   rel->top_parent_relids : rel->relids,
					   root->all_query_rels))
		{
			RelOptInfo *grouped_rel = child_rel->grouped_rel;

			Assert(IS_GROUPED_REL(grouped_rel));

			generate_grouped_paths(root, grouped_rel, child_rel);
			set_cheapest(grouped_rel);
		}

#ifdef OPTIMIZER_DEBUG
		pprint(child_rel);
#endif

		live_children = lappend(live_children, child_rel);
	}

	/* 如果所有子连接都是哑关系，父连接也是哑关系。 */
	if (!live_children)
	{
		mark_dummy_rel(rel);
		return;
	}

	/* 从子连接路径为此关系构建附加路径。 */
	add_paths_to_append_rel(root, rel, live_children);
	list_free(live_children);
}
