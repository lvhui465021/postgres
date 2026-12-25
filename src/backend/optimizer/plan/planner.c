/*-------------------------------------------------------------------------
 *
 * planner.c
 * 	  查询优化器外部接口。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/plan/planner.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include <limits.h>
#include <math.h>

#include "access/genam.h"
#include "access/parallel.h"
#include "access/sysattr.h"
#include "access/table.h"
#include "catalog/pg_aggregate.h"
#include "catalog/pg_inherits.h"
#include "catalog/pg_proc.h"
#include "catalog/pg_type.h"
#include "executor/executor.h"
#include "foreign/fdwapi.h"
#include "jit/jit.h"
#include "lib/bipartite_match.h"
#include "lib/knapsack.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#ifdef OPTIMIZER_DEBUG
#include "nodes/print.h"
#endif
#include "nodes/supportnodes.h"
#include "optimizer/appendinfo.h"
#include "optimizer/clauses.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/paramassign.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/plancat.h"
#include "optimizer/planmain.h"
#include "optimizer/planner.h"
#include "optimizer/prep.h"
#include "optimizer/subselect.h"
#include "optimizer/tlist.h"
#include "parser/analyze.h"
#include "parser/parse_agg.h"
#include "parser/parse_clause.h"
#include "parser/parse_relation.h"
#include "parser/parsetree.h"
#include "partitioning/partdesc.h"
#include "rewrite/rewriteManip.h"
#include "utils/acl.h"
#include "utils/backend_status.h"
#include "utils/lsyscache.h"
#include "utils/rel.h"
#include "utils/selfuncs.h"

/* GUC 参数 */
double		cursor_tuple_fraction = DEFAULT_CURSOR_TUPLE_FRACTION;
int			debug_parallel_query = DEBUG_PARALLEL_OFF;
bool		parallel_leader_participation = true;
bool		enable_distinct_reordering = true;

/* 供插件在 planner() 中获取控制权的钩子 */
planner_hook_type planner_hook = NULL;

/* 供插件在 PlannerGlobal 初始化后获取控制权的钩子 */
planner_setup_hook_type planner_setup_hook = NULL;

/* 供插件在 PlannerGlobal 销毁前获取控制权的钩子 */
planner_shutdown_hook_type planner_shutdown_hook = NULL;

/* 供插件在 grouping_planner() 规划上层关系时获取控制权的钩子 */
create_upper_paths_hook_type create_upper_paths_hook = NULL;


/* preprocess_expression 的表达式类型代码 */
#define EXPRKIND_QUAL				0
#define EXPRKIND_TARGET				1
#define EXPRKIND_RTFUNC				2
#define EXPRKIND_RTFUNC_LATERAL		3
#define EXPRKIND_VALUES				4
#define EXPRKIND_VALUES_LATERAL		5
#define EXPRKIND_LIMIT				6
#define EXPRKIND_APPINFO			7
#define EXPRKIND_PHV				8
#define EXPRKIND_TABLESAMPLE		9
#define EXPRKIND_ARBITER_ELEM		10
#define EXPRKIND_TABLEFUNC			11
#define EXPRKIND_TABLEFUNC_LATERAL	12
#define EXPRKIND_GROUPEXPR			13

/*
 * 分组集专用数据
 */
typedef struct
{
	List	   *rollups;
	List	   *hash_sets_idx;
	double		dNumHashGroups;
	bool		any_hashable;
	Bitmapset  *unsortable_refs;
	Bitmapset  *unhashable_refs;
	List	   *unsortable_sets;
	int		   *tleref_to_colnum_map;
} grouping_sets_data;

/*
 * 在 WindowClause 重排期间使用的临时结构，以便能够按分区/排序
 * 前缀对 WindowClause 进行排序。
 */
typedef struct
{
	WindowClause *wc;
	List	   *uniqueOrder;	/* 每个 Window 的唯一排序/分区
 * 子句列表 */
} WindowClauseSortData;

/* standard_qp_callback 的透传数据 */
typedef struct
{
	List	   *activeWindows;	/* 活动窗口（如有） */
	grouping_sets_data *gset_data;	/* 分组集数据（如有） */
	SetOperationStmt *setop;	/* 父集合操作；如果不属于集合操作的
 * 子查询，则为 NULL */
} standard_qp_extra;

/*
 * find_having_conflicts 的上下文。这是传递给 clauses.c 中
 * expression_has_grouping_conflict 的回调上下文。
 */
typedef struct
{
	Query	   *parse;
	Index		group_rtindex;
} having_grouping_ctx;

/* preprocess_subquery_phvs_walker 的上下文 */
typedef struct
{
	PlannerInfo *root;
	int			sublevels_up;
} preprocess_subquery_phvs_context;

/* 本地函数 */
static Node *preprocess_expression(PlannerInfo *root, Node *expr, int kind);
static void preprocess_subquery_phvs(PlannerInfo *root);
static bool preprocess_subquery_phvs_walker(Node *node,
											preprocess_subquery_phvs_context *context);
static void preprocess_qual_conditions(PlannerInfo *root, Node *jtnode);
static Bitmapset *find_having_conflicts(Query *parse, Index group_rtindex);
static Oid	having_var_grouping_eqop(Var *var, void *context);
static Oid	group_var_eqop(Query *parse, Var *var);
static void grouping_planner(PlannerInfo *root, double tuple_fraction,
							 SetOperationStmt *setops);
static grouping_sets_data *preprocess_grouping_sets(PlannerInfo *root);
static List *remap_to_groupclause_idx(List *groupClause, List *gsets,
									  int *tleref_to_colnum_map);
static void preprocess_rowmarks(PlannerInfo *root);
static double preprocess_limit(PlannerInfo *root,
							   double tuple_fraction,
							   int64 *offset_est, int64 *count_est);
static List *preprocess_groupclause(PlannerInfo *root, List *force);
static List *extract_rollup_sets(List *groupingSets);
static List *reorder_grouping_sets(List *groupingSets, List *sortclause);
static void standard_qp_callback(PlannerInfo *root, void *extra);
static double get_number_of_groups(PlannerInfo *root,
								   double path_rows,
								   grouping_sets_data *gd,
								   List *target_list);
static RelOptInfo *create_grouping_paths(PlannerInfo *root,
										 RelOptInfo *input_rel,
										 PathTarget *target,
										 bool target_parallel_safe,
										 grouping_sets_data *gd);
static bool is_degenerate_grouping(PlannerInfo *root);
static void create_degenerate_grouping_paths(PlannerInfo *root,
											 RelOptInfo *input_rel,
											 RelOptInfo *grouped_rel);
static RelOptInfo *make_grouping_rel(PlannerInfo *root, RelOptInfo *input_rel,
									 PathTarget *target, bool target_parallel_safe,
									 Node *havingQual);
static void create_ordinary_grouping_paths(PlannerInfo *root,
										   RelOptInfo *input_rel,
										   RelOptInfo *grouped_rel,
										   const AggClauseCosts *agg_costs,
										   grouping_sets_data *gd,
										   GroupPathExtraData *extra,
										   RelOptInfo **partially_grouped_rel_p);
static void consider_groupingsets_paths(PlannerInfo *root,
										RelOptInfo *grouped_rel,
										Path *path,
										bool is_sorted,
										bool can_hash,
										grouping_sets_data *gd,
										const AggClauseCosts *agg_costs,
										double dNumGroups);
static RelOptInfo *create_window_paths(PlannerInfo *root,
									   RelOptInfo *input_rel,
									   PathTarget *input_target,
									   PathTarget *output_target,
									   bool output_target_parallel_safe,
									   WindowFuncLists *wflists,
									   List *activeWindows);
static void create_one_window_path(PlannerInfo *root,
								   RelOptInfo *window_rel,
								   Path *path,
								   PathTarget *input_target,
								   PathTarget *output_target,
								   WindowFuncLists *wflists,
								   List *activeWindows);
static RelOptInfo *create_distinct_paths(PlannerInfo *root,
										 RelOptInfo *input_rel,
										 PathTarget *target);
static void create_partial_distinct_paths(PlannerInfo *root,
										  RelOptInfo *input_rel,
										  RelOptInfo *final_distinct_rel,
										  PathTarget *target);
static RelOptInfo *create_final_distinct_paths(PlannerInfo *root,
											   RelOptInfo *input_rel,
											   RelOptInfo *distinct_rel);
static List *get_useful_pathkeys_for_distinct(PlannerInfo *root,
											  List *needed_pathkeys,
											  List *path_pathkeys);
static RelOptInfo *create_ordered_paths(PlannerInfo *root,
										RelOptInfo *input_rel,
										PathTarget *target,
										bool target_parallel_safe,
										double limit_tuples);
static PathTarget *make_group_input_target(PlannerInfo *root,
										   PathTarget *final_target);
static PathTarget *make_partial_grouping_target(PlannerInfo *root,
												PathTarget *grouping_target,
												Node *havingQual);
static List *postprocess_setop_tlist(List *new_tlist, List *orig_tlist);
static void optimize_window_clauses(PlannerInfo *root,
									WindowFuncLists *wflists);
static List *select_active_windows(PlannerInfo *root, WindowFuncLists *wflists);
static void name_active_windows(List *activeWindows);
static PathTarget *make_window_input_target(PlannerInfo *root,
											PathTarget *final_target,
											List *activeWindows);
static List *make_pathkeys_for_window(PlannerInfo *root, WindowClause *wc,
									  List *tlist);
static PathTarget *make_sort_input_target(PlannerInfo *root,
										  PathTarget *final_target,
										  bool *have_postponed_srfs);
static void adjust_paths_for_srfs(PlannerInfo *root, RelOptInfo *rel,
								  List *targets, List *targets_contain_srfs);
static void add_paths_to_grouping_rel(PlannerInfo *root, RelOptInfo *input_rel,
									  RelOptInfo *grouped_rel,
									  RelOptInfo *partially_grouped_rel,
									  const AggClauseCosts *agg_costs,
									  grouping_sets_data *gd,
									  GroupPathExtraData *extra);
static RelOptInfo *create_partial_grouping_paths(PlannerInfo *root,
												 RelOptInfo *grouped_rel,
												 RelOptInfo *input_rel,
												 grouping_sets_data *gd,
												 GroupPathExtraData *extra,
												 bool force_rel_creation);
static Path *make_ordered_path(PlannerInfo *root,
							   RelOptInfo *rel,
							   Path *path,
							   Path *cheapest_path,
							   List *pathkeys,
							   double limit_tuples);
static void gather_grouping_paths(PlannerInfo *root, RelOptInfo *rel);
static bool can_partial_agg(PlannerInfo *root);
static void apply_scanjoin_target_to_paths(PlannerInfo *root,
										   RelOptInfo *rel,
										   List *scanjoin_targets,
										   List *scanjoin_targets_contain_srfs,
										   bool scanjoin_target_parallel_safe,
										   bool tlist_same_exprs);
static void create_partitionwise_grouping_paths(PlannerInfo *root,
												RelOptInfo *input_rel,
												RelOptInfo *grouped_rel,
												RelOptInfo *partially_grouped_rel,
												const AggClauseCosts *agg_costs,
												grouping_sets_data *gd,
												PartitionwiseAggregateType patype,
												GroupPathExtraData *extra);
static bool group_by_has_partkey(RelOptInfo *input_rel,
								 List *targetList,
								 List *groupClause);
static int	common_prefix_cmp(const void *a, const void *b);
static List *generate_setop_child_grouplist(SetOperationStmt *op,
											List *targetlist);
static void create_final_unique_paths(PlannerInfo *root, RelOptInfo *input_rel,
									  List *sortPathkeys, List *groupClause,
									  SpecialJoinInfo *sjinfo, RelOptInfo *unique_rel);
static void create_partial_unique_paths(PlannerInfo *root, RelOptInfo *input_rel,
										List *sortPathkeys, List *groupClause,
										SpecialJoinInfo *sjinfo, RelOptInfo *unique_rel);


/*****************************************************************************
 *
 * 	   查询优化器入口点
 *
 * 输入：
 * 	parse: 已完成分析和重写的待优化语句查询树
 * 	query_string: 查询树的源文本（用于错误报告）
 * 	cursorOptions: CURSOR_OPT_XXX 标志的位掩码，参见 parsenodes.h
 * 	boundParams: 传入的参数值；若无则为 NULL
 * 	es: 若从 EXPLAIN 调用则为 ExplainState，否则为 NULL
 *
 * 结果为 PlannedStmt 树。
 *
 * parse 树中的 PARAM_EXTERN Param 节点可以使用来自 boundParams 的值
 * 替换为 Const（如果这些值标记为 PARAM_FLAG_CONST）。未如此标记的
 * 参数值仍用于估算。
 *
 * ExplainState 指针当前未被核心规划器使用，但会传递给部分规划器钩子，
 * 以便它们将信息报告回 EXPLAIN 扩展钩子。
 *
 * 为了支持监控或修改规划器行为的可加载插件，我们提供了一个钩子变量，
 * 允许插件在标准规划流程前后获取控制权。插件通常会调用
 * standard_planner()。
 *
 * 给插件作者的提示：standard_planner() 会就地修改其 Query 输入，
 * 因此如果需要多次规划，最好先复制该数据结构。
 *****************************************************************************/
PlannedStmt *
planner(Query *parse, const char *query_string, int cursorOptions,
		ParamListInfo boundParams, ExplainState *es)
{
	PlannedStmt *result;

	if (planner_hook)
		result = (*planner_hook) (parse, query_string, cursorOptions,
								  boundParams, es);
	else
		result = standard_planner(parse, query_string, cursorOptions,
								  boundParams, es);

	pgstat_report_plan_id(result->planId, false);

	return result;
}

PlannedStmt *
standard_planner(Query *parse, const char *query_string, int cursorOptions,
				 ParamListInfo boundParams, ExplainState *es)
{
	PlannedStmt *result;
	PlannerGlobal *glob;
	double		tuple_fraction;
	PlannerInfo *root;
	RelOptInfo *final_rel;
	Path	   *best_path;
	Plan	   *top_plan;
	ListCell   *lp,
			   *lr,
			   *lc;

	/*
	 * 为此规划器调用设置全局状态。此数据在给定命令中可能存在的所有层级
	 * 子 Query 之间都需要，因此我们将其保存在一个单独的结构中，并由每个
	 * 按 Query 分配的 PlannerInfo 链接到该结构。
	 */
	glob = makeNode(PlannerGlobal);

	glob->boundParams = boundParams;
	glob->subplans = NIL;
	glob->subpaths = NIL;
	glob->subroots = NIL;
	glob->rewindPlanIDs = NULL;
	glob->finalrtable = NIL;
	glob->allRelids = NULL;
	glob->prunableRelids = NULL;
	glob->finalrteperminfos = NIL;
	glob->finalrowmarks = NIL;
	glob->resultRelations = NIL;
	glob->appendRelations = NIL;
	glob->partPruneInfos = NIL;
	glob->relationOids = NIL;
	glob->invalItems = NIL;
	glob->paramExecTypes = NIL;
	glob->lastPHId = 0;
	glob->lastRowMarkId = 0;
	glob->lastPlanNodeId = 0;
	glob->transientPlan = false;
	glob->dependsOnRole = false;
	glob->partition_directory = NULL;
	glob->rel_notnullatts_hash = NULL;

	/*
	 * 评估此查询是否可以使用并行模式。在独立后端中、命令尝试修改任何
	 * 数据时、游标操作中、GUC 设置为不允许并行的取值时，或者查询树中
	 * 存在并行不安全函数时，都无法使用并行模式。
	 *
	 * （注意，我们确实允许 CREATE TABLE AS、SELECT INTO 和 CREATE
	 * MATERIALIZED VIEW 使用并行计划，但这仅因为该命令正在写入一个工作
	 * 进程无法看到的全新表才安全。如果工作进程能够看到该表，那么组锁会
	 * 导致它们忽略主进程对 GIN 页的重量级锁，从而使其变得不安全。如果
	 * 以后要普遍允许并行插入，就必须以某种方式修复这个问题；更新和删除
	 * 还存在额外问题，尤其是组合 CID 方面的问题。）
	 *
	 * 目前，如果在并行工作进程内运行，我们不会尝试使用并行模式。以后
	 * 或许能够放宽这一限制，但目前最好不要让并行工作进程试图创建自己的
	 * 并行工作进程。
	 */
	if ((cursorOptions & CURSOR_OPT_PARALLEL_OK) != 0 &&
		IsUnderPostmaster &&
		parse->commandType == CMD_SELECT &&
		!parse->hasModifyingCTE &&
		max_parallel_workers_per_gather > 0 &&
		!IsParallelWorker())
	{
		/* 所有廉价检查均已通过，因此扫描查询树 */
		glob->maxParallelHazard = max_parallel_hazard(parse);
		glob->parallelModeOK = (glob->maxParallelHazard != PROPARALLEL_UNSAFE);
	}
	else
	{
		/* 跳过查询树扫描，直接假定其不安全 */
		glob->maxParallelHazard = PROPARALLEL_UNSAFE;
		glob->parallelModeOK = false;
	}

	/*
	 * glob->parallelModeNeeded 通常在此处设为 false，并在计划创建期间
	 * 实际创建了 Gather 或 Gather Merge 计划时改为 true（参见
	 * create_gather_plan、create_gather_merge_plan）。
	 *
	 * 然而，如果 debug_parallel_query = on 或 debug_parallel_query =
	 * regress，那么只要安全，即使最终计划不使用并行，我们也会强制进入
	 * 并行模式。如果查询包含任何并行不安全的内容，这样做就不安全；此时
	 * parallelModeOK 为 false。注意 parallelModeOK 在此之后不会改变。
	 * 否则，查询中的所有内容要么是并行安全的，要么是并行受限的，无论
	 * 哪种情况，强制施加并行模式限制都应该是安全的。如果最终导致出错，
	 * 则说明用户包含在查询中的某个函数实际上是并行不安全的，却被错误地
	 * 标记为并行安全或并行受限；或者说明查询规划器本身存在缺陷。
	 */
	glob->parallelModeNeeded = glob->parallelModeOK &&
		(debug_parallel_query != DEBUG_PARALLEL_OFF);

	/* 确定计划中有多大比例可能会被扫描 */
	if (cursorOptions & CURSOR_OPT_FAST_PLAN)
	{
		/*
		 * 我们实际上不知道用户最终会从游标中 FETCH 多少元组，但通常用户并
		 * 不需要全部元组，或者更希望使用快速启动计划以便更快处理部分元组。
		 * 使用一个 GUC 参数来决定针对哪一比例进行优化。
		 */
		tuple_fraction = cursor_tuple_fraction;

		/*
		 * 我们在文档中将 cursor_tuple_fraction 简单描述为一个比例，这意味
		 * 着边缘情况 0 和 1 必须在此处特殊处理。我们将 1 转换为 0（"所有元组"）
		 * 并将 0 转换为一个极小的比例。
		 */
		if (tuple_fraction >= 1.0)
			tuple_fraction = 0.0;
		else if (tuple_fraction <= 0.0)
			tuple_fraction = 1e-10;
	}
	else
	{
		/* 默认假设是需要所有元组 */
		tuple_fraction = 0.0;
	}

	/*
	 * 计算初始路径生成策略掩码。
	 *
	 * 某些策略（如 PGS_FOREIGNJOIN）没有对应的 enable_* GUC，因此这些
	 * 位在默认策略掩码中始终置位。
	 *
	 * 可能看起来令人惊讶的是，enable_indexscan 会同时设置 PGS_INDEXSCAN
	 * 和 PGS_INDEXONLYSCAN。然而，该 GUC 的历史行为确实如此：
	 * enable_indexscan=off 会禁用索引扫描和仅索引扫描路径，而
	 * enable_indexonlyscan=off 会将原本考虑的仅索引扫描路径转换为
	 * 索引扫描路径。
	 */
	glob->default_pgs_mask = PGS_APPEND | PGS_MERGE_APPEND | PGS_FOREIGNJOIN |
		PGS_GATHER | PGS_CONSIDER_NONPARTIAL;
	if (enable_tidscan)
		glob->default_pgs_mask |= PGS_TIDSCAN;
	if (enable_seqscan)
		glob->default_pgs_mask |= PGS_SEQSCAN;
	if (enable_indexscan)
		glob->default_pgs_mask |= PGS_INDEXSCAN | PGS_INDEXONLYSCAN;
	if (enable_indexonlyscan)
		glob->default_pgs_mask |= PGS_CONSIDER_INDEXONLY;
	if (enable_bitmapscan)
		glob->default_pgs_mask |= PGS_BITMAPSCAN;
	if (enable_mergejoin)
	{
		glob->default_pgs_mask |= PGS_MERGEJOIN_PLAIN;
		if (enable_material)
			glob->default_pgs_mask |= PGS_MERGEJOIN_MATERIALIZE;
	}
	if (enable_nestloop)
	{
		glob->default_pgs_mask |= PGS_NESTLOOP_PLAIN;
		if (enable_material)
			glob->default_pgs_mask |= PGS_NESTLOOP_MATERIALIZE;
		if (enable_memoize)
			glob->default_pgs_mask |= PGS_NESTLOOP_MEMOIZE;
	}
	if (enable_hashjoin)
		glob->default_pgs_mask |= PGS_HASHJOIN;
	if (enable_gathermerge)
		glob->default_pgs_mask |= PGS_GATHER_MERGE;
	if (enable_partitionwise_join)
		glob->default_pgs_mask |= PGS_CONSIDER_PARTITIONWISE;

	/* 在初始化 "glob" 后允许插件接管控制权 */
	if (planner_setup_hook)
		(*planner_setup_hook) (glob, parse, query_string, cursorOptions,
							   &tuple_fraction, es);

	/* 主规划入口点（可能会为子查询递归调用） */
	root = subquery_planner(glob, parse, NULL, NULL, NULL, false,
							tuple_fraction, NULL);

	/* 选择最优路径并将其转换为计划 */
	final_rel = fetch_upper_rel(root, UPPERREL_FINAL, NULL);
	best_path = get_cheapest_fractional_path(final_rel, tuple_fraction);

	top_plan = create_plan(root, best_path);

	/*
	 * 如果正在为可滚动游标创建计划，请确保它可以按需反向运行。必要时
	 * 在顶部添加一个 Material 节点。
	 */
	if (cursorOptions & CURSOR_OPT_SCROLL)
	{
		if (!ExecSupportsBackwardScan(top_plan))
			top_plan = materialize_finished_plan(top_plan);
	}

	/*
	 * 出于测试目的，可选地添加一个 Gather 节点，前提是这样做确实安全。
	 *
	 * 即使 top_plan 有并行安全的 initPlan，我们也可以添加 Gather，但此时
	 * 必须因 SS_finalize_plan 的限制而将 initPlan 移动到 Gather 节点上。
	 * 这在 debug_parallel_query = regress 时会导致回归测试出现外观上的
	 * 破坏，因为原本会出现在 top_plan 上的 initPlan 会移动到 Gather 上，
	 * 从而在 EXPLAIN 输出中消失。为了隐藏这一点而对 EXPLAIN 打补丁似乎
	 * 不值当，因此在 debug_parallel_query = regress 时跳过此操作。
	 */
	if (debug_parallel_query != DEBUG_PARALLEL_OFF &&
		top_plan->parallel_safe &&
		(top_plan->initPlan == NIL ||
		 debug_parallel_query != DEBUG_PARALLEL_REGRESS))
	{
		Gather	   *gather = makeNode(Gather);
		Cost		initplan_cost;
		bool		unsafe_initplans;

		gather->plan.targetlist = top_plan->targetlist;
		gather->plan.qual = NIL;
		gather->plan.lefttree = top_plan;
		gather->plan.righttree = NULL;
		gather->num_workers = 1;
		gather->single_copy = true;
		gather->invisible = (debug_parallel_query == DEBUG_PARALLEL_REGRESS);

		/* 将所有 initPlan 移动到新的顶层节点 */
		gather->plan.initPlan = top_plan->initPlan;
		top_plan->initPlan = NIL;

		/*
		 * 由于此 Gather 没有需要发信号的并行感知后代节点，因此不需要
		 * 重扫 Param。
		 */
		gather->rescan_param = -1;

		/*
		 * 理想情况下，我们应该使用 cost_gather，但为此构造虚拟路径数据似乎
		 * 并不比直接了解其行为更整洁。
		 */
		gather->plan.startup_cost = top_plan->startup_cost +
			parallel_setup_cost;
		gather->plan.total_cost = top_plan->total_cost +
			parallel_setup_cost + parallel_tuple_cost * top_plan->plan_rows;
		gather->plan.plan_rows = top_plan->plan_rows;
		gather->plan.plan_width = top_plan->plan_width;
		gather->plan.parallel_aware = false;
		gather->plan.parallel_safe = false;

		/*
		 * 从 top_plan 中删除 initPlan 的代价。我们不需要将其加到 Gather 节点上，
		 * 因为上面的代码已经将其包含在内了。
		 */
		SS_compute_initplan_cost(gather->plan.initPlan,
								 &initplan_cost, &unsafe_initplans);
		top_plan->startup_cost -= initplan_cost;
		top_plan->total_cost -= initplan_cost;

		/* 为并行计划使用并行模式。 */
		root->glob->parallelModeNeeded = true;

		top_plan = &gather->plan;
	}

	/*
	 * 如果生成了任何 Param，则遍历计划树并计算每个计划节点的
	 * extParam/allParam 集合。理想情况下，我们应将其合并到
	 * set_plan_references 的树遍历中，但目前必须分开进行，因为我们
	 * 需要在主计划之前而非之后访问子计划。
	 */
	if (glob->paramExecTypes != NIL)
	{
		Assert(list_length(glob->subplans) == list_length(glob->subroots));
		forboth(lp, glob->subplans, lr, glob->subroots)
		{
			Plan	   *subplan = (Plan *) lfirst(lp);
			PlannerInfo *subroot = lfirst_node(PlannerInfo, lr);

			SS_finalize_plan(subroot, subplan);
		}
		SS_finalize_plan(root, top_plan);
	}

	/* 计划的最终清理 */
	Assert(glob->finalrtable == NIL);
	Assert(glob->finalrteperminfos == NIL);
	Assert(glob->finalrowmarks == NIL);
	Assert(glob->resultRelations == NIL);
	Assert(glob->appendRelations == NIL);
	top_plan = set_plan_references(root, top_plan);
	/* ... 以及子计划（包括常规子计划和 initplan） */
	Assert(list_length(glob->subplans) == list_length(glob->subroots));
	forboth(lp, glob->subplans, lr, glob->subroots)
	{
		Plan	   *subplan = (Plan *) lfirst(lp);
		PlannerInfo *subroot = lfirst_node(PlannerInfo, lr);

		lfirst(lp) = set_plan_references(subroot, subplan);
	}

	/* 构建 PlannedStmt 结果 */
	result = makeNode(PlannedStmt);

	result->commandType = parse->commandType;
	result->queryId = parse->queryId;
	result->planOrigin = PLAN_STMT_STANDARD;
	result->hasReturning = (parse->returningList != NIL);
	result->hasModifyingCTE = parse->hasModifyingCTE;
	result->canSetTag = parse->canSetTag;
	result->transientPlan = glob->transientPlan;
	result->dependsOnRole = glob->dependsOnRole;
	result->parallelModeNeeded = glob->parallelModeNeeded;
	result->planTree = top_plan;
	result->partPruneInfos = glob->partPruneInfos;
	result->rtable = glob->finalrtable;
	result->unprunableRelids = bms_difference(glob->allRelids,
											  glob->prunableRelids);
	result->permInfos = glob->finalrteperminfos;
	result->subrtinfos = glob->subrtinfos;
	result->appendRelations = glob->appendRelations;
	result->subplans = glob->subplans;
	result->rewindPlanIDs = glob->rewindPlanIDs;
	result->rowMarks = glob->finalrowmarks;

	/*
	 * 从 resultRelations 和 rowMarks 计算 resultRelationRelids 和
	 * rowMarkRelids。这些可以作为廉价的成员资格检查使用。
	 */
	foreach(lc, glob->resultRelations)
		result->resultRelationRelids = bms_add_member(result->resultRelationRelids,
													  lfirst_int(lc));
	foreach(lc, glob->finalrowmarks)
		result->rowMarkRelids = bms_add_member(result->rowMarkRelids,
											   ((PlanRowMark *) lfirst(lc))->rti);

	result->relationOids = glob->relationOids;
	result->invalItems = glob->invalItems;
	result->paramExecTypes = glob->paramExecTypes;
	/* utilityStmt 应为 null，但顺便复制它也无妨 */
	result->utilityStmt = parse->utilityStmt;
	result->elidedNodes = glob->elidedNodes;
	result->stmt_location = parse->stmt_location;
	result->stmt_len = parse->stmt_len;

	result->jitFlags = PGJIT_NONE;
	if (jit_enabled && jit_above_cost >= 0 &&
		top_plan->total_cost > jit_above_cost)
	{
		result->jitFlags |= PGJIT_PERFORM;

		/*
		 * 决定应投入多少精力来生成更优的代码。
		 */
		if (jit_optimize_above_cost >= 0 &&
			top_plan->total_cost > jit_optimize_above_cost)
			result->jitFlags |= PGJIT_OPT3;
		if (jit_inline_above_cost >= 0 &&
			top_plan->total_cost > jit_inline_above_cost)
			result->jitFlags |= PGJIT_INLINE;

		/*
		 * 决定应针对哪些操作进行 JIT 编译。
		 */
		if (jit_expressions)
			result->jitFlags |= PGJIT_EXPR;
		if (jit_tuple_deforming)
			result->jitFlags |= PGJIT_DEFORM;
	}

	/* 在销毁 "glob" 之前允许插件接管控制权 */
	if (planner_shutdown_hook)
		(*planner_shutdown_hook) (glob, parse, query_string, result);

	if (glob->partition_directory != NULL)
		DestroyPartitionDirectory(glob->partition_directory);

	return result;
}


/*--------------------
 * subquery_planner
 * 	  针对子查询调用规划器。对于查询树中发现的每个子 SELECT，
 * 	  我们都会递归调用到此函数。
 *
 * glob 是当前规划器运行的全局状态。
 * parse 是由解析器和重写器生成的查询树。
 * plan_name 是要分配给此子计划的名称（顶层为 NULL）。
 * parent_root 是直接父 Query 的信息（顶层为 NULL）。
 * alternative_root 是此前创建的 PlannerInfo（当前查询层级是其
 * 替代实现），否则为 NULL。
 * 如果这是递归 WITH 查询，则 hasRecursion 为 true。
 * tuple_fraction 是预计将检索的元组比例。
 * tuple_fraction 的解释如下文 grouping_planner 中所述。
 * setops 用于集合操作子查询，为其提供所处上下文，以便生成针对该
 * 集合操作正确排序的路径。如果并非正在规划集合操作的子节点，或者
 * 是并不关心有序输入的集合操作子节点，则为 NULL。
 *
 * 基本上，此例程执行每个 Query 对象仅应执行一次的工作，随后调用
 * grouping_planner。过去，grouping_planner 可能针对同一个 Query
 * 对象递归调用；当前不再如此，但我们仍保留这两个例程之间的分离，
 * 以防日后再次需要。
 *
 * subquery_planner 会被递归调用，以处理在查询表达式和范围表中
 * 发现的子 Query 节点。
 *
 * 返回包含规划子查询期间生成的所有数据的 PlannerInfo 结构（"root"）。
 * 特别是，附加在 (UPPERREL_FINAL, NULL) 上层关系上的路径表示我们
 * 关于实现该查询最低代价方案的结论。顶层将选择最优路径，并将其传递给
 * createplan.c 以生成最终计划。
 * --------------------
 */
PlannerInfo *
subquery_planner(PlannerGlobal *glob, Query *parse, char *plan_name,
				 PlannerInfo *parent_root, PlannerInfo *alternative_root,
				 bool hasRecursion, double tuple_fraction,
				 SetOperationStmt *setops)
{
	PlannerInfo *root;
	List	   *newWithCheckOptions;
	List	   *newHaving;
	Bitmapset  *havingPushdownConflicts;
	int			havingIdx;
	bool		hasOuterJoins;
	bool		hasResultRTEs;
	RelOptInfo *final_rel;
	ListCell   *l;

	/* 为此次子查询创建 PlannerInfo 数据结构 */
	root = makeNode(PlannerInfo);
	root->parse = parse;
	root->glob = glob;
	root->query_level = parent_root ? parent_root->query_level + 1 : 1;
	root->plan_name = plan_name;
	if (alternative_root != NULL)
		root->alternative_plan_name = alternative_root->plan_name;
	else
		root->alternative_plan_name = plan_name;
	root->parent_root = parent_root;
	root->plan_params = NIL;
	root->outer_params = NULL;
	root->planner_cxt = CurrentMemoryContext;
	root->init_plans = NIL;
	root->cte_plan_ids = NIL;
	root->multiexpr_params = NIL;
	root->join_domains = NIL;
	root->eq_classes = NIL;
	root->ec_merging_done = false;
	root->last_rinfo_serial = 0;
	root->all_result_relids = NULL;
	root->leaf_result_relids = NULL;
	root->append_rel_list = NIL;
	root->row_identity_vars = NIL;
	root->rowMarks = NIL;
	memset(root->upper_rels, 0, sizeof(root->upper_rels));
	memset(root->upper_targets, 0, sizeof(root->upper_targets));
	root->processed_groupClause = NIL;
	root->processed_distinctClause = NIL;
	root->processed_tlist = NIL;
	root->update_colnos = NIL;
	root->grouping_map = NULL;
	root->minmax_aggs = NIL;
	root->qual_security_level = 0;
	root->hasPseudoConstantQuals = false;
	root->hasAlternativeSubPlans = false;
	root->placeholdersFrozen = false;
	root->hasRecursion = hasRecursion;
	root->assumeReplanning = false;
	if (hasRecursion)
		root->wt_param_id = assign_special_exec_param(root);
	else
		root->wt_param_id = -1;
	root->non_recursive_path = NULL;

	/*
	 * 创建顶层连接域。在 deconstruct_jointree 填充它之前，其中的内容
	 * 无效，但该节点必须先存在，以便我们能够构建引用它的 EquivalenceClass。
	 */
	root->join_domains = list_make1(makeNode(JoinDomain));

	/*
	 * 如果存在 WITH 列表，则处理每个 WITH 查询，将其转换为 RTE_SUBQUERY
	 * RTE，或者为其构建一个 initplan SubPlan 结构。
	 */
	if (parse->cteList)
		SS_process_ctes(root);

	/*
	 * 如果这是 MERGE 命令，则按需转换连接列表。
	 */
	transform_MERGE_to_join(parse);

	/*
	 * 扫描范围表中的关系 RTE，并检索每个关系所需的目录信息。利用这些
	 * 信息，清除没有任何子表的关系的 inh 标志，收集具有列非空约束的关系
	 * 的非空属性编号，以及为包含虚拟生成列的关系展开虚拟生成列。注意，
	 * 此步骤不会深入子链接和子查询；如果下面上拉了任何子链接或子查询，
	 * 则会在上拉之前处理它们的关系 RTE。
	 */
	parse = root->parse = preprocess_relation_rtes(root);

	/*
	 * 如果 FROM 子句为空，将其替换为虚拟的 RTE_RESULT RTE，以便我们
	 * 无需大量特殊情况来处理这种情况。
	 */
	replace_empty_jointree(parse);

	/*
	 * 在 WHERE 和 JOIN/ON 子句中查找 ANY 和 EXISTS SubLink，并尝试将
	 * 它们转换为连接。注意，此步骤不会深入子查询；如果下面上拉了任何
	 * 子查询，则会在上拉之前处理它们的 SubLink。
	 */
	if (parse->hasSubLinks)
		pull_up_sublinks(root);

	/*
	 * 扫描范围表中的函数 RTE，对其执行常量简化，然后尽可能内联它们（生成
	 * 可能接下来会被上拉的子查询）。此处的递归问题采用与 SubLink 相同的
	 * 方式处理。
	 */
	preprocess_function_rtes(root);

	/*
	 * 检查连接树中是否有任何子查询可以合并到此查询中。
	 */
	pull_up_subqueries(root);

	/*
	 * 如果这是一个简单的 UNION ALL 查询，则将其扁平化为一个追加关系
	 * （appendrel）。我们现在执行此操作，因为它需要对 UNION ALL 的叶查询
	 * 应用 pull_up_subqueries，而这些叶查询在上面没有被处理，因为它们
	 * 未被连接树引用（执行此操作之后它们将被引用）。
	 */
	if (parse->setOperations)
		flatten_simple_union_all(root);

	/*
	 * 检查范围表，以了解其中存在哪些类型的条目。如果未使用相关 SQL
	 * 特性，我们可以跳过后续部分处理；例如，如果没有 JOIN RTE，就可以
	 * 避免执行 flatten_join_alias_vars() 的开销。当然，这必须在我们完成
	 * 添加范围表条目之后进行。（注意：实际上，处理继承关系或分区关系可能会
	 * 在稍后添加其子表的 RTE；但这些条目必定都是 RTE_RELATION 条目，因此
	 * 不会使此处得出的结论失效。）
	 */
	root->hasJoinRTEs = false;
	root->hasLateralRTEs = false;
	root->group_rtindex = 0;
	hasOuterJoins = false;
	hasResultRTEs = false;
	foreach(l, parse->rtable)
	{
		RangeTblEntry *rte = lfirst_node(RangeTblEntry, l);

		switch (rte->rtekind)
		{
			case RTE_JOIN:
				root->hasJoinRTEs = true;
				if (IS_OUTER_JOIN(rte->jointype))
					hasOuterJoins = true;
				break;
			case RTE_RESULT:
				hasResultRTEs = true;
				break;
			case RTE_GROUP:
				Assert(parse->hasGroupRTE);
				root->group_rtindex = list_cell_number(parse->rtable, l) + 1;
				break;
			default:
				/* 其他 RTE 类型在此无需工作 */
				break;
		}

		if (rte->lateral)
			root->hasLateralRTEs = true;

		/*
		 * 我们现在也可以确定任意 securityQuals 所需的最大安全级别。添加
		 * 继承子表 RTE 不会影响这一点，因为子表没有自己的 securityQuals；
		 * 参见 expand_single_inheritance_child()。
		 */
		if (rte->securityQuals)
			root->qual_security_level = Max(root->qual_security_level,
											list_length(rte->securityQuals));
	}

	/*
	 * 现在是检查查询中提及的所有关系访问权限的方便时机，因为在进行任何
	 * 详细规划之前立即失败会更好。然而，出于历史原因，我们将此检查留到
	 * 执行器启动时进行。
	 *
	 * 不过需要注意，我们确实需要检查查询中提及的任何视图关系的访问权限，
	 * 以防止选择率估算函数泄露信息，因为这些函数仅检查视图所有者对底层表的
	 * 权限（参见 all_rows_selectable() 及其调用者）。这有点丑陋，因为它
	 * 意味着视图的访问权限会被检查两次，这也是最好在此处执行所有 ACL 检查
	 * 的另一个原因。
	 */
	foreach(l, parse->rtable)
	{
		RangeTblEntry *rte = lfirst_node(RangeTblEntry, l);

		if (rte->perminfoindex != 0 &&
			rte->relkind == RELKIND_VIEW)
		{
			RTEPermissionInfo *perminfo;
			bool		result;

			perminfo = getRTEPermissionInfo(parse->rteperminfos, rte);
			result = ExecCheckOneRelPerms(perminfo);
			if (!result)
				aclcheck_error(ACLCHECK_NO_PRIV, OBJECT_VIEW,
							   get_rel_name(perminfo->relid));
		}
	}

	/*
	 * 预处理 RowMark 信息。我们需要在子查询上拉之后执行此操作，以确保
	 * 所有基关系都已存在。
	 */
	preprocess_rowmarks(root);

	/*
	 * 设置 hasHavingQual 以记住是否存在 HAVING 子句。这是必需的，因为
	 * preprocess_expression 会将常量为真的条件化简为空的 qual 列表...
	 * 但 "HAVING TRUE" 在语义上并非空操作。
	 */
	root->hasHavingQual = (parse->havingQual != NULL);

	/*
	 * 预处理属于当前层级但已下推到子查询中的任意 PlaceHolderVar。这必须
	 * 在任何逻辑消费这些副本之前发生，特别是必须在下面的 SubLink 转换为
	 * SubPlan 之前完成。
	 */
	if (root->glob->lastPHId != 0)
		preprocess_subquery_phvs(root);

	/*
	 * 对目标列表和过滤条件（qual）以及查询树中的其他零散表达式执行
	 * 表达式预处理。注意，我们无需显式处理排序/分组表达式，因为它们
	 * 实际上是目标列表的一部分。
	 */
	parse->targetList = (List *)
		preprocess_expression(root, (Node *) parse->targetList,
							  EXPRKIND_TARGET);

	newWithCheckOptions = NIL;
	foreach(l, parse->withCheckOptions)
	{
		WithCheckOption *wco = lfirst_node(WithCheckOption, l);

		wco->qual = preprocess_expression(root, wco->qual,
										  EXPRKIND_QUAL);
		if (wco->qual != NULL)
			newWithCheckOptions = lappend(newWithCheckOptions, wco);
	}
	parse->withCheckOptions = newWithCheckOptions;

	parse->returningList = (List *)
		preprocess_expression(root, (Node *) parse->returningList,
							  EXPRKIND_TARGET);

	preprocess_qual_conditions(root, (Node *) parse->jointree);

	parse->havingQual = preprocess_expression(root, parse->havingQual,
											  EXPRKIND_QUAL);

	foreach(l, parse->windowClause)
	{
		WindowClause *wc = lfirst_node(WindowClause, l);

		/* partitionClause/orderClause 是排序/分组表达式 */
		wc->startOffset = preprocess_expression(root, wc->startOffset,
												EXPRKIND_LIMIT);
		wc->endOffset = preprocess_expression(root, wc->endOffset,
											  EXPRKIND_LIMIT);
	}

	parse->limitOffset = preprocess_expression(root, parse->limitOffset,
											   EXPRKIND_LIMIT);
	parse->limitCount = preprocess_expression(root, parse->limitCount,
											  EXPRKIND_LIMIT);

	if (parse->onConflict)
	{
		parse->onConflict->arbiterElems = (List *)
			preprocess_expression(root,
								  (Node *) parse->onConflict->arbiterElems,
								  EXPRKIND_ARBITER_ELEM);
		parse->onConflict->arbiterWhere =
			preprocess_expression(root,
								  parse->onConflict->arbiterWhere,
								  EXPRKIND_QUAL);
		parse->onConflict->onConflictSet = (List *)
			preprocess_expression(root,
								  (Node *) parse->onConflict->onConflictSet,
								  EXPRKIND_TARGET);
		parse->onConflict->onConflictWhere =
			preprocess_expression(root,
								  parse->onConflict->onConflictWhere,
								  EXPRKIND_QUAL);
		/* exclRelTlist 仅包含 Var，因此无需预处理 */
	}

	foreach(l, parse->mergeActionList)
	{
		MergeAction *action = (MergeAction *) lfirst(l);

		action->targetList = (List *)
			preprocess_expression(root,
								  (Node *) action->targetList,
								  EXPRKIND_TARGET);
		action->qual =
			preprocess_expression(root,
								  (Node *) action->qual,
								  EXPRKIND_QUAL);
	}

	parse->mergeJoinCondition =
		preprocess_expression(root, parse->mergeJoinCondition, EXPRKIND_QUAL);

	root->append_rel_list = (List *)
		preprocess_expression(root, (Node *) root->append_rel_list,
							  EXPRKIND_APPINFO);

	/* 还需要预处理 RTE 内的表达式 */
	foreach(l, parse->rtable)
	{
		RangeTblEntry *rte = lfirst_node(RangeTblEntry, l);
		int			kind;
		ListCell   *lcsq;

		if (rte->rtekind == RTE_RELATION)
		{
			if (rte->tablesample)
				rte->tablesample = (TableSampleClause *)
					preprocess_expression(root,
										  (Node *) rte->tablesample,
										  EXPRKIND_TABLESAMPLE);
		}
		else if (rte->rtekind == RTE_SUBQUERY)
		{
			/*
			 * 我们暂不对子查询的表达式执行全部预处理，因为那将在规划该子查询时
			 * 发生。但如果它包含当前层级的任何连接别名，这些别名现在就必须展开，
			 * 因为规划该子查询时不会执行此操作。只有在子查询是 LATERAL 时才
			 * 可能出现这种情况。
			 */
			if (rte->lateral && root->hasJoinRTEs)
				rte->subquery = (Query *)
					flatten_join_alias_vars(root, root->parse,
											(Node *) rte->subquery);
		}
		else if (rte->rtekind == RTE_FUNCTION)
		{
			/* 完整预处理函数表达式 */
			kind = rte->lateral ? EXPRKIND_RTFUNC_LATERAL : EXPRKIND_RTFUNC;
			rte->functions = (List *)
				preprocess_expression(root, (Node *) rte->functions, kind);
		}
		else if (rte->rtekind == RTE_TABLEFUNC)
		{
			/* 完整预处理函数表达式 */
			kind = rte->lateral ? EXPRKIND_TABLEFUNC_LATERAL : EXPRKIND_TABLEFUNC;
			rte->tablefunc = (TableFunc *)
				preprocess_expression(root, (Node *) rte->tablefunc, kind);
		}
		else if (rte->rtekind == RTE_VALUES)
		{
			/* 完整预处理 VALUES 列表 */
			kind = rte->lateral ? EXPRKIND_VALUES_LATERAL : EXPRKIND_VALUES;
			rte->values_lists = (List *)
				preprocess_expression(root, (Node *) rte->values_lists, kind);
		}
		else if (rte->rtekind == RTE_GROUP)
		{
			/* 完整预处理 groupexprs 列表 */
			rte->groupexprs = (List *)
				preprocess_expression(root, (Node *) rte->groupexprs,
									  EXPRKIND_GROUPEXPR);
		}

		/*
		 * 将 securityQuals 列表的每个元素当作独立的过滤条件表达式来处理
		 * （实际上它确实如此）。我们需要这样做以获得正确的 AND/OR 结构
		 * 规范化。注意，这会将每个元素转换为隐式 AND 子列表。
		 */
		foreach(lcsq, rte->securityQuals)
		{
			lfirst(lcsq) = preprocess_expression(root,
												 (Node *) lfirst(lcsq),
												 EXPRKIND_QUAL);
		}
	}

	/*
	 * 既然我们已完成表达式预处理（特别是已完成连接别名变量的扁平化），
	 * 就可以移除 joinaliasvars 列表了。它们不再与树中其余部分的表达式
	 * 相匹配，因为我们没有预处理这些列表中的表达式（也不想这样做；例如，
	 * 在那里展开 SubLink 会产生一个无用且未被引用的子计划）。保留它们
	 * 只会给后续遍历这棵树带来隐患。虽然我们可以尝试在此后的每次树遍历
	 * 中使用 QTW_IGNORE_JOINALIASES 来防止这一点，但听起来并不太可靠。
	 */
	if (root->hasJoinRTEs)
	{
		foreach(l, parse->rtable)
		{
			RangeTblEntry *rte = lfirst_node(RangeTblEntry, l);

			rte->joinaliasvars = NIL;
		}
	}

	/*
	 * 在扁平化 GROUP Var 之前，识别等值语义与 GROUP BY 不一致的 HAVING
	 * 子句。参见 find_having_conflicts。
	 */
	if (parse->hasGroupRTE)
		havingPushdownConflicts = find_having_conflicts(parse,
														root->group_rtindex);
	else
		havingPushdownConflicts = NULL;

	/*
	 * 将子查询的目标列表和 havingQual 中引用 GROUP 输出的任意 Var 替换
	 * 为底层的分组表达式。
	 *
	 * 注意，我们需要在预处理完分组表达式之后执行此替换，以确保分组
	 * 表达式中包含的每个 SubLink 只存在一个 SubPlan 实例。
	 */
	if (parse->hasGroupRTE)
	{
		parse->targetList = (List *)
			flatten_group_exprs(root, root->parse, (Node *) parse->targetList);
		parse->havingQual =
			flatten_group_exprs(root, root->parse, parse->havingQual);
	}

	/* 常量折叠可能已经移除了所有返回集合的函数 */
	if (parse->hasTargetSRFs)
		parse->hasTargetSRFs = expression_returns_set((Node *) parse->targetList);

	/*
	 * 如果有分组集，则将此查询的 groupingSets 树展开为扁平的分组集列表。
	 * 我们需要在优化 HAVING 之前执行此操作，因为在获得此表示形式之前，
	 * 无法轻易判断是否存在空分组集。
	 */
	if (parse->groupingSets)
	{
		parse->groupingSets =
			expand_grouping_sets(parse->groupingSets, parse->groupDistinct, -1);
	}

	/*
	 * 在某些情况下，我们可能希望将 HAVING 子句转移到 WHERE 中。如果
	 * HAVING 子句包含聚合函数（显然）或易变函数（因为 HAVING 子句本应
	 * 每组仅执行一次），则不能这样做。如果存在任何分组集，并且子句引用
	 * 了任何可因分组集而置空的列，也不能这样做；这些列的空值在分组步骤
	 * 之前尚不可用。（对 groupClause 的测试看似有误，但其实没问题：这只是
	 * 为了避免在 HAVING 子句不可能存在 Var 时运行 pull_varnos 的优化。）
	 *
	 * 对于在排序规则或操作符族上与 GROUP BY 冲突的 HAVING 子句，我们同样
	 * 不能这样做。这两种冲突都会在 flatten_group_exprs 之前检测到（参见
	 * 上面的 find_having_conflicts），并记录在 havingPushdownConflicts
	 * 位图集中。这里的位图集索引仍然有效，因为 flatten_group_exprs 使用
	 * expression_tree_mutator，后者会保留 havingQual 的列表长度和顺序。
	 *
	 * 此外，该子句的执行代价可能非常高，以致尽管损失了选择率，每组只执行
	 * 一次反而更划算。除非把整个规划过程执行两次，否则这很难估算，因此
	 * 我们采用启发式规则：包含子计划的子句留在 HAVING 中。否则，我们将该
	 * HAVING 子句移动或复制到 WHERE 中，希望在聚合前而非聚合后淘汰元组。
	 *
	 * 如果查询没有空分组集，我们可以直接将这样的子句移到 WHERE 中；任何
	 * 不满足该子句的分组都不会出现在输出中，因为它的任何元组都无法到达
	 * 分组或聚合阶段。否则，我们必须将该子句保留在 HAVING 中，以确保不会
	 * 发出虚假的聚合行。但此时该 HAVING 子句必定是退化的（不含变量），
	 * 因此可以将其复制到 WHERE 中，以便 query_planner() 在门控 Result
	 * 节点中使用它。（这里本来可以做得更好，但似乎不值得为此优化。）
	 *
	 * 注意，HAVING 子句可能包含未完全预处理的表达式。如果这些表达式是
	 * 分组项的一部分，就可能出现这种情况。在这些情况下，它们在解析器中
	 * 被替换为 GROUP Var，并在完成对 havingQual 的表达式预处理后再替换
	 * 回来。如果子句留在 HAVING 中，这不会有问题，因为这些表达式将在
	 * setrefs.c 中匹配到下层目标项。然而，如果子句被移动或复制到 WHERE
	 * 中，我们需要确保这些表达式经过完整的预处理。
	 *
	 * 注意，此时 havingQual 和 parse->jointree->quals 都处于隐式 AND
	 * 列表形式，尽管它们被声明为 Node *。
	 */
	newHaving = NIL;
	havingIdx = 0;
	foreach(l, (List *) parse->havingQual)
	{
		Node	   *havingclause = (Node *) lfirst(l);

		if (contain_agg_clause(havingclause) ||
			contain_volatile_functions(havingclause) ||
			contain_subplans(havingclause) ||
			bms_is_member(havingIdx, havingPushdownConflicts) ||
			(parse->groupClause && parse->groupingSets &&
			 bms_is_member(root->group_rtindex, pull_varnos(root, havingclause))))
		{
			/* 将其保留在 HAVING 中 */
			newHaving = lappend(newHaving, havingclause);
		}
		else if (parse->groupClause &&
				 (parse->groupingSets == NIL ||
				  (List *) linitial(parse->groupingSets) != NIL))
		{
			/* 存在 GROUP BY，但没有空分组集 */
			Node	   *whereclause;

			/* 完整预处理该 HAVING 子句 */
			whereclause = preprocess_expression(root, havingclause,
												EXPRKIND_QUAL);
			/* ... 并将其移至 WHERE */
			parse->jointree->quals = (Node *)
				list_concat((List *) parse->jointree->quals,
							(List *) whereclause);
		}
		else
		{
			/* 存在空分组集（可能是隐式的） */
			Node	   *whereclause;

			/* 完整预处理该 HAVING 子句 */
			whereclause = preprocess_expression(root, copyObject(havingclause),
												EXPRKIND_QUAL);
			/* ... 并在 WHERE 中放入一份副本 */
			parse->jointree->quals = (Node *)
				list_concat((List *) parse->jointree->quals,
							(List *) whereclause);
			/* ... 并且同时将其保留在 HAVING 中 */
			newHaving = lappend(newHaving, havingclause);
		}

		havingIdx++;
	}
	parse->havingQual = (Node *) newHaving;

	/*
	 * 如果有任何外连接，尝试将其化简为普通内连接。这一步骤在我们完成
	 * 表达式预处理之后执行最为容易。
	 */
	if (hasOuterJoins)
		reduce_outer_joins(root);

	/*
	 * 如果有任何 RTE_RESULT 关系，检查是否可以从连接树中删除它们。我们
	 * 还依赖此处理来扁平化外连接下面的单子节点 FromExpr。这一步骤在我们
	 * 完成表达式预处理和外连接化简之后执行最为有效。
	 */
	if (hasResultRTEs || hasOuterJoins)
		remove_useless_result_rtes(root);

	/*
	 * 执行主规划。
	 */
	grouping_planner(root, tuple_fraction, setops);

	/*
	 * 捕获我们可以访问的外层参数 ID 集合，供后续 extParam/allParam
	 * 计算使用。
	 */
	SS_identify_outer_params(root);

	/*
	 * 如果在此查询层级中创建了任何 initPlan，则调整幸存路径的代价和
	 * 并行安全标志以计入它们。initPlan 直到 create_plan() 运行时才会
	 * 实际附加到计划树上，但我们现在就必须计入它们的影响。
	 */
	final_rel = fetch_upper_rel(root, UPPERREL_FINAL, NULL);
	SS_charge_for_initplans(root, final_rel);

	/*
	 * 确保我们已为最终关系确定最低代价路径。（在此处而不是在
	 * grouping_planner 中执行此操作，会将 initPlan 代价纳入决策，
	 * 尽管这不太可能改变任何结果。）
	 */
	set_cheapest(final_rel);

	return root;
}

/*
 * preprocess_expression
 * 		对表达式执行 subquery_planner 的预处理工作，该表达式可以是
 * 		目标列表、WHERE 子句（包括 JOIN/ON 条件）、HAVING 子句或
 * 		其他若干内容。
 */
static Node *
preprocess_expression(PlannerInfo *root, Node *expr, int kind)
{
	/*
	 * 如果表达式为空，则快速退出。这种情况经常发生，值得检查。注意，
	 * null->null 对于隐式 AND 结果格式也是正确的转换。
	 */
	if (expr == NULL)
		return NULL;

	/*
	 * 如果查询包含任何连接 RTE，则将连接别名变量替换为基关系变量。我们
	 * 必须首先执行此操作，因为从 joinaliasvars 列表中提取的任何表达式都
	 * 尚未预处理。例如，如果我们在 sublink 处理之后执行此操作，从连接
	 * 别名展开的 sublink 将不会被处理。但我们可以在非 lateral RTE 函数、
	 * VALUES 列表和 TABLESAMPLE 子句中跳过此操作，因为它们不可能包含
	 * 当前查询层级的任何 Var。
	 */
	if (root->hasJoinRTEs &&
		!(kind == EXPRKIND_RTFUNC ||
		  kind == EXPRKIND_VALUES ||
		  kind == EXPRKIND_TABLESAMPLE ||
		  kind == EXPRKIND_TABLEFUNC))
		expr = flatten_join_alias_vars(root, root->parse, expr);

	/*
	 * 简化常量表达式。对于函数 RTE，这已由 preprocess_function_rtes
	 * 完成。（但注意对于 EXPRKIND_RTFUNC_LATERAL，我们必须再次执行，
	 * 因为它们此时可能包含由子查询扁平化或连接别名变量插入的未简化
	 * 子表达式。）
	 *
	 * 注意：此操作的一个关键作用是将命名参数函数调用转换为位置表示法，
	 * 并插入函数所有默认参数的当前实际值。为确保这一点发生，我们 *必须*
	 * 在此处处理所有表达式。早期 PG 版本有时会在看起来不值得费事时跳过
	 * 常量简化，但现在不能再那样做了。
	 *
	 * 注意：此操作还会将嵌套的 AND 和 OR 表达式扁平化为 N 参数形式。
	 * 此后对过滤条件表达式的所有处理都必须小心维持 AND/OR 扁平性 ---
	 * 也就是说，不得生成 AND 直接位于 AND 之下，或 OR 直接位于 OR 之下
	 * 的树结构。
	 */
	if (kind != EXPRKIND_RTFUNC)
		expr = eval_const_expressions(root, expr);

	/*
	 * 如果是过滤条件（qual）或 havingQual，则将其规范化。
	 */
	if (kind == EXPRKIND_QUAL)
	{
		expr = (Node *) canonicalize_qual((Expr *) expr, false);

#ifdef OPTIMIZER_DEBUG
		printf("After canonicalize_qual()\n");
		pprint(expr);
#endif
	}

	/*
	 * 检查包含 Const 数组的 ANY ScalarArrayOpExpr，并设置那些使用哈希
	 * 查找而非线性搜索可能执行得更快的表达式的 hashfuncid。
	 */
	if (kind == EXPRKIND_QUAL || kind == EXPRKIND_TARGET)
	{
		convert_saop_to_hashed_saop(expr);
	}

	/* 将 SubLink 展开为 SubPlan */
	if (root->parse->hasSubLinks)
		expr = SS_process_sublinks(root, expr, (kind == EXPRKIND_QUAL));

	/*
	 * XXX 除非你彻底理解了 SS_replace_correlation_vars 中的注释，
	 * 否则不要在此处插入任何代码 ...
	 */

	/* 将上层 Var 替换为 Param 节点（这在 VALUES 中确实可能发生） */
	if (root->query_level > 1)
		expr = SS_replace_correlation_vars(root, expr);

	/*
	 * 如果是过滤条件（qual）或 havingQual，则将其转换为隐式 AND 格式。
	 * （我们不想在 eval_const_expressions 之前执行此操作，因为后者无法
	 * 正确简化顶层 AND。此外，SS_process_sublinks 期望显式 AND 格式。）
	 */
	if (kind == EXPRKIND_QUAL)
		expr = (Node *) make_ands_implicit((Expr *) expr);

	return expr;
}

/*
 * preprocess_qual_conditions
 * 		递归扫描查询的连接树，并对其中的每个过滤条件执行
 * 		subquery_planner 的预处理工作。
 */
static void
preprocess_qual_conditions(PlannerInfo *root, Node *jtnode)
{
	if (jtnode == NULL)
		return;
	if (IsA(jtnode, RangeTblRef))
	{
		/* 此处无需处理 */
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		foreach(l, f->fromlist)
			preprocess_qual_conditions(root, lfirst(l));

		f->quals = preprocess_expression(root, f->quals, EXPRKIND_QUAL);
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		preprocess_qual_conditions(root, j->larg);
		preprocess_qual_conditions(root, j->rarg);

		j->quals = preprocess_expression(root, j->quals, EXPRKIND_QUAL);
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
}

/*
 * find_having_conflicts
 * 	  识别那些不得移至 WHERE 的 HAVING 子句，因为它们采用的等价关系
 * 	  与 GROUP BY 不同。将此类子句下推到 WHERE 会在分组发生前过滤
 * 	  单个行，从而消除原本会被 GROUP BY 合并为同一组的行，并因此改变
 * 	  聚合结果。
 *
 * 实际遍历由 expression_has_grouping_conflict 完成；有关它查找的冲突
 * 类型，请参见该函数。我们只需遍历 havingQual 并提供一个识别 GROUP
 * Var 的 HAVING 专用回调即可。
 *
 * 此函数必须在 flatten_group_exprs 之前调用，此时 HAVING 子句仍包含
 * GROUP Var（引用 RTE_GROUP 的 Var）。这些 GROUP Var 将 GROUP BY 的
 * 排序规则携带为其 varcollid，并允许我们通过 varattno 恢复分组 eqop。
 * 在扁平化之后，这些 Var 会被替换为底层表达式，要匹配回分组表达式就
 * 困难得多了。
 *
 * 返回一个 Bitmapset，其中包含存在冲突且必须留在 HAVING 中的子句在
 * havingQual 列表中的从零开始的索引。
 */
static Bitmapset *
find_having_conflicts(Query *parse, Index group_rtindex)
{
	Bitmapset  *result = NULL;
	having_grouping_ctx ctx;
	int			idx;

	if (parse->havingQual == NULL)
		return NULL;

	ctx.parse = parse;
	ctx.group_rtindex = group_rtindex;

	idx = 0;
	foreach_ptr(Node, clause, (List *) parse->havingQual)
	{
		if (expression_has_grouping_conflict(clause, having_var_grouping_eqop,
											 &ctx))
			result = bms_add_member(result, idx);
		idx++;
	}

	return result;
}

/*
 * having_var_grouping_eqop
 * 	  find_having_conflicts 的 grouping_eqop_callback。
 *
 * 如果 "var" 引用查询的 RTE_GROUP，则返回 GROUP BY 对应的等值操作符，
 * 否则返回 InvalidOid。
 */
static Oid
having_var_grouping_eqop(Var *var, void *context)
{
	having_grouping_ctx *ctx = (having_grouping_ctx *) context;

	if (var->varno != ctx->group_rtindex || var->varlevelsup != 0)
		return InvalidOid;

	return group_var_eqop(ctx->parse, var);
}

/*
 * group_var_eqop
 * 	  返回 GROUP BY 对给定 GROUP Var 使用的等值操作符。
 *
 * GROUP Var 的 varattno 是它在 RTE_GROUP 的 groupexprs 列表中从 1
 * 开始的索引；addRangeTableEntryForGroup 通过遍历 parse->groupClause
 * 并包含每个目标列表中存在对应 TLE 的 SortGroupClause 来构建该列表。
 * 在此处重放该遍历过程，以恢复给定 varattno 对应的 SortGroupClause。
 */
static Oid
group_var_eqop(Query *parse, Var *var)
{
	int			counter = 0;

	Assert(var->varlevelsup == 0);

	foreach_node(SortGroupClause, sgc, parse->groupClause)
	{
		if (get_sortgroupclause_tle(sgc, parse->targetList) == NULL)
			continue;
		if (++counter == var->varattno)
			return sgc->eqop;
	}

	elog(ERROR, "could not find GROUP clause for GROUP Var attno %d",
		 var->varattno);
	return InvalidOid;			/* 消除编译器警告 */
}

/*
 * preprocess_subquery_phvs
 * 		预处理本层级中被下推到子查询中的 PlaceHolderVar 副本。
 *
 * 当子查询（LATERAL RTE 或 SubLink 的子查询）引用必须包装在
 * PlaceHolderVar 中的上拉输出时，PHV 表达式会被下推到子查询中。
 * 子查询自身的规划会保留该副本不变，因为它属于当前层级，因此我们
 * 需要对其进行预处理。我们就地修改这些 PHV，临时将每个调整到当前
 * 层级，并按由内而外的顺序处理嵌套副本。
 */
static void
preprocess_subquery_phvs(PlannerInfo *root)
{
	preprocess_subquery_phvs_context context;

	context.root = root;
	context.sublevels_up = 0;
	(void) query_tree_walker(root->parse, preprocess_subquery_phvs_walker,
							 &context, 0);
}

static bool
preprocess_subquery_phvs_walker(Node *node,
								preprocess_subquery_phvs_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Query))
	{
		bool		result;

		context->sublevels_up++;
		result = query_tree_walker((Query *) node,
								   preprocess_subquery_phvs_walker,
								   context, 0);
		context->sublevels_up--;
		return result;
	}
	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		/* 先处理表达式中的任何嵌套副本 */
		(void) expression_tree_walker(node, preprocess_subquery_phvs_walker,
									  context);

		/*
		 * 这是我们下推到子查询中的某个 PHV 的副本吗？
		 */
		if (context->sublevels_up > 0 &&
			phv->phlevelsup == context->sublevels_up)
		{
			int			levelsup = phv->phlevelsup;
			Node	   *expr;

			/* 将表达式调整到当前层级，预处理，再调整回去 */
			expr = copyObject((Node *) phv->phexpr);
			IncrementVarSublevelsUp(expr, -levelsup, 0);
			expr = preprocess_expression(context->root, expr, EXPRKIND_PHV);
			IncrementVarSublevelsUp(expr, levelsup, 0);
			phv->phexpr = (Expr *) expr;
		}
		return false;
	}
	return expression_tree_walker(node, preprocess_subquery_phvs_walker,
								  context);
}

/*--------------------
 * grouping_planner
 * 	  执行与分组、聚合等相关的规划步骤。
 *
 * 此函数将所有必需的顶层处理添加到 query_planner 生成的扫描/连接路径中。
 *
 * tuple_fraction 是预计将检索的元组比例。
 * tuple_fraction 的解释如下：
 * 	  0：预计检索所有元组（正常情况）
 * 	  0 < tuple_fraction < 1：预计检索计划可用元组中的给定比例
 * 	  tuple_fraction >= 1：tuple_fraction 是预计检索的元组绝对数量
 * 		（即 LIMIT 指定值）。
 * setops 用于集合操作子查询，为其提供所处上下文，以便生成针对该
 * 集合操作正确排序的路径。如果并非正在规划集合操作的子节点，或者
 * 是并不关心有序输入的集合操作子节点，则为 NULL。
 *
 * 无返回值；有用输出位于附加到 *root 中 (UPPERREL_FINAL, NULL)
 * 上层关系的路径里。此外，root->processed_tlist 包含最终处理后的
 * 目标列表。
 *
 * 注意，我们尚未对最终关系执行 set_cheapest()；将其留给调用者处理
 * 更为方便。
 * --------------------
 */
static void
grouping_planner(PlannerInfo *root, double tuple_fraction,
				 SetOperationStmt *setops)
{
	Query	   *parse = root->parse;
	int64		offset_est = 0;
	int64		count_est = 0;
	double		limit_tuples = -1.0;
	bool		have_postponed_srfs = false;
	PathTarget *final_target;
	List	   *final_targets;
	List	   *final_targets_contain_srfs;
	bool		final_target_parallel_safe;
	RelOptInfo *current_rel;
	RelOptInfo *final_rel;
	FinalPathExtraData extra;
	ListCell   *lc;

	/* 如果存在 LIMIT/OFFSET，调整调用者提供的 tuple_fraction */
	if (parse->limitCount || parse->limitOffset)
	{
		tuple_fraction = preprocess_limit(root, tuple_fraction,
										  &offset_est, &count_est);

		/*
		 * 如果存在已知的 LIMIT 且没有未知的 OFFSET，我们可以估算使用有界排序
		 * 的效果。
		 */
		if (count_est > 0 && offset_est >= 0)
			limit_tuples = (double) count_est + (double) offset_est;
	}

	/* 使 tuple_fraction 对下层例程可用 */
	root->tuple_fraction = tuple_fraction;

	if (parse->setOperations)
	{
		/*
		 * 为集合操作构造路径。结果除了可能的顶层排序和/或 LIMIT 之外无需
		 * 任何工作。注意，递归并集的所有特殊工作均由 plan_set_operations 负责。
		 */
		current_rel = plan_set_operations(root);

		/*
		 * 我们应该不需要调用 preprocess_targetlist，因为我们肯定位于 SELECT
		 * 查询节点中。相反，使用 plan_set_operations 返回的 processed_tlist
		 * （因为这能说明它是否返回了任何 resjunk 列！），并从原始目标列表中
		 * 转移任何排序键信息。
		 */
		Assert(parse->commandType == CMD_SELECT);

		/* 为安全起见，复制 processed_tlist 而不是就地修改 */
		root->processed_tlist =
			postprocess_setop_tlist(copyObject(root->processed_tlist),
									parse->targetList);

		/* 同时提取集合操作结果目标列表的 PathTarget 形式 */
		final_target = current_rel->cheapest_total_path->pathtarget;

		/* 并检查它是否并行安全 */
		final_target_parallel_safe =
			is_parallel_safe(root, (Node *) final_target->exprs);

		/* 集合操作结果目标列表不可能包含任何 SRF */
		Assert(!parse->hasTargetSRFs);
		final_targets = final_targets_contain_srfs = NIL;

		/*
		 * 此处无法处理 FOR [KEY] UPDATE/SHARE（解析器应该已经检查过了，
		 * 但我们还是确认一下）。
		 */
		if (parse->rowMarks)
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
			/*------
			  translator: %s is a SQL row locking clause such as FOR UPDATE */
					 errmsg("%s is not allowed with UNION/INTERSECT/EXCEPT",
							LCS_asString(linitial_node(RowMarkClause,
													   parse->rowMarks)->strength))));

		/*
		 * 计算表示结果排序需求的路径键
		 */
		Assert(parse->distinctClause == NIL);
		root->sort_pathkeys = make_pathkeys_for_sortclauses(root,
															parse->sortClause,
															root->processed_tlist);
	}
	else
	{
		/* 无集合操作，执行常规规划 */
		PathTarget *sort_input_target;
		List	   *sort_input_targets;
		List	   *sort_input_targets_contain_srfs;
		bool		sort_input_target_parallel_safe;
		PathTarget *grouping_target;
		List	   *grouping_targets;
		List	   *grouping_targets_contain_srfs;
		bool		grouping_target_parallel_safe;
		PathTarget *scanjoin_target;
		List	   *scanjoin_targets;
		List	   *scanjoin_targets_contain_srfs;
		bool		scanjoin_target_parallel_safe;
		bool		scanjoin_target_same_exprs;
		bool		have_grouping;
		WindowFuncLists *wflists = NULL;
		List	   *activeWindows = NIL;
		grouping_sets_data *gset_data = NULL;
		standard_qp_extra qp_extra;

		/* 递归查询应当始终具有 setOperations */
		Assert(!root->hasRecursion);

		/* 预处理分组集和 GROUP BY 子句（如有） */
		if (parse->groupingSets)
		{
			gset_data = preprocess_grouping_sets(root);
		}
		else if (parse->groupClause)
		{
			/* 预处理常规 GROUP BY 子句（如有） */
			root->processed_groupClause = preprocess_groupclause(root, NIL);
		}

		/*
		 * 预处理目标列表。注意，剩余规划工作的大部分将使用目标列表的
		 * PathTarget 表示形式完成，但我们也必须保留最终目标列表的完整表示，
		 * 以便将其修饰信息（resname 等）转移到最终计划的最顶层目标列表。
		 * 这保存在 processed_tlist 中。
		 */
		preprocess_targetlist(root);

		/*
		 * 为所有聚合函数标记已解析的 aggtranstype，并检测重复或可共享
		 * 状态转移状态的聚合函数。我们必须在将目标列表切分到各个 pathtarget
		 * 之前执行此操作，否则 Aggref 节点的某些副本可能会漏掉标记。
		 */
		if (parse->hasAggs)
		{
			preprocess_aggrefs(root, (Node *) root->processed_tlist);
			preprocess_aggrefs(root, (Node *) parse->havingQual);
		}

		/*
		 * 在目标列表中定位所有窗口函数。（我们不需要查看其他地方，因为
		 * ORDER BY 中使用的表达式也会在其中。）注意，它们可能全部已被常量
		 * 折叠消除，这种情况下我们无需再做任何工作。
		 */
		if (parse->hasWindowFuncs)
		{
			wflists = find_window_functions((Node *) root->processed_tlist,
											list_length(parse->windowClause));
			if (wflists->numWindowFuncs > 0)
			{
				/*
				 * 查看是否可以对每个 WindowClause 进行修改，使执行器能够更快地执行
				 * WindowFunc。
				 */
				optimize_window_clauses(root, wflists);

				/* 提取实际使用中的窗口列表。 */
				activeWindows = select_active_windows(root, wflists);

				/* 确保它们都有名称，供 EXPLAIN 使用。 */
				name_active_windows(activeWindows);
			}
			else
				parse->hasWindowFuncs = false;
		}

		/*
		 * 预处理 MIN/MAX 聚合函数（如有）。注意：在此处和 query_planner()
		 * 调用之间添加逻辑时需谨慎。MIN/MAX 可优化场景所需的任何逻辑都必须
		 * 在 planagg.c 中复制一份。
		 */
		if (parse->hasAggs)
			preprocess_minmax_aggregates(root);

		/*
		 * 确定 query_planner 的结果子计划需要返回的行数是否存在硬上限。
		 * 即使我们知道总体上存在硬上限，如果查询包含任何分组/聚合操作，或者
		 * 目标列表中包含 SRF，该上限也不适用。
		 */
		if (parse->groupClause ||
			parse->groupingSets ||
			parse->distinctClause ||
			parse->hasAggs ||
			parse->hasWindowFuncs ||
			parse->hasTargetSRFs ||
			root->hasHavingQual)
			root->limit_tuples = -1.0;
		else
			root->limit_tuples = limit_tuples;

		/* 设置 standard_qp_callback 所需的数据 */
		qp_extra.activeWindows = activeWindows;
		qp_extra.gset_data = gset_data;

		/*
		 * 如果当前是集合操作的子查询，将 SetOperationStmt 存入 qp_extra。
		 */
		qp_extra.setop = setops;

		/*
		 * 为此 Query 的扫描/连接部分（即 FROM/WHERE 子句所表示的处理）生成
		 * 最优的未排序和预排序路径。（注意，可能不存在任何预排序路径。）
		 * 我们还在 standard_qp_callback 中生成查询的排序子句、去重子句等的
		 * 路径键表示。
		 */
		current_rel = query_planner(root, standard_qp_callback, &qp_extra);

		/*
		 * 将查询的结果目标列表转换为 PathTarget 格式。
		 *
		 * 注意：这不能在 query_planner() 执行 appendrel 展开之前进行，因为
		 * 后者可能会向 root->processed_tlist 添加 resjunk 条目。等到之后执行
		 * 也有帮助，因为目标宽度估算可以使用在 query_planner() 内获得的按
		 * Var 统计的宽度值。
		 */
		final_target = create_pathtarget(root, root->processed_tlist);
		final_target_parallel_safe =
			is_parallel_safe(root, (Node *) final_target->exprs);

		/*
		 * 如果给出了 ORDER BY，考虑是否应使用排序后投影，并在需要时为前面
		 * 的步骤计算调整后的目标。
		 */
		if (parse->sortClause)
		{
			sort_input_target = make_sort_input_target(root,
													   final_target,
													   &have_postponed_srfs);
			sort_input_target_parallel_safe =
				is_parallel_safe(root, (Node *) sort_input_target->exprs);
		}
		else
		{
			sort_input_target = final_target;
			sort_input_target_parallel_safe = final_target_parallel_safe;
		}

		/*
		 * 如果存在窗口函数需要处理，任何分组步骤的输出都需要符合窗口函数的
		 * 需求；否则，它应为 sort_input_target。
		 */
		if (activeWindows)
		{
			grouping_target = make_window_input_target(root,
													   final_target,
													   activeWindows);
			grouping_target_parallel_safe =
				is_parallel_safe(root, (Node *) grouping_target->exprs);
		}
		else
		{
			grouping_target = sort_input_target;
			grouping_target_parallel_safe = sort_input_target_parallel_safe;
		}

		/*
		 * 如果存在分组或聚合操作，最顶层的扫描/连接计划节点必须输出分组步骤
		 * 需要的内容；否则，它应输出 grouping_target。
		 */
		have_grouping = (parse->groupClause || parse->groupingSets ||
						 parse->hasAggs || root->hasHavingQual);
		if (have_grouping)
		{
			scanjoin_target = make_group_input_target(root, final_target);
			scanjoin_target_parallel_safe =
				is_parallel_safe(root, (Node *) scanjoin_target->exprs);
		}
		else
		{
			scanjoin_target = grouping_target;
			scanjoin_target_parallel_safe = grouping_target_parallel_safe;
		}

		/*
		 * 如果目标列表中存在任何 SRF，我们必须将每个这样的 PathTarget 拆分为
		 * 计算 SRF 的目标和不含 SRF 的目标。将每个具名目标替换为不含 SRF 的
		 * 版本，并记住之后需要添加的额外投影步骤列表。
		 */
		if (parse->hasTargetSRFs)
		{
			/* final_target 不会重新计算 sort_input_target 中的任何 SRF */
			split_pathtarget_at_srfs(root, final_target, sort_input_target,
									 &final_targets,
									 &final_targets_contain_srfs);
			final_target = linitial_node(PathTarget, final_targets);
			Assert(!linitial_int(final_targets_contain_srfs));
			/* 同样适用于 sort_input_target 与 grouping_target */
			split_pathtarget_at_srfs(root, sort_input_target, grouping_target,
									 &sort_input_targets,
									 &sort_input_targets_contain_srfs);
			sort_input_target = linitial_node(PathTarget, sort_input_targets);
			Assert(!linitial_int(sort_input_targets_contain_srfs));
			/* 同样适用于 grouping_target 与 scanjoin_target */
			split_pathtarget_at_srfs_grouping(root,
											  grouping_target, scanjoin_target,
											  &grouping_targets,
											  &grouping_targets_contain_srfs);
			grouping_target = linitial_node(PathTarget, grouping_targets);
			Assert(!linitial_int(grouping_targets_contain_srfs));
			/* scanjoin_target 不会有任何预先为其计算的 SRF */
			split_pathtarget_at_srfs(root, scanjoin_target, NULL,
									 &scanjoin_targets,
									 &scanjoin_targets_contain_srfs);
			scanjoin_target = linitial_node(PathTarget, scanjoin_targets);
			Assert(!linitial_int(scanjoin_targets_contain_srfs));
		}
		else
		{
			/* 初始化列表；对于其中大多数，虚拟值即可 */
			final_targets = final_targets_contain_srfs = NIL;
			sort_input_targets = sort_input_targets_contain_srfs = NIL;
			grouping_targets = grouping_targets_contain_srfs = NIL;
			scanjoin_targets = list_make1(scanjoin_target);
			scanjoin_targets_contain_srfs = NIL;
		}

		/* 应用扫描/连接目标。 */
		scanjoin_target_same_exprs = list_length(scanjoin_targets) == 1
			&& equal(scanjoin_target->exprs, current_rel->reltarget->exprs);
		apply_scanjoin_target_to_paths(root, current_rel, scanjoin_targets,
									   scanjoin_targets_contain_srfs,
									   scanjoin_target_parallel_safe,
									   scanjoin_target_same_exprs);

		/*
		 * 将刚才计算的各个上层关系 PathTarget 保存到 root->upper_targets[] 中。
		 * 核心代码不使用它，但它为扩展提供了获取该信息的便利位置。为了一致性，
		 * 我们保存所有中间目标，即使当前查询可能不需要某些对应的上层关系。
		 */
		root->upper_targets[UPPERREL_FINAL] = final_target;
		root->upper_targets[UPPERREL_ORDERED] = final_target;
		root->upper_targets[UPPERREL_DISTINCT] = sort_input_target;
		root->upper_targets[UPPERREL_PARTIAL_DISTINCT] = sort_input_target;
		root->upper_targets[UPPERREL_WINDOW] = sort_input_target;
		root->upper_targets[UPPERREL_GROUP_AGG] = grouping_target;

		/*
		 * 如果存在分组和/或聚合，考虑实现它的方法。我们构建一个新的上层关系
		 * 来表示此阶段的输出。
		 */
		if (have_grouping)
		{
			current_rel = create_grouping_paths(root,
												current_rel,
												grouping_target,
												grouping_target_parallel_safe,
												gset_data);
			/* 如果 grouping_target 包含 SRF，则进行修正 */
			if (parse->hasTargetSRFs)
				adjust_paths_for_srfs(root, current_rel,
									  grouping_targets,
									  grouping_targets_contain_srfs);
		}

		/*
		 * 如果存在窗口函数，考虑实现它们的方法。我们构建一个新的上层关系来
		 * 表示此阶段的输出。
		 */
		if (activeWindows)
		{
			current_rel = create_window_paths(root,
											  current_rel,
											  grouping_target,
											  sort_input_target,
											  sort_input_target_parallel_safe,
											  wflists,
											  activeWindows);
			/* 如果 sort_input_target 包含 SRF，则进行修正 */
			if (parse->hasTargetSRFs)
				adjust_paths_for_srfs(root, current_rel,
									  sort_input_targets,
									  sort_input_targets_contain_srfs);
		}

		/*
		 * 如果存在 DISTINCT 子句，考虑实现它的方法。我们构建一个新的上层关系
		 * 来表示此阶段的输出。
		 */
		if (parse->distinctClause)
		{
			current_rel = create_distinct_paths(root,
												current_rel,
												sort_input_target);
		}
	}							/* if (setOperations) 结束 */

	/*
	 * 如果给出了 ORDER BY，考虑实现它的方法，并生成一个仅包含输出正确
	 * 排序且投影正确 final_target 的路径的新上层关系。我们可以在此处的
	 * 排序代价估算中应用原始的 limit_tuples 上限，但仅在没有延后处理的
	 * SRF 时才可以这样做。
	 */
	if (parse->sortClause)
	{
		current_rel = create_ordered_paths(root,
										   current_rel,
										   final_target,
										   final_target_parallel_safe,
										   have_postponed_srfs ? -1.0 :
										   limit_tuples);
		/* 如果 final_target 包含 SRF，则进行修正 */
		if (parse->hasTargetSRFs)
			adjust_paths_for_srfs(root, current_rel,
								  final_targets,
								  final_targets_contain_srfs);
	}

	/*
	 * 现在我们已准备好构建最终输出上层关系。
	 */
	final_rel = fetch_upper_rel(root, UPPERREL_FINAL, NULL);

	/*
	 * 如果输入关系标记为 consider_parallel，并且 LIMIT 子句中没有并行
	 * 不安全的内容，那么 final_rel 也可以标记为 consider_parallel。注意，
	 * 如果查询包含 rowMark 或不是 SELECT，则查询中每个关系的
	 * consider_parallel 都将为 false。
	 */
	if (current_rel->consider_parallel &&
		is_parallel_safe(root, parse->limitOffset) &&
		is_parallel_safe(root, parse->limitCount))
		final_rel->consider_parallel = true;

	/*
	 * 如果 current_rel 属于单个 FDW，那么 final_rel 也如此。
	 */
	final_rel->serverid = current_rel->serverid;
	final_rel->userid = current_rel->userid;
	final_rel->useridiscurrent = current_rel->useridiscurrent;
	final_rel->fdwroutine = current_rel->fdwroutine;

	/*
	 * 为 final_rel 生成路径。插入所有幸存路径，并在需要时添加 LockRows、
	 * Limit 和/或 ModifyTable 步骤。
	 */
	foreach(lc, current_rel->pathlist)
	{
		Path	   *path = (Path *) lfirst(lc);

		/*
		 * 如果存在 FOR [KEY] UPDATE/SHARE 子句，则添加 LockRows 节点。
		 * （注意：此处我们故意测试 parse->rowMarks 而非 root->rowMarks。
		 * 如果只存在非锁定 rowmark，它们应改由 ModifyTable 节点处理。不过，
		 * 进入 LockRows 节点的是 root->rowMarks。）
		 */
		if (parse->rowMarks)
		{
			path = (Path *) create_lockrows_path(root, final_rel, path,
												 root->rowMarks,
												 assign_special_exec_param(root));
		}

		/*
		 * 如果存在 LIMIT/OFFSET 子句，则添加 LIMIT 节点。
		 */
		if (limit_needed(parse))
		{
			path = (Path *) create_limit_path(root, final_rel, path,
											  parse->limitOffset,
											  parse->limitCount,
											  parse->limitOption,
											  offset_est, count_est);
		}

		/*
		 * 如果这是 INSERT/UPDATE/DELETE/MERGE，则添加 ModifyTable 节点。
		 */
		if (parse->commandType != CMD_SELECT)
		{
			Index		rootRelation;
			List	   *resultRelations = NIL;
			List	   *updateColnosLists = NIL;
			List	   *withCheckOptionLists = NIL;
			List	   *returningLists = NIL;
			List	   *mergeActionLists = NIL;
			List	   *mergeJoinConditions = NIL;
			List	   *rowMarks;

			if (bms_membership(root->all_result_relids) == BMS_MULTIPLE)
			{
				/* 继承的 UPDATE/DELETE/MERGE */
				RelOptInfo *top_result_rel = find_base_rel(root,
														   parse->resultRelation);
				int			resultRelation = -1;

				/* 将根结果关系传递给执行器。 */
				rootRelation = parse->resultRelation;

				/* 仅向 ModifyTable 添加叶表子关系。 */
				while ((resultRelation = bms_next_member(root->leaf_result_relids,
														 resultRelation)) >= 0)
				{
					RelOptInfo *this_result_rel = find_base_rel(root,
																resultRelation);

					/*
					 * 同时排除自添加到列表后已变成虚拟关系（dummy rel）的所有叶关系，
					 * 例如被约束排除所排除的叶关系。
					 */
					if (IS_DUMMY_REL(this_result_rel))
						continue;

					/* 构建 ModifyTable 所需的按目标关系列表 */
					resultRelations = lappend_int(resultRelations,
												  resultRelation);
					if (parse->commandType == CMD_UPDATE)
					{
						List	   *update_colnos = root->update_colnos;

						if (this_result_rel != top_result_rel)
							update_colnos =
								adjust_inherited_attnums_multilevel(root,
																	update_colnos,
																	this_result_rel->relid,
																	top_result_rel->relid);
						updateColnosLists = lappend(updateColnosLists,
													update_colnos);
					}
					if (parse->withCheckOptions)
					{
						List	   *withCheckOptions = parse->withCheckOptions;

						if (this_result_rel != top_result_rel)
							withCheckOptions = (List *)
								adjust_appendrel_attrs_multilevel(root,
																  (Node *) withCheckOptions,
																  this_result_rel,
																  top_result_rel);
						withCheckOptionLists = lappend(withCheckOptionLists,
													   withCheckOptions);
					}
					if (parse->returningList)
					{
						List	   *returningList = parse->returningList;

						if (this_result_rel != top_result_rel)
							returningList = (List *)
								adjust_appendrel_attrs_multilevel(root,
																  (Node *) returningList,
																  this_result_rel,
																  top_result_rel);
						returningLists = lappend(returningLists,
												 returningList);
					}
					if (parse->mergeActionList)
					{
						ListCell   *l;
						List	   *mergeActionList = NIL;

						/*
						 * 复制 MergeAction 并转换引用属性编号的内容。
						 */
						foreach(l, parse->mergeActionList)
						{
							MergeAction *action = lfirst(l),
									   *leaf_action = copyObject(action);

							leaf_action->qual =
								adjust_appendrel_attrs_multilevel(root,
																  (Node *) action->qual,
																  this_result_rel,
																  top_result_rel);
							leaf_action->targetList = (List *)
								adjust_appendrel_attrs_multilevel(root,
																  (Node *) action->targetList,
																  this_result_rel,
																  top_result_rel);
							if (leaf_action->commandType == CMD_UPDATE)
								leaf_action->updateColnos =
									adjust_inherited_attnums_multilevel(root,
																		action->updateColnos,
																		this_result_rel->relid,
																		top_result_rel->relid);
							mergeActionList = lappend(mergeActionList,
													  leaf_action);
						}

						mergeActionLists = lappend(mergeActionLists,
												   mergeActionList);
					}
					if (parse->commandType == CMD_MERGE)
					{
						Node	   *mergeJoinCondition = parse->mergeJoinCondition;

						if (this_result_rel != top_result_rel)
							mergeJoinCondition =
								adjust_appendrel_attrs_multilevel(root,
																  mergeJoinCondition,
																  this_result_rel,
																  top_result_rel);
						mergeJoinConditions = lappend(mergeJoinConditions,
													  mergeJoinCondition);
					}
				}

				if (resultRelations == NIL)
				{
					/*
					 * 我们成功排除了每个子关系，因此使用顶层目标关系的信息生成一个虚拟的
					 * 单关系计划（即使它可能不是叶表目标）。尽管显然不会更新或删除任何
					 * 数据，我们仍然需要一个 ModifyTable 节点，以便执行所有语句级触发器。
					 * （如果我们修改 nodeModifyTable.c 以允许零个目标关系，这里可能会
					 * 更整洁，但这可能并不划算。）
					 */
					resultRelations = list_make1_int(parse->resultRelation);
					if (parse->commandType == CMD_UPDATE)
						updateColnosLists = list_make1(root->update_colnos);
					if (parse->withCheckOptions)
						withCheckOptionLists = list_make1(parse->withCheckOptions);
					if (parse->returningList)
						returningLists = list_make1(parse->returningList);
					if (parse->mergeActionList)
						mergeActionLists = list_make1(parse->mergeActionList);
					if (parse->commandType == CMD_MERGE)
						mergeJoinConditions = list_make1(parse->mergeJoinCondition);
				}
			}
			else
			{
				/* 单关系 INSERT/UPDATE/DELETE/MERGE。 */
				rootRelation = 0;	/* 没有单独的根关系 */
				resultRelations = list_make1_int(parse->resultRelation);
				if (parse->commandType == CMD_UPDATE)
					updateColnosLists = list_make1(root->update_colnos);
				if (parse->withCheckOptions)
					withCheckOptionLists = list_make1(parse->withCheckOptions);
				if (parse->returningList)
					returningLists = list_make1(parse->returningList);
				if (parse->mergeActionList)
					mergeActionLists = list_make1(parse->mergeActionList);
				if (parse->commandType == CMD_MERGE)
					mergeJoinConditions = list_make1(parse->mergeJoinCondition);
			}

			/*
			 * 如果存在 FOR [KEY] UPDATE/SHARE 子句，LockRows 节点将已经处理了
			 * 获取未锁定标记行的操作，否则我们需要由 ModifyTable 来完成。
			 */
			if (parse->rowMarks)
				rowMarks = NIL;
			else
				rowMarks = root->rowMarks;

			path = (Path *)
				create_modifytable_path(root, final_rel,
										path,
										parse->commandType,
										parse->canSetTag,
										parse->resultRelation,
										rootRelation,
										resultRelations,
										updateColnosLists,
										withCheckOptionLists,
										returningLists,
										rowMarks,
										parse->onConflict,
										mergeActionLists,
										mergeJoinConditions,
										assign_special_exec_param(root));
		}

		/* 并将其加入 final_rel */
		add_path(final_rel, path);
	}

	/*
	 * 如果外层查询层级可能能够利用它们，那么也为 final_rel 生成部分路径。
	 */
	if (final_rel->consider_parallel && root->query_level > 1 &&
		!limit_needed(parse))
	{
		Assert(!parse->rowMarks && parse->commandType == CMD_SELECT);
		foreach(lc, current_rel->partial_pathlist)
		{
			Path	   *partial_path = (Path *) lfirst(lc);

			add_partial_path(final_rel, partial_path);
		}
	}

	extra.limit_needed = limit_needed(parse);
	extra.limit_tuples = limit_tuples;
	extra.count_est = count_est;
	extra.offset_est = offset_est;

	/*
	 * 如果存在一个负责查询中所有基关系的 FDW，则允许其考虑添加
	 * ForeignPath。
	 */
	if (final_rel->fdwroutine &&
		final_rel->fdwroutine->GetForeignUpperPaths)
		final_rel->fdwroutine->GetForeignUpperPaths(root, UPPERREL_FINAL,
													current_rel, final_rel,
													&extra);

	/* 允许扩展可能添加更多路径 */
	if (create_upper_paths_hook)
		(*create_upper_paths_hook) (root, UPPERREL_FINAL,
									current_rel, final_rel, &extra);

	/* 注意：目前我们将执行 set_cheapest() 的工作留给调用者 */
}

/*
 * 对 groupingSets 子句及相关数据执行预处理。
 *
 * 我们期望 parse->groupingSets 已由 expand_grouping_sets() 展开为扁平的
 * 分组集列表（即仅包含 ressortgroupref 编号的整数列表）。此函数处理
 * 将分组集组织为 rollup 列表并准备注释的初步步骤，这些注释稍后将填充
 * 大小估算值。
 */
static grouping_sets_data *
preprocess_grouping_sets(PlannerInfo *root)
{
	Query	   *parse = root->parse;
	List	   *sets;
	int			maxref = 0;
	ListCell   *lc_set;
	grouping_sets_data *gd = palloc0_object(grouping_sets_data);

	/*
	 * 当前在存在分组集时我们不尝试优化 groupClause，因此只需将其复制到
	 * processed_groupClause 中。
	 */
	root->processed_groupClause = parse->groupClause;

	/* 检测不可哈希和不可排序的分组表达式 */
	gd->any_hashable = false;
	gd->unhashable_refs = NULL;
	gd->unsortable_refs = NULL;
	gd->unsortable_sets = NIL;

	if (parse->groupClause)
	{
		ListCell   *lc;

		foreach(lc, parse->groupClause)
		{
			SortGroupClause *gc = lfirst_node(SortGroupClause, lc);
			Index		ref = gc->tleSortGroupRef;

			if (ref > maxref)
				maxref = ref;

			if (!gc->hashable)
				gd->unhashable_refs = bms_add_member(gd->unhashable_refs, ref);

			if (!OidIsValid(gc->sortop))
				gd->unsortable_refs = bms_add_member(gd->unsortable_refs, ref);
		}
	}

	/* 分配用于重映射的工作区数组 */
	gd->tleref_to_colnum_map = (int *) palloc((maxref + 1) * sizeof(int));

	/*
	 * 如果存在任何不可排序的分组集，我们必须在尝试准备 rollup 之前将其
	 * 提取出来。不可排序的分组集不会经过 reorder_grouping_sets，因此我们
	 * 必须在此处应用 GroupingSetData 注释。
	 */
	if (!bms_is_empty(gd->unsortable_refs))
	{
		List	   *sortable_sets = NIL;
		ListCell   *lc;

		foreach(lc, parse->groupingSets)
		{
			List	   *gset = (List *) lfirst(lc);

			if (bms_overlap_list(gd->unsortable_refs, gset))
			{
				GroupingSetData *gs = makeNode(GroupingSetData);

				gs->set = gset;
				gd->unsortable_sets = lappend(gd->unsortable_sets, gs);

				/*
				 * 我们必须在此处强制要求不可排序的分组集是可哈希的；后续代码会做此
				 * 假设。解析分析仅检查每个单独的列是否可哈希或可排序。
				 *
				 * 注意，通过此测试并不能保证能够生成计划；可能还存在其他阻碍因素。
				 */
				if (bms_overlap_list(gd->unhashable_refs, gset))
					ereport(ERROR,
							(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
							 errmsg("could not implement GROUP BY"),
							 errdetail("Some of the datatypes only support hashing, while others only support sorting.")));
			}
			else
				sortable_sets = lappend(sortable_sets, gset);
		}

		if (sortable_sets)
			sets = extract_rollup_sets(sortable_sets);
		else
			sets = NIL;
	}
	else
		sets = extract_rollup_sets(parse->groupingSets);

	foreach(lc_set, sets)
	{
		List	   *current_sets = (List *) lfirst(lc_set);
		RollupData *rollup = makeNode(RollupData);
		GroupingSetData *gs;

		/*
		 * 将当前分组集列表重新排序为正确的前缀顺序。如果只需要一趟聚合，
		 * 则尝试使列表匹配 ORDER BY 子句；如果需要多趟聚合，则不费心这样做。
		 *
		 * 注意，这会将分组集从成员最少优先重排为成员最多优先，并应用
		 * GroupingSetData 注释，不过数据将在稍后填充。
		 */
		current_sets = reorder_grouping_sets(current_sets,
											 (list_length(sets) == 1
											  ? parse->sortClause
											  : NIL));

		/*
		 * 获取初始（因而也是最大的）分组集。
		 */
		gs = linitial_node(GroupingSetData, current_sets);

		/*
		 * 相应地排列 groupClause。如果第一个分组集为空，那么 groupClause 也
		 * 必须为空；否则我们必须强制使 groupClause 匹配该分组集的顺序。
		 *
		 * （只有在所有非空分组集都不可排序时，即使 parse->groupClause 非空，
		 * 第一个分组集才可能为空。哈希分组集的 groupClause 在稍后构建。）
		 */
		if (gs->set)
			rollup->groupClause = preprocess_groupclause(root, gs->set);
		else
			rollup->groupClause = NIL;

		/*
		 * 它是否可哈希？尽管我们稍后会实际强制不对空集合进行哈希，但此处仍假定
		 * 空集合是可哈希的。但如果除了空集合之外别无他物，则不必费心（因为在
		 * 这种情况下无法对任何东西做哈希）。
		 */
		if (gs->set &&
			!bms_overlap_list(gd->unhashable_refs, gs->set))
		{
			rollup->hashable = true;
			gd->any_hashable = true;
		}

		/*
		 * 既然我们已确定了这组分组集对应 groupClause 的顺序，就需要将分组集
		 * 中的条目从 sortgroupref 重映射为指向该分组集集合对应 groupClause 的
		 * 普通索引（从 0 开始）。不过，我们仍保留原始形式以供后续使用。
		 */
		rollup->gsets = remap_to_groupclause_idx(rollup->groupClause,
												 current_sets,
												 gd->tleref_to_colnum_map);
		rollup->gsets_data = current_sets;

		gd->rollups = lappend(gd->rollups, rollup);
	}

	if (gd->unsortable_sets)
	{
		/*
		 * 我们尚未确定其对应的 groupclause，但估算时需要基于索引的列表。目前
		 * 先基于整个原始 groupclause 构建 hash_sets_idx。
		 */
		gd->hash_sets_idx = remap_to_groupclause_idx(parse->groupClause,
													 gd->unsortable_sets,
													 gd->tleref_to_colnum_map);
		gd->any_hashable = true;
	}

	return gd;
}

/*
 * 给定一个 groupclause 和一个 GroupingSetData 列表，返回映射为该给定
 * groupclause 索引的等价集合（不含注释信息）。
 */
static List *
remap_to_groupclause_idx(List *groupClause,
						 List *gsets,
						 int *tleref_to_colnum_map)
{
	int			ref = 0;
	List	   *result = NIL;
	ListCell   *lc;

	foreach(lc, groupClause)
	{
		SortGroupClause *gc = lfirst_node(SortGroupClause, lc);

		tleref_to_colnum_map[gc->tleSortGroupRef] = ref++;
	}

	foreach(lc, gsets)
	{
		List	   *set = NIL;
		ListCell   *lc2;
		GroupingSetData *gs = lfirst_node(GroupingSetData, lc);

		foreach(lc2, gs->set)
		{
			set = lappend_int(set, tleref_to_colnum_map[lfirst_int(lc2)]);
		}

		result = lappend(result, set);
	}

	return result;
}


/*
 * preprocess_rowmarks - 按需设置 PlanRowMark
 */
static void
preprocess_rowmarks(PlannerInfo *root)
{
	Query	   *parse = root->parse;
	Bitmapset  *rels;
	List	   *prowmarks;
	ListCell   *l;
	int			i;

	if (parse->rowMarks)
	{
		/*
		 * 如果 FOR [KEY] UPDATE/SHARE 出现在分组内部，就会出问题，因为分组会
		 * 使对单个元组 CTID 的引用失效。这在解析时也会检查，但由于规则替换、
		 * 查询上拉等原因，那还不够充分。
		 */
		CheckSelectLocking(parse, linitial_node(RowMarkClause,
												parse->rowMarks)->strength);
	}
	else
	{
		/*
		 * 我们仅在 UPDATE、DELETE、MERGE 或 FOR [KEY] UPDATE/SHARE 时需要
		 * rowmark。
		 */
		if (parse->commandType != CMD_UPDATE &&
			parse->commandType != CMD_DELETE &&
			parse->commandType != CMD_MERGE)
			return;
	}

	/*
	 * 我们需要为除目标关系之外的所有基关系设置 rowmark。我们创建一个包含
	 * 所有基关系的位图集，然后移除不需要的项或已有 FOR [KEY] UPDATE/SHARE
	 * 标记的项。
	 */
	rels = get_relids_in_jointree((Node *) parse->jointree, false, false);
	if (parse->resultRelation)
		rels = bms_del_member(rels, parse->resultRelation);

	/*
	 * 将 RowMarkClause 转换为 PlanRowMark 表示。
	 */
	prowmarks = NIL;
	foreach(l, parse->rowMarks)
	{
		RowMarkClause *rc = lfirst_node(RowMarkClause, l);
		RangeTblEntry *rte = rt_fetch(rc->rti, parse->rtable);
		PlanRowMark *newrc;

		/*
		 * 当前在语法上不可能将 FOR UPDATE 等应用于更新/删除的目标关系。如果
		 * 将来变为可能，我们应该从 PlanRowMark 列表中移除该目标关系。
		 */
		Assert(rc->rti != parse->resultRelation);

		/*
		 * 忽略子查询的 RowMarkClause；它们不是真正的表，无法支持真正的锁定。
		 * 已扁平化到主查询中的子查询应被完全忽略。未扁平化的子查询将在下一个
		 * 循环中获得 ROW_MARK_COPY 项。
		 */
		if (rte->rtekind != RTE_RELATION)
			continue;

		rels = bms_del_member(rels, rc->rti);

		newrc = makeNode(PlanRowMark);
		newrc->rti = newrc->prti = rc->rti;
		newrc->rowmarkId = ++(root->glob->lastRowMarkId);
		newrc->markType = select_rowmark_type(rte, rc->strength);
		newrc->allMarkTypes = (1 << newrc->markType);
		newrc->strength = rc->strength;
		newrc->waitPolicy = rc->waitPolicy;
		newrc->isParent = false;

		prowmarks = lappend(prowmarks, newrc);
	}

	/*
	 * 现在，为所有非目标、未锁定的基关系添加 rowmark。
	 */
	i = 0;
	foreach(l, parse->rtable)
	{
		RangeTblEntry *rte = lfirst_node(RangeTblEntry, l);
		PlanRowMark *newrc;

		i++;
		if (!bms_is_member(i, rels))
			continue;

		newrc = makeNode(PlanRowMark);
		newrc->rti = newrc->prti = i;
		newrc->rowmarkId = ++(root->glob->lastRowMarkId);
		newrc->markType = select_rowmark_type(rte, LCS_NONE);
		newrc->allMarkTypes = (1 << newrc->markType);
		newrc->strength = LCS_NONE;
		newrc->waitPolicy = LockWaitBlock;	/* 无关紧要 */
		newrc->isParent = false;

		prowmarks = lappend(prowmarks, newrc);
	}

	root->rowMarks = prowmarks;
}

/*
 * 选择用于给定表的 RowMarkType
 */
RowMarkType
select_rowmark_type(RangeTblEntry *rte, LockClauseStrength strength)
{
	if (rte->rtekind != RTE_RELATION)
	{
		/* 如果根本不是表，则使用 ROW_MARK_COPY */
		return ROW_MARK_COPY;
	}
	else if (rte->relkind == RELKIND_FOREIGN_TABLE)
	{
		/* 如果 FDW 愿意，让它选择 rowmark 类型 */
		FdwRoutine *fdwroutine = GetFdwRoutineByRelId(rte->relid);

		if (fdwroutine->GetForeignRowMarkType != NULL)
			return fdwroutine->GetForeignRowMarkType(rte, strength);
		/* 否则，默认使用 ROW_MARK_COPY */
		return ROW_MARK_COPY;
	}
	else
	{
		/* 普通表，应用适当的锁类型 */
		switch (strength)
		{
			case LCS_NONE:

				/*
				 * 我们不需要元组锁，只需要重新获取该行的能力。
				 */
				return ROW_MARK_REFERENCE;
				break;
			case LCS_FORKEYSHARE:
				return ROW_MARK_KEYSHARE;
				break;
			case LCS_FORSHARE:
				return ROW_MARK_SHARE;
				break;
			case LCS_FORNOKEYUPDATE:
				return ROW_MARK_NOKEYEXCLUSIVE;
				break;
			case LCS_FORUPDATE:
				return ROW_MARK_EXCLUSIVE;
				break;
		}
		elog(ERROR, "unrecognized LockClauseStrength %d", (int) strength);
		return ROW_MARK_EXCLUSIVE;	/* 消除编译器警告 */
	}
}

/*
 * preprocess_limit - 对 LIMIT 和/或 OFFSET 子句执行预估算
 *
 * 我们尝试估算 LIMIT/OFFSET 子句的值，并将结果通过 *count_est 和
 * *offset_est 传回。如果对应子句不存在，这些变量设为 0；如果存在但
 * 无法估算其值，则设为 -1。（"0" 约定对 OFFSET 没问题，但对 LIMIT
 * 略显不妥：实际上我们把 LIMIT 0 当作 LIMIT 1 来估算。但这符合规划器
 * 从不估算少于一行的惯例。）这些值将被传递给 create_limit_path，修改
 * 此代码时请参见该函数。
 *
 * 返回值是经过适当调整、用于规划该查询的 tuple_fraction。此调整不可
 * 覆盖，因为它反映的是 grouping_planner() 确定会执行的计划动作，而非
 * 对上下文的假设。
 */
static double
preprocess_limit(PlannerInfo *root, double tuple_fraction,
				 int64 *offset_est, int64 *count_est)
{
	Query	   *parse = root->parse;
	Node	   *est;
	double		limit_fraction;

	/* 除非存在 LIMIT 或 OFFSET，否则不应调用 */
	Assert(parse->limitCount || parse->limitOffset);

	/*
	 * 尝试获取子句的值。我们使用 estimate_expression_value 主要是因为它
	 * 有时能对 Param 做出有用的估算。
	 */
	if (parse->limitCount)
	{
		est = estimate_expression_value(root, parse->limitCount);
		if (est && IsA(est, Const))
		{
			if (((Const *) est)->constisnull)
			{
				/* NULL 表示 LIMIT ALL，即无限制 */
				*count_est = 0; /* 视作不存在 */
			}
			else
			{
				*count_est = DatumGetInt64(((Const *) est)->constvalue);
				if (*count_est <= 0)
					*count_est = 1; /* 强制至少为 1 */
			}
		}
		else
			*count_est = -1;	/* 无法估算 */
	}
	else
		*count_est = 0;			/* 不存在 */

	if (parse->limitOffset)
	{
		est = estimate_expression_value(root, parse->limitOffset);
		if (est && IsA(est, Const))
		{
			if (((Const *) est)->constisnull)
			{
				/* 将 NULL 视作无偏移量；执行器也会如此处理 */
				*offset_est = 0;	/* 视作不存在 */
			}
			else
			{
				*offset_est = DatumGetInt64(((Const *) est)->constvalue);
				if (*offset_est < 0)
					*offset_est = 0;	/* 视作不存在 */
			}
		}
		else
			*offset_est = -1;	/* 无法估算 */
	}
	else
		*offset_est = 0;		/* 不存在 */

	if (*count_est != 0)
	{
		/*
		 * LIMIT 子句限制了返回元组的绝对数量。但是，如果它不是常量 LIMIT，
		 * 我们就必须猜测；由于没有更好的主意，假定需要计划结果的 10%。
		 */
		if (*count_est < 0 || *offset_est < 0)
		{
			/* LIMIT 或 OFFSET 是表达式... 暂且放弃精确计算... */
			limit_fraction = 0.10;
		}
		else
		{
			/* LIMIT（加上 OFFSET，如有）是所需元组的最大数量 */
			limit_fraction = (double) *count_est + (double) *offset_est;
		}

		/*
		 * 如果同时从调用者和 LIMIT 获得了绝对上限，则使用较小的值；如果两者
		 * 都是比例，也同样处理。如果一个是比例而另一个是绝对值，我们无法轻易
		 * 确定哪个更小，因此采用启发式规则：绝对值通常更小。
		 */
		if (tuple_fraction >= 1.0)
		{
			if (limit_fraction >= 1.0)
			{
				/* 两者都是绝对值 */
				tuple_fraction = Min(tuple_fraction, limit_fraction);
			}
			else
			{
				/* 调用者为绝对值，limit 为比例；使用调用者的值 */
			}
		}
		else if (tuple_fraction > 0.0)
		{
			if (limit_fraction >= 1.0)
			{
				/* 调用者为比例，limit 为绝对值；使用 limit */
				tuple_fraction = limit_fraction;
			}
			else
			{
				/* 两者都是比例 */
				tuple_fraction = Min(tuple_fraction, limit_fraction);
			}
		}
		else
		{
			/* 调用者未提供信息，直接使用 limit */
			tuple_fraction = limit_fraction;
		}
	}
	else if (*offset_est != 0 && tuple_fraction > 0.0)
	{
		/*
		 * 存在 OFFSET 但没有 LIMIT。这与 LIMIT 情况的作用完全不同：在这里，
		 * 我们需要增大而不是减小调用者的 tuple_fraction，因为 OFFSET 会导致
		 * 获取更多而不是更少的元组。不过，这仅在我们获得了 tuple_fraction > 0
		 * 时才重要。
		 *
		 * 同上，如果 OFFSET 存在但无法估算，则使用 10%。
		 */
		if (*offset_est < 0)
			limit_fraction = 0.10;
		else
			limit_fraction = (double) *offset_est;

		/*
		 * 如果同时从调用者和 OFFSET 获得了绝对计数，则将它们相加；如果两者
		 * 都是比例，也同样处理。如果一个是比例而另一个是绝对值，我们希望取
		 * 较大的那个，并启发式地假设比例值更大。
		 */
		if (tuple_fraction >= 1.0)
		{
			if (limit_fraction >= 1.0)
			{
				/* 两者都是绝对值，因此将它们相加 */
				tuple_fraction += limit_fraction;
			}
			else
			{
				/* 调用者为绝对值，limit 为比例；使用 limit */
				tuple_fraction = limit_fraction;
			}
		}
		else
		{
			if (limit_fraction >= 1.0)
			{
				/* 调用者为比例，limit 为绝对值；使用调用者的值 */
			}
			else
			{
				/* 两者都是比例，因此将它们相加 */
				tuple_fraction += limit_fraction;
				if (tuple_fraction >= 1.0)
					tuple_fraction = 0.0;	/* 假设获取全部 */
			}
		}
	}

	return tuple_fraction;
}

/*
 * limit_needed - 我们实际上是否需要 Limit 计划节点？
 *
 * 如果 OFFSET 为常量零且 LIMIT 为常量 null，我们可以跳过添加 Limit
 * 节点。这值得检查，因为 "OFFSET 0" 是优化屏障的常见写法。（由于
 * 规划器的其他地方仅检查 parse->limitOffset 是否非 NULL，它仍会作为
 * 优化屏障发挥作用 --- 我们只是抑制了不必要的运行时开销。）
 *
 * 这看起来可能可以合并到 preprocess_limit 中，但有一个关键区别：此处
 * 需要 OFFSET/LIMIT 中的硬常量，而在 preprocess_limit 中只需考虑估算值。
 */
bool
limit_needed(Query *parse)
{
	Node	   *node;

	node = parse->limitCount;
	if (node)
	{
		if (IsA(node, Const))
		{
			/* NULL 表示 LIMIT ALL，即无限制 */
			if (!((Const *) node)->constisnull)
				return true;	/* 带常量值的 LIMIT */
		}
		else
			return true;		/* 非常量 LIMIT */
	}

	node = parse->limitOffset;
	if (node)
	{
		if (IsA(node, Const))
		{
			/* 将 NULL 视作无偏移量；执行器也会如此处理 */
			if (!((Const *) node)->constisnull)
			{
				int64		offset = DatumGetInt64(((Const *) node)->constvalue);

				if (offset != 0)
					return true;	/* 带非零值的 OFFSET */
			}
		}
		else
			return true;		/* 非常量 OFFSET */
	}

	return false;				/* 不需要 Limit 计划节点 */
}

/*
 * preprocess_groupclause - 对 GROUP BY 子句执行准备工作
 *
 * 这里的思路是调整 GROUP BY 元素的顺序（其本身在语义上无关紧要）以匹配
 * ORDER BY，从而允许单次排序操作同时实现 ORDER BY 需求，并为实现
 * GROUP BY 的 Unique 步骤做好准备。我们还考虑 GROUP BY 与 ORDER BY
 * 元素之间的部分匹配，这可能允许使用增量排序来实现 ORDER BY。
 *
 * 我们还考虑 GROUP BY 元素的其他顺序，它们可能匹配其他可能计划（例如
 * 索引扫描）的排序顺序，从而降低代价。这在生成分组路径期间实现。详情
 * 请参见 get_useful_group_keys_orderings()。
 *
 * 注意：我们不需要对 distinctClause 进行类似处理，因为解析器已经强制
 * 要求其与 ORDER BY 匹配。
 *
 * 注意：我们返回一个全新的 List，但其元素是出现在 parse->groupClause
 * 中的相同 SortGroupClause。这很重要，因为后续处理可能会修改
 * processed_groupClause 列表。
 *
 * 对于分组集，各项的顺序改为强制与分组集保持一致（不在分组集中的项会被
 * 跳过）。尽可能排列分组集元素顺序以匹配 ORDER BY 的工作在其他地方完成。
 */
static List *
preprocess_groupclause(PlannerInfo *root, List *force)
{
	Query	   *parse = root->parse;
	List	   *new_groupclause = NIL;
	ListCell   *sl;
	ListCell   *gl;

	/* 对于分组集，我们需要强制指定排序顺序 */
	if (force)
	{
		foreach(sl, force)
		{
			Index		ref = lfirst_int(sl);
			SortGroupClause *cl = get_sortgroupref_clause(ref, parse->groupClause);

			new_groupclause = lappend(new_groupclause, cl);
		}

		return new_groupclause;
	}

	/* 如果没有 ORDER BY，此处无有益工作可做 */
	if (parse->sortClause == NIL)
		return list_copy(parse->groupClause);

	/*
	 * 扫描 ORDER BY 子句并构建匹配的 GROUP BY 项列表，但仅限于能形成
	 * 匹配前缀的范围。
	 *
	 * 此代码假定 sortClause 不包含重复项。
	 */
	foreach(sl, parse->sortClause)
	{
		SortGroupClause *sc = lfirst_node(SortGroupClause, sl);

		foreach(gl, parse->groupClause)
		{
			SortGroupClause *gc = lfirst_node(SortGroupClause, gl);

			if (equal(gc, sc))
			{
				new_groupclause = lappend(new_groupclause, gc);
				break;
			}
		}
		if (gl == NULL)
			break;				/* 无匹配项，因此停止扫描 */
	}


	/* 如果完全没有匹配，重排 GROUP BY 就没有意义 */
	if (new_groupclause == NIL)
		return list_copy(parse->groupClause);

	/*
	 * 将剩余的所有 GROUP BY 项添加到新列表中。我们不要求完全匹配，因为
	 * 即使是部分匹配也允许使用增量排序来实现 ORDER BY。此外，如果存在任何
	 * 不可排序的 GROUP BY 项，则直接放弃，因为那样无论如何都没有希望。
	 */
	foreach(gl, parse->groupClause)
	{
		SortGroupClause *gc = lfirst_node(SortGroupClause, gl);

		if (list_member_ptr(new_groupclause, gc))
			continue;			/* 它匹配了一个 ORDER BY 项 */
		if (!OidIsValid(gc->sortop))	/* 放弃，GROUP BY 无法排序 */
			return list_copy(parse->groupClause);
		new_groupclause = lappend(new_groupclause, gc);
	}

	/* 成功 --- 安装重排后的 GROUP BY 列表 */
	Assert(list_length(parse->groupClause) == list_length(new_groupclause));
	return new_groupclause;
}

/*
 * 提取各自可使用单趟 rollup 类型聚合实现的分组集列表。返回分组集列表
 * 的列表。
 *
 * 输入必须按最小集合优先排序。结果中的每个子列表也按最小集合优先排序。
 *
 * 我们希望在这里生成绝对最少数量的列表，以避免多余的排序。幸运的是，
 * 有一个算法可以解决这个问题：查找偏序集到链的最小划分问题（这正是我们
 * 所需要的，将分组集列表视为按集合包含关系排序的偏序集）可以映射为在
 * 二分图上查找最大基数匹配的问题，该问题可在多项式时间内求解，最坏情况
 * 不超过 O(n^2.5)，且通常好得多。由于我们的 N 最多为 4096，因此无需
 * 考虑回退到启发式或近似方法。（在我那台普通系统上，即使关闭优化并启用
 * 断言，12 维 cube 的规划时间也不到半秒。）
 */
static List *
extract_rollup_sets(List *groupingSets)
{
	int			num_sets_raw = list_length(groupingSets);
	int			num_empty = 0;
	int			num_sets = 0;	/* 非重复集合 */
	int			num_chains = 0;
	List	   *result = NIL;
	List	  **results;
	List	  **orig_sets;
	Bitmapset **set_masks;
	int		   *chains;
	short	  **adjacency;
	short	   *adjacency_buf;
	BipartiteMatchState *state;
	int			i;
	int			j;
	int			j_size;
	ListCell   *lc1 = list_head(groupingSets);
	ListCell   *lc;

	/*
	 * 先剔除空集合。算法本身并不要求这样做，但规划器当前需要所有空集合都在
	 * 第一个列表中返回，因此我们在此处将它们剔除，并在稍后再加回来。
	 */
	while (lc1 && lfirst(lc1) == NIL)
	{
		++num_empty;
		lc1 = lnext(groupingSets, lc1);
	}

	/* 如果最终只有空集合，则立即退出。 */
	if (!lc1)
		return list_make1(groupingSets);

	/*----------
	 * 严格来说，我们此处不需要移除重复集合，但如果不这样做，它们往往会
	 * 散布在结果中，显得有些令人困惑（如果将来我们决定把它们优化掉，也会
	 * 很烦人）。因此我们在此处移除它们，并在稍后再加回来。
	 *
	 * 对于每个非重复集合，我们填充以下内容：
	 *
	 * orig_sets[i] = 原始集合列表的列表
	 * set_masks[i] = 用于测试包含关系的位图集
	 * adjacency[i] = 邻接索引数组 [n, v1, v2, ... vn]
	 *
	 * chains[i] 将是该集合被分配到的结果组。
	 *
	 * 我们将所有这些都从 1 而非 0 开始索引，因为把 0 留给图算法中的 NIL
	 * 节点非常方便。
	 * ----------
	 */
	orig_sets = palloc0((num_sets_raw + 1) * sizeof(List *));
	set_masks = palloc0((num_sets_raw + 1) * sizeof(Bitmapset *));
	adjacency = palloc0((num_sets_raw + 1) * sizeof(short *));
	adjacency_buf = palloc((num_sets_raw + 1) * sizeof(short));

	j_size = 0;
	j = 0;
	i = 1;

	for_each_cell(lc, groupingSets, lc1)
	{
		List	   *candidate = (List *) lfirst(lc);
		Bitmapset  *candidate_set = NULL;
		ListCell   *lc2;
		int			dup_of = 0;

		foreach(lc2, candidate)
		{
			candidate_set = bms_add_member(candidate_set, lfirst_int(lc2));
		}

		/* 只有当长度与先前的集合相同时，才可能是重复集合 */
		if (j_size == list_length(candidate))
		{
			int			k;

			for (k = j; k < i; ++k)
			{
				if (bms_equal(set_masks[k], candidate_set))
				{
					dup_of = k;
					break;
				}
			}
		}
		else if (j_size < list_length(candidate))
		{
			j_size = list_length(candidate);
			j = i;
		}

		if (dup_of > 0)
		{
			orig_sets[dup_of] = lappend(orig_sets[dup_of], candidate);
			bms_free(candidate_set);
		}
		else
		{
			int			k;
			int			n_adj = 0;

			orig_sets[i] = list_make1(candidate);
			set_masks[i] = candidate_set;

			/* 填充邻接列表；无需比较等长集合 */

			for (k = j - 1; k > 0; --k)
			{
				if (bms_is_subset(set_masks[k], candidate_set))
					adjacency_buf[++n_adj] = k;
			}

			if (n_adj > 0)
			{
				adjacency_buf[0] = n_adj;
				adjacency[i] = palloc((n_adj + 1) * sizeof(short));
				memcpy(adjacency[i], adjacency_buf, (n_adj + 1) * sizeof(short));
			}
			else
				adjacency[i] = NULL;

			++i;
		}
	}

	num_sets = i - 1;

	/*
	 * 应用图匹配算法来完成此工作。
	 */
	state = BipartiteMatch(num_sets, num_sets, adjacency);

	/*
	 * 现在，state->pair* 字段包含我们将集合分配到链所需的全部信息。
	 * 如果 pair_uv[u] = v 或 pair_vu[v] = u，则两个集合 (u,v) 属于同一条
	 * 链（两者都为真，但我们同时检查两者以便一趟完成）。
	 */
	chains = palloc0((num_sets + 1) * sizeof(int));

	for (i = 1; i <= num_sets; ++i)
	{
		int			u = state->pair_vu[i];
		int			v = state->pair_uv[i];

		if (u > 0 && u < i)
			chains[i] = chains[u];
		else if (v > 0 && v < i)
			chains[i] = chains[v];
		else
			chains[i] = ++num_chains;
	}

	/* 构建结果列表。 */
	results = palloc0((num_chains + 1) * sizeof(List *));

	for (i = 1; i <= num_sets; ++i)
	{
		int			c = chains[i];

		Assert(c > 0);

		results[c] = list_concat(results[c], orig_sets[i]);
	}

	/* 将所有空集合放回第一个列表中。 */
	while (num_empty-- > 0)
		results[1] = lcons(NIL, results[1]);

	/* 生成结果列表 */
	for (i = 1; i <= num_chains; ++i)
		result = lappend(result, results[i]);

	/*
	 * 释放所有资源。
	 *
	 * （对于小集合来说这过于挑剔了，但对于大集合，我们可能占用了不容忽视的
	 * 内存量。）
	 */
	BipartiteMatchFree(state);
	pfree(results);
	pfree(chains);
	for (i = 1; i <= num_sets; ++i)
		if (adjacency[i])
			pfree(adjacency[i]);
	pfree(adjacency);
	pfree(adjacency_buf);
	pfree(orig_sets);
	for (i = 1; i <= num_sets; ++i)
		bms_free(set_masks[i]);
	pfree(set_masks);

	return result;
}

/*
 * 重排分组集列表的元素，使其具有正确的前缀关系。同时插入
 * GroupingSetData 注释。
 *
 * 输入必须按最小集合优先排列；结果按最大集合优先返回。注意，结果与输入
 * 不共享任何列表子结构，因此调用者稍后修改它是安全的。
 *
 * 如果传入了 sortclause，我们将尽可能遵循其列顺序，以最大限度地减少
 * 添加不必要排序的机会。（我们在这里试图确保
 * GROUPING SETS ((a,b,c),(c)) ORDER BY c,b,a 可以在一趟中实现。）
 */
static List *
reorder_grouping_sets(List *groupingSets, List *sortclause)
{
	ListCell   *lc;
	List	   *previous = NIL;
	List	   *result = NIL;

	foreach(lc, groupingSets)
	{
		List	   *candidate = (List *) lfirst(lc);
		List	   *new_elems = list_difference_int(candidate, previous);
		GroupingSetData *gs = makeNode(GroupingSetData);

		while (list_length(sortclause) > list_length(previous) &&
			   new_elems != NIL)
		{
			SortGroupClause *sc = list_nth(sortclause, list_length(previous));
			int			ref = sc->tleSortGroupRef;

			if (list_member_int(new_elems, ref))
			{
				previous = lappend_int(previous, ref);
				new_elems = list_delete_int(new_elems, ref);
			}
			else
			{
				/* 偏离了 sortclause；放弃它 */
				sortclause = NIL;
				break;
			}
		}

		previous = list_concat(previous, new_elems);

		gs->set = list_copy(previous);
		result = lcons(gs, result);
	}

	list_free(previous);

	return result;
}

/*
 * has_volatile_pathkey
 * 		如果 "keys" 中的任何 PathKey 具有包含易变函数的
 * 		EquivalenceClass，则返回 true。否则返回 false。
 */
static bool
has_volatile_pathkey(List *keys)
{
	ListCell   *lc;

	foreach(lc, keys)
	{
		PathKey    *pathkey = lfirst_node(PathKey, lc);

		if (pathkey->pk_eclass->ec_has_volatile)
			return true;
	}

	return false;
}

/*
 * adjust_group_pathkeys_for_groupagg
 * 		向 root->group_pathkeys 添加路径键，以反映适用于有序聚合函数的
 * 		最优预排序输入集合。
 *
 * 我们将 "最优" 定义为适合最多聚合函数的路径键。我们首先查看第一个
 * ORDER BY / DISTINCT 聚合函数并获取其路径键，然后再搜索需要相同或
 * 更严格变体路径键的其他聚合函数。随后对剩余具有不同路径键的聚合函数
 * 重复该过程，如果发现另一组适合更多聚合函数的路径键，就改选那组路径键。
 *
 * 找到最优路径键后，我们还会将每个可以使用这些路径键的 Aggref 标记为
 * aggpresorted = true。
 *
 * 注意：当聚合函数的 ORDER BY / DISTINCT 子句包含任何易变函数时，
 * 我们绝不使用这些路径键。我们希望确保使用易变函数的排序在每个 Aggref
 * 中独立执行，而不是在查询层级只执行一次。如果允许这样做，那么排序顺序
 * 兼容的 Aggref 在这些路径键被视为最优排序路径键时，都会按相同顺序
 * 转移其行；反之，如果恰好是另一组 Aggref 的路径键被视为更优，那么含
 * 易变函数的 Aggref 就会被留下来各自排序。为了避免这种可能使 Aggref
 * 结果取决于查询中其他 Aggref 的不一致行为，我们始终强制包含易变函数
 * 的 Aggref 执行自己的排序。
 */
static void
adjust_group_pathkeys_for_groupagg(PlannerInfo *root)
{
	List	   *grouppathkeys = root->group_pathkeys;
	List	   *bestpathkeys;
	Bitmapset  *bestaggs;
	Bitmapset  *unprocessed_aggs;
	ListCell   *lc;
	int			i;

	/* 如果存在分组集，不应到达此处 */
	Assert(root->parse->groupingSets == NIL);
	/* 除非存在有序聚合函数，否则不应到达此处 */
	Assert(root->numOrderedAggs > 0);

	/* 如果已禁用，则不执行任何操作 */
	if (!enable_presorted_aggregate)
		return;

	/*
	 * 先遍历所有 AggInfo 一遍，以收集一个包含下方待处理所有 AggInfo 索引的
	 * 位图集。
	 */
	unprocessed_aggs = NULL;
	foreach(lc, root->agginfos)
	{
		AggInfo    *agginfo = lfirst_node(AggInfo, lc);
		Aggref	   *aggref = linitial_node(Aggref, agginfo->aggrefs);

		if (AGGKIND_IS_ORDERED_SET(aggref->aggkind))
			continue;

		/* 除非存在 DISTINCT 或 ORDER BY 子句，否则跳过 */
		if (aggref->aggdistinct == NIL && aggref->aggorder == NIL)
			continue;

		/* 如果存在 FILTER 子句，则需要额外的安全检查 */
		if (aggref->aggfilter != NULL)
		{
			ListCell   *lc2;
			bool		allow_presort = true;

			/*
			 * 当 Aggref 带有 FILTER 子句时，过滤器可能会移除那些无法排序的行
			 * （因为用于排序的表达式在求值期间会产生错误）。这对预排序来说是个问题，
			 * 因为预排序发生在 FILTER 之前；而在不预排序时，Aggregate 节点会 *先*
			 * 应用 FILTER 再排序。为了避免尝试对任何可能报错的值进行排序，此处我们
			 * 旨在跳过参数中含有求值时可能引发 ERROR 的表达式的 Aggref。Var 和
			 * Const 是安全的。可能还有更多应该允许的情况，但需要更深入地思考。
			 * 宁可谨慎行事。
			 */
			foreach(lc2, aggref->args)
			{
				TargetEntry *tle = (TargetEntry *) lfirst(lc2);
				Expr	   *expr = tle->expr;

				while (IsA(expr, RelabelType))
					expr = (Expr *) (castNode(RelabelType, expr))->arg;

				/* 常见情况，Var 和 Const 均可 */
				if (IsA(expr, Var) || IsA(expr, Const))
					continue;

				/* 不支持。不要尝试为此 Aggref 预排序 */
				allow_presort = false;
				break;
			}

			/* 跳过不支持的 Aggref */
			if (!allow_presort)
				continue;
		}

		unprocessed_aggs = bms_add_member(unprocessed_aggs,
										  foreach_current_index(lc));
	}

	/*
	 * 现在处理所有 unprocessed_aggs，以找出适合给定聚合函数集合的最优
	 * 路径键集合。
	 *
	 * 在第一次外层循环中，"bestaggs" 为空。我们会在第一轮循环中使用第一个
	 * AggInfo 的路径键来填充它，然后从具有更严格兼容路径键集合的其他
	 * AggInfo 中采纳更强的路径键。外层循环完成后，我们标记所有具有兼容
	 * 路径键的聚合函数，将它们从 unprocessed_aggs 中移除，然后重复此过程，
	 * 尝试寻找适用于更多聚合函数的另一组路径键。当剩余未处理的聚合函数数量
	 * 不足以找到适用于更多聚合函数的路径键集合时，外层循环就会停止。
	 */
	bestpathkeys = NIL;
	bestaggs = NULL;
	while (bms_num_members(unprocessed_aggs) > bms_num_members(bestaggs))
	{
		Bitmapset  *aggindexes = NULL;
		List	   *currpathkeys = NIL;

		i = -1;
		while ((i = bms_next_member(unprocessed_aggs, i)) >= 0)
		{
			AggInfo    *agginfo = list_nth_node(AggInfo, root->agginfos, i);
			Aggref	   *aggref = linitial_node(Aggref, agginfo->aggrefs);
			List	   *sortlist;
			List	   *pathkeys;

			if (aggref->aggdistinct != NIL)
				sortlist = aggref->aggdistinct;
			else
				sortlist = aggref->aggorder;

			pathkeys = make_pathkeys_for_sortclauses(root, sortlist,
													 aggref->args);

			/*
			 * 忽略在 ORDER BY 或 DISTINCT 子句中包含易变函数的 Aggref。
			 */
			if (has_volatile_pathkey(pathkeys))
			{
				unprocessed_aggs = bms_del_member(unprocessed_aggs, i);
				continue;
			}

			/*
			 * 尚未设置时，获取第一个未处理聚合函数的路径键。
			 */
			if (currpathkeys == NIL)
			{
				currpathkeys = pathkeys;

				/* 如果存在 GROUP BY 路径键，则将其包含在内 */
				if (grouppathkeys != NIL)
					currpathkeys = append_pathkeys(list_copy(grouppathkeys),
												   currpathkeys);

				/* 记录已为此聚合函数找到路径键 */
				aggindexes = bms_add_member(aggindexes, i);
			}
			else
			{
				/* 现在查找更强的匹配路径键集合 */

				/* 如果存在 GROUP BY 路径键，则将其包含在内 */
				if (grouppathkeys != NIL)
					pathkeys = append_pathkeys(list_copy(grouppathkeys),
											   pathkeys);

				/* "pathkeys" 是否与 "currpathkeys" 兼容或更优？ */
				switch (compare_pathkeys(currpathkeys, pathkeys))
				{
					case PATHKEYS_BETTER2:
						/* "pathkeys" 更强，改用它 */
						currpathkeys = pathkeys;
						pg_fallthrough;

					case PATHKEYS_BETTER1:
						/* "pathkeys" 约束较弱 */
						pg_fallthrough;

					case PATHKEYS_EQUAL:
						/* 将此聚合函数标记为已被 "currpathkeys" 覆盖 */
						aggindexes = bms_add_member(aggindexes, i);
						break;

					case PATHKEYS_DIFFERENT:
						break;
				}
			}
		}

		/* 移除刚刚处理过的聚合函数 */
		unprocessed_aggs = bms_del_members(unprocessed_aggs, aggindexes);

		/*
		 * 如果本趟包含的聚合函数多于此前的最优集合，则将它们用作新的最优集合。
		 */
		if (bms_num_members(aggindexes) > bms_num_members(bestaggs))
		{
			bestaggs = aggindexes;
			bestpathkeys = currpathkeys;
		}
	}

	/*
	 * 如果找到了任何有序聚合函数，则更新 root->group_pathkeys 以添加最优的
	 * 聚合路径键集合。注意 bestpathkeys 已经包含原始的 GROUP BY 路径键。
	 */
	if (bestpathkeys != NIL)
		root->group_pathkeys = bestpathkeys;

	/*
	 * 既然我们已经找到了最优聚合函数集合，就可以设置 presorted 标志，向
	 * 执行器表明无需为这些 Aggref 执行排序。我们现在就可以设置此标志，因为
	 * 不可能生成哈希聚合计划：由于存在有序聚合函数，create_grouping_paths
	 * 不会将 GROUP BY 标记为 GROUPING_CAN_USE_HASH。
	 */
	i = -1;
	while ((i = bms_next_member(bestaggs, i)) >= 0)
	{
		AggInfo    *agginfo = list_nth_node(AggInfo, root->agginfos, i);

		foreach(lc, agginfo->aggrefs)
		{
			Aggref	   *aggref = lfirst_node(Aggref, lc);

			aggref->aggpresorted = true;
		}
	}
}

/*
 * 在计划生成期间计算 query_pathkeys 及其他路径键
 */
static void
standard_qp_callback(PlannerInfo *root, void *extra)
{
	Query	   *parse = root->parse;
	standard_qp_extra *qp_extra = (standard_qp_extra *) extra;
	List	   *tlist = root->processed_tlist;
	List	   *activeWindows = qp_extra->activeWindows;

	/*
	 * 计算表示分组/排序和/或有序聚合需求的路径键。
	 */
	if (qp_extra->gset_data)
	{
		/*
		 * 存在分组集时，仅使用第一个 RollupData 的 groupClause。存在分组集时，
		 * 我们不尝试优化分组子句，也无法将聚合排序键与分组合并。
		 */
		List	   *rollups = qp_extra->gset_data->rollups;
		List	   *groupClause = (rollups ? linitial_node(RollupData, rollups)->groupClause : NIL);

		if (grouping_is_sortable(groupClause))
		{
			bool		sortable;

			/*
			 * groupClause 在逻辑上位于分组步骤之下。因此，如果分组步骤存在 RTE
			 * 条目，我们需要在为排序表达式生成 PathKey 之前从中移除其 RT 索引。
			 */
			root->group_pathkeys =
				make_pathkeys_for_sortclauses_extended(root,
													   &groupClause,
													   tlist,
													   false,
													   parse->hasGroupRTE,
													   &sortable,
													   false);
			Assert(sortable);
			root->num_groupby_pathkeys = list_length(root->group_pathkeys);
		}
		else
		{
			root->group_pathkeys = NIL;
			root->num_groupby_pathkeys = 0;
		}
	}
	else if (parse->groupClause || root->numOrderedAggs > 0)
	{
		/*
		 * 对于普通的 GROUP BY 列表，我们可以移除任何由 EquivalenceClass 处理
		 * 证明为冗余的分组项。例如，给定 "WHERE x = y GROUP BY x, y"，可以移除
		 * y。这些情况并不特别常见，但检测成本几乎为零。注意，我们从
		 * processed_groupClause 而非原始 parse->groupClause 中移除冗余项。
		 */
		bool		sortable;

		/*
		 * 将分组子句转换为路径键。如果尚未设置，则设置 EquivalenceClass 的
		 * ec_sortref 字段。
		 */
		root->group_pathkeys =
			make_pathkeys_for_sortclauses_extended(root,
												   &root->processed_groupClause,
												   tlist,
												   true,
												   false,
												   &sortable,
												   true);
		if (!sortable)
		{
			/* 无法排序；也没有必要考虑聚合排序了 */
			root->group_pathkeys = NIL;
			root->num_groupby_pathkeys = 0;
		}
		else
		{
			root->num_groupby_pathkeys = list_length(root->group_pathkeys);
			/* 如果存在有序聚合函数，考虑添加到 group_pathkeys 中 */
			if (root->numOrderedAggs > 0)
				adjust_group_pathkeys_for_groupagg(root);
		}
	}
	else
	{
		root->group_pathkeys = NIL;
		root->num_groupby_pathkeys = 0;
	}

	/* 我们在路径键逻辑中仅考虑第一个（最底层的）窗口 */
	if (activeWindows != NIL)
	{
		WindowClause *wc = linitial_node(WindowClause, activeWindows);

		root->window_pathkeys = make_pathkeys_for_window(root,
														 wc,
														 tlist);
	}
	else
		root->window_pathkeys = NIL;

	/*
	 * 与 GROUP BY 一样，我们可以丢弃任何由 EquivalenceClass 处理证明为冗余
	 * 的 DISTINCT 项。非冗余列表保存在 root->processed_distinctClause 中，
	 * 原始 parse->distinctClause 保持不变。
	 */
	if (parse->distinctClause)
	{
		bool		sortable;

		/* 创建副本，因为路径键处理可能会修改该列表 */
		root->processed_distinctClause = list_copy(parse->distinctClause);
		root->distinct_pathkeys =
			make_pathkeys_for_sortclauses_extended(root,
												   &root->processed_distinctClause,
												   tlist,
												   true,
												   false,
												   &sortable,
												   false);
		if (!sortable)
			root->distinct_pathkeys = NIL;
	}
	else
		root->distinct_pathkeys = NIL;

	root->sort_pathkeys =
		make_pathkeys_for_sortclauses(root,
									  parse->sortClause,
									  tlist);

	/* 设置 setop_pathkeys 可能对并集规划器有用 */
	if (qp_extra->setop != NULL)
	{
		List	   *groupClauses;
		bool		sortable;

		groupClauses = generate_setop_child_grouplist(qp_extra->setop, tlist);

		root->setop_pathkeys =
			make_pathkeys_for_sortclauses_extended(root,
												   &groupClauses,
												   tlist,
												   false,
												   false,
												   &sortable,
												   false);
		if (!sortable)
			root->setop_pathkeys = NIL;
	}
	else
		root->setop_pathkeys = NIL;

	/*
	 * 确定是否希望从 query_planner 获得有序结果。
	 *
	 * 如果存在可排序的 GROUP BY 子句，那么我们希望获得为分组正确排序的结果。
	 * 否则，如果存在需要求值的窗口函数，则尝试为第一个窗口排序。否则，如果
	 * 存在比 ORDER BY 子句更严格的可排序 DISTINCT 子句，则尝试生成足以满足
	 * DISTINCT 要求的有序输出。否则，如果存在 ORDER BY 子句，则希望按
	 * ORDER BY 子句排序。否则，如果我们是正在为集合操作规划的子查询（且该
	 * 集合操作可从预排序结果中受益），并且目标列表可排序，则希望按目标列表
	 * 排序。
	 *
	 * 注意：如果同时存在 ORDER BY 和 GROUP BY，且 ORDER BY 是 GROUP BY
	 * 的超集，虽然很想请求按 ORDER BY 排序 --- 但这可能会导致我们完全无法
	 * 利用某个现有的排序顺序。需要更多思考。DISTINCT 与 ORDER BY 之间的选择
	 * 则容易得多，因为我们知道解析器已确保其中一个是另一个的超集。
	 */
	if (root->group_pathkeys)
		root->query_pathkeys = root->group_pathkeys;
	else if (root->window_pathkeys)
		root->query_pathkeys = root->window_pathkeys;
	else if (list_length(root->distinct_pathkeys) >
			 list_length(root->sort_pathkeys))
		root->query_pathkeys = root->distinct_pathkeys;
	else if (root->sort_pathkeys)
		root->query_pathkeys = root->sort_pathkeys;
	else if (root->setop_pathkeys != NIL)
		root->query_pathkeys = root->setop_pathkeys;
	else
		root->query_pathkeys = NIL;
}

/*
 * 估算分组子句产生的组数（如果不分组则为 1）
 *
 * path_rows：扫描/连接步骤的输出行数
 * gd：包含分组集及其子句列表的分组集数据
 * target_list：包含分组子句引用的目标列表
 *
 * 如果使用分组集，我们还会用每个分组集和每个单独 rollup 列表的估算值
 * 注释 gsets 数据，以便稍后判断它们的某种组合是否可以改为使用哈希。
 */
static double
get_number_of_groups(PlannerInfo *root,
					 double path_rows,
					 grouping_sets_data *gd,
					 List *target_list)
{
	Query	   *parse = root->parse;
	double		dNumGroups;

	if (parse->groupClause)
	{
		List	   *groupExprs;

		if (parse->groupingSets)
		{
			/* 累加每个分组集的估算值 */
			ListCell   *lc;

			Assert(gd);			/* 让 Coverity 满意 */

			dNumGroups = 0;

			foreach(lc, gd->rollups)
			{
				RollupData *rollup = lfirst_node(RollupData, lc);
				ListCell   *lc2;
				ListCell   *lc3;

				groupExprs = get_sortgrouplist_exprs(rollup->groupClause,
													 target_list);

				rollup->numGroups = 0.0;

				forboth(lc2, rollup->gsets, lc3, rollup->gsets_data)
				{
					List	   *gset = (List *) lfirst(lc2);
					GroupingSetData *gs = lfirst_node(GroupingSetData, lc3);
					double		numGroups = estimate_num_groups(root,
																groupExprs,
																path_rows,
																&gset,
																NULL);

					gs->numGroups = numGroups;
					rollup->numGroups += numGroups;
				}

				dNumGroups += rollup->numGroups;
			}

			if (gd->hash_sets_idx)
			{
				ListCell   *lc2;

				gd->dNumHashGroups = 0;

				groupExprs = get_sortgrouplist_exprs(parse->groupClause,
													 target_list);

				forboth(lc, gd->hash_sets_idx, lc2, gd->unsortable_sets)
				{
					List	   *gset = (List *) lfirst(lc);
					GroupingSetData *gs = lfirst_node(GroupingSetData, lc2);
					double		numGroups = estimate_num_groups(root,
																groupExprs,
																path_rows,
																&gset,
																NULL);

					gs->numGroups = numGroups;
					gd->dNumHashGroups += numGroups;
				}

				dNumGroups += gd->dNumHashGroups;
			}
		}
		else
		{
			/* 普通 GROUP BY -- 基于优化后的 groupClause 进行估算 */
			groupExprs = get_sortgrouplist_exprs(root->processed_groupClause,
												 target_list);

			dNumGroups = estimate_num_groups(root, groupExprs, path_rows,
											 NULL, NULL);
		}
	}
	else if (parse->groupingSets)
	{
		/* 空分组集... 每个对应一行结果 */
		dNumGroups = list_length(parse->groupingSets);
	}
	else if (parse->hasAggs || root->hasHavingQual)
	{
		/* 普通聚合，一行结果 */
		dNumGroups = 1;
	}
	else
	{
		/* 未分组 */
		dNumGroups = 1;
	}

	return dNumGroups;
}

/*
 * create_grouping_paths
 *
 * 构建一个新的上层关系，其中包含用于分组和/或聚合的路径。在此过程中，
 * 我们还会为部分分组和/或聚合的路径构建一个上层关系。部分分组和/或聚合
 * 的路径需要一个 FinalizeAggregate 节点来完成聚合。目前，我们构建的
 * 唯一部分分组路径同时也是部分路径；也就是说，它们需要一个 Gather，然后
 * 再接一个 FinalizeAggregate。
 *
 * input_rel：包含源数据路径
 * target：结果路径要计算的 pathtarget
 * gd：包含分组集及其子句列表的分组集数据
 *
 * 注意：input_rel 中的所有路径都预期返回由 make_group_input_target
 * 计算的目标。
 */
static RelOptInfo *
create_grouping_paths(PlannerInfo *root,
					  RelOptInfo *input_rel,
					  PathTarget *target,
					  bool target_parallel_safe,
					  grouping_sets_data *gd)
{
	Query	   *parse = root->parse;
	RelOptInfo *grouped_rel;
	RelOptInfo *partially_grouped_rel;
	AggClauseCosts agg_costs;

	MemSet(&agg_costs, 0, sizeof(AggClauseCosts));
	get_agg_clause_costs(root, AGGSPLIT_SIMPLE, &agg_costs);

	/*
	 * 创建分组关系，用于存放完全聚合的分组和/或聚合路径。
	 */
	grouped_rel = make_grouping_rel(root, input_rel, target,
									target_parallel_safe, parse->havingQual);

	/*
	 * 按需为退化分组或普通分组创建路径。
	 */
	if (is_degenerate_grouping(root))
		create_degenerate_grouping_paths(root, input_rel, grouped_rel);
	else
	{
		int			flags = 0;
		GroupPathExtraData extra;

		/*
		 * 确定是否可以执行基于排序的分组实现。（注意，如果
		 * processed_groupClause 为空，grouping_is_sortable() 平凡为 true，且所有
		 * pathkeys_contained_in() 测试也会成功，因此我们将考虑每一条幸存的输入
		 * 路径。）
		 *
		 * 如果存在分组集，我们可能能够对其中部分而不是全部进行排序；在这种
		 * 情况下，只要必须考虑任何有序输入计划，就需要将 can_sort 设为 true。
		 */
		if ((gd && gd->rollups != NIL)
			|| grouping_is_sortable(root->processed_groupClause))
			flags |= GROUPING_CAN_USE_SORT;

		/*
		 * 确定是否应考虑基于哈希的分组实现。
		 *
		 * 哈希聚合仅在我们正在分组时适用。如果存在分组集，有些分组可能可哈希，
		 * 而另一些则不可哈希；在这种情况下，只要全局没有任何阻止我们进行哈希的
		 * 因素（因此我们应该考虑带哈希的计划），我们就将 can_hash 设为 true。
		 *
		 * 执行器不支持带有 DISTINCT 或 ORDER BY 聚合函数的哈希聚合。（这样做
		 * 意味着要在哈希表中存储 *全部* 输入值，和/或并行运行大量排序，无论
		 * 哪种情况看起来都必定很糟。）我们同样不支持在哈希聚合中使用有序集聚合
		 * 函数，但该情况也已包含在 numOrderedAggs 计数中。
		 *
		 * 注意：检查 grouping_is_hashable() 比其他门控条件代价高得多，因此我们
		 * 希望最后再执行它。
		 */
		if ((parse->groupClause != NIL &&
			 root->numOrderedAggs == 0 &&
			 (gd ? gd->any_hashable : grouping_is_hashable(root->processed_groupClause))))
			flags |= GROUPING_CAN_USE_HASH;

		/*
		 * 确定是否可以进行部分聚合。
		 */
		if (can_partial_agg(root))
			flags |= GROUPING_CAN_PARTIAL_AGG;

		extra.flags = flags;
		extra.target_parallel_safe = target_parallel_safe;
		extra.havingQual = parse->havingQual;
		extra.targetList = parse->targetList;
		extra.partial_costs_set = false;

		/*
		 * 确定在理论上是否可以进行分区感知聚合（partitionwise aggregate）。
		 * 用户可以禁用它，且目前我们不尝试支持分组集。
		 * create_ordinary_grouping_paths() 会检查其他条件，例如 input_rel 是否
		 * 已分区。
		 */
		if (enable_partitionwise_aggregate && !parse->groupingSets)
			extra.patype = PARTITIONWISE_AGGREGATE_FULL;
		else
			extra.patype = PARTITIONWISE_AGGREGATE_NONE;

		create_ordinary_grouping_paths(root, input_rel, grouped_rel,
									   &agg_costs, gd, &extra,
									   &partially_grouped_rel);
	}

	set_cheapest(grouped_rel);
	return grouped_rel;
}

/*
 * make_grouping_rel
 *
 * 创建一个新的分组关系并设置基本属性。
 *
 * input_rel 表示底层的扫描/连接关系。
 * target 是分组关系预期的输出。
 */
static RelOptInfo *
make_grouping_rel(PlannerInfo *root, RelOptInfo *input_rel,
				  PathTarget *target, bool target_parallel_safe,
				  Node *havingQual)
{
	RelOptInfo *grouped_rel;

	if (IS_OTHER_REL(input_rel))
	{
		grouped_rel = fetch_upper_rel(root, UPPERREL_GROUP_AGG,
									  input_rel->relids);
		grouped_rel->reloptkind = RELOPT_OTHER_UPPER_REL;
	}
	else
	{
		/*
		 * 按照惯例，主分组关系的 relids 集合为 NULL。（这可以修改，但可能需要
		 * 在其他地方进行调整。）
		 */
		grouped_rel = fetch_upper_rel(root, UPPERREL_GROUP_AGG, NULL);
	}

	/* 设置目标。 */
	grouped_rel->reltarget = target;

	/*
	 * 如果输入关系不是并行安全的，那么分组关系也不能是并行安全的。否则，
	 * 如果目标列表和 HAVING 过滤条件都是并行安全的，那么它就是并行安全的。
	 */
	if (input_rel->consider_parallel && target_parallel_safe &&
		is_parallel_safe(root, havingQual))
		grouped_rel->consider_parallel = true;

	/* 假定允许相同的路径生成策略 */
	grouped_rel->pgs_mask = input_rel->pgs_mask;

	/*
	 * 如果输入关系属于单个 FDW，那么分组关系也如此。
	 */
	grouped_rel->serverid = input_rel->serverid;
	grouped_rel->userid = input_rel->userid;
	grouped_rel->useridiscurrent = input_rel->useridiscurrent;
	grouped_rel->fdwroutine = input_rel->fdwroutine;

	return grouped_rel;
}

/*
 * is_degenerate_grouping
 *
 * 退化分组是指查询包含 HAVING 过滤条件和/或分组集，但没有聚合函数且没有
 * GROUP BY（这意味着所有分组集都为空）。
 */
static bool
is_degenerate_grouping(PlannerInfo *root)
{
	Query	   *parse = root->parse;

	return (root->hasHavingQual || parse->groupingSets) &&
		!parse->hasAggs && parse->groupClause == NIL;
}

/*
 * create_degenerate_grouping_paths
 *
 * 当分组是退化的（参见 is_degenerate_grouping）时，我们应当根据 HAVING
 * 是否成功为每个分组集输出零行或一行。此外，HAVING 和目标列表中都不能有
 * 任何变量，因此我们实际上根本不需要 FROM 表！我们可以直接丢弃到目前
 * 为止的计划并生成一个 Result 节点。这是一个足够罕见的边界情况，不值得
 * 为了从一开始就避免生成早期路径而扭曲本模块的结构。
 */
static void
create_degenerate_grouping_paths(PlannerInfo *root, RelOptInfo *input_rel,
								 RelOptInfo *grouped_rel)
{
	Query	   *parse = root->parse;
	int			nrows;
	Path	   *path;

	nrows = list_length(parse->groupingSets);
	if (nrows > 1)
	{
		/*
		 * 为了输出多行而编写代码去构造 generate_series 或 values 扫描似乎并不
		 * 划算。直接创建 N 个克隆并将它们追加（append）起来即可。（如果带有
		 * 易变 HAVING 子句，这意味着可能得到 0 到 N 行输出。凭直觉我认为这
		 * 正是期望的行为。）
		 */
		AppendPathInput append = {0};

		while (--nrows >= 0)
		{
			path = (Path *)
				create_group_result_path(root, grouped_rel,
										 grouped_rel->reltarget,
										 (List *) parse->havingQual);
			append.subpaths = lappend(append.subpaths, path);
		}
		path = (Path *)
			create_append_path(root,
							   grouped_rel,
							   append,
							   NIL,
							   NULL,
							   0,
							   false,
							   -1);
	}
	else
	{
		/* 没有分组集，或只有一个，因此输出一行 */
		path = (Path *)
			create_group_result_path(root, grouped_rel,
									 grouped_rel->reltarget,
									 (List *) parse->havingQual);
	}

	add_path(grouped_rel, path);
}

/*
 * create_ordinary_grouping_paths
 *
 * 为普通（即非退化）情况创建分组路径。
 *
 * 我们需要在同一个函数中考虑排序聚合和哈希聚合，因为否则（1）如果两种
 * 方式都行不通，将更难抛出合适的错误消息，并且（2）如果无法排序，就不应
 * 允许哈希表大小的考虑阻止我们使用哈希。
 *
 * *partially_grouped_rel_p 将被设为此函数创建的部分分组关系；如果未创建，
 * 则设为 NULL。
 */
static void
create_ordinary_grouping_paths(PlannerInfo *root, RelOptInfo *input_rel,
							   RelOptInfo *grouped_rel,
							   const AggClauseCosts *agg_costs,
							   grouping_sets_data *gd,
							   GroupPathExtraData *extra,
							   RelOptInfo **partially_grouped_rel_p)
{
	RelOptInfo *partially_grouped_rel = NULL;
	PartitionwiseAggregateType patype = PARTITIONWISE_AGGREGATE_NONE;

	/*
	 * 如果这是最顶层的分组关系，或者父关系正在执行某种形式的分区感知聚合，
	 * 那么我们可能也可以在这一层执行它。但是，如果输入关系未分区，则不可能
	 * 执行分区感知聚合。
	 */
	if (extra->patype != PARTITIONWISE_AGGREGATE_NONE &&
		IS_PARTITIONED_REL(input_rel))
	{
		/*
		 * 如果这是最顶层关系，或者父关系正在执行完全分区感知聚合，那么只要
		 * GROUP BY 子句包含此层的所有分区列，且 GROUP BY 使用的排序规则与分区
		 * 排序规则匹配，我们就可以执行完全分区感知聚合。否则，最多只能执行部分
		 * 分区感知聚合。但如果总体上不支持部分聚合，那么也不能将其用于分区感知
		 * 聚合。
		 *
		 * 这里检查 parse->groupClause 而不是 processed_groupClause，因为即使
		 * 某些分区列被证明是冗余的也没关系。
		 */
		if (extra->patype == PARTITIONWISE_AGGREGATE_FULL &&
			group_by_has_partkey(input_rel, extra->targetList,
								 root->parse->groupClause))
			patype = PARTITIONWISE_AGGREGATE_FULL;
		else if ((extra->flags & GROUPING_CAN_PARTIAL_AGG) != 0)
			patype = PARTITIONWISE_AGGREGATE_PARTIAL;
		else
			patype = PARTITIONWISE_AGGREGATE_NONE;
	}

	/*
	 * 在为 grouped_rel 生成路径之前，我们先生成所有可能的部分分组路径；
	 * 这样后续代码就可以轻松同时考虑并行和非并行的分组方案。
	 */
	if ((extra->flags & GROUPING_CAN_PARTIAL_AGG) != 0)
	{
		bool		force_rel_creation;

		/*
		 * 如果我们要在这一层执行分区感知聚合，则强制创建 partially_grouped_rel，
		 * 以便向其中添加分区感知路径。
		 */
		force_rel_creation = (patype == PARTITIONWISE_AGGREGATE_PARTIAL);

		partially_grouped_rel =
			create_partial_grouping_paths(root,
										  grouped_rel,
										  input_rel,
										  gd,
										  extra,
										  force_rel_creation);
	}

	/* 设置输出参数。 */
	*partially_grouped_rel_p = partially_grouped_rel;

	/* 如果可能，应用分区感知聚合技术。 */
	if (patype != PARTITIONWISE_AGGREGATE_NONE)
		create_partitionwise_grouping_paths(root, input_rel, grouped_rel,
											partially_grouped_rel, agg_costs,
											gd, patype, extra);

	/* 如果只执行部分聚合，则返回。 */
	if (extra->patype == PARTITIONWISE_AGGREGATE_PARTIAL)
	{
		Assert(partially_grouped_rel);

		if (partially_grouped_rel->pathlist)
			set_cheapest(partially_grouped_rel);

		return;
	}

	/* 汇总所有部分分组的部分路径。 */
	if (partially_grouped_rel && partially_grouped_rel->partial_pathlist)
		gather_grouping_paths(root, partially_grouped_rel);

	/* 现在为 partially_grouped_rel 选择最优路径。 */
	if (partially_grouped_rel && partially_grouped_rel->pathlist)
		set_cheapest(partially_grouped_rel);

	/* 构建最终分组路径 */
	add_paths_to_grouping_rel(root, input_rel, grouped_rel,
							  partially_grouped_rel, agg_costs, gd,
							  extra);

	/* 如果未能找到任何实现方案，则给出有帮助的错误提示 */
	if (grouped_rel->pathlist == NIL)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("could not implement GROUP BY"),
				 errdetail("Some of the datatypes only support hashing, while others only support sorting.")));

	/*
	 * 如果存在一个负责查询中所有基关系的 FDW，则允许其考虑添加
	 * ForeignPath。
	 */
	if (grouped_rel->fdwroutine &&
		grouped_rel->fdwroutine->GetForeignUpperPaths)
		grouped_rel->fdwroutine->GetForeignUpperPaths(root, UPPERREL_GROUP_AGG,
													  input_rel, grouped_rel,
													  extra);

	/* 允许扩展可能添加更多路径 */
	if (create_upper_paths_hook)
		(*create_upper_paths_hook) (root, UPPERREL_GROUP_AGG,
									input_rel, grouped_rel,
									extra);
}

/*
 * 对于给定的输入路径，考虑通过哈希和排序的组合来执行分组集的可能方式。
 * 此函数可能被多次调用，因此不得就地修改输入。无返回值，但生成的任何
 * 路径都会添加到 grouped_rel 中。
 */
static void
consider_groupingsets_paths(PlannerInfo *root,
							RelOptInfo *grouped_rel,
							Path *path,
							bool is_sorted,
							bool can_hash,
							grouping_sets_data *gd,
							const AggClauseCosts *agg_costs,
							double dNumGroups)
{
	Query	   *parse = root->parse;
	Size		hash_mem_limit = get_hash_memory_limit();

	/*
	 * 如果没有提供有序输入，则仅考虑完全可以通过哈希完成的计划。
	 *
	 * 如果看起来能装入 hash_mem，就可以对所有内容进行哈希。但如果输入尽管
	 * 未声明为有序、实际上却已排序，我们更倾向于利用这一点以使用更少内存。
	 *
	 * 如果所有分组集都不可排序，则忽略 hash_mem 限制并无论如何都生成一条
	 * 路径，因为否则我们只会失败。
	 */
	if (!is_sorted)
	{
		List	   *new_rollups = NIL;
		RollupData *unhashed_rollup = NULL;
		List	   *sets_data;
		List	   *empty_sets_data = NIL;
		List	   *empty_sets = NIL;
		ListCell   *lc;
		ListCell   *l_start = list_head(gd->rollups);
		AggStrategy strat = AGG_HASHED;
		double		hashsize;
		double		exclude_groups = 0.0;

		Assert(can_hash);

		/*
		 * 如果输入恰好具有有用的顺序（即使 is_sorted 为 false 也可能发生，因为
		 * 那只表示调用者是否已为我们安排了排序），那么通过利用这一点可以节省
		 * 部分哈希表空间。但我们需要小心退化情况：
		 *
		 * 1) 如果存在任何空分组集，且所有非空分组集都不可排序，那么
		 * group_pathkeys 可能为 NIL。在这种情况下，将存在一个仅包含空组的
		 * rollup，并且 pathkeys_contained_in 测试平凡为真；这是可以接受的。
		 *
		 * XXX：上述内容依赖 group_pathkeys 是从第一个 rollup 生成的这一事实。
		 * 如果我们添加了为分组输入考虑多个排序顺序的能力，这一假设可能会失效。
		 *
		 * 2) 如果没有空集合且只有不可排序的集合，那么 rollups 列表将为空（因此
		 * l_start == NULL），且 group_pathkeys 为 NIL；我们必须确保平凡为真的
		 * pathkeys_contained_in 测试不会导致崩溃。
		 */
		if (l_start != NULL &&
			pathkeys_contained_in(root->group_pathkeys, path->pathkeys))
		{
			unhashed_rollup = lfirst_node(RollupData, l_start);
			exclude_groups = unhashed_rollup->numGroups;
			l_start = lnext(gd->rollups, l_start);
		}

		hashsize = estimate_hashagg_tablesize(root,
											  path,
											  agg_costs,
											  dNumGroups - exclude_groups);

		/*
		 * 如果我们只有不可排序的列可用，则 gd->rollups 为空。在这种情况下
		 * 忽略 hash_mem；否则，我们将依赖有序输入的情况来生成可用的混合路径。
		 */
		if (hashsize > hash_mem_limit && gd->rollups)
			return;				/* 不行，放不下 */

		/*
		 * 我们需要将现有的 rollups 列表拆散为单个分组集，并为每个分组集重新
		 * 计算 groupClause。
		 */
		sets_data = list_copy(gd->unsortable_sets);

		for_each_cell(lc, gd->rollups, l_start)
		{
			RollupData *rollup = lfirst_node(RollupData, lc);

			/*
			 * 如果我们发现一个不可哈希且未被上面的 "实际有序" 检查跳过的 rollup，
			 * 我们就无法处理；此时我们需要（具有不同排序顺序的）有序输入，但在这里
			 * 无法获得。因此退出；我们将改从 is_sorted 情况获取有效路径。
			 *
			 * 单纯存在空分组集并不会使 rollup 不可哈希（参见 preprocess_grouping_sets），
			 * 我们在下面对它们进行特殊处理。
			 */
			if (!rollup->hashable)
				return;

			sets_data = list_concat(sets_data, rollup->gsets_data);
		}
		foreach(lc, sets_data)
		{
			GroupingSetData *gs = lfirst_node(GroupingSetData, lc);
			List	   *gset = gs->set;
			RollupData *rollup;

			if (gset == NIL)
			{
				/* 空分组集无法哈希。 */
				empty_sets_data = lappend(empty_sets_data, gs);
				empty_sets = lappend(empty_sets, NIL);
			}
			else
			{
				rollup = makeNode(RollupData);

				rollup->groupClause = preprocess_groupclause(root, gset);
				rollup->gsets_data = list_make1(gs);
				rollup->gsets = remap_to_groupclause_idx(rollup->groupClause,
														 rollup->gsets_data,
														 gd->tleref_to_colnum_map);
				rollup->numGroups = gs->numGroups;
				rollup->hashable = true;
				rollup->is_hashed = true;
				new_rollups = lappend(new_rollups, rollup);
			}
		}

		/*
		 * 如果没有找到任何可哈希的非空项，则退出。我们将从 is_sorted 情况
		 * 生成路径。
		 */
		if (new_rollups == NIL)
			return;

		/*
		 * 如果存在空分组集，它们本应位于第一个 rollup 中。
		 */
		Assert(!unhashed_rollup || !empty_sets);

		if (unhashed_rollup)
		{
			new_rollups = lappend(new_rollups, unhashed_rollup);
			strat = AGG_MIXED;
		}
		else if (empty_sets)
		{
			RollupData *rollup = makeNode(RollupData);

			rollup->groupClause = NIL;
			rollup->gsets_data = empty_sets_data;
			rollup->gsets = empty_sets;
			rollup->numGroups = list_length(empty_sets);
			rollup->hashable = false;
			rollup->is_hashed = false;
			new_rollups = lappend(new_rollups, rollup);
			strat = AGG_MIXED;
		}

		add_path(grouped_rel, (Path *)
				 create_groupingsets_path(root,
										  grouped_rel,
										  path,
										  (List *) parse->havingQual,
										  strat,
										  new_rollups,
										  agg_costs));
		return;
	}

	/*
	 * 如果存在有序输入但没有可对其执行的操作，则退出。
	 */
	if (gd->rollups == NIL)
		return;

	/*
	 * 给定有序输入，我们尝试生成两条路径：一条纯排序，一条排序/哈希混合。
	 * （我们需要同时尝试两者，因为 hashagg 可能被禁用，或者某些列可能
	 * 不可排序。）
	 *
	 * 如果其他地方的某些障碍（例如有序聚合函数）意味着我们根本不应考虑
	 * 哈希，则传入的 can_hash 为 false。
	 */
	if (can_hash && gd->any_hashable)
	{
		List	   *rollups = NIL;
		List	   *hash_sets = list_copy(gd->unsortable_sets);
		double		availspace = hash_mem_limit;
		ListCell   *lc;

		/*
		 * 首先计入我们根本无法排序的分组所需的空间。
		 */
		availspace -= estimate_hashagg_tablesize(root,
												 path,
												 agg_costs,
												 gd->dNumHashGroups);

		if (availspace > 0 && list_length(gd->rollups) > 1)
		{
			double		scale;
			int			num_rollups = list_length(gd->rollups);
			int			k_capacity;
			int		   *k_weights = palloc(num_rollups * sizeof(int));
			Bitmapset  *hash_items = NULL;
			int			i;

			/*
			 * 我们将其视为一个背包问题：背包容量表示 hash_mem，物品重量是实现
			 * 单个 rollup 所需哈希表的估算内存占用，我们本应使用代价节省额作为
			 * 物品价值；然而，目前分配给排序节点的代价不能很好地反映比较代价，
			 * 因此我们将所有物品视为同等价值（每改用哈希处理一个 rollup 就能节省
			 * 一次排序）。
			 *
			 * 为了使用离散背包算法，我们需要将数值缩放到一个合理的较小有界范围。
			 * 我们选择允许 5% 的误差余量；最坏情况下我们不会超过 4096 个 rollup，
			 * 在 5% 误差余量下这将需要略超过 42MB 的工作空间。（任何想要规划如此
			 * 复杂查询的人最好有足够的内存。在更合理的情况下，不超过几十个 rollup，
			 * 内存使用量将微不足道。）
			 *
			 * k_capacity 天然有界，但我们钳位 scale 和 weight 的值（见下文），
			 * 以避免溢出或下溢（或无用地尝试使用小于 1 字节的缩放因子）。
			 */
			scale = Max(availspace / (20.0 * num_rollups), 1.0);
			k_capacity = (int) floor(availspace / scale);

			/*
			 * 我们不考虑第一个 rollup，因为它是匹配输入排序顺序的那个。我们仅向
			 * 被考虑用于哈希的条目分配索引 "i"；下面的第二个循环必须使用相同的
			 * 条件。
			 */
			i = 0;
			for_each_from(lc, gd->rollups, 1)
			{
				RollupData *rollup = lfirst_node(RollupData, lc);

				if (rollup->hashable)
				{
					double		sz = estimate_hashagg_tablesize(root,
																path,
																agg_costs,
																rollup->numGroups);

					/*
					 * 如果 sz 极大，而 hash_mem（以及由此决定的 scale）很小，在此处避免
					 * 整数溢出。
					 */
					k_weights[i] = (int) Min(floor(sz / scale),
											 k_capacity + 1.0);
					++i;
				}
			}

			/*
			 * 应用背包算法；计算在将总大小（近似）保持在容量内的同时，使存储
			 * 价值（此处为节省的排序次数）最大化的物品集合。
			 */
			if (i > 0)
				hash_items = DiscreteKnapsack(k_capacity, i, k_weights, NULL);

			if (!bms_is_empty(hash_items))
			{
				rollups = list_make1(linitial(gd->rollups));

				i = 0;
				for_each_from(lc, gd->rollups, 1)
				{
					RollupData *rollup = lfirst_node(RollupData, lc);

					if (rollup->hashable)
					{
						if (bms_is_member(i, hash_items))
							hash_sets = list_concat(hash_sets,
													rollup->gsets_data);
						else
							rollups = lappend(rollups, rollup);
						++i;
					}
					else
						rollups = lappend(rollups, rollup);
				}
			}
		}

		if (!rollups && hash_sets)
			rollups = list_copy(gd->rollups);

		foreach(lc, hash_sets)
		{
			GroupingSetData *gs = lfirst_node(GroupingSetData, lc);
			RollupData *rollup = makeNode(RollupData);

			Assert(gs->set != NIL);

			rollup->groupClause = preprocess_groupclause(root, gs->set);
			rollup->gsets_data = list_make1(gs);
			rollup->gsets = remap_to_groupclause_idx(rollup->groupClause,
													 rollup->gsets_data,
													 gd->tleref_to_colnum_map);
			rollup->numGroups = gs->numGroups;
			rollup->hashable = true;
			rollup->is_hashed = true;
			rollups = lcons(rollup, rollups);
		}

		if (rollups)
		{
			add_path(grouped_rel, (Path *)
					 create_groupingsets_path(root,
											  grouped_rel,
											  path,
											  (List *) parse->havingQual,
											  AGG_MIXED,
											  rollups,
											  agg_costs));
		}
	}

	/*
	 * 现在尝试简单的有序情况。
	 */
	if (!gd->unsortable_sets)
		add_path(grouped_rel, (Path *)
				 create_groupingsets_path(root,
										  grouped_rel,
										  path,
										  (List *) parse->havingQual,
										  AGG_SORTED,
										  gd->rollups,
										  agg_costs));
}

/*
 * create_window_paths
 *
 * 构建一个新的上层关系，其中包含用于窗口函数求值的路径。
 *
 * input_rel：包含源数据路径
 * input_target：make_window_input_target 的结果
 * output_target：最顶层 WindowAggPath 应返回的内容
 * wflists：find_window_functions 的结果
 * activeWindows：select_active_windows 的结果
 *
 * 注意：input_rel 中的所有路径都预期返回 input_target。
 */
static RelOptInfo *
create_window_paths(PlannerInfo *root,
					RelOptInfo *input_rel,
					PathTarget *input_target,
					PathTarget *output_target,
					bool output_target_parallel_safe,
					WindowFuncLists *wflists,
					List *activeWindows)
{
	RelOptInfo *window_rel;
	ListCell   *lc;

	/* 目前，所有工作都在 (WINDOW, NULL) 上层关系中完成 */
	window_rel = fetch_upper_rel(root, UPPERREL_WINDOW, NULL);

	/*
	 * 如果输入关系不是并行安全的，那么窗口关系也不能是并行安全的。否则，
	 * 我们需要检查目标列表和活动窗口中是否存在并行不安全的结构。
	 */
	if (input_rel->consider_parallel && output_target_parallel_safe &&
		is_parallel_safe(root, (Node *) activeWindows))
		window_rel->consider_parallel = true;

	/*
	 * 如果输入关系属于单个 FDW，那么窗口关系也如此。
	 */
	window_rel->serverid = input_rel->serverid;
	window_rel->userid = input_rel->userid;
	window_rel->useridiscurrent = input_rel->useridiscurrent;
	window_rel->fdwroutine = input_rel->fdwroutine;

	/*
	 * 考虑从现有的总代价最低路径（这很可能需要一次排序）以及任何满足或
	 * 部分满足 root->window_pathkeys 的现有路径开始计算窗口函数。
	 */
	foreach(lc, input_rel->pathlist)
	{
		Path	   *path = (Path *) lfirst(lc);
		int			presorted_keys;

		if (path == input_rel->cheapest_total_path ||
			pathkeys_count_contained_in(root->window_pathkeys, path->pathkeys,
										&presorted_keys) ||
			presorted_keys > 0)
			create_one_window_path(root,
								   window_rel,
								   path,
								   input_target,
								   output_target,
								   wflists,
								   activeWindows);
	}

	/*
	 * 如果存在一个负责查询中所有基关系的 FDW，则允许其考虑添加
	 * ForeignPath。
	 */
	if (window_rel->fdwroutine &&
		window_rel->fdwroutine->GetForeignUpperPaths)
		window_rel->fdwroutine->GetForeignUpperPaths(root, UPPERREL_WINDOW,
													 input_rel, window_rel,
													 NULL);

	/* 允许扩展可能添加更多路径 */
	if (create_upper_paths_hook)
		(*create_upper_paths_hook) (root, UPPERREL_WINDOW,
									input_rel, window_rel, NULL);

	/* 现在选择最优路径 */
	set_cheapest(window_rel);

	return window_rel;
}

/*
 * 在给定路径之上堆叠窗口函数实现步骤，并将结果添加到 window_rel。
 *
 * window_rel：用于存放结果的上层关系
 * path：要使用的输入路径（必须返回 input_target）
 * input_target：make_window_input_target 的结果
 * output_target：最顶层 WindowAggPath 应返回的内容
 * wflists：find_window_functions 的结果
 * activeWindows：select_active_windows 的结果
 */
static void
create_one_window_path(PlannerInfo *root,
					   RelOptInfo *window_rel,
					   Path *path,
					   PathTarget *input_target,
					   PathTarget *output_target,
					   WindowFuncLists *wflists,
					   List *activeWindows)
{
	PathTarget *window_target;
	ListCell   *l;
	List	   *topqual = NIL;

	/*
	 * 由于每个窗口子句都可能需要不同的排序顺序，我们为每个子句堆叠一个
	 * WindowAgg 节点，并根据需要在它们之间插入排序步骤。（我们假设
	 * select_active_windows 为执行这些子句选择了一个好的顺序。）
	 *
	 * input_target 应包含结果所需的所有 Var 和 Agg。（在某些情况下，我们
	 * 无需将所有这些一路传播到顶部，因为它们可能仅作为 WindowFunc 的输入
	 * 需要。不过这可能不值得尝试优化。）它还必须包含所有窗口分区和排序
	 * 表达式，以确保它们只在栈底计算一次（这对易变函数至关重要）。随着我们
	 * 沿栈向上攀升，我们会为每个层级计算的 WindowFunc 添加输出。
	 */
	window_target = input_target;

	foreach(l, activeWindows)
	{
		WindowClause *wc = lfirst_node(WindowClause, l);
		List	   *window_pathkeys;
		List	   *runcondition = NIL;
		int			presorted_keys;
		bool		is_sorted;
		bool		topwindow;
		ListCell   *lc2;

		window_pathkeys = make_pathkeys_for_window(root,
												   wc,
												   root->processed_tlist);

		is_sorted = pathkeys_count_contained_in(window_pathkeys,
												path->pathkeys,
												&presorted_keys);

		/* 必要时排序 */
		if (!is_sorted)
		{
			/*
			 * 没有预排序键或增量排序已禁用，直接执行完整排序。
			 */
			if (presorted_keys == 0 || !enable_incremental_sort)
				path = (Path *) create_sort_path(root, window_rel,
												 path,
												 window_pathkeys,
												 -1.0);
			else
			{
				/*
				 * 由于存在预排序键且增量排序已启用，直接使用增量排序。
				 */
				path = (Path *) create_incremental_sort_path(root,
															 window_rel,
															 path,
															 window_pathkeys,
															 presorted_keys,
															 -1.0);
			}
		}

		if (lnext(activeWindows, l))
		{
			/*
			 * 将当前 WindowFunc 添加到此中间 WindowAggPath 的输出目标中。我们
			 * 必须复制 window_target 以避免改变上一条路径的目标。
			 *
			 * 注意：WindowFunc 不会给目标的求值代价增加任何开销；但我们确实需要
			 * 计入目标列表宽度的增加。
			 */
			int64		tuple_width = window_target->width;

			window_target = copy_pathtarget(window_target);
			foreach(lc2, wflists->windowFuncs[wc->winref])
			{
				WindowFunc *wfunc = lfirst_node(WindowFunc, lc2);

				add_column_to_pathtarget(window_target, (Expr *) wfunc, 0);
				tuple_width += get_typavgwidth(wfunc->wintype, -1);
			}
			window_target->width = clamp_width_est(tuple_width);
		}
		else
		{
			/* 在最顶层的 WindowAgg 中安装目标 pathtarget */
			window_target = output_target;
		}

		/* 将列表中的最后一项标记为顶层窗口 */
		topwindow = foreach_current_index(l) == list_length(activeWindows) - 1;

		/*
		 * 从每个 WindowFunc 中收集 WindowFuncRunCondition 并将其转换为 OpExpr
		 */
		foreach(lc2, wflists->windowFuncs[wc->winref])
		{
			ListCell   *lc3;
			WindowFunc *wfunc = lfirst_node(WindowFunc, lc2);

			foreach(lc3, wfunc->runCondition)
			{
				WindowFuncRunCondition *wfuncrc =
					lfirst_node(WindowFuncRunCondition, lc3);
				Expr	   *opexpr;
				Expr	   *leftop;
				Expr	   *rightop;

				if (wfuncrc->wfunc_left)
				{
					leftop = (Expr *) copyObject(wfunc);
					rightop = copyObject(wfuncrc->arg);
				}
				else
				{
					leftop = copyObject(wfuncrc->arg);
					rightop = (Expr *) copyObject(wfunc);
				}

				opexpr = make_opclause(wfuncrc->opno,
									   BOOLOID,
									   false,
									   leftop,
									   rightop,
									   InvalidOid,
									   wfuncrc->inputcollid);

				runcondition = lappend(runcondition, opexpr);

				if (!topwindow)
					topqual = lappend(topqual, opexpr);
			}
		}

		path = (Path *)
			create_windowagg_path(root, window_rel, path, window_target,
								  wflists->windowFuncs[wc->winref],
								  runcondition, wc,
								  topwindow ? topqual : NIL, topwindow);
	}

	add_path(window_rel, path);
}

/*
 * create_distinct_paths
 *
 * 构建一个新的上层关系，其中包含用于 SELECT DISTINCT 求值的路径。
 *
 * input_rel：包含源数据路径
 * target：结果路径要计算的 pathtarget
 *
 * 注意：输入路径应该已经计算了所需的 pathtarget，因为 Sort/Unique
 * 不会执行任何投影。
 */
static RelOptInfo *
create_distinct_paths(PlannerInfo *root, RelOptInfo *input_rel,
					  PathTarget *target)
{
	RelOptInfo *distinct_rel;

	/* 目前，所有工作都在 (DISTINCT, NULL) 上层关系中完成 */
	distinct_rel = fetch_upper_rel(root, UPPERREL_DISTINCT, NULL);

	/*
	 * 我们在此层级不计算任何内容，因此如果输入关系是并行安全的，那么
	 * distinct_rel 也将是并行安全的。特别地，如果存在 DISTINCT ON (...)
	 * 子句，input_rel 的任何路径都会输出那些表达式，除非这些表达式是并行
	 * 安全的，否则它不会是并行安全的。
	 */
	distinct_rel->consider_parallel = input_rel->consider_parallel;

	/*
	 * 如果输入关系属于单个 FDW，那么 distinct_rel 也如此。
	 */
	distinct_rel->serverid = input_rel->serverid;
	distinct_rel->userid = input_rel->userid;
	distinct_rel->useridiscurrent = input_rel->useridiscurrent;
	distinct_rel->fdwroutine = input_rel->fdwroutine;

	/* 基于 input_rel 的 pathlist 构建去重路径 */
	create_final_distinct_paths(root, input_rel, distinct_rel);

	/* 现在基于 input_rel 的 partial_pathlist 构建去重路径 */
	create_partial_distinct_paths(root, input_rel, distinct_rel, target);

	/* 如果未能创建任何路径，则给出有帮助的错误提示 */
	if (distinct_rel->pathlist == NIL)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("could not implement DISTINCT"),
				 errdetail("Some of the datatypes only support hashing, while others only support sorting.")));

	/*
	 * 如果存在一个负责查询中所有基关系的 FDW，则允许其考虑添加
	 * ForeignPath。
	 */
	if (distinct_rel->fdwroutine &&
		distinct_rel->fdwroutine->GetForeignUpperPaths)
		distinct_rel->fdwroutine->GetForeignUpperPaths(root,
													   UPPERREL_DISTINCT,
													   input_rel,
													   distinct_rel,
													   NULL);

	/* 允许扩展可能添加更多路径 */
	if (create_upper_paths_hook)
		(*create_upper_paths_hook) (root, UPPERREL_DISTINCT, input_rel,
									distinct_rel, NULL);

	/* 现在选择最优路径 */
	set_cheapest(distinct_rel);

	return distinct_rel;
}

/*
 * create_partial_distinct_paths
 *
 * 处理 "input_rel" 的部分路径，并将 unique/aggregate 路径添加到
 * UPPERREL_PARTIAL_DISTINCT 关系中。对于创建的路径，在其顶部添加
 * Gather/GatherMerge 路径，并添加一个最终的 unique/aggregate 路径，
 * 以移除合并来自并行工作进程的行时产生的任何重复项。
 */
static void
create_partial_distinct_paths(PlannerInfo *root, RelOptInfo *input_rel,
							  RelOptInfo *final_distinct_rel,
							  PathTarget *target)
{
	RelOptInfo *partial_distinct_rel;
	Query	   *parse;
	List	   *distinctExprs;
	double		numDistinctRows;
	Path	   *cheapest_partial_path;
	ListCell   *lc;

	/* 当输入关系中没有部分路径时无需执行任何操作 */
	if (!input_rel->consider_parallel || input_rel->partial_pathlist == NIL)
		return;

	parse = root->parse;

	/* 无法执行并行 DISTINCT ON */
	if (parse->hasDistinctOn)
		return;

	partial_distinct_rel = fetch_upper_rel(root, UPPERREL_PARTIAL_DISTINCT,
										   NULL);
	partial_distinct_rel->reltarget = target;
	partial_distinct_rel->consider_parallel = input_rel->consider_parallel;

	/*
	 * 如果 input_rel 属于单个 FDW，那么 partial_distinct_rel 也如此。
	 */
	partial_distinct_rel->serverid = input_rel->serverid;
	partial_distinct_rel->userid = input_rel->userid;
	partial_distinct_rel->useridiscurrent = input_rel->useridiscurrent;
	partial_distinct_rel->fdwroutine = input_rel->fdwroutine;

	cheapest_partial_path = linitial(input_rel->partial_pathlist);

	distinctExprs = get_sortgrouplist_exprs(root->processed_distinctClause,
											parse->targetList);

	/* 估算每个工作进程将返回多少不同的行 */
	numDistinctRows = estimate_num_groups(root, distinctExprs,
										  cheapest_partial_path->rows,
										  NULL, NULL);

	/*
	 * 尝试对最低代价路径进行排序，并对具有预排序键的所有路径进行增量排序，
	 * 然后在它们顶部添加 Unique 路径。我们还将尝试重排所需的路径键，以尽
	 * 可能匹配输入路径的路径键，希望避免可能的重新排序。
	 */
	if (grouping_is_sortable(root->processed_distinctClause))
	{
		foreach(lc, input_rel->partial_pathlist)
		{
			Path	   *input_path = (Path *) lfirst(lc);
			Path	   *sorted_path;
			List	   *useful_pathkeys_list = NIL;

			useful_pathkeys_list =
				get_useful_pathkeys_for_distinct(root,
												 root->distinct_pathkeys,
												 input_path->pathkeys);
			Assert(list_length(useful_pathkeys_list) > 0);

			foreach_node(List, useful_pathkeys, useful_pathkeys_list)
			{
				sorted_path = make_ordered_path(root,
												partial_distinct_rel,
												input_path,
												cheapest_partial_path,
												useful_pathkeys,
												-1.0);

				if (sorted_path == NULL)
					continue;

				/*
				 * 空的 distinct_pathkeys 意味着所有元组在 DISTINCT 子句上的值都相同。
				 * 参见 create_final_distinct_paths()
				 */
				if (root->distinct_pathkeys == NIL)
				{
					Node	   *limitCount;

					limitCount = (Node *) makeConst(INT8OID, -1, InvalidOid,
													sizeof(int64),
													Int64GetDatum(1), false,
													true);

					/*
					 * 在部分路径上应用一个 LimitPath，将来自每个工作进程的元组限制为 1。
					 * create_final_distinct_paths 将需要在 Gather 节点之后再应用一个
					 * LimitPath，以将其限制为单行。如果查询本身已经有一个 LIMIT 子句，
					 * 那么最终计划中可能会出现三个 Limit 节点。虽然可以合并顶部的两个，
					 * 但似乎不值得为此费心。
					 */
					add_partial_path(partial_distinct_rel, (Path *)
									 create_limit_path(root, partial_distinct_rel,
													   sorted_path,
													   NULL,
													   limitCount,
													   LIMIT_OPTION_COUNT,
													   0, 1));
				}
				else
				{
					add_partial_path(partial_distinct_rel, (Path *)
									 create_unique_path(root, partial_distinct_rel,
														sorted_path,
														list_length(root->distinct_pathkeys),
														numDistinctRows));
				}
			}
		}
	}

	/*
	 * 如果已启用且支持哈希，现在尝试哈希聚合路径。由于这里我们不必竭尽
	 * 全力确保至少创建一条路径，因此将 enable_hashagg 视为硬关闭开关，
	 * 而不是像 create_final_distinct_paths 中那样略微柔和的变体。
	 */
	if (enable_hashagg && grouping_is_hashable(root->processed_distinctClause))
	{
		add_partial_path(partial_distinct_rel, (Path *)
						 create_agg_path(root,
										 partial_distinct_rel,
										 cheapest_partial_path,
										 cheapest_partial_path->pathtarget,
										 AGG_HASHED,
										 AGGSPLIT_SIMPLE,
										 root->processed_distinctClause,
										 NIL,
										 NULL,
										 numDistinctRows));
	}

	/*
	 * 如果存在一个负责查询中所有基关系的 FDW，则允许其考虑添加
	 * ForeignPath。
	 */
	if (partial_distinct_rel->fdwroutine &&
		partial_distinct_rel->fdwroutine->GetForeignUpperPaths)
		partial_distinct_rel->fdwroutine->GetForeignUpperPaths(root,
															   UPPERREL_PARTIAL_DISTINCT,
															   input_rel,
															   partial_distinct_rel,
															   NULL);

	/* 允许扩展可能添加更多部分路径 */
	if (create_upper_paths_hook)
		(*create_upper_paths_hook) (root, UPPERREL_PARTIAL_DISTINCT,
									input_rel, partial_distinct_rel, NULL);

	if (partial_distinct_rel->partial_pathlist != NIL)
	{
		generate_useful_gather_paths(root, partial_distinct_rel, true);
		set_cheapest(partial_distinct_rel);

		/*
		 * 最后，创建用于对最终结果去重的路径。此步骤用于移除因合并来自并行
		 * 工作进程的行而产生的任何重复项。
		 */
		create_final_distinct_paths(root, partial_distinct_rel,
									final_distinct_rel);
	}
}

/*
 * create_final_distinct_paths
 * 		基于 "input_rel" 的 pathlist 在 "distinct_rel" 中创建去重路径
 *
 * input_rel：包含源数据路径
 * distinct_rel：用于存储已创建路径的目标关系
 */
static RelOptInfo *
create_final_distinct_paths(PlannerInfo *root, RelOptInfo *input_rel,
							RelOptInfo *distinct_rel)
{
	Query	   *parse = root->parse;
	Path	   *cheapest_input_path = input_rel->cheapest_total_path;
	double		numDistinctRows;
	bool		allow_hash;

	/* 估算将会有多少不同的行 */
	if (parse->groupClause || parse->groupingSets || parse->hasAggs ||
		root->hasHavingQual)
	{
		/*
		 * 如果存在分组或聚合，则使用输入行数作为 DISTINCT 行数的估算值
		 * （即假设输入大部分已经唯一）。
		 */
		numDistinctRows = cheapest_input_path->rows;
	}
	else
	{
		/*
		 * 否则，UNIQUE 过滤器的效果类似于 GROUP BY。
		 */
		List	   *distinctExprs;

		distinctExprs = get_sortgrouplist_exprs(root->processed_distinctClause,
												parse->targetList);
		numDistinctRows = estimate_num_groups(root, distinctExprs,
											  cheapest_input_path->rows,
											  NULL, NULL);
	}

	/*
	 * 如果可能，考虑基于排序的 DISTINCT 实现。
	 */
	if (grouping_is_sortable(root->processed_distinctClause))
	{
		/*
		 * 首先，如果存在任何已充分预排序的路径，只需在其上附加一个 Unique
		 * 节点。我们还考虑对最低代价输入路径进行显式排序，然后执行 Unique。
		 * 如果任何路径具有预排序键，则在顶部添加 Unique 节点之前，我们会先在
		 * 其上创建增量排序。我们还会尝试重排所需的路径键，以尽可能匹配输入
		 * 路径的路径键，希望避免可能的重新排序。
		 *
		 * 当存在 DISTINCT ON 时，我们必须按 DISTINCT 和 ORDER BY 中更严格的
		 * 那个进行排序，否则不会得到预期行为。此外，如果我们确实必须执行显式
		 * 排序，不妨使用更严格的排序顺序，以避免稍后再做第二次排序。（注意，
		 * 解析器已确保一个子句是另一个的前缀。）
		 */
		List	   *needed_pathkeys;
		ListCell   *lc;
		double		limittuples = root->distinct_pathkeys == NIL ? 1.0 : -1.0;

		if (parse->hasDistinctOn &&
			list_length(root->distinct_pathkeys) <
			list_length(root->sort_pathkeys))
			needed_pathkeys = root->sort_pathkeys;
		else
			needed_pathkeys = root->distinct_pathkeys;

		foreach(lc, input_rel->pathlist)
		{
			Path	   *input_path = (Path *) lfirst(lc);
			Path	   *sorted_path;
			List	   *useful_pathkeys_list = NIL;

			useful_pathkeys_list =
				get_useful_pathkeys_for_distinct(root,
												 needed_pathkeys,
												 input_path->pathkeys);
			Assert(list_length(useful_pathkeys_list) > 0);

			foreach_node(List, useful_pathkeys, useful_pathkeys_list)
			{
				sorted_path = make_ordered_path(root,
												distinct_rel,
												input_path,
												cheapest_input_path,
												useful_pathkeys,
												limittuples);

				if (sorted_path == NULL)
					continue;

				/*
				 * 如果所有路径键都被判定为冗余，distinct_pathkeys 可能会变为空。如果
				 * 所有路径键都是冗余的，那么每个 DISTINCT 目标必定只允许单个值，因此
				 * 所有结果元组必定相同（或至少通过等值检查无法区分）。我们可以简单地
				 * 只取第一个元组来对这些元组去重。此处我们所做的只是在 "sorted_path"
				 * 之上添加一条执行 "LIMIT 1" 的路径。在执行 DISTINCT ON 时，我们仍
				 * 可能拥有非 NIL 的 sort_pathkeys 列表，因此仍然只能对按 sort_pathkeys
				 * 正确排序的路径执行此操作。
				 */
				if (root->distinct_pathkeys == NIL)
				{
					Node	   *limitCount;

					limitCount = (Node *) makeConst(INT8OID, -1, InvalidOid,
													sizeof(int64),
													Int64GetDatum(1), false,
													true);

					/*
					 * 如果查询本身已经有一个 LIMIT 子句，那么最终计划中可能会出现重复的
					 * LimitPath。这似乎不值得为此过多担忧。
					 */
					add_path(distinct_rel, (Path *)
							 create_limit_path(root, distinct_rel, sorted_path,
											   NULL, limitCount,
											   LIMIT_OPTION_COUNT, 0, 1));
				}
				else
				{
					add_path(distinct_rel, (Path *)
							 create_unique_path(root, distinct_rel,
												sorted_path,
												list_length(root->distinct_pathkeys),
												numDistinctRows));
				}
			}
		}
	}

	/*
	 * 如果可能，考虑基于哈希的 DISTINCT 实现。
	 *
	 * 如果我们未能生成任何其他类型的路径，就 *必须* 使用哈希，否则直接失败。
	 * 如果我们确实有其他选择，有两件事应阻止选择哈希：如果查询使用了
	 * DISTINCT ON（因为哈希不会真正产生预期行为），或者如果 enable_hashagg
	 * 已关闭。
	 *
	 * 注意：检查 grouping_is_hashable() 比其他门控条件代价高得多，因此我们
	 * 希望最后再执行它。
	 */
	if (distinct_rel->pathlist == NIL)
		allow_hash = true;		/* 我们没有替代方案 */
	else if (parse->hasDistinctOn || !enable_hashagg)
		allow_hash = false;		/* 基于策略决定不使用哈希 */
	else
		allow_hash = true;		/* default */

	if (allow_hash && grouping_is_hashable(root->processed_distinctClause))
	{
		/* 生成哈希聚合路径 --- 无需排序 */
		add_path(distinct_rel, (Path *)
				 create_agg_path(root,
								 distinct_rel,
								 cheapest_input_path,
								 cheapest_input_path->pathtarget,
								 AGG_HASHED,
								 AGGSPLIT_SIMPLE,
								 root->processed_distinctClause,
								 NIL,
								 NULL,
								 numDistinctRows));
	}

	return distinct_rel;
}

/*
 * get_useful_pathkeys_for_distinct
 * 	  通过重排 "needed_pathkeys" 以尽可能匹配给定的 "path_pathkeys"，
 * 	  获取对 distinctClause 有用的路径键排序。
 *
 * 此函数返回一组可能对 DISTINCT 或 DISTINCT ON 子句有用的路径键列表。
 * 为方便起见，它始终包含给定的 "needed_pathkeys"。
 */
static List *
get_useful_pathkeys_for_distinct(PlannerInfo *root, List *needed_pathkeys,
								 List *path_pathkeys)
{
	List	   *useful_pathkeys_list = NIL;
	List	   *useful_pathkeys = NIL;

	/* 始终包含给定的 "needed_pathkeys" */
	useful_pathkeys_list = lappend(useful_pathkeys_list,
								   needed_pathkeys);

	if (!enable_distinct_reordering)
		return useful_pathkeys_list;

	/*
	 * 扫描给定的 "path_pathkeys"，并构建匹配 "needed_pathkeys" 的 PathKey
	 * 节点列表，但仅限于最长匹配前缀。
	 *
	 * 当存在 DISTINCT ON 时，我们必须确保生成的路径键列表匹配初始的
	 * distinctClause 路径键；否则不会得到预期行为。
	 */
	foreach_node(PathKey, pathkey, path_pathkeys)
	{
		/*
		 * PathKey 节点是规范化的，因此可以通过简单的指针比较检查它们是否相等。
		 */
		if (!list_member_ptr(needed_pathkeys, pathkey))
			break;
		if (root->parse->hasDistinctOn &&
			!list_member_ptr(root->distinct_pathkeys, pathkey))
			break;

		useful_pathkeys = lappend(useful_pathkeys, pathkey);
	}

	/* 如果完全没有匹配，重排 needed_pathkeys 就没有意义 */
	if (useful_pathkeys == NIL)
		return useful_pathkeys_list;

	/*
	 * 如果不是完全匹配，在没有增量排序的情况下生成的路径键列表就无用。
	 */
	if (list_length(useful_pathkeys) < list_length(needed_pathkeys) &&
		!enable_incremental_sort)
		return useful_pathkeys_list;

	/* 追加 needed_pathkeys 中剩余的 PathKey 节点 */
	useful_pathkeys = list_concat_unique_ptr(useful_pathkeys,
											 needed_pathkeys);

	/*
	 * 如果生成的路径键列表与 "needed_pathkeys" 相同，直接丢弃它。
	 */
	if (compare_pathkeys(needed_pathkeys,
						 useful_pathkeys) == PATHKEYS_EQUAL)
		return useful_pathkeys_list;

	useful_pathkeys_list = lappend(useful_pathkeys_list,
								   useful_pathkeys);

	return useful_pathkeys_list;
}

/*
 * create_ordered_paths
 *
 * 构建一个新的上层关系，其中包含用于 ORDER BY 求值的路径。
 *
 * 结果中的所有路径都必须满足 ORDER BY 排序顺序。我们需要考虑的唯一新路径
 * 是对总代价最低的现有路径执行显式完全排序和增量排序。
 *
 * input_rel：包含源数据路径
 * target：结果路径必须输出的输出目标列表
 * limit_tuples：估算的输出元组数上限；如果没有 LIMIT 或无法估算则为 -1
 *
 * XXX 这里只查看了 sort_pathkeys。不知是否需要像
 * generate_useful_gather_paths 那样查看其他路径键（分组、...）。
 */
static RelOptInfo *
create_ordered_paths(PlannerInfo *root,
					 RelOptInfo *input_rel,
					 PathTarget *target,
					 bool target_parallel_safe,
					 double limit_tuples)
{
	Path	   *cheapest_input_path = input_rel->cheapest_total_path;
	RelOptInfo *ordered_rel;
	ListCell   *lc;

	/* 目前，所有工作都在 (ORDERED, NULL) 上层关系中完成 */
	ordered_rel = fetch_upper_rel(root, UPPERREL_ORDERED, NULL);

	/*
	 * 如果输入关系不是并行安全的，那么有序关系也不能是并行安全的。否则，
	 * 如果目标列表是并行安全的，那么它就是并行安全的。
	 */
	if (input_rel->consider_parallel && target_parallel_safe)
		ordered_rel->consider_parallel = true;

	/* 假定允许相同的路径生成策略。 */
	ordered_rel->pgs_mask = input_rel->pgs_mask;

	/*
	 * 如果输入关系属于单个 FDW，那么 ordered_rel 也如此。
	 */
	ordered_rel->serverid = input_rel->serverid;
	ordered_rel->userid = input_rel->userid;
	ordered_rel->useridiscurrent = input_rel->useridiscurrent;
	ordered_rel->fdwroutine = input_rel->fdwroutine;

	foreach(lc, input_rel->pathlist)
	{
		Path	   *input_path = (Path *) lfirst(lc);
		Path	   *sorted_path;
		bool		is_sorted;
		int			presorted_keys;

		is_sorted = pathkeys_count_contained_in(root->sort_pathkeys,
												input_path->pathkeys, &presorted_keys);

		if (is_sorted)
			sorted_path = input_path;
		else
		{
			/*
			 * 至少尝试对最低代价路径排序，同时尝试对已部分排序的所有路径执行增量
			 * 排序（当增量排序已禁用时，除非它是最低代价输入路径，否则无需处理
			 * 具有预排序键的路径）。
			 */
			if (input_path != cheapest_input_path &&
				(presorted_keys == 0 || !enable_incremental_sort))
				continue;

			/*
			 * 我们无需同时考虑排序和增量排序。如果没有预排序键就执行排序，如果
			 * 存在预排序键就执行增量排序。
			 */
			if (presorted_keys == 0 || !enable_incremental_sort)
				sorted_path = (Path *) create_sort_path(root,
														ordered_rel,
														input_path,
														root->sort_pathkeys,
														limit_tuples);
			else
				sorted_path = (Path *) create_incremental_sort_path(root,
																	ordered_rel,
																	input_path,
																	root->sort_pathkeys,
																	presorted_keys,
																	limit_tuples);
		}

		/*
		 * 如果结果路径的 pathtarget 与要应用的目标包含不同的表达式，则需要
		 * 一个投影步骤。
		 */
		if (!equal(sorted_path->pathtarget->exprs, target->exprs))
			sorted_path = apply_projection_to_path(root, ordered_rel,
												   sorted_path, target);

		add_path(ordered_rel, sorted_path);
	}

	/*
	 * generate_gather_paths() 应该已经为最优并行路径（如有）生成了一条
	 * 简单的 Gather 路径，并且上面的循环也会考虑对其进行排序。类似地，
	 * generate_gather_paths() 也应该已经生成了保序的 Gather Merge 计划，
	 * 如果它们恰好匹配 sort_pathkeys，就可以无需排序直接使用，上面的循环
	 * 也会处理它们。不过，还有一种可能：先对最低代价的部分路径进行排序，
	 * 或者对根据所需输出顺序已部分排序的任何部分路径进行增量排序，然后再
	 * 使用 Gather Merge，这可能是合理的。
	 */
	if (ordered_rel->consider_parallel && root->sort_pathkeys != NIL &&
		input_rel->partial_pathlist != NIL)
	{
		Path	   *cheapest_partial_path;

		cheapest_partial_path = linitial(input_rel->partial_pathlist);

		foreach(lc, input_rel->partial_pathlist)
		{
			Path	   *input_path = (Path *) lfirst(lc);
			Path	   *sorted_path;
			bool		is_sorted;
			int			presorted_keys;
			double		total_groups;

			is_sorted = pathkeys_count_contained_in(root->sort_pathkeys,
													input_path->pathkeys,
													&presorted_keys);

			if (is_sorted)
				continue;

			/*
			 * 至少尝试对最低代价路径排序，同时尝试对已部分排序的所有路径执行增量
			 * 排序（当增量排序已禁用时，除非它是最低代价部分路径，否则无需处理
			 * 具有预排序键的路径）。
			 */
			if (input_path != cheapest_partial_path &&
				(presorted_keys == 0 || !enable_incremental_sort))
				continue;

			/*
			 * 我们无需同时考虑排序和增量排序。如果没有预排序键就执行排序，如果
			 * 存在预排序键就执行增量排序。
			 */
			if (presorted_keys == 0 || !enable_incremental_sort)
				sorted_path = (Path *) create_sort_path(root,
														ordered_rel,
														input_path,
														root->sort_pathkeys,
														limit_tuples);
			else
				sorted_path = (Path *) create_incremental_sort_path(root,
																	ordered_rel,
																	input_path,
																	root->sort_pathkeys,
																	presorted_keys,
																	limit_tuples);
			total_groups = compute_gather_rows(sorted_path);
			sorted_path = (Path *)
				create_gather_merge_path(root, ordered_rel,
										 sorted_path,
										 sorted_path->pathtarget,
										 root->sort_pathkeys, NULL,
										 &total_groups);

			/*
			 * 如果结果路径的 pathtarget 与要应用的目标包含不同的表达式，则需要
			 * 一个投影步骤。
			 */
			if (!equal(sorted_path->pathtarget->exprs, target->exprs))
				sorted_path = apply_projection_to_path(root, ordered_rel,
													   sorted_path, target);

			add_path(ordered_rel, sorted_path);
		}
	}

	/*
	 * 如果存在一个负责查询中所有基关系的 FDW，则允许其考虑添加
	 * ForeignPath。
	 */
	if (ordered_rel->fdwroutine &&
		ordered_rel->fdwroutine->GetForeignUpperPaths)
		ordered_rel->fdwroutine->GetForeignUpperPaths(root, UPPERREL_ORDERED,
													  input_rel, ordered_rel,
													  NULL);

	/* 允许扩展可能添加更多路径 */
	if (create_upper_paths_hook)
		(*create_upper_paths_hook) (root, UPPERREL_ORDERED,
									input_rel, ordered_rel, NULL);

	/*
	 * 这里无需费心执行 set_cheapest；grouping_planner 不需要我们这样做。
	 */
	Assert(ordered_rel->pathlist != NIL);

	return ordered_rel;
}


/*
 * make_group_input_target
 * 	  为分组节点的初始输入生成合适的 PathTarget。
 *
 * 如果存在分组或聚合，扫描/连接子计划无法输出查询的最终目标列表；
 * 例如，它肯定无法输出任何聚合函数调用。此例程为扫描/连接子计划生成
 * 正确的目标。
 *
 * 从解析器传来的查询目标列表已经包含所有 ORDER BY 和 GROUP BY 表达式
 * 的条目，但不会包含仅在 HAVING 子句中使用的变量的条目；因此我们需要
 * 将这些变量添加到子计划目标列表中。此外，我们将除 GROUP BY 项之外的
 * 所有表达式扁平化为它们的组成变量；其他表达式将由上层计划节点而非
 * 子计划计算。例如，给定如下查询：
 * 		SELECT a+b,SUM(c+d) FROM table GROUP BY a+b;
 * 我们希望向子计划传递以下目标列表：
 * 		a+b,c,d
 * 其中 a+b 目标将由 Sort/Group 步骤使用，其余目标将用于计算最终结果。
 *
 * "final_target" 是查询的最终目标列表（采用 PathTarget 形式）
 *
 * 结果是由 query_planner() 返回的路径要计算的 PathTarget。
 */
static PathTarget *
make_group_input_target(PlannerInfo *root, PathTarget *final_target)
{
	Query	   *parse = root->parse;
	PathTarget *input_target;
	List	   *non_group_cols;
	List	   *non_group_vars;
	int			i;
	ListCell   *lc;

	/*
	 * 我们必须构建一个包含所有分组列，以及查询目标列表和 HAVING 过滤
	 * 条件中提及的其他所有 Var 的目标。
	 */
	input_target = create_empty_pathtarget();
	non_group_cols = NIL;

	i = 0;
	foreach(lc, final_target->exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);
		Index		sgref = get_pathtarget_sortgroupref(final_target, i);

		if (sgref && root->processed_groupClause &&
			get_sortgroupref_clause_noerr(sgref,
										  root->processed_groupClause) != NULL)
		{
			/*
			 * 这是一个分组列，因此将其按原样添加到输入目标中。
			 *
			 * 注意，该目标在逻辑上位于分组步骤之下。因此，在存在分组集时，如果
			 * 目标表达式中包含分组步骤的 RT 索引，我们需要将其移除。
			 */
			if (parse->hasGroupRTE && parse->groupingSets != NIL)
			{
				Assert(root->group_rtindex > 0);
				expr = (Expr *)
					remove_nulling_relids((Node *) expr,
										  bms_make_singleton(root->group_rtindex),
										  NULL);
			}
			add_column_to_pathtarget(input_target, expr, sgref);
		}
		else
		{
			/*
			 * 非分组列，因此先记住该表达式，供稍后调用 pull_var_clause 使用。
			 */
			non_group_cols = lappend(non_group_cols, expr);
		}

		i++;
	}

	/*
	 * 如果存在 HAVING 子句，我们也会需要它使用的 Var。
	 */
	if (parse->havingQual)
		non_group_cols = lappend(non_group_cols, parse->havingQual);

	/*
	 * 提取在非分组列（加上 HAVING）中提及的所有 Var，如果尚未存在则将其
	 * 添加到输入目标中。（直接用作 GROUP BY 项的 Var 应该已存在。）注意
	 * 这包含在 resjunk 项中使用的 Var，因此我们满足了 ORDER BY 和窗口规范
	 * 的需求。在 Aggref 和 WindowFunc 内使用的 Var 也会在此处提取出来。
	 *
	 * 注意，该目标在逻辑上位于分组步骤之下。因此，在存在分组集时，如果
	 * 非分组 Var 中包含分组步骤的 RT 索引，我们需要将其移除。
	 */
	non_group_vars = pull_var_clause((Node *) non_group_cols,
									 PVC_RECURSE_AGGREGATES |
									 PVC_RECURSE_WINDOWFUNCS |
									 PVC_INCLUDE_PLACEHOLDERS);
	if (parse->hasGroupRTE && parse->groupingSets != NIL)
	{
		Assert(root->group_rtindex > 0);
		non_group_vars = (List *)
			remove_nulling_relids((Node *) non_group_vars,
								  bms_make_singleton(root->group_rtindex),
								  NULL);
	}
	add_new_columns_to_pathtarget(input_target, non_group_vars);

	/* 清理无用临时对象 */
	list_free(non_group_vars);
	list_free(non_group_cols);

	/* XXX 这会导致一些冗余的代价计算 ... */
	return set_pathtarget_cost_width(root, input_target);
}

/*
 * make_partial_grouping_target
 * 	  为部分聚合节点（如果没有聚合函数，则为部分分组节点）的输出
 * 	  生成合适的 PathTarget。
 *
 * 部分聚合节点需要输出常规聚合节点将输出的所有相同聚合函数，加上
 * HAVING 中使用的所有聚合函数；不同之处在于这些 Aggref 节点应被标记
 * 为部分聚合。
 *
 * 此外，我们最好输出在聚合目标列表和 HAVING 中的 Aggref 之外使用的
 * 所有 Var 和 PlaceHolderVar。（想必这些是被分组或用于分组表达式的
 * Var。）
 *
 * grouping_target 是由最顶层聚合步骤输出的目标列表。
 * havingQual 表示 HAVING 子句。
 */
static PathTarget *
make_partial_grouping_target(PlannerInfo *root,
							 PathTarget *grouping_target,
							 Node *havingQual)
{
	PathTarget *partial_target;
	List	   *non_group_cols;
	List	   *non_group_exprs;
	int			i;
	ListCell   *lc;

	partial_target = create_empty_pathtarget();
	non_group_cols = NIL;

	i = 0;
	foreach(lc, grouping_target->exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);
		Index		sgref = get_pathtarget_sortgroupref(grouping_target, i);

		if (sgref && root->processed_groupClause &&
			get_sortgroupref_clause_noerr(sgref,
										  root->processed_groupClause) != NULL)
		{
			/*
			 * 这是一个分组列，因此将其按原样添加到 partial_target 中。（这允许
			 * 上层聚合步骤重复分组计算。）
			 */
			add_column_to_pathtarget(partial_target, expr, sgref);
		}
		else
		{
			/*
			 * 非分组列，因此先记住该表达式，供稍后调用 pull_var_clause 使用。
			 */
			non_group_cols = lappend(non_group_cols, expr);
		}

		i++;
	}

	/*
	 * 如果存在 HAVING 子句，我们也会需要它使用的 Var/Aggref。
	 */
	if (havingQual)
		non_group_cols = lappend(non_group_cols, havingQual);

	/*
	 * 提取在非分组列（加上 HAVING）中提及的所有 Var、PlaceHolderVar 和
	 * Aggref，如果尚未存在则将其添加到 partial_target 中。（直接用作
	 * GROUP BY 项的表达式应该已存在。）注意这包含在 resjunk 项中使用的
	 * Var，因此我们满足了 ORDER BY 和窗口规范的需求。
	 */
	non_group_exprs = pull_var_clause((Node *) non_group_cols,
									  PVC_INCLUDE_AGGREGATES |
									  PVC_RECURSE_WINDOWFUNCS |
									  PVC_INCLUDE_PLACEHOLDERS);

	add_new_columns_to_pathtarget(partial_target, non_group_exprs);

	/*
	 * 调整 Aggref 以将其置于部分模式。此时所有 Aggref 都位于目标列表的
	 * 顶层，因此我们只需扫描列表，而无需递归遍历表达式树。
	 */
	foreach(lc, partial_target->exprs)
	{
		Aggref	   *aggref = (Aggref *) lfirst(lc);

		if (IsA(aggref, Aggref))
		{
			Aggref	   *newaggref;

			/*
			 * 我们应该无需复制 Aggref 节点的子结构，只需对该节点本身执行浅复制，
			 * 以避免破坏其他树。
			 */
			newaggref = makeNode(Aggref);
			memcpy(newaggref, aggref, sizeof(Aggref));

			/* 目前，假定需要序列化 */
			mark_partial_aggref(newaggref, AGGSPLIT_INITIAL_SERIAL);

			lfirst(lc) = newaggref;
		}
	}

	/* 清理无用临时对象 */
	list_free(non_group_exprs);
	list_free(non_group_cols);

	/* XXX 这会导致一些冗余的代价计算 ... */
	return set_pathtarget_cost_width(root, partial_target);
}

/*
 * mark_partial_aggref
 * 	  调整 Aggref 以使其表示一个部分聚合步骤。
 *
 * Aggref 节点会被就地修改；调用者必须执行任何必要的复制。
 */
void
mark_partial_aggref(Aggref *agg, AggSplit aggsplit)
{
	/* 此时应当已计算出 aggtranstype */
	Assert(OidIsValid(agg->aggtranstype));
	/* ... 但 aggsplit 应该仍保持解析器留下的原样 */
	Assert(agg->aggsplit == AGGSPLIT_SIMPLE);

	/* 用预期的部分聚合模式标记该 Aggref */
	agg->aggsplit = aggsplit;

	/*
	 * 如有需要，调整结果类型。通常，部分聚合返回聚合函数的状态转移类型；
	 * 但如果该类型为 INTERNAL 且我们正在序列化，则返回 BYTEA。
	 */
	if (DO_AGGSPLIT_SKIPFINAL(aggsplit))
	{
		if (agg->aggtranstype == INTERNALOID && DO_AGGSPLIT_SERIALIZE(aggsplit))
			agg->aggtype = BYTEAOID;
		else
			agg->aggtype = agg->aggtranstype;
	}
}

/*
 * postprocess_setop_tlist
 * 	  修正 plan_set_operations() 返回的目标列表。
 *
 * 我们需要将排序键信息从 orig_tlist 转置到 new_tlist 中。注意：如果
 * 我们支持集合操作结果中的 resjunk 排序键，这就不够了 --- 那时我们
 * 需要投影一个全新的目标列表来计算这些 resjunk 列。目前，如果在
 * orig_tlist 中发现任何 resjunk 列，直接调用 ereport。
 */
static List *
postprocess_setop_tlist(List *new_tlist, List *orig_tlist)
{
	ListCell   *l;
	ListCell   *orig_tlist_item = list_head(orig_tlist);

	foreach(l, new_tlist)
	{
		TargetEntry *new_tle = lfirst_node(TargetEntry, l);
		TargetEntry *orig_tle;

		/* 忽略集合操作结果中的 resjunk 列 */
		if (new_tle->resjunk)
			continue;

		Assert(orig_tlist_item != NULL);
		orig_tle = lfirst_node(TargetEntry, orig_tlist_item);
		orig_tlist_item = lnext(orig_tlist, orig_tlist_item);
		if (orig_tle->resjunk)	/* 不应发生 */
			elog(ERROR, "resjunk output columns are not implemented");
		Assert(new_tle->resno == orig_tle->resno);
		new_tle->ressortgroupref = orig_tle->ressortgroupref;
	}
	if (orig_tlist_item != NULL)
		elog(ERROR, "resjunk output columns are not implemented");
	return new_tlist;
}

/*
 * optimize_window_clauses
 * 		调用每个 WindowFunc 的 prosupport 函数，看看是否能对任意
 * 		WindowClause 进行调整，使执行器能够更优化地执行窗口函数。
 *
 * 目前我们仅允许调整 WindowClause 的 frameOptions。未来可能会允许
 * 在这里做更多事情。
 */
static void
optimize_window_clauses(PlannerInfo *root, WindowFuncLists *wflists)
{
	List	   *windowClause = root->parse->windowClause;
	ListCell   *lc;

	foreach(lc, windowClause)
	{
		WindowClause *wc = lfirst_node(WindowClause, lc);
		ListCell   *lc2;
		int			optimizedFrameOptions = 0;

		Assert(wc->winref <= wflists->maxWinRef);

		/* 跳过所有没有 WindowFunc 的 WindowClause */
		if (wflists->windowFuncs[wc->winref] == NIL)
			continue;

		foreach(lc2, wflists->windowFuncs[wc->winref])
		{
			SupportRequestOptimizeWindowClause req;
			SupportRequestOptimizeWindowClause *res;
			WindowFunc *wfunc = lfirst_node(WindowFunc, lc2);
			Oid			prosupport;

			prosupport = get_func_support(wfunc->winfnoid);

			/* 检查 "wfunc" 是否有支持函数 */
			if (!OidIsValid(prosupport))
				break;			/* 无法优化此 WindowClause */

			req.type = T_SupportRequestOptimizeWindowClause;
			req.window_clause = wc;
			req.window_func = wfunc;
			req.frameOptions = wc->frameOptions;

			/* 调用支持函数 */
			res = (SupportRequestOptimizeWindowClause *)
				DatumGetPointer(OidFunctionCall1(prosupport,
												 PointerGetDatum(&req)));

			/*
			 * 如果支持函数不支持此请求类型，则跳至下一个 WindowClause。
			 */
			if (res == NULL)
				break;

			/*
			 * 保存此 WindowClause 的第一个 WindowFunc 的这些 frameOptions。
			 */
			if (foreach_current_index(lc2) == 0)
				optimizedFrameOptions = res->frameOptions;

			/*
			 * 对于后续的 WindowFunc，如果 frameOptions 不同，则我们无法优化此
			 * WindowClause 的 frameOptions。
			 */
			else if (optimizedFrameOptions != res->frameOptions)
				break;			/* 跳至下一个 WindowClause（如有） */
		}

		/* 如果所有 WindowFunc 都同意没问题，则调整 frameOptions */
		if (lc2 == NULL && wc->frameOptions != optimizedFrameOptions)
		{
			ListCell   *lc3;

			/* 应用新的帧选项 */
			wc->frameOptions = optimizedFrameOptions;

			/*
			 * 现在检查修改 frameOptions 是否导致此 WindowClause 成为其他某个
			 * WindowClause 的重复项。这只可能在存在多个 WindowClause 时发生，
			 * 因此如果只有 1 个就不用费心了。
			 */
			if (list_length(windowClause) == 1)
				continue;

			/*
			 * 执行重复检查，如果找到重复项则复用现有的 WindowClause。
			 */
			foreach(lc3, windowClause)
			{
				WindowClause *existing_wc = lfirst_node(WindowClause, lc3);

				/* 跳过当前正在编辑的 WindowClause */
				if (existing_wc == wc)
					continue;

				/*
				 * 执行与 transformWindowFuncCall 中相同的重复检查。
				 */
				if (equal(wc->partitionClause, existing_wc->partitionClause) &&
					equal(wc->orderClause, existing_wc->orderClause) &&
					wc->frameOptions == existing_wc->frameOptions &&
					equal(wc->startOffset, existing_wc->startOffset) &&
					equal(wc->endOffset, existing_wc->endOffset))
				{
					ListCell   *lc4;

					/*
					 * 现在将 "wc" 中的每个 WindowFunc 移入 "existing_wc"。这需要调整每个
					 * WindowFunc 的 winref，并将 "wc" 中的 WindowFunc 移动到
					 * "existing_wc" 的 WindowFunc 列表中。
					 */
					foreach(lc4, wflists->windowFuncs[wc->winref])
					{
						WindowFunc *wfunc = lfirst_node(WindowFunc, lc4);

						wfunc->winref = existing_wc->winref;
					}

					/* 移动列表项 */
					wflists->windowFuncs[existing_wc->winref] = list_concat(wflists->windowFuncs[existing_wc->winref],
																			wflists->windowFuncs[wc->winref]);
					wflists->windowFuncs[wc->winref] = NIL;

					/*
					 * transformWindowFuncCall() 应当已确保没有其他重复项，因此无需继续
					 * 向后查找。
					 */
					break;
				}
			}
		}
	}
}

/*
 * select_active_windows
 * 		按执行顺序创建一个 "活动" 窗口子句（即被未删除 WindowFunc
 * 		引用的窗口子句）列表。
 */
static List *
select_active_windows(PlannerInfo *root, WindowFuncLists *wflists)
{
	List	   *windowClause = root->parse->windowClause;
	List	   *result = NIL;
	ListCell   *lc;
	int			nActive = 0;
	WindowClauseSortData *actives = palloc_array(WindowClauseSortData,
												 list_length(windowClause));

	/* 首先，构建活动窗口数组 */
	foreach(lc, windowClause)
	{
		WindowClause *wc = lfirst_node(WindowClause, lc);

		/* 只有当 wflists 显示存在相关 WindowFunc 时它才是活动的 */
		Assert(wc->winref <= wflists->maxWinRef);
		if (wflists->windowFuncs[wc->winref] == NIL)
			continue;

		actives[nActive].wc = wc;	/* 原始子句 */

		/*
		 * 对于排序，我们需要分区键列表后接排序键列表。但路径键构建会移除两者
		 * 之间的重复项，所以我们也可以这样做（尽管无法检测到所有重复项，因为
		 * 有些可能来自等价类 --- 这可能意味着我们在此处错失优化机会）。不过，
		 * 我们必须确保保留下来的条目之间的顺序不变。
		 *
		 * partitionClause 和 orderClause 在解析分析阶段已各自去除了自身重复项，
		 * 因此这里我们只关心移除同样出现在 partitionClause 中的 orderClause 条目。
		 */
		actives[nActive].uniqueOrder =
			list_concat_unique(list_copy(wc->partitionClause),
							   wc->orderClause);
		nActive++;
	}

	/*
	 * 按分区/排序子句对活动窗口进行排序（忽略任何窗口帧子句），使需要相同
	 * 排序的窗口在列表中相邻。生成路径时，这将避免插入额外的 Sort 节点。
	 *
	 * 这就是我们实现 SQL 标准中一项特定要求的方式：该标准规定，当两个或
	 * 多个窗口在顺序上等价（即具有匹配的分区子句和排序子句，即使它们的名称
	 * 或窗口帧子句不同）时，所有同等行在所有这些窗口中都必须以相同顺序呈现。
	 * 如果为此类情况允许多个 Sort 节点，那么由于排序不稳定，同等行可能在
	 * 等价窗口中最终呈现不同顺序。（参见 SQL2008 - SQL2016 中
	 * <window clause> 的 General Rule 4。）
	 *
	 * 此外，如果一个窗口的整个子句列表是另一个窗口的前缀，则将排序要求更强
	 * 的窗口放在前面。这样我们就可以先为更强的窗口排序，而不必为较弱的窗口
	 * 再次排序。
	 */
	qsort(actives, nActive, sizeof(WindowClauseSortData), common_prefix_cmp);

	/* 构建原始 WindowClause 节点的有序列表 */
	for (int i = 0; i < nActive; i++)
		result = lappend(result, actives[i].wc);

	pfree(actives);

	return result;
}

/*
 * name_active_windows
 * 	  确保所有活动窗口都具有唯一名称。
 *
 * 解析器应该已检查过用户指定的窗口名称在 Query 内是否唯一。此处我们为
 * EXPLAIN 的方便，给所有未命名的 WindowClause 分配临时生成的名称。
 * （我们不想在解析时这样做，因为这会搞乱视图的反编译。）
 *
 * activeWindows：select_active_windows 的结果
 */
static void
name_active_windows(List *activeWindows)
{
	int			next_n = 1;
	char		newname[16];
	ListCell   *lc;

	foreach(lc, activeWindows)
	{
		WindowClause *wc = lfirst_node(WindowClause, lc);

		/* 如果它已有名称，则无需执行任何操作。 */
		if (wc->name)
			continue;

		/* 选择一个当前不在列表中的名称。 */
		for (;;)
		{
			ListCell   *lc2;

			snprintf(newname, sizeof(newname), "w%d", next_n++);
			foreach(lc2, activeWindows)
			{
				WindowClause *wc2 = lfirst_node(WindowClause, lc2);

				if (wc2->name && strcmp(wc2->name, newname) == 0)
					break;		/* matched */
			}
			if (lc2 == NULL)
				break;			/* 到达末尾仍无匹配 */
		}
		wc->name = pstrdup(newname);
	}
}

/*
 * common_prefix_cmp
 * 	  WindowClauseSortData 的 QSort 比较函数
 *
 * 按所需的排序子句对窗口进行排序。首先比较排序子句本身。其次，如果一个
 * 窗口的子句是另一个窗口子句的前缀，则将排序子句更多的窗口放在前面。
 *
 * 我们刻意首先按最高的 tleSortGroupRef 排序。由于 tleSortGroupRef 首先
 * 分配给查询的 DISTINCT 和 ORDER BY，并且这里我们将最低的
 * tleSortGroupRef 排在最后，如果某个 WindowClause 与查询的 DISTINCT 或
 * ORDER BY 子句共享了 tleSortGroupRef，这会使最后一个 WindowAgg 更有
 * 可能为查询的 DISTINCT 或 ORDER BY 子句提供预排序输入，从而减少查询
 * 所需的总排序次数。
 */
static int
common_prefix_cmp(const void *a, const void *b)
{
	const WindowClauseSortData *wcsa = a;
	const WindowClauseSortData *wcsb = b;
	ListCell   *item_a;
	ListCell   *item_b;

	forboth(item_a, wcsa->uniqueOrder, item_b, wcsb->uniqueOrder)
	{
		SortGroupClause *sca = lfirst_node(SortGroupClause, item_a);
		SortGroupClause *scb = lfirst_node(SortGroupClause, item_b);

		if (sca->tleSortGroupRef > scb->tleSortGroupRef)
			return -1;
		else if (sca->tleSortGroupRef < scb->tleSortGroupRef)
			return 1;
		else if (sca->sortop > scb->sortop)
			return -1;
		else if (sca->sortop < scb->sortop)
			return 1;
		else if (sca->nulls_first && !scb->nulls_first)
			return -1;
		else if (!sca->nulls_first && scb->nulls_first)
			return 1;
		/* 无需比较 eqop，因为它完全由 sortop 决定 */
	}

	if (list_length(wcsa->uniqueOrder) > list_length(wcsb->uniqueOrder))
		return -1;
	else if (list_length(wcsa->uniqueOrder) < list_length(wcsb->uniqueOrder))
		return 1;

	return 0;
}

/*
 * make_window_input_target
 * 	  为 WindowAgg 节点的初始输入生成合适的 PathTarget。
 *
 * 当查询包含窗口函数时，此函数计算由第一个 WindowAgg 正下方的节点
 * 产生的目标。此目标列表必须包含求值窗口函数、计算最终目标列表以及
 * 执行任何所需最终排序步骤所需的全部值。如果需要多个 WindowAgg，每个
 * 中间节点都会把自己的窗口函数结果追加到此基础目标列表上；只有最顶层
 * 的 WindowAgg 计算实际期望的目标列表。
 *
 * 此函数与 make_group_input_target 非常相似，但相似程度还不足以共享
 * 代码。与该函数一样，我们将大多数表达式扁平化为其组成变量。但我们
 * 不想扁平化窗口 PARTITION BY/ORDER BY 子句，因为那可能导致它们被
 * 多次求值，这是很糟糕的（如果包含易变函数，甚至可能导致不一致的结果）。
 * 此外，我们不得扁平化 make_group_input_target 未扁平化的 GROUP BY
 * 子句，因为我们可能不再能访问其中的各个 Var。
 *
 * 与 make_group_input_target 的另一个关键区别是，我们不扁平化 Aggref
 * 表达式，因为它们将在窗口函数下方计算，并在其上方像 Var 一样被引用。
 *
 * "final_target" 是查询的最终目标列表（采用 PathTarget 形式）
 * "activeWindows" 是此前由 select_active_windows 识别出的活动窗口列表。
 *
 * 结果是由紧邻第一个 WindowAgg 节点下方的计划节点计算的 PathTarget。
 */
static PathTarget *
make_window_input_target(PlannerInfo *root,
						 PathTarget *final_target,
						 List *activeWindows)
{
	PathTarget *input_target;
	Bitmapset  *sgrefs;
	List	   *flattenable_cols;
	List	   *flattenable_vars;
	int			i;
	ListCell   *lc;

	Assert(root->parse->hasWindowFuncs);

	/*
	 * 将窗口 PARTITION/ORDER BY 子句的 sortgroupref 编号收集到一个位图集
	 * 中，以便下面方便引用。
	 */
	sgrefs = NULL;
	foreach(lc, activeWindows)
	{
		WindowClause *wc = lfirst_node(WindowClause, lc);
		ListCell   *lc2;

		foreach(lc2, wc->partitionClause)
		{
			SortGroupClause *sortcl = lfirst_node(SortGroupClause, lc2);

			sgrefs = bms_add_member(sgrefs, sortcl->tleSortGroupRef);
		}
		foreach(lc2, wc->orderClause)
		{
			SortGroupClause *sortcl = lfirst_node(SortGroupClause, lc2);

			sgrefs = bms_add_member(sgrefs, sortcl->tleSortGroupRef);
		}
	}

	/* 同时添加 GROUP BY 子句的 sortgroupref 编号 */
	foreach(lc, root->processed_groupClause)
	{
		SortGroupClause *grpcl = lfirst_node(SortGroupClause, lc);

		sgrefs = bms_add_member(sgrefs, grpcl->tleSortGroupRef);
	}

	/*
	 * 构建一个包含所有不可扁平化目标列表项的目标，并将其他项暂存一旁。
	 */
	input_target = create_empty_pathtarget();
	flattenable_cols = NIL;

	i = 0;
	foreach(lc, final_target->exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);
		Index		sgref = get_pathtarget_sortgroupref(final_target, i);

		/*
		 * 不想拆解窗口子句或 GROUP BY 项。（注意，此类项不能包含窗口函数，
		 * 因此可以在 WindowAgg 节点下方计算它们。）
		 */
		if (sgref != 0 && bms_is_member(sgref, sgrefs))
		{
			/*
			 * 不想拆解此值，因此将其按原样添加到输入目标中。
			 */
			add_column_to_pathtarget(input_target, expr, sgref);
		}
		else
		{
			/*
			 * 该列将被扁平化，因此先记住该表达式，供稍后调用 pull_var_clause 使用。
			 */
			flattenable_cols = lappend(flattenable_cols, expr);
		}

		i++;
	}

	/*
	 * 提取在可扁平化列中提及的所有 Var 和 Aggref，如果尚未存在则将其添加到
	 * 输入目标中。（有些可能已存在，因为它们直接用作窗口/分组子句。）
	 *
	 * 注意：这里必须使用 PVC_INCLUDE_AGGREGATES，以便所有 Aggref 都放置在
	 * Agg 节点的目标列表中，而不是留到更高层计算。另一方面，我们应该递归
	 * 进入 WindowFunc，以确保它们的输入表达式可用。
	 */
	flattenable_vars = pull_var_clause((Node *) flattenable_cols,
									   PVC_INCLUDE_AGGREGATES |
									   PVC_RECURSE_WINDOWFUNCS |
									   PVC_INCLUDE_PLACEHOLDERS);
	add_new_columns_to_pathtarget(input_target, flattenable_vars);

	/* 清理无用临时对象 */
	list_free(flattenable_vars);
	list_free(flattenable_cols);

	/* XXX 这会导致一些冗余的代价计算 ... */
	return set_pathtarget_cost_width(root, input_target);
}

/*
 * make_pathkeys_for_window
 * 		创建一个描述给定 WindowClause 所需输入排序顺序的路径键列表。
 *
 * 会修改 wc 的 partitionClause，以移除被路径键逻辑判定为冗余的所有子句。
 *
 * 所需顺序首先是 PARTITION 键，然后是 ORDER 键。未来我们或许会尝试使用
 * 哈希实现窗口操作，届时排序要求可以放宽，但目前我们始终进行排序。
 */
static List *
make_pathkeys_for_window(PlannerInfo *root, WindowClause *wc,
						 List *tlist)
{
	List	   *window_pathkeys = NIL;

	/* 如果无法排序则抛出错误 */
	if (!grouping_is_sortable(wc->partitionClause))
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("could not implement window PARTITION BY"),
				 errdetail("Window partitioning columns must be of sortable datatypes.")));
	if (!grouping_is_sortable(wc->orderClause))
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("could not implement window ORDER BY"),
				 errdetail("Window ordering columns must be of sortable datatypes.")));

	/*
	 * 首先获取 PARTITION BY 子句的路径键。我们可以安全地从
	 * wc->partitionClause 中移除对应冗余路径键的所有子句。
	 */
	if (wc->partitionClause != NIL)
	{
		bool		sortable;

		window_pathkeys = make_pathkeys_for_sortclauses_extended(root,
																 &wc->partitionClause,
																 tlist,
																 true,
																 false,
																 &sortable,
																 false);

		Assert(sortable);
	}

	/*
	 * 原则上，我们也可以考虑移除冗余的 ORDER BY 项，因为这样做不会改变
	 * 执行器所做同等行检查的结果。然而，对于 RANGE OFFSET 情况，我们 *不得*
	 * 移除排序列，因为执行器需要它来进行 in_range 测试，即使已知它等于某个
	 * 分区列。
	 */
	if (wc->orderClause != NIL)
	{
		List	   *orderby_pathkeys;

		orderby_pathkeys = make_pathkeys_for_sortclauses(root,
														 wc->orderClause,
														 tlist);

		/* 好了，构建组合后的路径键 */
		if (window_pathkeys != NIL)
			window_pathkeys = append_pathkeys(window_pathkeys, orderby_pathkeys);
		else
			window_pathkeys = orderby_pathkeys;
	}

	return window_pathkeys;
}

/*
 * make_sort_input_target
 * 	  为 Sort 步骤的初始输入生成合适的 PathTarget。
 *
 * 如果查询包含 ORDER BY，此函数选择由紧邻 Sort（以及 DISTINCT，如有，
 * 因为 Unique 无法投影）步骤下方的节点计算的目标。这可能与查询的最终
 * 输出目标相同，也可能不同。
 *
 * 使排序输入目标列表与最终目标列表相同的主要理由是避免独立的投影节点
 * （因为 Sort 无法投影，如果两者不同就需要它）。然而，将目标列表求值
 * 推迟到 Sort 之后也有好处：它能为目标列表中的所有易变函数确保一致的
 * 求值顺序，而且如果同时存在 LIMIT，我们可以在完全不计算后续行目标列表
 * 函数的情况下结束查询，这对易变函数和昂贵函数都有利。
 *
 * 我们当前的策略是无条件将易变表达式推迟到排序之后（假定这可行，即它们
 * 位于普通目标列表列中，而非 ORDER BY/GROUP BY/DISTINCT 列中）。我们也
 * 倾向于推迟返回集合的表达式，因为提前运行它们会使排序数据集膨胀，而且
 * 如果排序不稳定，还可能导致意外的输出顺序。不过对此有一个约束：目标
 * 列表中的所有 SRF 都应当在同一个计划步骤中求值，以便它们可以在
 * nodeProjectSet 中同步运行。因此，如果排序列中存在任何 SRF，我们就
 * 不得推迟任何 SRF。（注意，原则上该策略或许也应应用于分组/窗口输入
 * 目标列表，但历史上我们未曾这样做。）最后，如果存在 LIMIT，或者
 * root->tuple_fraction 表明可能只对查询进行部分求值（如果两者都不成立，
 * 我们无论如何预计都要对每一行求值这些表达式），或者存在任何易变或返回
 * 集合的表达式（因为一旦已经放了一个投影节点，再多推迟一些东西不会增加
 * 代价），则会推迟昂贵表达式。
 *
 * 这里可能考虑的另一个问题是，求值目标列表表达式可能产生比输入 Var
 * 更宽或更窄的数据，从而改变必须经过 Sort 的数据量。然而，对于任何比
 * Var 复杂的表达式，我们通常对其输出宽度知之甚少，因此目前基于此进行
 * 优化似乎风险太大。
 *
 * 注意，如果我们确实生成了修改后的排序输入目标，而查询最终没有使用显式
 * Sort，也不会造成特别大的危害：我们最初会将修改后的目标用于前面的路径
 * 节点，但随后会通过 apply_projection_to_path 将它们改回最终目标。
 * 此外，在这种情况下，关于易变函数求值顺序的保证仍然成立，因为行已经
 * 排好序了。
 *
 * 此函数与 make_group_input_target 和 make_window_input_target 有一些
 * 共同点，但具体处理规则有所不同。我们从不扁平化/推迟任何分组或排序列；
 * 排序前就需要它们。如果确实扁平化了某个特定表达式，我们保留其中的
 * Aggref 和 WindowFunc 节点不变，因为它们已经在更早阶段计算完成。
 *
 * "final_target" 是查询的最终目标列表（采用 PathTarget 形式）
 * "have_postponed_srfs" 是一个输出参数，见下文
 *
 * 结果是由紧邻 Sort 步骤（以及 Distinct 步骤，如有）下方的计划节点计算
 * 的 PathTarget。如果我们认为投影步骤不会有帮助，它将恰好是 final_target。
 *
 * 此外，如果我们选择将任何返回集合的函数推迟到 Sort 之后，
 * *have_postponed_srfs 会被设为 true。
 */
static PathTarget *
make_sort_input_target(PlannerInfo *root,
					   PathTarget *final_target,
					   bool *have_postponed_srfs)
{
	Query	   *parse = root->parse;
	PathTarget *input_target;
	int			ncols;
	bool	   *col_is_srf;
	bool	   *postpone_col;
	bool		have_srf;
	bool		have_volatile;
	bool		have_expensive;
	bool		have_srf_sortcols;
	bool		postpone_srfs;
	List	   *postponable_cols;
	List	   *postponable_vars;
	int			i;
	ListCell   *lc;

	/* 除非查询包含 ORDER BY，否则不应到达此处 */
	Assert(parse->sortClause);

	*have_postponed_srfs = false;	/* 默认结果 */

	/* 检查目标列表并收集每列信息 */
	ncols = list_length(final_target->exprs);
	col_is_srf = (bool *) palloc0(ncols * sizeof(bool));
	postpone_col = (bool *) palloc0(ncols * sizeof(bool));
	have_srf = have_volatile = have_expensive = have_srf_sortcols = false;

	i = 0;
	foreach(lc, final_target->exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);

		/*
		 * 如果该列有 sortgroupref，则假定它必须在排序前求值。通常此类列是
		 * ORDER BY、GROUP BY 等目标。一个例外是已被
		 * remove_useless_groupby_columns() 从 GROUP BY 中移除的列... 但那些
		 * 反正也只会是 Var。似乎没有任何情况值得费力再次检查。
		 */
		if (get_pathtarget_sortgroupref(final_target, i) == 0)
		{
			/*
			 * 检查 SRF 或易变函数。先检查 SRF 情况，因为我们必须知道是否存在被
			 * 推迟的 SRF。
			 */
			if (parse->hasTargetSRFs &&
				expression_returns_set((Node *) expr))
			{
				/* 我们将在下文决定这些是否可以推迟 */
				col_is_srf[i] = true;
				have_srf = true;
			}
			else if (contain_volatile_functions((Node *) expr))
			{
				/* 无条件推迟 */
				postpone_col[i] = true;
				have_volatile = true;
			}
			else
			{
				/*
				 * 否则检查代价。XXX 在 set_pathtarget_cost_width() 刚做完之后又要
				 * 做这件事很令人恼火。是否重构以共享工作？
				 */
				QualCost	cost;

				cost_qual_eval_node(&cost, (Node *) expr, root);

				/*
				 * 我们任意地将 "昂贵" 定义为 "超过 10 倍 cpu_operator_cost"。注意
				 * 这将涵盖所有使用默认代价的 PL 函数。
				 */
				if (cost.per_tuple > 10 * cpu_operator_cost)
				{
					postpone_col[i] = true;
					have_expensive = true;
				}
			}
		}
		else
		{
			/* 对于 sortgroupref 列，仅检查是否有任何列包含 SRF */
			if (!have_srf_sortcols &&
				parse->hasTargetSRFs &&
				expression_returns_set((Node *) expr))
				have_srf_sortcols = true;
		}

		i++;
	}

	/*
	 * 如果存在 SRF 且它们都不在 sortgroupref 列中，我们就可以推迟 SRF。
	 */
	postpone_srfs = (have_srf && !have_srf_sortcols);

	/*
	 * 如果不需要排序后投影，直接返回 final_target。
	 */
	if (!(postpone_srfs || have_volatile ||
		  (have_expensive &&
		   (parse->limitCount || root->tuple_fraction > 0))))
		return final_target;

	/*
	 * 报告排序后投影是否将包含返回集合的函数。这很重要，因为它会影响 Sort
	 * 是否可以依赖查询的 LIMIT（如有）来限制需要返回的行数。
	 */
	*have_postponed_srfs = postpone_srfs;

	/*
	 * 构建排序输入目标：采纳所有不可推迟的列，然后添加在可推迟列中发现的
	 * Var、PlaceHolderVar、Aggref 和 WindowFunc。
	 */
	input_target = create_empty_pathtarget();
	postponable_cols = NIL;

	i = 0;
	foreach(lc, final_target->exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);

		if (postpone_col[i] || (postpone_srfs && col_is_srf[i]))
			postponable_cols = lappend(postponable_cols, expr);
		else
			add_column_to_pathtarget(input_target, expr,
									 get_pathtarget_sortgroupref(final_target, i));

		i++;
	}

	/*
	 * 提取在可推迟列中提及的所有 Var、Aggref 和 WindowFunc，如果尚未存在
	 * 则将其添加到排序输入目标中。（有些可能已存在。）此处我们不得拆解
	 * Aggref 或 WindowFunc，因为投影节点将无法重新计算它们。
	 */
	postponable_vars = pull_var_clause((Node *) postponable_cols,
									   PVC_INCLUDE_AGGREGATES |
									   PVC_INCLUDE_WINDOWFUNCS |
									   PVC_INCLUDE_PLACEHOLDERS);
	add_new_columns_to_pathtarget(input_target, postponable_vars);

	/* 清理无用临时对象 */
	list_free(postponable_vars);
	list_free(postponable_cols);

	/* XXX 这代表了更多冗余的代价计算 ... */
	return set_pathtarget_cost_width(root, input_target);
}

/*
 * get_cheapest_fractional_path
 * 	  查找用于检索给定关系预期返回元组中指定比例的最低代价路径。
 *
 * 不考虑参数化路径。如果调用者需要用于上层关系的路径，它不可能包含参数化
 * 路径。如果调用者需要追加子路径，它可能会受到所有子路径类似参数化处理
 * 的限制。
 *
 * 我们对 tuple_fraction 的解释与 grouping_planner 相同。
 *
 * 我们假定已对给定关系运行了 set_cheapest()。
 */
Path *
get_cheapest_fractional_path(RelOptInfo *rel, double tuple_fraction)
{
	Path	   *best_path = rel->cheapest_total_path;
	ListCell   *l;

	/* 如果将检索所有元组，直接返回总代价最低的路径 */
	if (tuple_fraction <= 0.0)
		return best_path;

	/* 将元组的绝对数量转换为比例；无需钳位到 0..1 */
	if (tuple_fraction >= 1.0 && best_path->rows > 0)
		tuple_fraction /= best_path->rows;

	foreach(l, rel->pathlist)
	{
		Path	   *path = (Path *) lfirst(l);

		if (path->param_info)
			continue;

		if (path == rel->cheapest_total_path ||
			compare_fractional_path_costs(best_path, path, tuple_fraction) <= 0)
			continue;

		best_path = path;
	}

	return best_path;
}

/*
 * adjust_paths_for_srfs
 * 		修正给定上层关系的路径以正确处理 tSRF。
 *
 * 执行器只能处理出现在 ProjectSet 计划节点目标列表顶层的返回集合的
 * 函数。如果存在任何不在顶层的 SRF，我们需要将求值拆分为多个计划层级，
 * 使得每个层级都满足这一约束。此函数修改上层关系中（可能）在其输出目标
 * 列表里计算任何 SRF 的每条路径，以插入适当的投影步骤。
 *
 * 给定的 targets 和 targets_contain_srfs 列表来自
 * split_pathtarget_at_srfs()。我们假定现有路径输出 targets 中的第一个
 * 目标。
 */
static void
adjust_paths_for_srfs(PlannerInfo *root, RelOptInfo *rel,
					  List *targets, List *targets_contain_srfs)
{
	ListCell   *lc;

	Assert(list_length(targets) == list_length(targets_contain_srfs));
	Assert(!linitial_int(targets_contain_srfs));

	/* 如果此计划层级未出现 SRF，则无需执行任何操作 */
	if (list_length(targets) == 1)
		return;

	/*
	 * 在关系的每条路径之上堆叠 SRF 求值节点。
	 *
	 * 原则上我们应该在此处重新运行 set_cheapest() 以确定最低代价路径，但
	 * 给所有路径加上相同的目标列表求值代价不太可能改变结果，因此我们不费心
	 * 那样做。只需假定启动代价最低和总代价最低的路径保持不变即可。（应该
	 * 不再存在参数化路径了，因此无需担心更新 cheapest_parameterized_paths。）
	 */
	foreach(lc, rel->pathlist)
	{
		Path	   *subpath = (Path *) lfirst(lc);
		Path	   *newpath = subpath;
		ListCell   *lc1,
				   *lc2;

		Assert(subpath->param_info == NULL);
		forboth(lc1, targets, lc2, targets_contain_srfs)
		{
			PathTarget *thistarget = lfirst_node(PathTarget, lc1);
			bool		contains_srfs = (bool) lfirst_int(lc2);

			/* 如果此层级不包含 SRF，则执行常规投影 */
			if (contains_srfs)
				newpath = (Path *) create_set_projection_path(root,
															  rel,
															  newpath,
															  thistarget);
			else
				newpath = (Path *) apply_projection_to_path(root,
															rel,
															newpath,
															thistarget);
		}
		lfirst(lc) = newpath;
		if (subpath == rel->cheapest_startup_path)
			rel->cheapest_startup_path = newpath;
		if (subpath == rel->cheapest_total_path)
			rel->cheapest_total_path = newpath;
	}

	/* 同样适用于部分路径（如有） */
	foreach(lc, rel->partial_pathlist)
	{
		Path	   *subpath = (Path *) lfirst(lc);
		Path	   *newpath = subpath;
		ListCell   *lc1,
				   *lc2;

		Assert(subpath->param_info == NULL);
		forboth(lc1, targets, lc2, targets_contain_srfs)
		{
			PathTarget *thistarget = lfirst_node(PathTarget, lc1);
			bool		contains_srfs = (bool) lfirst_int(lc2);

			/* 如果此层级不包含 SRF，则执行常规投影 */
			if (contains_srfs)
				newpath = (Path *) create_set_projection_path(root,
															  rel,
															  newpath,
															  thistarget);
			else
			{
				/* 避免使用 apply_projection_to_path，以防存在多个引用 */
				newpath = (Path *) create_projection_path(root,
														  rel,
														  newpath,
														  thistarget);
			}
		}
		lfirst(lc) = newpath;
	}
}

/*
 * expression_planner
 * 		对独立表达式执行规划器转换。
 *
 * 各种实用命令需要对并非可规划查询一部分的表达式求值。它们可以使用
 * 执行器的常规表达式执行机制来完成，但首先必须将表达式送入此处，以将
 * 其从解析器输出转换为可执行形式。
 *
 * 目前，我们在独立表达式中不允许子链接，因此这里不涉及真正的 "规划"。
 * （不过这种情况未必永远如此。）我们必须做的是运行
 * eval_const_expressions，以确保任何函数调用都转换为位置表示法，并插入
 * 函数默认参数。当表达式会被多次求值时，常量子表达式被简化是一个很有用
 * 的副作用。此外，我们必须修复操作符函数 ID。
 *
 * 此函数不返回关于表达式依赖项的任何信息。因此调用者应仅在当前查询期间
 * 使用结果。希望将结果缓存更长时间的调用者应使用
 * expression_planner_with_deps（可能通过 plancache）。
 *
 * 注意：此函数不得对传入的表达式树做出破坏性修改。（对其应用
 * fix_opfuncids 实际上也可以，但由于我们先执行基于
 * expression_tree_mutator 的遍历，返回的将是一棵新节点树。）结果在当前
 * 内存上下文中构造；请注意这也会在那里泄漏大量附加数据。
 */
Expr *
expression_planner(Expr *expr)
{
	Node	   *result;

	/*
	 * 转换命名参数函数调用、插入默认参数并简化常量子表达式
	 */
	result = eval_const_expressions(NULL, (Node *) expr);

	/* 如果缺少 opfuncid 值则填入 */
	fix_opfuncids(result);

	return (Expr *) result;
}

/*
 * expression_planner_with_deps
 * 		对独立表达式执行规划器转换，并随结果一起返回表达式依赖信息。
 *
 * 这与 expression_planner() 相同，区别在于它还返回有关表达式可能依赖项
 * 的信息，即其定义会影响结果的对象标识。与 PlannedStmt 中一样，这些
 * 信息表示为关系 OID 列表和 PlanInvalItem 列表。
 */
Expr *
expression_planner_with_deps(Expr *expr,
							 List **relationOids,
							 List **invalItems)
{
	Node	   *result;
	PlannerGlobal glob;
	PlannerInfo root;

	/* 构造虚拟规划器状态，以便使用 setrefs 机制 */
	MemSet(&glob, 0, sizeof(glob));
	glob.type = T_PlannerGlobal;
	glob.relationOids = NIL;
	glob.invalItems = NIL;

	MemSet(&root, 0, sizeof(root));
	root.type = T_PlannerInfo;
	root.glob = &glob;

	/*
	 * 转换命名参数函数调用、插入默认参数并简化常量子表达式。同时收集内联
	 * 函数和被消除域的标识。
	 */
	result = eval_const_expressions(&root, (Node *) expr);

	/* 如果缺少 opfuncid 值则填入 */
	fix_opfuncids(result);

	/*
	 * 现在遍历完成后的表达式，查找应记录为表达式依赖项的任何其他内容。
	 */
	(void) extract_query_dependencies_walker(result, &root);

	*relationOids = glob.relationOids;
	*invalItems = glob.invalItems;

	return (Expr *) result;
}


/*
 * plan_cluster_use_sort
 * 		使用规划器决定 CLUSTER 应如何实现排序
 *
 * tableOid 是要按其索引 indexOid（已知为 btree 索引）聚簇的表的 OID。
 * 决定执行 CLUSTER 时是使用索引扫描还是顺序扫描加排序代价更低。
 * 返回 true 表示使用排序，false 表示使用索引扫描。
 *
 * 注意：调用者最好已经持有该表的某种锁。
 */
bool
plan_cluster_use_sort(Oid tableOid, Oid indexOid)
{
	PlannerInfo *root;
	Query	   *query;
	PlannerGlobal *glob;
	RangeTblEntry *rte;
	RelOptInfo *rel;
	IndexOptInfo *indexInfo;
	QualCost	indexExprCost;
	Cost		comparisonCost;
	Path	   *seqScanPath;
	Path		seqScanAndSortPath;
	IndexPath  *indexScanPath;
	ListCell   *lc;

	/* 如果索引扫描已禁用，我们可以短路跳过代价比较 */
	if (!enable_indexscan)
		return true;			/* 使用排序 */

	/* 设置大部分为虚拟的规划器状态 */
	query = makeNode(Query);
	query->commandType = CMD_SELECT;

	glob = makeNode(PlannerGlobal);

	root = makeNode(PlannerInfo);
	root->parse = query;
	root->glob = glob;
	root->query_level = 1;
	root->planner_cxt = CurrentMemoryContext;
	root->wt_param_id = -1;
	root->join_domains = list_make1(makeNode(JoinDomain));

	/* 为该关系构建最小 RTE */
	rte = makeNode(RangeTblEntry);
	rte->rtekind = RTE_RELATION;
	rte->relid = tableOid;
	rte->relkind = RELKIND_RELATION;	/* 不要过于挑剔。 */
	rte->rellockmode = AccessShareLock;
	rte->lateral = false;
	rte->inh = false;
	rte->inFromCl = true;
	query->rtable = list_make1(rte);
	addRTEPermissionInfo(&query->rteperminfos, rte);

	/* 设置 RTE/RelOptInfo 数组 */
	setup_simple_rel_arrays(root);

	/* 构建 RelOptInfo */
	rel = build_simple_rel(root, 1, NULL);

	/* 查找目标索引的 IndexOptInfo */
	indexInfo = NULL;
	foreach(lc, rel->indexlist)
	{
		indexInfo = lfirst_node(IndexOptInfo, lc);
		if (indexInfo->indexoid == indexOid)
			break;
	}

	/*
	 * get_relation_info 可能没有为所需索引生成 IndexOptInfo；如果该索引尚未
	 * 达到其 indcheckxmin 可用性视界，或者它是系统索引而我们正在忽略系统
	 * 索引，就可能出现这种情况。在这种情况下，我们应该告知 CLUSTER 不要信任
	 * 索引内容，而是使用顺序扫描加排序。
	 */
	if (lc == NULL)				/* 不在列表中？ */
		return true;			/* 使用排序 */

	/*
	 * 与其费尽周折去使用 set_baserel_size_estimates，不如直接对行数和宽度
	 * 做个快速估算。
	 */
	rel->rows = rel->tuples;
	rel->reltarget->width = get_relation_data_width(tableOid, NULL);

	root->total_table_pages = rel->pages;

	/*
	 * 确定索引表达式（如有）的求值代价。在排序期间发生的每次元组比较，
	 * 我们都需要计入该代价的两倍，因为 tuplesort.c 每次都必须重新求值索引
	 * 表达式。（XXX 这相当低效...）
	 */
	cost_qual_eval(&indexExprCost, indexInfo->indexprs, root);
	comparisonCost = 2.0 * (indexExprCost.startup + indexExprCost.per_tuple);

	/* 估算顺序扫描 + 排序的代价 */
	seqScanPath = create_seqscan_path(root, rel, NULL, 0);
	cost_sort(&seqScanAndSortPath, root, NIL,
			  seqScanPath->disabled_nodes,
			  seqScanPath->total_cost, rel->tuples, rel->reltarget->width,
			  comparisonCost, maintenance_work_mem, -1.0);

	/* 估算索引扫描的代价 */
	indexScanPath = create_index_path(root, indexInfo,
									  NIL, NIL, NIL, NIL,
									  ForwardScanDirection, false,
									  NULL, 1.0, false);

	return (seqScanAndSortPath.total_cost < indexScanPath->path.total_cost);
}

/*
 * plan_create_index_workers
 * 		使用规划器决定 CREATE INDEX 应请求使用多少个并行工作进程
 *
 * tableOid 是要在其上构建索引的表。indexOid 是要创建或重建的索引的 OID
 * （它必须是支持并行构建的索引 --- 目前为 btree、GIN 或 BRIN）。
 *
 * 返回值是要请求的并行工作进程数。如果为 0，则可能无法安全继续。注意
 * 这不包括作为工作进程参与的主进程（该值始终是并行工作进程的数量）。
 *
 * 注意：调用者最好已经持有表和索引的某种锁。
 */
int
plan_create_index_workers(Oid tableOid, Oid indexOid)
{
	PlannerInfo *root;
	Query	   *query;
	PlannerGlobal *glob;
	RangeTblEntry *rte;
	Relation	heap;
	Relation	index;
	RelOptInfo *rel;
	int			parallel_workers;
	BlockNumber heap_blocks;
	double		reltuples;
	double		allvisfrac;

	/*
	 * 我们不允许在独立后端中或并行已禁用时执行并行操作。
	 */
	if (!IsUnderPostmaster || max_parallel_maintenance_workers == 0)
		return 0;

	/* 设置大部分为虚拟的规划器状态 */
	query = makeNode(Query);
	query->commandType = CMD_SELECT;

	glob = makeNode(PlannerGlobal);

	root = makeNode(PlannerInfo);
	root->parse = query;
	root->glob = glob;
	root->query_level = 1;
	root->planner_cxt = CurrentMemoryContext;
	root->wt_param_id = -1;
	root->join_domains = list_make1(makeNode(JoinDomain));

	/*
	 * 构建一个最小 RTE。
	 *
	 * 将 RTE 标记为 inh = true。这是一种变通手段，用于阻止
	 * get_relation_info() 获取索引信息，这是必需的，因为它没有预料到有任何
	 * IndexOptInfo 当前正在经历 REINDEX。
	 */
	rte = makeNode(RangeTblEntry);
	rte->rtekind = RTE_RELATION;
	rte->relid = tableOid;
	rte->relkind = RELKIND_RELATION;	/* 不要过于挑剔。 */
	rte->rellockmode = AccessShareLock;
	rte->lateral = false;
	rte->inh = true;
	rte->inFromCl = true;
	query->rtable = list_make1(rte);
	addRTEPermissionInfo(&query->rteperminfos, rte);

	/* 设置 RTE/RelOptInfo 数组 */
	setup_simple_rel_arrays(root);

	/* 构建 RelOptInfo */
	rel = build_simple_rel(root, 1, NULL);

	/* 假定调用者已锁定这些关系 */
	heap = table_open(tableOid, NoLock);
	index = index_open(indexOid, NoLock);

	/*
	 * 确定是否可以安全继续。
	 *
	 * 目前，并行工作进程无法访问主进程的临时表。此外，任何索引谓词或索引
	 * 表达式都必须是并行安全的。
	 */
	if (heap->rd_rel->relpersistence == RELPERSISTENCE_TEMP ||
		!is_parallel_safe(root, (Node *) RelationGetIndexExpressions(index)) ||
		!is_parallel_safe(root, (Node *) RelationGetIndexPredicate(index)))
	{
		parallel_workers = 0;
		goto done;
	}

	/*
	 * 如果表设置了 parallel_workers 存储参数，则接受该值作为要启动的并行
	 * 工作进程数（但仍以 max_parallel_maintenance_workers 为上限）。注意，
	 * 当设置了 parallel_workers 时，我们刻意不考虑任何其他因素（例如工作
	 * 进程的内存使用量）。
	 */
	if (rel->rel_parallel_workers != -1)
	{
		parallel_workers = Min(rel->rel_parallel_workers,
							   max_parallel_maintenance_workers);
		goto done;
	}

	/*
	 * 自行估算堆关系大小，因为 rel->pages 不可信（堆 RTE 被标记为继承父表）
	 */
	estimate_rel_size(heap, NULL, &heap_blocks, &reltuples, &allvisfrac);

	/*
	 * 使用通用模型确定扫描堆关系的工作进程数
	 */
	parallel_workers = compute_parallel_worker(rel, heap_blocks, -1,
											   max_parallel_maintenance_workers);

	/*
	 * 根据可用的 maintenance_work_mem 按需限制工作进程数量。
	 *
	 * 注意，每个 tuplesort 参与者都会平分总的 maintenance_work_mem 预算。
	 * 力求为每个参与者（包括作为参与者的主进程）保留不少于 32MB 的内存。
	 * 这使得 maintenance_work_mem 设为 64MB 的情况恰好跨过能够启动单个
	 * 并行工作进程进行排序的阈值。
	 */
	while (parallel_workers > 0 &&
		   maintenance_work_mem / (parallel_workers + 1) < 32 * 1024)
		parallel_workers--;

done:
	index_close(index, NoLock);
	table_close(heap, NoLock);

	return parallel_workers;
}

/*
 * add_paths_to_grouping_rel
 *
 * 向分组关系添加非部分路径。
 */
static void
add_paths_to_grouping_rel(PlannerInfo *root, RelOptInfo *input_rel,
						  RelOptInfo *grouped_rel,
						  RelOptInfo *partially_grouped_rel,
						  const AggClauseCosts *agg_costs,
						  grouping_sets_data *gd,
						  GroupPathExtraData *extra)
{
	Query	   *parse = root->parse;
	Path	   *cheapest_path = input_rel->cheapest_total_path;
	Path	   *cheapest_partially_grouped_path = NULL;
	ListCell   *lc;
	bool		can_hash = (extra->flags & GROUPING_CAN_USE_HASH) != 0;
	bool		can_sort = (extra->flags & GROUPING_CAN_USE_SORT) != 0;
	List	   *havingQual = (List *) extra->havingQual;
	AggClauseCosts *agg_final_costs = &extra->agg_final_costs;
	double		dNumGroups = 0;
	double		dNumFinalGroups = 0;

	/*
	 * 估算非拆分聚合的组数。
	 */
	dNumGroups = get_number_of_groups(root,
									  cheapest_path->rows,
									  gd,
									  extra->targetList);

	if (partially_grouped_rel && partially_grouped_rel->pathlist)
	{
		cheapest_partially_grouped_path =
			partially_grouped_rel->cheapest_total_path;

		/*
		 * 估算部分聚合最终阶段的组数。
		 */
		dNumFinalGroups =
			get_number_of_groups(root,
								 cheapest_partially_grouped_path->rows,
								 gd,
								 extra->targetList);
	}

	if (can_sort)
	{
		/*
		 * 使用任何可用的适当排序路径作为输入，并考虑对总代价最低的路径进行排序，
		 * 以及对具有预排序键的所有路径执行增量排序。
		 */
		foreach(lc, input_rel->pathlist)
		{
			ListCell   *lc2;
			Path	   *path = (Path *) lfirst(lc);
			Path	   *path_save = path;
			List	   *pathkey_orderings = NIL;

			/* 生成可能有用的替代分组排序 */
			pathkey_orderings = get_useful_group_keys_orderings(root, path);

			Assert(list_length(pathkey_orderings) > 0);

			foreach(lc2, pathkey_orderings)
			{
				GroupByOrdering *info = (GroupByOrdering *) lfirst(lc2);

				/* 恢复路径（我们在循环中替换它） */
				path = path_save;

				path = make_ordered_path(root,
										 grouped_rel,
										 path,
										 cheapest_path,
										 info->pathkeys,
										 -1.0);
				if (path == NULL)
					continue;

				/* 现在决定在其顶部附加什么 */
				if (parse->groupingSets)
				{
					consider_groupingsets_paths(root, grouped_rel,
												path, true, can_hash,
												gd, agg_costs, dNumGroups);
				}
				else if (parse->hasAggs)
				{
					/*
					 * 存在聚合，可能带有普通 GROUP BY。生成一个 AggPath。
					 */
					add_path(grouped_rel, (Path *)
							 create_agg_path(root,
											 grouped_rel,
											 path,
											 grouped_rel->reltarget,
											 parse->groupClause ? AGG_SORTED : AGG_PLAIN,
											 AGGSPLIT_SIMPLE,
											 info->clauses,
											 havingQual,
											 agg_costs,
											 dNumGroups));
				}
				else if (parse->groupClause)
				{
					/*
					 * 存在 GROUP BY，但没有聚合或分组集。生成一个 GroupPath。
					 */
					add_path(grouped_rel, (Path *)
							 create_group_path(root,
											   grouped_rel,
											   path,
											   info->clauses,
											   havingQual,
											   dNumGroups));
				}
				else
				{
					/* 其他情况应该已在上面处理 */
					Assert(false);
				}
			}
		}

		/*
		 * 我们可以考虑对部分聚合的路径进行最终聚合，而不是直接在输入关系上操作。
		 */
		if (partially_grouped_rel != NULL)
		{
			foreach(lc, partially_grouped_rel->pathlist)
			{
				ListCell   *lc2;
				Path	   *path = (Path *) lfirst(lc);
				Path	   *path_save = path;
				List	   *pathkey_orderings = NIL;

				/* 生成可能有用的替代分组排序 */
				pathkey_orderings = get_useful_group_keys_orderings(root, path);

				Assert(list_length(pathkey_orderings) > 0);

				/* 处理所有可能感兴趣的分组重排序 */
				foreach(lc2, pathkey_orderings)
				{
					GroupByOrdering *info = (GroupByOrdering *) lfirst(lc2);

					/* 恢复路径（我们在循环中替换它） */
					path = path_save;

					path = make_ordered_path(root,
											 grouped_rel,
											 path,
											 cheapest_partially_grouped_path,
											 info->pathkeys,
											 -1.0);

					if (path == NULL)
						continue;

					if (parse->hasAggs)
						add_path(grouped_rel, (Path *)
								 create_agg_path(root,
												 grouped_rel,
												 path,
												 grouped_rel->reltarget,
												 parse->groupClause ? AGG_SORTED : AGG_PLAIN,
												 AGGSPLIT_FINAL_DESERIAL,
												 info->clauses,
												 havingQual,
												 agg_final_costs,
												 dNumFinalGroups));
					else
						add_path(grouped_rel, (Path *)
								 create_group_path(root,
												   grouped_rel,
												   path,
												   info->clauses,
												   havingQual,
												   dNumFinalGroups));

				}
			}
		}
	}

	if (can_hash)
	{
		if (parse->groupingSets)
		{
			/*
			 * 尝试针对未排序输入生成仅使用哈希的分组集路径。
			 */
			consider_groupingsets_paths(root, grouped_rel,
										cheapest_path, false, true,
										gd, agg_costs, dNumGroups);
		}
		else
		{
			/*
			 * 生成一个 HashAgg 路径。由于输入顺序无关紧要，我们只需要在总代价最低
			 * 的输入路径上添加一个 Agg。
			 */
			add_path(grouped_rel, (Path *)
					 create_agg_path(root, grouped_rel,
									 cheapest_path,
									 grouped_rel->reltarget,
									 AGG_HASHED,
									 AGGSPLIT_SIMPLE,
									 root->processed_groupClause,
									 havingQual,
									 agg_costs,
									 dNumGroups));
		}

		/*
		 * 假设存在最低代价部分分组路径，在其之上生成一个 Finalize HashAgg 路径
		 */
		if (partially_grouped_rel && partially_grouped_rel->pathlist)
		{
			add_path(grouped_rel, (Path *)
					 create_agg_path(root,
									 grouped_rel,
									 cheapest_partially_grouped_path,
									 grouped_rel->reltarget,
									 AGG_HASHED,
									 AGGSPLIT_FINAL_DESERIAL,
									 root->processed_groupClause,
									 havingQual,
									 agg_final_costs,
									 dNumFinalGroups));
		}
	}

	/*
	 * 使用分区感知聚合时，部分路径列表中可能会出现完全聚合的路径，因为
	 * add_paths_to_append_rel() 会为 grouped_rel 考虑一条由每个子表的非部分
	 * 路径组成的 Parallel Append 路径。
	 */
	if (grouped_rel->partial_pathlist != NIL)
		gather_grouping_paths(root, grouped_rel);
}

/*
 * create_partial_grouping_paths
 *
 * 创建一个表示部分聚合结果的新上层关系，并用适当的路径填充它。注意，
 * 我们不会在此处最终确定路径列表，因此调用者可以添加额外的部分或非部分
 * 路径，并且之后必须对返回的上层关系调用 gather_grouping_paths 和
 * set_cheapest。
 *
 * 此新上层关系的所有路径（无论是部分路径还是非部分路径）都已进行部分
 * 聚合，但需要后续的 FinalizeAggregate 步骤。
 *
 * 注意：如果确定确实没有必要创建新的 RelOptInfo，此函数允许返回 NULL。
 */
static RelOptInfo *
create_partial_grouping_paths(PlannerInfo *root,
							  RelOptInfo *grouped_rel,
							  RelOptInfo *input_rel,
							  grouping_sets_data *gd,
							  GroupPathExtraData *extra,
							  bool force_rel_creation)
{
	Query	   *parse = root->parse;
	RelOptInfo *partially_grouped_rel;
	RelOptInfo *eager_agg_rel = NULL;
	AggClauseCosts *agg_partial_costs = &extra->agg_partial_costs;
	AggClauseCosts *agg_final_costs = &extra->agg_final_costs;
	Path	   *cheapest_partial_path = NULL;
	Path	   *cheapest_total_path = NULL;
	double		dNumPartialGroups = 0;
	double		dNumPartialPartialGroups = 0;
	ListCell   *lc;
	bool		can_hash = (extra->flags & GROUPING_CAN_USE_HASH) != 0;
	bool		can_sort = (extra->flags & GROUPING_CAN_USE_SORT) != 0;

	/*
	 * 检查是否已通过提前聚合（eager aggregation）生成了任何部分聚合路径。
	 */
	if (input_rel->grouped_rel &&
		!IS_DUMMY_REL(input_rel->grouped_rel) &&
		input_rel->grouped_rel->pathlist != NIL)
		eager_agg_rel = input_rel->grouped_rel;

	/*
	 * 考虑是否应生成部分聚合的非部分路径。只有当存在非部分路径，且输入关系
	 * 的父关系正在执行部分分区感知聚合时，我们才能这样做。（注意，
	 * extra->patype 是在父层级而非当前层级使用的分区感知聚合类型。）
	 */
	if (input_rel->pathlist != NIL &&
		extra->patype == PARTITIONWISE_AGGREGATE_PARTIAL)
		cheapest_total_path = input_rel->cheapest_total_path;

	/*
	 * 如果 grouped_rel 可以并行，那么我们应该考虑生成部分分组的部分路径。
	 * 但是，如果输入关系没有部分路径，我们就无法这样做。
	 */
	if (grouped_rel->consider_parallel && input_rel->partial_pathlist != NIL)
		cheapest_partial_path = linitial(input_rel->partial_pathlist);

	/*
	 * 如果既不能对部分路径做部分聚合，也不能对非部分路径做部分聚合，且没有
	 * 通过提前聚合生成部分聚合路径，那么除非调用者指定了 force_rel_creation，
	 * 否则根本不必费心创建新的 RelOptInfo。
	 */
	if (cheapest_total_path == NULL &&
		cheapest_partial_path == NULL &&
		eager_agg_rel == NULL &&
		!force_rel_creation)
		return NULL;

	/*
	 * 构建一个新的上层关系，用于表示对输入关系的行执行部分聚合的结果。
	 */
	partially_grouped_rel = fetch_upper_rel(root,
											UPPERREL_PARTIAL_GROUP_AGG,
											grouped_rel->relids);
	partially_grouped_rel->consider_parallel =
		grouped_rel->consider_parallel;
	partially_grouped_rel->pgs_mask = grouped_rel->pgs_mask;
	partially_grouped_rel->reloptkind = grouped_rel->reloptkind;
	partially_grouped_rel->serverid = grouped_rel->serverid;
	partially_grouped_rel->userid = grouped_rel->userid;
	partially_grouped_rel->useridiscurrent = grouped_rel->useridiscurrent;
	partially_grouped_rel->fdwroutine = grouped_rel->fdwroutine;

	/*
	 * 为部分聚合路径构建目标列表。这些路径不能直接输出与常规聚合路径相同的
	 * 目标列表，因为（1）我们必须包含 HAVING 所需的 Var 和 Aggref，它们可能
	 * 不会出现在结果目标列表中，并且（2）Aggref 必须设置为部分模式。
	 */
	partially_grouped_rel->reltarget =
		make_partial_grouping_target(root, grouped_rel->reltarget,
									 extra->havingQual);

	if (!extra->partial_costs_set)
	{
		/*
		 * 收集关于聚合函数的统计信息，用于估算并行执行聚合的代价。
		 */
		MemSet(agg_partial_costs, 0, sizeof(AggClauseCosts));
		MemSet(agg_final_costs, 0, sizeof(AggClauseCosts));
		if (parse->hasAggs)
		{
			/* 部分阶段 */
			get_agg_clause_costs(root, AGGSPLIT_INITIAL_SERIAL,
								 agg_partial_costs);

			/* 最终阶段 */
			get_agg_clause_costs(root, AGGSPLIT_FINAL_DESERIAL,
								 agg_final_costs);
		}

		extra->partial_costs_set = true;
	}

	/* 估算部分组的数量。 */
	if (cheapest_total_path != NULL)
		dNumPartialGroups =
			get_number_of_groups(root,
								 cheapest_total_path->rows,
								 gd,
								 extra->targetList);
	if (cheapest_partial_path != NULL)
		dNumPartialPartialGroups =
			get_number_of_groups(root,
								 cheapest_partial_path->rows,
								 gd,
								 extra->targetList);

	if (can_sort && cheapest_total_path != NULL)
	{
		/* 这一点应当已在前面检查过 */
		Assert(parse->hasAggs || parse->groupClause);

		/*
		 * 使用任何可用的适当排序路径作为输入，并考虑对最低代价部分路径进行排序。
		 */
		foreach(lc, input_rel->pathlist)
		{
			ListCell   *lc2;
			Path	   *path = (Path *) lfirst(lc);
			Path	   *path_save = path;
			List	   *pathkey_orderings = NIL;

			/* 生成可能有用的替代分组排序 */
			pathkey_orderings = get_useful_group_keys_orderings(root, path);

			Assert(list_length(pathkey_orderings) > 0);

			/* 处理所有可能感兴趣的分组重排序 */
			foreach(lc2, pathkey_orderings)
			{
				GroupByOrdering *info = (GroupByOrdering *) lfirst(lc2);

				/* 恢复路径（我们在循环中替换它） */
				path = path_save;

				path = make_ordered_path(root,
										 partially_grouped_rel,
										 path,
										 cheapest_total_path,
										 info->pathkeys,
										 -1.0);

				if (path == NULL)
					continue;

				if (parse->hasAggs)
					add_path(partially_grouped_rel, (Path *)
							 create_agg_path(root,
											 partially_grouped_rel,
											 path,
											 partially_grouped_rel->reltarget,
											 parse->groupClause ? AGG_SORTED : AGG_PLAIN,
											 AGGSPLIT_INITIAL_SERIAL,
											 info->clauses,
											 NIL,
											 agg_partial_costs,
											 dNumPartialGroups));
				else
					add_path(partially_grouped_rel, (Path *)
							 create_group_path(root,
											   partially_grouped_rel,
											   path,
											   info->clauses,
											   NIL,
											   dNumPartialGroups));
			}
		}
	}

	if (can_sort && cheapest_partial_path != NULL)
	{
		/* 与上述逻辑类似，但针对部分路径。 */
		foreach(lc, input_rel->partial_pathlist)
		{
			ListCell   *lc2;
			Path	   *path = (Path *) lfirst(lc);
			Path	   *path_save = path;
			List	   *pathkey_orderings = NIL;

			/* 生成可能有用的替代分组排序 */
			pathkey_orderings = get_useful_group_keys_orderings(root, path);

			Assert(list_length(pathkey_orderings) > 0);

			/* 处理所有可能感兴趣的分组重排序 */
			foreach(lc2, pathkey_orderings)
			{
				GroupByOrdering *info = (GroupByOrdering *) lfirst(lc2);


				/* 恢复路径（我们在循环中替换它） */
				path = path_save;

				path = make_ordered_path(root,
										 partially_grouped_rel,
										 path,
										 cheapest_partial_path,
										 info->pathkeys,
										 -1.0);

				if (path == NULL)
					continue;

				if (parse->hasAggs)
					add_partial_path(partially_grouped_rel, (Path *)
									 create_agg_path(root,
													 partially_grouped_rel,
													 path,
													 partially_grouped_rel->reltarget,
													 parse->groupClause ? AGG_SORTED : AGG_PLAIN,
													 AGGSPLIT_INITIAL_SERIAL,
													 info->clauses,
													 NIL,
													 agg_partial_costs,
													 dNumPartialPartialGroups));
				else
					add_partial_path(partially_grouped_rel, (Path *)
									 create_group_path(root,
													   partially_grouped_rel,
													   path,
													   info->clauses,
													   NIL,
													   dNumPartialPartialGroups));
			}
		}
	}

	/*
	 * 在可能的情况下添加部分分组的 HashAgg 路径
	 */
	if (can_hash && cheapest_total_path != NULL)
	{
		/* 已在上面检查 */
		Assert(parse->hasAggs || parse->groupClause);

		add_path(partially_grouped_rel, (Path *)
				 create_agg_path(root,
								 partially_grouped_rel,
								 cheapest_total_path,
								 partially_grouped_rel->reltarget,
								 AGG_HASHED,
								 AGGSPLIT_INITIAL_SERIAL,
								 root->processed_groupClause,
								 NIL,
								 agg_partial_costs,
								 dNumPartialGroups));
	}

	/*
	 * 现在在可能的情况下添加部分分组的 HashAgg 部分路径
	 */
	if (can_hash && cheapest_partial_path != NULL)
	{
		add_partial_path(partially_grouped_rel, (Path *)
						 create_agg_path(root,
										 partially_grouped_rel,
										 cheapest_partial_path,
										 partially_grouped_rel->reltarget,
										 AGG_HASHED,
										 AGGSPLIT_INITIAL_SERIAL,
										 root->processed_groupClause,
										 NIL,
										 agg_partial_costs,
										 dNumPartialPartialGroups));
	}

	/*
	 * 按需应用投影步骤后，将通过提前聚合生成的所有部分聚合路径添加到新的
	 * 上层关系中。
	 */
	if (eager_agg_rel)
	{
		/* 添加这些路径 */
		foreach(lc, eager_agg_rel->pathlist)
		{
			Path	   *path = (Path *) lfirst(lc);

			/* 不应该再有任何参数化路径了 */
			Assert(path->param_info == NULL);

			path = (Path *) create_projection_path(root,
												   partially_grouped_rel,
												   path,
												   partially_grouped_rel->reltarget);

			add_path(partially_grouped_rel, path);
		}

		/*
		 * 同样添加部分路径，但仅当 partially_grouped_rel 可以并行时。
		 */
		if (partially_grouped_rel->consider_parallel)
		{
			foreach(lc, eager_agg_rel->partial_pathlist)
			{
				Path	   *path = (Path *) lfirst(lc);

				/* 不应该再有任何参数化路径了 */
				Assert(path->param_info == NULL);

				path = (Path *) create_projection_path(root,
													   partially_grouped_rel,
													   path,
													   partially_grouped_rel->reltarget);

				add_partial_path(partially_grouped_rel, path);
			}
		}
	}

	/*
	 * 如果存在一个负责查询中所有基关系的 FDW，则允许其考虑添加部分分组的
	 * ForeignPath。
	 */
	if (partially_grouped_rel->fdwroutine &&
		partially_grouped_rel->fdwroutine->GetForeignUpperPaths)
	{
		FdwRoutine *fdwroutine = partially_grouped_rel->fdwroutine;

		fdwroutine->GetForeignUpperPaths(root,
										 UPPERREL_PARTIAL_GROUP_AGG,
										 input_rel, partially_grouped_rel,
										 extra);
	}

	return partially_grouped_rel;
}

/*
 * make_ordered_path
 * 		基于给定的 "path" 返回一条按 "pathkeys" 排序的路径。如果在此
 * 		情况下生成有序路径没有意义，可能返回 NULL。
 */
static Path *
make_ordered_path(PlannerInfo *root, RelOptInfo *rel, Path *path,
				  Path *cheapest_path, List *pathkeys, double limit_tuples)
{
	bool		is_sorted;
	int			presorted_keys;

	is_sorted = pathkeys_count_contained_in(pathkeys,
											path->pathkeys,
											&presorted_keys);

	if (!is_sorted)
	{
		/*
		 * 至少尝试对最低代价路径排序，同时尝试对已部分排序的所有路径执行增量
		 * 排序（当增量排序已禁用时，除非它是最低代价输入路径，否则无需处理
		 * 具有预排序键的路径）。
		 */
		if (path != cheapest_path &&
			(presorted_keys == 0 || !enable_incremental_sort))
			return NULL;

		/*
		 * 我们无需同时考虑排序和增量排序。如果没有预排序键就执行排序，如果
		 * 存在预排序键就执行增量排序。
		 */
		if (presorted_keys == 0 || !enable_incremental_sort)
			path = (Path *) create_sort_path(root,
											 rel,
											 path,
											 pathkeys,
											 limit_tuples);
		else
			path = (Path *) create_incremental_sort_path(root,
														 rel,
														 path,
														 pathkeys,
														 presorted_keys,
														 limit_tuples);
	}

	return path;
}

/*
 * 为分组关系或部分分组关系生成 Gather 和 Gather Merge 路径。
 *
 * generate_useful_gather_paths 完成大部分工作，但我们还考虑一种特殊情况：
 * 我们可以尝试按 group_pathkeys 对数据排序，然后再应用 Gather Merge。
 *
 * 注意：此函数不应用于除分组或部分分组关系之外的任何关系，这不仅是因为
 * 它显式引用了 group_pathkeys，还因为我们向 generate_useful_gather_paths()
 * 的第三个参数传入了 "true"。
 */
static void
gather_grouping_paths(PlannerInfo *root, RelOptInfo *rel)
{
	ListCell   *lc;
	Path	   *cheapest_partial_path;
	List	   *groupby_pathkeys;

	/*
	 * 这发生在任何部分聚合之后，因此裁剪掉为 ORDER BY / DISTINCT 聚合函数
	 * 添加的所有路径键。
	 */
	if (list_length(root->group_pathkeys) > root->num_groupby_pathkeys)
		groupby_pathkeys = list_copy_head(root->group_pathkeys,
										  root->num_groupby_pathkeys);
	else
		groupby_pathkeys = root->group_pathkeys;

	/* 对无序路径尝试 Gather，对有序路径尝试 Gather Merge。 */
	generate_useful_gather_paths(root, rel, true);

	cheapest_partial_path = linitial(rel->partial_pathlist);

	/* XXX 这里是不是也应该考虑分组键重排？ */
	foreach(lc, rel->partial_pathlist)
	{
		Path	   *path = (Path *) lfirst(lc);
		bool		is_sorted;
		int			presorted_keys;
		double		total_groups;

		is_sorted = pathkeys_count_contained_in(groupby_pathkeys,
												path->pathkeys,
												&presorted_keys);

		if (is_sorted)
			continue;

		/*
		 * 至少尝试对最低代价路径排序，同时尝试对已部分排序的所有路径执行增量
		 * 排序（当增量排序已禁用时，除非它是最低代价输入路径，否则无需处理
		 * 具有预排序键的路径）。
		 */
		if (path != cheapest_partial_path &&
			(presorted_keys == 0 || !enable_incremental_sort))
			continue;

		/*
		 * 我们无需同时考虑排序和增量排序。如果没有预排序键就执行排序，如果
		 * 存在预排序键就执行增量排序。
		 */
		if (presorted_keys == 0 || !enable_incremental_sort)
			path = (Path *) create_sort_path(root, rel, path,
											 groupby_pathkeys,
											 -1.0);
		else
			path = (Path *) create_incremental_sort_path(root,
														 rel,
														 path,
														 groupby_pathkeys,
														 presorted_keys,
														 -1.0);
		total_groups = compute_gather_rows(path);
		path = (Path *)
			create_gather_merge_path(root,
									 rel,
									 path,
									 rel->reltarget,
									 groupby_pathkeys,
									 NULL,
									 &total_groups);

		add_path(rel, path);
	}
}

/*
 * can_partial_agg
 *
 * 确定是否可以进行部分分组和/或聚合。可行时返回 true，否则返回 false。
 */
static bool
can_partial_agg(PlannerInfo *root)
{
	Query	   *parse = root->parse;

	if (!parse->hasAggs && parse->groupClause == NIL)
	{
		/*
		 * 除非存在一些聚合函数或分组子句，否则我们不知道如何执行并行聚合。
		 */
		return false;
	}
	else if (parse->groupingSets)
	{
		/* 我们不知道如何并行执行分组集。 */
		return false;
	}
	else if (root->hasNonPartialAggs || root->hasNonSerialAggs)
	{
		/* 对部分模式的支持不足。 */
		return false;
	}

	/* 一切看起来良好。 */
	return true;
}

/*
 * apply_scanjoin_target_to_paths
 *
 * 调整最终的扫描/连接关系，并递归调整其所有子关系，以生成最终的扫描/连接
 * 目标。在顶层和每个子关系处使用新的 RelOptInfo 将其建模为独立的规划步骤
 * 会更正确，但这样做明显更廉价。也许以后能解决那个问题，但目前我们采用
 * 这种方式。
 *
 * 如果 tlist_same_exprs 为 true，那么要应用的扫描/连接目标与现有
 * reltarget 具有相同的表达式，因此我们只需要插入适当的 sortgroupref 信息。
 * 通过避免创建投影路径，我们在当前和计划创建时都能节省开销。
 */
static void
apply_scanjoin_target_to_paths(PlannerInfo *root,
							   RelOptInfo *rel,
							   List *scanjoin_targets,
							   List *scanjoin_targets_contain_srfs,
							   bool scanjoin_target_parallel_safe,
							   bool tlist_same_exprs)
{
	bool		rel_is_partitioned = IS_PARTITIONED_REL(rel);
	PathTarget *scanjoin_target;
	ListCell   *lc;

	/* 这里会递归，因此保持警惕。 */
	check_stack_depth();

	/*
	 * 如果该关系只有 Append 和 MergeAppend 路径，我们希望丢弃其现有路径并
	 * 生成新路径。即使保留现有路径，此函数也仍是正确的：我们会修改它们以在
	 * 分区 Append 之上生成正确目标，然后它们会与在 Append 之下生成目标的
	 * 路径按代价竞争。然而，在我们当前的代价模型中，后一种方式的代价总是
	 * 相同或更低，因此修改现有路径只是无用功。此外，当代价相同时，不同的
	 * 舍入误差有时可能允许选中现有路径，导致不希望出现的跨平台计划差异。
	 * 因此我们丢弃旧路径，从而强制在 Append 之下完成该工作。
	 *
	 * 不过，有几种情况下这种优化是不安全的。如果关系未分区，那么没有任何
	 * 路径会是 Append 或 MergeAppend 路径，因此绝不应这样做。如果它已分区
	 * 但是连接关系（joinrel），它可能既有 Append 和 MergeAppend 路径，也
	 * 可能有我们负担不起丢弃的连接路径。
	 *
	 * 这里需要小心，因为我们必须让 generate_useful_gather_paths 在下一段中
	 * 看到旧的部分路径。因此，先在这里清空主 pathlist，然后允许
	 * generate_useful_gather_paths 向主列表添加路径，最后清空部分路径列表。
	 */
	if (rel_is_partitioned && IS_SIMPLE_REL(rel))
		rel->pathlist = NIL;

	/*
	 * 如果扫描/连接目标不是并行安全的，部分路径无法生成它。
	 */
	if (!scanjoin_target_parallel_safe)
	{
		/*
		 * 由于我们无法在并行工作进程中生成最终的扫描/连接目标，这是我们使用任何
		 * 现有部分路径的最后机会；因此构建使用它们的 Gather 路径，并输出当前
		 * reltarget 中的任何内容。在目标并行安全的情况下我们不这样做，因为在
		 * 应用了最终扫描/连接目标之后执行此操作，我们将能够生成更优的路径。
		 */
		generate_useful_gather_paths(root, rel, false);

		/* 在此层级之上无法使用并行查询。 */
		rel->partial_pathlist = NIL;
		rel->consider_parallel = false;
	}

	/* 按上述注释完成对分区关系旧路径的丢弃 */
	if (rel_is_partitioned && IS_SIMPLE_REL(rel))
		rel->partial_pathlist = NIL;

	/* 提取不含 SRF 的扫描/连接目标。 */
	scanjoin_target = linitial_node(PathTarget, scanjoin_targets);

	/*
	 * 将不含 SRF 的扫描/连接目标应用于每条现有路径。
	 *
	 * 如果目标列表表达式相同，我们可以直接将 sortgroupref 信息注入现有的
	 * pathtarget。否则，将每条路径替换为生成不含 SRF 的扫描/连接目标的
	 * 投影路径。这不会改变 rel->pathlist 中路径的顺序，因此我们直接就地
	 * 修改列表。
	 */
	foreach(lc, rel->pathlist)
	{
		Path	   *subpath = (Path *) lfirst(lc);

		/* 不应该再有任何参数化路径了 */
		Assert(subpath->param_info == NULL);

		if (tlist_same_exprs)
			subpath->pathtarget->sortgrouprefs =
				scanjoin_target->sortgrouprefs;
		else
		{
			Path	   *newpath;

			newpath = (Path *) create_projection_path(root, rel, subpath,
													  scanjoin_target);
			lfirst(lc) = newpath;
		}
	}

	/* 同样调整任何部分路径的目标。 */
	foreach(lc, rel->partial_pathlist)
	{
		Path	   *subpath = (Path *) lfirst(lc);

		/* 不应该再有任何参数化路径了 */
		Assert(subpath->param_info == NULL);

		if (tlist_same_exprs)
			subpath->pathtarget->sortgrouprefs =
				scanjoin_target->sortgrouprefs;
		else
		{
			Path	   *newpath;

			newpath = (Path *) create_projection_path(root, rel, subpath,
													  scanjoin_target);
			lfirst(lc) = newpath;
		}
	}

	/*
	 * 现在，如果最终扫描/连接目标包含 SRF，则在每条现有路径之上插入
	 * ProjectSetPath。（注意，此函数不查看最低代价路径字段，这是好事，
	 * 因为它们此刻是无效的。）
	 */
	if (root->parse->hasTargetSRFs)
		adjust_paths_for_srfs(root, rel,
							  scanjoin_targets,
							  scanjoin_targets_contain_srfs);

	/*
	 * 将关系的目标更新为最终的（含 SRF 的）扫描/连接目标。现在这与所有
	 * 路径的实际输出相匹配，如果它们不一致，我们可能在 createplan.c 中
	 * 陷入混乱。我们现在必须这样做，以便在下一部分创建的任何追加路径都能
	 * 使用正确的 pathtarget（参见 create_append_path）。
	 *
	 * 注意，如果对最终扫描/连接关系或其任何子关系调用了
	 * GetForeignUpperPaths()，这也是必需的，因为 FDW 可能会查看关系的
	 * 目标以创建 ForeignPath。
	 */
	rel->reltarget = llast_node(PathTarget, scanjoin_targets);

	/*
	 * 如果关系已分区，则递归地将扫描/连接目标应用到所有分区，并生成全新的
	 * Append 路径，其中扫描/连接目标在 Append 之下而非之上计算。由于
	 * Append 不具备投影能力，这可能会省去一个独立的 Result 节点，而且对
	 * 分区感知聚合也很重要。
	 */
	if (rel_is_partitioned)
	{
		List	   *live_children = NIL;
		int			i;

		/* 调整每个分区。 */
		i = -1;
		while ((i = bms_next_member(rel->live_parts, i)) >= 0)
		{
			RelOptInfo *child_rel = rel->part_rels[i];
			AppendRelInfo **appinfos;
			int			nappinfos;
			List	   *child_scanjoin_targets = NIL;

			Assert(child_rel != NULL);

			/* 虚拟（dummy）子关系可以忽略。 */
			if (IS_DUMMY_REL(child_rel))
				continue;

			/* 为此子关系转换扫描/连接目标。 */
			appinfos = find_appinfos_by_relids(root, child_rel->relids,
											   &nappinfos);
			foreach(lc, scanjoin_targets)
			{
				PathTarget *target = lfirst_node(PathTarget, lc);

				target = copy_pathtarget(target);
				target->exprs = (List *)
					adjust_appendrel_attrs(root,
										   (Node *) target->exprs,
										   nappinfos, appinfos);
				child_scanjoin_targets = lappend(child_scanjoin_targets,
												 target);
			}
			pfree(appinfos);

			/* 真正的工作由递归完成。 */
			apply_scanjoin_target_to_paths(root, child_rel,
										   child_scanjoin_targets,
										   scanjoin_targets_contain_srfs,
										   scanjoin_target_parallel_safe,
										   tlist_same_exprs);

			/* 为 Append 路径保存非虚拟子关系。 */
			if (!IS_DUMMY_REL(child_rel))
				live_children = lappend(live_children, child_rel);
		}

		/* 通过追加子路径为此关系构建新路径。 */
		add_paths_to_append_rel(root, rel, live_children);
	}

	/*
	 * 考虑生成 Gather 或 Gather Merge 路径。我们仅在关系并行安全时执行
	 * 此操作，且不对子关系执行，以避免在同一计划内创建多个 Gather 节点。
	 * 我们必须在所有路径生成之后且在 set_cheapest 之前执行此操作，因为
	 * 生成的某条路径可能会成为最低代价路径。
	 */
	if (rel->consider_parallel && !IS_OTHER_REL(rel))
		generate_useful_gather_paths(root, rel, false);

	/*
	 * 既然我们可能已经向此关系添加了新的 Gather（或 Gather Merge）和/或
	 * Append（或 MergeAppend）路径，重新评估哪些路径代价最低。
	 */
	set_cheapest(rel);
}

/*
 * create_partitionwise_grouping_paths
 *
 * 如果输入关系的分区键是 GROUP BY 子句的一部分，那么属于给定组的
 * 所有行都来自单个分区。这使得分区关系上的聚合/分组可以被拆解为每个
 * 分区上的聚合/分组。这应该不会比常规方法更差，而且通常更好。
 *
 * 然而，如果 GROUP BY 子句不包含所有分区键，来自给定组的行可能分散在
 * 多个分区中。在这种情况下，我们对每个组执行部分聚合，追加结果，然后
 * 完成最终聚合。这不像前一种情况那样确定能获益。如果 PartialAggregate
 * 阶段大幅减少了组数，它可能会胜出，因为通过 Append 节点的行数会更少。
 * 如果我们有很多小组，它可能会变差。
 */
static void
create_partitionwise_grouping_paths(PlannerInfo *root,
									RelOptInfo *input_rel,
									RelOptInfo *grouped_rel,
									RelOptInfo *partially_grouped_rel,
									const AggClauseCosts *agg_costs,
									grouping_sets_data *gd,
									PartitionwiseAggregateType patype,
									GroupPathExtraData *extra)
{
	List	   *grouped_live_children = NIL;
	List	   *partially_grouped_live_children = NIL;
	PathTarget *target = grouped_rel->reltarget;
	bool		partial_grouping_valid = true;
	int			i;

	Assert(patype != PARTITIONWISE_AGGREGATE_NONE);
	Assert(patype != PARTITIONWISE_AGGREGATE_PARTIAL ||
		   partially_grouped_rel != NULL);

	/* 为分区感知聚合/分组添加路径。 */
	i = -1;
	while ((i = bms_next_member(input_rel->live_parts, i)) >= 0)
	{
		RelOptInfo *child_input_rel = input_rel->part_rels[i];
		PathTarget *child_target;
		AppendRelInfo **appinfos;
		int			nappinfos;
		GroupPathExtraData child_extra;
		RelOptInfo *child_grouped_rel;
		RelOptInfo *child_partially_grouped_rel;

		Assert(child_input_rel != NULL);

		/* 虚拟（dummy）子关系可以忽略。 */
		if (IS_DUMMY_REL(child_input_rel))
			continue;

		child_target = copy_pathtarget(target);

		/*
		 * 按原样复制给定的 "extra" 结构，然后覆盖此子关系特有的成员。
		 */
		memcpy(&child_extra, extra, sizeof(child_extra));

		appinfos = find_appinfos_by_relids(root, child_input_rel->relids,
										   &nappinfos);

		child_target->exprs = (List *)
			adjust_appendrel_attrs(root,
								   (Node *) target->exprs,
								   nappinfos, appinfos);

		/* 转换 havingQual 和 targetList。 */
		child_extra.havingQual = (Node *)
			adjust_appendrel_attrs(root,
								   extra->havingQual,
								   nappinfos, appinfos);
		child_extra.targetList = (List *)
			adjust_appendrel_attrs(root,
								   (Node *) extra->targetList,
								   nappinfos, appinfos);

		/*
		 * extra->patype 是为我们的父关系计算的值；patype 是此关系的值。对于
		 * 子关系而言，我们的值就是其父关系的值。
		 */
		child_extra.patype = patype;

		/*
		 * 创建分组关系，用于存放该子关系的完全聚合分组和/或聚合路径。
		 */
		child_grouped_rel = make_grouping_rel(root, child_input_rel,
											  child_target,
											  extra->target_parallel_safe,
											  child_extra.havingQual);

		/* 为此子关系创建分组路径。 */
		create_ordinary_grouping_paths(root, child_input_rel,
									   child_grouped_rel,
									   agg_costs, gd, &child_extra,
									   &child_partially_grouped_rel);

		if (child_partially_grouped_rel)
		{
			partially_grouped_live_children =
				lappend(partially_grouped_live_children,
						child_partially_grouped_rel);
		}
		else
			partial_grouping_valid = false;

		if (patype == PARTITIONWISE_AGGREGATE_FULL)
		{
			set_cheapest(child_grouped_rel);
			grouped_live_children = lappend(grouped_live_children,
											child_grouped_rel);
		}

		pfree(appinfos);
	}

	/*
	 * 尝试为部分分组的子关系创建追加路径。对于完全分区感知聚合，如果可以
	 * 执行并行聚合，我们可能在 partial_pathlist 中有路径。对于部分分区
	 * 感知聚合，我们可能在 pathlist 和 partial_pathlist 中都有路径。
	 *
	 * 注意：我们必须为每个子关系都拥有一条部分分组路径，才能为此关系生成
	 * 一条部分分组路径。
	 */
	if (partially_grouped_rel && partial_grouping_valid)
	{
		Assert(partially_grouped_live_children != NIL);

		add_paths_to_append_rel(root, partially_grouped_rel,
								partially_grouped_live_children);
	}

	/* 如果可能，为完全分组的子关系创建追加路径。 */
	if (patype == PARTITIONWISE_AGGREGATE_FULL)
	{
		Assert(grouped_live_children != NIL);

		add_paths_to_append_rel(root, grouped_rel, grouped_live_children);
	}
}

/*
 * group_by_has_partkey
 *
 * 如果给定关系的所有分区键都是 GROUP BY 子句的一部分（包括具有匹配的
 * 排序规则），则返回 true，否则返回 false。
 */
static bool
group_by_has_partkey(RelOptInfo *input_rel,
					 List *targetList,
					 List *groupClause)
{
	List	   *groupexprs = get_sortgrouplist_exprs(groupClause, targetList);
	int			cnt = 0;
	int			partnatts;

	/* 输入关系应当已分区。 */
	Assert(input_rel->part_scheme);

	/* 如果没有分区键，则提早排除。 */
	if (!input_rel->partexprs)
		return false;

	partnatts = input_rel->part_scheme->partnatts;

	for (cnt = 0; cnt < partnatts; cnt++)
	{
		List	   *partexprs = input_rel->partexprs[cnt];
		ListCell   *lc;
		bool		found = false;

		foreach(lc, partexprs)
		{
			ListCell   *lg;
			Expr	   *partexpr = lfirst(lc);
			Oid			partcoll = input_rel->part_scheme->partcollation[cnt];

			foreach(lg, groupexprs)
			{
				Expr	   *groupexpr = lfirst(lg);
				Oid			groupcoll = exprCollation((Node *) groupexpr);

				/*
				 * 注意：我们可以假设最多只有一个 RelabelType 节点；如果有多个，
				 * eval_const_expressions() 会将其简化。
				 */
				if (IsA(groupexpr, RelabelType))
					groupexpr = ((RelabelType *) groupexpr)->arg;

				if (equal(groupexpr, partexpr))
				{
					/*
					 * 如果分组排序规则与分区排序规则不匹配，则拒绝匹配。
					 */
					if (OidIsValid(partcoll) && OidIsValid(groupcoll) &&
						partcoll != groupcoll)
						return false;

					found = true;
					break;
				}
			}

			if (found)
				break;
		}

		/*
		 * 如果所有分区键表达式都不匹配任何 GROUP BY 表达式，则返回 false。
		 */
		if (!found)
			return false;
	}

	return true;
}

/*
 * generate_setop_child_grouplist
 * 		构建定义集合操作子节点排序/分组属性的 SortGroupClause 列表。
 *
 * 这与 generate_setop_grouplist() 类似，但区别在于集合操作子查询的
 * 目标列表条目可能已经为其他目的（例如 GROUP BY）分配了
 * tleSortGroupRef。此处我们使 SortGroupClause 列表保持与 "op"
 * groupClauses 相同的顺序，只调整 tleSortGroupRef 以引用 TargetEntry
 * 的 "ressortgroupref"。如果目标列表中的任何列与集合操作的 colTypes
 * 不匹配，则返回空列表。这可能会留下一些带有未引用 ressortgroupref
 * 标记的 TLE，但那是无害的。
 */
static List *
generate_setop_child_grouplist(SetOperationStmt *op, List *targetlist)
{
	List	   *grouplist = copyObject(op->groupClauses);
	ListCell   *lg;
	ListCell   *lt;
	ListCell   *ct;

	lg = list_head(grouplist);
	ct = list_head(op->colTypes);
	foreach(lt, targetlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(lt);
		SortGroupClause *sgc;
		Oid			coltype;

		/* resjunk 列可能带有 sortgroupref。不要动它们 */
		if (tle->resjunk)
			continue;

		/*
		 * 我们期望每个非 resjunk 目标都有 SortGroupClause 和 colTypes。
		 */
		Assert(lg != NULL);
		Assert(ct != NULL);
		sgc = (SortGroupClause *) lfirst(lg);
		coltype = lfirst_oid(ct);

		/* 如果目标类型与集合操作目标类型不同则拒绝 */
		if (coltype != exprType((Node *) tle->expr))
			return NIL;

		lg = lnext(grouplist, lg);
		ct = lnext(op->colTypes, ct);

		/* 分配一个 tleSortGroupRef，或复用现有的 */
		sgc->tleSortGroupRef = assignSortGroupRef(tle, targetlist);
	}

	Assert(lg == NULL);
	Assert(ct == NULL);

	return grouplist;
}

/*
 * create_unique_paths
 *    构建一个新的 RelOptInfo，其中包含表示从输入数据消除重复行的路径。
 *    唯一性根据 sjinfo 所表示的半连接的需求定义。如果无法确定如何使数据
 *    唯一，则返回 NULL。
 *
 * 如果被使用，此函数很可能会在同一个关系上重复调用，因此我们缓存结果。
 */
RelOptInfo *
create_unique_paths(PlannerInfo *root, RelOptInfo *rel, SpecialJoinInfo *sjinfo)
{
	RelOptInfo *unique_rel;
	List	   *sortPathkeys = NIL;
	List	   *groupClause = NIL;
	MemoryContext oldcontext;

	/* 如果 SpecialJoinInfo 不对，说明调用者犯了错误 */
	Assert(sjinfo->jointype == JOIN_SEMI);
	Assert(bms_equal(rel->relids, sjinfo->syn_righthand));

	/* 如果结果已缓存，则返回它 */
	if (rel->unique_rel)
		return rel->unique_rel;

	/* 如果无法唯一化，则返回 NULL */
	if (!(sjinfo->semi_can_btree || sjinfo->semi_can_hash))
		return NULL;

	/*
	 * 如果这是一个子关系且未能为其父关系构建唯一化关系，则直接放弃。如果在
	 * 唯一化父表时发现所有 RHS 列都等于常量，从而没有剩余列需要唯一化，就
	 * 可能发生这种情况。
	 */
	if (IS_OTHER_REL(rel) && rel->top_parent->unique_rel == NULL)
		return NULL;

	/*
	 * 在 GEQO 连接规划期间调用时，我们处于一个短生命周期的内存上下文中。
	 * 我们必须确保为基关系创建的唯一关系及所有附属数据结构能够在 GEQO 周期
	 * 中存活下来，否则基关系在未来的 GEQO 周期中就会被破坏。另一方面，当在
	 * GEQO 期间为连接关系创建这些结构时，我们不希望它们弄乱主规划上下文。
	 * 结果是，最佳解决方案是在给定 RelOptInfo 所在的同一个内存上下文中显式
	 * 分配内存。
	 */
	oldcontext = MemoryContextSwitchTo(GetMemoryChunkContext(rel));

	unique_rel = makeNode(RelOptInfo);
	memcpy(unique_rel, rel, sizeof(RelOptInfo));

	/*
	 * 清除路径信息
	 */
	unique_rel->pathlist = NIL;
	unique_rel->ppilist = NIL;
	unique_rel->partial_pathlist = NIL;
	unique_rel->cheapest_startup_path = NULL;
	unique_rel->cheapest_total_path = NULL;
	unique_rel->cheapest_parameterized_paths = NIL;

	/*
	 * 为唯一关系构建目标列表。我们还会构建表示基于排序实现所需排序要求的
	 * 路径键，以及表示基于哈希实现要分组的列的 SortGroupClause 节点列表。
	 *
	 * 对于子关系，我们可以根据其父关系的对应字段构建这些字段。
	 */
	if (IS_OTHER_REL(rel))
	{
		PathTarget *child_unique_target;
		PathTarget *parent_unique_target;

		parent_unique_target = rel->top_parent->unique_rel->reltarget;

		child_unique_target = copy_pathtarget(parent_unique_target);

		/* 转换目标表达式 */
		child_unique_target->exprs = (List *)
			adjust_appendrel_attrs_multilevel(root,
											  (Node *) parent_unique_target->exprs,
											  rel,
											  rel->top_parent);

		unique_rel->reltarget = child_unique_target;

		sortPathkeys = rel->top_parent->unique_pathkeys;
		groupClause = rel->top_parent->unique_groupclause;
	}
	else
	{
		List	   *newtlist;
		int			nextresno;
		List	   *sortList = NIL;
		ListCell   *lc1;
		ListCell   *lc2;

		/*
		 * 我们应当唯一化的值可能是输入关系目标列表中变量的表达式。我们必须将
		 * 所有此类表达式添加到唯一关系的目标列表中。
		 *
		 * 更复杂的是，部分要唯一化的值可能已被 EquivalenceClass 机制判定为冗余
		 * （例如，因为它们被等价于常量）。在唯一化期间无需比较这些值，而且我们
		 * 最好不要尝试这样做，因为涉及的 Var 可能并未传播到半连接的层级。我们
		 * 使用 make_pathkeys_for_sortclauses 来检测此类情况，这有一点低效，但
		 * 似乎不值得为此构建专门的基础设施。
		 */
		newtlist = make_tlist_from_pathtarget(rel->reltarget);
		nextresno = list_length(newtlist) + 1;

		forboth(lc1, sjinfo->semi_rhs_exprs, lc2, sjinfo->semi_operators)
		{
			Expr	   *uniqexpr = lfirst(lc1);
			Oid			in_oper = lfirst_oid(lc2);
			Oid			sortop;
			TargetEntry *tle;
			bool		made_tle = false;

			tle = tlist_member(uniqexpr, newtlist);
			if (!tle)
			{
				tle = makeTargetEntry(uniqexpr,
									  nextresno,
									  NULL,
									  false);
				newtlist = lappend(newtlist, tle);
				nextresno++;
				made_tle = true;
			}

			/*
			 * 尝试构建一个 ORDER BY 列表以兼容方式对输入排序。即使并非所有子句都
			 * 可排序，我们也会对每个可排序子句执行此操作，以便检测根据路径键机制
			 * 属于冗余的子句。
			 */
			sortop = get_ordering_op_for_equality_op(in_oper, false);
			if (OidIsValid(sortop))
			{
				Oid			eqop;
				SortGroupClause *sortcl;

				/*
				 * Unique 节点需要等值操作符。通常它们与 IN 子句操作符相同，但如果后者
				 * 是跨类型操作符，那么等值操作符就是 IN 子句操作符 RHS 数据类型对应的
				 * 等值操作符。
				 */
				eqop = get_equality_op_for_ordering_op(sortop, NULL);
				if (!OidIsValid(eqop))	/* 不应发生 */
					elog(ERROR, "could not find equality operator for ordering operator %u",
						 sortop);

				sortcl = makeNode(SortGroupClause);
				sortcl->tleSortGroupRef = assignSortGroupRef(tle, newtlist);
				sortcl->eqop = eqop;
				sortcl->sortop = sortop;
				sortcl->reverse_sort = false;
				sortcl->nulls_first = false;
				sortcl->hashable = false;	/* 无需使其精确 */
				sortList = lappend(sortList, sortcl);

				/*
				 * 在每一步，将 SortGroupClause 列表转换为路径键形式。如果刚刚添加的
				 * SortGroupClause 是冗余的，结果将比 SortGroupClause 列表更短。
				 */
				sortPathkeys = make_pathkeys_for_sortclauses(root, sortList,
															 newtlist);
				if (list_length(sortPathkeys) != list_length(sortList))
				{
					/* 丢弃冗余的 SortGroupClause */
					sortList = list_delete_last(sortList);
					Assert(list_length(sortPathkeys) == list_length(sortList));
					/* 如果添加了目标列表项，则撤销该添加 */
					if (made_tle)
					{
						newtlist = list_delete_last(newtlist);
						nextresno--;
					}
					/* 我们也不必考虑对此子句进行哈希 */
					continue;
				}
			}
			else if (sjinfo->semi_can_btree)	/* 不应发生 */
				elog(ERROR, "could not find ordering operator for equality operator %u",
					 in_oper);

			if (sjinfo->semi_can_hash)
			{
				/* 创建一个供 Agg 节点使用的 GROUP BY 列表 */
				Oid			eq_oper;
				SortGroupClause *groupcl;

				/*
				 * 获取供 Agg 节点使用的可哈希等值操作符。通常它们与 IN 子句操作符相同，
				 * 但如果后者是跨类型操作符，那么等值操作符就是 IN 子句操作符 RHS 数据
				 * 类型对应的等值操作符。
				 */
				if (!get_compatible_hash_operators(in_oper, NULL, &eq_oper))
					elog(ERROR, "could not find compatible hash operator for operator %u",
						 in_oper);

				groupcl = makeNode(SortGroupClause);
				groupcl->tleSortGroupRef = assignSortGroupRef(tle, newtlist);
				groupcl->eqop = eq_oper;
				groupcl->sortop = sortop;
				groupcl->reverse_sort = false;
				groupcl->nulls_first = false;
				groupcl->hashable = true;
				groupClause = lappend(groupClause, groupcl);
			}
		}

		/*
		 * 构建 sortPathkeys 和 groupClause 完成。但如果并非所有子句都可排序，
		 * sortPathkeys 就是无效的。
		 */
		if (!sjinfo->semi_can_btree)
			sortPathkeys = NIL;

		/*
		 * 可能会出现所有 RHS 列都等于常量的情况。那种情况下我们得做些特殊处理
		 * 来唯一化，而这在现实世界中太不可能发生了，不值得费这个力气。因此，
		 * 如果没有找到需要唯一化的列，就直接放弃。
		 */
		if (sortPathkeys == NIL && groupClause == NIL)
		{
			MemoryContextSwitchTo(oldcontext);
			return NULL;
		}

		/* 将所需的目标列表转换回 PathTarget 形式 */
		unique_rel->reltarget = create_pathtarget(root, newtlist);
	}

	/* 基于输入关系的 pathlist 构建唯一路径 */
	create_final_unique_paths(root, rel, sortPathkeys, groupClause,
							  sjinfo, unique_rel);

	/* 基于输入关系的 partial_pathlist 构建唯一路径 */
	create_partial_unique_paths(root, rel, sortPathkeys, groupClause,
								sjinfo, unique_rel);

	/* 现在选择最优路径 */
	set_cheapest(unique_rel);

	/*
	 * 唯一关系不应有任何部分路径；否则，我们将无法正确保证唯一性。
	 */
	Assert(unique_rel->partial_pathlist == NIL);

	/* 缓存结果 */
	rel->unique_rel = unique_rel;
	rel->unique_pathkeys = sortPathkeys;
	rel->unique_groupclause = groupClause;

	MemoryContextSwitchTo(oldcontext);

	return unique_rel;
}

/*
 * create_final_unique_paths
 *    基于 "input_rel" 的 pathlist 在 "unique_rel" 中创建唯一路径
 */
static void
create_final_unique_paths(PlannerInfo *root, RelOptInfo *input_rel,
						  List *sortPathkeys, List *groupClause,
						  SpecialJoinInfo *sjinfo, RelOptInfo *unique_rel)
{
	Path	   *cheapest_input_path = input_rel->cheapest_total_path;

	/* 估算输出行数 */
	unique_rel->rows = estimate_num_groups(root,
										   sjinfo->semi_rhs_exprs,
										   cheapest_input_path->rows,
										   NULL,
										   NULL);

	/* 如果可能，考虑基于排序的实现。 */
	if (sjinfo->semi_can_btree)
	{
		ListCell   *lc;

		/*
		 * 使用任何可用的适当排序路径作为输入，并考虑对总代价最低的路径进行排序，
		 * 以及对具有预排序键的所有路径执行增量排序。
		 *
		 * 为了节省规划时间，我们忽略参数化输入路径，除非它们是总代价最低的路径。
		 */
		foreach(lc, input_rel->pathlist)
		{
			Path	   *input_path = (Path *) lfirst(lc);
			Path	   *path;
			bool		is_sorted;
			int			presorted_keys;

			/*
			 * 忽略不是总代价最低路径的参数化路径。
			 */
			if (input_path->param_info &&
				input_path != cheapest_input_path)
				continue;

			is_sorted = pathkeys_count_contained_in(sortPathkeys,
													input_path->pathkeys,
													&presorted_keys);

			/*
			 * 忽略既未适当排序也未部分排序的路径，除非它们是总代价最低的路径
			 * （当增量排序已禁用时，无需处理具有预排序键的路径）。
			 */
			if (!is_sorted && input_path != cheapest_input_path &&
				(presorted_keys == 0 || !enable_incremental_sort))
				continue;

			/*
			 * 创建一个独立的 ProjectionPath，以防需要 Result 节点。
			 */
			path = (Path *) create_projection_path(root,
												   unique_rel,
												   input_path,
												   unique_rel->reltarget);

			if (!is_sorted)
			{
				/*
				 * 我们无需同时考虑排序和增量排序。如果没有预排序键就执行排序，如果
				 * 存在预排序键就执行增量排序。
				 */
				if (presorted_keys == 0 || !enable_incremental_sort)
					path = (Path *) create_sort_path(root,
													 unique_rel,
													 path,
													 sortPathkeys,
													 -1.0);
				else
					path = (Path *) create_incremental_sort_path(root,
																 unique_rel,
																 path,
																 sortPathkeys,
																 presorted_keys,
																 -1.0);
			}

			path = (Path *) create_unique_path(root, unique_rel, path,
											   list_length(sortPathkeys),
											   unique_rel->rows);

			add_path(unique_rel, path);
		}
	}

	/* 如果可能，考虑基于哈希的实现。 */
	if (sjinfo->semi_can_hash)
	{
		Path	   *path;

		/*
		 * 创建一个独立的 ProjectionPath，以防需要 Result 节点。
		 */
		path = (Path *) create_projection_path(root,
											   unique_rel,
											   cheapest_input_path,
											   unique_rel->reltarget);

		path = (Path *) create_agg_path(root,
										unique_rel,
										path,
										cheapest_input_path->pathtarget,
										AGG_HASHED,
										AGGSPLIT_SIMPLE,
										groupClause,
										NIL,
										NULL,
										unique_rel->rows);

		add_path(unique_rel, path);
	}
}

/*
 * create_partial_unique_paths
 *    基于 "input_rel" 的 partial_pathlist 在 "unique_rel" 中创建唯一路径
 */
static void
create_partial_unique_paths(PlannerInfo *root, RelOptInfo *input_rel,
							List *sortPathkeys, List *groupClause,
							SpecialJoinInfo *sjinfo, RelOptInfo *unique_rel)
{
	RelOptInfo *partial_unique_rel;
	Path	   *cheapest_partial_path;

	/* 当输入关系中没有部分路径时无需执行任何操作 */
	if (!input_rel->consider_parallel || input_rel->partial_pathlist == NIL)
		return;

	/*
	 * 如果目标列表中有任何并行受限的内容，则无需执行任何操作。
	 */
	if (!is_parallel_safe(root, (Node *) unique_rel->reltarget->exprs))
		return;

	cheapest_partial_path = linitial(input_rel->partial_pathlist);

	partial_unique_rel = makeNode(RelOptInfo);
	memcpy(partial_unique_rel, input_rel, sizeof(RelOptInfo));

	/*
	 * 清除路径信息
	 */
	partial_unique_rel->pathlist = NIL;
	partial_unique_rel->ppilist = NIL;
	partial_unique_rel->partial_pathlist = NIL;
	partial_unique_rel->cheapest_startup_path = NULL;
	partial_unique_rel->cheapest_total_path = NULL;
	partial_unique_rel->cheapest_parameterized_paths = NIL;

	/* 估算输出行数 */
	partial_unique_rel->rows = estimate_num_groups(root,
												   sjinfo->semi_rhs_exprs,
												   cheapest_partial_path->rows,
												   NULL,
												   NULL);
	partial_unique_rel->reltarget = unique_rel->reltarget;

	/* 如果可能，考虑基于排序的实现。 */
	if (sjinfo->semi_can_btree)
	{
		ListCell   *lc;

		/*
		 * 使用任何可用的适当排序路径作为输入，并考虑对最低代价部分路径进行排序，
		 * 以及对具有预排序键的所有路径执行增量排序。
		 */
		foreach(lc, input_rel->partial_pathlist)
		{
			Path	   *input_path = (Path *) lfirst(lc);
			Path	   *path;
			bool		is_sorted;
			int			presorted_keys;

			is_sorted = pathkeys_count_contained_in(sortPathkeys,
													input_path->pathkeys,
													&presorted_keys);

			/*
			 * 忽略既未适当排序也未部分排序的路径，除非它们是最低代价部分路径
			 * （当增量排序已禁用时，无需处理具有预排序键的路径）。
			 */
			if (!is_sorted && input_path != cheapest_partial_path &&
				(presorted_keys == 0 || !enable_incremental_sort))
				continue;

			/*
			 * 创建一个独立的 ProjectionPath，以防需要 Result 节点。
			 */
			path = (Path *) create_projection_path(root,
												   partial_unique_rel,
												   input_path,
												   partial_unique_rel->reltarget);

			if (!is_sorted)
			{
				/*
				 * 我们无需同时考虑排序和增量排序。如果没有预排序键就执行排序，如果
				 * 存在预排序键就执行增量排序。
				 */
				if (presorted_keys == 0 || !enable_incremental_sort)
					path = (Path *) create_sort_path(root,
													 partial_unique_rel,
													 path,
													 sortPathkeys,
													 -1.0);
				else
					path = (Path *) create_incremental_sort_path(root,
																 partial_unique_rel,
																 path,
																 sortPathkeys,
																 presorted_keys,
																 -1.0);
			}

			path = (Path *) create_unique_path(root, partial_unique_rel, path,
											   list_length(sortPathkeys),
											   partial_unique_rel->rows);

			add_partial_path(partial_unique_rel, path);
		}
	}

	/* 如果可能，考虑基于哈希的实现。 */
	if (sjinfo->semi_can_hash)
	{
		Path	   *path;

		/*
		 * 创建一个独立的 ProjectionPath，以防需要 Result 节点。
		 */
		path = (Path *) create_projection_path(root,
											   partial_unique_rel,
											   cheapest_partial_path,
											   partial_unique_rel->reltarget);

		path = (Path *) create_agg_path(root,
										partial_unique_rel,
										path,
										cheapest_partial_path->pathtarget,
										AGG_HASHED,
										AGGSPLIT_SIMPLE,
										groupClause,
										NIL,
										NULL,
										partial_unique_rel->rows);

		add_partial_path(partial_unique_rel, path);
	}

	if (partial_unique_rel->partial_pathlist != NIL)
	{
		generate_useful_gather_paths(root, partial_unique_rel, true);
		set_cheapest(partial_unique_rel);

		/*
		 * 最后，创建用于对最终结果唯一化的路径。此步骤用于移除因合并来自并行
		 * 工作进程的行而产生的任何重复项。
		 */
		create_final_unique_paths(root, partial_unique_rel,
								  sortPathkeys, groupClause,
								  sjinfo, unique_rel);
	}
}

/*
 * 为某个 subroot 选择一个唯一名称。
 *
 * 会修改 glob->subplanNames 以跟踪已使用的名称。
 */
char *
choose_plan_name(PlannerGlobal *glob, const char *name, bool always_number)
{
	unsigned	n;

	/*
	 * 如果不需要数字后缀，则搜索此前分配的名称列表以查找匹配项。如果未找到，
	 * 则可以不经修改直接使用提供的名称。
	 */
	if (!always_number)
	{
		bool		found = false;

		foreach_ptr(char, subplan_name, glob->subplanNames)
		{
			if (strcmp(subplan_name, name) == 0)
			{
				found = true;
				break;
			}
		}

		if (!found)
		{
			/* 此处使用 pstrdup 只是为了避免去掉 const 限定符 */
			char	   *chosen_name = pstrdup(name);

			glob->subplanNames = lappend(glob->subplanNames, chosen_name);
			return chosen_name;
		}
	}

	/*
	 * 如果需要数字后缀，或者不带后缀的名称已被使用，则循环直到找到能生成
	 * 新名称的正整数。
	 */
	for (n = 1; true; ++n)
	{
		char	   *proposed_name = psprintf("%s_%u", name, n);
		bool		found = false;

		foreach_ptr(char, subplan_name, glob->subplanNames)
		{
			if (strcmp(subplan_name, proposed_name) == 0)
			{
				found = true;
				break;
			}
		}

		if (!found)
		{
			glob->subplanNames = lappend(glob->subplanNames, proposed_name);
			return proposed_name;
		}

		pfree(proposed_name);
	}
}
