/*-------------------------------------------------------------------------
 *
 * costsize.c
 * 	  用于计算（并设置）关系大小与路径代价值的例程
 *
 * 路径代价按以下基本参数确立的任意单位计量：
 *
 * 	seq_page_cost		顺序获取一个页的代价
 * 	random_page_cost	非顺序获取一个页的代价
 * 	cpu_tuple_cost		处理一个元组的典型 CPU 时间代价
 * 	cpu_index_tuple_cost  处理一个索引元组的典型 CPU 时间代价
 * 	cpu_operator_cost	执行一个操作符或函数的 CPU 时间代价
 * 	parallel_tuple_cost 将元组从工作进程传递到领导后端进程的 CPU 时间代价
 * 	parallel_setup_cost 为并行化建立共享内存的代价
 *
 * 我们预期内核通常会执行一定程度的预读优化；
 * 这一点加上寻道代价，意味着 seq_page_cost 通常远小于 random_page_cost。
 * （不过，如果数据库完全缓存在 RAM 中，将二者设为相等是合理的。）
 *
 * 我们还使用粗略估算值 "effective_cache_size" 来表示 Postgres 加
 * 操作系统级磁盘缓存中的磁盘页数量。（我们不能简单地为此使用
 * NBuffers，因为那样会忽略内核磁盘缓存的影响。）
 *
 * 显然，将这些值取为常量过于简化，但即便在这一细粒度下，
 * 想要获得有用的估算值也已经相当困难。注意所有这些参数都是
 * 用户可设置的，以防默认值对特定平台偏差过大。
 *
 * seq_page_cost 和 random_page_cost 也可以针对单个表空间进行覆盖，
 * 以防某些数据位于高速磁盘而另一些数据位于慢速磁盘。
 * 按表空间的覆盖从不适用于临时工作文件，例如外部排序或溢出
 * work_mem 的物化节点。
 *
 * 我们为每条路径计算两个独立的代价：
 * 		total_cost: 获取所有元组的估算总代价
 * 		startup_cost: 在获取第一个元组之前消耗的代价
 * 在某些场景下，例如存在 LIMIT 或正在实现 EXISTS(...) 子查询时，
 * 无需获取路径结果的全部元组。调用方可以通过在 startup_cost 与
 * total_cost 之间插值来估算获取部分结果的代价。具体公式为：
 * 		actual_cost = startup_cost +
 * 			(total_cost - startup_cost) * tuples_to_fetch / path->rows;
 * 注意，基关系的行数（以及推而广之，位于 LIMIT 节点之下的计划节点的
 * plan_rows）是在不考虑任何 LIMIT 的情况下设置的，以便该公式能够
 * 正常工作。（注意：虽然对于普通关系 path->rows 永远不为零，
 * 但对于可证明为空的关系的路径，它可能为零，因此要注意除零问题。）
 * LIMIT 作为顶层计划节点应用。
 *
 * 每条路径都存储位于计划树中该点及以下已禁用节点的总数。
 * 这被视为代价的一个组成部分，已禁用节点数较少的路径应当比
 * 已禁用节点数较多的路径更便宜。当用户设置了类似 enable_seqscan=false
 * 的 GUC 时，会出现已禁用节点。我们未必能在计划树的每个部分都
 * 遵守此类设置，但希望在尽可能多的部分遵守它。更简单的方案
 * （例如在此存储布尔值而非计数）无法做到这一点。我们过去曾通过
 * 向 startup_cost 添加一个大常量来禁用节点，但那会在其他方面扭曲规划。
 *
 * 主要出于历史原因，本模块中的大多数例程仅使用传入的结果 Path
 * 来存储其输出（rows、startup_cost 和 total_cost）。它们所需的
 * 所有输入数据都作为独立参数传入，尽管其中大部分可以从 Path 中提取。
 * cost_XXXjoin() 例程是个例外，它们期望传入的 XXXPath 的所有其他字段
 * 均已填好；类似地，cost_index() 假定传入的 IndexPath 除输出值外
 * 均已有效。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/path/costsize.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include <limits.h>
#include <math.h>

#include "access/amapi.h"
#include "access/htup_details.h"
#include "access/tsmapi.h"
#include "executor/executor.h"
#include "executor/nodeAgg.h"
#include "executor/nodeHash.h"
#include "executor/nodeMemoize.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "nodes/tidbitmap.h"
#include "optimizer/clauses.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/placeholder.h"
#include "optimizer/plancat.h"
#include "optimizer/restrictinfo.h"
#include "parser/parsetree.h"
#include "utils/lsyscache.h"
#include "utils/selfuncs.h"
#include "utils/spccache.h"
#include "utils/tuplesort.h"


#define LOG2(x)  (log(x) / 0.693147180559945)

/*
 * Append 和 MergeAppend 节点的开销低于某些其他使用 cpu_tuple_cost
 * 的操作；这里不新增独立的 GUC，而是以 cpu_tuple_cost 乘以该值来
 * 估算每元组代价。
 */
#define APPEND_CPU_COST_MULTIPLIER 0.5

/*
 * 行数估算的最大值。我们将行数估算上限设为此值，以确保基于这些估算值
 * 计算的代价保持在 double 可表示的范围内。面对无穷大或 NaN 代价值，
 * add_path() 无法正常运作。
 */
#define MAXIMUM_ROWCOUNT 1e100

double		seq_page_cost = DEFAULT_SEQ_PAGE_COST;
double		random_page_cost = DEFAULT_RANDOM_PAGE_COST;
double		cpu_tuple_cost = DEFAULT_CPU_TUPLE_COST;
double		cpu_index_tuple_cost = DEFAULT_CPU_INDEX_TUPLE_COST;
double		cpu_operator_cost = DEFAULT_CPU_OPERATOR_COST;
double		parallel_tuple_cost = DEFAULT_PARALLEL_TUPLE_COST;
double		parallel_setup_cost = DEFAULT_PARALLEL_SETUP_COST;
double		recursive_worktable_factor = DEFAULT_RECURSIVE_WORKTABLE_FACTOR;

int			effective_cache_size = DEFAULT_EFFECTIVE_CACHE_SIZE;

Cost		disable_cost = 1.0e10;

int			max_parallel_workers_per_gather = 2;

bool		enable_seqscan = true;
bool		enable_indexscan = true;
bool		enable_indexonlyscan = true;
bool		enable_bitmapscan = true;
bool		enable_tidscan = true;
bool		enable_sort = true;
bool		enable_incremental_sort = true;
bool		enable_hashagg = true;
bool		enable_nestloop = true;
bool		enable_material = true;
bool		enable_memoize = true;
bool		enable_mergejoin = true;
bool		enable_hashjoin = true;
bool		enable_gathermerge = true;
bool		enable_partitionwise_join = false;
bool		enable_partitionwise_aggregate = false;
bool		enable_parallel_append = true;
bool		enable_parallel_hash = true;
bool		enable_partition_pruning = true;
bool		enable_presorted_aggregate = true;
bool		enable_async_append = true;

typedef struct
{
	PlannerInfo *root;
	QualCost	total;
} cost_qual_eval_context;

static List *extract_nonindex_conditions(List *qual_clauses, List *indexclauses);
static MergeScanSelCache *cached_scansel(PlannerInfo *root,
										 RestrictInfo *rinfo,
										 PathKey *pathkey);
static void cost_rescan(PlannerInfo *root, Path *path,
						Cost *rescan_startup_cost, Cost *rescan_total_cost);
static bool cost_qual_eval_walker(Node *node, cost_qual_eval_context *context);
static void get_restriction_qual_cost(PlannerInfo *root, RelOptInfo *baserel,
									  ParamPathInfo *param_info,
									  QualCost *qpqual_cost);
static bool has_indexed_join_quals(NestPath *path);
static double approx_tuple_count(PlannerInfo *root, JoinPath *path,
								 List *quals);
static double calc_joinrel_size_estimate(PlannerInfo *root,
										 RelOptInfo *joinrel,
										 RelOptInfo *outer_rel,
										 RelOptInfo *inner_rel,
										 double outer_rows,
										 double inner_rows,
										 SpecialJoinInfo *sjinfo,
										 List *restrictlist);
static Selectivity get_foreign_key_join_selectivity(PlannerInfo *root,
													Relids outer_relids,
													Relids inner_relids,
													SpecialJoinInfo *sjinfo,
													List **restrictlist);
static Cost append_nonpartial_cost(List *subpaths, int numpaths,
								   int parallel_workers);
static void set_rel_width(PlannerInfo *root, RelOptInfo *rel);
static int32 get_expr_width(PlannerInfo *root, const Node *expr);
static double relation_byte_size(double tuples, int width);
static double page_size(double tuples, int width);
static double get_parallel_divisor(Path *path);


/*
 * clamp_row_est
 * 		将行数估算值强制限制在合理范围内。
 */
double
clamp_row_est(double nrows)
{
	/*
	 * 避免无穷大和 NaN 的行数估算。由此类值推导出的代价将毫无用处。
	 * 同时强制估算值至少为一行，以使 explain 输出更好看，并避免代价
	 * 插值时可能出现的除零错误。也将其取整为整数。
	 */
	if (nrows > MAXIMUM_ROWCOUNT || isnan(nrows))
		nrows = MAXIMUM_ROWCOUNT;
	else if (nrows <= 1.0)
		nrows = 1.0;
	else
		nrows = rint(nrows);

	return nrows;
}

/*
 * clamp_width_est
 * 		将元组宽度估算值强制限制在合理范围内。
 *
 * 规划器将数据类型宽度和元组宽度估算值表示为 int32。
 * 在将列宽估算值相加以生成元组宽度估算值时，边缘情况下可能发生
 * 整数溢出。为确保行为合理，我们以 int64 算术累加，然后应用此例程
 * 将结果限制在 int32 范围内。
 */
int32
clamp_width_est(int64 tuple_width)
{
	/*
	 * 任何超过 MaxAllocSize 的值显然是虚假的，因为我们无法创建
	 * 那么大的元组。
	 */
	if (tuple_width > MaxAllocSize)
		return (int32) MaxAllocSize;

	/*
	 * 与 clamp_row_est 不同，这里我们只是通过 Assert 断言该值不为负，
	 * 而不是掩盖此类错误。
	 */
	Assert(tuple_width >= 0);

	return (int32) tuple_width;
}


/*
 * cost_seqscan
 * 	  确定并返回顺序扫描一个关系的代价。
 *
 * "baserel" 是待扫描的关系
 * "param_info" 在参数化路径下为 ParamPathInfo，否则为 NULL
 */
void
cost_seqscan(Path *path, PlannerInfo *root,
			 RelOptInfo *baserel, ParamPathInfo *param_info)
{
	Cost		startup_cost = 0;
	Cost		cpu_run_cost;
	Cost		disk_run_cost;
	double		spc_seq_page_cost;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	uint64		enable_mask = PGS_SEQSCAN;

	/* 只应应用于基关系 */
	Assert(baserel->relid > 0);
	Assert(baserel->rtekind == RTE_RELATION);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	/* 获取包含该表的表空间的估算页代价 */
	get_tablespace_page_costs(baserel->reltablespace,
							  NULL,
							  &spc_seq_page_cost);

	/*
	 * 磁盘代价
	 */
	disk_run_cost = spc_seq_page_cost * baserel->pages;

	/* CPU 代价 */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	startup_cost += qpqual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + qpqual_cost.per_tuple;
	cpu_run_cost = cpu_per_tuple * baserel->tuples;
	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->pathtarget->cost.startup;
	cpu_run_cost += path->pathtarget->cost.per_tuple * path->rows;

	/* 如果使用了并行，则调整代价计算。 */
	if (path->parallel_workers > 0)
	{
		double		parallel_divisor = get_parallel_divisor(path);

		/* CPU 代价在所有工作进程之间分摊。 */
		cpu_run_cost /= parallel_divisor;

		/*
		 * 或许可以分摊一部分 I/O 代价，但大概不多，因为大多数操作系统
		 * 已经进行了激进的预取。目前我们假定磁盘运行代价完全无法分摊。
		 */

		/*
		 * 对于并行计划，行数需要表示每个工作进程处理的元组数。
		 */
		path->rows = clamp_row_est(path->rows / parallel_divisor);
	}
	else
		enable_mask |= PGS_CONSIDER_NONPARTIAL;

	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) == enable_mask ? 0 : 1;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + cpu_run_cost + disk_run_cost;
}

/*
 * cost_samplescan
 * 	  确定并返回使用采样扫描一个关系的代价。
 *
 * "baserel" 是待扫描的关系
 * "param_info" 在参数化路径下为 ParamPathInfo，否则为 NULL
 */
void
cost_samplescan(Path *path, PlannerInfo *root,
				RelOptInfo *baserel, ParamPathInfo *param_info)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	RangeTblEntry *rte;
	TableSampleClause *tsc;
	TsmRoutine *tsm;
	double		spc_seq_page_cost,
				spc_random_page_cost,
				spc_page_cost;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	uint64		enable_mask = 0;

	/* 只应应用于包含 tablesample 子句的基关系 */
	Assert(baserel->relid > 0);
	rte = planner_rt_fetch(baserel->relid, root);
	Assert(rte->rtekind == RTE_RELATION);
	tsc = rte->tablesample;
	Assert(tsc != NULL);
	tsm = GetTsmRoutine(tsc->tsmhandler);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	/* 获取包含该表的表空间的估算页代价 */
	get_tablespace_page_costs(baserel->reltablespace,
							  &spc_random_page_cost,
							  &spc_seq_page_cost);

	/* 如果使用了 NextSampleBlock，假定为随机访问，否则为顺序访问 */
	spc_page_cost = (tsm->NextSampleBlock != NULL) ?
		spc_random_page_cost : spc_seq_page_cost;

	/*
	 * 磁盘代价（回想一下，baserel->pages 已被设置为采样方法将要
	 * 访问的页数）
	 */
	run_cost += spc_page_cost * baserel->pages;

	/*
	 * CPU 代价（回想一下，baserel->tuples 已被设置为采样方法将要
	 * 选择的元组数）。注意我们忽略了 TABLESAMPLE 参数表达式的执行代价；
	 * 它们在每次扫描中仅求值一次，且在大多数用法下很可能是简单的常量。
	 * 我们也不对采样方法内部可能执行的计算计费。
	 */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	startup_cost += qpqual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + qpqual_cost.per_tuple;
	run_cost += cpu_per_tuple * baserel->tuples;
	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->pathtarget->cost.startup;
	run_cost += path->pathtarget->cost.per_tuple * path->rows;

	if (path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;

	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) == enable_mask ? 0 : 1;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_gather
 * 	  确定并返回汇总（gather）路径的代价。
 *
 * "rel" 是待操作的关系
 * "param_info" 在参数化路径下为 ParamPathInfo，否则为 NULL
 * "rows" 可用于指向一个行数估算值；若非 NULL，它将同时覆盖 "rel" 和
 * "param_info"。这在路径并不精确对应任何特定 RelOptInfo 时非常有用。
 */
void
cost_gather(GatherPath *path, PlannerInfo *root,
			RelOptInfo *rel, ParamPathInfo *param_info,
			double *rows)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;

	/* 用正确的行数估算标记路径 */
	if (rows)
		path->path.rows = *rows;
	else if (param_info)
		path->path.rows = param_info->ppi_rows;
	else
		path->path.rows = rel->rows;

	startup_cost = path->subpath->startup_cost;

	run_cost = path->subpath->total_cost - path->subpath->startup_cost;

	/* 并行建立与通信代价。 */
	startup_cost += parallel_setup_cost;
	run_cost += parallel_tuple_cost * path->path.rows;

	path->path.disabled_nodes = path->subpath->disabled_nodes
		+ ((rel->pgs_mask & PGS_GATHER) != 0 ? 0 : 1);
	path->path.startup_cost = startup_cost;
	path->path.total_cost = (startup_cost + run_cost);
}

/*
 * cost_gather_merge
 * 	  确定并返回归并汇总（gather merge）路径的代价。
 *
 * GatherMerge 使用一个堆来归并多个预排序的输入流，该堆在任意给定时刻
 * 都保存来自每个流的下一个元组。如果存在 N 个流，启动时大约需要
 * N*log2(N) 次元组比较来构建堆，此后对于每个输出元组，大约需要
 * log2(N) 次比较来用同一流的下一个元组替换堆顶条目。
 */
void
cost_gather_merge(GatherMergePath *path, PlannerInfo *root,
				  RelOptInfo *rel, ParamPathInfo *param_info,
				  int input_disabled_nodes,
				  Cost input_startup_cost, Cost input_total_cost,
				  double *rows)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	Cost		comparison_cost;
	double		N;
	double		logN;

	/* 用正确的行数估算标记路径 */
	if (rows)
		path->path.rows = *rows;
	else if (param_info)
		path->path.rows = param_info->ppi_rows;
	else
		path->path.rows = rel->rows;

	/*
	 * 将工作进程数加一以计入领导进程。这可能过于宽泛，因为典型情况下
	 * 领导进程做的工作会少于其他工作进程，但目前先这样处理。
	 */
	Assert(path->num_workers > 0);
	N = (double) path->num_workers + 1;
	logN = LOG2(N);

	/* 假定的每次元组比较代价 */
	comparison_cost = 2.0 * cpu_operator_cost;

	/* 堆创建代价 */
	startup_cost += comparison_cost * N * logN;

	/* 每元组堆维护代价 */
	run_cost += path->path.rows * comparison_cost * logN;

	/* 与 cost_merge_append 类似的小额堆管理代价 */
	run_cost += cpu_operator_cost * path->path.rows;

	/*
	 * 并行建立与通信代价。与 Gather 不同，Gather Merge 要求我们阻塞直到
	 * 每个工作进程都有可用元组，因此我们相比 Gather 略微上调 IPC 代价。
	 * 由于没有更好的办法，这里额外收取 5%。
	 */
	startup_cost += parallel_setup_cost;
	run_cost += parallel_tuple_cost * path->path.rows * 1.05;

	path->path.disabled_nodes = path->subpath->disabled_nodes
		+ ((rel->pgs_mask & PGS_GATHER_MERGE) != 0 ? 0 : 1);
	path->path.startup_cost = startup_cost + input_startup_cost;
	path->path.total_cost = (startup_cost + run_cost + input_total_cost);
}

/*
 * cost_index
 * 	  确定并返回使用索引扫描一个关系的代价。
 *
 * "path" 描述待考察的索引扫描，除本例程要设置的字段外均已填好
 * "loop_count" 是用于纳入缓存行为估算的索引扫描重复次数
 *
 * 除 rows、startup_cost 和 total_cost 外，cost_index() 还会设置路径的
 * indextotalcost 和 indexselectivity 字段。若该 IndexPath 用于
 * BitmapIndexScan，则需要这些值。
 *
 * 注意：path->indexquals 必须仅包含可用作索引约束的子句。作为 qpquals
 * 求值的任何附加过滤条件可能会减少返回的元组数，但不会减少我们必须
 * 从表中获取的元组数，因此不会降低扫描代价。
 */
void
cost_index(IndexPath *path, PlannerInfo *root, double loop_count,
		   bool partial_path)
{
	IndexOptInfo *index = path->indexinfo;
	RelOptInfo *baserel = index->rel;
	bool		indexonly = (path->path.pathtype == T_IndexOnlyScan);
	amcostestimate_function amcostestimate;
	List	   *qpquals;
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	Cost		cpu_run_cost = 0;
	Cost		indexStartupCost;
	Cost		indexTotalCost;
	Selectivity indexSelectivity;
	double		indexCorrelation,
				csquared;
	double		spc_seq_page_cost,
				spc_random_page_cost;
	Cost		min_IO_cost,
				max_IO_cost;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	double		tuples_fetched;
	double		pages_fetched;
	double		rand_heap_pages;
	double		index_pages;
	uint64		enable_mask;

	/* 只应应用于基关系 */
	Assert(IsA(baserel, RelOptInfo) &&
		   IsA(index, IndexOptInfo));
	Assert(baserel->relid > 0);
	Assert(baserel->rtekind == RTE_RELATION);

	/*
	 * 用正确的行数估算标记路径，并识别哪些过滤条件需要作为 qpquals 强制执行。
	 * 我们无需检查任何由索引谓词蕴含的过滤条件，因此可以使用 indrestrictinfo
	 * 而非 baserestrictinfo 作为该关系的相关约束子句列表。
	 */
	if (path->path.param_info)
	{
		path->path.rows = path->path.param_info->ppi_rows;
		/* qpquals 来自该关系的约束子句和 ppi_clauses */
		qpquals = list_concat(extract_nonindex_conditions(path->indexinfo->indrestrictinfo,
														  path->indexclauses),
							  extract_nonindex_conditions(path->path.param_info->ppi_clauses,
														  path->indexclauses));
	}
	else
	{
		path->path.rows = baserel->rows;
		/* qpquals 仅来自该关系的约束子句 */
		qpquals = extract_nonindex_conditions(path->indexinfo->indrestrictinfo,
											  path->indexclauses);
	}

	/* 此扫描类型是否被禁用？ */
	enable_mask = (indexonly ? PGS_INDEXONLYSCAN : PGS_INDEXSCAN)
		| (partial_path ? 0 : PGS_CONSIDER_NONPARTIAL);
	path->path.disabled_nodes =
		(baserel->pgs_mask & enable_mask) == enable_mask ? 0 : 1;

	/*
	 * 调用特定于索引访问方法的代码来估算扫描索引的处理代价，以及索引的
	 * 选择率（即我们需要检索的主表元组比例）和它与主表元组顺序的相关性。
	 * 这里需要类型转换，因为 pathnodes.h 为避免包含 amapi.h 而使用了弱函数类型。
	 */
	amcostestimate = (amcostestimate_function) index->amcostestimate;
	amcostestimate(root, path, loop_count,
				   &indexStartupCost, &indexTotalCost,
				   &indexSelectivity, &indexCorrelation,
				   &index_pages);

	/*
	 * 保存 amcostestimate 的结果，以备位图扫描规划使用。我们无需保存
	 * indexStartupCost 或 indexCorrelation，因为位图扫描不关心这两者。
	 */
	path->indextotalcost = indexTotalCost;
	path->indexselectivity = indexSelectivity;

	/* 访问索引本身的所有代价均包含在此处 */
	startup_cost += indexStartupCost;
	run_cost += indexTotalCost - indexStartupCost;

	/* 估算获取的主表元组数 */
	tuples_fetched = clamp_row_est(indexSelectivity * baserel->tuples);

	/* 获取包含该表的表空间的估算页代价 */
	get_tablespace_page_costs(baserel->reltablespace,
							  &spc_random_page_cost,
							  &spc_seq_page_cost);

	/*----------
	 * 估算获取的主表页数，并计算 I/O 代价。
	 *
	 * 当索引顺序与表顺序不相关时，我们使用 Mackert 和 Lohman 提出的近似方法
	 * （详见 index_pages_fetched()）来计算获取的页数，然后对每个获取的页收取
	 * spc_random_page_cost。
	 *
	 * 当索引顺序与表顺序完全相关时（例如刚执行完 CLUSTER 后），获取的页数应
	 * 恰好为 selectivity * table_size。此外，除第一页外，其余均为顺序获取，
	 * 而非不相关情况下的随机获取。因此，如果页数大于 1，我们应该收取：
	 * 		spc_random_page_cost + (pages_fetched - 1) * spc_seq_page_cost
	 * 对于部分相关的索引，我们应该收取介于这两种估算之间的代价。目前我们
	 * 基于相关性的平方在这两个估算值之间进行线性插值（XXX 这是否合适？）。
	 *
	 * 如果是仅索引扫描，则对于可见性映射显示所有元组均可见的堆页，我们无需
	 * 获取它们。因此，相应减少估算的堆获取次数。我们采用整个堆中全部可见页的
	 * 实测比例，该比例对于本查询将要获取的堆子集可能并不特别贴切；但尚不清楚
	 * 如何做得更好。
	 * ----------
	 */
	if (loop_count > 1)
	{
		/*
		 * 对于重复索引扫描，不相关情况下的适当估算方法是：在 Mackert 和
		 * Lohman 公式中将获取的元组数按扫描次数等比例放大，以便估算所有扫描
		 * 获取的总页数；然后按比例分摊单次扫描的代价。这种情况下我们假定所有
		 * 获取都是随机访问。
		 */
		pages_fetched = index_pages_fetched(tuples_fetched * loop_count,
											baserel->pages,
											(double) index->pages,
											root);

		if (indexonly)
			pages_fetched = ceil(pages_fetched * (1.0 - baserel->allvisfrac));

		rand_heap_pages = pages_fetched;

		max_IO_cost = (pages_fetched * spc_random_page_cost) / loop_count;

		/*
		 * 在完全相关的情况下，每次扫描接触的页数为 selectivity * table_size，
		 * 我们可以在页级别使用 Mackert 和 Lohman 公式来估算跨扫描缓存节省了
		 * 多少工作量。不过我们仍假定所有获取都是随机的，这属于难以在不重复计算
		 * 缓存效应的前提下修正的高估。（但在大多数此类计划真正有吸引力的情况下，
		 * 反正每次扫描通常也只会获取一页，所以影响不大。）
		 */
		pages_fetched = ceil(indexSelectivity * (double) baserel->pages);

		pages_fetched = index_pages_fetched(pages_fetched * loop_count,
											baserel->pages,
											(double) index->pages,
											root);

		if (indexonly)
			pages_fetched = ceil(pages_fetched * (1.0 - baserel->allvisfrac));

		min_IO_cost = (pages_fetched * spc_random_page_cost) / loop_count;
	}
	else
	{
		/*
		 * 常规情况：应用 Mackert 和 Lohman 公式，然后在该结果与基于相关性
		 * 推导的结果之间进行插值。
		 */
		pages_fetched = index_pages_fetched(tuples_fetched,
											baserel->pages,
											(double) index->pages,
											root);

		if (indexonly)
			pages_fetched = ceil(pages_fetched * (1.0 - baserel->allvisfrac));

		rand_heap_pages = pages_fetched;

		/* max_IO_cost 对应完全不相关的情况 (csquared=0) */
		max_IO_cost = pages_fetched * spc_random_page_cost;

		/* min_IO_cost 对应完全相关的情况 (csquared=1) */
		pages_fetched = ceil(indexSelectivity * (double) baserel->pages);

		if (indexonly)
			pages_fetched = ceil(pages_fetched * (1.0 - baserel->allvisfrac));

		if (pages_fetched > 0)
		{
			min_IO_cost = spc_random_page_cost;
			if (pages_fetched > 1)
				min_IO_cost += (pages_fetched - 1) * spc_seq_page_cost;
		}
		else
			min_IO_cost = 0;
	}

	if (partial_path)
	{
		/*
		 * 对于仅索引扫描，根据获取的索引页数计算工作进程数；我们获取的堆页数
		 * 可能小到实际上排除了并行性，而这不是我们希望看到的。
		 */
		if (indexonly)
			rand_heap_pages = -1;

		/*
		 * 估算扫描索引所需的并行工作进程数。计算堆页数时考虑到并行扫描中
		 * 页是按随机顺序访问的，因此堆获取不会是顺序的。
		 */
		path->path.parallel_workers = compute_parallel_worker(baserel,
															  rand_heap_pages,
															  index_pages,
															  max_parallel_workers_per_gather);

		/*
		 * 如果无法为并行扫描分配工作进程则直接退出，因为此时该路径会被拒绝，
		 * 因此没有必要做额外的计算。
		 */
		if (path->path.parallel_workers <= 0)
			return;

		path->path.parallel_aware = true;
	}

	/*
	 * 现在基于估算的索引顺序相关性进行插值，以获取主表访问的总磁盘 I/O 代价。
	 */
	csquared = indexCorrelation * indexCorrelation;

	run_cost += max_IO_cost + csquared * (min_IO_cost - max_IO_cost);

	/*
	 * 估算每元组 CPU 代价。
	 *
	 * 这里我们需要的是 cpu_tuple_cost 加上必须作为 qpquals 求值的任何
	 * 过滤子句的求值代价。
	 */
	cost_qual_eval(&qpqual_cost, qpquals, root);

	startup_cost += qpqual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + qpqual_cost.per_tuple;

	cpu_run_cost += cpu_per_tuple * tuples_fetched;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->path.pathtarget->cost.startup;
	cpu_run_cost += path->path.pathtarget->cost.per_tuple * path->path.rows;

	/* 如果使用了并行，则调整代价计算。 */
	if (path->path.parallel_workers > 0)
	{
		double		parallel_divisor = get_parallel_divisor(&path->path);

		path->path.rows = clamp_row_est(path->path.rows / parallel_divisor);

		/* CPU 代价在所有工作进程之间分摊。 */
		cpu_run_cost /= parallel_divisor;
	}

	run_cost += cpu_run_cost;

	path->path.startup_cost = startup_cost;
	path->path.total_cost = startup_cost + run_cost;
}

/*
 * extract_nonindex_conditions
 *
 * 给定要在索引扫描中强制执行的过滤条件列表，提取那些必须作为 qpquals
 * 应用的条件（即索引机制不会处理它们）。这里我们仅检测某个过滤子句是否
 * 直接与某个 indexclause 冗余。如果选中了该索引路径，createplan.c 会更努力
 * 地去除冗余过滤条件；具体而言，它会检查过滤条件是否可被证明由 indexquals
 * 蕴含。但在现阶段似乎不值得耗费周期去纳入考虑，因为我们只是在估算过滤条件
 * 的求值代价。除此之外，此处逻辑必须与 create_indexscan_plan() 保持一致。
 *
 * qual_clauses 和返回值均为 RestrictInfo 列表。
 * indexclauses 是 IndexClause 列表。
 */
static List *
extract_nonindex_conditions(List *qual_clauses, List *indexclauses)
{
	List	   *result = NIL;
	ListCell   *lc;

	foreach(lc, qual_clauses)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, lc);

		if (rinfo->pseudoconstant)
			continue;			/* 这里可能会丢弃伪常量 */
		if (is_redundant_with_indexclauses(rinfo, indexclauses))
			continue;			/* 重复或推导自同一 EquivalenceClass */
		/* ... 跳过 createplan.c 将尝试的谓词证明 ... */
		result = lappend(result, rinfo);
	}
	return result;
}

/*
 * index_pages_fetched
 * 	  估算在考虑缓存效应后实际获取的页数。
 *
 * 我们使用 Mackert 和 Lohman 在 "Index Scans Using a Finite LRU Buffer:
 * A Validated I/O Model" (ACM Transactions on Database Systems, Vol. 14,
 * No. 3, September 1989, Pages 401-424) 中提出的近似方法。
 * Mackert 和 Lohman 近似公式认为获取的页数为：
 * 	PF =
 * 		min(2TNs/(2T+Ns), T)			当 T <= b 时
 * 		2TNs/(2T+Ns)					当 T > b 且 Ns <= 2Tb/(2T-b) 时
 * 		b + (Ns - 2Tb/(2T-b))*(T-b)/T	当 T > b 且 Ns > 2Tb/(2T-b) 时
 * 其中：
 * 		T = 表中的页数
 * 		N = 表中的元组数
 * 		s = 选择率 = 待扫描表的比例
 * 		b = 可用缓冲页数（这里计入内核空间）
 *
 * 我们假定 effective_cache_size 是整个查询可用的缓冲页总数，并将该空间
 * 按比例分摊给查询中的所有表以及当前正在考察的索引。（这忽略了查询所用的
 * 其他索引所需的空间，但因为我们不知道会使用哪些索引，所以无法很好地估算；
 * 而且无论如何，计入所有表很可能是高估，因为视连接计划而定，并非所有表
 * 都会并发扫描。）
 *
 * 乘积 Ns 是获取的元组数；我们直接传入该乘积，而不在此处计算。
 * "pages" 是正在考察的对象（索引或表）中的页数。
 * "index_pages" 是要加到表总空间上的量，由 make_one_rel 为我们计算得出。
 *
 * 要求调用方已确保 tuples_fetched 大于零且已取整为整数（参见 clamp_row_est）。
 * 结果同样将大于零且为整数。
 */
double
index_pages_fetched(double tuples_fetched, BlockNumber pages,
					double index_pages, PlannerInfo *root)
{
	double		pages_fetched;
	double		total_pages;
	double		T,
				b;

	/* T 是表中的页数，但不允许为零 */
	T = (pages > 1) ? (double) pages : 1.0;

	/* 计算假定参与竞争缓存空间的页数 */
	total_pages = root->total_table_pages + index_pages;
	total_pages = Max(total_pages, 1.0);
	Assert(T <= total_pages);

	/* b 是 effective_cache_size 按比例分配的份额 */
	b = (double) effective_cache_size * T / total_pages;

	/* 强制使其为正整数 */
	if (b <= 1.0)
		b = 1.0;
	else
		b = ceil(b);

	/* 这一部分是 Mackert 和 Lohman 公式 */
	if (T <= b)
	{
		pages_fetched =
			(2.0 * T * tuples_fetched) / (2.0 * T + tuples_fetched);
		if (pages_fetched >= T)
			pages_fetched = T;
		else
			pages_fetched = ceil(pages_fetched);
	}
	else
	{
		double		lim;

		lim = (2.0 * T * b) / (2.0 * T - b);
		if (tuples_fetched <= lim)
		{
			pages_fetched =
				(2.0 * T * tuples_fetched) / (2.0 * T + tuples_fetched);
		}
		else
		{
			pages_fetched =
				b + (tuples_fetched - lim) * (T - b) / T;
		}
		pages_fetched = ceil(pages_fetched);
	}
	return pages_fetched;
}

/*
 * get_indexpath_pages
 * 		确定位图索引路径中使用的索引总大小。
 *
 * 注意：如果同一个索引在位图树中使用了多次，我们会多次计数，这也许
 * 不对……但并不完全清楚，且检测重复项很困难，所以暂时忽略。
 */
static double
get_indexpath_pages(Path *bitmapqual)
{
	double		result = 0;
	ListCell   *l;

	if (IsA(bitmapqual, BitmapAndPath))
	{
		BitmapAndPath *apath = (BitmapAndPath *) bitmapqual;

		foreach(l, apath->bitmapquals)
		{
			result += get_indexpath_pages((Path *) lfirst(l));
		}
	}
	else if (IsA(bitmapqual, BitmapOrPath))
	{
		BitmapOrPath *opath = (BitmapOrPath *) bitmapqual;

		foreach(l, opath->bitmapquals)
		{
			result += get_indexpath_pages((Path *) lfirst(l));
		}
	}
	else if (IsA(bitmapqual, IndexPath))
	{
		IndexPath  *ipath = (IndexPath *) bitmapqual;

		result = (double) ipath->indexinfo->pages;
	}
	else
		elog(ERROR, "unrecognized node type: %d", nodeTag(bitmapqual));

	return result;
}

/*
 * cost_bitmap_heap_scan
 * 	  确定并返回使用位图"先索引后堆"计划扫描一个关系的代价。
 *
 * "baserel" 是待扫描的关系
 * "param_info" 在参数化路径下为 ParamPathInfo，否则为 NULL
 * "bitmapqual" 是由 IndexPath、BitmapAndPath 和 BitmapOrPath 组成的树
 * "loop_count" 是用于纳入缓存行为估算的索引扫描重复次数
 *
 * 注意：bitmapqual 中的组成 IndexPath 应已使用相同的 loop_count 计算过代价。
 */
void
cost_bitmap_heap_scan(Path *path, PlannerInfo *root, RelOptInfo *baserel,
					  ParamPathInfo *param_info,
					  Path *bitmapqual, double loop_count)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	Cost		indexTotalCost;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	Cost		cost_per_page;
	Cost		cpu_run_cost;
	double		tuples_fetched;
	double		pages_fetched;
	double		spc_seq_page_cost,
				spc_random_page_cost;
	double		T;
	uint64		enable_mask = PGS_BITMAPSCAN;

	/* 只应应用于基关系 */
	Assert(IsA(baserel, RelOptInfo));
	Assert(baserel->relid > 0);
	Assert(baserel->rtekind == RTE_RELATION);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	pages_fetched = compute_bitmap_pages(root, baserel, bitmapqual,
										 loop_count, &indexTotalCost,
										 &tuples_fetched);

	startup_cost += indexTotalCost;
	T = (baserel->pages > 1) ? (double) baserel->pages : 1.0;

	/* 获取包含该表的表空间的估算页代价 */
	get_tablespace_page_costs(baserel->reltablespace,
							  &spc_random_page_cost,
							  &spc_seq_page_cost);

	/*
	 * 对于少量页，我们应对每页收取 spc_random_page_cost；而如果正在读取
	 * 表的几乎所有页，则更适合对每页收取 spc_seq_page_cost。这一效应也是
	 * 非线性的。由于没有更好的办法，这里按如下方式插值以确定每页代价。
	 */
	if (pages_fetched >= 2.0)
		cost_per_page = spc_random_page_cost -
			(spc_random_page_cost - spc_seq_page_cost)
			* sqrt(pages_fetched / T);
	else
		cost_per_page = spc_random_page_cost;

	run_cost += pages_fetched * cost_per_page;

	/*
	 * 估算每元组 CPU 代价。
	 *
	 * 通常 indexquals 无需在每个元组上重新检查……但也并非总是如此，
	 * 尤其是在涉及的元组足够多导致位图变成有损（lossy）时。目前，
	 * 仅假定它们总是会被重新检查。这意味着我们对所有扫描子句收取全部费用。
	 */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	startup_cost += qpqual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + qpqual_cost.per_tuple;
	cpu_run_cost = cpu_per_tuple * tuples_fetched;

	/* 如果使用了并行，则调整代价计算。 */
	if (path->parallel_workers > 0)
	{
		double		parallel_divisor = get_parallel_divisor(path);

		/* CPU 代价在所有工作进程之间分摊。 */
		cpu_run_cost /= parallel_divisor;

		path->rows = clamp_row_est(path->rows / parallel_divisor);
	}
	else
		enable_mask |= PGS_CONSIDER_NONPARTIAL;


	run_cost += cpu_run_cost;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->pathtarget->cost.startup;
	run_cost += path->pathtarget->cost.per_tuple * path->rows;

	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) == enable_mask ? 0 : 1;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_bitmap_tree_node
 * 		从位图树节点（index/and/or）中提取代价和选择率
 */
void
cost_bitmap_tree_node(Path *path, Cost *cost, Selectivity *selec)
{
	if (IsA(path, IndexPath))
	{
		*cost = ((IndexPath *) path)->indextotalcost;
		*selec = ((IndexPath *) path)->indexselectivity;

		/*
		 * 对每个检索到的元组收取少量代价，以反映操作位图的开销。这主要是为了
		 * 确保位图扫描在检索单个元组时，看起来不会与索引扫描代价相同。
		 */
		*cost += 0.1 * cpu_operator_cost * path->rows;
	}
	else if (IsA(path, BitmapAndPath))
	{
		*cost = path->total_cost;
		*selec = ((BitmapAndPath *) path)->bitmapselectivity;
	}
	else if (IsA(path, BitmapOrPath))
	{
		*cost = path->total_cost;
		*selec = ((BitmapOrPath *) path)->bitmapselectivity;
	}
	else
	{
		elog(ERROR, "unrecognized node type: %d", nodeTag(path));
		*cost = *selec = 0;		/* 用于消除编译器警告 */
	}
}

/*
 * cost_bitmap_and_node
 * 		估算 BitmapAnd 节点的代价
 *
 * 注意这里仅考虑索引扫描和位图创建的代价，而不考虑最终的堆访问。
 * 从这个意义上说，该对象并非真正的 Path，但它具有足够多的类路径属性
 * （特别是代价），因此值得将其作为 Path 对待。不过，我们不去设置路径的
 * rows 字段。
 */
void
cost_bitmap_and_node(BitmapAndPath *path, PlannerInfo *root)
{
	Cost		totalCost;
	Selectivity selec;
	ListCell   *l;

	/*
	 * 我们在假定输入相互独立的前提下估算 AND 选择率。这可能经常是错的，
	 * 但我们没有足够信息做得更好。
	 *
	 * BitmapAnd 本身的运行时代价按每次所需的 tbm_intersect 收取 100 倍
	 * cpu_operator_cost。也许偏小了，但肯定过于简化了？
	 */
	totalCost = 0.0;
	selec = 1.0;
	foreach(l, path->bitmapquals)
	{
		Path	   *subpath = (Path *) lfirst(l);
		Cost		subCost;
		Selectivity subselec;

		cost_bitmap_tree_node(subpath, &subCost, &subselec);

		selec *= subselec;

		totalCost += subCost;
		if (l != list_head(path->bitmapquals))
			totalCost += 100.0 * cpu_operator_cost;
	}
	path->bitmapselectivity = selec;
	path->path.rows = 0;		/* 如上所述，未使用 */
	path->path.disabled_nodes = 0;
	path->path.startup_cost = totalCost;
	path->path.total_cost = totalCost;
}

/*
 * cost_bitmap_or_node
 * 		估算 BitmapOr 节点的代价
 *
 * 参见 cost_bitmap_and_node 的注释。
 */
void
cost_bitmap_or_node(BitmapOrPath *path, PlannerInfo *root)
{
	Cost		totalCost;
	Selectivity selec;
	ListCell   *l;

	/*
	 * 我们在假定输入互不重叠的前提下估算 OR 选择率，因为在 "x IN (list)"
	 * 类型的场景下通常确实如此。当然，最后我们会将其上限截断为 1.0。
	 *
	 * BitmapOr 本身的运行时代价按每次所需的 tbm_union 收取 100 倍
	 * cpu_operator_cost。也许偏小了，但肯定过于简化了？我们知道当输入为
	 * BitmapIndexScan 时，tbm_union 会被优化掉。
	 */
	totalCost = 0.0;
	selec = 0.0;
	foreach(l, path->bitmapquals)
	{
		Path	   *subpath = (Path *) lfirst(l);
		Cost		subCost;
		Selectivity subselec;

		cost_bitmap_tree_node(subpath, &subCost, &subselec);

		selec += subselec;

		totalCost += subCost;
		if (l != list_head(path->bitmapquals) &&
			!IsA(subpath, IndexPath))
			totalCost += 100.0 * cpu_operator_cost;
	}
	path->bitmapselectivity = Min(selec, 1.0);
	path->path.rows = 0;		/* 如上所述，未使用 */
	path->path.startup_cost = totalCost;
	path->path.total_cost = totalCost;
}

/*
 * cost_tidscan
 * 	  确定并返回使用 TID 扫描一个关系的代价。
 *
 * "baserel" 是待扫描的关系
 * "tidquals" 是可由 TID 检查的过滤条件列表
 * "param_info" 在参数化路径下为 ParamPathInfo，否则为 NULL
 */
void
cost_tidscan(Path *path, PlannerInfo *root,
			 RelOptInfo *baserel, List *tidquals, ParamPathInfo *param_info)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	QualCost	tid_qual_cost;
	double		ntuples;
	ListCell   *l;
	double		spc_random_page_cost;
	uint64		enable_mask = 0;

	/* 只应应用于基关系 */
	Assert(baserel->relid > 0);
	Assert(baserel->rtekind == RTE_RELATION);
	Assert(tidquals != NIL);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	/* 统计预期检索的元组数 */
	ntuples = 0;
	foreach(l, tidquals)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);
		Expr	   *qual = rinfo->clause;

		/*
		 * 对于 CurrentOfExpr 必须使用 TID 扫描；在其他任何情况下，
		 * 只有在允许 TID 扫描时才应生成 TID 扫描。此外，如果过滤条件是
		 * CurrentOfExpr，则应只有一个。
		 */
		Assert((baserel->pgs_mask & PGS_TIDSCAN) != 0 || IsA(qual, CurrentOfExpr));
		Assert(list_length(tidquals) == 1 || !IsA(qual, CurrentOfExpr));

		if (IsA(qual, ScalarArrayOpExpr))
		{
			/* 数组的每个元素产生 1 个元组 */
			ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) qual;
			Node	   *arraynode = (Node *) lsecond(saop->args);

			ntuples += estimate_array_length(root, arraynode);
		}
		else if (IsA(qual, CurrentOfExpr))
		{
			/* CURRENT OF 产生 1 个元组 */
			ntuples++;
		}
		else
		{
			/* 这只是 CTID = 某个值，计为 1 个元组 */
			ntuples++;
		}
	}

	/*
	 * TID 过滤条件表达式将计算一次，任何其他 baserestrict 过滤条件
	 * 则在每个检索到的元组上计算一次。
	 */
	cost_qual_eval(&tid_qual_cost, tidquals, root);

	/* 获取包含该表的表空间的估算页代价 */
	get_tablespace_page_costs(baserel->reltablespace,
							  &spc_random_page_cost,
							  NULL);

	/* 磁盘代价 --- 假定每个元组位于不同页上 */
	run_cost += spc_random_page_cost * ntuples;

	/* 添加扫描 CPU 代价 */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	/* XXX 目前我们假定 TID 过滤条件是 qpquals 的子集 */
	startup_cost += qpqual_cost.startup + tid_qual_cost.per_tuple;
	cpu_per_tuple = cpu_tuple_cost + qpqual_cost.per_tuple -
		tid_qual_cost.per_tuple;
	run_cost += cpu_per_tuple * ntuples;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->pathtarget->cost.startup;
	run_cost += path->pathtarget->cost.per_tuple * path->rows;

	/*
	 * 上方有断言验证我们仅在 baserel->pgs_mask 包含 PGS_TIDSCAN
	 * 或 TID 扫描是唯一合法路径时才到达此函数，因此这里只需要考虑
	 * PGS_CONSIDER_NONPARTIAL 的影响。
	 */
	if (path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) != enable_mask ? 1 : 0;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_tidrangescan
 * 	  确定并设置使用一定范围的 TID 扫描一个关系的 "path" 代价
 *
 * "baserel" 是待扫描的关系
 * "tidrangequals" 是可由 TID 检查的范围过滤条件列表
 * "param_info" 在参数化路径下为 ParamPathInfo，否则为 NULL
 */
void
cost_tidrangescan(Path *path, PlannerInfo *root,
				  RelOptInfo *baserel, List *tidrangequals,
				  ParamPathInfo *param_info)
{
	Selectivity selectivity;
	double		pages;
	Cost		startup_cost;
	Cost		cpu_run_cost;
	Cost		disk_run_cost;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	QualCost	tid_qual_cost;
	double		ntuples;
	double		nseqpages;
	double		spc_random_page_cost;
	double		spc_seq_page_cost;
	uint64		enable_mask = PGS_TIDSCAN;

	/* 只应应用于基关系 */
	Assert(baserel->relid > 0);
	Assert(baserel->rtekind == RTE_RELATION);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	/* 统计预期扫描的元组数和页数 */
	selectivity = clauselist_selectivity(root, tidrangequals, baserel->relid,
										 JOIN_INNER, NULL);
	pages = ceil(selectivity * baserel->pages);

	if (pages <= 0.0)
		pages = 1.0;

	/*
	 * 范围中的第一页需要一次随机寻道，但随后的每一页都只是正常的顺序页
	 * 读取。注意：让 TID 范围扫描的代价比等价的顺序扫描更高是可取的，
	 * 因为顺序扫描具有扫描同步等性能优势，除非 TID 范围扫描确实更优，
	 * 否则我们更倾向于选择顺序扫描。
	 */
	ntuples = selectivity * baserel->tuples;
	nseqpages = pages - 1.0;

	/*
	 * TID 过滤条件表达式将计算一次，任何其他 baserestrict 过滤条件
	 * 则在每个检索到的元组上计算一次。
	 */
	cost_qual_eval(&tid_qual_cost, tidrangequals, root);

	/* 获取包含该表的表空间的估算页代价 */
	get_tablespace_page_costs(baserel->reltablespace,
							  &spc_random_page_cost,
							  &spc_seq_page_cost);

	/* 磁盘代价；1 个随机页，其余为顺序页 */
	disk_run_cost = spc_random_page_cost + spc_seq_page_cost * nseqpages;

	/* 添加扫描 CPU 代价 */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	/*
	 * XXX 目前我们假定此时 TID 过滤条件是 qpquals 的子集；在创建计划时
	 * 它们会被移除（如果可能），因此我们从总 qpqual 代价中减去它们的代价。
	 * （如果 TID 过滤条件无法移除，这就是个错误，我们会略微低估 CPU 代价。）
	 */
	startup_cost = qpqual_cost.startup + tid_qual_cost.per_tuple;
	cpu_per_tuple = cpu_tuple_cost + qpqual_cost.per_tuple -
		tid_qual_cost.per_tuple;
	cpu_run_cost = cpu_per_tuple * ntuples;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->pathtarget->cost.startup;
	cpu_run_cost += path->pathtarget->cost.per_tuple * path->rows;

	/* 如果使用了并行，则调整代价计算。 */
	if (path->parallel_workers > 0)
	{
		double		parallel_divisor = get_parallel_divisor(path);

		/* CPU 代价在所有工作进程之间分摊。 */
		cpu_run_cost /= parallel_divisor;

		/*
		 * 对于并行计划，行数需要表示每个工作进程处理的元组数。
		 */
		path->rows = clamp_row_est(path->rows / parallel_divisor);
	}

	/*
	 * 当 PGS_TIDSCAN 未设置时，我们不应生成此类路径，但可能因
	 * PGS_CONSIDER_NONPARTIAL 而需要禁用该路径。
	 */
	Assert((baserel->pgs_mask & PGS_TIDSCAN) != 0);
	if (path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) != enable_mask ? 1 : 0;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + cpu_run_cost + disk_run_cost;
}

/*
 * cost_subqueryscan
 * 	  确定并返回扫描子查询 RTE 的代价。
 *
 * "baserel" 是待扫描的关系
 * "param_info" 在参数化路径下为 ParamPathInfo，否则为 NULL
 * "trivial_pathtarget" 在认为 pathtarget 平凡（trivial）时为 true。
 */
void
cost_subqueryscan(SubqueryScanPath *path, PlannerInfo *root,
				  RelOptInfo *baserel, ParamPathInfo *param_info,
				  bool trivial_pathtarget)
{
	Cost		startup_cost;
	Cost		run_cost;
	List	   *qpquals;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	uint64		enable_mask = 0;

	/* 只应应用于属于子查询的基关系 */
	Assert(baserel->relid > 0);
	Assert(baserel->rtekind == RTE_SUBQUERY);

	/*
	 * 我们将行数估算值计算为子计划的估算值乘以相关约束子句的选择率。
	 * 在简单情况下，这会与 baserel->rows 相同；但在处理并行化路径时，
	 * 必须这样计算才能得到正确答案。
	 */
	if (param_info)
		qpquals = list_concat_copy(param_info->ppi_clauses,
								   baserel->baserestrictinfo);
	else
		qpquals = baserel->baserestrictinfo;

	path->path.rows = clamp_row_est(path->subpath->rows *
									clauselist_selectivity(root,
														   qpquals,
														   0,
														   JOIN_INNER,
														   NULL));

	/*
	 * 路径的代价等于子计划的求值代价，加上将附加到 SubqueryScan 节点的
	 * 任何约束子句和 tlist 的求值代价，再加上 cpu_tuple_cost 以计入
	 * 选择和投影开销。
	 */
	if (path->path.parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	path->path.disabled_nodes = path->subpath->disabled_nodes
		+ (((baserel->pgs_mask & enable_mask) != enable_mask) ? 1 : 0);
	path->path.startup_cost = path->subpath->startup_cost;
	path->path.total_cost = path->subpath->total_cost;

	/*
	 * 不过，如果没有相关的约束子句且 pathtarget 是平凡的，那么我们预期
	 * setrefs.c 会将 SubqueryScan 计划节点完全优化掉，因此应该直接让其
	 * 代价和行数等于输入路径的对应值。
	 *
	 * 注意：存在一些边缘情况，createplan.c 会对 SubqueryScan 节点应用
	 * 不同的目标列表，从而推翻我们当前对目标是否平凡的判断，使代价估算
	 * （但不影响行数）出错。这里似乎不值得为了精确顾及这一点而增加额外
	 * 复杂度，尤其是因为该行为同样会导致其他代价估算出错。
	 */
	if (qpquals == NIL && trivial_pathtarget)
		return;

	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	startup_cost = qpqual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + qpqual_cost.per_tuple;
	run_cost = cpu_per_tuple * path->subpath->rows;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->path.pathtarget->cost.startup;
	run_cost += path->path.pathtarget->cost.per_tuple * path->path.rows;

	path->path.startup_cost += startup_cost;
	path->path.total_cost += startup_cost + run_cost;
}

/*
 * cost_functionscan
 * 	  确定并返回扫描函数 RTE 的代价。
 *
 * "baserel" 是待扫描的关系
 * "param_info" 在参数化路径下为 ParamPathInfo，否则为 NULL
 */
void
cost_functionscan(Path *path, PlannerInfo *root,
				  RelOptInfo *baserel, ParamPathInfo *param_info)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	RangeTblEntry *rte;
	QualCost	exprcost;
	uint64		enable_mask = 0;

	/* 只应应用于属于函数的基关系 */
	Assert(baserel->relid > 0);
	rte = planner_rt_fetch(baserel->relid, root);
	Assert(rte->rtekind == RTE_FUNCTION);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	/*
	 * 估算执行函数表达式的代价。
	 *
	 * 目前，nodeFunctionscan.c 总是在返回任何行之前将函数执行完毕，
	 * 并将结果缓存在 tuplestore 中。因此函数求值代价全部属于启动代价，
	 * 而每行代价极小。
	 *
	 * XXX 原则上，如果行数很大，我们应该收取 tuplestore 溢出代价。
	 * 不过，鉴于我们对函数的行数估算往往很不靠谱，目前做这种精细化
	 * 处理意义不大。
	 */
	cost_qual_eval_node(&exprcost, (Node *) rte->functions, root);

	startup_cost += exprcost.startup + exprcost.per_tuple;

	/* 添加扫描 CPU 代价 */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	startup_cost += qpqual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + qpqual_cost.per_tuple;
	run_cost += cpu_per_tuple * baserel->tuples;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->pathtarget->cost.startup;
	run_cost += path->pathtarget->cost.per_tuple * path->rows;

	if (path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) != enable_mask ? 1 : 0;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_tablefuncscan
 * 	  确定并返回扫描表函数的代价。
 *
 * "baserel" 是待扫描的关系
 * "param_info" 在参数化路径下为 ParamPathInfo，否则为 NULL
 */
void
cost_tablefuncscan(Path *path, PlannerInfo *root,
				   RelOptInfo *baserel, ParamPathInfo *param_info)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	RangeTblEntry *rte;
	QualCost	exprcost;
	uint64		enable_mask = 0;

	/* 只应应用于属于函数的基关系 */
	Assert(baserel->relid > 0);
	rte = planner_rt_fetch(baserel->relid, root);
	Assert(rte->rtekind == RTE_TABLEFUNC);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	/*
	 * 估算执行表函数表达式的代价。
	 *
	 * XXX 原则上，如果行数很大，我们应该收取 tuplestore 溢出代价。
	 * 不过，鉴于我们对 tablefunc 的行数估算往往很不靠谱，目前做这种精细化
	 * 处理意义不大。
	 */
	cost_qual_eval_node(&exprcost, (Node *) rte->tablefunc, root);

	startup_cost += exprcost.startup + exprcost.per_tuple;

	/* 添加扫描 CPU 代价 */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	startup_cost += qpqual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + qpqual_cost.per_tuple;
	run_cost += cpu_per_tuple * baserel->tuples;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->pathtarget->cost.startup;
	run_cost += path->pathtarget->cost.per_tuple * path->rows;

	if (path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) != enable_mask ? 1 : 0;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_valuesscan
 * 	  确定并返回扫描 VALUES RTE 的代价。
 *
 * "baserel" 是待扫描的关系
 * "param_info" 在参数化路径下为 ParamPathInfo，否则为 NULL
 */
void
cost_valuesscan(Path *path, PlannerInfo *root,
				RelOptInfo *baserel, ParamPathInfo *param_info)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	uint64		enable_mask = 0;

	/* 只应应用于属于值列表的基关系 */
	Assert(baserel->relid > 0);
	Assert(baserel->rtekind == RTE_VALUES);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	/*
	 * 目前，按每个列表一次操作符求值来估算列表求值代价
	 * （可能相当不靠谱，但是否值得做得更聪明些？）
	 */
	cpu_per_tuple = cpu_operator_cost;

	/* 添加扫描 CPU 代价 */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	startup_cost += qpqual_cost.startup;
	cpu_per_tuple += cpu_tuple_cost + qpqual_cost.per_tuple;
	run_cost += cpu_per_tuple * baserel->tuples;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->pathtarget->cost.startup;
	run_cost += path->pathtarget->cost.per_tuple * path->rows;

	if (path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) != enable_mask ? 1 : 0;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_ctescan
 * 	  确定并返回扫描 CTE RTE 的代价。
 *
 * 注意：这同时用于自引用 CTE 和常规 CTE；可能存在的代价差异无论如何
 * 都低于我们能够精确估算的阈值。注意，对所引用 CTE 查询的求值代价会
 * 作为 initplan 代价添加到最终计划中，不应在此处计入。
 */
void
cost_ctescan(Path *path, PlannerInfo *root,
			 RelOptInfo *baserel, ParamPathInfo *param_info)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	uint64		enable_mask = 0;

	/* 只应应用于属于 CTE 的基关系 */
	Assert(baserel->relid > 0);
	Assert(baserel->rtekind == RTE_CTE);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	/* 每行收取一次 cpu_tuple_cost 作为 tuplestore 操作开销 */
	cpu_per_tuple = cpu_tuple_cost;

	/* 添加扫描 CPU 代价 */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	startup_cost += qpqual_cost.startup;
	cpu_per_tuple += cpu_tuple_cost + qpqual_cost.per_tuple;
	run_cost += cpu_per_tuple * baserel->tuples;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->pathtarget->cost.startup;
	run_cost += path->pathtarget->cost.per_tuple * path->rows;

	if (path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) != enable_mask ? 1 : 0;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_namedtuplestorescan
 * 	  确定并返回扫描命名 tuplestore 的代价。
 */
void
cost_namedtuplestorescan(Path *path, PlannerInfo *root,
						 RelOptInfo *baserel, ParamPathInfo *param_info)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	uint64		enable_mask = 0;

	/* 只应应用于属于 Tuplestore 的基关系 */
	Assert(baserel->relid > 0);
	Assert(baserel->rtekind == RTE_NAMEDTUPLESTORE);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	/* 每行收取一次 cpu_tuple_cost 作为 tuplestore 操作开销 */
	cpu_per_tuple = cpu_tuple_cost;

	/* 添加扫描 CPU 代价 */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	startup_cost += qpqual_cost.startup;
	cpu_per_tuple += cpu_tuple_cost + qpqual_cost.per_tuple;
	run_cost += cpu_per_tuple * baserel->tuples;

	if (path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) != enable_mask ? 1 : 0;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_resultscan
 * 	  确定并返回扫描 RTE_RESULT 关系的代价。
 */
void
cost_resultscan(Path *path, PlannerInfo *root,
				RelOptInfo *baserel, ParamPathInfo *param_info)
{
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	QualCost	qpqual_cost;
	Cost		cpu_per_tuple;
	uint64		enable_mask = 0;

	/* 只应应用于 RTE_RESULT 基关系 */
	Assert(baserel->relid > 0);
	Assert(baserel->rtekind == RTE_RESULT);

	/* 用正确的行数估算标记路径 */
	if (param_info)
		path->rows = param_info->ppi_rows;
	else
		path->rows = baserel->rows;

	/* 我们收取过滤条件代价加 cpu_tuple_cost */
	get_restriction_qual_cost(root, baserel, param_info, &qpqual_cost);

	startup_cost += qpqual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + qpqual_cost.per_tuple;
	run_cost += cpu_per_tuple * baserel->tuples;

	if (path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	path->disabled_nodes =
		(baserel->pgs_mask & enable_mask) != enable_mask ? 1 : 0;
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_recursive_union
 * 	  确定并返回执行递归联合的代价，以及估算的输出大小。
 *
 * 我们获得了非递归项和递归项的 Path。
 */
void
cost_recursive_union(Path *runion, Path *nrterm, Path *rterm)
{
	Cost		startup_cost;
	Cost		total_cost;
	double		total_rows;
	uint64		enable_mask = 0;

	/* 对于非递归项，我们大概有相当靠谱的估算值 */
	startup_cost = nrterm->startup_cost;
	total_cost = nrterm->total_cost;
	total_rows = nrterm->rows;

	/*
	 * 我们任意假定大约需要 10 次递归迭代，且已设法较好地估算了每次迭代的
	 * 代价与输出大小。这些假设非常脆弱，但很难看出该如何做得更好。
	 */
	total_cost += 10 * rterm->total_cost;
	total_rows += 10 * rterm->rows;

	/*
	 * 此外每行收取 cpu_tuple_cost，以计入操作 tuplestore 的代价。
	 * （我们不考虑可能溢出到磁盘的代价。）
	 */
	total_cost += cpu_tuple_cost * total_rows;

	if (runion->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	runion->disabled_nodes =
		(runion->parent->pgs_mask & enable_mask) != enable_mask ? 1 : 0;
	runion->startup_cost = startup_cost;
	runion->total_cost = total_cost;
	runion->rows = total_rows;
	runion->pathtarget->width = Max(nrterm->pathtarget->width,
									rterm->pathtarget->width);
}

/*
 * cost_tuplesort
 * 	  确定并返回使用 tuplesort 排序一个关系的代价，
 *    不包含读取输入数据的代价。
 *
 * 如果待排序数据的总量小于 sort_mem，我们将执行内存排序，无需 I/O，
 * 对于 t 个元组约需 t*log2(t) 次元组比较。
 *
 * 如果总量超过 sort_mem，我们将切换到磁带式归并算法。总共仍大约需要
 * t*log2(t) 次元组比较，但在每趟归并中还需要将每个元组读写一次。
 * 我们预期大约需要 ceil(logM(r)) 趟归并，其中 r 是形成的初始顺串数，
 * M 是 tuplesort.c 使用的归并路数。由于平均初始顺串大小约为 sort_mem，
 * 因此有：
 * 		disk traffic = 2 * relsize * ceil(logM(p / sort_mem))
 * 		cpu = comparison_cost * t * log2(t)
 *
 * 如果排序是有界的（即仅需要前 k 个结果元组），且 k 个元组能装入
 * sort_mem，则我们使用仅在堆中保留 k 个元组的堆方法；这约需
 * t*log2(k) 次元组比较。
 *
 * 假定磁盘流量中 3/4 为顺序访问，1/4 为随机访问
 * （XXX 能否改进这个猜测？）
 *
 * 默认情况下，我们对每次元组比较收取两次操作符求值代价，在大多数
 * 情况下应处于合理范围。调用方可通过指定非零 comparison_cost 来微调；
 * 这通常用于计入为比较操作符准备输入所需的任何额外工作。
 *
 * "tuples" 是关系中的元组数
 * "width" 是平均元组宽度（字节）
 * "comparison_cost" 是每次比较的额外代价（如果有）
 * "sort_mem" 是排序允许使用的工作内存（千字节）
 * "limit_tuples" 是输出元组数的上限；若无上限则为 -1
 */
static void
cost_tuplesort(Cost *startup_cost, Cost *run_cost,
			   double tuples, int width,
			   Cost comparison_cost, int sort_mem,
			   double limit_tuples)
{
	double		input_bytes = relation_byte_size(tuples, width);
	double		output_bytes;
	double		output_tuples;
	int64		sort_mem_bytes = sort_mem * (int64) 1024;

	/*
	 * 我们要确保排序代价永远不会被估算为零，即使传入的元组数为零也是如此。
	 * 此外，不能计算 log(0)...
	 */
	if (tuples < 2.0)
		tuples = 2.0;

	/* 计入默认的每次比较代价 */
	comparison_cost += 2.0 * cpu_operator_cost;

	/* 是否存在有用的 LIMIT？ */
	if (limit_tuples > 0 && limit_tuples < tuples)
	{
		output_tuples = limit_tuples;
		output_bytes = relation_byte_size(output_tuples, width);
	}
	else
	{
		output_tuples = tuples;
		output_bytes = input_bytes;
	}

	if (output_bytes > sort_mem_bytes)
	{
		/*
		 * 我们将不得不对所有元组使用基于磁盘的排序
		 */
		double		npages = ceil(input_bytes / BLCKSZ);
		double		nruns = input_bytes / sort_mem_bytes;
		double		mergeorder = tuplesort_merge_order(sort_mem_bytes);
		double		log_runs;
		double		npageaccesses;

		/*
		 * CPU 代价
		 *
		 * 假定约 N log2 N 次比较
		 */
		*startup_cost = comparison_cost * tuples * LOG2(tuples);

		/* 磁盘代价 */

		/* 以 log(r) / log(M) 计算 logM(r) */
		if (nruns > mergeorder)
			log_runs = ceil(log(nruns) / log(mergeorder));
		else
			log_runs = 1.0;
		npageaccesses = 2.0 * npages * log_runs;
		/* 假定 3/4 的访问是顺序的，1/4 不是 */
		*startup_cost += npageaccesses *
			(seq_page_cost * 0.75 + random_page_cost * 0.25);
	}
	else if (tuples > 2 * output_tuples || input_bytes > sort_mem_bytes)
	{
		/*
		 * 我们将使用有界堆排序，仅在内存中保留 K 个元组，总元组比较次数为
		 * N log2 K；但常数因子略高于快速排序。略作微调，使代价曲线在交叉点
		 * 处保持连续。
		 */
		*startup_cost = comparison_cost * tuples * LOG2(2.0 * output_tuples);
	}
	else
	{
		/* 我们将对所有输入元组使用普通快速排序 */
		*startup_cost = comparison_cost * tuples * LOG2(tuples);
	}

	/*
	 * 同时对每个提取的元组收取少量代价（任意设为等于操作符代价）。我们不
	 * 收取 cpu_tuple_cost，因为 Sort 节点不执行过滤条件检查或投影，开销
	 * 低于大多数计划节点。注意这里使用 tuples 而非 output_tuples 是正确的
	 * --- 上层 LIMIT 会按比例分摊运行代价，否则就会重复计算 LIMIT。
	 */
	*run_cost = cpu_operator_cost * tuples;
}

/*
 * cost_incremental_sort
 * 	确定并返回当输入路径已按 pathkeys 的某个前缀预排序时，
 *  对关系执行增量排序的代价。
 *
 * "presorted_keys" 是输入路径已按其排序的前导 pathkeys 数量。
 *
 * 我们估算关系按前导 pathkeys 划分成的分组数，然后使用 cost_tuplesort()
 * 计算用 tuplesort 排序单个分组的代价。
 */
void
cost_incremental_sort(Path *path,
					  PlannerInfo *root, List *pathkeys, int presorted_keys,
					  int input_disabled_nodes,
					  Cost input_startup_cost, Cost input_total_cost,
					  double input_tuples, int width, Cost comparison_cost, int sort_mem,
					  double limit_tuples)
{
	Cost		startup_cost,
				run_cost,
				input_run_cost = input_total_cost - input_startup_cost;
	double		group_tuples,
				input_groups;
	Cost		group_startup_cost,
				group_run_cost,
				group_input_run_cost;
	List	   *presortedExprs = NIL;
	ListCell   *l;
	bool		unknown_varno = false;

	Assert(presorted_keys > 0 && presorted_keys < list_length(pathkeys));

	/*
	 * 我们要确保排序代价永远不会被估算为零，即使传入的元组数为零也是如此。
	 * 此外，不能计算 log(0)...
	 */
	if (input_tuples < 2.0)
		input_tuples = 2.0;

	/* 分组数的默认估算值，上限为每行一个分组。 */
	input_groups = Min(input_tuples, DEFAULT_NUM_DISTINCT);

	/*
	 * 将预排序键提取为表达式列表。
	 *
	 * 我们需要小心 generate_append_tlist 可能引入的包含 "varno 0" 的 Var，
	 * 它们会迷惑 estimate_num_groups（实际上对于这类表达式它会失败）。
	 * 参见同样必须处理该问题的 recurse_set_operations。
	 *
	 * 与 recurse_set_operations 不同，我们在此无法访问原始目标列表，而且
	 * 即使可以，对于合并多个表的集合操作，也很难说它会有多大用处。因此我们
	 * 仅检测是否存在包含 "varno 0" 的表达式，若有则使用默认的
	 * DEFAULT_NUM_DISTINCT。
	 *
	 * 我们也可以使用 1.0（单个分组）或 input_tuples（每行自成一组），这大致
	 * 对应增量排序的最坏和最好情况。但这些是极端情况，取中间值似乎更合理。
	 * 此外，generate_append_tlist 用于集合操作，而集合操作本来就很可能产生
	 * 大部分唯一的输出 --- 从这个角度看，DEFAULT_NUM_DISTINCT 是防御性的，
	 * 同时又能维持较低的启动代价。
	 */
	foreach(l, pathkeys)
	{
		PathKey    *key = (PathKey *) lfirst(l);
		EquivalenceMember *member = (EquivalenceMember *)
			linitial(key->pk_eclass->ec_members);

		/*
		 * 检查表达式是否包含带有 "varno 0" 的 Var，以便在这种情况下不去调用
		 * estimate_num_groups。
		 */
		if (bms_is_member(0, pull_varnos(root, (Node *) member->em_expr)))
		{
			unknown_varno = true;
			break;
		}

		/* 不包含任何带有 "varno 0" 的 Var 的表达式 */
		presortedExprs = lappend(presortedExprs, member->em_expr);

		if (foreach_current_index(l) + 1 >= presorted_keys)
			break;
	}

	/* 估算预排序键相等的分组数。 */
	if (!unknown_varno)
		input_groups = estimate_num_groups(root, presortedExprs, input_tuples,
										   NULL, NULL);

	group_tuples = input_tuples / input_groups;
	group_input_run_cost = input_run_cost / input_groups;

	/*
	 * 估算预排序键相等的单个分组的平均排序代价。
	 */
	cost_tuplesort(&group_startup_cost, &group_run_cost,
				   group_tuples, width, comparison_cost, sort_mem,
				   limit_tuples);

	/*
	 * 增量排序的启动代价是其第一个分组的启动代价加上其输入的代价。
	 */
	startup_cost = group_startup_cost + input_startup_cost +
		group_input_run_cost;

	/*
	 * 开始从第一个分组产生元组后，产生所有元组的代价由完成处理该分组的
	 * 代价、处理其余分组的总代价以及输入的剩余代价之和给出。
	 */
	run_cost = group_run_cost + (group_run_cost + group_startup_cost) *
		(input_groups - 1) + group_input_run_cost * (input_groups - 1);

	/*
	 * 增量排序自身会增加一些开销。首先，它必须检测排序分组。这大致相当于
	 * 每个元组增加一次额外拷贝和一次比较。
	 */
	run_cost += (cpu_tuple_cost + comparison_cost) * input_tuples;

	/*
	 * 此外，我们对每个输入分组收取两倍 cpu_tuple_cost，以计入每个分组之后
	 * 执行的 tuplesort_reset 开销。
	 */
	run_cost += 2.0 * cpu_tuple_cost * input_groups;

	path->rows = input_tuples;

	/*
	 * 当 enable_incremental_sort=false 时，我们不应生成这些路径。此处可以
	 * 忽略 PGS_CONSIDER_NONPARTIAL，因为如果它相关，就肯定已经影响过输入
	 * 路径了。
	 */
	Assert(enable_incremental_sort);
	path->disabled_nodes = input_disabled_nodes;

	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_sort
 * 	  确定并返回排序一个关系的代价，包括读取输入数据的代价。
 *
 * 注意：某些调用方当前为 pathkeys 传入 NIL，因为它们无法方便地提供
 * 排序键。由于本例程目前本来也不对 pathkeys 做任何操作，所以这没关系……
 * 但如果以后用到了，它应能妥善应对缺少键数据的情况。
 * （实际上，我们最可能感兴趣的只是排序键的数量，而所有调用方*都能*提供。）
 */
void
cost_sort(Path *path, PlannerInfo *root,
		  List *pathkeys, int input_disabled_nodes,
		  Cost input_cost, double tuples, int width,
		  Cost comparison_cost, int sort_mem,
		  double limit_tuples)

{
	Cost		startup_cost;
	Cost		run_cost;

	cost_tuplesort(&startup_cost, &run_cost,
				   tuples, width,
				   comparison_cost, sort_mem,
				   limit_tuples);

	startup_cost += input_cost;

	/*
	 * 此处可以忽略 PGS_CONSIDER_NONPARTIAL，因为如果它相关，就肯定已经
	 * 影响过输入路径了。
	 */
	path->rows = tuples;
	path->disabled_nodes = input_disabled_nodes + (enable_sort ? 0 : 1);
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * append_nonpartial_cost
 * 	  估算并行 Append 中非部分（non-partial）路径的代价。
 * 	  假定非部分路径是 subpaths 列表中的前 "numpaths" 条路径，
 * 	  且按代价递减顺序排列。
 */
static Cost
append_nonpartial_cost(List *subpaths, int numpaths, int parallel_workers)
{
	Cost	   *costarr;
	int			arrlen;
	ListCell   *l;
	ListCell   *cell;
	int			path_index;
	int			min_index;
	int			max_index;

	if (numpaths == 0)
		return 0;

	/*
	 * 数组长度为工作进程数或相关路径数中的较小值。
	 */
	arrlen = Min(parallel_workers, numpaths);
	costarr = palloc_array(Cost, arrlen);

	/* 前几条路径将各自被不同的工作进程认领。 */
	path_index = 0;
	foreach(cell, subpaths)
	{
		Path	   *subpath = (Path *) lfirst(cell);

		if (path_index == arrlen)
			break;
		costarr[path_index++] = subpath->total_cost;
	}

	/*
	 * 由于 subpaths 按代价递减排序，最后一条路径具有最小代价。
	 */
	min_index = arrlen - 1;

	/*
	 * 对于剩余的每条子路径，将其代价加到当前代价最小的数组元素上。
	 */
	for_each_cell(l, subpaths, cell)
	{
		Path	   *subpath = (Path *) lfirst(l);

		/* 仅考虑非部分路径 */
		if (path_index++ == numpaths)
			break;

		costarr[min_index] += subpath->total_cost;

		/* 更新新的最小代价数组索引 */
		min_index = 0;
		for (int i = 0; i < arrlen; i++)
		{
			if (costarr[i] < costarr[min_index])
				min_index = i;
		}
	}

	/* 返回数组中的最高代价 */
	max_index = 0;
	for (int i = 0; i < arrlen; i++)
	{
		if (costarr[i] > costarr[max_index])
			max_index = i;
	}

	return costarr[max_index];
}

/*
 * cost_append
 * 	  确定并返回 Append 节点的代价。
 */
void
cost_append(AppendPath *apath, PlannerInfo *root)
{
	RelOptInfo *rel = apath->path.parent;
	ListCell   *l;
	uint64		enable_mask = PGS_APPEND;

	if (apath->path.parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;

	apath->path.disabled_nodes =
		(rel->pgs_mask & enable_mask) == enable_mask ? 0 : 1;
	apath->path.startup_cost = 0;
	apath->path.total_cost = 0;
	apath->path.rows = 0;

	if (apath->subpaths == NIL)
		return;

	if (!apath->path.parallel_aware)
	{
		List	   *pathkeys = apath->path.pathkeys;

		if (pathkeys == NIL)
		{
			Path	   *firstsubpath = (Path *) linitial(apath->subpaths);

			/*
			 * 对于无序、非并行感知（parallel-aware）的 Append，我们取第一条子路径
			 * 的启动代价作为启动代价。
			 */
			apath->path.startup_cost = firstsubpath->startup_cost;

			/*
			 * 将行数、已禁用节点数和总代价计算为底层子计划对应值之和。
			 */
			foreach(l, apath->subpaths)
			{
				Path	   *subpath = (Path *) lfirst(l);

				apath->path.rows += subpath->rows;
				apath->path.disabled_nodes += subpath->disabled_nodes;
				apath->path.total_cost += subpath->total_cost;
			}
		}
		else
		{
			/*
			 * 对于有序、非并行感知（parallel-aware）的 Append，我们取各子路径
			 * 启动代价之和作为启动代价。这能确保在查询的 LIMIT 需要运行多个子节点
			 * 才能满足时，不会低估启动代价。这可能有些过度 --- 另一种说得通的权宜
			 * 之计是取子节点启动代价的最大值作为 Append 的启动代价。但我们不想
			 * 冒险以为在第一个子节点启动代价很小而后续子节点很大时，ORDER BY LIMIT
			 * 查询能以很小代价满足。（如果我们有能力处理部分检索的非线性代价插值，
			 * 就无需对此如此保守了。）
			 *
			 * 这种情况与上述情况的另一不同之处在于，我们必须考虑可能向本身无序的
			 * 子路径中注入排序。
			 */
			foreach(l, apath->subpaths)
			{
				Path	   *subpath = (Path *) lfirst(l);
				int			presorted_keys;
				Path		sort_path;	/* 用于存放 cost_sort/cost_incremental_sort 结果的
 * 占位变量 */

				if (!pathkeys_count_contained_in(pathkeys, subpath->pathkeys,
												 &presorted_keys))
				{
					/*
					 * 我们需要插入一个 Sort 节点，因此要把它的代价计入。如果启用了增量排序
					 * 且存在预排序键，我们选择使用增量排序；否则使用全量排序。
					 *
					 * 如果有父节点的 LIMIT，我们可以使用它，因为我们肯定不会从任何子节点
					 * 拉取超过该数量的元组。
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
											  apath->limit_tuples);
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
								  apath->limit_tuples);
					}

					subpath = &sort_path;
				}

				apath->path.rows += subpath->rows;
				apath->path.disabled_nodes += subpath->disabled_nodes;
				apath->path.startup_cost += subpath->startup_cost;
				apath->path.total_cost += subpath->total_cost;
			}
		}
	}
	else						/* 并行感知（parallel-aware） */
	{
		int			i = 0;
		double		parallel_divisor = get_parallel_divisor(&apath->path);

		/* 并行感知的 Append 永远不会产生有序输出。 */
		Assert(apath->path.pathkeys == NIL);

		/* 计算启动代价。 */
		foreach(l, apath->subpaths)
		{
			Path	   *subpath = (Path *) lfirst(l);

			/*
			 * 当启动代价最低的子节点完成建立时，Append 就会开始返回元组。我们只考虑
			 * 立即分配到工作进程的前几个子计划。
			 */
			if (i == 0)
				apath->path.startup_cost = subpath->startup_cost;
			else if (i < apath->path.parallel_workers)
				apath->path.startup_cost = Min(apath->path.startup_cost,
											   subpath->startup_cost);

			/*
			 * 对子路径应用并行除数。基于子路径原本使用的并行除数与我们采纳的并行
			 * 除数之比，缩放每条部分子路径的行数。同时将部分路径的代价加到总代价中，
			 * 但暂不考虑非部分路径。
			 */
			if (i < apath->first_partial_path)
				apath->path.rows += subpath->rows / parallel_divisor;
			else
			{
				double		subpath_parallel_divisor;

				subpath_parallel_divisor = get_parallel_divisor(subpath);
				apath->path.rows += subpath->rows * (subpath_parallel_divisor /
													 parallel_divisor);
				apath->path.total_cost += subpath->total_cost;
			}

			apath->path.disabled_nodes += subpath->disabled_nodes;
			apath->path.rows = clamp_row_est(apath->path.rows);

			i++;
		}

		/* 加上非部分子路径的代价。 */
		apath->path.total_cost +=
			append_nonpartial_cost(apath->subpaths,
								   apath->first_partial_path,
								   apath->path.parallel_workers);
	}

	/*
	 * 尽管 Append 不执行任何选择或投影，但它并非毫无开销；加上少量每元组开销。
	 */
	apath->path.total_cost +=
		cpu_tuple_cost * APPEND_CPU_COST_MULTIPLIER * apath->path.rows;
}

/*
 * cost_merge_append
 * 	  确定并返回 MergeAppend 节点的代价。
 *
 * MergeAppend 使用一个堆来归并多个预排序的输入流，该堆在任意给定时刻
 * 都保存来自每个流的下一个元组。如果存在 N 个流，启动时大约需要
 * N*log2(N) 次元组比较来构建堆，此后对于每个输出元组，大约需要
 * log2(N) 次比较来替换堆顶条目。
 *
 * （一旦某些输入流耗尽，N 的有效值会下降，但似乎不太值得去计入这一点。）
 *
 * 由于我们假定 N 不是很大，堆永远不会溢出到磁盘。因此这比 cost_sort
 * 简单得多。
 *
 * 与 cost_sort 中一样，我们对每次元组比较收取两次操作符求值代价。
 *
 * "pathkeys" 是排序键列表
 * "n_streams" 是输入流数量
 * "input_disabled_nodes" 是输入流已禁用节点计数之和
 * "input_startup_cost" 是输入流启动代价之和
 * "input_total_cost" 是输入流总代价之和
 * "tuples" 是所有流中的元组数
 */
void
cost_merge_append(Path *path, PlannerInfo *root,
				  List *pathkeys, int n_streams,
				  int input_disabled_nodes,
				  Cost input_startup_cost, Cost input_total_cost,
				  double tuples)
{
	RelOptInfo *rel = path->parent;
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	Cost		comparison_cost;
	double		N;
	double		logN;
	uint64		enable_mask = PGS_MERGE_APPEND;

	if (path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;

	/*
	 * 避免 log(0)...
	 */
	N = (n_streams < 2) ? 2.0 : (double) n_streams;
	logN = LOG2(N);

	/* 假定的每次元组比较代价 */
	comparison_cost = 2.0 * cpu_operator_cost;

	/* 堆创建代价 */
	startup_cost += comparison_cost * N * logN;

	/* 每元组堆维护代价 */
	run_cost += tuples * comparison_cost * logN;

	/*
	 * 尽管 MergeAppend 不执行任何选择或投影，但它并非毫无开销；加上少量
	 * 每元组开销。
	 */
	run_cost += cpu_tuple_cost * APPEND_CPU_COST_MULTIPLIER * tuples;

	path->disabled_nodes =
		(rel->pgs_mask & enable_mask) == enable_mask ? 0 : 1;
	path->disabled_nodes += input_disabled_nodes;
	path->startup_cost = startup_cost + input_startup_cost;
	path->total_cost = startup_cost + run_cost + input_total_cost;
}

/*
 * cost_material
 * 	  确定并返回物化一个关系的代价，包括读取输入数据的代价。
 *
 * 如果待物化数据的总量超过 work_mem，就需要将其写入磁盘，因此这种
 * 情况下的代价要高得多。
 *
 * 注意这里我们估算的是关系首次扫描的代价，因此物化全都是开销 --- 任何
 * 节省都只会在重新扫描时发生，重新扫描代价在 cost_rescan 中估算。
 */
void
cost_material(Path *path,
			  bool enabled, int input_disabled_nodes,
			  Cost input_startup_cost, Cost input_total_cost,
			  double tuples, int width)
{
	Cost		startup_cost = input_startup_cost;
	Cost		run_cost = input_total_cost - input_startup_cost;
	double		nbytes = relation_byte_size(tuples, width);
	double		work_mem_bytes = work_mem * (Size) 1024;

	path->rows = tuples;

	/*
	 * 无论是否溢出，每个元组都收取 2 倍 cpu_operator_cost 以反映簿记开销。
	 * （该费率必须大于 cost_rescan 对物化收取的费用，即每元组 cpu_operator_cost；
	 * 如果二者完全相同，则在"A 为外表、物化 B 为内表的 nestloop"与
	 * "B 为外表、物化 A 为内表的 nestloop"之间会出现代价平局。额外的代价
	 * 确保我们优先物化较小的关系。）注意这通常远小于 cpu_tuple_cost；
	 * 这没关系，因为 Material 计划节点不执行过滤条件检查或投影，所以开销
	 * 低于大多数计划节点。
	 */
	run_cost += 2 * cpu_operator_cost * tuples;

	/*
	 * 如果会溢出到磁盘，则按每页 seq_page_cost 的费率计费。假定该代价
	 * 均匀分布在计划运行阶段，这不完全准确，但我们的代价模型不支持运行
	 * 阶段内的非均匀代价。
	 */
	if (nbytes > work_mem_bytes)
	{
		double		npages = ceil(nbytes / BLCKSZ);

		run_cost += seq_page_cost * npages;
	}

	path->disabled_nodes = input_disabled_nodes + (enabled ? 0 : 1);
	path->startup_cost = startup_cost;
	path->total_cost = startup_cost + run_cost;
}

/*
 * cost_memoize_rescan
 * 	  确定重新扫描 Memoize 节点的估算代价。
 *
 * 为了估算这一点，我们必须了解预期会被调用多少次，以及可能以多少组
 * 不同的参数被调用。如果我们预期有较好的缓存命中率，就可以设置代价来
 * 反映该命中率，再加上缓存本身的一点点开销。如果我们预期以过多不同的
 * 参数值被调用，缓存效果就不会好。最坏情况是永远不会两次见到同一个
 * 参数值，此时永远不会命中缓存，缓存就完全是白费力气了。
 */
static void
cost_memoize_rescan(PlannerInfo *root, MemoizePath *mpath,
					Cost *rescan_startup_cost, Cost *rescan_total_cost)
{
	EstimationInfo estinfo;
	ListCell   *lc;
	Cost		input_startup_cost = mpath->subpath->startup_cost;
	Cost		input_total_cost = mpath->subpath->total_cost;
	double		tuples = mpath->subpath->rows;
	Cardinality est_calls = mpath->est_calls;
	int			width = mpath->subpath->pathtarget->width;

	double		hash_mem_bytes;
	double		est_entry_bytes;
	Cardinality est_cache_entries;
	Cardinality ndistinct;
	double		evict_ratio;
	double		hit_ratio;
	Cost		startup_cost;
	Cost		total_cost;

	/* 可用缓存空间 */
	hash_mem_bytes = get_hash_memory_limit();

	/*
	 * 设置每个缓存条目在缓存中应占用的字节数。为了更准确地估算一次能存储
	 * 多少个缓存条目，我们在此调用执行器询问单个缓存条目的内存开销是多少。
	 */
	est_entry_bytes = relation_byte_size(tuples, width) +
		ExecEstimateCacheEntryOverheadBytes(tuples);

	/* 计入缓存键的估算宽度 */
	foreach(lc, mpath->param_exprs)
		est_entry_bytes += get_expr_width(root, (Node *) lfirst(lc));

	/* 估算一次能够容纳的缓存条目上限 */
	est_cache_entries = floor(hash_mem_bytes / est_entry_bytes);

	/* 估算参数值的非重复值数 */
	ndistinct = estimate_num_groups(root, mpath->param_exprs, est_calls, NULL,
									&estinfo);

	/*
	 * 当估算回退到使用默认值时，假定可以使用 Memoize 节点风险过高。使用
	 * 默认值可能导致我们在实际上极不适合时选用 Memoize 节点。如果发现
	 * 使用了默认值，我们就假定每次调用都有唯一的参数，这几乎肯定会使
	 * MemoizePath 无法在 add_path() 中存活。
	 */
	if ((estinfo.flags & SELFLAG_USED_DEFAULT) != 0)
		ndistinct = est_calls;

	/* 为 EXPLAIN 记住 ndistinct 估算值 */
	mpath->est_unique_keys = ndistinct;

	/*
	 * 由于我们已经估算了一次能存储的最大条目数，且知道调用时预期的非重复值数，
	 * 我们借此机会设置路径的 est_entries。这将最终决定执行器将要使用的哈希表
	 * 大小。如果将其留为零，执行器就会自行选择大小。这里其实不是做这件事的
	 * 合适位置，但因为所有数据都已算好，所以很方便。
	 */
	mpath->est_entries = Min(Min(ndistinct, est_cache_entries),
							 PG_UINT32_MAX);

	/*
	 * 当参数值的非重复值数超过缓存可容纳数量时，就必须从缓存中逐出部分条目。
	 * 这并非没有代价。这里我们估算产生这种逐出代价的频率。
	 */
	evict_ratio = 1.0 - Min(est_cache_entries, ndistinct) / ndistinct;

	/*
	 * 为了估算单次扫描的代价，我们需要尝试估算缓存命中率。为此，必须考虑
	 * 该节点预期总共执行多少次扫描，以及其中有多少次预期会命中缓存。
	 */
	hit_ratio = ((est_calls - ndistinct) / est_calls) *
		(est_cache_entries / Max(ndistinct, est_cache_entries));

	/* 为 EXPLAIN 记住命中率估算值 */
	mpath->est_hit_ratio = hit_ratio;

	Assert(hit_ratio >= 0 && hit_ratio <= 1.0);

	/*
	 * 在考虑预期缓存命中率的前提下设置 total_cost。我们还加上一次
	 * cpu_operator_cost 以计入缓存查找开销。无论是否命中缓存，都会发生查找。
	 */
	total_cost = input_total_cost * (1.0 - hit_ratio) + cpu_operator_cost;

	/* 现在调整总代价以计入缓存逐出 */

	/* 为逐出实际的缓存条目收取一次 cpu_tuple_cost */
	total_cost += cpu_tuple_cost * evict_ratio;

	/*
	 * 为逐出该条目中的每个元组收取十分之一个 cpu_operator_cost。逐个元组
	 * 逐出实际上只是一次 pfree，因此收取整个 cpu_operator_cost 显得有些过高。
	 */
	total_cost += cpu_operator_cost / 10.0 * evict_ratio * tuples;

	/*
	 * 现在针对向缓存中存入数据做调整，因为这同样并非免费。所有数据都必须
	 * 进入缓存。我们不按任何比例分摊，仅对本次扫描应用一次。我们为创建
	 * 缓存条目收取一次 cpu_tuple_cost，并为预期缓存的每个元组收取一次
	 * cpu_operator_cost。
	 */
	total_cost += cpu_tuple_cost + cpu_operator_cost * tuples;

	/*
	 * 获取第一行的代价也必须按预期缓存命中率按比例计算。
	 */
	startup_cost = input_startup_cost * (1.0 - hit_ratio);

	/*
	 * 此外，我们收取一次 cpu_tuple_cost 以计入缓存查找开销，无论是否命中
	 * 缓存都会执行该查找。
	 */
	startup_cost += cpu_tuple_cost;

	*rescan_startup_cost = startup_cost;
	*rescan_total_cost = total_cost;
}

/*
 * cost_agg
 * 		确定并返回执行 Agg 计划节点的代价，包括其输入的代价。
 *
 * 当没有实际的聚合函数时（即我们仅使用哈希 Agg 节点来进行分组），
 * aggcosts 可以为 NULL。
 *
 * 注意：当 aggstrategy == AGG_SORTED 时，调用方必须确保输入代价对应
 * 已适当排序的输入。
 */
void
cost_agg(Path *path, PlannerInfo *root,
		 AggStrategy aggstrategy, const AggClauseCosts *aggcosts,
		 int numGroupCols, double numGroups,
		 List *quals,
		 int disabled_nodes,
		 Cost input_startup_cost, Cost input_total_cost,
		 double input_tuples, double input_width)
{
	double		output_tuples;
	Cost		startup_cost;
	Cost		total_cost;
	const AggClauseCosts dummy_aggcosts = {0};

	/* 如果传入了 NULL，则使用全零的逐聚合代价 */
	if (aggcosts == NULL)
	{
		Assert(aggstrategy == AGG_HASHED);
		aggcosts = &dummy_aggcosts;
	}

	/*
	 * aggcosts 的 transCost.per_tuple 分量应对每个输入元组收取一次，对应于
	 * 求值聚合 transfns 及其输入表达式的代价。finalCost.per_tuple 分量对每个
	 * 输出元组收取一次，对应于求值 finalfns 的代价。启动代价当然只收取一次。
	 *
	 * 如果正在执行分组，我们对每个输入元组的每个分组列额外收取一次
	 * cpu_operator_cost，以计入分组比较开销。
	 *
	 * 如果不分组则生成单个输出元组，否则为每个分组生成一个元组。我们对每个
	 * 输出元组收取 cpu_tuple_cost。
	 *
	 * 注意：在此代价模型中，AGG_SORTED 和 AGG_HASHED 具有完全相同的总 CPU
	 * 代价，但 AGG_SORTED 的启动代价更低。如果输入路径已适当排序，应优先选择
	 * AGG_SORTED（因为它没有内存溢出的风险）。只要计算出的总代价确实完全
	 * 相等，就会如此 --- 但如果存在舍入误差，就可能做出错误选择。因此要确保
	 * 下面的计算按相同的顺序形成相同的中间值。
	 */
	if (aggstrategy == AGG_PLAIN)
	{
		startup_cost = input_total_cost;
		startup_cost += aggcosts->transCost.startup;
		startup_cost += aggcosts->transCost.per_tuple * input_tuples;
		startup_cost += aggcosts->finalCost.startup;
		startup_cost += aggcosts->finalCost.per_tuple;
		/* 我们没有执行分组 */
		total_cost = startup_cost + cpu_tuple_cost;
		output_tuples = 1;
	}
	else if (aggstrategy == AGG_SORTED || aggstrategy == AGG_MIXED)
	{
		/* 此处我们可以边处理边输出 */
		startup_cost = input_startup_cost;
		total_cost = input_total_cost;
		if (aggstrategy == AGG_MIXED && !enable_hashagg)
			++disabled_nodes;
		/* 计算写法如此安排是为了与 HASHED 情况匹配，参见上方注释 */
		total_cost += aggcosts->transCost.startup;
		total_cost += aggcosts->transCost.per_tuple * input_tuples;
		total_cost += (cpu_operator_cost * numGroupCols) * input_tuples;
		total_cost += aggcosts->finalCost.startup;
		total_cost += aggcosts->finalCost.per_tuple * numGroups;
		total_cost += cpu_tuple_cost * numGroups;
		output_tuples = numGroups;
	}
	else
	{
		/* 必然是 AGG_HASHED */
		startup_cost = input_total_cost;
		if (!enable_hashagg)
			++disabled_nodes;
		startup_cost += aggcosts->transCost.startup;
		startup_cost += aggcosts->transCost.per_tuple * input_tuples;
		/* 计算哈希值的代价 */
		startup_cost += (cpu_operator_cost * numGroupCols) * input_tuples;
		startup_cost += aggcosts->finalCost.startup;

		total_cost = startup_cost;
		total_cost += aggcosts->finalCost.per_tuple * numGroups;
		/* 从哈希表检索的代价 */
		total_cost += cpu_tuple_cost * numGroups;
		output_tuples = numGroups;
	}

	/*
	 * 加上溢出到磁盘的哈希聚合所产生的磁盘代价。
	 *
	 * 进入哈希表的分组会一直留在内存中直到最终化，因此溢出和重新处理元组
	 * 不会导致额外的 transCost 或 finalCost 调用。此外，计算出的哈希值会随
	 * 溢出元组一起存储，因此不会导致额外的哈希函数调用。
	 *
	 * 哈希 Agg 在完成第一个批次后开始返回元组。将写入（溢出元组）计入
	 * startup_cost 和 total_cost；将读取仅计入 total_cost。
	 */
	if (aggstrategy == AGG_HASHED || aggstrategy == AGG_MIXED)
	{
		double		pages;
		double		pages_written = 0.0;
		double		pages_read = 0.0;
		double		spill_cost;
		double		hashentrysize;
		double		nbatches;
		Size		mem_limit;
		uint64		ngroups_limit;
		int			num_partitions;
		int			depth;

		/*
		 * 基于计算出的限制估算批次数。如果小于或等于 1，则预期所有分组都能装入
		 * 内存；否则预期会发生溢出。
		 */
		hashentrysize = hash_agg_entry_size(list_length(root->aggtransinfos),
											input_width,
											aggcosts->transitionSpace);
		hash_agg_set_limits(hashentrysize, numGroups, 0, &mem_limit,
							&ngroups_limit, &num_partitions);

		nbatches = Max((numGroups * hashentrysize) / mem_limit,
					   numGroups / ngroups_limit);

		nbatches = Max(ceil(nbatches), 1.0);
		num_partitions = Max(num_partitions, 2);

		/*
		 * 不同递归层级上的分区数可能发生变化；但就本次计算而言，假定其保持不变。
		 */
		depth = ceil(log(nbatches) / log(num_partitions));

		/*
		 * 估算读写的页数。在每一层递归中，元组都必须先写入然后再读取。
		 */
		pages = relation_byte_size(input_tuples, input_width) / BLCKSZ;
		pages_written = pages_read = pages * depth;

		/*
		 * 在典型的硬件/操作系统组合上，HashAgg 的 IO 行为比 Sort 稍差。通过
		 * 通用惩罚系数计入这一点。
		 */
		pages_read *= 2.0;
		pages_written *= 2.0;

		startup_cost += pages_written * random_page_cost;
		total_cost += pages_written * random_page_cost;
		total_cost += pages_read * seq_page_cost;

		/* 计入溢出元组及将其读回的 CPU 代价 */
		spill_cost = depth * input_tuples * 2.0 * cpu_tuple_cost;
		startup_cost += spill_cost;
		total_cost += spill_cost;
	}

	/*
	 * 如果存在过滤条件（HAVING 过滤条件），计入其代价和选择率。
	 */
	if (quals)
	{
		QualCost	qual_cost;

		cost_qual_eval(&qual_cost, quals, root);
		startup_cost += qual_cost.startup;
		total_cost += qual_cost.startup + output_tuples * qual_cost.per_tuple;

		output_tuples = clamp_row_est(output_tuples *
									  clauselist_selectivity(root,
															 quals,
															 0,
															 JOIN_INNER,
															 NULL));
	}

	path->rows = output_tuples;
	path->disabled_nodes = disabled_nodes;
	path->startup_cost = startup_cost;
	path->total_cost = total_cost;
}

/*
 * get_windowclause_startup_tuples
 * 		估算在能够输出第一个 WindowAgg 元组之前，需要从 WindowAgg 的
 * 		子节点获取多少个元组。
 *
 * 需要读取多少元组取决于 WindowClause。例如，既无 PARTITION BY 也无
 * ORDER BY 的 WindowClause 需要读取并聚合所有子节点元组后，WindowAgg
 * 才能输出任何内容。如果存在 PARTITION BY，则只需查看第一个分区中的
 * 元组。这里我们尝试估算对于给定的 WindowClause，在输出第一个元组之前，
 * WindowAgg 需要读取多少个 "input_tuples"。
 */
static double
get_windowclause_startup_tuples(PlannerInfo *root, WindowClause *wc,
								double input_tuples)
{
	int			frameOptions = wc->frameOptions;
	double		partition_tuples;
	double		return_tuples;
	double		peer_tuples;

	/*
	 * 首先，弄清大概会有多少个分区，并根据该估算值设置 partition_tuples。
	 */
	if (wc->partitionClause != NIL)
	{
		double		num_partitions;
		List	   *partexprs = get_sortgrouplist_exprs(wc->partitionClause,
														root->parse->targetList);

		num_partitions = estimate_num_groups(root, partexprs, input_tuples,
											 NULL, NULL);
		list_free(partexprs);

		partition_tuples = input_tuples / num_partitions;
	}
	else
	{
		/* 所有元组都属于同一个分区 */
		partition_tuples = input_tuples;
	}

	/* 估算每个同等行组（peer group）中的元组数 */
	if (wc->orderClause != NIL)
	{
		double		num_groups;
		List	   *orderexprs;

		orderexprs = get_sortgrouplist_exprs(wc->orderClause,
											 root->parse->targetList);

		/* 估算分区中有多少个同等行组 */
		num_groups = estimate_num_groups(root, orderexprs,
										 partition_tuples, NULL,
										 NULL);
		list_free(orderexprs);
		peer_tuples = partition_tuples / num_groups;
	}
	else
	{
		/* 没有 ORDER BY，因此每个同等行组仅包含 1 个元组 */
		peer_tuples = 1.0;
	}

	if (frameOptions & FRAMEOPTION_END_UNBOUNDED_FOLLOWING)
	{
		/* 包含全部分区行 */
		return_tuples = partition_tuples;
	}
	else if (frameOptions & FRAMEOPTION_END_CURRENT_ROW)
	{
		if (frameOptions & FRAMEOPTION_ROWS)
		{
			/* 仅计入当前行 */
			return_tuples = 1.0;
		}
		else if (frameOptions & (FRAMEOPTION_RANGE | FRAMEOPTION_GROUPS))
		{
			/*
			 * 处于 RANGE/GROUPS 模式时更为复杂。如果没有 ORDER BY，则分区中的所有
			 * 行都是同等行，否则需要读取第一组同等行。
			 */
			if (wc->orderClause == NIL)
				return_tuples = partition_tuples;
			else
				return_tuples = peer_tuples;
		}
		else
		{
			/*
			 * 出现了我们尚未支持的新情况？这需要关注。与此同时我们暂时返回 1.0。
			 */
			Assert(false);
			return_tuples = 1.0;
		}
	}
	else if (frameOptions & FRAMEOPTION_END_OFFSET_PRECEDING)
	{
		/*
		 * BETWEEN ... AND N PRECEDING 仅在经过 N 个 ROWS/RANGES/GROUPS 后
		 * 才需要读取 WindowAgg 的子节点。N 可以为 0 但不能为负，因此我们假定
		 * 只需要读取当前行即可获取第一个 WindowAgg 行。
		 */
		return_tuples = 1.0;
	}
	else if (frameOptions & FRAMEOPTION_END_OFFSET_FOLLOWING)
	{
		Const	   *endOffset = (Const *) wc->endOffset;
		double		end_offset_value;

		/* 尝试确定 endOffset 中指定的值。 */
		if (IsA(endOffset, Const))
		{
			if (endOffset->constisnull)
			{
				/*
				 * 不允许 NULL，但目前没有代码在遇到 NULL Const 时报错。我们只有在执行
				 * 期间才会发现这一点。目前先假装一切正常，并假定仅需要第一个
				 * row/range/group。
				 */
				end_offset_value = 1.0;
			}
			else
			{
				switch (endOffset->consttype)
				{
					case INT2OID:
						end_offset_value =
							(double) DatumGetInt16(endOffset->constvalue);
						break;
					case INT4OID:
						end_offset_value =
							(double) DatumGetInt32(endOffset->constvalue);
						break;
					case INT8OID:
						end_offset_value =
							(double) DatumGetInt64(endOffset->constvalue);
						break;
					default:
						end_offset_value =
							partition_tuples / peer_tuples *
							DEFAULT_INEQ_SEL;
						break;
				}
			}
		}
		else
		{
			/*
			 * 当结束边界不是 Const 时，我们只能靠猜。这里直接使用 DEFAULT_INEQ_SEL。
			 */
			end_offset_value =
				partition_tuples / peer_tuples * DEFAULT_INEQ_SEL;
		}

		if (frameOptions & FRAMEOPTION_ROWS)
		{
			/* 包含 N FOLLOWING 以及当前行 */
			return_tuples = end_offset_value + 1.0;
		}
		else if (frameOptions & (FRAMEOPTION_RANGE | FRAMEOPTION_GROUPS))
		{
			/* 包含 N FOLLOWING 的范围/组以及初始范围/组 */
			return_tuples = peer_tuples * (end_offset_value + 1.0);
		}
		else
		{
			/*
			 * 出现了我们尚未支持的新情况？这需要关注。与此同时我们暂时返回 1.0。
			 */
			Assert(false);
			return_tuples = 1.0;
		}
	}
	else
	{
		/*
		 * 出现了我们尚未支持的新情况？这需要关注。与此同时我们暂时返回 1.0。
		 */
		Assert(false);
		return_tuples = 1.0;
	}

	if (wc->partitionClause != NIL || wc->orderClause != NIL)
	{
		/*
		 * 将返回值上限限制为估算的分区元组数，并计入 WindowAgg 为确认下一个元组
		 * 不属于同一分区或同等行组而需要额外读取的一个元组。
		 */
		return_tuples = Min(return_tuples + 1.0, partition_tuples);
	}
	else
	{
		/*
		 * 将返回值限制上限，使其永远不会高于分区中的预期元组数。
		 */
		return_tuples = Min(return_tuples, partition_tuples);
	}

	/*
	 * 我们无需担心任何 EXCLUDE 选项，因为这些选项仅排除参与聚合的行，而不排除
	 * 从 WindowAgg 子节点读取的行。
	 */

	return clamp_row_est(return_tuples);
}

/*
 * cost_windowagg
 * 		确定并返回执行 WindowAgg 计划节点的代价，包括其输入的代价。
 *
 * 假定输入已适当排序。
 */
void
cost_windowagg(Path *path, PlannerInfo *root,
			   List *windowFuncs, WindowClause *winclause,
			   int input_disabled_nodes,
			   Cost input_startup_cost, Cost input_total_cost,
			   double input_tuples)
{
	Cost		startup_cost;
	Cost		total_cost;
	double		startup_tuples;
	int			numPartCols;
	int			numOrderCols;
	ListCell   *lc;

	numPartCols = list_length(winclause->partitionClause);
	numOrderCols = list_length(winclause->orderClause);

	startup_cost = input_startup_cost;
	total_cost = input_total_cost;

	/*
	 * 假定窗口函数在每个元组上的代价为其声明的执行代价加上其输入表达式的
	 * 求值代价。由于它们实际上可能在每个周期中于多行上求值其输入，这可能会
	 * 严重低估；但在无法得知窗口函数将获取多少行的情况下，很难做得更好。
	 * 无论如何，这对所有内置窗口函数都是不错的估算，所以目前先这样做。
	 */
	foreach(lc, windowFuncs)
	{
		WindowFunc *wfunc = lfirst_node(WindowFunc, lc);
		Cost		wfunccost;
		QualCost	argcosts;

		argcosts.startup = argcosts.per_tuple = 0;
		add_function_cost(root, wfunc->winfnoid, (Node *) wfunc,
						  &argcosts);
		startup_cost += argcosts.startup;
		wfunccost = argcosts.per_tuple;

		/* 同时将输入表达式的代价添加到每输入行代价中 */
		cost_qual_eval_node(&argcosts, (Node *) wfunc->args, root);
		startup_cost += argcosts.startup;
		wfunccost += argcosts.per_tuple;

		/*
		 * 将过滤器的代价添加到每输入行代价中。XXX 我们应该根据过滤器选择率
		 * 降低输入表达式的代价。
		 */
		cost_qual_eval_node(&argcosts, (Node *) wfunc->aggfilter, root);
		startup_cost += argcosts.startup;
		wfunccost += argcosts.per_tuple;

		total_cost += wfunccost * input_tuples;
	}

	/*
	 * 我们还对每个元组的每个分组列收取 cpu_operator_cost 用于分组比较，
	 * 并收取每元组 cpu_tuple_cost 用于一般开销。
	 *
	 * XXX 这忽略了数据溢出 work_mem 时假脱机写入磁盘的代价。迟早应该将其
	 * 计入。
	 */
	total_cost += cpu_operator_cost * (numPartCols + numOrderCols) * input_tuples;
	total_cost += cpu_tuple_cost * input_tuples;

	path->rows = input_tuples;
	path->disabled_nodes = input_disabled_nodes;
	path->startup_cost = startup_cost;
	path->total_cost = total_cost;

	/*
	 * 此外，还要考虑为了从 WindowAgg 产生第一个元组需要从子节点读取多少个
	 * 元组。为此，我们将运行代价（不包含启动代价的总代价）按估算的启动元组数
	 * 分摊。我们已经计入了子节点的启动代价，因此仅当估算的启动元组数大于
	 * 1.0 时才需要这样做。
	 */
	startup_tuples = get_windowclause_startup_tuples(root, winclause,
													 input_tuples);

	if (startup_tuples > 1.0)
		path->startup_cost += (total_cost - startup_cost) / input_tuples *
			(startup_tuples - 1.0);
}

/*
 * cost_group
 * 		确定并返回执行 Group 计划节点的代价，包括其输入的代价。
 *
 * 注意：调用方必须确保输入代价对应已适当排序的输入。
 */
void
cost_group(Path *path, PlannerInfo *root,
		   int numGroupCols, double numGroups,
		   List *quals,
		   int input_disabled_nodes,
		   Cost input_startup_cost, Cost input_total_cost,
		   double input_tuples)
{
	double		output_tuples;
	Cost		startup_cost;
	Cost		total_cost;

	output_tuples = numGroups;
	startup_cost = input_startup_cost;
	total_cost = input_total_cost;

	/*
	 * 对每个输入元组的每次比较收取一次 cpu_operator_cost。我们假定所有列
	 * 在绝大多数元组上都会进行比较。
	 */
	total_cost += cpu_operator_cost * input_tuples * numGroupCols;

	/*
	 * 如果存在过滤条件（HAVING 过滤条件），计入其代价和选择率。
	 */
	if (quals)
	{
		QualCost	qual_cost;

		cost_qual_eval(&qual_cost, quals, root);
		startup_cost += qual_cost.startup;
		total_cost += qual_cost.startup + output_tuples * qual_cost.per_tuple;

		output_tuples = clamp_row_est(output_tuples *
									  clauselist_selectivity(root,
															 quals,
															 0,
															 JOIN_INNER,
															 NULL));
	}

	path->rows = output_tuples;
	path->disabled_nodes = input_disabled_nodes;
	path->startup_cost = startup_cost;
	path->total_cost = total_cost;
}

/*
 * initial_cost_nestloop
 * 	  对嵌套循环连接（nestloop join）路径代价的初步估算。
 *
 * 此函数必须快速生成路径启动代价和总代价的下界估算值。如果无法使用
 * 这些下界将提议的路径排除，就会调用 final_cost_nestloop 来获取最终
 * 估算值。
 *
 * 本函数与 final_cost_nestloop 之间的确切分工是它们内部私有的，体现了
 * 初步估算速度与获得紧下界之间的权衡。我们选择在此不检查连接过滤条件，
 * 因为那是计算中迄今最昂贵的部分。最终结果是：CPU 代价的考量必须留给
 * 第二阶段；而且对于 SEMI/ANTI 连接，我们也必须推迟纳入内路径的运行代价。
 *
 * "workspace" 用于填入 startup_cost、total_cost，以及或许供
 * final_cost_nestloop 使用的其他数据
 * "jointype" 是要执行的连接类型
 * "outer_path" 是连接的外输入
 * "inner_path" 是连接的内输入
 * "extra" 包含关于连接的杂项信息
 */
void
initial_cost_nestloop(PlannerInfo *root, JoinCostWorkspace *workspace,
					  JoinType jointype, uint64 enable_mask,
					  Path *outer_path, Path *inner_path,
					  JoinPathExtraData *extra)
{
	int			disabled_nodes;
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	double		outer_path_rows = outer_path->rows;
	Cost		inner_rescan_start_cost;
	Cost		inner_rescan_total_cost;
	Cost		inner_run_cost;
	Cost		inner_rescan_run_cost;

	/* 统计已禁用节点数。 */
	disabled_nodes = (extra->pgs_mask & enable_mask) == enable_mask ? 0 : 1;
	disabled_nodes += inner_path->disabled_nodes;
	disabled_nodes += outer_path->disabled_nodes;

	/* 估算重新扫描内关系的代价 */
	cost_rescan(root, inner_path,
				&inner_rescan_start_cost,
				&inner_rescan_total_cost);

	/* 源数据代价 */

	/*
	 * 注意：显然，在开始返回元组之前，我们必须同时支付外路径和内路径的
	 * startup_cost，因此连接的启动代价是二者之和。我们还将多次支付内路径
	 * 的重新扫描启动代价。
	 */
	startup_cost += outer_path->startup_cost + inner_path->startup_cost;
	run_cost += outer_path->total_cost - outer_path->startup_cost;
	if (outer_path_rows > 1)
		run_cost += (outer_path_rows - 1) * inner_rescan_start_cost;

	inner_run_cost = inner_path->total_cost - inner_path->startup_cost;
	inner_rescan_run_cost = inner_rescan_total_cost - inner_rescan_start_cost;

	if (jointype == JOIN_SEMI || jointype == JOIN_ANTI ||
		extra->inner_unique)
	{
		/*
		 * 对于 SEMI 或 ANTI 连接，或者如果已知 innerrel 唯一，执行器会在首次
		 * 匹配后停止。
		 *
		 * 要获得靠谱的估算值需要检查连接过滤条件，我们选择将其推迟到
		 * final_cost_nestloop 中。
		 */

		/* 为 final_cost_nestloop 保存私有数据 */
		workspace->inner_run_cost = inner_run_cost;
		workspace->inner_rescan_run_cost = inner_rescan_run_cost;
	}
	else
	{
		/* 常规情况；我们将为每个外表行扫描整个输入关系 */
		run_cost += inner_run_cost;
		if (outer_path_rows > 1)
			run_cost += (outer_path_rows - 1) * inner_rescan_run_cost;
	}

	/* CPU 代价留待后续计算 */

	/* 公开结果字段 */
	workspace->disabled_nodes = disabled_nodes;
	workspace->startup_cost = startup_cost;
	workspace->total_cost = startup_cost + run_cost;
	/* 为 final_cost_nestloop 保存私有数据 */
	workspace->run_cost = run_cost;
}

/*
 * final_cost_nestloop
 * 	  对嵌套循环连接（nestloop join）路径代价和结果大小的最终估算。
 *
 * "path" 除 rows 和 cost 字段外均已填好
 * "workspace" 是来自 initial_cost_nestloop 的结果
 * "extra" 包含关于连接的杂项信息
 */
void
final_cost_nestloop(PlannerInfo *root, NestPath *path,
					JoinCostWorkspace *workspace,
					JoinPathExtraData *extra)
{
	Path	   *outer_path = path->jpath.outerjoinpath;
	Path	   *inner_path = path->jpath.innerjoinpath;
	double		outer_path_rows = outer_path->rows;
	double		inner_path_rows = inner_path->rows;
	Cost		startup_cost = workspace->startup_cost;
	Cost		run_cost = workspace->run_cost;
	Cost		cpu_per_tuple;
	QualCost	restrict_qual_cost;
	double		ntuples;

	/* 设置已禁用节点数。 */
	path->jpath.path.disabled_nodes = workspace->disabled_nodes;

	/* 保护下方关于行数不为零的一些假设 */
	if (outer_path_rows <= 0)
		outer_path_rows = 1;
	if (inner_path_rows <= 0)
		inner_path_rows = 1;
	/* 用正确的行数估算标记路径 */
	if (path->jpath.path.param_info)
		path->jpath.path.rows = path->jpath.path.param_info->ppi_rows;
	else
		path->jpath.path.rows = path->jpath.path.parent->rows;

	/* 对于部分路径，缩放行数估算值。 */
	if (path->jpath.path.parallel_workers > 0)
	{
		double		parallel_divisor = get_parallel_divisor(&path->jpath.path);

		path->jpath.path.rows =
			clamp_row_est(path->jpath.path.rows / parallel_divisor);
	}

	/* 内关系源数据的代价（我们已处理完外关系） */

	if (path->jpath.jointype == JOIN_SEMI || path->jpath.jointype == JOIN_ANTI ||
		extra->inner_unique)
	{
		/*
		 * 对于 SEMI 或 ANTI 连接，或者如果已知 innerrel 唯一，执行器会在首次
		 * 匹配后停止。
		 */
		Cost		inner_run_cost = workspace->inner_run_cost;
		Cost		inner_rescan_run_cost = workspace->inner_rescan_run_cost;
		double		outer_matched_rows;
		double		outer_unmatched_rows;
		Selectivity inner_scan_frac;

		/*
		 * 对于至少有一个匹配的外关系行，如果匹配分布均匀，我们可以预期内扫描
		 * 会在扫描内关系行的 1/(match_count+1) 比例后停止。由于它们可能分布
		 * 得并不完全均匀，我们对该比例应用 2.0 的模糊因子。（如果使用更大的
		 * 模糊因子，就必须将 inner_scan_frac 上限截断为至多 1.0；但因为
		 * match_count 至少为 1，目前无需这样的截断。）
		 */
		outer_matched_rows = rint(outer_path_rows * extra->semifactors.outer_match_frac);
		outer_unmatched_rows = outer_path_rows - outer_matched_rows;
		inner_scan_frac = 2.0 / (extra->semifactors.match_count + 1.0);

		/*
		 * 计算处理的元组数（而非发射的元组数！）。首先计入成功匹配的外表行。
		 */
		ntuples = outer_matched_rows * inner_path_rows * inner_scan_frac;

		/*
		 * 现在我们需要估算扫描内关系的实际代价，由于提前停止扫描，该代价可能
		 * 远低于 N 倍的 inner_run_cost。我们考虑两种情况。如果内路径是将所有
		 * joinquals 用作 indexquals 的索引扫描，那么不匹配的外表行会导致索引
		 * 扫描不返回任何行，这可能相当便宜。否则，执行器将不得不为不匹配的行
		 * 扫描整个内关系；那就没这么便宜了。
		 */
		if (has_indexed_join_quals(path))
		{
			/*
			 * 成功匹配的外表行仅需扫描内关系的 inner_scan_frac 比例。在这种情况下，
			 * 即使 full inner_run_cost 大于 inner_rescan_run_cost，我们也不需要收取
			 * 完整的 inner_run_cost，因为可以假定没有任何内扫描会扫描完整个内关系。
			 * 因此，即使物化降低了重新扫描代价，也可以假定所有内扫描执行的代价都
			 * 只是完整代价的一部分。撰写此注释时，物化内扫描不可能到达此处，因此
			 * inner_run_cost 和 inner_rescan_run_cost 无论如何都相同；但以防万一，
			 * 对第一个匹配元组使用 inner_run_cost，对后续元组使用
			 * inner_rescan_run_cost。
			 */
			run_cost += inner_run_cost * inner_scan_frac;
			if (outer_matched_rows > 1)
				run_cost += (outer_matched_rows - 1) * inner_rescan_run_cost * inner_scan_frac;

			/*
			 * 加上为不匹配外表行执行内扫描的代价。我们将其估算为与非空扫描返回
			 * 第一个元组的代价相同。由于我们之前已经使用过一次 inner_run_cost，
			 * 因此认为这些都是重新扫描。
			 */
			run_cost += outer_unmatched_rows *
				inner_rescan_run_cost / inner_path_rows;

			/*
			 * 对于不匹配的行，我们根本不会求值任何过滤条件，因此不要将它们添加到
			 * ntuples 中。
			 */
		}
		else
		{
			/*
			 * 这里的一个复杂因素是重新扫描可能比首次扫描更便宜。如果我们从未一直
			 * 扫描到内关系的末尾，那么（视计划类型而定）可能永远不会支付完整的内
			 * 首次扫描运行代价。然而很难估算是否会发生这种情况（而且只要存在任何
			 * 不匹配的外表行，这就不会发生！），所以保守起见，总是收取一次完整的
			 * 首次扫描代价。我们认为此项费用对应第一个不匹配的外表行；除非估算中
			 * 没有不匹配的外表行，此时就将其算在第一个匹配的外表行头上。
			 */

			/* 首先，将所有不匹配的连接元组计入已处理元组 */
			ntuples += outer_unmatched_rows * inner_path_rows;

			/* 现在加上强制的完整扫描，并递减相应的计数 */
			run_cost += inner_run_cost;
			if (outer_unmatched_rows >= 1)
				outer_unmatched_rows -= 1;
			else
				outer_matched_rows -= 1;

			/* 为其余有匹配的外表元组加上内运行代价 */
			if (outer_matched_rows > 0)
				run_cost += outer_matched_rows * inner_rescan_run_cost * inner_scan_frac;

			/* 为其余不匹配的外表元组加上内运行代价 */
			if (outer_unmatched_rows > 0)
				run_cost += outer_unmatched_rows * inner_rescan_run_cost;
		}
	}
	else
	{
		/* 常规情况的源代价已包含在初步估算中 */

		/* 计算处理的元组数（而非发射的元组数！） */
		ntuples = outer_path_rows * inner_path_rows;
	}

	/* CPU 代价 */
	cost_qual_eval(&restrict_qual_cost, path->jpath.joinrestrictinfo, root);
	startup_cost += restrict_qual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + restrict_qual_cost.per_tuple;
	run_cost += cpu_per_tuple * ntuples;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->jpath.path.pathtarget->cost.startup;
	run_cost += path->jpath.path.pathtarget->cost.per_tuple * path->jpath.path.rows;

	path->jpath.path.startup_cost = startup_cost;
	path->jpath.path.total_cost = startup_cost + run_cost;
}

/*
 * initial_cost_mergejoin
 * 	  对归并连接（mergejoin）路径代价的初步估算。
 *
 * 此函数必须快速生成路径启动代价和总代价的下界估算值。如果无法使用
 * 这些下界将提议的路径排除，就会调用 final_cost_mergejoin 来获取最终
 * 估算值。
 *
 * 本函数与 final_cost_mergejoin 之间的确切分工是它们内部私有的，体现了
 * 初步估算速度与获得紧下界之间的权衡。我们选择在此不检查连接过滤条件，
 * 但获取扫描选择率估算值除外，因为它确实至关重要（不过幸运的是，使用
 * 缓存使其获取代价保持在合理范围内）。
 * 我们也假定 cost_sort/cost_incremental_sort 足够便宜，可以在此处使用。
 *
 * "workspace" 用于填入 startup_cost、total_cost，以及或许供
 * final_cost_mergejoin 使用的其他数据
 * "jointype" 是要执行的连接类型
 * "mergeclauses" 是用作归并子句的连接子句列表
 * "outer_path" 是连接的外输入
 * "inner_path" 是连接的内输入
 * "outersortkeys" 是外路径的排序键列表
 * "innersortkeys" 是内路径的排序键列表
 * "outer_presorted_keys" 是外路径的预排序键数量
 * "extra" 包含关于连接的杂项信息
 *
 * 注意：如果因为相应的源路径已经有序而无需显式排序，outersortkeys 和
 * innersortkeys 应为 NIL。
 */
void
initial_cost_mergejoin(PlannerInfo *root, JoinCostWorkspace *workspace,
					   JoinType jointype,
					   List *mergeclauses,
					   Path *outer_path, Path *inner_path,
					   List *outersortkeys, List *innersortkeys,
					   int outer_presorted_keys,
					   JoinPathExtraData *extra)
{
	int			disabled_nodes;
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	double		outer_path_rows = outer_path->rows;
	double		inner_path_rows = inner_path->rows;
	Cost		inner_run_cost;
	double		outer_rows,
				inner_rows,
				outer_skip_rows,
				inner_skip_rows;
	Selectivity outerstartsel,
				outerendsel,
				innerstartsel,
				innerendsel;
	Path		sort_path;		/* 用于存放 cost_sort/cost_incremental_sort 结果的
 * 占位变量 */

	/* 保护下方关于行数不为零的一些假设 */
	if (outer_path_rows <= 0)
		outer_path_rows = 1;
	if (inner_path_rows <= 0)
		inner_path_rows = 1;

	/*
	 * 归并连接一旦耗尽任一输入流就会停止（除非是外连接，此时外侧无论如何都
	 * 必须扫描到底）。估算实际需要扫描的左输入和右输入的比例。同样，我们
	 * 可以估算在找到第一个连接对之前将要跳过的行数，这应计入启动代价。我们
	 * 仅为此使用第一个（最重要的）归并子句。由于 mergejoinscansel() 是相当
	 * 昂贵的计算，我们将结果缓存在归并子句的 RestrictInfo 中。
	 */
	if (mergeclauses && jointype != JOIN_FULL)
	{
		RestrictInfo *firstclause = (RestrictInfo *) linitial(mergeclauses);
		List	   *opathkeys;
		List	   *ipathkeys;
		PathKey    *opathkey;
		PathKey    *ipathkey;
		MergeScanSelCache *cache;

		/* 获取输入路径键以确定排序顺序细节 */
		opathkeys = outersortkeys ? outersortkeys : outer_path->pathkeys;
		ipathkeys = innersortkeys ? innersortkeys : inner_path->pathkeys;
		Assert(opathkeys);
		Assert(ipathkeys);
		opathkey = (PathKey *) linitial(opathkeys);
		ipathkey = (PathKey *) linitial(ipathkeys);
		/* 调试检查 */
		if (opathkey->pk_opfamily != ipathkey->pk_opfamily ||
			opathkey->pk_eclass->ec_collation != ipathkey->pk_eclass->ec_collation ||
			opathkey->pk_cmptype != ipathkey->pk_cmptype ||
			opathkey->pk_nulls_first != ipathkey->pk_nulls_first)
			elog(ERROR, "left and right pathkeys do not match in mergejoin");

		/* 带缓存地获取选择率 */
		cache = cached_scansel(root, firstclause, opathkey);

		if (bms_is_subset(firstclause->left_relids,
						  outer_path->parent->relids))
		{
			/* 子句左侧为外侧 */
			outerstartsel = cache->leftstartsel;
			outerendsel = cache->leftendsel;
			innerstartsel = cache->rightstartsel;
			innerendsel = cache->rightendsel;
		}
		else
		{
			/* 子句左侧为内侧 */
			outerstartsel = cache->rightstartsel;
			outerendsel = cache->rightendsel;
			innerstartsel = cache->leftstartsel;
			innerendsel = cache->leftendsel;
		}
		if (jointype == JOIN_LEFT ||
			jointype == JOIN_ANTI)
		{
			outerstartsel = 0.0;
			outerendsel = 1.0;
		}
		else if (jointype == JOIN_RIGHT ||
				 jointype == JOIN_RIGHT_ANTI)
		{
			innerstartsel = 0.0;
			innerendsel = 1.0;
		}
	}
	else
	{
		/* 处理无子句或全归并连接 */
		outerstartsel = innerstartsel = 0.0;
		outerendsel = innerendsel = 1.0;
	}

	/*
	 * 将选择率转换为行数。我们强制 outer_rows 和 inner_rows 至少为 1，
	 * 但 skip_rows 估算值可以为零。
	 */
	outer_skip_rows = rint(outer_path_rows * outerstartsel);
	inner_skip_rows = rint(inner_path_rows * innerstartsel);
	outer_rows = clamp_row_est(outer_path_rows * outerendsel);
	inner_rows = clamp_row_est(inner_path_rows * innerendsel);

	Assert(outer_skip_rows <= outer_rows);
	Assert(inner_skip_rows <= inner_rows);

	/*
	 * 重新调整扫描选择率以计入上述取整。这通常影响不大，但当输入中只有
	 * 几行时，不这样做会导致很大的百分比误差。
	 */
	outerstartsel = outer_skip_rows / outer_path_rows;
	innerstartsel = inner_skip_rows / inner_path_rows;
	outerendsel = outer_rows / outer_path_rows;
	innerendsel = inner_rows / inner_path_rows;

	Assert(outerstartsel <= outerendsel);
	Assert(innerstartsel <= innerendsel);

	/*
	 * 直到进入 final_cost_mergejoin() 时，我们才会决定是否物化内路径，因此
	 * 不知道该将 pgs_mask 与 PGS_MERGEJOIN_PLAIN 还是
	 * PGS_MERGEJOIN_MATERIALIZE 进行检查。相反，我们在此只计入任何子节点，
	 * 并假定此节点本身未被禁用；细节可在 final_cost_mergejoin() 中理清。
	 *
	 * （如果 PGS_MERGEJOIN_PLAIN 和 PGS_MERGEJOIN_MATERIALIZE 均被禁用，
	 * 我们可以更精确地在此阶段将 disabled_nodes 设为 1，但这似乎违背了让
	 * 本函数快速生成最终代价的乐观近似这一初衷。）
	 */
	disabled_nodes = 0;

	/* 源数据代价 */

	if (outersortkeys)			/* 是否需要对外部排序？ */
	{
		/*
		 * 我们可以断言外路径尚未针对归并连接适当排序；否则 outersortkeys
		 * 本应被设为 NIL。
		 */
		Assert(!pathkeys_contained_in(outersortkeys, outer_path->pathkeys));

		/*
		 * 如果启用了增量排序且存在预排序键，我们选择使用增量排序；否则使用
		 * 全量排序。
		 */
		if (enable_incremental_sort && outer_presorted_keys > 0)
		{
			cost_incremental_sort(&sort_path,
								  root,
								  outersortkeys,
								  outer_presorted_keys,
								  outer_path->disabled_nodes,
								  outer_path->startup_cost,
								  outer_path->total_cost,
								  outer_path_rows,
								  outer_path->pathtarget->width,
								  0.0,
								  work_mem,
								  -1.0);
		}
		else
		{
			cost_sort(&sort_path,
					  root,
					  outersortkeys,
					  outer_path->disabled_nodes,
					  outer_path->total_cost,
					  outer_path_rows,
					  outer_path->pathtarget->width,
					  0.0,
					  work_mem,
					  -1.0);
		}

		disabled_nodes += sort_path.disabled_nodes;
		startup_cost += sort_path.startup_cost;
		startup_cost += (sort_path.total_cost - sort_path.startup_cost)
			* outerstartsel;
		run_cost += (sort_path.total_cost - sort_path.startup_cost)
			* (outerendsel - outerstartsel);
	}
	else
	{
		disabled_nodes += outer_path->disabled_nodes;
		startup_cost += outer_path->startup_cost;
		startup_cost += (outer_path->total_cost - outer_path->startup_cost)
			* outerstartsel;
		run_cost += (outer_path->total_cost - outer_path->startup_cost)
			* (outerendsel - outerstartsel);
	}

	if (innersortkeys)			/* 是否需要对内部排序？ */
	{
		/*
		 * 我们可以断言内路径尚未针对归并连接适当排序；否则 innersortkeys
		 * 本应被设为 NIL。
		 */
		Assert(!pathkeys_contained_in(innersortkeys, inner_path->pathkeys));

		/*
		 * 我们不对内路径考虑增量排序，因为增量排序不支持 mark/restore。
		 */

		cost_sort(&sort_path,
				  root,
				  innersortkeys,
				  inner_path->disabled_nodes,
				  inner_path->total_cost,
				  inner_path_rows,
				  inner_path->pathtarget->width,
				  0.0,
				  work_mem,
				  -1.0);
		disabled_nodes += sort_path.disabled_nodes;
		startup_cost += sort_path.startup_cost;
		startup_cost += (sort_path.total_cost - sort_path.startup_cost)
			* innerstartsel;
		inner_run_cost = (sort_path.total_cost - sort_path.startup_cost)
			* (innerendsel - innerstartsel);
	}
	else
	{
		disabled_nodes += inner_path->disabled_nodes;
		startup_cost += inner_path->startup_cost;
		startup_cost += (inner_path->total_cost - inner_path->startup_cost)
			* innerstartsel;
		inner_run_cost = (inner_path->total_cost - inner_path->startup_cost)
			* (innerendsel - innerstartsel);
	}

	/*
	 * 我们还无法确定是否会发生重新扫描，或是否应该对内输入执行物化。
	 * 无论重新扫描和物化考量如何，内输入可能的最小代价都是 inner_run_cost。
	 * 我们将其包含在 workspace->total_cost 中，但暂不包含在 run_cost 中。
	 */

	/* CPU 代价留待后续计算 */

	/* 公开结果字段 */
	workspace->disabled_nodes = disabled_nodes;
	workspace->startup_cost = startup_cost;
	workspace->total_cost = startup_cost + run_cost + inner_run_cost;
	/* 为 final_cost_mergejoin 保存私有数据 */
	workspace->run_cost = run_cost;
	workspace->inner_run_cost = inner_run_cost;
	workspace->outer_rows = outer_rows;
	workspace->inner_rows = inner_rows;
	workspace->outer_skip_rows = outer_skip_rows;
	workspace->inner_skip_rows = inner_skip_rows;
}

/*
 * final_cost_mergejoin
 * 	  对归并连接（mergejoin）路径代价和结果大小的最终估算。
 *
 * 与其他 costsize 函数不同，本例程实际上做出两项决策：执行器是否需要
 * 执行 mark/restore，以及是否应当物化内路径。从逻辑上讲，构建独立路径
 * 来测试这些替代方案会更干净，但那需要重复大部分代价计算，而代价计算
 * 并不那么便宜。由于这些选择不会影响输出路径键或启动代价，只影响总代价，
 * 因此不可能想保留多条路径。所以在此做出决策并记录到路径的
 * skip_mark_restore 和 materialize_inner 字段中似乎是最好的做法。
 *
 * mark/restore 开销通常是必需的，但如果我们知道执行器对每个外表元组
 * 只需找到一个匹配项，且 mergeclauses 足以标识匹配项，就可以跳过它。
 *
 * 如果我们需要 mark/restore，且要么内路径不支持 mark/restore，要么使用
 * 插入的 Material 节点来处理 mark/restore 更便宜，我们就物化内路径。
 *
 * "path" 除 rows、cost 字段以及 skip_mark_restore 和 materialize_inner
 * 外均已填好
 * "workspace" 是来自 initial_cost_mergejoin 的结果
 * "extra" 包含关于连接的杂项信息
 */
void
final_cost_mergejoin(PlannerInfo *root, MergePath *path,
					 JoinCostWorkspace *workspace,
					 JoinPathExtraData *extra)
{
	Path	   *outer_path = path->jpath.outerjoinpath;
	Path	   *inner_path = path->jpath.innerjoinpath;
	double		inner_path_rows = inner_path->rows;
	List	   *mergeclauses = path->path_mergeclauses;
	List	   *innersortkeys = path->innersortkeys;
	Cost		startup_cost = workspace->startup_cost;
	Cost		run_cost = workspace->run_cost;
	Cost		inner_run_cost = workspace->inner_run_cost;
	double		outer_rows = workspace->outer_rows;
	double		inner_rows = workspace->inner_rows;
	double		outer_skip_rows = workspace->outer_skip_rows;
	double		inner_skip_rows = workspace->inner_skip_rows;
	Cost		cpu_per_tuple,
				bare_inner_cost,
				mat_inner_cost;
	QualCost	merge_qual_cost;
	QualCost	qp_qual_cost;
	double		mergejointuples,
				rescannedtuples;
	double		rescanratio;
	uint64		enable_mask = 0;

	/* 保护下方关于行数不为零的一些假设 */
	if (inner_path_rows <= 0)
		inner_path_rows = 1;

	/* 用正确的行数估算标记路径 */
	if (path->jpath.path.param_info)
		path->jpath.path.rows = path->jpath.path.param_info->ppi_rows;
	else
		path->jpath.path.rows = path->jpath.path.parent->rows;

	/* 对于部分路径，缩放行数估算值。 */
	if (path->jpath.path.parallel_workers > 0)
	{
		double		parallel_divisor = get_parallel_divisor(&path->jpath.path);

		path->jpath.path.rows =
			clamp_row_est(path->jpath.path.rows / parallel_divisor);
	}

	/*
	 * 分别计算 mergequals 和 qpquals（其他约束子句）的代价。
	 */
	cost_qual_eval(&merge_qual_cost, mergeclauses, root);
	cost_qual_eval(&qp_qual_cost, path->jpath.joinrestrictinfo, root);
	qp_qual_cost.startup -= merge_qual_cost.startup;
	qp_qual_cost.per_tuple -= merge_qual_cost.per_tuple;

	/*
	 * 对于 SEMI 或 ANTI 连接，或者如果已知 innerrel 唯一，执行器会在首次
	 * 匹配后停止扫描匹配项。当所有连接子句都是归并子句时，这意味着我们永远
	 * 无需回退归并位置，因此可以跳过 mark/restore 开销。
	 */
	if ((path->jpath.jointype == JOIN_SEMI ||
		 path->jpath.jointype == JOIN_ANTI ||
		 extra->inner_unique) &&
		(list_length(path->jpath.joinrestrictinfo) ==
		 list_length(path->path_mergeclauses)))
		path->skip_mark_restore = true;
	else
		path->skip_mark_restore = false;

	/*
	 * 获取通过 mergequals 的近似元组数。这里使用 approx_tuple_count，因为
	 * 我们需要按 JOIN_INNER 语义完成估算。
	 */
	mergejointuples = approx_tuple_count(root, &path->jpath, mergeclauses);

	/*
	 * 当外关系中存在相等的归并键时，归并连接必须重新扫描内关系中任何匹配的
	 * 元组。这意味着要重新获取内表元组；我们必须估算这种情况发生的频率。
	 *
	 * 对于常规的内连接和外连接，重新获取的次数可以近似估算为归并连接输出
	 * 大小减去内关系大小。假定非重复键值为 1, 2, ...，将每个键值在外关系
	 * 中的个数记为 m1, m2, ...；在内关系中记为 n1, n2, ...。于是我们有：
	 *
	 * 连接大小 = m1 * n1 + m2 * n2 + ...
	 *
	 * 重新扫描的元组数 = (m1 - 1) * n1 + (m2 - 1) * n2 + ... = m1 * n1 +
	 * m2 * n2 + ... - (n1 + n2 + ...) = 连接大小 - 内关系大小
	 *
	 * 此方程对没有内表匹配的外表元组（nk = 0）正确有效，但对没有外表匹配的
	 * 内表元组（mk = 0）不成立；我们实际上从重新扫描的元组数中减去了它们，
	 * 而本不应如此。能否在不执行昂贵的选择率计算的情况下做得更好？
	 *
	 * 如果我们完全不需要 mark/restore，或者正在处理经过去重（unique-ified）
	 * 的外输入，整个问题就没有意义了。
	 */
	if (path->skip_mark_restore ||
		RELATION_WAS_MADE_UNIQUE(outer_path->parent, extra->sjinfo,
								 path->jpath.jointype))
		rescannedtuples = 0;
	else
	{
		rescannedtuples = mergejointuples - inner_path_rows;
		/* 由于可能出现低估，必须进行下限截断 */
		if (rescannedtuples < 0)
			rescannedtuples = 0;
	}

	/*
	 * 我们将各项代价放大这么多以计入重新扫描。注意该值要乘以涉及 inner_rows
	 * 的某项，或与我们将要扫描的内关系部分相关的另一个数字。
	 */
	rescanratio = 1.0 + (rescannedtuples / inner_rows);

	/*
	 * 决定是否物化内输入，以使其免受 mark/restore 和执行重新获取的影响。
	 * 我们对常规重新获取的代价模型是：重新获取的代价与首次获取相同，这可能
	 * 是高估；但另一方面我们忽略了 mark/restore 的簿记代价。尚不清楚是否
	 * 值得开发更精细的模型。因此我们只需将内运行代价乘以 rescanratio。
	 */
	bare_inner_cost = inner_run_cost * rescanratio;

	/*
	 * 当插入 Material 节点时，假定重新获取的代价仅为每元组 cpu_operator_cost，
	 * 与底层计划的代价无关；同时对每次首次获取也额外收取一次 cpu_operator_cost。
	 * 注意我们假定物化节点永远不会溢出到磁盘，因为它只需要记住回溯到上一个
	 * 标记位置的元组。（如果存在大量重复项，我们的其他代价因子会使该路径
	 * 过于昂贵，从而无论如何可能不会被选中。）因此这里不使用 cost_rescan。
	 *
	 * 注意：请保持此估算与 create_mergejoin_plan 对所生成 Material 节点的
	 * 标记保持同步。
	 */
	mat_inner_cost = inner_run_cost +
		cpu_operator_cost * inner_rows * rescanratio;

	/*
	 * 如果完全不需要 mark/restore，就不需要物化。
	 */
	if (path->skip_mark_restore)
		path->materialize_inner = false;

	/*
	 * 如果启用了带物化的归并连接，则在以下任一情况下选择物化：(a) 它看起来
	 * 更便宜，或 (b) 不带物化的归并连接被禁用了。
	 */
	else if ((extra->pgs_mask & PGS_MERGEJOIN_MATERIALIZE) != 0 &&
			 (mat_inner_cost < bare_inner_cost ||
			  (extra->pgs_mask & PGS_MERGEJOIN_PLAIN) == 0))
		path->materialize_inner = true;

	/*
	 * 无论启用了哪些计划形态、代价看起来如何，如果内路径要被直接使用
	 * （不经过排序）且不支持 mark/restore，我们就*必须*将其物化。
	 * 规划器失败不是一个选项！
	 *
	 * 由于内侧必须有序，而最初只有 Sort 和 IndexScan 能创建顺序，且二者都
	 * 支持 mark/restore，你可能会认为不会有问题 --- 但那就错了。嵌套循环连接
	 * 和归并连接可以*保留*其输入的顺序，因此它们可以被选作归并连接的输入，
	 * 而它们目前不支持 mark/restore。
	 */
	else if (innersortkeys == NIL &&
			 !ExecSupportsMarkRestore(inner_path))
		path->materialize_inner = true;

	/*
	 * 此外，如果内路径需要排序且预期该排序会溢出到磁盘，也强制执行物化。
	 * 这是因为如果无需支持 mark/restore，最终的归并趟可以边处理边完成。
	 * 不过我们不尝试为此调整代价估算。
	 *
	 * 由于在这种情况下物化是一种性能优化而非正确性所必需，如果物化被关闭，
	 * 我们就跳过它。
	 */
	else if ((extra->pgs_mask & PGS_MERGEJOIN_MATERIALIZE) != 0 &&
			 innersortkeys != NIL &&
			 relation_byte_size(inner_path_rows,
								inner_path->pathtarget->width) >
			 work_mem * (Size) 1024)
		path->materialize_inner = true;
	else
		path->materialize_inner = false;

	/* 获取尚未计入当前节点的已禁用节点数。 */
	path->jpath.path.disabled_nodes = workspace->disabled_nodes;

	/*
	 * 对所选情况收取正确的增量代价，并酌情更新 enable_mask。
	 */
	if (path->materialize_inner)
	{
		run_cost += mat_inner_cost;
		enable_mask |= PGS_MERGEJOIN_MATERIALIZE;
	}
	else
	{
		run_cost += bare_inner_cost;
		enable_mask |= PGS_MERGEJOIN_PLAIN;
	}

	/* 如果此节点被禁用，则递增已禁用节点计数。 */
	if (path->jpath.path.parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;
	if ((extra->pgs_mask & enable_mask) != enable_mask)
		++path->jpath.path.disabled_nodes;

	/* CPU 代价 */

	/*
	 * 所需的元组比较次数大约是外行数加上内行数加上重新扫描的元组数
	 * （能否改进这一点？）。在每次比较中，都需要求值 mergejoin 过滤条件。
	 */
	startup_cost += merge_qual_cost.startup;
	startup_cost += merge_qual_cost.per_tuple *
		(outer_skip_rows + inner_skip_rows * rescanratio);
	run_cost += merge_qual_cost.per_tuple *
		((outer_rows - outer_skip_rows) +
		 (inner_rows - inner_skip_rows) * rescanratio);

	/*
	 * 对于每个通过归并连接本身的元组，我们收取 cpu_tuple_cost 加上要在连接
	 * 处应用的附加约束子句的求值代价。（这是悲观估算，因为并非所有过滤条件
	 * 都可能在每个元组上被求值。）
	 *
	 * 注意：这里我们可以针对 SEMI/ANTI 连接跳过部分过滤条件求值进行调整，
	 * 但大概不值得费这个事。
	 */
	startup_cost += qp_qual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + qp_qual_cost.per_tuple;
	run_cost += cpu_per_tuple * mergejointuples;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->jpath.path.pathtarget->cost.startup;
	run_cost += path->jpath.path.pathtarget->cost.per_tuple * path->jpath.path.rows;

	path->jpath.path.startup_cost = startup_cost;
	path->jpath.path.total_cost = startup_cost + run_cost;
}

/*
 * 带缓存地运行 mergejoinscansel()
 */
static MergeScanSelCache *
cached_scansel(PlannerInfo *root, RestrictInfo *rinfo, PathKey *pathkey)
{
	MergeScanSelCache *cache;
	ListCell   *lc;
	Selectivity leftstartsel,
				leftendsel,
				rightstartsel,
				rightendsel;
	MemoryContext oldcontext;

	/* 是否已有此结果？ */
	foreach(lc, rinfo->scansel_cache)
	{
		cache = (MergeScanSelCache *) lfirst(lc);
		if (cache->opfamily == pathkey->pk_opfamily &&
			cache->collation == pathkey->pk_eclass->ec_collation &&
			cache->cmptype == pathkey->pk_cmptype &&
			cache->nulls_first == pathkey->pk_nulls_first)
			return cache;
	}

	/* 没有，执行计算 */
	mergejoinscansel(root,
					 (Node *) rinfo->clause,
					 pathkey->pk_opfamily,
					 pathkey->pk_cmptype,
					 pathkey->pk_nulls_first,
					 &leftstartsel,
					 &leftendsel,
					 &rightstartsel,
					 &rightendsel);

	/* 将结果缓存在存活期足够长的工作空间中 */
	oldcontext = MemoryContextSwitchTo(root->planner_cxt);

	cache = palloc_object(MergeScanSelCache);
	cache->opfamily = pathkey->pk_opfamily;
	cache->collation = pathkey->pk_eclass->ec_collation;
	cache->cmptype = pathkey->pk_cmptype;
	cache->nulls_first = pathkey->pk_nulls_first;
	cache->leftstartsel = leftstartsel;
	cache->leftendsel = leftendsel;
	cache->rightstartsel = rightstartsel;
	cache->rightendsel = rightendsel;

	rinfo->scansel_cache = lappend(rinfo->scansel_cache, cache);

	MemoryContextSwitchTo(oldcontext);

	return cache;
}

/*
 * initial_cost_hashjoin
 * 	  对哈希连接（hashjoin）路径代价的初步估算。
 *
 * 此函数必须快速生成路径启动代价和总代价的下界估算值。如果无法使用
 * 这些下界将提议的路径排除，就会调用 final_cost_hashjoin 来获取最终
 * 估算值。
 *
 * 本函数与 final_cost_hashjoin 之间的确切分工是它们内部私有的，体现了
 * 初步估算速度与获得紧下界之间的权衡。我们选择在此不检查连接过滤条件
 * （除了统计哈希子句的数量），因此无法对 CPU 代价做太多处理。我们确实
 * 假定 ExecChooseHashTableSize 足够便宜，可以在此处使用。
 *
 * "workspace" 用于填入 startup_cost、total_cost，以及或许供
 * final_cost_hashjoin 使用的其他数据
 * "jointype" 是要执行的连接类型
 * "hashclauses" 是用作哈希子句的连接子句列表
 * "outer_path" 是连接的外输入
 * "inner_path" 是连接的内输入
 * "extra" 包含关于连接的杂项信息
 * "parallel_hash" 表示 inner_path 是部分路径且将并行构建共享哈希表
 */
void
initial_cost_hashjoin(PlannerInfo *root, JoinCostWorkspace *workspace,
					  JoinType jointype,
					  List *hashclauses,
					  Path *outer_path, Path *inner_path,
					  JoinPathExtraData *extra,
					  bool parallel_hash)
{
	int			disabled_nodes;
	Cost		startup_cost = 0;
	Cost		run_cost = 0;
	double		outer_path_rows = outer_path->rows;
	double		inner_path_rows = inner_path->rows;
	double		inner_path_rows_total = inner_path_rows;
	int			num_hashclauses = list_length(hashclauses);
	int			numbuckets;
	int			numbatches;
	int			num_skew_mcvs;
	size_t		space_allowed;	/* unused */
	uint64		enable_mask = PGS_HASHJOIN;

	if (outer_path->parallel_workers == 0)
		enable_mask |= PGS_CONSIDER_NONPARTIAL;

	/* 统计已禁用节点数。 */
	disabled_nodes = (extra->pgs_mask & enable_mask) == enable_mask ? 0 : 1;
	disabled_nodes += inner_path->disabled_nodes;
	disabled_nodes += outer_path->disabled_nodes;

	/* 源数据代价 */
	startup_cost += outer_path->startup_cost;
	run_cost += outer_path->total_cost - outer_path->startup_cost;
	startup_cost += inner_path->total_cost;

	/*
	 * 计算哈希函数的代价：必须对每个输入元组执行一次。我们对每列的哈希函数
	 * 收取一次 cpu_operator_cost。此外，为每个内表行附加上一次
	 * cpu_tuple_cost，以建模将该行插入哈希表的代价。
	 *
	 * XXX 当某个 hashclause 比单个操作符更复杂时，我们确实应该在此处酌情
	 * 收取左侧或右侧的额外求值代价。目前看来这事倍功半。
	 */
	startup_cost += (cpu_operator_cost * num_hashclauses + cpu_tuple_cost)
		* inner_path_rows;
	run_cost += cpu_operator_cost * num_hashclauses * outer_path_rows;

	/*
	 * 如果这是并行哈希构建，则我们当前拥有的 inner_rows_total 值仅指每个
	 * 参与者返回的行数。为了估算共享哈希表的大小，我们需要总数，因此必须
	 * 撤销该除法。
	 */
	if (parallel_hash)
		inner_path_rows_total *= get_parallel_divisor(inner_path);

	/*
	 * 获取执行器将用于内关系的哈希表大小。
	 *
	 * XXX 目前始终假定将执行倾斜（skew）优化。只要 SKEW_HASH_MEM_PERCENT
	 * 很小，就不值得费力去确定这一点。
	 *
	 * XXX 将来或许可以尝试在代价估算中计入倾斜优化，但目前我们没有这样做。
	 */
	ExecChooseHashTableSize(inner_path_rows_total,
							inner_path->pathtarget->width,
							true,	/* useskew */
							parallel_hash,	/* try_combined_hash_mem */
							outer_path->parallel_workers,
							&space_allowed,
							&numbuckets,
							&numbatches,
							&num_skew_mcvs);

	/*
	 * 如果内关系过大，就需要对连接进行"分批"（batch），这意味着要将大多数
	 * 元组额外写入并从磁盘读回一次。由于 I/O 应当是比较良好的顺序访问，
	 * 按每页收取 seq_page_cost。写入内关系计为启动代价，其余全部计为运行
	 * 代价。
	 */
	if (numbatches > 1)
	{
		double		outerpages = page_size(outer_path_rows,
										   outer_path->pathtarget->width);
		double		innerpages = page_size(inner_path_rows,
										   inner_path->pathtarget->width);

		startup_cost += seq_page_cost * innerpages;
		run_cost += seq_page_cost * (innerpages + 2 * outerpages);
	}

	/* CPU 代价留待后续计算 */

	/* 公开结果字段 */
	workspace->disabled_nodes = disabled_nodes;
	workspace->startup_cost = startup_cost;
	workspace->total_cost = startup_cost + run_cost;
	/* 为 final_cost_hashjoin 保存私有数据 */
	workspace->run_cost = run_cost;
	workspace->numbuckets = numbuckets;
	workspace->numbatches = numbatches;
	workspace->inner_rows_total = inner_path_rows_total;
}

/*
 * final_cost_hashjoin
 * 	  对哈希连接（hashjoin）路径代价和结果大小的最终估算。
 *
 * 注意：numbatches 估算值也会保存到 "path" 中供后续使用
 *
 * "path" 除 rows、cost 字段以及 num_batches 外均已填好
 * "workspace" 是来自 initial_cost_hashjoin 的结果
 * "extra" 包含关于连接的杂项信息
 */
void
final_cost_hashjoin(PlannerInfo *root, HashPath *path,
					JoinCostWorkspace *workspace,
					JoinPathExtraData *extra)
{
	Path	   *outer_path = path->jpath.outerjoinpath;
	Path	   *inner_path = path->jpath.innerjoinpath;
	double		outer_path_rows = outer_path->rows;
	double		inner_path_rows = inner_path->rows;
	double		inner_path_rows_total = workspace->inner_rows_total;
	List	   *hashclauses = path->path_hashclauses;
	Cost		startup_cost = workspace->startup_cost;
	Cost		run_cost = workspace->run_cost;
	int			numbuckets = workspace->numbuckets;
	int			numbatches = workspace->numbatches;
	Cost		cpu_per_tuple;
	QualCost	hash_qual_cost;
	QualCost	qp_qual_cost;
	double		hashjointuples;
	double		virtualbuckets;
	Selectivity innerbucketsize;
	Selectivity innermcvfreq;
	ListCell   *hcl;

	/* 设置已禁用节点数。 */
	path->jpath.path.disabled_nodes = workspace->disabled_nodes;

	/* 用正确的行数估算标记路径 */
	if (path->jpath.path.param_info)
		path->jpath.path.rows = path->jpath.path.param_info->ppi_rows;
	else
		path->jpath.path.rows = path->jpath.path.parent->rows;

	/* 对于部分路径，缩放行数估算值。 */
	if (path->jpath.path.parallel_workers > 0)
	{
		double		parallel_divisor = get_parallel_divisor(&path->jpath.path);

		path->jpath.path.rows =
			clamp_row_est(path->jpath.path.rows / parallel_divisor);
	}

	/* 用估算的批次数标记路径 */
	path->num_batches = numbatches;

	/* 存储总元组数（部分行数估算值之和） */
	path->inner_rows_total = inner_path_rows_total;

	/* 并计算整个连接中的"虚拟"桶数量 */
	virtualbuckets = (double) numbuckets * (double) numbatches;

	/*
	 * 确定内关系的桶大小比例（bucketsize fraction）和 MCV 频率。
	 * 我们使用针对任一单个 hashclause 估算出的最小桶大小或 MCV 频率；
	 * 这无疑是保守的做法。
	 *
	 * 但是：如果内关系已被去重（unique-ified），就可以假定它适合哈希。
	 * 这一点很重要，既因为这是正确答案，也因为我们避免了用对非去重路径
	 * 而言错误的值污染缓存。
	 */
	if (RELATION_WAS_MADE_UNIQUE(inner_path->parent, extra->sjinfo,
								 path->jpath.jointype))
	{
		innerbucketsize = 1.0 / virtualbuckets;
		innermcvfreq = 1.0 / inner_path_rows_total;
	}
	else
	{
		List	   *otherclauses;

		innerbucketsize = 1.0;
		innermcvfreq = 1.0;

		/* 首先，尝试使用扩展统计信息估算桶大小。 */
		otherclauses = estimate_multivariate_bucketsize(root,
														inner_path->parent,
														hashclauses,
														&innerbucketsize);

		/* 遍历其余子句 */
		foreach(hcl, otherclauses)
		{
			RestrictInfo *restrictinfo = lfirst_node(RestrictInfo, hcl);
			Selectivity thisbucketsize;
			Selectivity thismcvfreq;

			/*
			 * 首先我们必须弄清哈希连接子句的哪一侧是内侧。
			 *
			 * 由于规划大型查询时我们往往会反复访问相同的子句，因此将桶统计信息
			 * 估算值缓存在 RestrictInfo 节点中，以避免重复查找统计信息。
			 */
			if (bms_is_subset(restrictinfo->right_relids,
							  inner_path->parent->relids))
			{
				/* 右侧是内侧 */
				thisbucketsize = restrictinfo->right_bucketsize;
				if (thisbucketsize < 0)
				{
					/* 尚未缓存 */
					estimate_hash_bucket_stats(root,
											   get_rightop(restrictinfo->clause),
											   virtualbuckets,
											   &restrictinfo->right_mcvfreq,
											   &restrictinfo->right_bucketsize);
					thisbucketsize = restrictinfo->right_bucketsize;
				}
				thismcvfreq = restrictinfo->right_mcvfreq;
			}
			else
			{
				Assert(bms_is_subset(restrictinfo->left_relids,
									 inner_path->parent->relids));
				/* 左侧是内侧 */
				thisbucketsize = restrictinfo->left_bucketsize;
				if (thisbucketsize < 0)
				{
					/* 尚未缓存 */
					estimate_hash_bucket_stats(root,
											   get_leftop(restrictinfo->clause),
											   virtualbuckets,
											   &restrictinfo->left_mcvfreq,
											   &restrictinfo->left_bucketsize);
					thisbucketsize = restrictinfo->left_bucketsize;
				}
				thismcvfreq = restrictinfo->left_mcvfreq;
			}

			if (innerbucketsize > thisbucketsize)
				innerbucketsize = thisbucketsize;
			/* 忽略 MCV 频率为零的情况，它表示没有数据 */
			if (thismcvfreq > 0.0 && innermcvfreq > thismcvfreq)
				innermcvfreq = thismcvfreq;
		}
	}

	/*
	 * 如果保存内侧 MCV 的桶会超过 hash_mem，除非实在别无选择，否则我们
	 * 不想使用哈希，因此应用 disable_cost。（执行器通常通过拆分批次来应对
	 * 过大的内存使用，但显然无法用这种方式分离相等的值，因此当此条件为真时，
	 * 它无法将批次大小降到 hash_mem 以下。）
	 */
	if (relation_byte_size(clamp_row_est(inner_path_rows * innermcvfreq),
						   inner_path->pathtarget->width) > get_hash_memory_limit())
		startup_cost += disable_cost;

	/*
	 * 分别计算 hashquals 和 qpquals（其他约束子句）的代价。
	 */
	cost_qual_eval(&hash_qual_cost, hashclauses, root);
	cost_qual_eval(&qp_qual_cost, path->jpath.joinrestrictinfo, root);
	qp_qual_cost.startup -= hash_qual_cost.startup;
	qp_qual_cost.per_tuple -= hash_qual_cost.per_tuple;

	/* CPU 代价 */

	if (path->jpath.jointype == JOIN_SEMI ||
		path->jpath.jointype == JOIN_ANTI ||
		extra->inner_unique)
	{
		double		outer_matched_rows;
		Selectivity inner_scan_frac;

		/*
		 * 对于 SEMI 或 ANTI 连接，或者如果已知 innerrel 唯一，执行器会在首次
		 * 匹配后停止。
		 *
		 * 对于至少有一个匹配的外关系行，如果匹配分布均匀，我们可以预期桶扫描
		 * 会在扫描桶中行的 1/(match_count+1) 比例后停止。由于它们可能分布得
		 * 并不完全均匀，我们对该比例应用 2.0 的模糊因子。（如果使用更大的模糊
		 * 因子，就必须将 inner_scan_frac 上限截断为至多 1.0；但因为
		 * match_count 至少为 1，目前无需这样的截断。）
		 */
		outer_matched_rows = rint(outer_path_rows * extra->semifactors.outer_match_frac);
		inner_scan_frac = 2.0 / (extra->semifactors.match_count + 1.0);

		startup_cost += hash_qual_cost.startup;
		run_cost += hash_qual_cost.per_tuple * outer_matched_rows *
			clamp_row_est(inner_path_rows * innerbucketsize * inner_scan_frac) * 0.5;

		/*
		 * 对于不匹配的外关系行，情况则大不相同。首先，没有理由假定这些行会
		 * 优先命中元素众多的桶；相反，假定它们与内分布不相关，因此看到的是
		 * 平均桶大小 inner_path_rows / virtualbuckets。其次，它们似乎很可能
		 * 很少（甚至没有）精确的哈希码匹配，因此桶中很少有元组会真正需要求值
		 * 哈希过滤条件。我们没有任何好办法估算会有多少，但目前假定每个桶条目
		 * 的有效代价是可匹配元组的十分之一。
		 */
		run_cost += hash_qual_cost.per_tuple *
			(outer_path_rows - outer_matched_rows) *
			clamp_row_est(inner_path_rows / virtualbuckets) * 0.05;

		/* 获取将通过基本连接的元组数 */
		if (path->jpath.jointype == JOIN_ANTI)
			hashjointuples = outer_path_rows - outer_matched_rows;
		else
			hashjointuples = outer_matched_rows;
	}
	else
	{
		/*
		 * 所需的元组比较次数等于外元组数乘以哈希桶中的典型元组数，即内关系
		 * 大小乘以其桶大小比例。在每次比较中，我们需要求值哈希连接过滤条件。
		 * 但实际上，在每个元组上都收取完整的过滤条件求值代价过于悲观，因为
		 * 除非哈希值完全匹配，否则我们不会求值过滤条件。由于没有更好的办法，
		 * 这里将代价估算值减半以计入这一点。
		 */
		startup_cost += hash_qual_cost.startup;
		run_cost += hash_qual_cost.per_tuple * outer_path_rows *
			clamp_row_est(inner_path_rows * innerbucketsize) * 0.5;

		/*
		 * 获取通过 hashquals 的近似元组数。这里使用 approx_tuple_count，因为
		 * 我们需要按 JOIN_INNER 语义完成估算。
		 */
		hashjointuples = approx_tuple_count(root, &path->jpath, hashclauses);
	}

	/*
	 * 对于每个通过哈希连接本身的元组，我们收取 cpu_tuple_cost 加上要在连接
	 * 处应用的附加约束子句的求值代价。（这是悲观估算，因为并非所有过滤条件
	 * 都可能在每个元组上被求值。）
	 */
	startup_cost += qp_qual_cost.startup;
	cpu_per_tuple = cpu_tuple_cost + qp_qual_cost.per_tuple;
	run_cost += cpu_per_tuple * hashjointuples;

	/* tlist 求值代价按输出行支付，而非按扫描的元组支付 */
	startup_cost += path->jpath.path.pathtarget->cost.startup;
	run_cost += path->jpath.path.pathtarget->cost.per_tuple * path->jpath.path.rows;

	path->jpath.path.startup_cost = startup_cost;
	path->jpath.path.total_cost = startup_cost + run_cost;
}


/*
 * cost_subplan
 * 		计算 SubPlan（或 initplan）的代价。
 *
 * 注意：我们可以从 root 列表中挖出子计划的 Plan，但实践中所有调用方
 * 手头都已有了，所以我们让调用方直接传入。
 */
void
cost_subplan(PlannerInfo *root, SubPlan *subplan, Plan *plan)
{
	QualCost	sp_cost;

	/*
	 * 计算求值 testexpr 的代价。
	 *
	 * 通常，SubPlan 节点构建得很早，此时我们尚未为父查询层构建任何
	 * RelOptInfo，这意味着父 root 尚未包含足够信息来安全地查阅统计信息。
	 * 因此，这里我们将 root 传入为 NULL。cost_qual_eval() 已经能够很好地
	 * 处理 NULL root。
	 *
	 * 一个例外是为基于索引的 MIN/MAX 聚合的 initplan 构建的 SubPlan 节点
	 * （参见 SS_make_initplan_from_plan）。在这种情况下，传入 NULL root
	 * 是安全的，因为 testexpr 将为 NULL。此外，initplan 按定义不会查阅
	 * 父计划中的任何信息。
	 */
	cost_qual_eval(&sp_cost,
				   make_ands_implicit((Expr *) subplan->testexpr),
				   NULL);

	if (subplan->useHashTable)
	{
		/*
		 * 如果对子查询输出使用哈希表，则求值查询的代价是一次性代价。
		 * 我们还会对每个元组收取一次 cpu_operator_cost，以计入加载哈希表的
		 * 工作量。
		 */
		sp_cost.startup += plan->total_cost +
			cpu_operator_cost * plan->plan_rows;

		/*
		 * 每元组代价包括求值左侧表达式的代价，加上探测哈希表的代价。
		 * 我们已经在 testexpr 中计入了左侧表达式，并且也为每个比较操作符计入
		 * 了一次 cpu_operator_cost。对于探测代价这可能过低，但很难做出更好的
		 * 估算，目前先将就着用。
		 */
	}
	else
	{
		/*
		 * 否则，我们将在每次求值时重新扫描子计划输出。需要估算实际需要扫描
		 * 多少输出。注意：此处逻辑应与 plan/subselect.c 中 make_subplan()
		 * 使用的 tuple_fraction 估算值保持一致。
		 */
		Cost		plan_run_cost = plan->total_cost - plan->startup_cost;

		if (subplan->subLinkType == EXISTS_SUBLINK)
		{
			/* 我们只需要获取 1 个元组；截断以避免除零 */
			sp_cost.per_tuple += plan_run_cost / clamp_row_est(plan->plan_rows);
		}
		else if (subplan->subLinkType == ALL_SUBLINK ||
				 subplan->subLinkType == ANY_SUBLINK)
		{
			/* 假定需要 50% 的元组 */
			sp_cost.per_tuple += 0.50 * plan_run_cost;
			/* 同时对检查的每一行收取一次 cpu_operator_cost */
			sp_cost.per_tuple += 0.50 * plan->plan_rows * cpu_operator_cost;
		}
		else
		{
			/* 假定需要所有元组 */
			sp_cost.per_tuple += plan_run_cost;
		}

		/*
		 * 还需计入子计划的启动代价。如果子计划不相关或间接相关，且其最顶层节点
		 * 是会物化其输出的节点，则假定只需支付一次启动代价；否则假定每次都要
		 * 支付启动代价。
		 */
		if (subplan->parParam == NIL &&
			ExecMaterializesOutput(nodeTag(plan)))
			sp_cost.startup += plan->startup_cost;
		else
			sp_cost.per_tuple += plan->startup_cost;
	}

	subplan->disabled_nodes = plan->disabled_nodes;
	subplan->startup_cost = sp_cost.startup;
	subplan->per_call_cost = sp_cost.per_tuple;
}


/*
 * cost_rescan
 * 		给定一条已完成的 Path，估算在首次扫描之后重新扫描它的代价。
 * 		对于某些 Path 类型，重新扫描比首次扫描更便宜（如果参数未改变），
 * 		本函数封装了有关这方面的知识。默认行为是返回 Path 中存储的相同
 * 		代价。（注意 Path 中实际存储的代价估算值始终是针对首次扫描的。）
 *
 * 本函数目前并非旨在建模诸如"因磁盘块缓存而使重新扫描更便宜"之类的
 * 效应；我们关心的是执行器显式缓存结果、或不重做启动计算等计划类型。
 */
static void
cost_rescan(PlannerInfo *root, Path *path,
			Cost *rescan_startup_cost,	/* 输出参数 */
			Cost *rescan_total_cost)
{
	switch (path->pathtype)
	{
		case T_FunctionScan:

			/*
			 * 目前，nodeFunctionscan.c 总是在返回任何行之前将函数执行完毕，并将
			 * 结果缓存在 tuplestore 中。因此函数求值代价全部属于启动代价，在重新
			 * 扫描时不会再次支付。不过，所有运行代价仍会再次支付。
			 */
			*rescan_startup_cost = 0;
			*rescan_total_cost = path->total_cost - path->startup_cost;
			break;
		case T_HashJoin:

			/*
			 * 如果是单批次连接，在重新扫描期间无需重建哈希表。
			 */
			if (((HashPath *) path)->num_batches == 1)
			{
				/* 启动代价恰好是哈希表构建代价 */
				*rescan_startup_cost = 0;
				*rescan_total_cost = path->total_cost - path->startup_cost;
			}
			else
			{
				/* 否则，不做特殊处理 */
				*rescan_startup_cost = path->startup_cost;
				*rescan_total_cost = path->total_cost;
			}
			break;
		case T_CteScan:
		case T_WorkTableScan:
			{
				/*
				 * 这些计划类型在 tuplestore 或 tuplesort 对象中物化其最终结果。因此
				 * 重新扫描代价仅为每元组 cpu_tuple_cost，除非结果大到会溢出到磁盘。
				 */
				Cost		run_cost = cpu_tuple_cost * path->rows;
				double		nbytes = relation_byte_size(path->rows,
														path->pathtarget->width);
				double		work_mem_bytes = work_mem * (Size) 1024;

				if (nbytes > work_mem_bytes)
				{
					/* 它会溢出，因此计入重新读取代价 */
					double		npages = ceil(nbytes / BLCKSZ);

					run_cost += seq_page_cost * npages;
				}
				*rescan_startup_cost = 0;
				*rescan_total_cost = run_cost;
			}
			break;
		case T_Material:
		case T_Sort:
			{
				/*
				 * 这些计划类型不仅物化其结果，还不实现过滤条件筛选或投影。因此它们比
				 * 上述类型重新扫描起来更便宜。我们仅收取每元组 cpu_operator_cost。
				 * （注意：请与 cost_sort 中的 run_cost 计费保持同步，并且在修改前也要
				 * 参见 cost_material 中的注释。）
				 */
				Cost		run_cost = cpu_operator_cost * path->rows;
				double		nbytes = relation_byte_size(path->rows,
														path->pathtarget->width);
				double		work_mem_bytes = work_mem * (Size) 1024;

				if (nbytes > work_mem_bytes)
				{
					/* 它会溢出，因此计入重新读取代价 */
					double		npages = ceil(nbytes / BLCKSZ);

					run_cost += seq_page_cost * npages;
				}
				*rescan_startup_cost = 0;
				*rescan_total_cost = run_cost;
			}
			break;
		case T_Memoize:
			/* 所有繁重工作都由 cost_memoize_rescan 完成 */
			cost_memoize_rescan(root, (MemoizePath *) path,
								rescan_startup_cost, rescan_total_cost);
			break;
		default:
			*rescan_startup_cost = path->startup_cost;
			*rescan_total_cost = path->total_cost;
			break;
	}
}


/*
 * cost_qual_eval
 * 		估算求值 WHERE 子句的 CPU 代价。
 * 		输入可以是隐式 AND 连接的布尔表达式列表，也可以是 RestrictInfo
 * 		节点列表。（优先选择后者，因为它允许缓存结果。）
 * 		结果同时包含一次性（启动）分量和每次求值分量。
 *
 * 注意：在某些代码路径中 root 可作为 NULL 传入，这会导致估算值略差。
 */
void
cost_qual_eval(QualCost *cost, List *quals, PlannerInfo *root)
{
	cost_qual_eval_context context;
	ListCell   *l;

	context.root = root;
	context.total.startup = 0;
	context.total.per_tuple = 0;

	/* 我们不对顶层的隐式 AND 收取任何代价... */

	foreach(l, quals)
	{
		Node	   *qual = (Node *) lfirst(l);

		cost_qual_eval_walker(qual, &context);
	}

	*cost = context.total;
}

/*
 * cost_qual_eval_node
 * 		同上，针对单个 RestrictInfo 或表达式。
 */
void
cost_qual_eval_node(QualCost *cost, Node *qual, PlannerInfo *root)
{
	cost_qual_eval_context context;

	context.root = root;
	context.total.startup = 0;
	context.total.per_tuple = 0;

	cost_qual_eval_walker(qual, &context);

	*cost = context.total;
}

static bool
cost_qual_eval_walker(Node *node, cost_qual_eval_context *context)
{
	if (node == NULL)
		return false;

	/*
	 * RestrictInfo 节点包含保留给本例程使用的 eval_cost 字段，以便无需多次
	 * 求值过滤条件子句的代价。如果子句的代价尚未计算，该字段的 startup 值
	 * 将为 -1。
	 */
	if (IsA(node, RestrictInfo))
	{
		RestrictInfo *rinfo = (RestrictInfo *) node;

		if (rinfo->eval_cost.startup < 0)
		{
			cost_qual_eval_context locContext;

			locContext.root = context->root;
			locContext.total.startup = 0;
			locContext.total.per_tuple = 0;

			/*
			 * 对于 OR 子句，递归进入标记后的树，以便也为所包含的 RestrictInfo 设置
			 * eval_cost。
			 */
			if (rinfo->orclause)
				cost_qual_eval_walker((Node *) rinfo->orclause, &locContext);
			else
				cost_qual_eval_walker((Node *) rinfo->clause, &locContext);

			/*
			 * 如果 RestrictInfo 被标记为 pseudoconstant，它只会被测试一次，因此将其
			 * 代价全部视为启动代价。
			 */
			if (rinfo->pseudoconstant)
			{
				/* 计入启动期间的一次执行 */
				locContext.total.startup += locContext.total.per_tuple;
				locContext.total.per_tuple = 0;
			}
			rinfo->eval_cost = locContext.total;
		}
		context->total.startup += rinfo->eval_cost.startup;
		context->total.per_tuple += rinfo->eval_cost.per_tuple;
		/* 不要递归进入子节点 */
		return false;
	}

	/*
	 * 对于给定树中的每个操作符或函数节点，我们收取 pg_proc.procost 给出的
	 * 估算执行代价（记住将其乘以 cpu_operator_cost）。
	 *
	 * Var 和 Const 计为零，布尔操作符（AND、OR、NOT）亦然。虽然过于简化，
	 * 但总比完全没有模型强得多。
	 *
	 * 我们是否应该尝试计入 AND/OR 短路求值的可能性？大概*不应该*，因为那会
	 * 使结果取决于子句顺序，而我们无从预期当前的子句顺序就是最终会被使用的
	 * 顺序。而且上述按 RestrictInfo 的缓存无论如何都与尝试重排子句不兼容。
	 *
	 * 此处完全忽略的另一个问题是：如果集合返回函数位于树中顶层以下，其上方
	 * 的函数/操作符将需要被求值多次。实际使用中此类情况很少出现，不值得为此
	 * 增加复杂度；此外，鉴于我们对函数的行数估算往往很不靠谱，算出的结果
	 * 也会很不靠谱。
	 */
	if (IsA(node, FuncExpr))
	{
		add_function_cost(context->root, ((FuncExpr *) node)->funcid, node,
						  &context->total);
	}
	else if (IsA(node, OpExpr) ||
			 IsA(node, DistinctExpr) ||
			 IsA(node, NullIfExpr))
	{
		/* 依赖结构体等价性将它们全部一视同仁 */
		set_opfuncid((OpExpr *) node);
		add_function_cost(context->root, ((OpExpr *) node)->opfuncid, node,
						  &context->total);
	}
	else if (IsA(node, ScalarArrayOpExpr))
	{
		ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) node;
		Node	   *arraynode = (Node *) lsecond(saop->args);
		QualCost	sacosts;
		QualCost	hcosts;
		double		estarraylen = estimate_array_length(context->root, arraynode);

		set_sa_opfuncid(saop);
		sacosts.startup = sacosts.per_tuple = 0;
		add_function_cost(context->root, saop->opfuncid, NULL,
						  &sacosts);

		if (OidIsValid(saop->hashfuncid))
		{
			/* 处理哈希化 ScalarArrayOpExpr 的代价 */
			hcosts.startup = hcosts.per_tuple = 0;

			add_function_cost(context->root, saop->hashfuncid, NULL, &hcosts);
			context->total.startup += sacosts.startup + hcosts.startup;

			/* 估算构建哈希表的代价。 */
			context->total.startup += estarraylen * hcosts.per_tuple;

			/*
			 * XXX 我们是否应该在构建表时为 sacosts.per_tuple 收取一点代价，还是
			 * 可以假定哈希冲突为零？
			 */

			/*
			 * 收取哈希表查找代价。收取一次哈希和一次比较的代价。
			 */
			context->total.per_tuple += hcosts.per_tuple + sacosts.per_tuple;
		}
		else
		{
			/*
			 * 估算在确定结果前，操作符大约会应用于一半的数组元素。
			 */
			context->total.startup += sacosts.startup;
			context->total.per_tuple += sacosts.per_tuple *
				estimate_array_length(context->root, arraynode) * 0.5;
		}
	}
	else if (IsA(node, Aggref) ||
			 IsA(node, WindowFunc))
	{
		/*
		 * Aggref 和 WindowFunc 节点被（也应当被）像 Var 一样对待，即在当前模型中
		 * 执行代价为零，因为它们在执行时本质上就像 Var。出于同样原因，我们忽略
		 * 其输入表达式的代价。聚合/窗口函数及其参数的实际执行代价必须计入 Agg
		 * 或 WindowAgg 计划节点的特定代价计算中。
		 */
		return false;			/* 不要递归进入子节点 */
	}
	else if (IsA(node, GroupingFunc))
	{
		/* 将其视为代价 1 */
		context->total.per_tuple += cpu_operator_cost;
		return false;			/* 不要递归进入子节点 */
	}
	else if (IsA(node, CoerceViaIO))
	{
		CoerceViaIO *iocoerce = (CoerceViaIO *) node;
		Oid			iofunc;
		Oid			typioparam;
		bool		typisvarlena;

		/* 检查结果类型的输入函数 */
		getTypeInputInfo(iocoerce->resulttype,
						 &iofunc, &typioparam);
		add_function_cost(context->root, iofunc, NULL,
						  &context->total);
		/* 检查输入类型的输出函数 */
		getTypeOutputInfo(exprType((Node *) iocoerce->arg),
						  &iofunc, &typisvarlena);
		add_function_cost(context->root, iofunc, NULL,
						  &context->total);
	}
	else if (IsA(node, ArrayCoerceExpr))
	{
		ArrayCoerceExpr *acoerce = (ArrayCoerceExpr *) node;
		QualCost	perelemcost;

		cost_qual_eval_node(&perelemcost, (Node *) acoerce->elemexpr,
							context->root);
		context->total.startup += perelemcost.startup;
		if (perelemcost.per_tuple > 0)
			context->total.per_tuple += perelemcost.per_tuple *
				estimate_array_length(context->root, (Node *) acoerce->arg);
	}
	else if (IsA(node, RowCompareExpr))
	{
		/* 保守地假定我们将检查所有列 */
		RowCompareExpr *rcexpr = (RowCompareExpr *) node;
		ListCell   *lc;

		foreach(lc, rcexpr->opnos)
		{
			Oid			opid = lfirst_oid(lc);

			add_function_cost(context->root, get_opcode(opid), NULL,
							  &context->total);
		}
	}
	else if (IsA(node, MinMaxExpr) ||
			 IsA(node, SQLValueFunction) ||
			 IsA(node, XmlExpr) ||
			 IsA(node, CoerceToDomain) ||
			 IsA(node, NextValueExpr) ||
			 IsA(node, JsonExpr))
	{
		/* 将所有这些视为代价 1 */
		context->total.per_tuple += cpu_operator_cost;
	}
	else if (IsA(node, SubLink))
	{
		/* 此例程不应应用于未规划的表达式 */
		elog(ERROR, "cannot handle unplanned sub-select");
	}
	else if (IsA(node, SubPlan))
	{
		/*
		 * 表达式中的子计划节点通常表示每次求值时都会执行该子计划，因此相应计费。
		 * （可作为 InitPlan 执行的子查询已经从表达式中移除了。）
		 */
		SubPlan    *subplan = (SubPlan *) node;

		context->total.startup += subplan->startup_cost;
		context->total.per_tuple += subplan->per_call_cost;

		/*
		 * 我们不想递归进入 testexpr，因为它已经在 SubPlan 节点的代价中计入过了。
		 * 至此完成。
		 */
		return false;
	}
	else if (IsA(node, AlternativeSubPlan))
	{
		/*
		 * 任意使用第一个备选计划进行代价计算。（我们肯定应只包含一个备选计划，
		 * 且目前尚无足够信息判断执行器最可能使用哪一个。）
		 */
		AlternativeSubPlan *asplan = (AlternativeSubPlan *) node;

		return cost_qual_eval_walker((Node *) linitial(asplan->subplans),
									 context);
	}
	else if (IsA(node, PlaceHolderVar))
	{
		/*
		 * 在考虑一般表达式求值代价时，PlaceHolderVar 应被赋予零代价。计算其
		 * 所含表达式的开销已作为首次计算该 PHV 的扫描或连接的 tlist 求值代价
		 * 的一部分被收取（参见 set_rel_width 和 add_placeholders_to_joinrel）。
		 * 如果在这里再次收费，就会对 PHV 向上冒泡经过的每一层计划重复计算代价。
		 * 因此，直接返回而不递归进入 phexpr。
		 */
		return false;
	}

	/* 递归进入子节点 */
	return expression_tree_walker(node, cost_qual_eval_walker, context);
}

/*
 * get_restriction_qual_cost
 * 	  计算基关系的约束过滤条件以及已下推到扫描的任何可移动连接过滤条件的
 * 	  求值代价。结果返回到 *qpqual_cost 中。
 *
 * 这是一个便捷子例程，适用于 seqscan 以及所有给定过滤条件都会硬性求值的
 * 其他情况。例如它不适用于 cost_index()，因为索引机制会处理其中一部分
 * 过滤条件。我们假定 baserestrictcost 此前已由 set_baserel_size_estimates()
 * 设置。
 */
static void
get_restriction_qual_cost(PlannerInfo *root, RelOptInfo *baserel,
						  ParamPathInfo *param_info,
						  QualCost *qpqual_cost)
{
	if (param_info)
	{
		/* 计入已下推子句的代价 */
		cost_qual_eval(qpqual_cost, param_info->ppi_clauses, root);

		qpqual_cost->startup += baserel->baserestrictcost.startup;
		qpqual_cost->per_tuple += baserel->baserestrictcost.per_tuple;
	}
	else
		*qpqual_cost = baserel->baserestrictcost;
}


/*
 * compute_semi_anti_join_factors
 * 	  估算 SEMI、ANTI 或 inner_unique 连接预期需要扫描多少内输入。
 *
 * 在哈希或嵌套循环 SEMI/ANTI 连接中，执行器一旦找到与当前外表行匹配的
 * 行，就会停止扫描内表行。如果我们检测到内关系是唯一的，也会发生同样的
 * 情况。因此我们应该针对这一效应调整部分代价分量。本函数计算这些调整
 * 所需的一些估算值。无论外关系和内关系使用什么特定路径，这些估算值都是
 * 相同的，因此我们只需计算一次，然后传给所有连接代价估算函数。
 *
 * 输入参数：
 * 	joinrel: 正在考察的连接关系
 * 	outerrel: 正在考察的外关系
 * 	innerrel: 正在考察的内关系
 * 	jointype: 若非 JOIN_SEMI 或 JOIN_ANTI，则假定为 inner_unique
 * 	sjinfo: 与此连接相关的 SpecialJoinInfo
 * 	restrictlist: 连接过滤条件
 * 输出参数：
 * 	*semifactors 被填充（字段定义参见 pathnodes.h）
 */
void
compute_semi_anti_join_factors(PlannerInfo *root,
							   RelOptInfo *joinrel,
							   RelOptInfo *outerrel,
							   RelOptInfo *innerrel,
							   JoinType jointype,
							   SpecialJoinInfo *sjinfo,
							   List *restrictlist,
							   SemiAntiJoinFactors *semifactors)
{
	Selectivity jselec;
	Selectivity nselec;
	Selectivity avgmatch;
	SpecialJoinInfo norm_sjinfo;
	List	   *joinquals;
	ListCell   *l;

	/*
	 * 在 ANTI 连接中，我们必须忽略"被下推"的子句，因为它们不会影响匹配
	 * 逻辑。在 SEMI 连接中，我们不区分连接过滤条件与"被下推"的过滤条件，
	 * 因此直接使用整个 restrictinfo 列表。对于其他外连接类型，应仅考虑未被
	 * 下推的过滤条件，因此这退化为 IS_OUTER_JOIN 检查。
	 */
	if (IS_OUTER_JOIN(jointype))
	{
		joinquals = NIL;
		foreach(l, restrictlist)
		{
			RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);

			if (!RINFO_IS_PUSHED_DOWN(rinfo, joinrel->relids))
				joinquals = lappend(joinquals, rinfo);
		}
	}
	else
		joinquals = restrictlist;

	/*
	 * 获取连接子句的 JOIN_SEMI 或 JOIN_ANTI 选择率。
	 */
	jselec = clauselist_selectivity(root,
									joinquals,
									0,
									(jointype == JOIN_ANTI) ? JOIN_ANTI : JOIN_SEMI,
									sjinfo);

	/*
	 * 同时获取连接子句的常规内连接选择率。
	 */
	init_dummy_sjinfo(&norm_sjinfo, outerrel->relids, innerrel->relids);

	nselec = clauselist_selectivity(root,
									joinquals,
									0,
									JOIN_INNER,
									&norm_sjinfo);

	/* 避免泄漏大量 ListCell */
	if (IS_OUTER_JOIN(jointype))
		list_free(joinquals);

	/*
	 * jselec 可解释为存在任何匹配的外关系行比例（这对 SEMI 和 ANTI 情况都
	 * 成立）。而 nselec 是笛卡尔积中匹配的比例。因此，对于至少有一个匹配的
	 * 每个外关系行，平均匹配数为 nselec * inner_rows / jselec。
	 *
	 * 注意：此处使用内关系的 "rows" 计数是正确的，即使我们稍后可能会考虑
	 * 行数更少的参数化内路径。这是因为我们已将所有连接子句都计入选择率估算。
	 */
	if (jselec > 0)				/* 防止除零 */
	{
		avgmatch = nselec * innerrel->rows / jselec;
		/* 限制在合理范围内 */
		avgmatch = Max(1.0, avgmatch);
	}
	else
		avgmatch = 1.0;

	semifactors->outer_match_frac = jselec;
	semifactors->match_count = avgmatch;
}

/*
 * has_indexed_join_quals
 * 	  检查嵌套循环连接的所有 joinquals 是否都被用作内索引过滤条件。
 *
 * 如果 SEMI/ANTI 连接的内路径是将所有 joinquals 用作 indexquals 的索引
 * 扫描（包括位图索引扫描），我们可以假定不匹配的外表元组处理起来很便宜，
 * 否则它可能很昂贵。
 */
static bool
has_indexed_join_quals(NestPath *path)
{
	JoinPath   *joinpath = &path->jpath;
	Relids		joinrelids = joinpath->path.parent->relids;
	Path	   *innerpath = joinpath->innerjoinpath;
	List	   *indexclauses;
	bool		found_one;
	ListCell   *lc;

	/* 如果连接仍有需要求值的过滤条件，它就不快 */
	if (joinpath->joinrestrictinfo != NIL)
		return false;
	/* 如果内路径根本不是参数化的，也不快 */
	if (innerpath->param_info == NULL)
		return false;

	/* 查找内扫描的 indexclauses 列表 */
	switch (innerpath->pathtype)
	{
		case T_IndexScan:
		case T_IndexOnlyScan:
			indexclauses = ((IndexPath *) innerpath)->indexclauses;
			break;
		case T_BitmapHeapScan:
			{
				/* 仅接受简单的位图扫描，不接受 AND/OR 情况 */
				Path	   *bmqual = ((BitmapHeapPath *) innerpath)->bitmapqual;

				if (IsA(bmqual, IndexPath))
					indexclauses = ((IndexPath *) bmqual)->indexclauses;
				else
					return false;
				break;
			}
		default:

			/*
			 * 如果它不是简单的索引扫描，那么即使它是使用所有 joinquals 的参数化
			 * 路径，在输出零行时也可能无法快速运行。
			 */
			return false;
	}

	/*
	 * 检查内路径的参数子句。任何来自外路径的子句都必须出现在 indexclauses
	 * 列表中，要么完全相同，要么以 equivclass.c 生成的等价形式出现。此外，
	 * 我们必须至少找到一个这样的子句，否则就是无子句连接，那不会快。
	 */
	found_one = false;
	foreach(lc, innerpath->param_info->ppi_clauses)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		if (join_clause_is_movable_into(rinfo,
										innerpath->parent->relids,
										joinrelids))
		{
			if (!is_redundant_with_indexclauses(rinfo, indexclauses))
				return false;
			found_one = true;
		}
	}
	return found_one;
}


/*
 * approx_tuple_count
 * 		对通过一组过滤条件的连接行数进行粗略快速的估算。
 *
 * 过滤条件可以是隐式 AND 连接的布尔表达式列表，也可以是 RestrictInfo
 * 节点列表（通常为后者）。
 *
 * 即使它是某种类型的外连接，我们也有意按照 JOIN_INNER 规则计算选择率。
 * 这是合适的，因为我们试图弄清有多少元组会通过初始的归并连接或哈希连接
 * 步骤。
 *
 * 之所以说它粗略快速，是因为我们绕过了 clauselist_selectivity，只是将
 * 各个独立子句的选择率简单相乘。clauselist_selectivity 无论如何通常也
 * 做得不会更好，但在某些情况下（如范围约束）它会更聪明。不过，我们无法
 * 有效缓存 clauselist_selectivity 的结果，而单个子句的选择率可以且确实
 * 被缓存了。
 *
 * 由于我们只是用结果来估算会产生多少潜在输出元组并送入 qpqual 检查，
 * 容忍这种近似似乎是可以接受的。
 */
static double
approx_tuple_count(PlannerInfo *root, JoinPath *path, List *quals)
{
	double		tuples;
	double		outer_tuples = path->outerjoinpath->rows;
	double		inner_tuples = path->innerjoinpath->rows;
	SpecialJoinInfo sjinfo;
	Selectivity selec = 1.0;
	ListCell   *l;

	/*
	 * 为 JOIN_INNER 语义构造一个 SpecialJoinInfo。
	 */
	init_dummy_sjinfo(&sjinfo, path->outerjoinpath->parent->relids,
					  path->innerjoinpath->parent->relids);

	/* 获取近似选择率 */
	foreach(l, quals)
	{
		Node	   *qual = (Node *) lfirst(l);

		/* 注意 clause_selectivity 将能够缓存其结果 */
		selec *= clause_selectivity(root, qual, 0, JOIN_INNER, &sjinfo);
	}

	/* 将其应用于输入关系大小 */
	tuples = selec * outer_tuples * inner_tuples;

	return clamp_row_est(tuples);
}


/*
 * set_baserel_size_estimates
 * 		设置给定基关系的大小估算值。
 *
 * 该关系的 targetlist 和 restrictinfo 列表必须已经构建完毕，且
 * rel->tuples 必须已设置。
 *
 * 我们设置关系节点的以下字段：
 * 	rows: 估算的输出元组数（应用约束子句之后）。
 * 	width: 估算的平均输出元组宽度（字节）。
 * 	baserestrictcost: 求值 baserestrictinfo 子句的估算代价。
 */
void
set_baserel_size_estimates(PlannerInfo *root, RelOptInfo *rel)
{
	double		nrows;

	/* 只应应用于基关系 */
	Assert(rel->relid > 0);

	nrows = rel->tuples *
		clauselist_selectivity(root,
							   rel->baserestrictinfo,
							   0,
							   JOIN_INNER,
							   NULL);

	rel->rows = clamp_row_est(nrows);

	cost_qual_eval(&rel->baserestrictcost, rel->baserestrictinfo, root);

	set_rel_width(root, rel);
}

/*
 * get_parameterized_baserel_size
 * 		为基关系的参数化扫描进行大小估算。
 *
 * "param_clauses" 列出要使用的附加连接子句。
 *
 * 必须已经应用过 set_baserel_size_estimates。
 */
double
get_parameterized_baserel_size(PlannerInfo *root, RelOptInfo *rel,
							   List *param_clauses)
{
	List	   *allclauses;
	double		nrows;

	/*
	 * 估算参数化扫描返回的行数，已知它会应用所有额外的连接子句以及关系
	 * 自身的约束子句。注意我们在选择率估算期间强制将这些子句当作非连接
	 * 子句处理。
	 */
	allclauses = list_concat_copy(param_clauses, rel->baserestrictinfo);
	nrows = rel->tuples *
		clauselist_selectivity(root,
							   allclauses,
							   rel->relid,	/* 不要使用 0！ */
							   JOIN_INNER,
							   NULL);
	nrows = clamp_row_est(nrows);
	/* 为安全起见，确保结果不大于基本估算值 */
	if (nrows > rel->rows)
		nrows = rel->rows;
	return nrows;
}

/*
 * set_joinrel_size_estimates
 * 		设置给定连接关系的大小估算值。
 *
 * 该关系的 targetlist 必须已经构建完毕，且必须提供与给定组成关系匹配
 * 的约束子句列表。
 *
 * 由于为超过两个基关系构造连接关系的方式不止一种，我们这里得到的结果
 * 可能取决于提供哪一对组成关系。理论上，无论提供哪一对，我们都应得到
 * 相同答案；实践中，由于选择率估算例程并非对所有情况都同样擅长，结果
 * 可能不同。但这也没什么好办法。（对遇到的每一对输入关系重复计算，然后
 * 以某种方式取平均值是否有意义？那可能太麻烦了，而且无论如何我们必须
 * 让连接关系所有路径的行数估算保持一致。）
 *
 * 这里我们只设置 rows 字段。reltarget 字段已由 build_joinrel_tlist
 * 设置，且连接关系不使用 baserestrictcost。
 */
void
set_joinrel_size_estimates(PlannerInfo *root, RelOptInfo *rel,
						   RelOptInfo *outer_rel,
						   RelOptInfo *inner_rel,
						   SpecialJoinInfo *sjinfo,
						   List *restrictlist)
{
	rel->rows = calc_joinrel_size_estimate(root,
										   rel,
										   outer_rel,
										   inner_rel,
										   outer_rel->rows,
										   inner_rel->rows,
										   sjinfo,
										   restrictlist);
}

/*
 * get_parameterized_joinrel_size
 * 		为连接关系的参数化扫描进行大小估算。
 *
 * "rel" 是待考察的连接关系。
 * "outer_path"、"inner_path" 是产生待连接关系的（可能同样是参数化的）
 * Path。
 * "sjinfo" 是与此连接相关的任何 SpecialJoinInfo。
 * "restrict_clauses" 列出需要在连接节点处应用的连接子句（包括已下移到
 * 该连接的任何可移动子句，且不包括已下推到子路径中的任何可移动子句）。
 *
 * 必须已经应用过 set_joinrel_size_estimates。
 */
double
get_parameterized_joinrel_size(PlannerInfo *root, RelOptInfo *rel,
							   Path *outer_path,
							   Path *inner_path,
							   SpecialJoinInfo *sjinfo,
							   List *restrict_clauses)
{
	double		nrows;

	/*
	 * 将参数化连接返回的行数估算为输入路径大小乘以最终落在该连接节点处的
	 * 子句选择率。
	 *
	 * 与 set_joinrel_size_estimates 一样，行数估算值可能取决于所提供的
	 * 输入路径对，尽管理想情况下对于具有相同参数化的任意一对，我们都应得到
	 * 相同估算值。
	 */
	nrows = calc_joinrel_size_estimate(root,
									   rel,
									   outer_path->parent,
									   inner_path->parent,
									   outer_path->rows,
									   inner_path->rows,
									   sjinfo,
									   restrict_clauses);
	/* 为安全起见，确保结果不大于基本估算值 */
	if (nrows > rel->rows)
		nrows = rel->rows;
	return nrows;
}

/*
 * calc_joinrel_size_estimate
 * 		set_joinrel_size_estimates 和 get_parameterized_joinrel_size
 * 		的工作主体。
 *
 * outer_rel/inner_rel 是待连接的关系，但应假定它们的大小为
 * outer_rows/inner_rows；在我们考虑参数化路径时，这些数值可能小于
 * rel->rows 所指示的值。
 */
static double
calc_joinrel_size_estimate(PlannerInfo *root,
						   RelOptInfo *joinrel,
						   RelOptInfo *outer_rel,
						   RelOptInfo *inner_rel,
						   double outer_rows,
						   double inner_rows,
						   SpecialJoinInfo *sjinfo,
						   List *restrictlist)
{
	JoinType	jointype = sjinfo->jointype;
	Selectivity fkselec;
	Selectivity jselec;
	Selectivity pselec;
	double		nrows;

	/*
	 * 计算连接子句选择率。注意我们只考虑在此连接层级成为约束子句的子句；
	 * 由于在估算组成关系的大小时未考虑它们，因此不会重复计算。
	 *
	 * 首先，查看是否有任何连接子句可以匹配到已知的 FK 约束。如果有，就将
	 * 这些子句从 restrictlist 中丢弃，改为使用 FK 语义估算其选择率。（我们
	 * 不考虑这些子句是本地的还是"被下推"的。大概匹配 FK 的子句在外连接中
	 * 永远不会被视作被下推，因为它是严格的，从而会成为降低连接强度的理由。）
	 * fkselec 获取匹配 FK 的子句的净选择率；若没有则为 1.0。
	 */
	fkselec = get_foreign_key_join_selectivity(root,
											   outer_rel->relids,
											   inner_rel->relids,
											   sjinfo,
											   &restrictlist);

	/*
	 * 对于外连接，我们必须区分连接自身的子句（JOIN/ON 条件）与任何"被下推"
	 * 的子句。对于内连接，我们直接将它们全部计作连接子句。
	 */
	if (IS_OUTER_JOIN(jointype))
	{
		List	   *joinquals = NIL;
		List	   *pushedquals = NIL;
		ListCell   *l;

		/* 遍历子句以将其分离为两个列表 */
		foreach(l, restrictlist)
		{
			RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);

			if (RINFO_IS_PUSHED_DOWN(rinfo, joinrel->relids))
				pushedquals = lappend(pushedquals, rinfo);
			else
				joinquals = lappend(joinquals, rinfo);
		}

		/* 获取各自的选择率 */
		jselec = clauselist_selectivity(root,
										joinquals,
										0,
										jointype,
										sjinfo);
		pselec = clauselist_selectivity(root,
										pushedquals,
										0,
										jointype,
										sjinfo);

		/* 避免泄漏大量 ListCell */
		list_free(joinquals);
		list_free(pushedquals);
	}
	else
	{
		jselec = clauselist_selectivity(root,
										restrictlist,
										0,
										jointype,
										sjinfo);
		pselec = 0.0;			/* 未使用，用于消除编译器警告 */
	}

	/*
	 * 基本上，我们将笛卡尔积的大小乘以选择率。
	 *
	 * 如果正在执行外连接，则要将其纳入考量：必须根据"输出必须至少与
	 * 不可空输入一样大"这一事实，对 joinqual 选择率进行下限截断。不过，
	 * 任何已下推的过滤条件是在外连接之后应用的，因此其选择率会完全生效。
	 *
	 * 对于 JOIN_SEMI 和 JOIN_ANTI，选择率定义为存在匹配的 LHS 行比例，
	 * 我们直接应用该比例。
	 */
	switch (jointype)
	{
		case JOIN_INNER:
			nrows = outer_rows * inner_rows * fkselec * jselec;
			/* 未使用 pselec */
			break;
		case JOIN_LEFT:
			nrows = outer_rows * inner_rows * fkselec * jselec;
			if (nrows < outer_rows)
				nrows = outer_rows;
			nrows *= pselec;
			break;
		case JOIN_FULL:
			nrows = outer_rows * inner_rows * fkselec * jselec;
			if (nrows < outer_rows)
				nrows = outer_rows;
			if (nrows < inner_rows)
				nrows = inner_rows;
			nrows *= pselec;
			break;
		case JOIN_SEMI:
			nrows = outer_rows * fkselec * jselec;
			/* 未使用 pselec */
			break;
		case JOIN_ANTI:
			nrows = outer_rows * (1.0 - fkselec * jselec);
			nrows *= pselec;
			break;
		default:
			/* 此处预期不会出现其他值 */
			elog(ERROR, "unrecognized join type: %d", (int) jointype);
			nrows = 0;			/* 用于消除编译器警告 */
			break;
	}

	return clamp_row_est(nrows);
}

/*
 * get_foreign_key_join_selectivity
 * 		估算与外键相关子句的连接选择率。
 *
 * 从 *restrictlist 中移除所有可匹配到 FK 约束的子句，并返回其选择率的
 * 替代估算值。当不存在此类子句时，返回 1.0。
 *
 * 对这类子句作特殊处理的原因是：这种方式能获得比依赖
 * clauselist_selectivity() 更好的估算值，特别是对于多列 FK，因为该
 * 函数关于子句相互独立的假设在这种情况下严重失效。而且即便对于单列 FK，
 * 当 pg_statistic 统计信息缺少或过时时，我们也可能获得更好的答案。
 */
static Selectivity
get_foreign_key_join_selectivity(PlannerInfo *root,
								 Relids outer_relids,
								 Relids inner_relids,
								 SpecialJoinInfo *sjinfo,
								 List **restrictlist)
{
	Selectivity fkselec = 1.0;
	JoinType	jointype = sjinfo->jointype;
	List	   *worklist = *restrictlist;
	ListCell   *lc;

	/* 考察已知与查询匹配的每个 FK 约束 */
	foreach(lc, root->fkey_list)
	{
		ForeignKeyOptInfo *fkinfo = (ForeignKeyOptInfo *) lfirst(lc);
		bool		ref_is_outer;
		List	   *removedlist;
		ListCell   *cell;

		/*
		 * 除非此 FK 将该连接一侧的基关系连接到另一侧的基关系，否则它不相关。
		 */
		if (bms_is_member(fkinfo->con_relid, outer_relids) &&
			bms_is_member(fkinfo->ref_relid, inner_relids))
			ref_is_outer = false;
		else if (bms_is_member(fkinfo->ref_relid, outer_relids) &&
				 bms_is_member(fkinfo->con_relid, inner_relids))
			ref_is_outer = true;
		else
			continue;

		/*
		 * 如果正在处理半/反连接，且 FK 的被引用关系位于外侧，那么有关 FK 的
		 * 知识无法帮助我们确定所需信息（即存在匹配的外表行比例）。另一方面，
		 * 如果被引用关系位于内侧，那么所有外表行都必须在被引用表中存在匹配
		 * （忽略空值）。但过滤该表的任何约束或连接子句都会降低匹配比例。
		 * 我们可以计入约束子句，但很难猜测 RHS 内部的连接会放行多少表行。
		 * 因此，如果满足任一情况，就放弃并忽略该 FK。
		 */
		if ((jointype == JOIN_SEMI || jointype == JOIN_ANTI) &&
			(ref_is_outer || bms_membership(inner_relids) != BMS_SINGLETON))
			continue;

		/*
		 * 通过移除匹配 FK 的子句（改而放入 removedlist 中）来修改
		 * restrictlist。修改最初传入的 List 结构似乎不安全，因此首次修改时
		 * 我们先做一次浅拷贝。
		 */
		if (worklist == *restrictlist)
			worklist = list_copy(worklist);

		removedlist = NIL;
		foreach(cell, worklist)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(cell);
			bool		remove_it = false;
			int			i;

			/* 如果此子句匹配 FK 的任意列，则将其丢弃 */
			for (i = 0; i < fkinfo->nkeys; i++)
			{
				if (rinfo->parent_ec)
				{
					/*
					 * 由 EC 推导出的子句只能通过 EC 匹配。将源自同一 EC 的任何子句都
					 * 视为匹配 FK 是可以的：即使 equivclass.c 选择生成了使另外一对 Var
					 * 相等的子句，它原本也可以生成使 FK 的 Var 相等的子句。因此出于估算
					 * 目的，我们可以视同它确实这么做了。
					 *
					 * 注意：检查 parent_ec 有点取巧，因为存在未设置 parent_ec 的 EC 推导
					 * 子句；但这类子句必然比较并非单纯 Var 的表达式，因此无论如何都不可能
					 * 匹配 FK。
					 */
					if (fkinfo->eclass[i] == rinfo->parent_ec)
					{
						remove_it = true;
						break;
					}
				}
				else
				{
					/*
					 * 否则，查看 rinfo 此前是否已作为"宽松"（loose）子句匹配到 FK。
					 */
					if (list_member_ptr(fkinfo->rinfos[i], rinfo))
					{
						remove_it = true;
						break;
					}
				}
			}
			if (remove_it)
			{
				worklist = foreach_delete_current(worklist, cell);
				removedlist = lappend(removedlist, rinfo);
			}
		}

		/*
		 * 如果未能移除预期应找到的所有匹配子句，就退缩并忽略此 FK；应用其
		 * 选择率可能会导致重复计算。将我们确实成功移除的任何子句放回
		 * worklist。
		 *
		 * 由于已知匹配子句不会被外连接延迟，它们通常会出现在初始的 joinclause
		 * 列表中。如果我们没有找到它们，有两种可能：
		 *
		 * 1. 如果 FK 匹配基于一个 ec_has_const 的 EC，它根本不会生成任何连接
		 * 子句。在检查是否拥有"全部"子句时，我们将此类 EC 排除在外。（下面我们
		 * 会针对此情况调整选择率估算。）
		 *
		 * 2. 这些子句在此循环之前的迭代中已匹配到某个其他 FK，因而被从
		 * worklist 中移除。（常见情况是两个 FK 匹配到同一个 EC；初始列表中
		 * 只会有一个由 EC 推导出的子句，因此第一个 FK 会消耗掉它。）独立应用
		 * 两个 FK 的选择率有低估连接大小的风险；特别是，这会抵消发明 EC 的
		 * 主要初衷之一，即避免重复计算冗余等值条件的选择率。以后或许能想到
		 * 合理的方法来合并估算值，但目前由于这种情况相当少见，先直接放弃。
		 */
		if (removedlist == NIL ||
			list_length(removedlist) !=
			(fkinfo->nmatched_ec - fkinfo->nconst_ec + fkinfo->nmatched_ri))
		{
			worklist = list_concat(worklist, removedlist);
			continue;
		}

		/*
		 * 最后我们迎来回报：利用"每个引用行都恰好匹配被引用表中的一行"这一
		 * 知识来估算选择率。
		 *
		 * XXX 当引用列中存在空值时这不成立，因此原则上我们应为此调低估算值。
		 * 但是 (1) 如果查询其他位置对引用列存在任何严格约束子句，在此调低就会
		 * 重复计算空值比例，且 (2) 尚不清楚如何组合多个引用列的空值比例。
		 * 因此目前我们不对空值作任何修正。
		 *
		 * XXX 这里的另一点是：如果 FK 约束的任一侧是继承父表，我们会按该约束
		 * 也覆盖其所有子表来进行估算。对于引用表而言，这并非不合理的假设，
		 * 即用户可能对所有子表都应用了相同的约束（不过也许我们应该检查一下）。
		 * 但对于被引用表来说，不可能做到这一点。幸运的是，恰恰因为那行不通，
		 * 实践中很少有 FK 引用父表。因此至少目前在此忽略继承。
		 */
		if (jointype == JOIN_SEMI || jointype == JOIN_ANTI)
		{
			/*
			 * 对于 JOIN_SEMI 和 JOIN_ANTI，仅当 FK 的被引用表恰好是连接内侧时
			 * 我们才会到达此处。连接选择率定义为存在匹配的 LHS 行比例。FK 蕴含着
			 * 每个 LHS 行*在被引用表中*都有匹配；但其上的任何约束子句都会减少
			 * 匹配数。因此我们取连接选择率等于该表约束子句的选择率，即
			 * rows / tuples；但必须防范 tuples == 0。
			 */
			RelOptInfo *ref_rel = find_base_rel(root, fkinfo->ref_relid);
			double		ref_tuples = Max(ref_rel->tuples, 1.0);

			fkselec *= ref_rel->rows / ref_tuples;
		}
		else
		{
			/*
			 * 否则，选择率恰好为 1 / 被引用表大小；但要防范 tuples == 0。注意我们
			 * 应使用原始表元组计数，而非对其过滤或连接后大小的任何估算值。
			 */
			RelOptInfo *ref_rel = find_base_rel(root, fkinfo->ref_relid);
			double		ref_tuples = Max(ref_rel->tuples, 1.0);

			fkselec *= 1.0 / ref_tuples;
		}

		/*
		 * 如果任何 FK 列参与了 ec_has_const 的 EC，那么 equivclass.c 就会为
		 * 连接的每一侧生成 "var = const" 约束，从而缩小两个输入关系的大小。
		 * 按字面接受 fkselec 就相当于对引用 Var 的常量约束选择率进行了重复
		 * 计算。因此，查找应用于引用 Var 的约束子句，并除掉其选择率以修正这一点。
		 */
		if (fkinfo->nconst_ec > 0)
		{
			for (int i = 0; i < fkinfo->nkeys; i++)
			{
				EquivalenceClass *ec = fkinfo->eclass[i];

				if (ec && ec->ec_has_const)
				{
					EquivalenceMember *em = fkinfo->fk_eclass_member[i];
					RestrictInfo *rinfo = find_derived_clause_for_ec_member(root,
																			ec,
																			em);

					if (rinfo)
					{
						Selectivity s0;

						s0 = clause_selectivity(root,
												(Node *) rinfo,
												0,
												jointype,
												sjinfo);
						if (s0 > 0)
							fkselec /= s0;
					}
				}
			}
		}
	}

	*restrictlist = worklist;
	CLAMP_PROBABILITY(fkselec);
	return fkselec;
}

/*
 * set_subquery_size_estimates
 * 		设置作为子查询的基关系的大小估算值。
 *
 * 该关系的 targetlist 和 restrictinfo 列表必须已经构建完毕，且子查询
 * 的 Path 必须已完成。我们查看子查询的 PlannerInfo 以提取数据。
 *
 * 我们设置与 set_baserel_size_estimates 相同的字段。
 */
void
set_subquery_size_estimates(PlannerInfo *root, RelOptInfo *rel)
{
	PlannerInfo *subroot = rel->subroot;
	RelOptInfo *sub_final_rel;
	ListCell   *lc;

	/* 只应应用于属于子查询的基关系 */
	Assert(rel->relid > 0);
	Assert(planner_rt_fetch(rel->relid, root)->rtekind == RTE_SUBQUERY);

	/*
	 * 从子查询拷贝原始输出行数。其所有路径都应具有相同的输出行数，因此
	 * 直接查看 cheapest-total 即可。
	 */
	sub_final_rel = fetch_upper_rel(subroot, UPPERREL_FINAL, NULL);
	rel->tuples = sub_final_rel->cheapest_total_path->rows;

	/*
	 * 通过检查子查询的 targetlist 计算每输出列宽度估算值。对于属于普通
	 * Var 的任何输出，获取规划子查询时做出的宽度估算值。否则，留给
	 * set_rel_width 填入基于数据类型的默认估算值。
	 */
	foreach(lc, subroot->parse->targetList)
	{
		TargetEntry *te = lfirst_node(TargetEntry, lc);
		Node	   *texpr = (Node *) te->expr;
		int32		item_width = 0;

		/* 垃圾列（junk column）对上层查询不可见 */
		if (te->resjunk)
			continue;

		/*
		 * 该子查询可能是自当前查询解析以来又新增了列的视图展开结果，因此其中
		 * 存在不对应我们查询层级任何可见列的非垃圾 tlist 列。忽略这类列。
		 */
		if (te->resno < rel->min_attr || te->resno > rel->max_attr)
			continue;

		/*
		 * XXX 此方法目前不适用于包含集合操作的子查询，因为其 tlist 中的 Var
		 * 是指向第一个叶子子查询的虚假引用，即便我们仍能访问其 PlannerInfo，
		 * 也无法给出正确答案。
		 *
		 * 此外，该子查询可能是一个因约束排除导致所有分支均已知为空的 appendrel，
		 * 此时 set_append_rel_pathlist 会将 attr_widths 留为零。
		 *
		 * 无论哪种情况，我们都将宽度估算值保持为零，直到 set_rel_width 修正它。
		 */
		if (IsA(texpr, Var) &&
			subroot->parse->setOperations == NULL)
		{
			Var		   *var = (Var *) texpr;
			RelOptInfo *subrel = find_base_rel(subroot, var->varno);

			item_width = subrel->attr_widths[var->varattno - subrel->min_attr];
		}
		rel->attr_widths[te->resno - rel->min_attr] = item_width;
	}

	/* 现在估算输出行数等 */
	set_baserel_size_estimates(root, rel);
}

/*
 * set_function_size_estimates
 * 		设置作为函数调用的基关系的大小估算值。
 *
 * 该关系的 targetlist 和 restrictinfo 列表必须已经构建完毕。
 *
 * 我们设置与 set_baserel_size_estimates 相同的字段。
 */
void
set_function_size_estimates(PlannerInfo *root, RelOptInfo *rel)
{
	RangeTblEntry *rte;
	ListCell   *lc;

	/* 只应应用于属于函数的基关系 */
	Assert(rel->relid > 0);
	rte = planner_rt_fetch(rel->relid, root);
	Assert(rte->rtekind == RTE_FUNCTION);

	/*
	 * 估算函数将返回的行数。节点的行数是最大函数结果的行数。
	 */
	rel->tuples = 0;
	foreach(lc, rte->functions)
	{
		RangeTblFunction *rtfunc = (RangeTblFunction *) lfirst(lc);
		double		ntup = expression_returns_set_rows(root, rtfunc->funcexpr);

		if (ntup > rel->tuples)
			rel->tuples = ntup;
	}

	/* 现在估算输出行数等 */
	set_baserel_size_estimates(root, rel);
}

/*
 * set_function_size_estimates
 * 		设置作为函数调用的基关系的大小估算值。
 *
 * 该关系的 targetlist 和 restrictinfo 列表必须已经构建完毕。
 *
 * 我们设置与 set_tablefunc_size_estimates 相同的字段。
 */
void
set_tablefunc_size_estimates(PlannerInfo *root, RelOptInfo *rel)
{
	/* 只应应用于属于函数的基关系 */
	Assert(rel->relid > 0);
	Assert(planner_rt_fetch(rel->relid, root)->rtekind == RTE_TABLEFUNC);

	rel->tuples = 100;

	/* 现在估算输出行数等 */
	set_baserel_size_estimates(root, rel);
}

/*
 * set_values_size_estimates
 * 		设置作为值列表的基关系的大小估算值。
 *
 * 该关系的 targetlist 和 restrictinfo 列表必须已经构建完毕。
 *
 * 我们设置与 set_baserel_size_estimates 相同的字段。
 */
void
set_values_size_estimates(PlannerInfo *root, RelOptInfo *rel)
{
	RangeTblEntry *rte;

	/* 只应应用于属于值列表的基关系 */
	Assert(rel->relid > 0);
	rte = planner_rt_fetch(rel->relid, root);
	Assert(rte->rtekind == RTE_VALUES);

	/*
	 * 估算值列表将返回的行数。基于列表长度我们可以精确得知这一点
	 * （嗯，不考虑列表项中的集合返回函数，但那是其他任何地方也未照顾到的
	 * 精细化处理）。
	 */
	rel->tuples = list_length(rte->values_lists);

	/* 现在估算输出行数等 */
	set_baserel_size_estimates(root, rel);
}

/*
 * set_cte_size_estimates
 * 		设置作为 CTE 引用的基关系的大小估算值。
 *
 * 该关系的 targetlist 和 restrictinfo 列表必须已经构建完毕，且需要 CTE
 * （如果是常规 CTE）或非递归项（如果是自引用）返回行数的估算值。
 *
 * 我们设置与 set_baserel_size_estimates 相同的字段。
 */
void
set_cte_size_estimates(PlannerInfo *root, RelOptInfo *rel, double cte_rows)
{
	RangeTblEntry *rte;

	/* 只应应用于属于 CTE 引用的基关系 */
	Assert(rel->relid > 0);
	rte = planner_rt_fetch(rel->relid, root);
	Assert(rte->rtekind == RTE_CTE);

	if (rte->self_reference)
	{
		/*
		 * 在自引用中，我们假定平均工作表（worktable）大小是非递归项大小的倍数。
		 * 最佳乘数会随查询的"扇出"而变化，因此使其值可调整。
		 */
		rel->tuples = clamp_row_est(recursive_worktable_factor * cte_rows);
	}
	else
	{
		/* 否则直接采信 CTE 的行数估算值 */
		rel->tuples = cte_rows;
	}

	/* 现在估算输出行数等 */
	set_baserel_size_estimates(root, rel);
}

/*
 * set_namedtuplestore_size_estimates
 * 		设置作为 tuplestore 引用的基关系的大小估算值。
 *
 * 该关系的 targetlist 和 restrictinfo 列表必须已经构建完毕。
 *
 * 我们设置与 set_baserel_size_estimates 相同的字段。
 */
void
set_namedtuplestore_size_estimates(PlannerInfo *root, RelOptInfo *rel)
{
	RangeTblEntry *rte;

	/* 只应应用于属于 tuplestore 引用的基关系 */
	Assert(rel->relid > 0);
	rte = planner_rt_fetch(rel->relid, root);
	Assert(rte->rtekind == RTE_NAMEDTUPLESTORE);

	/*
	 * 使用生成命名 tuplestore 的代码所提供的估算值。某些情况下可能可以获得
	 * 实际数量；另一些情况下同一计划会被复用，因此可能会估算并使用一个
	 * "典型"值。
	 */
	rel->tuples = rte->enrtuples;
	if (rel->tuples < 0)
		rel->tuples = 1000;

	/* 现在估算输出行数等 */
	set_baserel_size_estimates(root, rel);
}

/*
 * set_result_size_estimates
 * 		设置 RTE_RESULT 基关系的大小估算值
 *
 * 该关系的 targetlist 和 restrictinfo 列表必须已经构建完毕。
 *
 * 我们设置与 set_baserel_size_estimates 相同的字段。
 */
void
set_result_size_estimates(PlannerInfo *root, RelOptInfo *rel)
{
	/* 只应应用于 RTE_RESULT 基关系 */
	Assert(rel->relid > 0);
	Assert(planner_rt_fetch(rel->relid, root)->rtekind == RTE_RESULT);

	/* RTE_RESULT 本身总是生成单行 */
	rel->tuples = 1;

	/* 现在估算输出行数等 */
	set_baserel_size_estimates(root, rel);
}

/*
 * set_foreign_size_estimates
 * 		设置作为外部表的基关系的大小估算值。
 *
 * 这里我们能做的不多；外部数据包装器（FDW）负责生成有用的估算值。
 * 我们能够较好地估算 baserestrictcost，因此设置该值，并使用纯粹基于
 * targetlist 中数据类型的估算值来设置 width。我们无法对 rows 值做任何
 * 合理处理，因此只放一个默认估算值，并希望包装器能够改进它。稍后就会
 * 调用包装器的 GetForeignRelSize 函数。
 *
 * 该关系的 targetlist 和 restrictinfo 列表必须已经构建完毕。
 */
void
set_foreign_size_estimates(PlannerInfo *root, RelOptInfo *rel)
{
	/* 只应应用于基关系 */
	Assert(rel->relid > 0);

	rel->rows = 1000;			/* 完全虚构的默认估算值 */

	cost_qual_eval(&rel->baserestrictcost, rel->baserestrictinfo, root);

	set_rel_width(root, rel);
}


/*
 * set_rel_width
 * 		设置基关系的估算输出宽度。
 *
 * 估算的输出宽度是实际引用列的每属性宽度估算值之和，加上必须在该关系处
 * 计算的任何 PHV 或其他表达式。这是排序、哈希等操作中我们需要向上传递
 * 的数据量。
 *
 * 此函数还会设置 reltarget->cost，因此现在的函数名有点名不副实。
 *
 * 注意：此函数在普通关系上效果最佳，因为它倾向于查看真实的 Var。对于
 * 子查询，set_subquery_size_estimates 已经把子查询内做出的每列估算值
 * 拷贝上来了；而对于其他类型的关系，我们本来也无能为力。如果拿不到更好
 * 的数值，我们就回退到（相当笨拙的）基于数据类型的宽度估算值。
 *
 * 每属性宽度估算值会被缓存，以便在构建连接关系或扫描/连接后的
 * pathtarget 时可能复用。
 */
static void
set_rel_width(PlannerInfo *root, RelOptInfo *rel)
{
	Oid			reloid = planner_rt_fetch(rel->relid, root)->relid;
	int64		tuple_width = 0;
	bool		have_wholerow_var = false;
	ListCell   *lc;

	/* 假定 Var 代价为零，但其他表达式不是 */
	rel->reltarget->cost.startup = 0;
	rel->reltarget->cost.per_tuple = 0;

	foreach(lc, rel->reltarget->exprs)
	{
		Node	   *node = (Node *) lfirst(lc);

		/*
		 * 通常，关系 targetlist 中的 Var 必须属于该关系；但涉及 LATERAL 引用
		 * 时存在并非如此的边缘情况。如果 Var 的 varno 不对，就落入通用情况
		 * （似乎不值得费力做得更聪明）。
		 */
		if (IsA(node, Var) &&
			((Var *) node)->varno == rel->relid)
		{
			Var		   *var = (Var *) node;
			int			ndx;
			int32		item_width;

			Assert(var->varattno >= rel->min_attr);
			Assert(var->varattno <= rel->max_attr);

			ndx = var->varattno - rel->min_attr;

			/*
			 * 如果是整行 Var，我们将在下方缓存了尽可能多的属性宽度后再处理它。
			 */
			if (var->varattno == 0)
			{
				have_wholerow_var = true;
				continue;
			}

			/*
			 * 宽度可能已经缓存过了（尤其是子查询），因此不要重复劳动。
			 */
			if (rel->attr_widths[ndx] > 0)
			{
				tuple_width += rel->attr_widths[ndx];
				continue;
			}

			/* 尝试从统计信息获取列宽 */
			if (reloid != InvalidOid && var->varattno > 0)
			{
				item_width = get_attavgwidth(reloid, var->varattno);
				if (item_width > 0)
				{
					rel->attr_widths[ndx] = item_width;
					tuple_width += item_width;
					continue;
				}
			}

			/*
			 * 不是普通关系，或无法找到其统计信息。仅使用类型信息进行估算。
			 */
			item_width = get_typavgwidth(var->vartype, var->vartypmod);
			Assert(item_width > 0);
			rel->attr_widths[ndx] = item_width;
			tuple_width += item_width;
		}
		else if (IsA(node, PlaceHolderVar))
		{
			/*
			 * 我们在扫描此关系时需要求值 PHV 包含的表达式，因此务必将其计入
			 * reltarget->cost。
			 */
			PlaceHolderVar *phv = (PlaceHolderVar *) node;
			PlaceHolderInfo *phinfo = find_placeholder_info(root, phv);
			QualCost	cost;

			tuple_width += phinfo->ph_width;
			cost_qual_eval_node(&cost, (Node *) phv->phexpr, root);
			rel->reltarget->cost.startup += cost.startup;
			rel->reltarget->cost.per_tuple += cost.per_tuple;
		}
		else
		{
			/*
			 * 我们看到的可能是从子查询上拉的表达式，或是表示整行子 Var 的 ROW()
			 * 等等。利用表达式类型信息尽力而为。
			 */
			int32		item_width;
			QualCost	cost;

			item_width = get_typavgwidth(exprType(node), exprTypmod(node));
			Assert(item_width > 0);
			tuple_width += item_width;
			/* 不完全清楚是否需要计入代价，但还是计入吧 */
			cost_qual_eval_node(&cost, node, root);
			rel->reltarget->cost.startup += cost.startup;
			rel->reltarget->cost.per_tuple += cost.per_tuple;
		}
	}

	/*
	 * 如果有整行引用，将其宽度估算为每列宽度之和加上堆元组头开销。
	 */
	if (have_wholerow_var)
	{
		int64		wholerow_width = MAXALIGN(SizeofHeapTupleHeader);

		if (reloid != InvalidOid)
		{
			/* 真实关系，因此估算真实元组宽度 */
			wholerow_width += get_relation_data_width(reloid,
													  rel->attr_widths - rel->min_attr);
		}
		else
		{
			/* 利用虚假关系的信息尽力而为 */
			AttrNumber	i;

			for (i = 1; i <= rel->max_attr; i++)
				wholerow_width += rel->attr_widths[i - rel->min_attr];
		}

		rel->attr_widths[0 - rel->min_attr] = clamp_width_est(wholerow_width);

		/*
		 * 将整行 Var 作为输出元组的一部分计入。是的，运行时确实就是这样做的。
		 */
		tuple_width += wholerow_width;
	}

	rel->reltarget->width = clamp_width_est(tuple_width);
}

/*
 * set_pathtarget_cost_width
 * 		设置 PathTarget tlist 的估算求值代价和输出宽度。
 *
 * 为了记法方便，返回传入的同一个 PathTarget 指针。
 *
 * 本函数的大多数（虽然并非全部）用法发生在我们为基关系运行了
 * set_rel_width() 之后；因此我们通常可以获得缓存的 Var 宽度估算值。
 * 如果不能，则回退到基于数据类型的宽度估算值。目前规划早期的 PathTarget
 * 用法对宽度精度要求不高，不值得去查询目录以获取更好的数据。
 */
PathTarget *
set_pathtarget_cost_width(PlannerInfo *root, PathTarget *target)
{
	int64		tuple_width = 0;
	ListCell   *lc;

	/* 假定 Var 代价为零，但其他表达式不是 */
	target->cost.startup = 0;
	target->cost.per_tuple = 0;

	foreach(lc, target->exprs)
	{
		Node	   *node = (Node *) lfirst(lc);

		tuple_width += get_expr_width(root, node);

		/* 对于非 Var，计入求值代价 */
		if (!IsA(node, Var))
		{
			QualCost	cost;

			cost_qual_eval_node(&cost, node, root);
			target->cost.startup += cost.startup;
			target->cost.per_tuple += cost.per_tuple;
		}
	}

	target->width = clamp_width_est(tuple_width);

	return target;
}

/*
 * get_expr_width
 * 		估算给定表达式的宽度：尝试使用 Var 所属 RelOptInfo 中缓存的宽度；
 * 		若无法获取或给定 Node 不是 Var，则回退到该类型的平均宽度。
 */
static int32
get_expr_width(PlannerInfo *root, const Node *expr)
{
	int32		width;

	if (IsA(expr, Var))
	{
		const Var  *var = (const Var *) expr;

		/* 此处不应看到任何上层 Var */
		Assert(var->varlevelsup == 0);

		/* 尝试从 RelOptInfo 缓存获取数据 */
		if (!IS_SPECIAL_VARNO(var->varno) &&
			var->varno < root->simple_rel_array_size)
		{
			RelOptInfo *rel = root->simple_rel_array[var->varno];

			if (rel != NULL &&
				var->varattno >= rel->min_attr &&
				var->varattno <= rel->max_attr)
			{
				int			ndx = var->varattno - rel->min_attr;

				if (rel->attr_widths[ndx] > 0)
					return rel->attr_widths[ndx];
			}
		}

		/*
		 * 没有可用的缓存数据，因此仅使用类型信息估算。
		 */
		width = get_typavgwidth(var->vartype, var->vartypmod);
		Assert(width > 0);

		return width;
	}

	width = get_typavgwidth(exprType(expr), exprTypmod(expr));
	Assert(width > 0);
	return width;
}

/*
 * relation_byte_size
 * 	  估算给定宽度（字节大小）的给定元组数所需的存储空间（字节）。
 */
static double
relation_byte_size(double tuples, int width)
{
	return tuples * (MAXALIGN(width) + MAXALIGN(SizeofHeapTupleHeader));
}

/*
 * page_size
 * 	  返回给定宽度（字节大小）的给定元组数所覆盖的页数估算值。
 */
static double
page_size(double tuples, int width)
{
	return ceil(relation_byte_size(tuples, width) / BLCKSZ);
}

/*
 * 根据为路径预留的工作进程数，估算每个工作进程将完成的工作比例。
 */
static double
get_parallel_divisor(Path *path)
{
	double		parallel_divisor = path->parallel_workers;

	/*
	 * 并行查询的早期经验表明：当只有一个工作进程时，领导进程通常会对执行
	 * 计划的并行部分做出非常显著的贡献；但随着工作进程增加，领导进程做得
	 * 越来越少，因为它忙于从工作进程读取元组并执行所需的任何非并行后处理。
	 * 到 4 个工作进程时，领导进程不再做出有意义的贡献。因此目前估算领导
	 * 进程花费 30% 的时间服务每个工作进程，其余时间执行并行计划。
	 */
	if (parallel_leader_participation)
	{
		double		leader_contribution;

		leader_contribution = 1.0 - (0.3 * path->parallel_workers);
		if (leader_contribution > 0)
			parallel_divisor += leader_contribution;
	}

	return parallel_divisor;
}

/*
 * compute_bitmap_pages
 * 	  估算位图堆扫描中从堆获取的页数。
 *
 * "baserel" 是待扫描的关系
 * "bitmapqual" 是由 IndexPath、BitmapAndPath 和 BitmapOrPath 组成的树
 * "loop_count" 是用于纳入缓存行为估算的索引扫描重复次数
 *
 * 如果 cost_p 不为 NULL，则在 *cost_p 中返回 indexTotalCost 估算值。
 * 如果 tuples_p 不为 NULL，则在 *tuples_p 中返回 tuples_fetched 估算值。
 */
double
compute_bitmap_pages(PlannerInfo *root, RelOptInfo *baserel,
					 Path *bitmapqual, double loop_count,
					 Cost *cost_p, double *tuples_p)
{
	Cost		indexTotalCost;
	Selectivity indexSelectivity;
	double		T;
	double		pages_fetched;
	double		tuples_fetched;
	double		heap_pages;
	double		maxentries;

	/*
	 * 获取生成位图的总代价及其总选择率。
	 */
	cost_bitmap_tree_node(bitmapqual, &indexTotalCost, &indexSelectivity);

	/*
	 * 估算获取的主表页数。
	 */
	tuples_fetched = clamp_row_est(indexSelectivity * baserel->tuples);

	T = (baserel->pages > 1) ? (double) baserel->pages : 1.0;

	/*
	 * 对于单次扫描，需要获取的堆页数与 T <= b 情况（即无需重新读取）下的
	 * Mackert 和 Lohman 公式相同。
	 */
	pages_fetched = (2.0 * T * tuples_fetched) / (2.0 * T + tuples_fetched);

	/*
	 * 计算从堆获取的页数。然后基于当前 work_mem 估算值获取位图中的估算
	 * maxentries。（注意我们总是基于单次迭代将获取的页数来执行此计算，即使
	 * loop_count > 1 也是如此。这是正确的，因为一次只会在位图中存储那么
	 * 多条目。）
	 */
	heap_pages = Min(pages_fetched, baserel->pages);
	maxentries = tbm_calculate_entries(work_mem * (Size) 1024);

	if (loop_count > 1)
	{
		/*
		 * 对于重复位图扫描，在 Mackert 和 Lohman 公式中将获取的元组数按扫描
		 * 次数等比例放大，以便估算所有扫描获取的页数。然后按比例分摊单次扫描
		 * 的代价。
		 */
		pages_fetched = index_pages_fetched(tuples_fetched * loop_count,
											baserel->pages,
											get_indexpath_pages(bitmapqual),
											root);
		pages_fetched /= loop_count;
	}

	if (pages_fetched >= T)
		pages_fetched = T;
	else
		pages_fetched = ceil(pages_fetched);

	if (maxentries < heap_pages)
	{
		double		exact_pages;
		double		lossy_pages;

		/*
		 * 对有损（lossy）页数的粗略近似。由于 tbm_lossify() 的编写方式，一旦
		 * 内存紧张，有损页数就会急剧增加；该公式具有这一特性，且在测试中似乎
		 * 表现尚可，但我们或许能以某种方式做得更好。
		 */
		lossy_pages = Max(0, heap_pages - maxentries / 2);
		exact_pages = heap_pages - lossy_pages;

		/*
		 * 如果存在有损页，则重新计算位图堆节点处理的元组数。这里我们假定给定
		 * 元组来自精确页的概率等于给定页是精确页的概率。这未必为真，但尚不清楚
		 * 如何做得更好。
		 */
		if (lossy_pages > 0)
			tuples_fetched =
				clamp_row_est(indexSelectivity *
							  (exact_pages / heap_pages) * baserel->tuples +
							  (lossy_pages / heap_pages) * baserel->tuples);
	}

	if (cost_p)
		*cost_p = indexTotalCost;
	if (tuples_p)
		*tuples_p = tuples_fetched;

	return pages_fetched;
}

/*
 * compute_gather_rows
 * 	  估算汇总（归并汇总）节点的行数。
 *
 * 在并行计划中，每个工作进程的行数估算值是通过将总行数除以
 * parallel_divisor 来确定的，该除数除工作进程数外还计入了领导进程的
 * 贡献。因此，在估算汇总（归并汇总）节点的行数时，我们将每工作进程
 * 行数乘以相同的 parallel_divisor 以撤销该除法。
 */
double
compute_gather_rows(Path *path)
{
	Assert(path->parallel_workers > 0);

	return clamp_row_est(path->rows * get_parallel_divisor(path));
}
