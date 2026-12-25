/*-------------------------------------------------------------------------
 *
 * planagg.c
 * 	  针对聚合查询的特殊规划。
 *
 * 本模块尝试将 MIN/MAX 聚合函数替换为如下形式的子查询：
 * 		(SELECT col FROM tab
 * 		 WHERE col IS NOT NULL AND existing-quals
 * 		 ORDER BY col ASC/DESC
 * 		 LIMIT 1)
 * 如果 tab.col 上存在合适的索引，这可能比通用的全行扫描聚合计划快得多。
 * 可以通过生成多个子查询来处理多个 MIN/MAX 聚合，且它们的排序方向可以
 * 不同。不过，如果查询包含任何不可优化的聚合，就没有意义了，因为无论如何
 * 都必须扫描所有行。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/plan/planagg.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/htup_details.h"
#include "catalog/pg_aggregate.h"
#include "catalog/pg_type.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/planmain.h"
#include "optimizer/planner.h"
#include "optimizer/subselect.h"
#include "optimizer/tlist.h"
#include "parser/parse_clause.h"
#include "parser/parsetree.h"
#include "rewrite/rewriteManip.h"
#include "utils/lsyscache.h"
#include "utils/syscache.h"

static bool can_minmax_aggs(PlannerInfo *root, List **context);
static bool build_minmax_path(PlannerInfo *root, MinMaxAggInfo *mminfo,
							  Oid eqop, Oid sortop, bool reverse_sort,
							  bool nulls_first);
static void minmax_qp_callback(PlannerInfo *root, void *extra);
static Oid	fetch_agg_sort_op(Oid aggfnoid);


/*
 * preprocess_minmax_aggregates - 预处理 MIN/MAX 聚合
 *
 * 检查查询是否包含可能通过索引扫描优化的 MIN/MAX 聚合函数。如果包含，
 * 且所有聚合都可能被优化，则创建一个 MinMaxAggPath 并将其添加到
 * (UPPERREL_GROUP_AGG, NULL) 上层关系中。
 *
 * 此函数应在 grouping_planner() 即将调用 query_planner() 之前调用，因为
 * 我们通过克隆规划器状态并在修改后的查询解析树上调用 query_planner() 来
 * 生成索引扫描路径。因此，query_planner() 之前所需的所有预处理都必须已经
 * 完成。此函数依赖 root->agginfos 中的聚合列表，因此 preprocess_aggrefs()
 * 也必须已经调用。
 */
void
preprocess_minmax_aggregates(PlannerInfo *root)
{
	Query	   *parse = root->parse;
	FromExpr   *jtnode;
	RangeTblRef *rtr;
	RangeTblEntry *rte;
	List	   *aggs_list;
	RelOptInfo *grouped_rel;
	ListCell   *lc;

	/* 此时 minmax_aggs 列表应为空 */
	Assert(root->minmax_aggs == NIL);

	/* 如果查询没有聚合则无需执行任何操作 */
	if (!parse->hasAggs)
		return;

	Assert(!parse->setOperations);	/* 如果是集合操作则不应进入此处 */
	Assert(parse->rowMarks == NIL); /* 如果是 FOR UPDATE 也不应进入此处 */

	/*
	 * 拒绝不可优化的情况。
	 *
	 * 不处理 GROUP BY 或窗口函数，因为当前分组实现无论如何都需要查看所有行，
	 * 因此优化 MIN/MAX 意义不大。
	 */
	if (parse->groupClause || list_length(parse->groupingSets) > 1 ||
		parse->hasWindowFuncs)
		return;

	/*
	 * 如果查询包含任何 CTE 则拒绝；无法在 CTE 上构建索引扫描，因此此处不可能
	 * 成功。（如果 CTE 未被引用则并非如此，但似乎不值得耗费周期去检查。）
	 */
	if (parse->cteList)
		return;

	/*
	 * 还将查询限制为仅引用一张表，因为连接条件无法合理处理。（也许可以处理
	 * 包含笛卡尔积连接的查询，但几乎不值得费这个劲。）不过，这张单表可能因
	 * 子查询而嵌套在多层 FromExpr 中。注意，这"单张"表也可以是继承父表，
	 * 包括已扁平化为 appendrel 的 UNION ALL 子查询的情况。
	 */
	jtnode = parse->jointree;
	while (IsA(jtnode, FromExpr))
	{
		if (list_length(jtnode->fromlist) != 1)
			return;
		jtnode = linitial(jtnode->fromlist);
	}
	if (!IsA(jtnode, RangeTblRef))
		return;
	rtr = (RangeTblRef *) jtnode;
	rte = planner_rt_fetch(rtr->rtindex, root);
	if (rte->rtekind == RTE_RELATION)
		 /* 普通关系，可以 */ ;
	else if (rte->rtekind == RTE_SUBQUERY && rte->inh)
		 /* 已扁平化的 UNION ALL 子查询，可以 */ ;
	else
		return;

	/*
	 * 检查所有聚合函数，验证它们全部都是 MIN/MAX 聚合。一旦发现不是的，立即
	 * 停止。
	 */
	aggs_list = NIL;
	if (!can_minmax_aggs(root, &aggs_list))
		return;

	/*
	 * 确定，至少有可能执行此优化。为每个聚合构建一条访问路径。如果任何聚合
	 * 证明不可索引，则放弃；仅优化其中一部分没有意义。
	 */
	foreach(lc, aggs_list)
	{
		MinMaxAggInfo *mminfo = (MinMaxAggInfo *) lfirst(lc);
		Oid			eqop;
		bool		reverse;

		/*
		 * 需要与聚合的排序操作符配套的相等操作符。
		 */
		eqop = get_equality_op_for_ordering_op(mminfo->aggsortop, &reverse);
		if (!OidIsValid(eqop))	/* 不应发生 */
			elog(ERROR, "could not find equality operator for ordering operator %u",
				 mminfo->aggsortop);

		/*
		 * 可以使用产生 NULLS FIRST 或 NULLS LAST 的排序；此外两者之间不太可能
		 * 有太大性能差异，因此如果第一种方式命中，似乎不值得对两种方式都估算代价。
		 * 如果操作符是反向排序操作符，NULLS FIRST 更可能可用，因此在 reverse
		 * 为真时先尝试它。
		 */
		if (build_minmax_path(root, mminfo, eqop, mminfo->aggsortop, reverse, reverse))
			continue;
		if (build_minmax_path(root, mminfo, eqop, mminfo->aggsortop, reverse, !reverse))
			continue;

		/* 此聚合没有可索引路径，因此失败 */
		return;
	}

	/*
	 * 确定，可以按这种方式执行查询。准备创建 MinMaxAggPath 节点。
	 *
	 * 首先，为每个聚合创建一个输出 Param 节点。（如果最终没有使用
	 * MinMaxAggPath，我们会为每个聚合浪费一个 PARAM_EXEC 槽，但这不值得担心。
	 * 遗憾的是，我们无法等到 create_plan 时再决定是否创建该 Param。）
	 */
	foreach(lc, aggs_list)
	{
		MinMaxAggInfo *mminfo = (MinMaxAggInfo *) lfirst(lc);

		mminfo->param =
			SS_make_initplan_output_param(root,
										  exprType((Node *) mminfo->target),
										  -1,
										  exprCollation((Node *) mminfo->target));
	}

	/*
	 * 使用适当的估算代价和其他所需数据创建 MinMaxAggPath 节点，并将其添加到
	 * UPPERREL_GROUP_AGG 上层关系中，它将在那里与标准聚合实现竞争。（它很可能
	 * 总是胜出，但此处无需做此假设。）
	 *
	 * 注意：grouping_planner 尚未创建这个上层关系，但我们先创建它也没有问题。
	 * 我们不会在其中填入正确的 consider_parallel 值，但 MinMaxAggPath 路径目前
	 * 无论如何都绝不是并行安全的，所以无关紧要。同样，尚未填充关系中的 FDW
	 * 相关字段也无关紧要。此外，因为不存在行标记，已知 processed_tlist 不再
	 * 需要更改，所以现在创建 pathtarget 是安全的。
	 */
	grouped_rel = fetch_upper_rel(root, UPPERREL_GROUP_AGG, NULL);
	add_path(grouped_rel, (Path *)
			 create_minmaxagg_path(root, grouped_rel,
								   create_pathtarget(root,
													 root->processed_tlist),
								   aggs_list,
								   (List *) parse->havingQual));
}

/*
 * can_minmax_aggs
 * 		检查查询中的所有聚合，验证它们是否全部为 MIN/MAX 聚合。如果是，
 * 		则为它们构建 MinMaxAggInfo 节点列表。
 *
 * 如果发现非 MIN/MAX 聚合则返回 false，否则返回 true。
 */
static bool
can_minmax_aggs(PlannerInfo *root, List **context)
{
	ListCell   *lc;

	/*
	 * 此函数过去必须自行扫描查询，但现在只需浏览由 preprocess_aggrefs 创建
	 * 的 AggInfo 列表即可。
	 */
	foreach(lc, root->agginfos)
	{
		AggInfo    *agginfo = lfirst_node(AggInfo, lc);
		Aggref	   *aggref = linitial_node(Aggref, agginfo->aggrefs);
		Oid			aggsortop;
		TargetEntry *curTarget;
		MinMaxAggInfo *mminfo;

		Assert(aggref->agglevelsup == 0);
		if (list_length(aggref->args) != 1)
			return false;		/* 它不可能是 MIN/MAX */

		/*
		 * ORDER BY 对 MIN/MAX 通常无关紧要，但如果 aggsortop 的操作符类将不完全
		 * 相同的值视为相等，它可能会改变结果。例如，按 numeric_ops，4.0 和 4.00
		 * 相等但可区分。如果 MIN() 接收到多个等于 4.0 的值且没有小于 4.0 的值，
		 * 则返回哪一个相等的值是未指定的。若某个 ORDER BY 表达式对于这些相等的
		 * 参数值各有不同的值，结果就会再次变为可预测的。这是一种冷门需求，我们
		 * 不用子查询路径实现它。无论如何，此测试使我们能快速拒绝有序集聚合。
		 */
		if (aggref->aggorder != NIL)
			return false;
		/* 注意：不关心是否指定了 DISTINCT ... */

		/*
		 * 当存在 FILTER 子句时，也许可以通过将过滤条件添加到所生成子查询的 qual
		 * 中来实现此优化。目前直接放弃。
		 */
		if (aggref->aggfilter != NULL)
			return false;

		aggsortop = fetch_agg_sort_op(aggref->aggfnoid);
		if (!OidIsValid(aggsortop))
			return false;		/* 不是 MIN/MAX 聚合 */

		curTarget = (TargetEntry *) linitial(aggref->args);

		if (contain_mutable_functions((Node *) curTarget->expr))
			return false;		/* 不具备潜在可索引性 */

		if (type_is_rowtype(exprType((Node *) curTarget->expr)))
			return false;		/* IS NOT NULL 会有怪异的语义 */

		mminfo = makeNode(MinMaxAggInfo);
		mminfo->aggfnoid = aggref->aggfnoid;
		mminfo->aggsortop = aggsortop;
		mminfo->target = curTarget->expr;
		mminfo->subroot = NULL; /* 暂不计算路径 */
		mminfo->path = NULL;
		mminfo->pathcost = 0;
		mminfo->param = NULL;

		*context = lappend(*context, mminfo);
	}
	return true;
}

/*
 * build_minmax_path
 * 		给定一个 MIN/MAX 聚合，尝试构建一条可用于优化它的索引扫描 Path。
 *
 * 如果成功，将最优路径存入 *mminfo 并返回 true。否则返回 false。
 */
static bool
build_minmax_path(PlannerInfo *root, MinMaxAggInfo *mminfo,
				  Oid eqop, Oid sortop, bool reverse_sort, bool nulls_first)
{
	PlannerInfo *subroot;
	Query	   *parse;
	TargetEntry *tle;
	List	   *tlist;
	NullTest   *ntest;
	SortGroupClause *sortcl;
	RelOptInfo *final_rel;
	Path	   *sorted_path;
	Cost		path_cost;
	double		path_fraction;

	/*
	 * 我们要构建的实际上是一个子 SELECT 查询，因此克隆当前查询层级的状态并
	 * 调整它，使其看起来像一个子查询。任何外层引用现在都比之前高一个层级。
	 * （这意味着完成之后，不会存在层级为 1 的 Var，这正是该子查询能够成为
	 * InitPlan 的原因。）
	 */
	subroot = palloc_object(PlannerInfo);
	memcpy(subroot, root, sizeof(PlannerInfo));
	subroot->query_level++;
	subroot->parent_root = root;
	subroot->plan_name = choose_plan_name(root->glob, "minmax", true);
	subroot->alternative_plan_name = root->plan_name;

	/* 重置子计划相关内容 */
	subroot->plan_params = NIL;
	subroot->outer_params = NULL;
	subroot->init_plans = NIL;
	subroot->agginfos = NIL;
	subroot->aggtransinfos = NIL;

	subroot->parse = parse = copyObject(root->parse);
	IncrementVarSublevelsUp((Node *) parse, 1, 1);

	/* append_rel_list 可能包含外层 Var？ */
	subroot->append_rel_list = copyObject(root->append_rel_list);
	IncrementVarSublevelsUp((Node *) subroot->append_rel_list, 1, 1);
	/* 目前不应有任何需要转换的外连接信息 */
	Assert(subroot->join_info_list == NIL);
	/* 而且也尚未创建等价类 */
	Assert(subroot->eq_classes == NIL);
	/* 而且也尚未创建 PlaceHolderInfo */
	Assert(subroot->placeholder_list == NIL);

	/*----------
	 * 生成如下形式的修改后查询：
	 * 		(SELECT col FROM tab
	 * 		 WHERE col IS NOT NULL AND existing-quals
	 * 		 ORDER BY col ASC/DESC
	 * 		 LIMIT 1)
	 * ----------
	 */
	/* 单个作为聚合目标的 tlist 项 */
	tle = makeTargetEntry(copyObject(mminfo->target),
						  (AttrNumber) 1,
						  pstrdup("agg_target"),
						  false);
	tlist = list_make1(tle);
	subroot->processed_tlist = parse->targetList = tlist;

	/* 不再有 HAVING、DISTINCT 或聚合函数 */
	parse->havingQual = NULL;
	subroot->hasHavingQual = false;
	parse->distinctClause = NIL;
	parse->hasDistinctOn = false;
	parse->hasAggs = false;

	/* 构建 "target IS NOT NULL" 表达式 */
	ntest = makeNode(NullTest);
	ntest->nulltesttype = IS_NOT_NULL;
	ntest->arg = copyObject(mminfo->target);
	/* 已在 can_minmax_aggs 中检查过它不是行类型 */
	ntest->argisrow = false;
	ntest->location = -1;

	/* 用户可能已经在 WHERE 中写了该条件 */
	if (!list_member((List *) parse->jointree->quals, ntest))
		parse->jointree->quals = (Node *)
			lcons(ntest, (List *) parse->jointree->quals);

	/* 构建合适的 ORDER BY 子句 */
	sortcl = makeNode(SortGroupClause);
	sortcl->tleSortGroupRef = assignSortGroupRef(tle, subroot->processed_tlist);
	sortcl->eqop = eqop;
	sortcl->sortop = sortop;
	sortcl->reverse_sort = reverse_sort;
	sortcl->nulls_first = nulls_first;
	sortcl->hashable = false;	/* 无需将其设为精确值 */
	parse->sortClause = list_make1(sortcl);

	/* 为 LIMIT 1 设置表达式 */
	parse->limitOffset = NULL;
	parse->limitCount = (Node *) makeConst(INT8OID, -1, InvalidOid,
										   sizeof(int64),
										   Int64GetDatum(1), false,
										   true);

	/*
	 * 为此查询生成最优路径，并告知 query_planner 我们有 LIMIT 1。
	 */
	subroot->tuple_fraction = 1.0;
	subroot->limit_tuples = 1.0;

	final_rel = query_planner(subroot, minmax_qp_callback, NULL);

	/*
	 * 由于没有通过 subquery_planner() 处理该子查询，必须自行执行它本会完成
	 * 的一些清理工作，尤其是处理此子查询内使用的参数和 InitPlan。（如果最终
	 * 未使用该子计划，这无关紧要。）
	 */
	SS_identify_outer_params(subroot);
	SS_charge_for_initplans(subroot, final_rel);

	/*
	 * 获取最优的预排序路径，即仅获取一行时最廉价的路径。如果不存在这样的路径，
	 * 则失败。
	 */
	if (final_rel->rows > 1.0)
		path_fraction = 1.0 / final_rel->rows;
	else
		path_fraction = 1.0;

	sorted_path =
		get_cheapest_fractional_path_for_pathkeys(final_rel->pathlist,
												  subroot->query_pathkeys,
												  NULL,
												  path_fraction);
	if (!sorted_path)
		return false;

	/*
	 * 该路径可能不严格返回我们所需的内容，因此修正它。（假设这不会改变哪条
	 * 路径最廉价的结论。）
	 */
	sorted_path = apply_projection_to_path(subroot, final_rel, sorted_path,
										   create_pathtarget(subroot,
															 subroot->processed_tlist));

	/*
	 * 确定仅从预排序路径获取第一行的代价。
	 *
	 * 注意：此处的代价计算应与 compare_fractional_path_costs() 保持一致。
	 */
	path_cost = sorted_path->startup_cost +
		path_fraction * (sorted_path->total_cost - sorted_path->startup_cost);

	/* 保存状态以供后续处理 */
	mminfo->subroot = subroot;
	mminfo->path = sorted_path;
	mminfo->pathcost = path_cost;

	return true;
}

/*
 * 在 query_planner() 期间计算 query_pathkeys 和其他 pathkeys
 */
static void
minmax_qp_callback(PlannerInfo *root, void *extra)
{
	root->group_pathkeys = NIL;
	root->window_pathkeys = NIL;
	root->distinct_pathkeys = NIL;

	root->sort_pathkeys =
		make_pathkeys_for_sortclauses(root,
									  root->parse->sortClause,
									  root->parse->targetList);

	root->query_pathkeys = root->sort_pathkeys;
}

/*
 * 获取与聚合关联的排序操作符 OID（如果有）。如果不存在此类操作符，则返回
 * InvalidOid。
 */
static Oid
fetch_agg_sort_op(Oid aggfnoid)
{
	HeapTuple	aggTuple;
	Form_pg_aggregate aggform;
	Oid			aggsortop;

	/* 从 pg_aggregate 获取聚合条目 */
	aggTuple = SearchSysCache1(AGGFNOID, ObjectIdGetDatum(aggfnoid));
	if (!HeapTupleIsValid(aggTuple))
		return InvalidOid;
	aggform = (Form_pg_aggregate) GETSTRUCT(aggTuple);
	aggsortop = aggform->aggsortop;
	ReleaseSysCache(aggTuple);

	return aggsortop;
}
