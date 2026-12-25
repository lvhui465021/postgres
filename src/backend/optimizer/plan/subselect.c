/*-------------------------------------------------------------------------
 *
 * subselect.c
 * 	  子查询（subselect）的规划例程。
 *
 * 本模块处理 SubLink 和 CTE，但不处理子查询 RTE（即不处理
 * FROM 中的子 SELECT 情形）。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/plan/subselect.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/htup_details.h"
#include "catalog/pg_operator.h"
#include "catalog/pg_type.h"
#include "executor/executor.h"
#include "executor/nodeSubplan.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/clauses.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/paramassign.h"
#include "optimizer/pathnode.h"
#include "optimizer/planmain.h"
#include "optimizer/planner.h"
#include "optimizer/prep.h"
#include "optimizer/subselect.h"
#include "parser/parse_relation.h"
#include "rewrite/rewriteManip.h"
#include "utils/builtins.h"
#include "utils/lsyscache.h"
#include "utils/syscache.h"


typedef struct convert_testexpr_context
{
	PlannerInfo *root;
	List	   *subst_nodes;	/* 用于替换 Param 的节点 */
} convert_testexpr_context;

typedef struct process_sublinks_context
{
	PlannerInfo *root;
	bool		isTopQual;
} process_sublinks_context;

typedef struct finalize_primnode_context
{
	PlannerInfo *root;
	Bitmapset  *paramids;		/* 找到的非局部 PARAM_EXEC 参数 ID */
} finalize_primnode_context;

typedef struct inline_cte_walker_context
{
	const char *ctename;		/* 目标 CTE 的名称及相对层级 */
	int			levelsup;
	Query	   *ctequery;		/* 待替换的查询 */
} inline_cte_walker_context;


static Node *build_subplan(PlannerInfo *root, Plan *plan, Path *path,
						   PlannerInfo *subroot, List *plan_params,
						   SubLinkType subLinkType, int subLinkId,
						   Node *testexpr, List *testexpr_paramids,
						   bool unknownEqFalse);
static List *generate_subquery_params(PlannerInfo *root, List *tlist,
									  List **paramIds);
static List *generate_subquery_vars(PlannerInfo *root, List *tlist,
									Index varno);
static Node *convert_testexpr(PlannerInfo *root,
							  Node *testexpr,
							  List *subst_nodes);
static Node *convert_testexpr_mutator(Node *node,
									  convert_testexpr_context *context);
static bool subplan_is_hashable(Plan *plan, bool unknownEqFalse);
static bool subpath_is_hashable(Path *path, bool unknownEqFalse);
static bool testexpr_is_hashable(Node *testexpr, List *param_ids);
static bool test_opexpr_is_hashable(OpExpr *testexpr, List *param_ids);
static bool hash_ok_operator(OpExpr *expr);
static bool contain_dml(Node *node);
static bool contain_dml_walker(Node *node, void *context);
static bool contain_outer_selfref(Node *node);
static bool contain_outer_selfref_walker(Node *node, Index *depth);
static void inline_cte(PlannerInfo *root, CommonTableExpr *cte);
static bool inline_cte_walker(Node *node, inline_cte_walker_context *context);
static bool sublink_testexpr_is_not_nullable(PlannerInfo *root, SubLink *sublink);
static bool simplify_EXISTS_query(PlannerInfo *root, Query *query);
static Query *convert_EXISTS_to_ANY(PlannerInfo *root, Query *subselect,
									Node **testexpr, List **paramIds);
static Node *replace_correlation_vars_mutator(Node *node, PlannerInfo *root);
static Node *process_sublinks_mutator(Node *node,
									  process_sublinks_context *context);
static Bitmapset *finalize_plan(PlannerInfo *root,
								Plan *plan,
								int gather_param,
								Bitmapset *valid_params,
								Bitmapset *scan_params);
static bool finalize_primnode(Node *node, finalize_primnode_context *context);
static bool finalize_agg_primnode(Node *node, finalize_primnode_context *context);
static const char *sublinktype_to_string(SubLinkType subLinkType);


/*
 * 获取计划输出的第一列的数据类型/typmod/排序规则。
 *
 * 保存此信息是为了 ARRAY_SUBLINK 执行，以及给无法访问 SubPlan 节点
 * 关联计划的 exprType()/exprTypmod()/exprCollation() 使用。
 * 实际上只有 EXPR_SUBLINK 和 ARRAY_SUBLINK 子计划需要此信息，
 * 但为保持一致，我们总是保存它。
 */
static void
get_first_col_type(Plan *plan, Oid *coltype, int32 *coltypmod,
				   Oid *colcollation)
{
	/* 在 EXISTS 等情形下，tlist 可能为空；随意使用 VOID */
	if (plan->targetlist)
	{
		TargetEntry *tent = linitial_node(TargetEntry, plan->targetlist);

		if (!tent->resjunk)
		{
			*coltype = exprType((Node *) tent->expr);
			*coltypmod = exprTypmod((Node *) tent->expr);
			*colcollation = exprCollation((Node *) tent->expr);
			return;
		}
	}
	*coltype = VOIDOID;
	*coltypmod = -1;
	*colcollation = InvalidOid;
}

/*
 * 将解析器创建的 SubLink 转换为 SubPlan。
 *
 * 输入参数包括 SubLink 包含的查询、类型、ID 以及 testexpr，
 * 同时还会告知该表达式是否出现在 WHERE/HAVING qual 的顶层。
 *
 * 注意：假定 testexpr 已经过 AND/OR 扁平化（实际上已经过
 * eval_const_expressions），但尚未转换为隐式 AND 形式；
 * 其中的任何 SubLink 也应已转换为 SubPlan。不过，子查询尚未处理。
 *
 * 结果是在可执行表达式中用于替换 SubLink 节点的任何内容。
 * 如果将该子计划作为常规子计划执行，结果就是构建好的 SubPlan 节点。
 * 如果将其作为 InitPlan 执行，则 SubPlan 节点会放入 root->init_plans，
 * 此处返回的是表示该 InitPlan 结果的表达式树：通常只是一个表示单个标量
 * 结果的 Param 节点，但也可能是包含多个 Param 节点的行比较树，
 * 或者对于 MULTIEXPR 子查询是一个简单的 NULL 常量（因为真正的输出 Param
 * 在树的其他位置，而 MULTIEXPR 子查询本身位于一个值无关紧要的 resjunk
 * tlist 条目中）。
 */
static Node *
make_subplan(PlannerInfo *root, Query *orig_subquery,
			 SubLinkType subLinkType, int subLinkId,
			 Node *testexpr, bool isTopQual)
{
	Query	   *subquery;
	bool		simple_exists = false;
	double		tuple_fraction;
	PlannerInfo *subroot;
	RelOptInfo *final_rel;
	Path	   *best_path;
	Plan	   *plan;
	List	   *plan_params;
	Node	   *result;
	const char *sublinkstr = sublinktype_to_string(subLinkType);

	/*
	 * 复制源 Query 节点。这是一个临时变通方案，用于解决解析器可能生成
	 * 多个链接指向同一个子 Query 节点、而规划器又会修改该 Query 的问题。
	 * 后续重构查询树时应尝试清理这里...
	 */
	subquery = copyObject(orig_subquery);

	/*
	 * 如果是 EXISTS 子计划，我们或许能够对其进行简化。
	 */
	if (subLinkType == EXISTS_SUBLINK)
		simple_exists = simplify_EXISTS_query(root, subquery);

	/*
	 * 对于 EXISTS 子计划，通知下层规划器预计只会取回第一个元组。
	 * 对于 ALL 和 ANY 子计划，一旦测试条件失败或匹配即可停止求值，
	 * 因此往往不会取回全部元组；由于没有更好的想法，指定取回 50%。
	 * 对于 EXPR、MULTIEXPR 和 ROWCOMPARE 子计划，使用默认行为
	 * （反正我们只预期输出一行）。
	 *
	 * 注意：如果修改这些数字，请同步修改 path/costsize.c 中的 cost_subplan()。
	 *
	 * XXX 如果 ANY 子计划无相关参数，build_subplan 可能决定对其输出进行哈希。
	 * 那种情况下指定全部取回本会更好。不过目前只能在生成子计划之后才能检查
	 * 是否可哈希 :-(。（判断是否能放入 hash_mem 才是真正的难点。）
	 * 因此，我们不敢对取回元组的比例过于乐观，以免选出不利于物化情形的计划。
	 */
	if (subLinkType == EXISTS_SUBLINK)
		tuple_fraction = 1.0;	/* 就像 LIMIT 1 一样 */
	else if (subLinkType == ALL_SUBLINK ||
			 subLinkType == ANY_SUBLINK)
		tuple_fraction = 0.5;	/* 50% */
	else
		tuple_fraction = 0.0;	/* 默认行为 */

	/* 当前查询层级中不应正在使用 plan_params */
	Assert(root->plan_params == NIL);

	/* 为子查询生成 Path */
	subroot = subquery_planner(root->glob, subquery,
							   choose_plan_name(root->glob, sublinkstr, true),
							   root, NULL, false, tuple_fraction, NULL);

	/* 隔离此特定子计划所需的参数 */
	plan_params = root->plan_params;
	root->plan_params = NIL;

	/*
	 * 选择最佳 Path 并将其转换为 Plan。至少就目前而言，
	 * 似乎没有理由推迟这一步。
	 */
	final_rel = fetch_upper_rel(subroot, UPPERREL_FINAL, NULL);
	best_path = get_cheapest_fractional_path(final_rel, tuple_fraction);

	plan = create_plan(subroot, best_path);

	/* 并转换为 SubPlan 或 InitPlan 格式。 */
	result = build_subplan(root, plan, best_path,
						   subroot, plan_params,
						   subLinkType, subLinkId,
						   testexpr, NIL, isTopQual);

	/*
	 * 如果这是一个带有不重要目标列表的相关 EXISTS，或许能将其转换为
	 * 等价的 IN，再通过哈希实现。目前尚无足够信息判断哪种方式可能更好
	 * （这取决于 EXISTS qual 的预期执行次数，而我们处于外层查询规划的
	 * 极早期阶段，无法估算这一点）。因此若可能就同时生成两种计划，
	 * 留给 setrefs.c 决定使用哪一种。
	 */
	if (simple_exists && IsA(result, SubPlan))
	{
		Node	   *newtestexpr;
		List	   *paramIds;

		/* 创建原始子查询的第二份副本 */
		subquery = copyObject(orig_subquery);
		/* 并重新简化 */
		simple_exists = simplify_EXISTS_query(root, subquery);
		Assert(simple_exists);
		/* 检查能否将其转换为 ANY 查询 */
		subquery = convert_EXISTS_to_ANY(root, subquery,
										 &newtestexpr, &paramIds);
		if (subquery)
		{
			char	   *plan_name;

			/*
			 * 为 ANY 子查询生成 Path；我们需要全部行。为此用户可见名称使用
			 * 不同的前缀，因为这是原始 EXISTS 子计划的 ANY 实现。
			 */
			plan_name = choose_plan_name(root->glob, "exists_to_any", true);
			subroot = subquery_planner(root->glob, subquery, plan_name,
									   root, subroot, false, 0.0, NULL);

			/* 隔离此特定子计划所需的参数 */
			plan_params = root->plan_params;
			root->plan_params = NIL;

			/* 选择最佳 Path */
			final_rel = fetch_upper_rel(subroot, UPPERREL_FINAL, NULL);
			best_path = final_rel->cheapest_total_path;

			/* 现在可以检查它是否能放入 hash_mem */
			if (subpath_is_hashable(best_path, true))
			{
				SubPlan    *hashplan;
				AlternativeSubPlan *asplan;

				/* 好的，完成 ANY 子查询的规划 */
				plan = create_plan(subroot, best_path);

				/* ... 并转换为 SubPlan 格式 */
				hashplan = castNode(SubPlan,
									build_subplan(root, plan, best_path,
												  subroot, plan_params,
												  ANY_SUBLINK, 0,
												  newtestexpr,
												  paramIds,
												  true));
				/* 检查是否得到了预期结果 */
				Assert(hashplan->parParam == NIL);
				Assert(hashplan->useHashTable);

				/* 留给 setrefs.c 决定使用哪种计划 */
				asplan = makeNode(AlternativeSubPlan);
				asplan->subplans = list_make2(result, hashplan);
				result = (Node *) asplan;
				root->hasAlternativeSubPlans = true;
			}
		}
	}

	return result;
}

/*
 * 根据原始输入构建 SubPlan 节点 --- make_subplan 的子例程
 *
 * 返回 SubPlan 本身，或者如 make_subplan 注释所述，在决定将其
 * 制作成 InitPlan 时返回替换表达式。
 */
static Node *
build_subplan(PlannerInfo *root, Plan *plan, Path *path,
			  PlannerInfo *subroot, List *plan_params,
			  SubLinkType subLinkType, int subLinkId,
			  Node *testexpr, List *testexpr_paramids,
			  bool unknownEqFalse)
{
	Node	   *result;
	SubPlan    *splan;
	ListCell   *lc;

	/*
	 * 初始化 SubPlan 节点。
	 *
	 * 注意：plan_id 和代价字段将在下文设置。
	 */
	splan = makeNode(SubPlan);
	splan->subLinkType = subLinkType;
	splan->plan_name = subroot->plan_name;
	splan->testexpr = NULL;
	splan->paramIds = NIL;
	get_first_col_type(plan, &splan->firstColType, &splan->firstColTypmod,
					   &splan->firstColCollation);
	splan->useHashTable = false;
	splan->unknownEqFalse = unknownEqFalse;
	splan->parallel_safe = plan->parallel_safe;
	splan->setParam = NIL;
	splan->parParam = NIL;
	splan->args = NIL;

	/*
	 * 构建 parParam 和 args 列表，列出当前查询层级将传递给此子计划的
	 * 参数 ID 与表达式。
	 */
	foreach(lc, plan_params)
	{
		PlannerParamItem *pitem = (PlannerParamItem *) lfirst(lc);
		Node	   *arg = pitem->item;

		/*
		 * Var、PlaceHolderVar、Aggref、GroupingFunc 或 ReturningExpr
		 * 已被调整为具有正确的 varlevelsup、phlevelsup、agglevelsup 或
		 * retlevelsup。
		 *
		 * 如果是 Aggref、GroupingFunc 或 ReturningExpr，其参数可能包含
		 * 尚未处理的 SubLink（参见 SS_replace_correlation_vars 的注释）。
		 * 现在进行处理。PlaceHolderVar 无需如此处理：subquery_planner
		 * 已经预处理过其所属层级的 PHV，因此其表达式已完全处理，
		 * 并且可能已包含 SubPlan。
		 */
		if (IsA(arg, Aggref) ||
			IsA(arg, GroupingFunc) ||
			IsA(arg, ReturningExpr))
			arg = SS_process_sublinks(root, arg, false);

		splan->parParam = lappend_int(splan->parParam, pitem->paramId);
		splan->args = lappend(splan->args, arg);
	}

	/*
	 * 无相关或非直接相关的 EXISTS、EXPR、ARRAY、ROWCOMPARE 或 MULTIEXPR
	 * 类型计划可用作 InitPlan。对于 EXISTS、EXPR 或 ARRAY，返回一个引用
	 * InitPlan 求值结果的 Param。对于 ROWCOMPARE，必须修改 testexpr 树，
	 * 使其包含 PARAM_EXEC Param 而非解析器发出的 PARAM_SUBLINK Param，
	 * 然后返回该树。对于 MULTIEXPR，返回一个 NULL 常量：包含该 SubLink 的
	 * resjunk 目标列表项无需返回任何有用的值，因为引用它的 Param 在其他位置。
	 */
	if (splan->parParam == NIL && subLinkType == EXISTS_SUBLINK)
	{
		Param	   *prm;

		Assert(testexpr == NULL);
		prm = generate_new_exec_param(root, BOOLOID, -1, InvalidOid);
		splan->setParam = list_make1_int(prm->paramid);
		splan->isInitPlan = true;
		result = (Node *) prm;
	}
	else if (splan->parParam == NIL && subLinkType == EXPR_SUBLINK)
	{
		TargetEntry *te = linitial(plan->targetlist);
		Param	   *prm;

		Assert(!te->resjunk);
		Assert(testexpr == NULL);
		prm = generate_new_exec_param(root,
									  exprType((Node *) te->expr),
									  exprTypmod((Node *) te->expr),
									  exprCollation((Node *) te->expr));
		splan->setParam = list_make1_int(prm->paramid);
		splan->isInitPlan = true;
		result = (Node *) prm;
	}
	else if (splan->parParam == NIL && subLinkType == ARRAY_SUBLINK)
	{
		TargetEntry *te = linitial(plan->targetlist);
		Oid			arraytype;
		Param	   *prm;

		Assert(!te->resjunk);
		Assert(testexpr == NULL);
		arraytype = get_promoted_array_type(exprType((Node *) te->expr));
		if (!OidIsValid(arraytype))
			elog(ERROR, "could not find array type for datatype %s",
				 format_type_be(exprType((Node *) te->expr)));
		prm = generate_new_exec_param(root,
									  arraytype,
									  exprTypmod((Node *) te->expr),
									  exprCollation((Node *) te->expr));
		splan->setParam = list_make1_int(prm->paramid);
		splan->isInitPlan = true;
		result = (Node *) prm;
	}
	else if (splan->parParam == NIL && subLinkType == ROWCOMPARE_SUBLINK)
	{
		/* 调整 Param */
		List	   *params;

		Assert(testexpr != NULL);
		params = generate_subquery_params(root,
										  plan->targetlist,
										  &splan->paramIds);
		result = convert_testexpr(root,
								  testexpr,
								  params);
		splan->setParam = list_copy(splan->paramIds);
		splan->isInitPlan = true;

		/*
		 * 可执行表达式会返回并成为外层计划表达式树的一部分；
		 * 它不会保留在 InitPlan 节点中。
		 */
	}
	else if (subLinkType == MULTIEXPR_SUBLINK)
	{
		/*
		 * 无论它是否是 InitPlan，都需要为每个输出列设置一个 PARAM_EXEC Param。
		 */
		List	   *params;

		Assert(testexpr == NULL);
		params = generate_subquery_params(root,
										  plan->targetlist,
										  &splan->setParam);

		/*
		 * 将替换 Param 列表保存在 root->multiexpr_params 的第 n 个元素中；
		 * setrefs.c 将使用它替换 PARAM_MULTIEXPR Param。
		 */
		while (list_length(root->multiexpr_params) < subLinkId)
			root->multiexpr_params = lappend(root->multiexpr_params, NIL);
		lc = list_nth_cell(root->multiexpr_params, subLinkId - 1);
		Assert(lfirst(lc) == NIL);
		lfirst(lc) = params;

		/* 若没有 parParam，则它可以作为 InitPlan。 */
		if (splan->parParam == NIL)
		{
			splan->isInitPlan = true;
			result = (Node *) makeNullConst(RECORDOID, -1, InvalidOid);
		}
		else
		{
			splan->isInitPlan = false;
			result = (Node *) splan;
		}
	}
	else
	{
		/*
		 * 调整 testexpr 中的 Param，除非调用方已经处理过
		 * （通过传入 Param ID 列表来表明）。
		 */
		if (testexpr && testexpr_paramids == NIL)
		{
			List	   *params;

			params = generate_subquery_params(root,
											  plan->targetlist,
											  &splan->paramIds);
			splan->testexpr = convert_testexpr(root,
											   testexpr,
											   params);
		}
		else
		{
			splan->testexpr = testexpr;
			splan->paramIds = testexpr_paramids;
		}

		/*
		 * 我们不能将 ALL_SUBLINK 或 ANY_SUBLINK 类型的子计划转换为 InitPlan，
		 * 即使它们无相关或非直接相关，因为我们需要为每个外层元组扫描子计划的输出。
		 * 但如果是无直接相关的 IN (= ANY) 测试，或许可以使用哈希表以避免比较所有元组。
		 */
		if (subLinkType == ANY_SUBLINK &&
			splan->parParam == NIL &&
			subplan_is_hashable(plan, unknownEqFalse) &&
			testexpr_is_hashable(splan->testexpr, splan->paramIds))
			splan->useHashTable = true;

		/*
		 * 否则，我们可以选择在子计划顶部添加一个 Material 节点，
		 * 以降低重复读取它的代价。这对于直接相关的子计划毫无意义，
		 * 因为反正每次都必须重新计算其结果。对于无相关/非直接相关的子计划，
		 * 除非子计划的顶层计划节点本身就会物化其输出，否则我们添加 Material。
		 * 此外，如果 enable_material 为 false，则表示用户不希望我们不必要地
		 * 物化任何内容，因此不添加。
		 */
		else if (splan->parParam == NIL && enable_material &&
				 !ExecMaterializesOutput(nodeTag(plan)))
			plan = materialize_finished_plan(plan);

		result = (Node *) splan;
		splan->isInitPlan = false;
	}

	/*
	 * 将子计划、其路径及其 PlannerInfo 添加到全局列表中。
	 */
	root->glob->subplans = lappend(root->glob->subplans, plan);
	root->glob->subpaths = lappend(root->glob->subpaths, path);
	root->glob->subroots = lappend(root->glob->subroots, subroot);
	splan->plan_id = list_length(root->glob->subplans);

	if (splan->isInitPlan)
		root->init_plans = lappend(root->init_plans, splan);

	/*
	 * 无参数子计划（非 InitPlan）应做好高效处理 REWIND 的准备。
	 * 如果它有直接参数，则无意义，因为无论如何每次扫描都会重置；
	 * 如果它是 InitPlan，则也无意义，因为没有参数变化反正不会重新运行。
	 * 哈希子计划的输入也不需要 REWIND。
	 */
	if (splan->parParam == NIL && !splan->isInitPlan && !splan->useHashTable)
		root->glob->rewindPlanIDs = bms_add_member(root->glob->rewindPlanIDs,
												   splan->plan_id);

	/* 最后，填入代价估算值以备后用 */
	cost_subplan(root, splan, plan);

	return result;
}

/*
 * generate_subquery_params：根据子查询的目标列表，构建表示 SubLink
 * 子查询输出列的 Param 列表。
 *
 * 同时返回这些 Param 的 paramid 整数列表。
 */
static List *
generate_subquery_params(PlannerInfo *root, List *tlist, List **paramIds)
{
	List	   *result;
	List	   *ids;
	ListCell   *lc;

	result = ids = NIL;
	foreach(lc, tlist)
	{
		TargetEntry *tent = (TargetEntry *) lfirst(lc);
		Param	   *param;

		if (tent->resjunk)
			continue;

		param = generate_new_exec_param(root,
										exprType((Node *) tent->expr),
										exprTypmod((Node *) tent->expr),
										exprCollation((Node *) tent->expr));
		result = lappend(result, param);
		ids = lappend_int(ids, param->paramid);
	}

	*paramIds = ids;
	return result;
}

/*
 * generate_subquery_vars：根据子查询的目标列表，构建表示 SubLink
 * 子查询输出列的 Var 列表。这些 Var 具有指定的 varno（RTE 索引）。
 */
static List *
generate_subquery_vars(PlannerInfo *root, List *tlist, Index varno)
{
	List	   *result;
	ListCell   *lc;

	result = NIL;
	foreach(lc, tlist)
	{
		TargetEntry *tent = (TargetEntry *) lfirst(lc);
		Var		   *var;

		if (tent->resjunk)
			continue;

		var = makeVarFromTargetEntry(varno, tent);
		result = lappend(result, var);
	}

	return result;
}

/*
 * convert_testexpr：将解析器给出的 testexpr 转换为实际可执行的形式。
 * 这需要将 PARAM_SUBLINK Param 替换为表示子查询结果的 Param 或 Var。
 * 要替换的节点以 generate_subquery_params 或 generate_subquery_vars
 * 返回的 List 形式传入。
 */
static Node *
convert_testexpr(PlannerInfo *root,
				 Node *testexpr,
				 List *subst_nodes)
{
	convert_testexpr_context context;

	context.root = root;
	context.subst_nodes = subst_nodes;
	return convert_testexpr_mutator(testexpr, &context);
}

static Node *
convert_testexpr_mutator(Node *node,
						 convert_testexpr_context *context)
{
	if (node == NULL)
		return NULL;
	if (IsA(node, Param))
	{
		Param	   *param = (Param *) node;

		if (param->paramkind == PARAM_SUBLINK)
		{
			if (param->paramid <= 0 ||
				param->paramid > list_length(context->subst_nodes))
				elog(ERROR, "unexpected PARAM_SUBLINK ID: %d", param->paramid);

			/*
			 * 复制列表项以避免在修改后的语法解析树中出现双向链接的子结构。
			 * 当它是 Param 时这可能没必要，但安全起见还是这样做。
			 */
			return (Node *) copyObject(list_nth(context->subst_nodes,
												param->paramid - 1));
		}
	}
	if (IsA(node, SubLink))
	{
		/*
		 * 如果遇到嵌套的 SubLink，既不需要也不应该递归进入其中：
		 * 内部可能找到的任何 PARAM_SUBLINK 都属于内层 SubLink，而非外层。
		 * 因此直接原样返回即可。
		 *
		 * 这一推理依赖于如下假设：没有任何操作会将子表达式拉入或拉出 SubLink 的
		 * testexpr 字段，至少在尚未替换 PARAM_SUBLINK 之前不会。
		 * 如果我们确实想这样做，就需要彻底重新设计解析器输出表示，
		 * 因为目前 PARAM_SUBLINK 仅在每个 SubLink 内唯一，而不在整个查询中全局唯一。
		 * 将它们替换为 Var 或 PARAM_EXEC 节点的全部意义，就是在它们逃逸出
		 * SubLink 的 testexpr 之前使其全局唯一。
		 *
		 * 注意：在 SS_process_sublinks 期间调用时不可能发生这种情况，
		 * 因为该函数会先递归处理内层 SubLink。不过在从
		 * convert_ANY_sublink_to_join 调用时可能会发生。
		 */
		return node;
	}
	return expression_tree_mutator(node, convert_testexpr_mutator, context);
}

/*
 * subplan_is_hashable：能否通过哈希实现 ANY 子计划？
 *
 * 此处不负责检查组合用的 testexpr 是否适合哈希。
 * 我们只检查子查询本身。
 */
static bool
subplan_is_hashable(Plan *plan, bool unknownEqFalse)
{
	Size		hashtablesize;

	/*
	 * 保存子查询结果的哈希表估算大小必须能放入 hash_mem。
	 * （注意：相等时也拒绝，以确保估算值为 SIZE_MAX 时无论 hash_mem
	 * 限制是多少都会禁用哈希。）
	 */
	hashtablesize = EstimateSubplanHashTableSpace(plan->plan_rows,
												  plan->plan_width,
												  unknownEqFalse);
	if (hashtablesize >= get_hash_memory_limit())
		return false;

	return true;
}

/*
 * subpath_is_hashable：能否通过哈希实现 ANY 子计划？
 *
 * 与 subplan_is_hashable 相同，但基于子计划的 Path 工作。
 */
static bool
subpath_is_hashable(Path *path, bool unknownEqFalse)
{
	Size		hashtablesize;

	/*
	 * 保存子查询结果的哈希表估算大小必须能放入 hash_mem。
	 * （注意：相等时也拒绝，以确保估算值为 SIZE_MAX 时无论 hash_mem
	 * 限制是多少都会禁用哈希。）
	 */
	hashtablesize = EstimateSubplanHashTableSpace(path->rows,
												  path->pathtarget->width,
												  unknownEqFalse);
	if (hashtablesize >= get_hash_memory_limit())
		return false;

	return true;
}

/*
 * testexpr_is_hashable：ANY SubLink 的测试表达式是否可哈希？
 *
 * 为区分哈希表达式的 LHS 与 RHS，必须传入 SubLink 子查询的
 * 输出 Param ID 列表。
 */
static bool
testexpr_is_hashable(Node *testexpr, List *param_ids)
{
	/*
	 * testexpr 必须是单个 OpExpr，或是仅包含 OpExpr 的 AND 子句，
	 * 且其中每个 OpExpr 都满足 test_opexpr_is_hashable()。
	 */
	if (testexpr && IsA(testexpr, OpExpr))
	{
		if (test_opexpr_is_hashable((OpExpr *) testexpr, param_ids))
			return true;
	}
	else if (is_andclause(testexpr))
	{
		ListCell   *l;

		foreach(l, ((BoolExpr *) testexpr)->args)
		{
			Node	   *andarg = (Node *) lfirst(l);

			if (!IsA(andarg, OpExpr))
				return false;
			if (!test_opexpr_is_hashable((OpExpr *) andarg, param_ids))
				return false;
		}
		return true;
	}

	return false;
}

static bool
test_opexpr_is_hashable(OpExpr *testexpr, List *param_ids)
{
	/*
	 * 组合操作符必须可哈希且严格（strict）。需要可哈希的原因显而易见，
	 * 因为我们要使用哈希。若不严格，在存在 NULL 时的行为会过于不可预测。
	 * 实际上我们必须做出比普通严格性更强的假设：它也不能对非 NULL 输入返回
	 * NULL（参见 nodeSubplan.c）。不过，哈希索引和哈希连接同样假设如此。
	 */
	if (!hash_ok_operator(testexpr))
		return false;

	/*
	 * 左输入和右输入必须分别属于外层查询和内层查询；因此子查询将提供的
	 * Param 不得出现在 LHS 中，而外层查询的 Var 不得出现在 RHS 中。
	 * （通常，由于解析器构建 ANY SubLink 的 testexpr 的方式，这一点必然成立...
	 * 但函数内联可能已改变了表达式结构，因此必须检查。此类情形并不常见，
	 * 不值得尝试优化，所以我们不考虑交换子句之类的处理；只需确保不会构建
	 * 无效计划即可。）
	 */
	if (list_length(testexpr->args) != 2)
		return false;
	if (contain_exec_param((Node *) linitial(testexpr->args), param_ids))
		return false;
	if (contain_var_clause((Node *) lsecond(testexpr->args)))
		return false;
	return true;
}

/*
 * 检查表达式是否可哈希且严格（strict）
 *
 * 我们本可以使用 op_hashjoinable() 和 op_strict()，但这样写可以
 * 避免一次冗余的缓存查找。
 */
static bool
hash_ok_operator(OpExpr *expr)
{
	Oid			opid = expr->opno;

	/* 若不是二元操作符则快速退出 */
	if (list_length(expr->args) != 2)
		return false;
	if (opid == ARRAY_EQ_OP ||
		opid == RECORD_EQ_OP ||
		opid == RANGE_EQ_OP ||
		opid == MULTIRANGE_EQ_OP)
	{
		/* 这些操作符是严格的，但必须检查输入类型以确保可哈希 */
		Node	   *leftarg = linitial(expr->args);

		return op_hashjoinable(opid, exprType(leftarg));
	}
	else
	{
		/* 否则必须查找操作符属性 */
		HeapTuple	tup;
		Form_pg_operator optup;

		tup = SearchSysCache1(OPEROID, ObjectIdGetDatum(opid));
		if (!HeapTupleIsValid(tup))
			elog(ERROR, "cache lookup failed for operator %u", opid);
		optup = (Form_pg_operator) GETSTRUCT(tup);
		if (!optup->oprcanhash || !func_strict(optup->oprcode))
		{
			ReleaseSysCache(tup);
			return false;
		}
		ReleaseSysCache(tup);
		return true;
	}
}


/*
 * SS_process_ctes：处理查询的 WITH 列表
 *
 * 考虑 WITH 列表中的每个 CTE，要么忽略它（如果它是未被引用的 SELECT），
 * 要么将其 "内联" 以创建常规的 FROM 中子 SELECT，要么将其转换为 InitPlan。
 *
 * 副作用是填充 root->cte_plan_ids，该列表与 root->parse->cteList
 * 平行对应，提供每个 CTE 的 InitPlan 的子计划 ID；若未创建 InitPlan，
 * 则提供占位 ID (-1)。
 */
void
SS_process_ctes(PlannerInfo *root)
{
	ListCell   *lc;

	Assert(root->cte_plan_ids == NIL);

	foreach(lc, root->parse->cteList)
	{
		CommonTableExpr *cte = (CommonTableExpr *) lfirst(lc);
		CmdType		cmdType = ((Query *) cte->ctequery)->commandType;
		Query	   *subquery;
		PlannerInfo *subroot;
		RelOptInfo *final_rel;
		Path	   *best_path;
		Plan	   *plan;
		SubPlan    *splan;
		int			paramid;

		/*
		 * 忽略实际上在任何地方都未被引用的 SELECT CTE。
		 */
		if (cte->cterefcount == 0 && cmdType == CMD_SELECT)
		{
			/* 在 cte_plan_ids 中创建占位条目 */
			root->cte_plan_ids = lappend_int(root->cte_plan_ids, -1);
			continue;
		}

		/*
		 * 考虑内联 CTE（创建 RTE_SUBQUERY RTE），而非将其实现为独立规划的 CTE。
		 *
		 * 若以下任一条件成立，则无法内联：
		 *
		 * 1. 用户明确禁止（CTEMaterializeAlways 选项）。
		 *
		 * 2. 该 CTE 是递归的。
		 *
		 * 3. 该 CTE 有副作用；这包括它不是普通 SELECT，或包含易失函数。
		 *    内联可能改变副作用，这是不可接受的。
		 *
		 * 4. 该 CTE 被多次引用，且包含对其外部某个递归 CTE 的自引用。
		 *    内联会导致多个递归自引用，而我们不支持这种情况。
		 *
		 * 否则，我们可以选择是否内联。如果只有单次引用，内联应该总是更优；
		 * 但如果 CTE 被多次引用，则不确定：内联会增加重复计算，但吸收来自
		 * 外层查询层级的约束的能力可能抵消这一点。此时我们远没有足够信息
		 * 判断事实是否如此，因此让用户表达偏好。默认行为是仅内联单次引用的
		 * CTE，但标记为 CTEMaterializeNever 的 CTE 即使被多次引用也会内联。
		 *
		 * 注意：我们将易失函数检查放在最后，因为它比其他所需测试更昂贵。
		 */
		if ((cte->ctematerialized == CTEMaterializeNever ||
			 (cte->ctematerialized == CTEMaterializeDefault &&
			  cte->cterefcount == 1)) &&
			!cte->cterecursive &&
			cmdType == CMD_SELECT &&
			!contain_dml(cte->ctequery) &&
			(cte->cterefcount <= 1 ||
			 !contain_outer_selfref(cte->ctequery)) &&
			!contain_volatile_functions(cte->ctequery))
		{
			inline_cte(root, cte);
			/* 在 cte_plan_ids 中创建占位条目 */
			root->cte_plan_ids = lappend_int(root->cte_plan_ids, -1);
			continue;
		}

		/*
		 * 复制源 Query 节点。可能没必要，但还是与 make_subplan 保持类似。
		 */
		subquery = (Query *) copyObject(cte->ctequery);

		/* 当前查询层级中不应正在使用 plan_params */
		Assert(root->plan_params == NIL);

		/*
		 * 为 CTE 查询生成 Path。始终按完整取回进行规划——我们没有足够信息
		 * 作出其他预测。
		 */
		subroot = subquery_planner(root->glob, subquery,
								   choose_plan_name(root->glob, cte->ctename, false),
								   root, NULL, cte->cterecursive, 0.0, NULL);

		/*
		 * 由于当前查询层级尚未包含任何 RTE，CTE 不可能已请求本层级的参数。
		 */
		if (root->plan_params)
			elog(ERROR, "unexpected outer reference in CTE query");

		/*
		 * 选择最佳 Path 并将其转换为 Plan。至少就目前而言，似乎没有理由推迟这一步。
		 */
		final_rel = fetch_upper_rel(subroot, UPPERREL_FINAL, NULL);
		best_path = final_rel->cheapest_total_path;

		plan = create_plan(subroot, best_path);

		/*
		 * 为其创建一个 SubPlan 节点。这与 build_subplan 略有不同，无法共享代码。
		 *
		 * 注意：plan_id 和代价字段将在下文设置。
		 */
		splan = makeNode(SubPlan);
		splan->subLinkType = CTE_SUBLINK;
		splan->plan_name = subroot->plan_name;
		splan->testexpr = NULL;
		splan->paramIds = NIL;
		get_first_col_type(plan, &splan->firstColType, &splan->firstColTypmod,
						   &splan->firstColCollation);
		splan->useHashTable = false;
		splan->unknownEqFalse = false;

		/*
		 * 不考虑并行执行 CTE 扫描（参见 set_rel_consider_parallel）。
		 */
		splan->parallel_safe = false;
		splan->setParam = NIL;
		splan->parParam = NIL;
		splan->args = NIL;

		/*
		 * 该节点不能有任何输入（因为它是 InitPlan），因此 parParam 和 args
		 * 列表保持为空。（它可能包含对较早 CTE 输出参数 ID 的引用，但 CTE
		 * 输出不通过 args 列表传播。）
		 */

		/*
		 * 分配一个参数 ID 以表示该 CTE 的输出。此参数槽绝不会发生普通的
		 * "求值"，但我们会用该参数 ID 进行 setParam/chgParam 信号传递，
		 * 就好像该 CTE 计划返回简单的标量输出一样。（此外，执行器会借用
		 * 此参数 ID 对应的 ParamExecData 槽，在可能扫描此 CTE 的多个
		 * CteScan 节点之间进行通信。）
		 */
		paramid = assign_special_exec_param(root);
		splan->setParam = list_make1_int(paramid);

		/*
		 * 将子计划、其路径及其 PlannerInfo 添加到全局列表中。
		 */
		root->glob->subplans = lappend(root->glob->subplans, plan);
		root->glob->subpaths = lappend(root->glob->subpaths, best_path);
		root->glob->subroots = lappend(root->glob->subroots, subroot);
		splan->plan_id = list_length(root->glob->subplans);

		root->init_plans = lappend(root->init_plans, splan);

		root->cte_plan_ids = lappend_int(root->cte_plan_ids, splan->plan_id);

		/* 最后，填入代价估算值以备后用 */
		cost_subplan(root, splan, plan);
	}
}

/*
 * contain_dml：是否存在不是普通 SELECT 的子查询？
 *
 * 我们拒绝 SELECT FOR UPDATE/SHARE 以及 INSERT 等语句。
 */
static bool
contain_dml(Node *node)
{
	return contain_dml_walker(node, NULL);
}

static bool
contain_dml_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Query))
	{
		Query	   *query = (Query *) node;

		if (query->commandType != CMD_SELECT ||
			query->rowMarks != NIL)
			return true;

		return query_tree_walker(query, contain_dml_walker, context, 0);
	}
	return expression_tree_walker(node, contain_dml_walker, context);
}

/*
 * contain_outer_selfref：是否存在外部递归自引用？
 */
static bool
contain_outer_selfref(Node *node)
{
	Index		depth = 0;

	/*
	 * 应当从 Query 开始，以便在检查其直接内容时 depth 为 1。
	 */
	Assert(IsA(node, Query));

	return contain_outer_selfref_walker(node, &depth);
}

static bool
contain_outer_selfref_walker(Node *node, Index *depth)
{
	if (node == NULL)
		return false;
	if (IsA(node, RangeTblEntry))
	{
		RangeTblEntry *rte = (RangeTblEntry *) node;

		/*
		 * 检查是否存在对位于本次搜索起始 Query 之上的 CTE 的自引用。
		 */
		if (rte->rtekind == RTE_CTE &&
			rte->self_reference &&
			rte->ctelevelsup >= *depth)
			return true;
		return false;			/* 允许 range_table_walker 继续遍历 */
	}
	if (IsA(node, Query))
	{
		/* 递归进入子查询，正确跟踪嵌套深度 */
		Query	   *query = (Query *) node;
		bool		result;

		(*depth)++;

		result = query_tree_walker(query, contain_outer_selfref_walker,
								   depth, QTW_EXAMINE_RTES_BEFORE);

		(*depth)--;

		return result;
	}
	return expression_tree_walker(node, contain_outer_selfref_walker, depth);
}

/*
 * inline_cte：将对给定 CTE 的 RTE_CTE 引用转换为 RTE_SUBQUERY
 */
static void
inline_cte(PlannerInfo *root, CommonTableExpr *cte)
{
	struct inline_cte_walker_context context;

	context.ctename = cte->ctename;
	/* 从 levelsup = -1 开始，因为会立即对其加 1 */
	context.levelsup = -1;
	context.ctequery = castNode(Query, cte->ctequery);

	(void) inline_cte_walker((Node *) root->parse, &context);
}

static bool
inline_cte_walker(Node *node, inline_cte_walker_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Query))
	{
		Query	   *query = (Query *) node;

		context->levelsup++;

		/*
		 * 在访问查询的 RTE 节点内容之后再访问 RTE 节点本身；否则
		 * query_tree_walker 会深入到新内联的 CTE 查询中，这不是我们想要的。
		 */
		(void) query_tree_walker(query, inline_cte_walker, context,
								 QTW_EXAMINE_RTES_AFTER);

		context->levelsup--;

		return false;
	}
	else if (IsA(node, RangeTblEntry))
	{
		RangeTblEntry *rte = (RangeTblEntry *) node;

		if (rte->rtekind == RTE_CTE &&
			strcmp(rte->ctename, context->ctename) == 0 &&
			rte->ctelevelsup == context->levelsup)
		{
			/*
			 * 找到要替换的引用。生成 CTE 查询的副本，并对外部引用（例如对其他
			 * CTE 的引用）执行适当的层级调整。
			 */
			Query	   *newquery = copyObject(context->ctequery);

			if (context->levelsup > 0)
				IncrementVarSublevelsUp((Node *) newquery, context->levelsup, 1);

			/*
			 * 将 RTE_CTE RTE 转换为 RTE_SUBQUERY。
			 *
			 * 历史上，FOR UPDATE 子句一直被视作延伸至视图和子查询中，
			 * 但不延伸至 CTE 中。我们通过不尝试将 rowmark 推入新子查询来保留
			 * 这一区别。
			 */
			rte->rtekind = RTE_SUBQUERY;
			rte->subquery = newquery;
			rte->security_barrier = false;

			/* 清零 CTE 专用字段 */
			rte->ctename = NULL;
			rte->ctelevelsup = 0;
			rte->self_reference = false;
			rte->coltypes = NIL;
			rte->coltypmods = NIL;
			rte->colcollations = NIL;
		}

		return false;
	}

	return expression_tree_walker(node, inline_cte_walker, context);
}

/*
 * 尝试将 VALUES 子查询上的 "testexpr" 转换为 ScalarArrayOpExpr。
 * 目前仅在结果是常量数组时支持该转换。否则，非哈希 SAOP 的求值
 * 可能比与 VALUES 执行对应的哈希连接更慢。
 *
 * 返回转换后的 ScalarArrayOpExpr，若不允许转换则返回 NULL。
 */
ScalarArrayOpExpr *
convert_VALUES_to_ANY(PlannerInfo *root, Node *testexpr, Query *values)
{
	RangeTblEntry *rte;
	Node	   *leftop;
	Node	   *rightop;
	Oid			opno;
	ListCell   *lc;
	Oid			inputcollid;
	List	   *exprs = NIL;

	/*
	 * 检查是否为单列子查询上的二元操作符，且不包含连接以及
	 * LIMIT/OFFSET/ORDER BY 子句。
	 */
	if (!IsA(testexpr, OpExpr) ||
		list_length(((OpExpr *) testexpr)->args) != 2 ||
		list_length(values->targetList) > 1 ||
		values->limitCount != NULL ||
		values->limitOffset != NULL ||
		values->sortClause != NIL ||
		list_length(values->rtable) != 1)
		return NULL;

	rte = linitial_node(RangeTblEntry, values->rtable);
	leftop = linitial(((OpExpr *) testexpr)->args);
	rightop = lsecond(((OpExpr *) testexpr)->args);
	opno = ((OpExpr *) testexpr)->opno;
	inputcollid = ((OpExpr *) testexpr)->inputcollid;

	/*
	 * 此外，检查唯一的 RTE 对应于 VALUES；值列表至少包含两项，
	 * 且不含易失函数。
	 */
	if (rte->rtekind != RTE_VALUES ||
		list_length(rte->values_lists) < 2 ||
		contain_volatile_functions((Node *) rte->values_lists))
		return NULL;

	foreach(lc, rte->values_lists)
	{
		List	   *elem = lfirst(lc);
		Node	   *value = linitial(elem);

		/*
		 * 准备在替换给定值后对操作符右侧进行求值。
		 */
		value = convert_testexpr(root, rightop, list_make1(value));

		/*
		 * 尝试计算常量表达式。结果可能得到一个 Const。
		 */
		value = eval_const_expressions(root, value);

		/*
		 * 由于我们仅支持常量输出数组，所有项也必须都是常量。
		 */
		if (!IsA(value, Const))
			return NULL;

		exprs = lappend(exprs, value);
	}

	/* 最后，在 "exprs" 列表顶层构建 ScalarArrayOpExpr。 */
	return make_SAOP_expr(opno, leftop, exprType(rightop),
						  linitial_oid(rte->colcollations), inputcollid,
						  exprs, false);
}

/*
 * convert_ANY_sublink_to_join：尝试将 ANY SubLink 转换为连接
 *
 * 调用方已在查询的某个过滤条件子句顶层发现了一个 ANY SubLink，
 * 但尚未进一步检查该 SubLink 的属性。判断以连接方式处理此 SubLink
 * 是否合适。若合适，构造并返回一个 JoinExpr。若无法转换为连接，
 * 则返回 NULL。
 *
 * 如果 under_not 为 true，则调用方实际发现的是 NOT (ANY SubLink)，
 * 因此必须尝试构建反连接（ANTI）而非半连接（SEMI）。
 *
 * available_rels 是可在子链接表达式中安全引用的查询关系集合。
 * （当子链接出现在外连接的 ON qual 中时，必须限制该集合以避免改变语义。）
 * 如果转换后的 qual 会引用这些父查询 relid 之外的任何关系，
 * 转换必须失败。
 *
 * 成功时，返回的 JoinExpr 具有 larg = NULL，rarg 为表示被上拉子查询的
 * 连接树项。调用方必须将 larg 设置为表示新连接左侧的关系，
 * 并将 JoinExpr 插入上层查询连接树中的适当位置（通常是左侧关系原本所在处）。
 * 注意，传入的 SubLink 也必须从其在查询过滤条件中的原位置移除，
 * 因为返回的 JoinExpr 的 qual 取代了它。（概念上，我们用常量 TRUE 替换
 * SubLink，然后从过滤条件中消除该冗余常量。）
 *
 * 成功时，调用方还负责对返回的 JoinExpr 的 rarg 和 qual 递归应用
 * pull_up_sublinks 处理。（失败时无需任何操作，因为在递归规划该子查询时
 * 会应用 pull_up_sublinks。）
 *
 * 成功转换的副作用包括将 SubLink 的子查询添加到查询的范围表中，
 * 以便在 JoinExpr 的 rarg 中引用它。
 */
JoinExpr *
convert_ANY_sublink_to_join(PlannerInfo *root, SubLink *sublink,
							bool under_not, Relids available_rels)
{
	JoinExpr   *result;
	Query	   *parse = root->parse;
	Query	   *subselect = (Query *) sublink->subselect;
	Relids		upper_varnos;
	int			rtindex;
	ParseNamespaceItem *nsitem;
	RangeTblEntry *rte;
	RangeTblRef *rtr;
	List	   *subquery_vars;
	Node	   *quals;
	ParseState *pstate;
	Relids		sub_ref_outer_relids;
	bool		use_lateral;

	Assert(sublink->subLinkType == ANY_SUBLINK);

	/*
	 * 按 SQL 规范，NOT IN 通常不等价于反连接，因此默认情况下当 under_not
	 * 为 true 时必须失败。不过，如果能够证明外层查询的表达式和子查询的输出列
	 * 都不可能为 NULL，并且操作符本身也不会对非 NULL 输入返回 NULL，
	 * 那么逻辑完全相同，可以安全地将 NOT IN 转换为反连接。
	 */
	if (under_not &&
		(!sublink_testexpr_is_not_nullable(root, sublink) ||
		 !query_outputs_are_not_nullable(subselect)))
		return NULL;

	/*
	 * 如果子查询包含任何父查询的 Var，我们将其视作 LATERAL。
	 * （更高层级的 Var 在此无关紧要。）
	 */
	sub_ref_outer_relids = pull_varnos_of_level(NULL, (Node *) subselect, 1);
	use_lateral = !bms_is_empty(sub_ref_outer_relids);

	/*
	 * 如果子查询包含不在 available_rels 中的关系的父层级 Var，
	 * 则无法转换。
	 */
	if (!bms_is_subset(sub_ref_outer_relids, available_rels))
		return NULL;

	/*
	 * 测试表达式必须包含父查询的一些 Var，否则它不会成为连接。
	 * （注意，它不会有引用子查询的 Var，而是 Param。）
	 */
	upper_varnos = pull_varnos(root, sublink->testexpr);
	if (bms_is_empty(upper_varnos))
		return NULL;

	/*
	 * 不过，它不能引用 available_rels 之外的任何内容。
	 */
	if (!bms_is_subset(upper_varnos, available_rels))
		return NULL;

	/*
	 * 组合操作符和左侧表达式不得是易失性的。
	 */
	if (contain_volatile_functions(sublink->testexpr))
		return NULL;

	/* 为 addRangeTableEntryForSubquery 创建一个临时 ParseState */
	pstate = make_parsestate(NULL);

	/*
	 * 好的，将子查询上拉至上层范围表。
	 *
	 * 此处依赖这样一个假设：外层查询没有对内层查询的引用
	 * （除下文构建的 Var 之外，这必然成立）。因此这比 pull_up_subqueries
	 * 要经历的过程简单得多。
	 */
	nsitem = addRangeTableEntryForSubquery(pstate,
										   subselect,
										   NULL,
										   use_lateral,
										   false);
	rte = nsitem->p_rte;
	parse->rtable = lappend(parse->rtable, rte);
	rtindex = list_length(parse->rtable);

	/*
	 * 为被上拉的子查询构造一个 RangeTblRef。
	 */
	rtr = makeNode(RangeTblRef);
	rtr->rtindex = rtindex;

	/*
	 * 构建表示子查询输出的 Var 列表。
	 */
	subquery_vars = generate_subquery_vars(root,
										   subselect->targetList,
										   rtindex);

	/*
	 * 构建新连接的 qual 表达式，将这些 Var 替换为原来的 Param。
	 */
	quals = convert_testexpr(root, sublink->testexpr, subquery_vars);

	/*
	 * 最后，构建 JoinExpr 节点。
	 */
	result = makeNode(JoinExpr);
	result->jointype = under_not ? JOIN_ANTI : JOIN_SEMI;
	result->isNatural = false;
	result->larg = NULL;		/* 调用方必须填入此字段 */
	result->rarg = (Node *) rtr;
	result->usingClause = NIL;
	result->join_using_alias = NULL;
	result->quals = quals;
	result->alias = NULL;
	result->rtindex = 0;		/* 不需要为它创建 RTE */

	return result;
}

/*
 * sublink_testexpr_is_not_nullable：验证 ANY_SUBLINK 的 testexpr
 * 在内侧也非空的前提下保证返回非 NULL 结果。
 *
 * 为确保表达式绝不返回 NULL，我们既要求外层表达式可证明非空，
 * 也要求操作符本身安全。通过检查是否属于标准索引操作符族
 * （B-树或哈希）来验证操作符安全性；这作为标准布尔行为的代理，
 * 确保操作符不会对非 NULL 输入产生 NULL 结果。
 *
 * 我们处理 ANY SubLink 的三种标准解析器表示：单列比较使用单个 OpExpr；
 * 多列等值或不等值检查使用包含 OpExpr 列表的 BoolExpr（等值变为 AND，
 * 不等值变为 OR）；多列排序比较使用 RowCompareExpr。在所有情形下，
 * 都会验证操作符和外层表达式。
 *
 * 此检查可以不详尽。我们可以倾向保守：若不确定，返回 FALSE 也是可以的。
 */
static bool
sublink_testexpr_is_not_nullable(PlannerInfo *root, SubLink *sublink)
{
	Node	   *testexpr = sublink->testexpr;
	List	   *outer_exprs = NIL;

	/* 如果 SubLink 不符合预期格式，则直接放弃 */
	if (sublink->subLinkType != ANY_SUBLINK || testexpr == NULL)
		return false;

	if (IsA(testexpr, OpExpr))
	{
		/* 单列比较 */
		OpExpr	   *opexpr = (OpExpr *) testexpr;

		/* 标准 ANY 结构应为 op(outer_var, param) */
		if (list_length(opexpr->args) != 2)
			return false;

		/*
		 * 我们依赖操作符属于 B-树或哈希操作符族，来保证该操作符表现为
		 * 合理的布尔比较，并且不会对有效的非 NULL 输入返回 NULL。
		 */
		if (!op_is_safe_index_member(opexpr->opno))
			return false;

		outer_exprs = lappend(outer_exprs, linitial(opexpr->args));
	}
	else if (is_andclause(testexpr) || is_orclause(testexpr))
	{
		/* 多列等值或不等值检查 */
		BoolExpr   *bexpr = (BoolExpr *) testexpr;

		foreach_ptr(OpExpr, opexpr, bexpr->args)
		{
			if (!IsA(opexpr, OpExpr))
				return false;

			/* 标准 ANY 结构应为 op(outer_var, param) */
			if (list_length(opexpr->args) != 2)
				return false;

			/* 验证操作符安全性；参见上文注释 */
			if (!op_is_safe_index_member(opexpr->opno))
				return false;

			outer_exprs = lappend(outer_exprs, linitial(opexpr->args));
		}
	}
	else if (IsA(testexpr, RowCompareExpr))
	{
		/* 多列排序比较 */
		RowCompareExpr *rcexpr = (RowCompareExpr *) testexpr;

		foreach_oid(opno, rcexpr->opnos)
		{
			/* 验证操作符安全性；参见上文注释 */
			if (!op_is_safe_index_member(opno))
				return false;
		}

		outer_exprs = list_concat(outer_exprs, rcexpr->largs);
	}
	else
	{
		/* 若是其他节点类型则直接放弃 */
		return false;
	}

	/*
	 * 由于查询尚未经过表达式预处理，必须对外层表达式应用
	 * flatten_join_alias_vars，以免被连接别名误导。
	 *
	 * 不过无需应用 flatten_group_exprs，因为分组 Var 不可能出现在
	 * 连接树 qual 中。
	 */
	outer_exprs = (List *)
		flatten_join_alias_vars(root, root->parse, (Node *) outer_exprs);

	/* 检查每个外层表达式是否非空 */
	foreach_ptr(Expr, expr, outer_exprs)
	{
		/*
		 * 我们已为外层查询收集了关系级的非空约束，因此可以查询全局哈希表
		 * 获取可空性信息。
		 */
		if (!expr_is_nonnullable(root, expr, NOTNULL_SOURCE_HASHTABLE))
			return false;

		/*
		 * 注意：也可以通过检查该 NOT IN 子句求值所在连接树节点或其下方的
		 * 过滤条件子句来进一步证明非空性，但目前看来不值得增加这份复杂度。
		 */
	}

	return true;
}

/*
 * convert_EXISTS_sublink_to_join：尝试将 EXISTS SubLink 转换为连接
 *
 * 此函数的 API 与 convert_ANY_sublink_to_join 相同。
 */
JoinExpr *
convert_EXISTS_sublink_to_join(PlannerInfo *root, SubLink *sublink,
							   bool under_not, Relids available_rels)
{
	JoinExpr   *result;
	Query	   *parse = root->parse;
	Query	   *subselect = (Query *) sublink->subselect;
	Node	   *whereClause;
	PlannerInfo subroot;
	int			rtoffset;
	int			varno;
	Relids		clause_varnos;
	Relids		upper_varnos;

	Assert(sublink->subLinkType == EXISTS_SUBLINK);

	/*
	 * 如果包含 WITH，则无法扁平化。（我们本可以安排将 WITH 上拉到
	 * 父查询的 cteList 中，但那有改变语义的风险，因为 WITH 应当在每次
	 * 关联查询调用时执行一次。）注意 convert_ANY_sublink_to_join
	 * 无需拒绝此情形，因为它只是生成一个不必扁平化进父查询的子查询 RTE。
	 */
	if (subselect->cteList)
		return NULL;

	/*
	 * 复制子查询以便安全地修改它（参见 make_subplan 中的注释）。
	 */
	subselect = copyObject(subselect);

	/*
	 * 根据已知它用于 EXISTS() 这一事实，看看能否简化该子查询。
	 * 如果无法去掉其目标列表，则必须失败，因为上拉操作之后将无处
	 * 计算该目标列表。
	 */
	if (!simplify_EXISTS_query(root, subselect))
		return NULL;

	/*
	 * 分离出 WHERE 子句。（理论上我们也可以移除顶层的普通 JOIN/ON 子句，
	 * 但大概不值得费这个力气。）
	 */
	whereClause = subselect->jointree->quals;
	subselect->jointree->quals = NULL;

	/*
	 * 子查询的其余部分不得引用父查询的任何 Var。
	 * （不过更高层级的 Var 应该没问题。）
	 */
	if (contain_vars_of_level((Node *) subselect, 1))
		return NULL;

	/*
	 * 另一方面，WHERE 子句必须包含父查询的一些 Var，否则它不会成为连接。
	 */
	if (!contain_vars_of_level(whereClause, 1))
		return NULL;

	/*
	 * 如果 WHERE 子句是易失性的，我们也不冒风险去优化。
	 */
	if (contain_volatile_functions(whereClause))
		return NULL;

	/*
	 * 扫描范围表以查找关系 RTE 并检索每个关系所需的目录信息。
	 * 利用这些信息，清除无子表关系的 inh 标志，收集带有列级非空约束关系的
	 * 非空属性编号，并为包含虚拟生成列的关系展开虚拟生成列。
	 *
	 * 注意：此处构造了一个完全临时的 PlannerInfo 供使用。这是可行的，
	 * 因为在此情形下只会使用其中的 "glob" 和 "parse" 链接。
	 *
	 * 注意：此处临时重新赋值 WHERE 子句，以便展开其中任何虚拟生成列引用。
	 * 之后应当再次将其分离出来。
	 */
	MemSet(&subroot, 0, sizeof(subroot));
	subroot.type = T_PlannerInfo;
	subroot.glob = root->glob;
	subroot.parse = subselect;
	subselect->jointree->quals = whereClause;
	subselect = preprocess_relation_rtes(&subroot);

	/*
	 * 现在再次分离出 WHERE 子句。
	 */
	whereClause = subselect->jointree->quals;
	subselect->jointree->quals = NULL;

	/*
	 * 子查询必须具有非空连接树，我们可以将其构造成非空的。
	 */
	replace_empty_jointree(subselect);

	/*
	 * 准备将子查询上拉至顶层范围表。
	 *
	 * 此处依赖这样一个假设：外层查询没有对内层查询的引用（这必然成立）。
	 * 因此这比 pull_up_subqueries 要经历的过程简单得多。
	 *
	 * 事实上，它甚至比 convert_ANY_sublink_to_join 要做的还简单。
	 * simplify_EXISTS_query 的处理已确保子查询中除了 rtable 和 jointree
	 * 之外没有任何需要关心的东西，甚至 jointree 的 FromExpr 也不再有 qual。
	 * 因此可以直接将 rtable 追加到我们自己的 rtable 中，并在连接树中使用
	 * 该 FromExpr。但首先，需要调整子查询中所有第 0 层的 varno，以适配
	 * 范围表的合并。
	 */
	rtoffset = list_length(parse->rtable);
	OffsetVarNodes((Node *) subselect, rtoffset, 0);
	OffsetVarNodes(whereClause, rtoffset, 0);

	/*
	 * 子查询中的上层 Var 现在距离其父层级近了一层；特别是，
	 * 原本为第 1 层的任何 Var 现在变为第 0 层。
	 */
	IncrementVarSublevelsUp((Node *) subselect, -1, 1);
	IncrementVarSublevelsUp(whereClause, -1, 1);

	/*
	 * 既然 WHERE 子句已调整为匹配父查询环境，就可以轻松识别它使用的
	 * 所有第 0 层关系。<= rtoffset 的属于上层查询；> rtoffset 的不属于。
	 */
	clause_varnos = pull_varnos(root, whereClause);
	upper_varnos = NULL;
	varno = -1;
	while ((varno = bms_next_member(clause_varnos, varno)) >= 0)
	{
		if (varno <= rtoffset)
			upper_varnos = bms_add_member(upper_varnos, varno);
	}
	bms_free(clause_varnos);
	Assert(!bms_is_empty(upper_varnos));

	/*
	 * 既然已获得上层 varno 集合，就可以执行最后一项检查：
	 * 仅允许引用 available_rels。
	 */
	if (!bms_is_subset(upper_varnos, available_rels))
		return NULL;

	/*
	 * 现在可将修改后的子查询 rtable 附加到父查询。这也会将子查询的
	 * RTEPermissionInfo 添加到上层查询中。
	 */
	CombineRangeTables(&parse->rtable, &parse->rteperminfos,
					   subselect->rtable, subselect->rteperminfos);

	/*
	 * 最后，构建 JoinExpr 节点。
	 */
	result = makeNode(JoinExpr);
	result->jointype = under_not ? JOIN_ANTI : JOIN_SEMI;
	result->isNatural = false;
	result->larg = NULL;		/* 调用方必须填入此字段 */
	/* 如果 FromExpr 节点无用，则将其扁平化 */
	if (list_length(subselect->jointree->fromlist) == 1)
		result->rarg = (Node *) linitial(subselect->jointree->fromlist);
	else
		result->rarg = (Node *) subselect->jointree;
	result->usingClause = NIL;
	result->join_using_alias = NULL;
	result->quals = whereClause;
	result->alias = NULL;
	result->rtindex = 0;		/* 不需要为它创建 RTE */

	return result;
}

/*
 * simplify_EXISTS_query：移除 EXISTS 子查询中任何无用的内容
 *
 * 对于 EXISTS 查询，唯一重要的是它返回零行还是多于零行。因此，
 * 可以移除某些不影响这一结果的 SQL 特性。在典型用法中真正可能
 * 起作用的唯一部分是简化目标列表：人们习惯写 "SELECT * FROM"，
 * 尽管根本不需要计算任何列。
 *
 * 注意：去掉目标列表可能会带来可观察到的行为变化，即求值 tlist 时
 * 可能发生的错误不会再发生，易失函数的其他副作用也不会再发生。
 * 实际上这似乎不太可能困扰任何人。注意，即使此处移除了引用，
 * 任何列权限仍会被检查。
 *
 * SQL 标准规定紧接在 EXISTS 内的 SELECT * 展开为任意字面量而非全部列。
 * 这大概是同样的想法，但我们的优化走得更远：它会丢弃整个目标列表，
 * 而不限于写成 * 的情况。
 *
 * 如果成功丢弃了目标列表，返回 true；否则返回 false。
 */
static bool
simplify_EXISTS_query(PlannerInfo *root, Query *query)
{
	/*
	 * 如果查询使用集合操作、聚合、分组集、SRF、数据修改 CTE、HAVING、
	 * OFFSET 或 FOR UPDATE/SHARE，则根本不尝试简化；这些在常规用法中
	 * 不太可能出现，而且其可能产生的影响很复杂。（注意：本可以忽略
	 * "OFFSET 0" 子句，但传统上它被用作优化屏障，因此不予忽略。）
	 */
	if (query->commandType != CMD_SELECT ||
		query->setOperations ||
		query->hasAggs ||
		query->groupingSets ||
		query->hasWindowFuncs ||
		query->hasTargetSRFs ||
		query->hasModifyingCTE ||
		query->havingQual ||
		query->limitOffset ||
		query->rowMarks)
		return false;

	/*
	 * 带正数常量（或 NULL）值的 LIMIT 不影响 EXISTS 的语义，因此忽略
	 * 此类子句。这样做很值得，因为习惯其他某些 DBMS 的用户可能习惯写
	 * EXISTS(SELECT ... LIMIT 1) 作为优化。不过，如果 LIMIT 的参数是
	 * 其他任何东西，则无法简化。
	 */
	if (query->limitCount)
	{
		/*
		 * LIMIT 子句尚未经过 eval_const_expressions，因此必须在此处应用。
		 * 这看起来可能有点浪费开销，因为唯一合理值得担心的情形是
		 * "LIMIT 1"... 但我们实际看到的将是 "LIMIT int8(1::int4)"，
		 * 因此必须折叠常量，否则无法识别它。
		 */
		Node	   *node = eval_const_expressions(root, query->limitCount);
		Const	   *limit;

		/* 既然简化了子句，不妨顺便更新查询。 */
		query->limitCount = node;

		if (!IsA(node, Const))
			return false;

		limit = (Const *) node;
		Assert(limit->consttype == INT8OID);
		if (!limit->constisnull && DatumGetInt64(limit->constvalue) <= 0)
			return false;

		/* 无论目标列表是否安全，都可以丢弃该 LIMIT。 */
		query->limitCount = NULL;
	}

	/*
	 * 否则，可以丢弃目标列表以及任何 GROUP、WINDOW、DISTINCT 和 ORDER BY
	 * 子句；这些子句都不会把非零行结果变为零行，反之亦然。
	 * （此外，由于语法解析树对这些子句的表示依赖目标列表，丢弃目标列表后
	 * 也最好将它们一并丢弃。）
	 */
	query->targetList = NIL;
	query->groupClause = NIL;
	query->windowClause = NIL;
	query->distinctClause = NIL;
	query->sortClause = NIL;
	query->hasDistinctOn = false;

	/*
	 * 既然已丢弃 GROUP BY 子句，最好移除 RTE_GROUP RTE 并清除 hasGroupRTE
	 * 标志。为了在不改变 rtable 中后续任何 RTE 索引的前提下安全移除
	 * RTE_GROUP RTE，我们将该 RTE 就地转换为 RTE_RESULT 类型，并清零
	 * RTE_GROUP 专用字段。
	 */
	if (query->hasGroupRTE)
	{
		foreach_node(RangeTblEntry, rte, query->rtable)
		{
			if (rte->rtekind == RTE_GROUP)
			{
				rte->rtekind = RTE_RESULT;
				rte->groupexprs = NIL;

				/* 一个查询应当只有一个 RTE_GROUP，因此可以停止。 */
				break;
			}
		}

		query->hasGroupRTE = false;
	}

	return true;
}

/*
 * convert_EXISTS_to_ANY：尝试将 EXISTS 转换为可哈希的 ANY SubLink
 *
 * 预期该子查询是一份可随意修改的新副本，且已成功通过
 * simplify_EXISTS_query。
 *
 * 成功时，返回修改后的子查询，并在 *testexpr 中存储合适的上层测试
 * 表达式，同时在 *paramIds 中存储子查询输出 Param 的列表。
 * （该测试表达式已 Param 化，因此无需经过 convert_testexpr，
 * 这正是我们必须专门处理 Param ID 的原因。）
 *
 * 失败时返回 NULL。
 */
static Query *
convert_EXISTS_to_ANY(PlannerInfo *root, Query *subselect,
					  Node **testexpr, List **paramIds)
{
	Node	   *whereClause;
	PlannerInfo subroot;
	List	   *leftargs,
			   *rightargs,
			   *opids,
			   *opcollations,
			   *newWhere,
			   *tlist,
			   *testlist,
			   *paramids;
	ListCell   *lc,
			   *rc,
			   *oc,
			   *cc;
	AttrNumber	resno;

	/*
	 * 查询不得需要目标列表，因为必须插入新的目标列表。调用方应已处理
	 * 该情形。
	 */
	Assert(subselect->targetList == NIL);

	/*
	 * 分离出 WHERE 子句。（理论上我们也可以移除顶层的普通 JOIN/ON 子句，
	 * 但大概不值得费这个力气。）
	 */
	whereClause = subselect->jointree->quals;
	subselect->jointree->quals = NULL;

	/*
	 * 子查询的其余部分不得引用父查询的任何 Var。（不过更高层级的 Var
	 * 应该没问题。）
	 *
	 * 注意：无需单独检查 Aggref，因为我们知道该子查询尚未优化；
	 * 因此任何上层 Aggref 都必然包含上层 Var 引用。但下文情况并非如此...
	 */
	if (contain_vars_of_level((Node *) subselect, 1))
		return NULL;

	/*
	 * 如果 WHERE 子句是易失性的，我们也不冒风险去优化。
	 */
	if (contain_volatile_functions(whereClause))
		return NULL;

	/*
	 * 通过常量简化等操作清理 WHERE 子句。除了简化我们即将执行的处理外，
	 * 这对于能够将 WHERE 子句的各部分上拉到父查询也很重要。
	 * 由于我们是在父查询 preprocess_expression() 执行中途被调用的，
	 * 如果不在此处执行 preprocess_expression() 的早期步骤，它们就不会
	 * 应用到被上拉的内容上。对于放回子查询的那部分 WHERE 子句，
	 * 这项工作部分重复，但应当无害。
	 *
	 * 注意：我们不运行 flatten_join_alias_vars。这没问题，因为任何父级别名
	 * 都已被扁平化，而且我们不会将任何子级 Var（任何形式的）上拉到父级。
	 *
	 * 注意：此处构造了一个完全临时的 PlannerInfo 传给 eval_const_expressions。
	 * 这没问题，因为 eval_const_expressions 只使用 "glob" 和 "parse" 链接。
	 */
	MemSet(&subroot, 0, sizeof(subroot));
	subroot.type = T_PlannerInfo;
	subroot.glob = root->glob;
	subroot.parse = subselect;
	whereClause = eval_const_expressions(&subroot, whereClause);
	whereClause = (Node *) canonicalize_qual((Expr *) whereClause, false);
	whereClause = (Node *) make_ands_implicit((Expr *) whereClause);

	/*
	 * 现在我们有了一个扁平化的隐式 AND 子句列表，尝试将其拆分为
	 * "outervar = innervar" 哈希子句。任何无法拆分的内容直接放回
	 * newWhere 列表。注意，目前尚未费力确保每一侧只包含外层或只包含内层；
	 * 如果顺利走到最后，会再检查这一点。
	 */
	leftargs = rightargs = opids = opcollations = newWhere = NIL;
	foreach(lc, (List *) whereClause)
	{
		OpExpr	   *expr = (OpExpr *) lfirst(lc);

		if (IsA(expr, OpExpr) &&
			hash_ok_operator(expr))
		{
			Node	   *leftarg = (Node *) linitial(expr->args);
			Node	   *rightarg = (Node *) lsecond(expr->args);

			if (contain_vars_of_level(leftarg, 1))
			{
				leftargs = lappend(leftargs, leftarg);
				rightargs = lappend(rightargs, rightarg);
				opids = lappend_oid(opids, expr->opno);
				opcollations = lappend_oid(opcollations, expr->inputcollid);
				continue;
			}
			if (contain_vars_of_level(rightarg, 1))
			{
				/*
				 * 必须交换该子句以将外层 Var 放在左侧，因为 nodeSubplan.c 中的哈希代码
				 * 期望如此。这大概永远不应失败，因为可哈希操作符应当有交换操作符，
				 * 但防御性起见还是检查一下。
				 */
				expr->opno = get_commutator(expr->opno);
				if (OidIsValid(expr->opno) && hash_ok_operator(expr))
				{
					leftargs = lappend(leftargs, rightarg);
					rightargs = lappend(rightargs, leftarg);
					opids = lappend_oid(opids, expr->opno);
					opcollations = lappend_oid(opcollations, expr->inputcollid);
					continue;
				}
				/* 若无交换操作符，则无法优化此 WHERE 子句 */
				return NULL;
			}
		}
		/* 无法将其作为哈希子句处理 */
		newWhere = lappend(newWhere, expr);
	}

	/*
	 * 如果未找到任何可转换的内容，则失败。
	 */
	if (leftargs == NIL)
		return NULL;

	/*
	 * 打算放回子查询的内容中不得包含任何父级 Var 或 Agg。
	 * 注意：你可能认为无需单独检查 Agg，因为上层 Agg 的参数中必然包含
	 * 上层 Var。但该上层 Var 有可能已被 eval_const_expressions 优化掉了。
	 * 考虑：
	 *
	 * SUM(CASE WHEN false THEN uplevelvar ELSE 0 END)
	 */
	if (contain_vars_of_level((Node *) newWhere, 1) ||
		contain_vars_of_level((Node *) rightargs, 1))
		return NULL;
	if (root->parse->hasAggs &&
		(contain_aggs_of_level((Node *) newWhere, 1) ||
		 contain_aggs_of_level((Node *) rightargs, 1)))
		return NULL;

	/*
	 * 而且打算上拉的内容中也不能包含任何子级 Var。
	 * （注意：本来还需要检查子级 Agg，不过由于 simplify_EXISTS_query
	 * 的检查，我们知道子级完全没有聚合。窗口函数同理。）
	 */
	if (contain_vars_of_level((Node *) leftargs, 0))
		return NULL;

	/*
	 * 同时拒绝打算上拉的内容中的子链接。（也许可以支持，但似乎不值得
	 * 为此增加复杂度。）
	 */
	if (contain_subplans((Node *) leftargs))
		return NULL;

	/*
	 * 好的，调整打算上拉内容中的 sublevelsup。
	 */
	IncrementVarSublevelsUp((Node *) leftargs, -1, 1);

	/*
	 * 放回所有仅属子查询层级的 WHERE 子句。
	 */
	if (newWhere)
		subselect->jointree->quals = (Node *) make_ands_explicit(newWhere);

	/*
	 * 为子查询构建一个新的目标列表以输出所需表达式。同时，为父查询构建一个
	 * 使用 Param 引用子查询输出的 testexpr。（由于此处直接生成 Param，
	 * 在 build_subplan 中无需再转换该 testexpr。）
	 */
	tlist = testlist = paramids = NIL;
	resno = 1;
	forfour(lc, leftargs, rc, rightargs, oc, opids, cc, opcollations)
	{
		Node	   *leftarg = (Node *) lfirst(lc);
		Node	   *rightarg = (Node *) lfirst(rc);
		Oid			opid = lfirst_oid(oc);
		Oid			opcollation = lfirst_oid(cc);
		Param	   *param;

		param = generate_new_exec_param(root,
										exprType(rightarg),
										exprTypmod(rightarg),
										exprCollation(rightarg));
		tlist = lappend(tlist,
						makeTargetEntry((Expr *) rightarg,
										resno++,
										NULL,
										false));
		testlist = lappend(testlist,
						   make_opclause(opid, BOOLOID, false,
										 (Expr *) leftarg, (Expr *) param,
										 InvalidOid, opcollation));
		paramids = lappend_int(paramids, param->paramid);
	}

	/* 将一切放到各自应处的位置，大功告成 */
	subselect->targetList = tlist;
	*testexpr = (Node *) make_ands_explicit(testlist);
	*paramIds = paramids;

	return subselect;
}


/*
 * 将相关变量（上层 Var）替换为 Param。
 *
 * 上层 PlaceHolderVar、聚合、GROUPING() 表达式、MergeSupportFunc
 * 以及 ReturningExpr 也会一并替换。
 *
 * 注意：此函数紧接在 SS_process_sublinks 之后运行至关重要。
 * 由于我们不会递归进入上层 PHV 和聚合的参数中，它们将被复制到父查询
 * 中对应的子计划 args 列表中，其中的上层 Var 不会被替换为 Param，
 * 而只是调整层级（参见 replace_outer_placeholdervar 和 replace_outer_agg）。
 * 对于父层级的 Var，这正是我们想要的——但如果 PHV 或聚合的参数包含
 * 更上层的变量，则必须轮到它们被替换为 Param。这将在父层级运行
 * SS_replace_correlation_vars 时发生。因此父层级必须在将其 SubLink
 * 展开为 SubPlan 之后再执行它。而且中间不能插入任何其他步骤，
 * 否则这些步骤无论在父层级还是子层级都不会应用到参数表达式上。
 *
 * 这里另一个相当棘手的地方是对上层 PHV/聚合参数中 SubLink 的处理。
 * 在中间查询层级内部也不会触碰它们。相反，在将 PHV 或 Aggref 表达式
 * 复制到父计划层级之后，SS_process_sublinks 会对它们递归处理
 * （这实际上是在 build_subplan 中完成的）。
 */
Node *
SS_replace_correlation_vars(PlannerInfo *root, Node *expr)
{
	/* 树遍历无需任何设置，直接开始 */
	return replace_correlation_vars_mutator(expr, root);
}

static Node *
replace_correlation_vars_mutator(Node *node, PlannerInfo *root)
{
	if (node == NULL)
		return NULL;
	if (IsA(node, Var))
	{
		if (((Var *) node)->varlevelsup > 0)
			return (Node *) replace_outer_var(root, (Var *) node);
	}
	if (IsA(node, PlaceHolderVar))
	{
		if (((PlaceHolderVar *) node)->phlevelsup > 0)
			return (Node *) replace_outer_placeholdervar(root,
														 (PlaceHolderVar *) node);
	}
	if (IsA(node, Aggref))
	{
		if (((Aggref *) node)->agglevelsup > 0)
			return (Node *) replace_outer_agg(root, (Aggref *) node);
	}
	if (IsA(node, GroupingFunc))
	{
		if (((GroupingFunc *) node)->agglevelsup > 0)
			return (Node *) replace_outer_grouping(root, (GroupingFunc *) node);
	}
	if (IsA(node, MergeSupportFunc))
	{
		if (root->parse->commandType != CMD_MERGE)
			return (Node *) replace_outer_merge_support(root,
														(MergeSupportFunc *) node);
	}
	if (IsA(node, ReturningExpr))
	{
		if (((ReturningExpr *) node)->retlevelsup > 0)
			return (Node *) replace_outer_returning(root,
													(ReturningExpr *) node);
	}
	return expression_tree_mutator(node, replace_correlation_vars_mutator, root);
}

/*
 * 在给定表达式中将 SubLink 展开为 SubPlan。
 *
 * isQual 参数指示该表达式是否为 WHERE/HAVING 过滤条件表达式。
 * 若是，顶层出现的任何 SubLink 都不必区分 FALSE 与 UNKNOWN 返回值。
 */
Node *
SS_process_sublinks(PlannerInfo *root, Node *expr, bool isQual)
{
	process_sublinks_context context;

	context.root = root;
	context.isTopQual = isQual;
	return process_sublinks_mutator(expr, &context);
}

static Node *
process_sublinks_mutator(Node *node, process_sublinks_context *context)
{
	process_sublinks_context locContext;

	locContext.root = context->root;

	if (node == NULL)
		return NULL;
	if (IsA(node, SubLink))
	{
		SubLink    *sublink = (SubLink *) node;
		Node	   *testexpr;

		/*
		 * 首先，递归处理左侧表达式（若有）。它们不再处于顶层。
		 */
		locContext.isTopQual = false;
		testexpr = process_sublinks_mutator(sublink->testexpr, &locContext);

		/*
		 * 现在构建 SubPlan 节点并生成要返回的表达式。
		 */
		return make_subplan(context->root,
							(Query *) sublink->subselect,
							sublink->subLinkType,
							sublink->subLinkId,
							testexpr,
							context->isTopQual);
	}

	/*
	 * 此处不要递归进入外层 PHV、Aggref、GroupingFunc 或 ReturningExpr
	 * 的参数中。参数中的任何 SubLink 都必须在外层查询层级处理；
	 * 当 build_subplan 将 PHV、Aggref、GroupingFunc 或 ReturningExpr
	 * 收集到要传递给当前子计划的 args 中时，会处理它们。
	 */
	if (IsA(node, PlaceHolderVar))
	{
		if (((PlaceHolderVar *) node)->phlevelsup > 0)
			return node;
	}
	else if (IsA(node, Aggref))
	{
		if (((Aggref *) node)->agglevelsup > 0)
			return node;
	}
	else if (IsA(node, GroupingFunc))
	{
		if (((GroupingFunc *) node)->agglevelsup > 0)
			return node;
	}
	else if (IsA(node, ReturningExpr))
	{
		if (((ReturningExpr *) node)->retlevelsup > 0)
			return node;
	}

	/*
	 * 输入中绝不应看到 SubPlan 表达式（因为这正是最初创建它们的例程）。
	 * 我们也不应该直接在 Query 上被调用。
	 */
	Assert(!IsA(node, SubPlan));
	Assert(!IsA(node, AlternativeSubPlan));
	Assert(!IsA(node, Query));

	/*
	 * 由于 make_subplan() 可能返回 AND 或 OR 子句，必须采取措施保持
	 * qual 的 AND/OR 平坦性。我们假定输入已经过 AND/OR 扁平化，
	 * 因此此处无需递归。
	 *
	 * （由于这里的编码方式，我们不会在 AND 的 List 子节点上被调用；
	 * 而且输入尚未转换为隐式 AND 格式。因此无需检查裸 List。）
	 *
	 * 在顶层 AND/OR 子句结构中的任何位置，都可以告知 make_subplan()
	 * NULL 与 FALSE 是可互换的。因此 isTopQual 在两种情况下都会向下传播。
	 * （注意，这不同于 Postgres 大多数其他地方所使用的 "top level qual" 含义。）
	 */
	if (is_andclause(node))
	{
		List	   *newargs = NIL;
		ListCell   *l;

		/* 仍处于 qual 顶层 */
		locContext.isTopQual = context->isTopQual;

		foreach(l, ((BoolExpr *) node)->args)
		{
			Node	   *newarg;

			newarg = process_sublinks_mutator(lfirst(l), &locContext);
			if (is_andclause(newarg))
				newargs = list_concat(newargs, ((BoolExpr *) newarg)->args);
			else
				newargs = lappend(newargs, newarg);
		}
		return (Node *) make_andclause(newargs);
	}

	if (is_orclause(node))
	{
		List	   *newargs = NIL;
		ListCell   *l;

		/* 仍处于 qual 顶层 */
		locContext.isTopQual = context->isTopQual;

		foreach(l, ((BoolExpr *) node)->args)
		{
			Node	   *newarg;

			newarg = process_sublinks_mutator(lfirst(l), &locContext);
			if (is_orclause(newarg))
				newargs = list_concat(newargs, ((BoolExpr *) newarg)->args);
			else
				newargs = lappend(newargs, newarg);
		}
		return (Node *) make_orclause(newargs);
	}

	/*
	 * 如果通过除 AND 或 OR 节点以外的任何节点向下递归，我们绝对不再
	 * 处于 qual 顶层了。
	 */
	locContext.isTopQual = false;

	return expression_tree_mutator(node,
								   process_sublinks_mutator,
								   &locContext);
}

/*
 * SS_identify_outer_params - 识别来自外层查询层级的可用 Param
 *
 * 此函数必须在给定查询层级及其所有后代层级均完成
 * SS_replace_correlation_vars 和 SS_process_sublinks 处理后运行
 * （这意味着最实用的做法是在该查询层级处理结束时执行）。
 * 我们计算外层将提供给本层级及后代的 paramId 集合，并将其记录在
 * root->outer_params 中，供最终计划清理阶段计算 extParam/allParam
 * 集合时使用。（不能等到那时再计算，因为上层的 plan_params 列表是
 * 临时的，届时已经不存在。）
 */
void
SS_identify_outer_params(PlannerInfo *root)
{
	Bitmapset  *outer_params;
	PlannerInfo *proot;
	ListCell   *l;

	/*
	 * 如果整棵树中任何地方都没有分配参数，此处当然无需做任何事。
	 */
	if (root->glob->paramExecTypes == NIL)
		return;

	/*
	 * 扫描本层级之上的所有查询层级，查看哪些参数应由它们提供——
	 * 要么是因为下层查询层级请求了它们（通过 plan_params），
	 * 要么是因为它们将由这些层级的 InitPlan 提供。
	 */
	outer_params = NULL;
	for (proot = root->parent_root; proot != NULL; proot = proot->parent_root)
	{
		/*
		 * 包含普通的 Var/PHV/Aggref/GroupingFunc/ReturningExpr 参数。
		 */
		foreach(l, proot->plan_params)
		{
			PlannerParamItem *pitem = (PlannerParamItem *) lfirst(l);

			outer_params = bms_add_member(outer_params, pitem->paramId);
		}
		/* 包含外层 InitPlan 的所有输出 */
		foreach(l, proot->init_plans)
		{
			SubPlan    *initsubplan = (SubPlan *) lfirst(l);
			ListCell   *l2;

			foreach(l2, initsubplan->setParam)
			{
				outer_params = bms_add_member(outer_params, lfirst_int(l2));
			}
		}
		/* 如果正在规划递归查询，则包含工作表（worktable）ID */
		if (proot->wt_param_id >= 0)
			outer_params = bms_add_member(outer_params, proot->wt_param_id);
	}
	root->outer_params = outer_params;
}

/*
 * SS_charge_for_initplans - 在 Path 代价与并行性中计入 InitPlan
 *
 * 如果当前查询层级中创建了任何 InitPlan，它们将被附加到由给定关系
 * 所选的任一 Path 创建的 Plan 树上。增加该关系所有 Path 的代价以计入
 * 这些 InitPlan；如果有任何 InitPlan 是非并行安全的，则同时将该关系的
 * 所有 Path 标记为非并行安全。
 *
 * 这与 SS_attach_initplans 分开，因为我们在 create_plan() 期间可能
 * 根据所选 Path 有条件地创建更多 InitPlan。不过，会生成此类 InitPlan
 * 的 Path 应当已将它们的代价和并行安全影响计入在内。
 */
void
SS_charge_for_initplans(PlannerInfo *root, RelOptInfo *final_rel)
{
	Cost		initplan_cost;
	bool		unsafe_initplans;
	ListCell   *lc;

	/* 若无 InitPlan 则无需操作 */
	if (root->init_plans == NIL)
		return;

	/*
	 * 只需计算一次代价增量，因为对所有 Path 它都是相同的。
	 * 同时检查是否存在非并行安全的 InitPlan。
	 */
	SS_compute_initplan_cost(root->init_plans,
							 &initplan_cost, &unsafe_initplans);

	/*
	 * 现在调整代价和 parallel_safe 标志。
	 */
	foreach(lc, final_rel->pathlist)
	{
		Path	   *path = (Path *) lfirst(lc);

		path->startup_cost += initplan_cost;
		path->total_cost += initplan_cost;
		if (unsafe_initplans)
			path->parallel_safe = false;
	}

	/*
	 * 也调整部分路径的代价，或者如果必须将该关系视为非并行安全，
	 * 则直接丢弃它们。
	 */
	if (unsafe_initplans)
	{
		final_rel->partial_pathlist = NIL;
		final_rel->consider_parallel = false;
	}
	else
	{
		foreach(lc, final_rel->partial_pathlist)
		{
			Path	   *path = (Path *) lfirst(lc);

			path->startup_cost += initplan_cost;
			path->total_cost += initplan_cost;
		}
	}

	/* 此处无需调用 set_cheapest()，调用方会执行 */
}

/*
 * SS_compute_initplan_cost - 计算一组 InitPlan 的代价增量
 *
 * *initplan_cost_p 中返回的总代价应同时加到所附加计划节点的启动代价
 * 和总代价上。我们还会报告其中是否有任何 InitPlan 不是并行安全的。
 *
 * 主要使用者是 SS_charge_for_initplans，但在将 InitPlan 移动到另一个
 * 计划节点时调整代价也会用到它。
 */
void
SS_compute_initplan_cost(List *init_plans,
						 Cost *initplan_cost_p,
						 bool *unsafe_initplans_p)
{
	Cost		initplan_cost;
	bool		unsafe_initplans;
	ListCell   *lc;

	/*
	 * 我们假定每个 InitPlan 在顶层计划启动期间运行一次。这是保守的高估，
	 * 因为实际上 InitPlan 可能在计划启动之后才执行，甚至根本不会执行。
	 */
	initplan_cost = 0;
	unsafe_initplans = false;
	foreach(lc, init_plans)
	{
		SubPlan    *initsubplan = lfirst_node(SubPlan, lc);

		initplan_cost += initsubplan->startup_cost + initsubplan->per_call_cost;
		if (!initsubplan->parallel_safe)
			unsafe_initplans = true;
	}
	*initplan_cost_p = initplan_cost;
	*unsafe_initplans_p = unsafe_initplans;
}

/*
 * SS_attach_initplans - 将 InitPlan 附加到最顶层计划节点
 *
 * 将当前查询层级中创建的所有 InitPlan 附加到指定的计划节点，
 * 该节点通常应是该查询层级的最顶层节点。（原则上 InitPlan 可以放在
 * 引用它们的任意节点处或其上方；但似乎没有理由放得比最顶层节点更低，
 * 因此无需费心跟踪它们的精确来源位置。）
 *
 * 我们不修改计划节点的代价或 parallel_safe 标志。这些 InitPlan
 * 必须已在 SS_charge_for_initplans 中计入，或者由后续通过
 * SS_make_initplan_from_plan 添加 InitPlan 的代码计入。
 */
void
SS_attach_initplans(PlannerInfo *root, Plan *plan)
{
	plan->initPlan = root->init_plans;
}

/*
 * SS_finalize_plan - 对已完成的 Plan 执行最终参数处理。
 *
 * 此函数递归计算给定计划树中每个 Plan 节点的 extParam 和 allParam 集合。
 * （顺便也计算 RangeTblFunction.funcparams。）
 *
 * 假定计划树可能引用的所有 InitPlan 或子计划都已经运行过
 * SS_finalize_plan。
 */
void
SS_finalize_plan(PlannerInfo *root, Plan *plan)
{
	/* 无需准备，直接递归遍历计划树。 */
	(void) finalize_plan(root, plan, -1, root->outer_params, NULL);
}

/*
 * 递归处理计划树中的所有节点
 *
 * gather_param 是祖先 Gather/GatherMerge 的 rescan_param；若无则为 -1。
 *
 * valid_params 是由外层计划层级提供、可在此计划节点或其子节点中
 * 合法引用的参数 ID 集合。
 *
 * scan_params 是强制扫描计划节点引用的参数 ID 集合。
 * 这用于支持 EvalPlanQual，在递归顶层始终为 NULL。
 *
 * 返回值是给定 Plan 节点计算出的 allParam 集合。这只是为了内部书写方便：
 * 可以在递归调用子计划的同一条语句中，将子计划的 allParam 添加到
 * 本层级关心的参数 ID 集合中。
 *
 * 不得修改调用方传入的 valid_params 或 scan_params！
 *
 * 注意：尽管我们试图处理树中任意位置的 InitPlan，但这里的逻辑并不完全正确。
 * 问题在于，某个计划节点可能将其 InitPlan 的输出 Param 作为目标列表项返回，
 * 此时父计划层级引用同一 Param 是合法的；父层的该引用将由 setrefs.c 转换为
 * 引用子计划节点的 Var。但此函数会把父层的引用视为越界并报错。
 * 就目前而言这不成问题，因为规划器只将 InitPlan 附加到查询层级的最顶层
 * 计划节点，因此不会出现该情形。如果以后将此处理合并进 setrefs.c，
 * 或许能更干净地处理它。
 */
static Bitmapset *
finalize_plan(PlannerInfo *root, Plan *plan,
			  int gather_param,
			  Bitmapset *valid_params,
			  Bitmapset *scan_params)
{
	finalize_primnode_context context;
	int			locally_added_param;
	Bitmapset  *nestloop_params;
	Bitmapset  *initExtParam;
	Bitmapset  *initSetParam;
	Bitmapset  *child_params;
	ListCell   *l;

	if (plan == NULL)
		return NULL;

	context.root = root;
	context.paramids = NULL;	/* 初始化集合为空 */
	locally_added_param = -1;	/* 不存在此类参数 */
	nestloop_params = NULL;		/* 不存在此类参数 */

	/*
	 * 检查所有 InitPlan，以确定它们引用的外部参数集合以及提供的输出参数集合。
	 * （假定已对它们运行过 SS_finalize_plan。）
	 */
	initExtParam = initSetParam = NULL;
	foreach(l, plan->initPlan)
	{
		SubPlan    *initsubplan = (SubPlan *) lfirst(l);
		Plan	   *initplan = planner_subplan_get_plan(root, initsubplan);
		ListCell   *l2;

		initExtParam = bms_add_members(initExtParam, initplan->extParam);
		foreach(l2, initsubplan->setParam)
		{
			initSetParam = bms_add_member(initSetParam, lfirst_int(l2));
		}
	}

	/* 所有 setParam 都可以在本节点及其子节点中合法引用 */
	if (initSetParam)
		valid_params = bms_union(valid_params, initSetParam);

	/*
	 * 调用 finalize_primnode 时，context.paramids 集合会自动合并在一起。
	 * 但在递归调用自身时，必须手动合并。我们希望 paramids 集合同时包含
	 * 子计划中以及本层级的参数。
	 */

	/* 查找目标列表和 qual 中的参数 */
	finalize_primnode((Node *) plan->targetlist, &context);
	finalize_primnode((Node *) plan->qual, &context);

	/*
	 * 如果是并行感知（parallel-aware）扫描节点，将其标记为依赖父
	 * Gather/GatherMerge 的 rescan Param。
	 */
	if (plan->parallel_aware)
	{
		if (gather_param < 0)
			elog(ERROR, "parallel-aware plan node is not below a Gather");
		context.paramids =
			bms_add_member(context.paramids, gather_param);
	}

	/* 检查特定节点类型的附加字段 */
	switch (nodeTag(plan))
	{
		case T_Result:
			finalize_primnode(((Result *) plan)->resconstantqual,
							  &context);
			break;

		case T_SeqScan:
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_SampleScan:
			finalize_primnode((Node *) ((SampleScan *) plan)->tablesample,
							  &context);
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_IndexScan:
			finalize_primnode((Node *) ((IndexScan *) plan)->indexqual,
							  &context);
			finalize_primnode((Node *) ((IndexScan *) plan)->indexorderby,
							  &context);

			/*
			 * 无需查看 indexqualorig，因为它的参数引用与 indexqual 相同。
			 * 同样，可以忽略 indexorderbyorig。
			 */
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_IndexOnlyScan:
			finalize_primnode((Node *) ((IndexOnlyScan *) plan)->indexqual,
							  &context);
			finalize_primnode((Node *) ((IndexOnlyScan *) plan)->recheckqual,
							  &context);
			finalize_primnode((Node *) ((IndexOnlyScan *) plan)->indexorderby,
							  &context);

			/*
			 * 无需查看 indextlist，因为它不可能包含 Param。
			 */
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_BitmapIndexScan:
			finalize_primnode((Node *) ((BitmapIndexScan *) plan)->indexqual,
							  &context);

			/*
			 * 无需查看 indexqualorig，因为它的参数引用与 indexqual 相同。
			 */
			break;

		case T_BitmapHeapScan:
			finalize_primnode((Node *) ((BitmapHeapScan *) plan)->bitmapqualorig,
							  &context);
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_TidScan:
			finalize_primnode((Node *) ((TidScan *) plan)->tidquals,
							  &context);
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_TidRangeScan:
			finalize_primnode((Node *) ((TidRangeScan *) plan)->tidrangequals,
							  &context);
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_SubqueryScan:
			{
				SubqueryScan *sscan = (SubqueryScan *) plan;
				RelOptInfo *rel;
				Bitmapset  *subquery_params;

				/* 必须对子查询运行 finalize_plan */
				rel = find_base_rel(root, sscan->scan.scanrelid);
				subquery_params = rel->subroot->outer_params;
				if (gather_param >= 0)
					subquery_params = bms_add_member(bms_copy(subquery_params),
													 gather_param);
				finalize_plan(rel->subroot, sscan->subplan, gather_param,
							  subquery_params, NULL);

				/* 现在可以将其 extParam 添加到父节点的参数中 */
				context.paramids = bms_add_members(context.paramids,
												   sscan->subplan->extParam);
				/* 不过我们也需要 scan_params */
				context.paramids = bms_add_members(context.paramids,
												   scan_params);
			}
			break;

		case T_FunctionScan:
			{
				FunctionScan *fscan = (FunctionScan *) plan;
				ListCell   *lc;

				/*
				 * 对每个函数表达式独立调用 finalize_primnode，以便记录每个函数中
				 * 引用了哪些参数，从而决定在重新扫描期间需要重新求值哪些函数。
				 */
				foreach(lc, fscan->functions)
				{
					RangeTblFunction *rtfunc = (RangeTblFunction *) lfirst(lc);
					finalize_primnode_context funccontext;

					funccontext = context;
					funccontext.paramids = NULL;

					finalize_primnode(rtfunc->funcexpr, &funccontext);

					/* 保存结果供执行阶段使用 */
					rtfunc->funcparams = funccontext.paramids;

					/* 将函数的参数添加到总体集合中 */
					context.paramids = bms_add_members(context.paramids,
													   funccontext.paramids);
				}

				context.paramids = bms_add_members(context.paramids,
												   scan_params);
			}
			break;

		case T_TableFuncScan:
			finalize_primnode((Node *) ((TableFuncScan *) plan)->tablefunc,
							  &context);
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_ValuesScan:
			finalize_primnode((Node *) ((ValuesScan *) plan)->values_lists,
							  &context);
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_CteScan:
			{
				/*
				 * 你可能以为应当将该节点的 cteParam 添加到 paramids 中，
				 * 但实际上不应如此，因为该参数只是同一 CTE 的多个 CteScan 节点之间
				 * 的链接机制；它绝不用于参数变更信号传递。相反，我们必须找到所引用的
				 * CTE 计划并并入其外部 paramid，以便在 CTE 引用外层变量时发生正确的
				 * 行为。参见缺陷 #4902 的测试用例。（假定已对 CTE 计划运行过
				 * SS_finalize_plan。）
				 */
				int			plan_id = ((CteScan *) plan)->ctePlanId;
				Plan	   *cteplan;

				/* 因此，这样做... */
				if (plan_id < 1 || plan_id > list_length(root->glob->subplans))
					elog(ERROR, "could not find plan for CteScan referencing plan ID %d",
						 plan_id);
				cteplan = (Plan *) list_nth(root->glob->subplans, plan_id - 1);
				context.paramids =
					bms_add_members(context.paramids, cteplan->extParam);

#ifdef NOT_USED
				/* ... 而不是这样做 */
				context.paramids =
					bms_add_member(context.paramids,
								   ((CteScan *) plan)->cteParam);
#endif

				context.paramids = bms_add_members(context.paramids,
												   scan_params);
			}
			break;

		case T_WorkTableScan:
			context.paramids =
				bms_add_member(context.paramids,
							   ((WorkTableScan *) plan)->wtParam);
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_NamedTuplestoreScan:
			context.paramids = bms_add_members(context.paramids, scan_params);
			break;

		case T_ForeignScan:
			{
				ForeignScan *fscan = (ForeignScan *) plan;

				finalize_primnode((Node *) fscan->fdw_exprs,
								  &context);
				finalize_primnode((Node *) fscan->fdw_recheck_quals,
								  &context);

				/* 假定 fdw_scan_tlist 不可能包含 Param */
				context.paramids = bms_add_members(context.paramids,
												   scan_params);
			}
			break;

		case T_CustomScan:
			{
				CustomScan *cscan = (CustomScan *) plan;
				ListCell   *lc;

				finalize_primnode((Node *) cscan->custom_exprs,
								  &context);
				/* 假定 custom_scan_tlist 不可能包含 Param */
				context.paramids =
					bms_add_members(context.paramids, scan_params);

				/* 子节点（若有） */
				foreach(lc, cscan->custom_plans)
				{
					context.paramids =
						bms_add_members(context.paramids,
										finalize_plan(root,
													  (Plan *) lfirst(lc),
													  gather_param,
													  valid_params,
													  scan_params));
				}
			}
			break;

		case T_ModifyTable:
			{
				ModifyTable *mtplan = (ModifyTable *) plan;

				/* 强制后代扫描节点引用 epqParam */
				locally_added_param = mtplan->epqParam;
				valid_params = bms_add_member(bms_copy(valid_params),
											  locally_added_param);
				scan_params = bms_add_member(bms_copy(scan_params),
											 locally_added_param);
				finalize_primnode((Node *) mtplan->returningLists,
								  &context);
				finalize_primnode((Node *) mtplan->onConflictSet,
								  &context);
				finalize_primnode((Node *) mtplan->onConflictWhere,
								  &context);
				/* exclRelTlist 仅包含 Var，无需检查 */
			}
			break;

		case T_Append:
			{
				foreach(l, ((Append *) plan)->appendplans)
				{
					context.paramids =
						bms_add_members(context.paramids,
										finalize_plan(root,
													  (Plan *) lfirst(l),
													  gather_param,
													  valid_params,
													  scan_params));
				}
			}
			break;

		case T_MergeAppend:
			{
				foreach(l, ((MergeAppend *) plan)->mergeplans)
				{
					context.paramids =
						bms_add_members(context.paramids,
										finalize_plan(root,
													  (Plan *) lfirst(l),
													  gather_param,
													  valid_params,
													  scan_params));
				}
			}
			break;

		case T_BitmapAnd:
			{
				foreach(l, ((BitmapAnd *) plan)->bitmapplans)
				{
					context.paramids =
						bms_add_members(context.paramids,
										finalize_plan(root,
													  (Plan *) lfirst(l),
													  gather_param,
													  valid_params,
													  scan_params));
				}
			}
			break;

		case T_BitmapOr:
			{
				foreach(l, ((BitmapOr *) plan)->bitmapplans)
				{
					context.paramids =
						bms_add_members(context.paramids,
										finalize_plan(root,
													  (Plan *) lfirst(l),
													  gather_param,
													  valid_params,
													  scan_params));
				}
			}
			break;

		case T_NestLoop:
			{
				finalize_primnode((Node *) ((Join *) plan)->joinqual,
								  &context);
				/* 收集将传递给右子节点的参数集合 */
				foreach(l, ((NestLoop *) plan)->nestParams)
				{
					NestLoopParam *nlp = (NestLoopParam *) lfirst(l);

					nestloop_params = bms_add_member(nestloop_params,
													 nlp->paramno);
				}
			}
			break;

		case T_MergeJoin:
			finalize_primnode((Node *) ((Join *) plan)->joinqual,
							  &context);
			finalize_primnode((Node *) ((MergeJoin *) plan)->mergeclauses,
							  &context);
			break;

		case T_HashJoin:
			finalize_primnode((Node *) ((Join *) plan)->joinqual,
							  &context);
			finalize_primnode((Node *) ((HashJoin *) plan)->hashclauses,
							  &context);
			break;

		case T_Hash:
			finalize_primnode((Node *) ((Hash *) plan)->hashkeys,
							  &context);
			break;

		case T_Limit:
			finalize_primnode(((Limit *) plan)->limitOffset,
							  &context);
			finalize_primnode(((Limit *) plan)->limitCount,
							  &context);
			break;

		case T_RecursiveUnion:
			/* 子节点允许引用 wtParam */
			locally_added_param = ((RecursiveUnion *) plan)->wtParam;
			valid_params = bms_add_member(bms_copy(valid_params),
										  locally_added_param);
			/* wtParam 不会添加到 scan_params 中 */
			break;

		case T_LockRows:
			/* 强制后代扫描节点引用 epqParam */
			locally_added_param = ((LockRows *) plan)->epqParam;
			valid_params = bms_add_member(bms_copy(valid_params),
										  locally_added_param);
			scan_params = bms_add_member(bms_copy(scan_params),
										 locally_added_param);
			break;

		case T_Agg:
			{
				Agg		   *agg = (Agg *) plan;

				/*
				 * AGG_HASHED 计划需要知道聚合调用中引用了哪些 Param。
				 * 执行单独的扫描以识别它们。
				 */
				if (agg->aggstrategy == AGG_HASHED)
				{
					finalize_primnode_context aggcontext;

					aggcontext.root = root;
					aggcontext.paramids = NULL;
					finalize_agg_primnode((Node *) agg->plan.targetlist,
										  &aggcontext);
					finalize_agg_primnode((Node *) agg->plan.qual,
										  &aggcontext);
					agg->aggParams = aggcontext.paramids;
				}
			}
			break;

		case T_WindowAgg:
			finalize_primnode(((WindowAgg *) plan)->startOffset,
							  &context);
			finalize_primnode(((WindowAgg *) plan)->endOffset,
							  &context);
			break;

		case T_Gather:
			/* 子节点允许引用 rescan_param（若有） */
			locally_added_param = ((Gather *) plan)->rescan_param;
			if (locally_added_param >= 0)
			{
				valid_params = bms_add_member(bms_copy(valid_params),
											  locally_added_param);

				/*
				 * 目前不支持嵌套 Gather。就此函数而言，问题在于如何识别
				 * 哪些子节点依赖于哪个 Gather。
				 */
				Assert(gather_param < 0);
				/* 将 rescan_param 向下传递给子并行感知节点 */
				gather_param = locally_added_param;
			}
			/* rescan_param 不会添加到 scan_params 中 */
			break;

		case T_GatherMerge:
			/* 子节点允许引用 rescan_param（若有） */
			locally_added_param = ((GatherMerge *) plan)->rescan_param;
			if (locally_added_param >= 0)
			{
				valid_params = bms_add_member(bms_copy(valid_params),
											  locally_added_param);

				/*
				 * 目前不支持嵌套 Gather。就此函数而言，问题在于如何识别
				 * 哪些子节点依赖于哪个 Gather。
				 */
				Assert(gather_param < 0);
				/* 将 rescan_param 向下传递给子并行感知节点 */
				gather_param = locally_added_param;
			}
			/* rescan_param 不会添加到 scan_params 中 */
			break;

		case T_Memoize:
			finalize_primnode((Node *) ((Memoize *) plan)->param_exprs,
							  &context);
			break;

		case T_ProjectSet:
		case T_Material:
		case T_Sort:
		case T_IncrementalSort:
		case T_Unique:
		case T_SetOp:
		case T_Group:
			/* 没有特定节点类型的字段需要修复 */
			break;

		default:
			elog(ERROR, "unrecognized node type: %d",
				 (int) nodeTag(plan));
	}

	/* 处理左子计划和右子计划（若有） */
	child_params = finalize_plan(root,
								 plan->lefttree,
								 gather_param,
								 valid_params,
								 scan_params);
	context.paramids = bms_add_members(context.paramids, child_params);

	if (nestloop_params)
	{
		/* 右子节点既可引用 valid_params 也可引用 nestloop_params */
		child_params = finalize_plan(root,
									 plan->righttree,
									 gather_param,
									 bms_union(nestloop_params, valid_params),
									 scan_params);
		/* ... 且它们不计作本层级使用的参数 */
		child_params = bms_difference(child_params, nestloop_params);
		bms_free(nestloop_params);
	}
	else
	{
		/* 简单情形 */
		child_params = finalize_plan(root,
									 plan->righttree,
									 gather_param,
									 valid_params,
									 scan_params);
	}
	context.paramids = bms_add_members(context.paramids, child_params);

	/*
	 * 任何局部生成的参数都不计入生成它的计划节点的外部依赖。
	 * （注意：如果修改了 valid_params 和/或 scan_params，这些位图集合会泄漏；
	 * 为了清理它们而在书写上大费周章并不值得。）
	 */
	if (locally_added_param >= 0)
	{
		context.paramids = bms_del_member(context.paramids,
										  locally_added_param);
	}

	/* 现在已得到本节点及子节点中引用的全部 paramid */

	if (!bms_is_subset(context.paramids, valid_params))
		elog(ERROR, "plan should not reference subplan's variable");

	/*
	 * 计划节点的 allParam 和 extParam 字段应包含它引用的全部 paramid，
	 * 外加所有子 InitPlan 的贡献。不过，InitPlan 的任何 setParam
	 * 不应出现在父节点的 extParam 中，而只能出现在 allParam 中。
	 * （某些 InitPlan 的 extParam 可能是其他 InitPlan 的 setParam。）
	 */

	/* allParam 必须包含 InitPlan 的 extParam 和 setParam */
	plan->allParam = bms_union(context.paramids, initExtParam);
	plan->allParam = bms_add_members(plan->allParam, initSetParam);
	/* extParam 必须包含所有 InitPlan 的 extParam */
	plan->extParam = bms_union(context.paramids, initExtParam);
	/* 但不包含任何 InitPlan 的 setParam */
	plan->extParam = bms_del_members(plan->extParam, initSetParam);

	return plan->allParam;
}

/*
 * finalize_primnode：将给定表达式树中出现（或将要出现）的所有
 * PARAM_EXEC 参数 ID 添加到结果集合中。
 */
static bool
finalize_primnode(Node *node, finalize_primnode_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Param))
	{
		if (((Param *) node)->paramkind == PARAM_EXEC)
		{
			int			paramid = ((Param *) node)->paramid;

			context->paramids = bms_add_member(context->paramids, paramid);
		}
		return false;			/* 此处无需继续处理 */
	}
	else if (IsA(node, Aggref))
	{
		/*
		 * 检查该聚合在 setrefs.c 期间是否会被替换为引用子查询输出的 Param。
		 * 若是，则必须在此处计入该 Param。（由于各种原因，既不便在 setrefs.c
		 * 之前执行该替换，也不便在 setrefs.c 之后执行此处理。因此此处需要
		 * 这样一个小补丁。）
		 */
		Aggref	   *aggref = (Aggref *) node;
		Param	   *aggparam;

		aggparam = find_minmax_agg_replacement_param(context->root, aggref);
		if (aggparam != NULL)
			context->paramids = bms_add_member(context->paramids,
											   aggparam->paramid);
		/* Fall through to examine the agg's arguments */
	}
	else if (IsA(node, SubPlan))
	{
		SubPlan    *subplan = (SubPlan *) node;
		Plan	   *plan = planner_subplan_get_plan(context->root, subplan);
		ListCell   *lc;
		Bitmapset  *subparamids;

		/* 递归进入 testexpr，但不进入 Plan */
		finalize_primnode(subplan->testexpr, context);

		/*
		 * 移除在 testexpr 中引用的任何子计划输出参数 ID。这些参数与参数变更
		 * 信号传递无关，因为我们总是重新求值该子计划。注意，如果同一参数 ID
		 * 可能在计划的其他地方使用，这种做法就不太行得通；但这种情况不可能发生，
		 * 因为 generate_new_exec_param 从不尝试合并参数。
		 */
		foreach(lc, subplan->paramIds)
		{
			context->paramids = bms_del_member(context->paramids,
											   lfirst_int(lc));
		}

		/* 同时检查 args 列表 */
		finalize_primnode((Node *) subplan->args, context);

		/*
		 * 将子计划所需的参数添加到 paramids 中，但排除我们将向下传递给它的
		 * 参数。（假定已对该子计划运行过 SS_finalize_plan。）
		 */
		subparamids = bms_copy(plan->extParam);
		foreach(lc, subplan->parParam)
		{
			subparamids = bms_del_member(subparamids, lfirst_int(lc));
		}
		context->paramids = bms_join(context->paramids, subparamids);

		return false;			/* 此处无需继续处理 */
	}
	return expression_tree_walker(node, finalize_primnode, context);
}

/*
 * finalize_agg_primnode：查找给定表达式树中的所有 Aggref 节点，
 * 并将出现在其被聚合参数中的所有 PARAM_EXEC 参数 ID 添加到结果集合中。
 */
static bool
finalize_agg_primnode(Node *node, finalize_primnode_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Aggref))
	{
		Aggref	   *agg = (Aggref *) node;

		/* 不应考虑直接参数（若有） */
		finalize_primnode((Node *) agg->args, context);
		finalize_primnode((Node *) agg->aggfilter, context);
		return false;			/* 此处下方不可能有任何 Aggref */
	}
	return expression_tree_walker(node, finalize_agg_primnode, context);
}

/*
 * SS_make_initplan_output_param - 为 InitPlan 的输出创建一个 Param
 *
 * 该计划预期返回给定类型/排序规则的标量值。
 *
 * 注意，在某些情况下，该 InitPlan 可能根本不会出现在最终计划树中。
 * 如果发生这种情况，只是浪费了一个 PARAM_EXEC 槽，没什么大不了的。
 */
Param *
SS_make_initplan_output_param(PlannerInfo *root,
							  Oid resulttype, int32 resulttypmod,
							  Oid resultcollation)
{
	return generate_new_exec_param(root, resulttype,
								   resulttypmod, resultcollation);
}

/*
 * SS_make_initplan_from_plan - 给定一个计划树，将其制作成 InitPlan
 *
 * 我们构建一个 EXPR_SUBLINK SubPlan 节点，并将其放入外层查询层级的
 * InitPlan 列表中。表示该 InitPlan 输出的 Param 已通过
 * SS_make_initplan_output_param 预先分配。
 */
void
SS_make_initplan_from_plan(PlannerInfo *root,
						   PlannerInfo *subroot, Plan *plan,
						   Param *prm)
{
	SubPlan    *node;

	/*
	 * 将子计划及其 PlannerInfo 以及一个占位路径条目添加到全局列表中。
	 * 理想情况下应该保存真正的路径，但目前唯一的调用方没有构建与该计划
	 * 精确匹配的路径。由于目前不需要 InitPlan 的路径，不值得强制要求
	 * 构造这样的路径。
	 */
	root->glob->subplans = lappend(root->glob->subplans, plan);
	root->glob->subpaths = lappend(root->glob->subpaths, NULL);
	root->glob->subroots = lappend(root->glob->subroots, subroot);

	/*
	 * 创建一个 SubPlan 节点，并将其添加到外层 InitPlan 列表中。
	 * 注意，它必须出现在它可能依赖的任何其他 InitPlan 之后
	 * （参见 ExecReScan 中的注释）。
	 */
	node = makeNode(SubPlan);
	node->subLinkType = EXPR_SUBLINK;
	node->plan_id = list_length(root->glob->subplans);
	node->plan_name = subroot->plan_name;
	node->isInitPlan = true;
	get_first_col_type(plan, &node->firstColType, &node->firstColTypmod,
					   &node->firstColCollation);
	node->parallel_safe = plan->parallel_safe;
	node->setParam = list_make1_int(prm->paramid);

	root->init_plans = lappend(root->init_plans, node);

	/*
	 * 该节点不能有任何输入（因为它是 InitPlan），因此 parParam 和 args
	 * 列表保持为空。
	 */

	/* 使用计划树中的信息设置 SubPlan 的代价 */
	cost_subplan(subroot, node, plan);
}

/*
 * 获取给定 subLinkType 的等效字符串。
 */
static const char *
sublinktype_to_string(SubLinkType subLinkType)
{
	switch (subLinkType)
	{
		case EXISTS_SUBLINK:
			return "exists";
		case ALL_SUBLINK:
			return "all";
		case ANY_SUBLINK:
			return "any";
		case ROWCOMPARE_SUBLINK:
			return "rowcompare";
		case EXPR_SUBLINK:
			return "expr";
		case MULTIEXPR_SUBLINK:
			return "multiexpr";
		case ARRAY_SUBLINK:
			return "array";
		case CTE_SUBLINK:
			return "cte";
	}
	Assert(false);
	return "???";
}
