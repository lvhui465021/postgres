/*-------------------------------------------------------------------------
 *
 * clauses.c
 * 	  操作过滤条件子句的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/clauses.c
 *
 * HISTORY
 *	  AUTHOR			DATE			MAJOR EVENT
 *	  Andrew Yu			Nov 3, 1994		clause.c and clauses.c combined
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/htup_details.h"
#include "access/table.h"
#include "catalog/pg_class.h"
#include "catalog/pg_inherits.h"
#include "catalog/pg_language.h"
#include "catalog/pg_operator.h"
#include "catalog/pg_proc.h"
#include "catalog/pg_type.h"
#include "executor/executor.h"
#include "executor/functions.h"
#include "funcapi.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/multibitmapset.h"
#include "nodes/nodeFuncs.h"
#include "nodes/subscripting.h"
#include "nodes/supportnodes.h"
#include "optimizer/clauses.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/plancat.h"
#include "optimizer/planmain.h"
#include "parser/analyze.h"
#include "parser/parse_coerce.h"
#include "parser/parse_collate.h"
#include "parser/parse_func.h"
#include "parser/parse_oper.h"
#include "parser/parsetree.h"
#include "rewrite/rewriteHandler.h"
#include "rewrite/rewriteManip.h"
#include "tcop/tcopprot.h"
#include "utils/acl.h"
#include "utils/builtins.h"
#include "utils/datum.h"
#include "utils/fmgroids.h"
#include "utils/json.h"
#include "utils/jsonb.h"
#include "utils/jsonpath.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"
#include "utils/rel.h"
#include "utils/syscache.h"
#include "utils/typcache.h"

typedef struct
{
	ParamListInfo boundParams;
	PlannerInfo *root;
	List	   *active_fns;
	Node	   *case_val;
	bool		estimate;
} eval_const_expressions_context;

typedef struct
{
	int			nargs;
	List	   *args;
	int		   *usecounts;
} substitute_actual_parameters_context;

typedef struct
{
	int			nargs;
	List	   *args;
	int			sublevels_up;
} substitute_actual_parameters_in_from_context;

typedef struct
{
	char	   *proname;
	char	   *prosrc;
} inline_error_callback_arg;

typedef struct
{
	char		max_hazard;		/* 迄今为止发现的最严重 proparallel 风险 */
	char		max_interesting;	/* 需要关注的最严重 proparallel 风险 */
	List	   *safe_param_ids; /* 视为安全的 PARAM_EXEC Param ID */
} max_parallel_hazard_context;

/*
 * expression_has_grouping_conflict 的遍历器上下文。get_eqop 是一个回调，
 * 返回用于分组的相等操作符。cb_context 对遍历器不透明，原样转发给
 * get_eqop。case_var 是所遍历的简单 CASE 中 CaseTestExpr 所代表的 Var，
 * 如果没有则为 NULL。
 */
typedef struct
{
	grouping_eqop_callback get_eqop;
	void	   *cb_context;
	Var		   *case_var;
} grouping_walker_ctx;

static bool contain_agg_clause_walker(Node *node, void *context);
static bool find_window_functions_walker(Node *node, WindowFuncLists *lists);
static bool contain_subplans_walker(Node *node, void *context);
static bool contain_mutable_functions_walker(Node *node, void *context);
static bool xmlexpr_is_immutable(XmlExpr *xexpr);
static bool contain_volatile_functions_walker(Node *node, void *context);
static bool contain_volatile_functions_not_nextval_walker(Node *node, void *context);
static bool max_parallel_hazard_walker(Node *node,
									   max_parallel_hazard_context *context);
static bool contain_nonstrict_functions_walker(Node *node, void *context);
static bool contain_exec_param_walker(Node *node, List *param_ids);
static bool contain_context_dependent_node(Node *clause);
static bool contain_context_dependent_node_walker(Node *node, int *flags);
static bool contain_leaked_vars_walker(Node *node, void *context);
static Relids find_nonnullable_rels_walker(Node *node, bool top_level);
static List *find_nonnullable_vars_walker(Node *node, bool top_level);
static void find_subquery_safe_quals(Node *jtnode, List **safe_quals);
static bool is_strict_saop(ScalarArrayOpExpr *expr, bool falseOK);
static bool convert_saop_to_hashed_saop_walker(Node *node, void *context);
static bool grouping_conflict_walker(Node *node, grouping_walker_ctx *ctx);
static bool grouping_check_operands(Oid opno, Oid inputcollid,
									List *args, grouping_walker_ctx *ctx);
static bool grouping_check_operand(Node *arg, Oid opno, Oid inputcollid,
								   grouping_walker_ctx *ctx);
static Node *eval_const_expressions_mutator(Node *node,
											eval_const_expressions_context *context);
static bool contain_non_const_walker(Node *node, void *context);
static bool ece_function_is_safe(Oid funcid,
								 eval_const_expressions_context *context);
static List *simplify_or_arguments(List *args,
								   eval_const_expressions_context *context,
								   bool *haveNull, bool *forceTrue);
static List *simplify_and_arguments(List *args,
									eval_const_expressions_context *context,
									bool *haveNull, bool *forceFalse);
static Node *simplify_boolean_equality(Oid opno, List *args);
static Expr *simplify_function(Oid funcid,
							   Oid result_type, int32 result_typmod,
							   Oid result_collid, Oid input_collid, List **args_p,
							   bool funcvariadic, bool process_args, bool allow_non_const,
							   eval_const_expressions_context *context);
static Node *simplify_aggref(Aggref *aggref,
							 eval_const_expressions_context *context);
static List *reorder_function_arguments(List *args, int pronargs,
										HeapTuple func_tuple);
static List *add_function_defaults(List *args, int pronargs,
								   HeapTuple func_tuple);
static List *fetch_function_defaults(HeapTuple func_tuple);
static void recheck_cast_function_args(List *args, Oid result_type,
									   Oid *proargtypes, int pronargs,
									   HeapTuple func_tuple);
static Expr *evaluate_function(Oid funcid, Oid result_type, int32 result_typmod,
							   Oid result_collid, Oid input_collid, List *args,
							   bool funcvariadic,
							   HeapTuple func_tuple,
							   eval_const_expressions_context *context);
static Expr *inline_function(Oid funcid, Oid result_type, Oid result_collid,
							 Oid input_collid, List *args,
							 bool funcvariadic,
							 HeapTuple func_tuple,
							 eval_const_expressions_context *context);
static Node *substitute_actual_parameters(Node *expr, int nargs, List *args,
										  int *usecounts);
static Node *substitute_actual_parameters_mutator(Node *node,
												  substitute_actual_parameters_context *context);
static void sql_inline_error_callback(void *arg);
static Query *inline_sql_function_in_from(PlannerInfo *root,
										  RangeTblFunction *rtfunc,
										  FuncExpr *fexpr,
										  HeapTuple func_tuple,
										  Form_pg_proc funcform,
										  const char *src);
static Query *substitute_actual_parameters_in_from(Query *expr,
												   int nargs, List *args);
static Node *substitute_actual_parameters_in_from_mutator(Node *node,
														  substitute_actual_parameters_in_from_context *context);
static bool pull_paramids_walker(Node *node, Bitmapset **context);


/*****************************************************************************
 * 		聚合函数子句操作
 *****************************************************************************/

/*
 * contain_agg_clause
 * 	  递归搜索子句中的 Aggref/GroupingFunc 节点。
 *
 * 	  如果找到任何聚合则返回 true。
 *
 * 此函数不会下降到子查询内部，因此只应在 sublink 归约为 subplan 之后，
 * 或在已知没有子查询的上下文中使用。也不能存在外层聚合引用。
 *
 * （如果需要类似功能但又需要能够处理子查询，请参见 rewriteManip.c 的
 * contain_aggs_of_level()。）
 */
bool
contain_agg_clause(Node *clause)
{
	return contain_agg_clause_walker(clause, NULL);
}

static bool
contain_agg_clause_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Aggref))
	{
		Assert(((Aggref *) node)->agglevelsup == 0);
		return true;			/* 中止树遍历并返回 true */
	}
	if (IsA(node, GroupingFunc))
	{
		Assert(((GroupingFunc *) node)->agglevelsup == 0);
		return true;			/* 中止树遍历并返回 true */
	}
	Assert(!IsA(node, SubLink));
	return expression_tree_walker(node, contain_agg_clause_walker, context);
}

/*****************************************************************************
 * 		窗口函数子句操作
 *****************************************************************************/

/*
 * contain_window_function
 * 	  递归搜索子句中的 WindowFunc 节点。
 *
 * 由于窗口函数没有层级字段，而是硬编码关联到当前查询层级，因此该函数与
 * rewriteManip.c 中的函数完全相同。
 */
bool
contain_window_function(Node *clause)
{
	return contain_windowfuncs(clause);
}

/*
 * find_window_functions
 * 	  定位表达式树中的所有 WindowFunc 节点，并按 winref ID 编号组织它们。
 *
 * 调用方必须提供树中预期 winref ID 的上界。
 */
WindowFuncLists *
find_window_functions(Node *clause, Index maxWinRef)
{
	WindowFuncLists *lists = palloc_object(WindowFuncLists);

	lists->numWindowFuncs = 0;
	lists->maxWinRef = maxWinRef;
	lists->windowFuncs = (List **) palloc0((maxWinRef + 1) * sizeof(List *));
	(void) find_window_functions_walker(clause, lists);
	return lists;
}

static bool
find_window_functions_walker(Node *node, WindowFuncLists *lists)
{
	if (node == NULL)
		return false;
	if (IsA(node, WindowFunc))
	{
		WindowFunc *wfunc = (WindowFunc *) node;

		/* winref 是无符号数，因此单边测试即可 */
		if (wfunc->winref > lists->maxWinRef)
			elog(ERROR, "WindowFunc contains out-of-range winref %u",
				 wfunc->winref);

		lists->windowFuncs[wfunc->winref] =
			lappend(lists->windowFuncs[wfunc->winref], wfunc);
		lists->numWindowFuncs++;

		/*
		 * 我们假定解析器已检查参数或过滤子句中不含窗口函数。因此无需递归进入
		 * 它们。（如果解析器或规划器在这一点上出了错，执行器仍会捕获该错误；
		 * 见 ExecInitExpr。）
		 */
		return false;
	}
	Assert(!IsA(node, SubLink));
	return expression_tree_walker(node, find_window_functions_walker, lists);
}


/*****************************************************************************
 * 		对返回集合之表达式的支持
 *****************************************************************************/

/*
 * expression_returns_set_rows
 * 	  估算返回集合的表达式所返回的行数。如果不是返回集合的表达式，
 * 	  则结果为 1。
 *
 * 我们只应检查顶层函数或操作符；过去需要递归，但现在不再需要。
 * （即使函数的输入中还有更多 SRF，它们的乘数也会单独计入。）
 *
 * 注意：请与 nodes/nodeFuncs.c 中的 expression_returns_set() 保持同步。
 */
double
expression_returns_set_rows(PlannerInfo *root, Node *clause)
{
	if (clause == NULL)
		return 1.0;
	if (IsA(clause, FuncExpr))
	{
		FuncExpr   *expr = (FuncExpr *) clause;

		if (expr->funcretset)
			return clamp_row_est(get_function_rows(root, expr->funcid, clause));
	}
	if (IsA(clause, OpExpr))
	{
		OpExpr	   *expr = (OpExpr *) clause;

		if (expr->opretset)
		{
			set_opfuncid(expr);
			return clamp_row_est(get_function_rows(root, expr->opfuncid, clause));
		}
	}
	return 1.0;
}


/*****************************************************************************
 * 		子计划子句操作
 *****************************************************************************/

/*
 * contain_subplans
 * 	  递归搜索子句中的子计划节点。
 *
 * 如果看到 SubLink 节点，则返回 true。这只在表达式树尚未经 subselect.c
 * 转换时才可能发生。我们不知道该节点最终会生成真正的子计划还是初始化
 * 计划，但我们做出保守假设，认为它会是一个子计划。
 *
 * 如果找到任何子计划，则返回 true。
 */
bool
contain_subplans(Node *clause)
{
	return contain_subplans_walker(clause, NULL);
}

static bool
contain_subplans_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, SubPlan) ||
		IsA(node, AlternativeSubPlan) ||
		IsA(node, SubLink))
		return true;			/* 中止树遍历并返回 true */
	return expression_tree_walker(node, contain_subplans_walker, context);
}


/*****************************************************************************
 * 		检查子句中是否包含可变函数
 *****************************************************************************/

/*
 * contain_mutable_functions
 * 	  递归搜索子句中的可变函数。
 *
 * 如果找到任何可变函数（或由可变函数实现的操作符），则返回 true。
 * 需要该测试是为了避免我们错误地把诸如 "WHERE random() < 0.5" 的条件
 * 当作常量过滤条件处理。
 *
 * 此函数只对经过表达式预处理的子句给出正确答案。规划器外部的调用方
 * 通常应改用 contain_mutable_functions_after_planning()，原因见该处
 * 注释。
 *
 * 我们会递归查看 Query 节点（即 SubLink 子查询），但不会进入 SubPlan。
 * 参见 contain_volatile_functions() 的注释。
 */
bool
contain_mutable_functions(Node *clause)
{
	return contain_mutable_functions_walker(clause, NULL);
}

static bool
contain_mutable_functions_checker(Oid func_id, void *context)
{
	return (func_volatile(func_id) != PROVOLATILE_IMMUTABLE);
}

static bool
contain_mutable_functions_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;
	/* 检查节点本身中的可变函数 */
	if (check_functions_in_node(node, contain_mutable_functions_checker,
								context))
		return true;

	if (IsA(node, JsonConstructorExpr))
	{
		const JsonConstructorExpr *ctor = (JsonConstructorExpr *) node;
		ListCell   *lc;
		bool		is_jsonb;

		is_jsonb = ctor->returning->format->format_type == JS_FORMAT_JSONB;

		/*
		 * 专门检查 argument_type => json[b] 转换。下面我们仍会递归检查 "args"，
		 * 但在此处我们想专门检查发出的子句是否会因例如 TimeZone 而无法保持
		 * 不可变（immutable）。
		 */
		foreach(lc, ctor->args)
		{
			Oid			typid = exprType(lfirst(lc));

			if (is_jsonb ?
				!to_jsonb_is_immutable(typid) :
				!to_json_is_immutable(typid))
				return true;
		}

		/* 检查所有子节点 */
	}

	if (IsA(node, JsonExpr))
	{
		JsonExpr   *jexpr = castNode(JsonExpr, node);
		Const	   *cnst;

		if (!IsA(jexpr->path_spec, Const))
			return true;

		cnst = castNode(Const, jexpr->path_spec);

		Assert(cnst->consttype == JSONPATHOID);
		if (cnst->constisnull)
			return false;

		if (jspIsMutable(DatumGetJsonPathP(cnst->constvalue),
						 jexpr->passing_names, jexpr->passing_values))
			return true;
	}

	if (IsA(node, SQLValueFunction))
	{
		/* SQLValueFunction 的所有变体都是稳定（stable）的 */
		return true;
	}

	if (IsA(node, XmlExpr))
	{
		/* XmlExpr 的某些变体仅是稳定（stable）的 */
		if (!xmlexpr_is_immutable((XmlExpr *) node))
			return true;
	}

	if (IsA(node, NextValueExpr))
	{
		/* NextValueExpr 是易变（volatile）的 */
		return true;
	}

	/*
	 * 将 MinMaxExpr 视为不可变应该是安全的，因为它依赖于非跨类型的 btree
	 * 比较函数，而这类函数应当始终是不可变的。将 CoerceToDomain 视为不可变
	 * 则完全是危险的，但历史上我们一直这么做，改动它引发的问题可能比解决的
	 * 还多。实际上，如果你有非不可变的域约束，无论如何都会遇到麻烦。
	 */

	/* 递归检查参数 */
	if (IsA(node, Query))
	{
		/* 递归进入子查询 */
		return query_tree_walker((Query *) node,
								 contain_mutable_functions_walker,
								 context, 0);
	}
	return expression_tree_walker(node, contain_mutable_functions_walker,
								  context);
}

/*
 * xmlexpr_is_immutable
 * 	  如果该 XmlExpr 节点代表不可变处理（仅考虑节点本身，不考虑其参数），
 * 	  则返回 true
 */
static bool
xmlexpr_is_immutable(XmlExpr *xexpr)
{
	switch (xexpr->op)
	{
		case IS_XMLCONCAT:
		case IS_XMLPARSE:
		case IS_XMLPI:
		case IS_XMLROOT:
		case IS_XMLSERIALIZE:
		case IS_DOCUMENT:
			/* 这些变体以自包含方式操作 XML 文本 */
			return true;

		case IS_XMLELEMENT:
		case IS_XMLFOREST:

			/*
			 * 这些变体为各种数据类型调用 I/O 转换函数，并且还有各种特殊规则，因此
			 * 在某些情况下它们仅是稳定（stable）的。原则上我们可以精确分析它们的
			 * 行为，但让这类代码与实际实现保持同步的维护风险似乎得不偿失。
			 */
			return false;

			/* 此处有意不设 default: 分支 */
	}
	/* 不应执行到此处，但万一到了，返回 "非不可变" */
	return false;
}

/*
 * contain_mutable_functions_after_planning
 * 	  测试给定表达式是否包含可变函数。
 *
 * 这是 contain_mutable_functions() 的包装器，可安全地在规划器外部使用。
 * 区别在于它会先让表达式经过 expression_planner()。我们需要这样做的关键
 * 原因有两个：
 *
 * 第一，函数默认参数会被插入，而这可能影响易变性（想想 "default now()"）。
 *
 * 第二，可内联的函数会被内联，这可能让我们得出该函数实际上的易变性低于
 * 其标记值的结论。例如，多态函数必须按其在任意输入类型下最易变的行为来
 * 标记，但一旦内联该函数，我们可能就能得出对于当前正在处理的特定输入类型
 * 而言它没那么易变的结论。
 */
bool
contain_mutable_functions_after_planning(Expr *expr)
{
	/* 此处假定 expression_planner() 不会修改其输入 */
	expr = expression_planner(expr);

	/* 现在可以搜索非不可变函数了 */
	return contain_mutable_functions((Node *) expr);
}


/*****************************************************************************
 * 		检查子句中是否包含易变函数
 *****************************************************************************/

/*
 * contain_volatile_functions
 * 	  递归搜索子句中的易变（volatile）函数。
 *
 * 如果找到任何易变函数（或由易变函数实现的操作符），则返回 true。此测试
 * 可防止例如将易变表达式错误地转换为索引扫描过滤条件。
 *
 * 此函数只对经过表达式预处理的子句给出正确答案。规划器外部的调用方通常
 * 应改用 contain_volatile_functions_after_planning()，原因见该处注释。
 *
 * 我们会递归查看 Query 节点（即 SubLink 子查询），但不会进入 SubPlan。
 * 这有点奇怪，但是是有意为之的。如果我们查看的是 SubLink，很可能正在
 * 判定某个查询树变换是否安全，而其中包含的子查询应当影响该判定；例如，
 * 复制一个包含易变函数的子查询是不好的。然而，一旦进入已经有了 SubPlan
 * 的阶段，后续规划无需再考虑它们内部的易变性，因为执行器不会根据易变性
 * 改变 SubPlan 的求值规则。
 *
 * 对于某些节点类型（例如 RestrictInfo 和 PathTarget），我们会缓存是否
 * 找到了任何易变函数，并在以后对该节点的任何检查中重用该值。所有用于
 * 确定应将缓存值设为 VOLATILITY_NOVOLATILE 还是 VOLATILITY_VOLATILE 的
 * 逻辑都属于此函数。任何对这些节点作出可能改变本函数结果的修改的代码，
 * 都必须将缓存值重置为 VOLATILITY_UNKNOWN。这样，如果将来再次需要判定
 * 该节点是否包含任何易变函数，本函数就可以在下次调用时重新确定正确的值。
 */
bool
contain_volatile_functions(Node *clause)
{
	return contain_volatile_functions_walker(clause, NULL);
}

static bool
contain_volatile_functions_checker(Oid func_id, void *context)
{
	return (func_volatile(func_id) == PROVOLATILE_VOLATILE);
}

static bool
contain_volatile_functions_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;
	/* 检查节点本身中的易变函数 */
	if (check_functions_in_node(node, contain_volatile_functions_checker,
								context))
		return true;

	if (IsA(node, NextValueExpr))
	{
		/* NextValueExpr 是易变（volatile）的 */
		return true;
	}

	if (IsA(node, RestrictInfo))
	{
		RestrictInfo *rinfo = (RestrictInfo *) node;

		/*
		 * 对于 RestrictInfo，检查以前是否已经检查过它的易变性。如果检查过，就
		 * 可以直接使用缓存值而不必再检查一遍。否则，检查它并缓存是否发现了任何
		 * 易变函数。
		 */
		if (rinfo->has_volatile == VOLATILITY_NOVOLATILE)
			return false;
		else if (rinfo->has_volatile == VOLATILITY_VOLATILE)
			return true;
		else
		{
			bool		hasvolatile;

			hasvolatile = contain_volatile_functions_walker((Node *) rinfo->clause,
															context);
			if (hasvolatile)
				rinfo->has_volatile = VOLATILITY_VOLATILE;
			else
				rinfo->has_volatile = VOLATILITY_NOVOLATILE;

			return hasvolatile;
		}
	}

	if (IsA(node, PathTarget))
	{
		PathTarget *target = (PathTarget *) node;

		/*
		 * 我们也像上面处理 RestrictInfo 那样对 PathTarget 进行缓存。
		 */
		if (target->has_volatile_expr == VOLATILITY_NOVOLATILE)
			return false;
		else if (target->has_volatile_expr == VOLATILITY_VOLATILE)
			return true;
		else
		{
			bool		hasvolatile;

			hasvolatile = contain_volatile_functions_walker((Node *) target->exprs,
															context);

			if (hasvolatile)
				target->has_volatile_expr = VOLATILITY_VOLATILE;
			else
				target->has_volatile_expr = VOLATILITY_NOVOLATILE;

			return hasvolatile;
		}
	}

	/*
	 * 关于为何将 MinMaxExpr 和 CoerceToDomain 视为不可变，参见
	 * contain_mutable_functions_walker 中的注释。SQLValueFunction 是稳定的，
	 * XmlExpr 可能是不可变或稳定的，但绝不可能是易变的。因此它们在这里都不
	 * 值得关注。
	 */

	/* 递归检查参数 */
	if (IsA(node, Query))
	{
		/* 递归进入子查询 */
		return query_tree_walker((Query *) node,
								 contain_volatile_functions_walker,
								 context, 0);
	}
	return expression_tree_walker(node, contain_volatile_functions_walker,
								  context);
}

/*
 * contain_volatile_functions_after_planning
 * 	  测试给定表达式是否包含易变函数。
 *
 * 这是 contain_volatile_functions() 的包装器，可安全地在规划器外部使用。
 * 区别在于它会先让表达式经过 expression_planner()。我们需要这样做的关键
 * 原因有两个：
 *
 * 第一，函数默认参数会被插入，而这可能影响易变性（想想 "default random()"）。
 *
 * 第二，可内联的函数会被内联，这可能让我们得出该函数实际上的易变性低于
 * 其标记值的结论。例如，多态函数必须按其在任意输入类型下最易变的行为来
 * 标记，但一旦内联该函数，我们可能就能得出对于当前正在处理的特定输入类型
 * 而言它没那么易变的结论。
 */
bool
contain_volatile_functions_after_planning(Expr *expr)
{
	/* 此处假定 expression_planner() 不会修改其输入 */
	expr = expression_planner(expr);

	/* 现在可以搜索易变函数了 */
	return contain_volatile_functions((Node *) expr);
}

/*
 * 供 COPY 使用的 contain_volatile_functions() 专用版本：忽略 nextval()，
 * 但正常处理其他所有函数。
 */
bool
contain_volatile_functions_not_nextval(Node *clause)
{
	return contain_volatile_functions_not_nextval_walker(clause, NULL);
}

static bool
contain_volatile_functions_not_nextval_checker(Oid func_id, void *context)
{
	return (func_id != F_NEXTVAL &&
			func_volatile(func_id) == PROVOLATILE_VOLATILE);
}

static bool
contain_volatile_functions_not_nextval_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;
	/* 检查节点本身中的易变函数 */
	if (check_functions_in_node(node,
								contain_volatile_functions_not_nextval_checker,
								context))
		return true;

	/*
	 * 关于为何将 MinMaxExpr 和 CoerceToDomain 视为不可变，参见
	 * contain_mutable_functions_walker 中的注释。SQLValueFunction 是稳定的，
	 * XmlExpr 可能是不可变或稳定的，但绝不可能是易变的。因此它们在这里都不
	 * 值得关注。此外，既然我们有意忽略 nextval()，大概也应该忽略
	 * NextValueExpr。
	 */

	/* 递归检查参数 */
	if (IsA(node, Query))
	{
		/* 递归进入子查询 */
		return query_tree_walker((Query *) node,
								 contain_volatile_functions_not_nextval_walker,
								 context, 0);
	}
	return expression_tree_walker(node,
								  contain_volatile_functions_not_nextval_walker,
								  context);
}


/*****************************************************************************
 * 		检查查询中是否包含并行不安全和/或并行受限的构造
 *****************************************************************************/

/*
 * max_parallel_hazard
 * 		查找给定查询中最严重的并行风险级别
 *
 * 返回在给定解析树中能够找到的最严重的函数风险属性（按以下列表从先到后：
 * PROPARALLEL_UNSAFE、PROPARALLEL_RESTRICTED、PROPARALLEL_SAFE）。我们
 * 用它来判断该查询是否根本可以并行化。调用方还会将结果保存到
 * PlannerGlobal 中，以便后续在一切皆 SAFE 的常见情况下对查询树各部分的
 * 检查进行短路。
 */
char
max_parallel_hazard(Query *parse)
{
	max_parallel_hazard_context context;

	context.max_hazard = PROPARALLEL_SAFE;
	context.max_interesting = PROPARALLEL_UNSAFE;
	context.safe_param_ids = NIL;
	(void) max_parallel_hazard_walker((Node *) parse, &context);
	return context.max_hazard;
}

/*
 * is_parallel_safe
 * 		检测给定表达式是否仅包含并行安全函数
 *
 * root->glob->maxParallelHazard 此前必须已设置为对整个查询调用
 * max_parallel_hazard() 的结果。
 */
bool
is_parallel_safe(PlannerInfo *root, Node *node)
{
	max_parallel_hazard_context context;
	PlannerInfo *proot;
	ListCell   *l;

	/*
	 * 即使原始查询树不包含任何不安全内容，只要我们在规划期间生成了任何
	 * PARAM_EXEC Param，就需要搜索该表达式，因为它们是并行受限的，而该表达式
	 * 中可能包含其中一个。否则就无需查找。
	 */
	if (root->glob->maxParallelHazard == PROPARALLEL_SAFE &&
		root->glob->paramExecTypes == NIL)
		return true;
	/* 否则使用 max_parallel_hazard 的搜索逻辑，但在 RESTRICTED 处停止 */
	context.max_hazard = PROPARALLEL_SAFE;
	context.max_interesting = PROPARALLEL_RESTRICTED;
	context.safe_param_ids = NIL;

	/*
	 * 引用相同或父查询层级的参数被视为并行安全。其思路是我们在 Gather 或
	 * Gather Merge 节点处计算此类参数，并将它们的值传递给工作进程。
	 */
	for (proot = root; proot != NULL; proot = proot->parent_root)
	{
		foreach(l, proot->init_plans)
		{
			SubPlan    *initsubplan = (SubPlan *) lfirst(l);

			context.safe_param_ids = list_concat(context.safe_param_ids,
												 initsubplan->setParam);
		}
	}

	return !max_parallel_hazard_walker(node, &context);
}

/* 所有并行风险检查的核心逻辑 */
static bool
max_parallel_hazard_test(char proparallel, max_parallel_hazard_context *context)
{
	switch (proparallel)
	{
		case PROPARALLEL_SAFE:
			/* 这里没什么好看的，继续 */
			break;
		case PROPARALLEL_RESTRICTED:
			/* 将 max_hazard 提高到 RESTRICTED */
			Assert(context->max_hazard != PROPARALLEL_UNSAFE);
			context->max_hazard = proparallel;
			/* 如果我们不期望任何不安全函数，则结束 */
			if (context->max_interesting == proparallel)
				return true;
			break;
		case PROPARALLEL_UNSAFE:
			context->max_hazard = proparallel;
			/* 遇到第一个不安全构造时总是直接结束 */
			return true;
		default:
			elog(ERROR, "unrecognized proparallel value \"%c\"", proparallel);
			break;
	}
	return false;
}

/* check_functions_in_node 回调 */
static bool
max_parallel_hazard_checker(Oid func_id, void *context)
{
	return max_parallel_hazard_test(func_parallel(func_id),
									(max_parallel_hazard_context *) context);
}

static bool
max_parallel_hazard_walker(Node *node, max_parallel_hazard_context *context)
{
	if (node == NULL)
		return false;

	/* 检查节点本身中的风险函数 */
	if (check_functions_in_node(node, max_parallel_hazard_checker,
								context))
		return true;

	/*
	 * 将 MinMaxExpr 视为并行安全应该没问题，因为 btree 操作符类的支持函数
	 * 通常是并行安全的。XmlExpr 稍微可疑一些，但大概也能蒙混过关。我们偏于
	 * 谨慎地将 CoerceToDomain 视为并行受限。（注意：原则上这是错的，因为域
	 * 约束可能包含并行不安全函数；但有用的约束大概永远不会有那种东西，而假定
	 * 它们有会严重妨碍在存在域类型时使用并行查询。）SQLValueFunction 在所有
	 * 情况下都应当是安全的。NextValueExpr 是并行不安全的。
	 */
	if (IsA(node, CoerceToDomain))
	{
		if (max_parallel_hazard_test(PROPARALLEL_RESTRICTED, context))
			return true;
	}

	else if (IsA(node, NextValueExpr))
	{
		if (max_parallel_hazard_test(PROPARALLEL_UNSAFE, context))
			return true;
	}

	/*
	 * 将窗口函数视为并行受限，因为我们不确定输入行序是否完全确定，如果不确定，
	 * 窗口函数的输出在不同工作进程间可能会有所差异。（在某些情况下，例如窗口
	 * 帧按主键排序时，我们可以放宽这一限制。但目前似乎不值得为此投入额外精力。）
	 */
	else if (IsA(node, WindowFunc))
	{
		if (max_parallel_hazard_test(PROPARALLEL_RESTRICTED, context))
			return true;
	}

	/*
	 * 为方便调用方书写，穿透 RestrictInfo 查看其内部。
	 */
	else if (IsA(node, RestrictInfo))
	{
		RestrictInfo *rinfo = (RestrictInfo *) node;

		return max_parallel_hazard_walker((Node *) rinfo->clause, context);
	}

	/*
	 * 在 max_interesting == restricted 的扫描中，我们实在不应该看到 SubLink，
	 * 但如果真的看到了，就返回 true。
	 */
	else if (IsA(node, SubLink))
	{
		if (max_parallel_hazard_test(PROPARALLEL_RESTRICTED, context))
			return true;
	}

	/*
	 * 只有并行安全的 SubPlan 才能发送给工作进程。在 SubPlan 的 testexpr 内部，
	 * 代表该子计划输出列的 Param 可以被视为并行安全，因此在检查 testexpr 期间
	 * 临时将它们的 ID 添加到 safe_param_ids 列表中。
	 */
	else if (IsA(node, SubPlan))
	{
		SubPlan    *subplan = (SubPlan *) node;
		List	   *save_safe_param_ids;

		if (!subplan->parallel_safe &&
			max_parallel_hazard_test(PROPARALLEL_RESTRICTED, context))
			return true;
		save_safe_param_ids = context->safe_param_ids;
		context->safe_param_ids = list_concat_copy(context->safe_param_ids,
												   subplan->paramIds);
		if (max_parallel_hazard_walker(subplan->testexpr, context))
			return true;		/* 无需恢复 safe_param_ids */
		list_free(context->safe_param_ids);
		context->safe_param_ids = save_safe_param_ids;
		/* 还必须检查 args，但那里不做特殊的 Param 处理 */
		if (max_parallel_hazard_walker((Node *) subplan->args, context))
			return true;
		/* 不想正常递归，因此结束 */
		return false;
	}

	/*
	 * 目前我们也无法将 Param 传递给工作进程，因此它们也是并行受限的，除非
	 * 它们是 PARAM_EXTERN Param，或者是列在 safe_param_ids 中的 PARAM_EXEC
	 * Param —— 这意味着它们要么可以在工作进程内部生成，要么可以由主进程
	 * 计算后将其值传递给工作进程。
	 */
	else if (IsA(node, Param))
	{
		Param	   *param = (Param *) node;

		if (param->paramkind == PARAM_EXTERN)
			return false;

		if (param->paramkind != PARAM_EXEC ||
			!list_member_int(context->safe_param_ids, param->paramid))
		{
			if (max_parallel_hazard_test(PROPARALLEL_RESTRICTED, context))
				return true;
		}
		return false;			/* 没有可递归的内容 */
	}

	/*
	 * 当首次在完全未规划的树上被调用时，我们必须递归进入子查询，以便定位树中
	 * 任意位置的并行不安全构造。
	 */
	else if (IsA(node, Query))
	{
		Query	   *query = (Query *) node;

		/* SELECT FOR UPDATE/SHARE 必须被视为不安全 */
		if (query->rowMarks != NULL)
		{
			context->max_hazard = PROPARALLEL_UNSAFE;
			return true;
		}

		/* 递归进入子查询 */
		return query_tree_walker(query,
								 max_parallel_hazard_walker,
								 context, 0);
	}

	/* 递归检查参数 */
	return expression_tree_walker(node,
								  max_parallel_hazard_walker,
								  context);
}


/*****************************************************************************
 * 		检查子句中是否包含非严格函数
 *****************************************************************************/

/*
 * contain_nonstrict_functions
 * 	  递归搜索子句中的非严格（nonstrict）函数。
 *
 * 如果找到任何非严格构造 —— 即任何在 NULL 输入下可能产生非 NULL 输出的
 * 东西 —— 则返回 true。
 *
 * 这里的思路是：调用方已经确认表达式包含一个或多个 Var 或 Param 节点
 * （视调用方需求而定），现在希望证明只要这些输入中的任何一个为 NULL，
 * 表达式结果就必定为 NULL。如果我们返回 false，则证明成功。
 */
bool
contain_nonstrict_functions(Node *clause)
{
	return contain_nonstrict_functions_walker(clause, NULL);
}

static bool
contain_nonstrict_functions_checker(Oid func_id, void *context)
{
	return !func_strict(func_id);
}

static bool
contain_nonstrict_functions_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Aggref))
	{
		/* 聚合函数在 NULL 输入下可能返回非 NULL */
		return true;
	}
	else if (IsA(node, GroupingFunc))
	{
		/*
		 * GroupingFunc 不会对其参数求值，因此必须被视为非严格（nonstrict）。
		 */
		return true;
	}
	else if (IsA(node, WindowFunc))
	{
		/* 窗口函数在 NULL 输入下可能返回非 NULL */
		return true;
	}
	else if (IsA(node, SubscriptingRef))
	{
		SubscriptingRef *sbsref = (SubscriptingRef *) node;
		const SubscriptRoutines *sbsroutines;

		/* 下标赋值始终被假定为非严格 */
		if (sbsref->refassgnexpr != NULL)
			return true;
		/* 否则我们必须查找下标支持方法 */
		sbsroutines = getSubscriptingRoutines(sbsref->refcontainertype, NULL);
		if (!(sbsroutines && sbsroutines->fetch_strict))
			return true;
		/* else fall through to check args */
	}
	else if (IsA(node, DistinctExpr))
	{
		/* IS DISTINCT FROM 本质上是非严格的 */
		return true;
	}
	else if (IsA(node, NullIfExpr))
	{
		/* NULLIF 本质上是非严格的 */
		return true;
	}
	else if (IsA(node, ScalarArrayOpExpr))
	{
		ScalarArrayOpExpr *expr = (ScalarArrayOpExpr *) node;

		if (!is_strict_saop(expr, false))
			return true;
		/* else fall through to check args */
	}
	else if (IsA(node, BoolExpr))
	{
		BoolExpr   *expr = (BoolExpr *) node;

		switch (expr->boolop)
		{
			case AND_EXPR:
			case OR_EXPR:
				/* AND、OR 本质上是非严格的 */
				return true;
			default:
				break;
		}
	}
	else if (IsA(node, SubLink))
	{
		/* 在某些情况下 sublink 可能是严格的，但一般不是 */
		return true;
	}
	else if (IsA(node, SubPlan))
		return true;
	else if (IsA(node, AlternativeSubPlan))
		return true;
	else if (IsA(node, FieldStore))
		return true;
	else if (IsA(node, CoerceViaIO))
	{
		/*
		 * 无论 I/O 函数是否严格，CoerceViaIO 都是严格的，因此我们应跳过
		 * check_functions_in_node() 并直接往下继续检查参数。
		 */
	}
	else if (IsA(node, ArrayCoerceExpr))
	{
		/*
		 * 无论逐元素表达式是什么，ArrayCoerceExpr 在数组级别都是严格的；因此
		 * 我们应忽略 elemexpr，仅递归进入 arg。
		 */
		return contain_nonstrict_functions_walker((Node *) ((ArrayCoerceExpr *) node)->arg,
												  context);
	}
	else if (IsA(node, CaseExpr))
		return true;
	else if (IsA(node, ArrayExpr))
		return true;
	else if (IsA(node, RowExpr))
		return true;
	else if (IsA(node, RowCompareExpr))
		return true;
	else if (IsA(node, CoalesceExpr))
		return true;
	else if (IsA(node, MinMaxExpr))
		return true;
	else if (IsA(node, XmlExpr))
		return true;
	else if (IsA(node, NullTest))
		return true;
	else if (IsA(node, BooleanTest))
		return true;
	else if (IsA(node, JsonConstructorExpr))
		return true;
	else
	{
		/* 检查其他包含函数的节点 */
		if (check_functions_in_node(node, contain_nonstrict_functions_checker,
									context))
			return true;
	}

	return expression_tree_walker(node, contain_nonstrict_functions_walker,
								  context);
}

/*****************************************************************************
 * 		检查子句中的 Param
 *****************************************************************************/

/*
 * contain_exec_param
 * 	  递归搜索子句中的 PARAM_EXEC Param。
 *
 * 如果子句包含任何 paramid 出现在给定 Param ID 列表中的 PARAM_EXEC Param，
 * 则返回 true。不会下降到子查询内部！
 */
bool
contain_exec_param(Node *clause, List *param_ids)
{
	return contain_exec_param_walker(clause, param_ids);
}

static bool
contain_exec_param_walker(Node *node, List *param_ids)
{
	if (node == NULL)
		return false;
	if (IsA(node, Param))
	{
		Param	   *p = (Param *) node;

		if (p->paramkind == PARAM_EXEC &&
			list_member_int(param_ids, p->paramid))
			return true;
	}
	return expression_tree_walker(node, contain_exec_param_walker, param_ids);
}

/*****************************************************************************
 * 		检查子句中的上下文相关节点
 *****************************************************************************/

/*
 * contain_context_dependent_node
 * 	  递归搜索子句中的上下文相关节点。
 *
 * CaseTestExpr 节点必须直接出现在对应的 CaseExpr 内，而不能嵌套在另一个
 * CaseExpr 内，否则它们会看到错误的测试值。如果一个 CaseTestExpr "裸露"
 * 出现在 SQL 函数的参数中，我们就不能内联该 SQL 函数，以免造成这种情况。
 * 对于在 ArrayCoerceExpr 的 elemexpr 或 JsonConstructorExpr 的 coercion 中
 * 使用的 CaseTestExpr 也是如此。
 *
 * 如果域 CHECK 表达式可以被内联到更大的表达式中，CoerceToDomainValue 也会有
 * 同样的问题，但目前这是不可能的。不过将来也许会允许，或者可能会发明出有
 * 类似问题的其他节点类型。因此给这个函数起一个通用名称，并将递归状态设计为
 * 允许多个标志位。
 */
static bool
contain_context_dependent_node(Node *clause)
{
	int			flags = 0;

	return contain_context_dependent_node_walker(clause, &flags);
}

#define CCDN_CASETESTEXPR_OK	0x0001	/* 此处允许 CaseTestExpr 吗？ */

static bool
contain_context_dependent_node_walker(Node *node, int *flags)
{
	if (node == NULL)
		return false;
	if (IsA(node, CaseTestExpr))
		return !(*flags & CCDN_CASETESTEXPR_OK);
	else if (IsA(node, CaseExpr))
	{
		CaseExpr   *caseexpr = (CaseExpr *) node;

		/*
		 * 如果此 CASE 没有测试表达式，它就不会创建应当出现 CaseTestExpr 的上下文，
		 * 因此直接往下继续，将其视为通用表达式节点。
		 */
		if (caseexpr->arg)
		{
			int			save_flags = *flags;
			bool		res;

			/*
			 * 注意：原则上我们可以区分 CASE 构造的各个子部分，只为其中一部分设置标志位，
			 * 因为我们只期望 CaseTestExpr 出现在 CaseWhen 节点的 "expr" 子树中。但这似乎
			 * 实在不值得多写代码。如果 CASE 的其他位置存在任何裸露的 CaseTestExpr，那说明
			 * 本来就已经出问题了。
			 */
			*flags |= CCDN_CASETESTEXPR_OK;
			res = expression_tree_walker(node,
										 contain_context_dependent_node_walker,
										 flags);
			*flags = save_flags;
			return res;
		}
	}
	else if (IsA(node, ArrayCoerceExpr))
	{
		ArrayCoerceExpr *ac = (ArrayCoerceExpr *) node;
		int			save_flags;
		bool		res;

		/* 检查数组表达式 */
		if (contain_context_dependent_node_walker((Node *) ac->arg, flags))
			return true;

		/* 检查允许包含 CaseTestExpr 的 elemexpr */
		save_flags = *flags;
		*flags |= CCDN_CASETESTEXPR_OK;
		res = contain_context_dependent_node_walker((Node *) ac->elemexpr,
													flags);
		*flags = save_flags;
		return res;
	}
	else if (IsA(node, JsonConstructorExpr))
	{
		JsonConstructorExpr *jce = (JsonConstructorExpr *) node;
		int			save_flags;
		bool		res;

		/* 检查 args 和 func 表达式 */
		if (contain_context_dependent_node_walker((Node *) jce->args, flags))
			return true;
		if (contain_context_dependent_node_walker((Node *) jce->func, flags))
			return true;

		/* 检查允许包含 CaseTestExpr 的 coercion */
		save_flags = *flags;
		*flags |= CCDN_CASETESTEXPR_OK;
		res = contain_context_dependent_node_walker((Node *) jce->coercion,
													flags);
		*flags = save_flags;
		return res;
	}
	return expression_tree_walker(node, contain_context_dependent_node_walker,
								  flags);
}

/*****************************************************************************
 * 		  检查子句中是否包含传递给非防泄漏（non-leakproof）函数的 Var
 *****************************************************************************/

/*
 * contain_leaked_vars
 * 		递归扫描子句，检查是否包含作为参数传递给可能泄漏数据（leaky）之
 * 		函数的任何 Var 节点（当前查询层级）。
 *
 * 如果子句包含任何非防泄漏函数且向其传递了当前查询层级的 Var 节点，从而
 * 可能泄漏数据，则返回 true。此类子句必须在所有更低层的安全屏障子句之后
 * 应用。
 */
bool
contain_leaked_vars(Node *clause)
{
	return contain_leaked_vars_walker(clause, NULL);
}

static bool
contain_leaked_vars_checker(Oid func_id, void *context)
{
	return !get_func_leakproof(func_id);
}

static bool
contain_leaked_vars_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;

	switch (nodeTag(node))
	{
		case T_Var:
		case T_Const:
		case T_Param:
		case T_ArrayExpr:
		case T_FieldSelect:
		case T_FieldStore:
		case T_NamedArgExpr:
		case T_BoolExpr:
		case T_RelabelType:
		case T_CollateExpr:
		case T_CaseExpr:
		case T_CaseTestExpr:
		case T_RowExpr:
		case T_SQLValueFunction:
		case T_NullTest:
		case T_BooleanTest:
		case T_NextValueExpr:
		case T_ReturningExpr:
		case T_List:

			/*
			 * 我们知道这些节点类型不包含函数调用；但节点树更下方的内容可能会包含。
			 */
			break;

		case T_FuncExpr:
		case T_OpExpr:
		case T_DistinctExpr:
		case T_NullIfExpr:
		case T_ScalarArrayOpExpr:
		case T_CoerceViaIO:
		case T_ArrayCoerceExpr:

			/*
			 * 如果节点包含可能泄漏数据的函数调用，且其下方存在任何 Var，则拒绝。
			 */
			if (check_functions_in_node(node, contain_leaked_vars_checker,
										context) &&
				contain_var_clause(node))
				return true;
			break;

		case T_SubscriptingRef:
			{
				SubscriptingRef *sbsref = (SubscriptingRef *) node;
				const SubscriptRoutines *sbsroutines;

				/* 查询下标支持方法信息 */
				sbsroutines = getSubscriptingRoutines(sbsref->refcontainertype,
													  NULL);
				if (!sbsroutines ||
					!(sbsref->refassgnexpr != NULL ?
					  sbsroutines->store_leakproof :
					  sbsroutines->fetch_leakproof))
				{
					/* 节点可能泄漏数据，因此如果包含 Var 则拒绝 */
					if (contain_var_clause(node))
						return true;
				}
			}
			break;

		case T_RowCompareExpr:
			{
				/*
				 * 此处值得特殊处理，因为一个可能泄漏数据的比较函数只会危及一对行元素，
				 * 而这对元素可能不包含 Var，其他元素却可能包含。
				 */
				RowCompareExpr *rcexpr = (RowCompareExpr *) node;
				ListCell   *opid;
				ListCell   *larg;
				ListCell   *rarg;

				forthree(opid, rcexpr->opnos,
						 larg, rcexpr->largs,
						 rarg, rcexpr->rargs)
				{
					Oid			funcid = get_opcode(lfirst_oid(opid));

					if (!get_func_leakproof(funcid) &&
						(contain_var_clause((Node *) lfirst(larg)) ||
						 contain_var_clause((Node *) lfirst(rarg))))
						return true;
				}
			}
			break;

		case T_MinMaxExpr:
			{
				/*
				 * 如果 MinMaxExpr 调用的比较函数是防泄漏（leakproof）的，则它也是防泄漏的。
				 */
				MinMaxExpr *minmaxexpr = (MinMaxExpr *) node;
				TypeCacheEntry *typentry;
				bool		leakproof;

				/* 查找该数据类型的 btree 比较函数 */
				typentry = lookup_type_cache(minmaxexpr->minmaxtype,
											 TYPECACHE_CMP_PROC);
				if (OidIsValid(typentry->cmp_proc))
					leakproof = get_func_leakproof(typentry->cmp_proc);
				else
				{
					/*
					 * 执行器会抛出错误，但此处我们只是将缺失的函数视为可能泄漏数据。
					 */
					leakproof = false;
				}

				if (!leakproof &&
					contain_var_clause((Node *) minmaxexpr->args))
					return true;
			}
			break;

		case T_CurrentOfExpr:

			/*
			 * WHERE CURRENT OF 不包含可能泄漏数据的函数调用。此外，必须将其视为
			 * 非泄漏的，因为当存在 CURRENT OF 时规划器必须始终生成 TID 扫描
			 * -- 参见 cost_tidscan。
			 */
			return false;

		default:

			/*
			 * 如果我们无法识别节点标签，则假定它可能泄漏数据。这可防止在有人新增
			 * 一种能够调用函数的节点类型时出现意外的安全漏洞。
			 */
			return true;
	}
	return expression_tree_walker(node, contain_leaked_vars_walker,
								  context);
}

/*****************************************************************************
 * 		  可空性分析
 *****************************************************************************/

/*
 * find_nonnullable_rels
 * 		确定哪些基本关系被给定子句强制为非空。
 *
 * 返回在子句中以如下方式被引用的全部 Relid 的集合：如果这些 Relid 中的
 * 任何一个为全 NULL 行，该子句就不可能返回 TRUE。（偏于保守是可以接受
 * 的；因此这里的分析比较简单。）
 *
 * 这里的语义与 contain_nonstrict_functions 有细微差别：那个函数关心的是
 * 任意表达式产生的 NULL 结果，而此处我们假设输入是布尔表达式，并希望判断
 * NULL 输入是否可证明导致 FALSE 或 NULL 结果。我们预期表达式已经过 AND/OR
 * 展平并转换为隐式 AND 格式。
 *
 * 注意：此函数在很大程度上与 find_nonnullable_vars() 重复。不将此函数
 * 简化为对 find_nonnullable_vars() 的薄包装器的原因在于，所测试的条件确实
 * 不同：像 "t1.v1 IS NOT NULL OR t1.v2 IS NOT NULL" 这样的子句不能证明
 * v1 或 v2 不能为 NULL，但它确实证明了 t1 整行不可能全为 NULL。此外，
 * PHV 的行为也不同。
 *
 * 在扫描顶层 AND/OR 结构时 top_level 为 true；此时证明结果为 FALSE 或
 * NULL 就足够了。当我们下降到 NOT 或严格函数下方时 top_level 为 false：
 * 此时我们必须能够证明该子表达式的结果变为 NULL。
 *
 * 我们不在这里使用 expression_tree_walker，因为不想穿透太多节点类型；
 * 只穿透那些能确保为严格的节点。
 */
Relids
find_nonnullable_rels(Node *clause)
{
	return find_nonnullable_rels_walker(clause, true);
}

static Relids
find_nonnullable_rels_walker(Node *node, bool top_level)
{
	Relids		result = NULL;
	ListCell   *l;

	if (node == NULL)
		return NULL;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		if (var->varlevelsup == 0)
			result = bms_make_singleton(var->varno);
	}
	else if (IsA(node, List))
	{
		/*
		 * 在顶层，我们检查的是隐式 AND 列表：如果其中任一分支产生 FALSE 或 NULL，
		 * 结果就是 FALSE 或 NULL。如果不在顶层，我们检查的是严格函数的参数：如果
		 * 其中任一参数产生 NULL，函数结果必然为 NULL。因此在两种情况下，非空关系
		 * 的集合都是各分支中发现集合的并集，且我们原样向下传递 top_level 标志。
		 */
		foreach(l, (List *) node)
		{
			result = bms_join(result,
							  find_nonnullable_rels_walker(lfirst(l),
														   top_level));
		}
	}
	else if (IsA(node, FuncExpr))
	{
		FuncExpr   *expr = (FuncExpr *) node;

		if (func_strict(expr->funcid))
			result = find_nonnullable_rels_walker((Node *) expr->args, false);
	}
	else if (IsA(node, OpExpr))
	{
		OpExpr	   *expr = (OpExpr *) node;

		set_opfuncid(expr);
		if (func_strict(expr->opfuncid))
			result = find_nonnullable_rels_walker((Node *) expr->args, false);
	}
	else if (IsA(node, ScalarArrayOpExpr))
	{
		ScalarArrayOpExpr *expr = (ScalarArrayOpExpr *) node;

		if (is_strict_saop(expr, top_level))
			result = find_nonnullable_rels_walker((Node *) expr->args, false);
	}
	else if (IsA(node, BoolExpr))
	{
		BoolExpr   *expr = (BoolExpr *) node;

		switch (expr->boolop)
		{
			case AND_EXPR:
				/* 在顶层可以直接递归（进入 List 分支） */
				if (top_level)
				{
					result = find_nonnullable_rels_walker((Node *) expr->args,
														  top_level);
					break;
				}

				/*
				 * 在顶层之下，即使某个分支产生 NULL，结果也可能是 FALSE（因而不是 NULL）。
				 * 然而，如果*所有*分支都产生 NULL，那么结果就是 NULL，因此我们可以像处理
				 * OR 那样取非空关系集合的交集。直接贯通（fall through）以共享代码。
				 */
				pg_fallthrough;
			case OR_EXPR:

				/*
				 * 如果 OR 的所有分支都是严格的，那么 OR 就是严格的，因此我们可以取每个分支
				 * 的非空关系集合的交集。这对 top_level 的两个取值都适用。
				 */
				foreach(l, expr->args)
				{
					Relids		subresult;

					subresult = find_nonnullable_rels_walker(lfirst(l),
															 top_level);
					if (result == NULL) /* 首个子结果？ */
						result = subresult;
					else
						result = bms_int_members(result, subresult);

					/*
					 * 如果交集为空，就可以停止查找。这也为上面检查首个子结果的逻辑提供了
					 * 依据。
					 */
					if (bms_is_empty(result))
						break;
				}
				break;
			case NOT_EXPR:
				/* 如果参数为 NULL，NOT 将返回 NULL */
				result = find_nonnullable_rels_walker((Node *) expr->args,
													  false);
				break;
			default:
				elog(ERROR, "unrecognized boolop: %d", (int) expr->boolop);
				break;
		}
	}
	else if (IsA(node, RelabelType))
	{
		RelabelType *expr = (RelabelType *) node;

		result = find_nonnullable_rels_walker((Node *) expr->arg, top_level);
	}
	else if (IsA(node, CoerceViaIO))
	{
		/* 不确定这是否有用，但也没坏处 */
		CoerceViaIO *expr = (CoerceViaIO *) node;

		result = find_nonnullable_rels_walker((Node *) expr->arg, top_level);
	}
	else if (IsA(node, ArrayCoerceExpr))
	{
		/* ArrayCoerceExpr 在数组级别是严格的；忽略 elemexpr */
		ArrayCoerceExpr *expr = (ArrayCoerceExpr *) node;

		result = find_nonnullable_rels_walker((Node *) expr->arg, top_level);
	}
	else if (IsA(node, ConvertRowtypeExpr))
	{
		/* 不确定这是否有用，但也没坏处 */
		ConvertRowtypeExpr *expr = (ConvertRowtypeExpr *) node;

		result = find_nonnullable_rels_walker((Node *) expr->arg, top_level);
	}
	else if (IsA(node, CollateExpr))
	{
		CollateExpr *expr = (CollateExpr *) node;

		result = find_nonnullable_rels_walker((Node *) expr->arg, top_level);
	}
	else if (IsA(node, NullTest))
	{
		/* IS NOT NULL 可视为严格，但仅限顶层 */
		NullTest   *expr = (NullTest *) node;

		if (top_level && expr->nulltesttype == IS_NOT_NULL && !expr->argisrow)
			result = find_nonnullable_rels_walker((Node *) expr->arg, false);
	}
	else if (IsA(node, BooleanTest))
	{
		/* 拒绝 NULL 的布尔测试在顶层是严格的 */
		BooleanTest *expr = (BooleanTest *) node;

		if (top_level &&
			(expr->booltesttype == IS_TRUE ||
			 expr->booltesttype == IS_FALSE ||
			 expr->booltesttype == IS_NOT_UNKNOWN))
			result = find_nonnullable_rels_walker((Node *) expr->arg, false);
	}
	else if (IsA(node, SubPlan))
	{
		SubPlan    *splan = (SubPlan *) node;

		/*
		 * 对于某些类型的 SubPlan，我们可以从 testexpr（原始 SubLink 的 LHS）中的
		 * Var 推断严格性。
		 *
		 * 对于 ANY_SUBLINK，如果子查询产生零行，结果始终为 FALSE。如果子查询产生
		 * 多于一行，testexpr 的逐行结果会用 OR 语义组合。因此 ANY_SUBLINK 仅在
		 * 顶层可以是严格的，但在顶层它与 testexpr 一样严格。
		 *
		 * 对于 ROWCOMPARE_SUBLINK，如果子查询产生零行，结果始终为 NULL。否则，
		 * 结果与 testexpr 一样严格。因此无论 top_level 取何值我们都可以检查。
		 *
		 * 对于其他 sublink 类型，我们无法证明任何东西（特别注意，如果子查询为空，
		 * ALL_SUBLINK 将返回 TRUE）。
		 */
		if ((top_level && splan->subLinkType == ANY_SUBLINK) ||
			splan->subLinkType == ROWCOMPARE_SUBLINK)
			result = find_nonnullable_rels_walker(splan->testexpr, top_level);
	}
	else if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		/*
		 * 如果所包含的表达式强制任何关系非空，PHV 也是如此。
		 */
		result = find_nonnullable_rels_walker((Node *) phv->phexpr, top_level);

		/*
		 * 如果 PHV 的语法作用域恰好是一个关系，它会被强制在该关系处求值，因此其
		 * 行为与该关系的 Var 相似：如果该关系的整个输出变为 NULL，该 PHV 也会变为
		 * NULL。（如果语法作用域是一个连接，我们知道如果整个连接变为 NULL，PHV
		 * 也会变为 NULL；但那是 AND 语义，而我们需要为 find_nonnullable_rels 的
		 * 结果使用 OR 语义，因此无法利用这一信息。）
		 */
		if (phv->phlevelsup == 0 &&
			bms_membership(phv->phrels) == BMS_SINGLETON)
			result = bms_add_members(result, phv->phrels);
	}
	return result;
}

/*
 * find_nonnullable_vars
 * 		确定哪些 Var 被给定子句强制为非空。
 *
 * 返回在子句中以如下方式被引用的全部零层 Var 的集合：如果这些 Var 中的
 * 任何一个为 NULL，该子句就不可能返回 TRUE。（偏于保守是可以接受的；
 * 因此这里的分析比较简单。）
 *
 * 这里的语义与 contain_nonstrict_functions 有细微差别：那个函数关心的是
 * 任意表达式产生的 NULL 结果，而此处我们假设输入是布尔表达式，并希望判断
 * NULL 输入是否可证明导致 FALSE 或 NULL 结果。我们预期表达式已经过 AND/OR
 * 展平并转换为隐式 AND 格式（但如果未经 AND/OR 展平，结果仍然正确）。
 *
 * 所识别 Var 的属性号以多重位图集合（Bitmapset 的 List）形式返回。列表
 * 索引对应 relid（varno），而每个关系的 Bitmapset 保存偏移了
 * FirstLowInvalidHeapAttributeNumber 的 varattno。
 *
 * 在扫描顶层 AND/OR 结构时 top_level 为 true；此时证明结果为 FALSE 或
 * NULL 就足够了。当我们下降到 NOT 或严格函数下方时 top_level 为 false：
 * 此时我们必须能够证明该子表达式的结果变为 NULL。
 *
 * 我们不在这里使用 expression_tree_walker，因为不想穿透太多节点类型；
 * 只穿透那些能确保为严格的节点。
 */
List *
find_nonnullable_vars(Node *clause)
{
	return find_nonnullable_vars_walker(clause, true);
}

static List *
find_nonnullable_vars_walker(Node *node, bool top_level)
{
	List	   *result = NIL;
	ListCell   *l;

	if (node == NULL)
		return NIL;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		if (var->varlevelsup == 0)
			result = mbms_add_member(result,
									 var->varno,
									 var->varattno - FirstLowInvalidHeapAttributeNumber);
	}
	else if (IsA(node, List))
	{
		/*
		 * 在顶层，我们检查的是隐式 AND 列表：如果其中任一分支产生 FALSE 或 NULL，
		 * 结果就是 FALSE 或 NULL。如果不在顶层，我们检查的是严格函数的参数：如果
		 * 其中任一参数产生 NULL，函数结果必然为 NULL。因此在两种情况下，非空 Var
		 * 的集合都是各分支中发现集合的并集，且我们原样向下传递 top_level 标志。
		 */
		foreach(l, (List *) node)
		{
			result = mbms_add_members(result,
									  find_nonnullable_vars_walker(lfirst(l),
																   top_level));
		}
	}
	else if (IsA(node, FuncExpr))
	{
		FuncExpr   *expr = (FuncExpr *) node;

		if (func_strict(expr->funcid))
			result = find_nonnullable_vars_walker((Node *) expr->args, false);
	}
	else if (IsA(node, OpExpr))
	{
		OpExpr	   *expr = (OpExpr *) node;

		set_opfuncid(expr);
		if (func_strict(expr->opfuncid))
			result = find_nonnullable_vars_walker((Node *) expr->args, false);
	}
	else if (IsA(node, ScalarArrayOpExpr))
	{
		ScalarArrayOpExpr *expr = (ScalarArrayOpExpr *) node;

		if (is_strict_saop(expr, top_level))
			result = find_nonnullable_vars_walker((Node *) expr->args, false);
	}
	else if (IsA(node, BoolExpr))
	{
		BoolExpr   *expr = (BoolExpr *) node;

		switch (expr->boolop)
		{
			case AND_EXPR:

				/*
				 * 在顶层可以直接递归（进入 List 分支），因为结果应该是我们在每个分支中
				 * 能证明的集合的并集。
				 */
				if (top_level)
				{
					result = find_nonnullable_vars_walker((Node *) expr->args,
														  top_level);
					break;
				}

				/*
				 * 在顶层之下，即使某个分支产生 NULL，结果也可能是 FALSE（因而不是 NULL）。
				 * 然而，如果*所有*分支都产生 NULL，那么结果就是 NULL，因此我们可以像处理
				 * OR 那样取非空 Var 集合的交集。直接贯通（fall through）以共享代码。
				 */
				pg_fallthrough;
			case OR_EXPR:

				/*
				 * 如果 OR 的所有分支都是严格的，那么 OR 就是严格的，因此我们可以取每个分支
				 * 的非空 Var 集合的交集。这对 top_level 的两个取值都适用。
				 */
				foreach(l, expr->args)
				{
					List	   *subresult;

					subresult = find_nonnullable_vars_walker(lfirst(l),
															 top_level);
					if (result == NIL)	/* 首个子结果？ */
						result = subresult;
					else
						result = mbms_int_members(result, subresult);

					/*
					 * 如果交集为空，就可以停止查找。这也为上面检查首个子结果的逻辑提供了
					 * 依据。
					 */
					if (result == NIL)
						break;
				}
				break;
			case NOT_EXPR:
				/* 如果参数为 NULL，NOT 将返回 NULL */
				result = find_nonnullable_vars_walker((Node *) expr->args,
													  false);
				break;
			default:
				elog(ERROR, "unrecognized boolop: %d", (int) expr->boolop);
				break;
		}
	}
	else if (IsA(node, RelabelType))
	{
		RelabelType *expr = (RelabelType *) node;

		result = find_nonnullable_vars_walker((Node *) expr->arg, top_level);
	}
	else if (IsA(node, CoerceViaIO))
	{
		/* 不确定这是否有用，但也没坏处 */
		CoerceViaIO *expr = (CoerceViaIO *) node;

		result = find_nonnullable_vars_walker((Node *) expr->arg, false);
	}
	else if (IsA(node, ArrayCoerceExpr))
	{
		/* ArrayCoerceExpr 在数组级别是严格的；忽略 elemexpr */
		ArrayCoerceExpr *expr = (ArrayCoerceExpr *) node;

		result = find_nonnullable_vars_walker((Node *) expr->arg, top_level);
	}
	else if (IsA(node, ConvertRowtypeExpr))
	{
		/* 不确定这是否有用，但也没坏处 */
		ConvertRowtypeExpr *expr = (ConvertRowtypeExpr *) node;

		result = find_nonnullable_vars_walker((Node *) expr->arg, top_level);
	}
	else if (IsA(node, CollateExpr))
	{
		CollateExpr *expr = (CollateExpr *) node;

		result = find_nonnullable_vars_walker((Node *) expr->arg, top_level);
	}
	else if (IsA(node, NullTest))
	{
		/* IS NOT NULL 可视为严格，但仅限顶层 */
		NullTest   *expr = (NullTest *) node;

		if (top_level && expr->nulltesttype == IS_NOT_NULL && !expr->argisrow)
			result = find_nonnullable_vars_walker((Node *) expr->arg, false);
	}
	else if (IsA(node, BooleanTest))
	{
		/* 拒绝 NULL 的布尔测试在顶层是严格的 */
		BooleanTest *expr = (BooleanTest *) node;

		if (top_level &&
			(expr->booltesttype == IS_TRUE ||
			 expr->booltesttype == IS_FALSE ||
			 expr->booltesttype == IS_NOT_UNKNOWN))
			result = find_nonnullable_vars_walker((Node *) expr->arg, false);
	}
	else if (IsA(node, SubPlan))
	{
		SubPlan    *splan = (SubPlan *) node;

		/* 见 find_nonnullable_rels_walker 中的分析 */
		if ((top_level && splan->subLinkType == ANY_SUBLINK) ||
			splan->subLinkType == ROWCOMPARE_SUBLINK)
			result = find_nonnullable_vars_walker(splan->testexpr, top_level);
	}
	else if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		result = find_nonnullable_vars_walker((Node *) phv->phexpr, top_level);
	}
	return result;
}

/*
 * find_forced_null_vars
 * 		确定要使给定子句返回 TRUE，哪些 Var 必须为 NULL。
 *
 * 这是 find_nonnullable_vars 的补集：查找为使子句返回 TRUE 而必须为 NULL
 * 的零层 Var。（偏于保守是可以接受的；因此这里的分析比较简单。实际上，
 * 我们只检测顶层简单的 "var IS NULL" 测试。）
 *
 * 与 find_nonnullable_vars 一样，我们将所识别 Var 的 varattno 放在多重
 * 位图集合中返回。
 */
List *
find_forced_null_vars(Node *node)
{
	List	   *result = NIL;
	Var		   *var;
	ListCell   *l;

	if (node == NULL)
		return NIL;
	/* 使用子例程检查单子句情况 */
	var = find_forced_null_var(node);
	if (var)
	{
		result = mbms_add_member(result,
								 var->varno,
								 var->varattno - FirstLowInvalidHeapAttributeNumber);
	}
	/* 否则处理 AND 条件 */
	else if (IsA(node, List))
	{
		/*
		 * 在顶层，我们检查的是隐式 AND 列表：如果其中任一分支产生 FALSE 或 NULL，
		 * 结果就是 FALSE 或 NULL。
		 */
		foreach(l, (List *) node)
		{
			result = mbms_add_members(result,
									  find_forced_null_vars((Node *) lfirst(l)));
		}
	}
	else if (IsA(node, BoolExpr))
	{
		BoolExpr   *expr = (BoolExpr *) node;

		/*
		 * 我们不费力考虑 OR 情况，因为不太可能有人会写 "v1 IS NULL OR v1 IS NULL"。
		 * 同样，NOT 情况也不值得专门写代码。
		 */
		if (expr->boolop == AND_EXPR)
		{
			/* 在顶层可以直接递归（进入 List 分支） */
			result = find_forced_null_vars((Node *) expr->args);
		}
	}
	return result;
}

/*
 * find_forced_null_var
 * 		返回被给定子句强制为 NULL 的 Var，如果它不是 IS NULL 类型的子句
 * 		则返回 NULL。要成功，该子句必须*只*强制该特定 Var 为空，而不能
 * 		包含任何其他条件。
 *
 * 这只是 find_forced_null_vars() 的单子句情况，不允许存在 AND 条件。它由
 * prepjointree.c 用于单个过滤子句。不直接应用 find_forced_null_vars() 的
 * 原因在于：如果某个 IS NULL 子句与其他条件的 AND 不知为何逃过了 AND/OR
 * 展平，prepjointree.c 可能会被误导，在只有 IS NULL 部分被证明冗余时把整个
 * 子句丢弃。
 */
Var *
find_forced_null_var(Node *node)
{
	if (node == NULL)
		return NULL;
	if (IsA(node, NullTest))
	{
		/* 检查 var IS NULL */
		NullTest   *expr = (NullTest *) node;

		if (expr->nulltesttype == IS_NULL && !expr->argisrow)
		{
			Var		   *var = (Var *) expr->arg;

			if (var && IsA(var, Var) &&
				var->varlevelsup == 0)
				return var;
		}
	}
	else if (IsA(node, BooleanTest))
	{
		/* var IS UNKNOWN 等价于 var IS NULL */
		BooleanTest *expr = (BooleanTest *) node;

		if (expr->booltesttype == IS_UNKNOWN)
		{
			Var		   *var = (Var *) expr->arg;

			if (var && IsA(var, Var) &&
				var->varlevelsup == 0)
				return var;
		}
	}
	return NULL;
}

/*
 * query_outputs_are_not_nullable
 * 		如果 Query 的输出值肯定不为 NULL，则返回 TRUE。所有输出列都必须
 * 		返回非 NULL 才能回答 TRUE。
 *
 * 此函数接收 Query 而非单个目标列表表达式的原因在于，我们可以利用该查询的
 * WHERE/ON 子句来证明它不会返回 NULL。
 *
 * 在当前用法中，传入的子查询尚未经过任何规划器处理。这意味着对其 WHERE
 * 子句应用 find_nonnullable_vars() 并不算理想：由于缺少常量简化，在之后本
 * 可以证明非空的某些情况下，此时可能无法证明。不过，我们不应该产生任何
 * 误报结果。
 *
 * 与上面其他形式的可空性分析一样，我们可以偏于保守：如果不确定，返回 FALSE
 * 是可以接受的。
 */
bool
query_outputs_are_not_nullable(Query *query)
{
	PlannerInfo subroot;
	List	   *safe_quals = NIL;
	List	   *nonnullable_vars = NIL;
	bool		computed_nonnullable_vars = false;

	/*
	 * 如果查询包含集合操作，则放弃。集合操作本身不会引入其输入中不存在的 NULL，
	 * 但顶层查询中的目标列表只是哑列表，不会提供有用信息。我们可以通过递归检查
	 * 每个叶子查询得到答案，但目前似乎不值得增加这份复杂度。
	 */
	if (query->setOperations)
		return false;

	/*
	 * 如果查询包含分组集，则放弃。分组集可能引入 NULL 值，而且我们目前缺少
	 * 展平查询输出中分组 Var 所需的 PlannerInfo。
	 */
	if (query->groupingSets)
		return false;

	/*
	 * 我们需要一个 PlannerInfo 传给 expr_is_nonnullable。幸运的是，我们可以
	 * 构造一个完全是哑结构体的对象，因为 expr_is_nonnullable 只使用该结构体中
	 * 的 "parse" 链接。
	 */
	MemSet(&subroot, 0, sizeof(subroot));
	subroot.parse = query;

	/*
	 * 检查每个目标列表项，以证明它不可能产生 NULL。
	 */
	foreach_node(TargetEntry, tle, query->targetList)
	{
		Expr	   *expr = tle->expr;

		/* 可以忽略 resjunk 列：它们不产生输出值 */
		if (tle->resjunk)
			continue;

		/*
		 * 穿透二进制重标记（RelabelType），因为我们知道它们不会引入 NULL。
		 */
		while (expr && IsA(expr, RelabelType))
			expr = ((RelabelType *) expr)->arg;

		if (expr == NULL)		/* paranoia */
			return false;

		/*
		 * 由于该子查询尚未经过表达式预处理，我们必须显式展平给定表达式中的分组 Var
		 * 和连接别名 Var。注意 flatten_group_exprs 必须在 flatten_join_alias_vars
		 * 之前应用，因为分组 Var 可能包裹连接别名 Var。
		 *
		 * 我们还必须对 find_subquery_safe_quals 提取出的过滤条件应用
		 * flatten_join_alias_vars。不过无需对这些过滤条件应用 flatten_group_exprs，
		 * 因为分组 Var 不可能出现在连接树的过滤条件中。
		 */

		/*
		 * 我们已经验证过查询不包含分组集，这意味着分组 Var 不会有需要保留的
		 * varnullingrels，因此在这里将 root 传为 NULL 是安全的。
		 */
		if (query->hasGroupRTE)
			expr = (Expr *) flatten_group_exprs(NULL, query, (Node *) expr);

		/*
		 * 我们不会处理任意表达式，因此只要 adjust_standard_join_alias_expression
		 * 能处理解析器可能构建为连接别名表达式的一切内容，在这里将 root 传为 NULL
		 * 就是安全的。
		 */
		expr = (Expr *) flatten_join_alias_vars(NULL, query, (Node *) expr);

		/*
		 * 检查表达式是否不可能为 NULL。由于我们面对的是原始语法解析树，需要从
		 * 系统目录中查找非空约束。
		 */
		if (expr_is_nonnullable(&subroot, expr, NOTNULL_SOURCE_CATALOG))
			continue;

		/* 注意我们只能证明关于此查询自身 Var 的性质 */
		if (IsA(expr, Var) && ((Var *) expr)->varlevelsup == 0)
		{
			Var		   *var = (Var *) expr;

			/*
			 * 对于普通 Var，即使上述方法不起作用，只要 find_nonnullable_vars 能在非外
			 * 连接关系的过滤条件中找到 "var IS NOT NULL" 或类似严格的条件，我们也能
			 * 得出该 Var 不可空的结论。如果尚未计算，则计算具有此类过滤条件的 Var 列表。
			 */
			if (!computed_nonnullable_vars)
			{
				find_subquery_safe_quals((Node *) query->jointree, &safe_quals);
				safe_quals = (List *)
					flatten_join_alias_vars(NULL, query, (Node *) safe_quals);
				nonnullable_vars = find_nonnullable_vars((Node *) safe_quals);
				computed_nonnullable_vars = true;
			}

			if (!mbms_is_member(var->varno,
								var->varattno - FirstLowInvalidHeapAttributeNumber,
								nonnullable_vars))
				return false;	/* 我们未能证明该 Var 非空 */
		}
		else
		{
			/* 否则放弃 */
			return false;
		}
	}

	return true;
}

/*
 * find_subquery_safe_quals
 * 		遍历连接树，定位非外连接关系上的过滤条件。
 *
 * 我们定位所有约束了不位于任何外连接可空侧下方之关系的 WHERE 和 JOIN/ON
 * 过滤条件，并将它们添加到 *safe_quals 列表（形成一个具有隐式 AND 语义的
 * 列表）。这些过滤条件可用于证明子查询输出的非空性。
 *
 * 顶层调用方必须将 *safe_quals 初始化为 NIL。
 */
static void
find_subquery_safe_quals(Node *jtnode, List **safe_quals)
{
	if (jtnode == NULL)
		return;
	if (IsA(jtnode, RangeTblRef))
	{
		/* 叶子节点：无需操作 */
		return;
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;

		/* FROM 列表中的所有元素都是允许的 */
		foreach_ptr(Node, child_node, f->fromlist)
			find_subquery_safe_quals(child_node, safe_quals);
		/* ... 它的 WHERE 过滤条件也是 */
		if (f->quals)
			*safe_quals = lappend(*safe_quals, f->quals);
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		switch (j->jointype)
		{
			case JOIN_INNER:
				/* 访问两个子节点 */
				find_subquery_safe_quals(j->larg, safe_quals);
				find_subquery_safe_quals(j->rarg, safe_quals);
				/* 同时获取 ON 过滤条件 */
				if (j->quals)
					*safe_quals = lappend(*safe_quals, j->quals);
				break;

			case JOIN_LEFT:
			case JOIN_SEMI:
			case JOIN_ANTI:

				/*
				 * 只有左输入可能是不可空的；此外，此连接的过滤条件不会约束左输入。
				 * 注意：此时我们大概不会看到 SEMI 或 ANTI 连接，但如果看到了，可以像
				 * LEFT 连接一样处理它们。
				 */
				find_subquery_safe_quals(j->larg, safe_quals);
				break;

			case JOIN_RIGHT:
				/* 上述情况的反向情形 */
				find_subquery_safe_quals(j->rarg, safe_quals);
				break;

			case JOIN_FULL:
				/* 两侧都不是不可空的，因此停止向下遍历 */
				break;

			default:
				elog(ERROR, "unrecognized join type: %d",
					 (int) j->jointype);
				break;
		}
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
}

/*
 * 能否将 ScalarArrayOpExpr 视为严格的？
 *
 * 如果 "falseOK" 为 true，则 "false" 结果可视为严格的；否则我们必须保证
 * 对于 NULL 输入确实返回 NULL 结果。
 *
 * 如果操作符是严格的 *且* 我们能证明数组输入不是空数组，那么
 * "foo op ALL array" 就是严格的。对于数组常量和 ARRAY[] 构造的情况，
 * 我们可以检查这一点。
 *
 * 如果操作符是严格的，"foo op ANY array" 在 falseOK 意义下就是严格的。
 * 如果 falseOK 不为 true，测试条件与 "foo op ALL array" 相同。
 */
static bool
is_strict_saop(ScalarArrayOpExpr *expr, bool falseOK)
{
	Node	   *rightop;

	/* 所包含的操作符必须是严格的。 */
	set_sa_opfuncid(expr);
	if (!func_strict(expr->opfuncid))
		return false;
	/* 如果是 ANY 且 falseOK，只需要检查这么多。 */
	if (expr->useOr && falseOK)
		return true;
	/* 否则，我们必须检查数组是否可证明非空。 */
	Assert(list_length(expr->args) == 2);
	rightop = (Node *) lsecond(expr->args);
	if (rightop && IsA(rightop, Const))
	{
		Datum		arraydatum = ((Const *) rightop)->constvalue;
		bool		arrayisnull = ((Const *) rightop)->constisnull;
		ArrayType  *arrayval;
		int			nitems;

		if (arrayisnull)
			return false;
		arrayval = DatumGetArrayTypeP(arraydatum);
		nitems = ArrayGetNItems(ARR_NDIM(arrayval), ARR_DIMS(arrayval));
		if (nitems > 0)
			return true;
	}
	else if (rightop && IsA(rightop, ArrayExpr))
	{
		ArrayExpr  *arrayexpr = (ArrayExpr *) rightop;

		if (arrayexpr->elements != NIL && !arrayexpr->multidims)
			return true;
	}
	return false;
}


/*****************************************************************************
 * 		检查 "伪常量" 子句
 *****************************************************************************/

/*
 * is_pseudo_constant_clause
 * 	  检测表达式是否为 "伪常量"，即它不包含当前查询层级的变量，也不使用
 * 	  易变函数。此类表达式不一定是真正的常量：它仍可能包含 Param 和外层
 * 	  Var，更不用说结果可能在不同语句之间变化的函数。然而，在当前查询的
 * 	  任意单次扫描期间该表达式的值将保持恒定，因此它可以用作例如索引扫描
 * 	  键。（实际上，索引扫描键的条件比这更宽松；见
 * 	  is_pseudo_constant_for_index()。）
 *
 * 注意：此函数漏检了一类非常重要的非常量表达式，即聚合函数（Aggref）。
 * 在当前用法中它只应用于 WHERE 子句，因此检查 Aggref 会浪费周期；但如果你
 * 想在其他上下文中判定伪常量性，请务必同时检查 contain_agg_clause()。
 * 窗口函数（WindowFunc）同理。
 */
bool
is_pseudo_constant_clause(Node *clause)
{
	/*
	 * 我们本来可以在一次递归扫描中实现此检查。但由于检查易变函数的开销中等
	 * 且不太可能失败，似乎先查找 Var、仅在未找到 Var 时才检查易变函数会更好。
	 */
	if (!contain_var_clause(clause) &&
		!contain_volatile_functions(clause))
		return true;
	return false;
}

/*
 * is_pseudo_constant_clause_relids
 * 	  与上面相同，区别在于调用方已经拥有该表达式的变量成员关系；这使我们
 * 	  可以避免 contain_var_clause() 扫描。
 */
bool
is_pseudo_constant_clause_relids(Node *clause, Relids relids)
{
	if (bms_is_empty(relids) &&
		!contain_volatile_functions(clause))
		return true;
	return false;
}


/*****************************************************************************
 * 																			 *
 * 		通用子句操作例程													 *
 * 																			 *
 *****************************************************************************/

/*
 * NumRelids
 * 		（原名 clause_relids）
 *
 * 返回 "clause" 中引用的不同基本关系的数量。
 */
int
NumRelids(PlannerInfo *root, Node *clause)
{
	int			result;
	Relids		varnos = pull_varnos(root, clause);

	varnos = bms_del_members(varnos, root->outer_join_rels);
	result = bms_num_members(varnos);
	bms_free(varnos);
	return result;
}

/*
 * CommuteOpExpr: 交换二元操作符子句的操作数
 *
 * XXX 该子句会被破坏性修改！
 */
void
CommuteOpExpr(OpExpr *clause)
{
	Oid			opoid;
	Node	   *temp;

	/* 健全性检查：如果这些失败，则是调用方的错 */
	if (!is_opclause(clause) ||
		list_length(clause->args) != 2)
		elog(ERROR, "cannot commute non-binary-operator clause");

	opoid = get_commutator(clause->opno);

	if (!OidIsValid(opoid))
		elog(ERROR, "could not find commutator for operator %u",
			 clause->opno);

	/*
	 * 原地修改该子句！
	 */
	clause->opno = opoid;
	clause->opfuncid = InvalidOid;
	/* opresulttype、opretset、opcollid、inputcollid 无需改动 */

	temp = linitial(clause->args);
	linitial(clause->args) = lsecond(clause->args);
	lsecond(clause->args) = temp;
}

/*
 * eval_const_expressions 的辅助函数：检查属性的数据类型是否仍与解析表达式
 * 时一致。这用于防止在 ALTER COLUMN TYPE 之后进行不恰当的简化。（XXX 我们
 * 可能也需要在其他地方做类似检查？）
 *
 * rowtypeid 可能来自整行 Var，因此它可以是复合类型上的域，但出于此目的我们
 * 只关心检查所包含字段的类型。
 */
static bool
rowtype_field_matches(Oid rowtypeid, int fieldnum,
					  Oid expectedtype, int32 expectedtypmod,
					  Oid expectedcollation)
{
	TupleDesc	tupdesc;
	Form_pg_attribute attr;

	/* RECORD 没有这个问题，因为无法对这种类型执行 ALTER */
	if (rowtypeid == RECORDOID)
		return true;
	tupdesc = lookup_rowtype_tupdesc_domain(rowtypeid, -1, false);
	if (fieldnum <= 0 || fieldnum > tupdesc->natts)
	{
		ReleaseTupleDesc(tupdesc);
		return false;
	}
	attr = TupleDescAttr(tupdesc, fieldnum - 1);
	if (attr->attisdropped ||
		attr->atttypid != expectedtype ||
		attr->atttypmod != expectedtypmod ||
		attr->attcollation != expectedcollation)
	{
		ReleaseTupleDesc(tupdesc);
		return false;
	}
	ReleaseTupleDesc(tupdesc);
	return true;
}


/*--------------------
 * eval_const_expressions
 *
 * 归约给定表达式树中所有可识别的常量子表达式，例如 "2 + 2" => "4"。更有意思
 * 的是，即使某些布尔表达式包含非常量子表达式，我们也可以将其归约：无论子
 * 表达式 x 是什么，"x OR true" => "true"。（XXX 我们假定此类子表达式不会
 * 产生重要副作用，但在存在用户定义函数时这未必是个好假设；是否需要一个
 * pg_proc 标志来防止丢弃某个函数的执行？）
 *
 * 我们确实理解某些函数即使在常量输入下也可能返回非常量结果，"nextval()"
 * 就是经典例子。在 pg_proc 中未标记为 "immutable" 的函数不会在这里被预先
 * 求值，不过我们会尽可能归约它们的参数。
 *
 * 每当某个函数通过常量表达式求值或内联而从表达式中消除时，我们都会将该
 * 函数添加到 root->glob->invalItems 中。这确保即使不再引用这些函数，也已知
 * 计划依赖于它们。
 *
 * 我们假定该树已经过类型检查，并且只包含合理可尝试执行的操作符和函数。
 *
 * 注意：如果调用方既不希望执行任何 Param 替换，也不需要接收内联函数的相关
 * 信息，也不需要将针对 Var 的 NullTest 归约为常量 true 或常量 false，则可以
 * 将 "root" 传为 NULL。
 *
 * 注意：规划器假定此函数总是会将嵌套的 AND 和 OR 子句展平为 N 参数形式。
 * 参见 prepqual.c 中的注释。
 *
 * 注意：另一个关键效果是，所有需要默认参数的函数调用都会被展开，而且命名
 * 参数调用会被转换为位置表示法。执行器不处理这两者。
 * --------------------
 */
Node *
eval_const_expressions(PlannerInfo *root, Node *node)
{
	eval_const_expressions_context context;

	if (root)
		context.boundParams = root->glob->boundParams;	/* 绑定的 Param */
	else
		context.boundParams = NULL;
	context.root = root;		/* 用于内联函数依赖 */
	context.active_fns = NIL;	/* 没有正在递归简化的内容 */
	context.case_val = NULL;	/* 没有正在检查的 CASE */
	context.estimate = false;	/* 仅执行安全变换 */
	return eval_const_expressions_mutator(node, &context);
}

#define MIN_ARRAY_SIZE_FOR_HASHED_SAOP 9
/*--------------------
 * convert_saop_to_hashed_saop
 *
 * 递归搜索 "node" 中的 ScalarArrayOpExpr，并为任何看起来适合用哈希表而非
 * 线性搜索来求值的 ScalarArrayOpExpr 填充哈希函数。
 *
 * 当且仅当满足以下所有条件时，我们才使用哈希表：
 * 1. 数组的第二个参数仅包含 Const。
 * 2. useOr 为 true，或者该 ScalarArrayOpExpr 的 opno 存在有效的取反操作符。
 * 3. 左右操作数都存在有效的哈希函数，且这两个哈希函数相同。
 * 4. 数组包含的元素足够多，使得我们认为使用哈希表优于线性搜索。
 */
void
convert_saop_to_hashed_saop(Node *node)
{
	(void) convert_saop_to_hashed_saop_walker(node, NULL);
}

static bool
convert_saop_to_hashed_saop_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;

	if (IsA(node, ScalarArrayOpExpr))
	{
		ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) node;
		Node	   *leftarg = (Node *) linitial(saop->args);
		Node	   *arrayarg = (Node *) lsecond(saop->args);
		Oid			lefthashfunc;
		Oid			righthashfunc;

		if (arrayarg && IsA(arrayarg, Const) &&
			!((Const *) arrayarg)->constisnull)
		{
			if (saop->useOr)
			{
				if (get_op_hash_functions_ext(saop->opno, exprType(leftarg),
											  &lefthashfunc, &righthashfunc) &&
					lefthashfunc == righthashfunc)
				{
					Datum		arrdatum = ((Const *) arrayarg)->constvalue;
					ArrayType  *arr = (ArrayType *) DatumGetPointer(arrdatum);
					int			nitems;

					/*
					 * 仅当数组看起来足够大、值得使用哈希而非线性搜索时，才填充哈希函数。
					 */
					nitems = ArrayGetNItems(ARR_NDIM(arr), ARR_DIMS(arr));

					if (nitems >= MIN_ARRAY_SIZE_FOR_HASHED_SAOP)
					{
						/* 看起来不错。填充哈希函数 */
						saop->hashfuncid = lefthashfunc;
					}
					return false;
				}
			}
			else				/* !saop->useOr */
			{
				Oid			negator = get_negator(saop->opno);

				/*
				 * 检查这是否是使用其取反操作符可哈希的操作符的 NOT IN。如果是，我们仍然
				 * 可以构建哈希表，只需确保查找项不在哈希表中即可。
				 */
				if (OidIsValid(negator) &&
					get_op_hash_functions_ext(negator, exprType(leftarg),
											  &lefthashfunc, &righthashfunc) &&
					lefthashfunc == righthashfunc)
				{
					Datum		arrdatum = ((Const *) arrayarg)->constvalue;
					ArrayType  *arr = (ArrayType *) DatumGetPointer(arrdatum);
					int			nitems;

					/*
					 * 仅当数组看起来足够大、值得使用哈希而非线性搜索时，才填充哈希函数。
					 */
					nitems = ArrayGetNItems(ARR_NDIM(arr), ARR_DIMS(arr));

					if (nitems >= MIN_ARRAY_SIZE_FOR_HASHED_SAOP)
					{
						/* 看起来不错。填充哈希函数 */
						saop->hashfuncid = lefthashfunc;

						/*
						 * 同时设置 negfuncid。执行器将需要它来执行哈希表查找。
						 */
						saop->negfuncid = get_opcode(negator);
					}
					return false;
				}
			}
		}
	}

	return expression_tree_walker(node, convert_saop_to_hashed_saop_walker, NULL);
}


/*--------------------
 * estimate_expression_value
 *
 * 此函数尝试为规划目的估算表达式的值。它本质上是 eval_const_expressions()
 * 的更激进版本：我们会执行未必 100% 安全、但对于估算而言合理的常量归约。
 *
 * 当前在此模式下采取的额外步骤包括：
 * 1. 对于 planner() 的调用方已提供绑定值的 Param，即使该 Param 未标记为
 * 	  常量，也替换为其值。这实际上意味着我们使用首次提供的 Param 值进行
 * 	  规划。
 * 2. 将 stable 以及 immutable 函数折叠为常量。
 * 3. 将 PlaceHolderVar 节点归约为其包含的表达式。
 * --------------------
 */
Node *
estimate_expression_value(PlannerInfo *root, Node *node)
{
	eval_const_expressions_context context;

	context.boundParams = root->glob->boundParams;	/* 绑定的 Param */
	/* 无需将计划标记为依赖于内联函数 */
	context.root = NULL;
	context.active_fns = NIL;	/* 没有正在递归简化的内容 */
	context.case_val = NULL;	/* 没有正在检查的 CASE */
	context.estimate = true;	/* 允许不安全的变换 */
	return eval_const_expressions_mutator(node, &context);
}

/*
 * eval_const_expressions_mutator 中的通用情况是使用 expression_tree_mutator
 * 递归，它会原样拷贝给定节点，但尽可能对其参数（如果有）做常量简化。如果节点
 * 本身执行不可变处理，且其每个参数都归约为了 Const，我们就可以使用
 * evaluate_expr 将其归约为 Const。（某些节点类型需要更复杂的逻辑；例如，
 * 即使并非所有子树都是常量，CASE 表达式也可能归约为常量。）
 */
#define ece_generic_processing(node) \
	expression_tree_mutator((Node *) (node), eval_const_expressions_mutator, \
							context)

/*
 * 检查给定节点的所有参数是否都已归约为 Const。通过直接进入
 * expression_tree_walker，contain_non_const_walker 不会应用于节点本身，而只
 * 应用于其子节点。
 */
#define ece_all_arguments_const(node) \
	(!expression_tree_walker((Node *) (node), contain_non_const_walker, NULL))

/* 用于应用 evaluate_expr 的通用宏 */
#define ece_evaluate_expr(node) \
	((Node *) evaluate_expr((Expr *) (node), \
							exprType((Node *) (node)), \
							exprTypmod((Node *) (node)), \
							exprCollation((Node *) (node))))

/*
 * eval_const_expressions/estimate_expression_value 的递归核心实现
 */
static Node *
eval_const_expressions_mutator(Node *node,
							   eval_const_expressions_context *context)
{

	/* 由于此函数会递归，可能会被驱动至栈溢出 */
	check_stack_depth();

	if (node == NULL)
		return NULL;
	switch (nodeTag(node))
	{
		case T_Param:
			{
				Param	   *param = (Param *) node;
				ParamListInfo paramLI = context->boundParams;

				/* 检查是否已为我们提供了该 Param 的值 */
				if (param->paramkind == PARAM_EXTERN &&
					paramLI != NULL &&
					param->paramid > 0 &&
					param->paramid <= paramLI->numParams)
				{
					ParamExternData *prm;
					ParamExternData prmdata;

					/*
					 * 以防参数是动态的，给钩子一个机会。告诉它本次获取是投机性的，因此如果参数
					 * 不可用应避免报错。
					 */
					if (paramLI->paramFetch != NULL)
						prm = paramLI->paramFetch(paramLI, param->paramid,
												  true, &prmdata);
					else
						prm = &paramLI->params[param->paramid - 1];

					/*
					 * 我们不只检查 OidIsValid，还坚持要求获取到的类型与 Param 匹配，以防钩子
					 * 做了什么意外的事情。不过此处无需抛出错误；留到运行时处理即可。
					 */
					if (OidIsValid(prm->ptype) &&
						prm->ptype == param->paramtype)
					{
						/* 允许替换参数值吗？ */
						if (context->estimate ||
							(prm->pflags & PARAM_FLAG_CONST))
						{
							/*
							 * 返回表示参数值的 Const。对于按引用传递的数据类型必须进行拷贝，因为 Param
							 * 可能位于生命周期比输出计划更短的内存上下文中。
							 */
							int16		typLen;
							bool		typByVal;
							Datum		pval;
							Const	   *con;

							get_typlenbyval(param->paramtype,
											&typLen, &typByVal);
							if (prm->isnull || typByVal)
								pval = prm->value;
							else
								pval = datumCopy(prm->value, typByVal, typLen);
							con = makeConst(param->paramtype,
											param->paramtypmod,
											param->paramcollid,
											(int) typLen,
											pval,
											prm->isnull,
											typByVal);
							con->location = param->location;
							return (Node *) con;
						}
					}
				}

				/*
				 * 不可替换，因此直接拷贝该 Param（无需递归）
				 */
				return (Node *) copyObject(param);
			}
		case T_WindowFunc:
			{
				WindowFunc *expr = (WindowFunc *) node;
				Oid			funcid = expr->winfnoid;
				List	   *args;
				Expr	   *aggfilter;
				HeapTuple	func_tuple;
				WindowFunc *newexpr;

				/*
				 * 我们实际上无法简化 WindowFunc 节点，但绝不能直接落入默认处理，因为我们
				 * 必须对其参数列表应用 expand_function_arguments。这会负责插入默认参数并
				 * 展开命名参数表示法。
				 */
				func_tuple = SearchSysCache1(PROCOID, ObjectIdGetDatum(funcid));
				if (!HeapTupleIsValid(func_tuple))
					elog(ERROR, "cache lookup failed for function %u", funcid);

				args = expand_function_arguments(expr->args,
												 false, expr->wintype,
												 func_tuple);

				ReleaseSysCache(func_tuple);

				/* 现在，递归简化 args（它是一个 List） */
				args = (List *)
					expression_tree_mutator((Node *) args,
											eval_const_expressions_mutator,
											context);
				/* ... 以及 filter 表达式（它不是 List） */
				aggfilter = (Expr *)
					eval_const_expressions_mutator((Node *) expr->aggfilter,
												   context);

				/* 并构建替代的 WindowFunc 节点 */
				newexpr = makeNode(WindowFunc);
				newexpr->winfnoid = expr->winfnoid;
				newexpr->wintype = expr->wintype;
				newexpr->wincollid = expr->wincollid;
				newexpr->inputcollid = expr->inputcollid;
				newexpr->args = args;
				newexpr->aggfilter = aggfilter;
				newexpr->runCondition = expr->runCondition;
				newexpr->winref = expr->winref;
				newexpr->winstar = expr->winstar;
				newexpr->winagg = expr->winagg;
				newexpr->ignore_nulls = expr->ignore_nulls;
				newexpr->location = expr->location;

				return (Node *) newexpr;
			}
		case T_FuncExpr:
			{
				FuncExpr   *expr = (FuncExpr *) node;
				List	   *args = expr->args;
				Expr	   *simple;
				FuncExpr   *newexpr;

				/*
				 * 操作符/函数归约的代码相当庞大，因此将其拆分为独立函数。注意：exprTypmod
				 * 通常对 FuncExpr 返回 -1，但当该节点可识别为长度强制转换时并非如此；如果是
				 * 那样，我们希望在最终的 Const 中保留该 typmod。
				 */
				simple = simplify_function(expr->funcid,
										   expr->funcresulttype,
										   exprTypmod(node),
										   expr->funccollid,
										   expr->inputcollid,
										   &args,
										   expr->funcvariadic,
										   true,
										   true,
										   context);
				if (simple)		/* 成功简化了它 */
					return (Node *) simple;

				/*
				 * 该表达式无法进一步简化，因此使用可能已简化的参数构建并返回替代的 FuncExpr
				 * 节点。注意我们也已将参数列表转换为位置表示法。
				 */
				newexpr = makeNode(FuncExpr);
				newexpr->funcid = expr->funcid;
				newexpr->funcresulttype = expr->funcresulttype;
				newexpr->funcretset = expr->funcretset;
				newexpr->funcvariadic = expr->funcvariadic;
				newexpr->funcformat = expr->funcformat;
				newexpr->funccollid = expr->funccollid;
				newexpr->inputcollid = expr->inputcollid;
				newexpr->args = args;
				newexpr->location = expr->location;
				return (Node *) newexpr;
			}
		case T_Aggref:
			node = ece_generic_processing(node);
			if (context->root != NULL)
				return simplify_aggref((Aggref *) node, context);
			return node;
		case T_OpExpr:
			{
				OpExpr	   *expr = (OpExpr *) node;
				List	   *args = expr->args;
				Expr	   *simple;
				OpExpr	   *newexpr;

				/*
				 * 需要获取底层函数的 OID。可以在此程度上修改输入。
				 */
				set_opfuncid(expr);

				/*
				 * 操作符/函数归约的代码相当庞大，因此将其拆分为独立函数。
				 */
				simple = simplify_function(expr->opfuncid,
										   expr->opresulttype, -1,
										   expr->opcollid,
										   expr->inputcollid,
										   &args,
										   false,
										   true,
										   true,
										   context);
				if (simple)		/* 成功简化了它 */
					return (Node *) simple;

				/*
				 * 如果操作符是布尔相等或不等，我们知道如何简化包含一个常量参数和一个非常量
				 * 参数的情况。
				 */
				if (expr->opno == BooleanEqualOperator ||
					expr->opno == BooleanNotEqualOperator)
				{
					simple = (Expr *) simplify_boolean_equality(expr->opno,
																args);
					if (simple) /* 成功简化了它 */
						return (Node *) simple;
				}

				/*
				 * 该表达式无法进一步简化，因此使用可能已简化的参数构建并返回替代的 OpExpr
				 * 节点。
				 */
				newexpr = makeNode(OpExpr);
				newexpr->opno = expr->opno;
				newexpr->opfuncid = expr->opfuncid;
				newexpr->opresulttype = expr->opresulttype;
				newexpr->opretset = expr->opretset;
				newexpr->opcollid = expr->opcollid;
				newexpr->inputcollid = expr->inputcollid;
				newexpr->args = args;
				newexpr->location = expr->location;
				return (Node *) newexpr;
			}
		case T_DistinctExpr:
			{
				DistinctExpr *expr = (DistinctExpr *) node;
				List	   *args;
				ListCell   *arg;
				bool		has_null_input = false;
				bool		all_null_input = true;
				bool		has_nonconst_input = false;
				bool		has_nullable_nonconst = false;
				Expr	   *simple;
				DistinctExpr *newexpr;

				/*
				 * 归约 DistinctExpr 参数中的常量。我们知道 args 要么是 NIL 要么是 List
				 * 节点，因此可以直接调用 expression_tree_mutator 而无需递归调用自身。
				 */
				args = (List *) expression_tree_mutator((Node *) expr->args,
														eval_const_expressions_mutator,
														context);

				/*
				 * 我们必须自行检查 NULL，因为 DistinctExpr 对 NULL 输入的结果与底层操作符
				 * 不同。我们还会检查是否存在任何潜在可空的非常量输入。
				 */
				foreach(arg, args)
				{
					if (IsA(lfirst(arg), Const))
					{
						has_null_input |= ((Const *) lfirst(arg))->constisnull;
						all_null_input &= ((Const *) lfirst(arg))->constisnull;
					}
					else
					{
						has_nonconst_input = true;
						all_null_input = false;

						if (!has_nullable_nonconst &&
							!expr_is_nonnullable(context->root,
												 (Expr *) lfirst(arg),
												 NOTNULL_SOURCE_HASHTABLE))
							has_nullable_nonconst = true;
					}
				}

				if (!has_nonconst_input)
				{
					/*
					 * 所有输入都是常量。我们可以将其完全优化掉。
					 */

					/* 全是 NULL？那就不相异（not distinct） */
					if (all_null_input)
						return makeBoolConst(false, false);

					/* 一个是 NULL？那就相异（distinct） */
					if (has_null_input)
						return makeBoolConst(true, false);

					/* 否则尝试对 "=" 操作符求值 */
					/* （不过*不*允许尝试内联它！） */

					/*
					 * 需要获取底层函数的 OID。可以在此程度上修改输入。
					 */
					set_opfuncid((OpExpr *) expr);	/* 依赖结构体等价性 */

					/*
					 * 操作符/函数归约的代码相当庞大，因此将其拆分为独立函数。
					 */
					simple = simplify_function(expr->opfuncid,
											   expr->opresulttype, -1,
											   expr->opcollid,
											   expr->inputcollid,
											   &args,
											   false,
											   false,
											   false,
											   context);
					if (simple) /* 成功简化了它 */
					{
						/*
						 * 由于底层操作符是 "="，必须对其结果取反
						 */
						Const	   *csimple = castNode(Const, simple);

						csimple->constvalue =
							BoolGetDatum(!DatumGetBool(csimple->constvalue));
						return (Node *) csimple;
					}
				}
				else if (!has_nullable_nonconst)
				{
					/*
					 * 存在非常量输入，但由于它们全都已证明不可空，"IS DISTINCT FROM" 的语义
					 * 就简单得多。
					 */

					OpExpr	   *eqexpr;

					/*
					 * 如果一个输入是显式 NULL 常量，另一个是不可空表达式，结果总是 TRUE。
					 */
					if (has_null_input)
						return makeBoolConst(true, false);

					/*
					 * 否则，两个输入都已知不可空。在这种情况下，"IS DISTINCT FROM" 等价于标准
					 * 不等操作符（通常是 "<>"）。我们将其转换为 OpExpr，这对规划器而言是更高效
					 * 的表示形式。它可以启用部分索引和约束排除。此外，如果子句被取反（即
					 * "IS NOT DISTINCT FROM"），得到的 "=" 操作符可以让规划器使用索引扫描、
					 * 归并连接、哈希连接以及基于 EC 的过滤条件推导。
					 */
					eqexpr = makeNode(OpExpr);
					eqexpr->opno = expr->opno;
					eqexpr->opfuncid = expr->opfuncid;
					eqexpr->opresulttype = BOOLOID;
					eqexpr->opretset = expr->opretset;
					eqexpr->opcollid = expr->opcollid;
					eqexpr->inputcollid = expr->inputcollid;
					eqexpr->args = args;
					eqexpr->location = expr->location;

					return eval_const_expressions_mutator(negate_clause((Node *) eqexpr),
														  context);
				}
				else if (has_null_input)
				{
					/*
					 * 一个输入是可空的非常量表达式，另一个是显式 NULL 常量。我们可以将其转换为
					 * 带 !argisrow 的 NullTest，这更易于优化。
					 */

					NullTest   *nt = makeNode(NullTest);

					nt->arg = (Expr *) (IsA(linitial(args), Const) ?
										lsecond(args) : linitial(args));
					nt->nulltesttype = IS_NOT_NULL;

					/*
					 * 无论 arg 是否为复合类型，argisrow = false 都是正确的
					 */
					nt->argisrow = false;
					nt->location = expr->location;

					return eval_const_expressions_mutator((Node *) nt, context);
				}

				/*
				 * 该表达式无法进一步简化，因此使用可能已简化的参数构建并返回替代的
				 * DistinctExpr 节点。
				 */
				newexpr = makeNode(DistinctExpr);
				newexpr->opno = expr->opno;
				newexpr->opfuncid = expr->opfuncid;
				newexpr->opresulttype = expr->opresulttype;
				newexpr->opretset = expr->opretset;
				newexpr->opcollid = expr->opcollid;
				newexpr->inputcollid = expr->inputcollid;
				newexpr->args = args;
				newexpr->location = expr->location;
				return (Node *) newexpr;
			}
		case T_NullIfExpr:
			{
				NullIfExpr *expr;
				ListCell   *arg;
				bool		has_nonconst_input = false;

				/* 拷贝该节点并对其参数做常量简化 */
				expr = (NullIfExpr *) ece_generic_processing(node);

				/* 如果任一参数为 NULL，它们就不可能相等 */
				foreach(arg, expr->args)
				{
					if (!IsA(lfirst(arg), Const))
						has_nonconst_input = true;
					else if (((Const *) lfirst(arg))->constisnull)
						return (Node *) linitial(expr->args);
				}

				/*
				 * 在检查该函数是否允许求值之前，需要获取底层函数的 OID。
				 */
				set_opfuncid((OpExpr *) expr);

				if (!has_nonconst_input &&
					ece_function_is_safe(expr->opfuncid, context))
					return ece_evaluate_expr(expr);

				return (Node *) expr;
			}
		case T_ScalarArrayOpExpr:
			{
				ScalarArrayOpExpr *saop;

				/* 拷贝该节点并对其参数做常量简化 */
				saop = (ScalarArrayOpExpr *) ece_generic_processing(node);

				/* 确保我们知道底层函数 */
				set_sa_opfuncid(saop);

				/*
				 * 如果所有参数都是 Const，且它是安全函数，则可以折叠为常量
				 */
				if (ece_all_arguments_const(saop) &&
					ece_function_is_safe(saop->opfuncid, context))
					return ece_evaluate_expr(saop);
				return (Node *) saop;
			}
		case T_BoolExpr:
			{
				BoolExpr   *expr = (BoolExpr *) node;

				switch (expr->boolop)
				{
					case OR_EXPR:
						{
							List	   *newargs;
							bool		haveNull = false;
							bool		forceTrue = false;

							newargs = simplify_or_arguments(expr->args,
															context,
															&haveNull,
															&forceTrue);
							if (forceTrue)
								return makeBoolConst(true, false);
							if (haveNull)
								newargs = lappend(newargs,
												  makeBoolConst(false, true));
							/* 如果所有输入都是 FALSE，结果为 FALSE */
							if (newargs == NIL)
								return makeBoolConst(false, false);

							/*
							 * 如果只有一个非常量或 NULL 输入，它就是结果
							 */
							if (list_length(newargs) == 1)
								return (Node *) linitial(newargs);
							/* 否则仍需要一个 OR 节点 */
							return (Node *) make_orclause(newargs);
						}
					case AND_EXPR:
						{
							List	   *newargs;
							bool		haveNull = false;
							bool		forceFalse = false;

							newargs = simplify_and_arguments(expr->args,
															 context,
															 &haveNull,
															 &forceFalse);
							if (forceFalse)
								return makeBoolConst(false, false);
							if (haveNull)
								newargs = lappend(newargs,
												  makeBoolConst(false, true));
							/* 如果所有输入都是 TRUE，结果为 TRUE */
							if (newargs == NIL)
								return makeBoolConst(true, false);

							/*
							 * 如果只有一个非常量或 NULL 输入，它就是结果
							 */
							if (list_length(newargs) == 1)
								return (Node *) linitial(newargs);
							/* 否则仍需要一个 AND 节点 */
							return (Node *) make_andclause(newargs);
						}
					case NOT_EXPR:
						{
							Node	   *arg;

							Assert(list_length(expr->args) == 1);
							arg = eval_const_expressions_mutator(linitial(expr->args),
																 context);

							/*
							 * 使用 negate_clause() 检查是否可以简化掉该 NOT。
							 */
							return negate_clause(arg);
						}
					default:
						elog(ERROR, "unrecognized boolop: %d",
							 (int) expr->boolop);
						break;
				}
				break;
			}
		case T_JsonValueExpr:
			{
				JsonValueExpr *jve = (JsonValueExpr *) node;
				Node	   *raw_expr = (Node *) jve->raw_expr;
				Node	   *formatted_expr = (Node *) jve->formatted_expr;

				/*
				 * 如果可以将 formatted_expr 折叠为常量，就能完全省略 JsonValueExpr。否则我们
				 * 还必须处理 raw_expr。不过 JsonFormat 是一个扁平节点，无需简化，只需拷贝。
				 */
				formatted_expr = eval_const_expressions_mutator(formatted_expr,
																context);
				if (formatted_expr && IsA(formatted_expr, Const))
					return formatted_expr;

				raw_expr = eval_const_expressions_mutator(raw_expr, context);

				return (Node *) makeJsonValueExpr((Expr *) raw_expr,
												  (Expr *) formatted_expr,
												  copyObject(jve->format));
			}
		case T_JsonConstructorExpr:
			{
				JsonConstructorExpr *jce = (JsonConstructorExpr *) node;
				JsonConstructorExpr *newjce;
				Node	   *save_case_val;

				/*
				 * JSCTOR_JSON_ARRAY_QUERY 在其 func 字段中携带一个预先构建的可执行形式
				 * （一个用 COALESCE 包裹的 JSON_ARRAYAGG 子查询，在语义分析期间构建）。
				 * 将该节点替换为该表达式并继续简化。
				 */
				if (jce->type == JSCTOR_JSON_ARRAY_QUERY)
					return eval_const_expressions_mutator((Node *) jce->func,
														  context);

				/*
				 * 拷贝该节点并对其参数做常量简化。这里不能使用 ece_generic_processing()，
				 * 因为我们只希望在处理 coercion 期间修改 case_val。
				 */
				newjce = makeNode(JsonConstructorExpr);
				memcpy(newjce, jce, sizeof(JsonConstructorExpr));
				newjce->args = (List *)
					eval_const_expressions_mutator((Node *) jce->args,
												   context);
				newjce->func = (Expr *)
					eval_const_expressions_mutator((Node *) jce->func,
												   context);

				/*
				 * 为 coercion 中包含的 CaseTestExpr 节点做好设置。我们必须防止它吸收任何
				 * 外层 CASE 值。
				 */
				save_case_val = context->case_val;
				context->case_val = NULL;

				newjce->coercion = (Expr *)
					eval_const_expressions_mutator((Node *) jce->coercion,
												   context);

				context->case_val = save_case_val;

				return (Node *) newjce;
			}
		case T_SubPlan:
		case T_AlternativeSubPlan:

			/*
			 * 原样返回 SubPlan --- 对它做任何处理都太晚了。这可能发生在估算模式中，
			 * 该模式在 SubPlan 创建之后运行。
			 */
			return node;
		case T_RelabelType:
			{
				RelabelType *relabel = (RelabelType *) node;
				Node	   *arg;

				/* 简化输入 ... */
				arg = eval_const_expressions_mutator((Node *) relabel->arg,
													 context);
				/* ... 如果需要，再附加上一个新的 RelabelType 节点 */
				return applyRelabelType(arg,
										relabel->resulttype,
										relabel->resulttypmod,
										relabel->resultcollid,
										relabel->relabelformat,
										relabel->location,
										true);
			}
		case T_CoerceViaIO:
			{
				CoerceViaIO *expr = (CoerceViaIO *) node;
				List	   *args;
				Oid			outfunc;
				bool		outtypisvarlena;
				Oid			infunc;
				Oid			intypioparam;
				Expr	   *simple;
				CoerceViaIO *newexpr;

				/* 构造 List 以便使用 simplify_function */
				args = list_make1(expr->arg);

				/*
				 * CoerceViaIO 表示先调用源类型的输出函数，再调用结果类型的输入函数。因此，
				 * 尝试把它当作这两个函数调用的叠加来简化。首先我们需要知道这两个函数是什么。
				 *
				 * 注意假定强制转换函数不关心输入排序规则，因此直接为其传入 InvalidOid。
				 */
				getTypeOutputInfo(exprType((Node *) expr->arg),
								  &outfunc, &outtypisvarlena);
				getTypeInputInfo(expr->resulttype,
								 &infunc, &intypioparam);

				simple = simplify_function(outfunc,
										   CSTRINGOID, -1,
										   InvalidOid,
										   InvalidOid,
										   &args,
										   false,
										   true,
										   true,
										   context);
				if (simple)		/* 成功简化输出函数 */
				{
					/*
					 * 输入函数可能需要 1 到 3 个参数。我们始终提供全部三个，相信下游不会有
					 * 任何抱怨。
					 */
					args = list_make3(simple,
									  makeConst(OIDOID,
												-1,
												InvalidOid,
												sizeof(Oid),
												ObjectIdGetDatum(intypioparam),
												false,
												true),
									  makeConst(INT4OID,
												-1,
												InvalidOid,
												sizeof(int32),
												Int32GetDatum(-1),
												false,
												true));

					simple = simplify_function(infunc,
											   expr->resulttype, -1,
											   expr->resultcollid,
											   InvalidOid,
											   &args,
											   false,
											   false,
											   true,
											   context);
					if (simple) /* 成功简化输入函数 */
						return (Node *) simple;
				}

				/*
				 * 该表达式无法进一步简化，因此使用可能已简化的参数构建并返回替代的
				 * CoerceViaIO 节点。
				 */
				newexpr = makeNode(CoerceViaIO);
				newexpr->arg = (Expr *) linitial(args);
				newexpr->resulttype = expr->resulttype;
				newexpr->resultcollid = expr->resultcollid;
				newexpr->coerceformat = expr->coerceformat;
				newexpr->location = expr->location;
				return (Node *) newexpr;
			}
		case T_ArrayCoerceExpr:
			{
				ArrayCoerceExpr *ac = makeNode(ArrayCoerceExpr);
				Node	   *save_case_val;

				/*
				 * 拷贝该节点并对其参数做常量简化。这里不能使用 ece_generic_processing()，
				 * 因为我们只希望在处理 elemexpr 期间修改 case_val。
				 */
				memcpy(ac, node, sizeof(ArrayCoerceExpr));
				ac->arg = (Expr *)
					eval_const_expressions_mutator((Node *) ac->arg,
												   context);

				/*
				 * 为 elemexpr 中包含的 CaseTestExpr 节点做好设置。我们必须防止它吸收任何
				 * 外层 CASE 值。
				 */
				save_case_val = context->case_val;
				context->case_val = NULL;

				ac->elemexpr = (Expr *)
					eval_const_expressions_mutator((Node *) ac->elemexpr,
												   context);

				context->case_val = save_case_val;

				/*
				 * 如果参数是常量且逐元素表达式是不可变的，我们就可以将整个表达式简化为
				 * 常量。例外：尽管出于历史原因 contain_mutable_functions 将
				 * CoerceToDomain 视为不可变，此处我们不这样做；这确保转换为域数组时不会
				 * 在运行时之前应用域约束。
				 */
				if (ac->arg && IsA(ac->arg, Const) &&
					ac->elemexpr && !IsA(ac->elemexpr, CoerceToDomain) &&
					!contain_mutable_functions((Node *) ac->elemexpr))
					return ece_evaluate_expr(ac);

				return (Node *) ac;
			}
		case T_CollateExpr:
			{
				/*
				 * 我们用 RelabelType 替换 CollateExpr，以提高表达式表示的一致性，从而简化
				 * 表达式比较。因此这里看起来与 RelabelType 情况非常相似，我们可以应用相同
				 * 的优化以避免不必要的 RelabelType。
				 */
				CollateExpr *collate = (CollateExpr *) node;
				Node	   *arg;

				/* 简化输入 ... */
				arg = eval_const_expressions_mutator((Node *) collate->arg,
													 context);
				/* ... 如果需要，再附加上一个新的 RelabelType 节点 */
				return applyRelabelType(arg,
										exprType(arg),
										exprTypmod(arg),
										collate->collOid,
										COERCE_IMPLICIT_CAST,
										collate->location,
										true);
			}
		case T_CaseExpr:
			{
				/*----------
				 * 如果存在常量条件子句，CASE 表达式就可以被简化：
				 * 		FALSE（或 NULL）：丢弃该分支
				 * 		TRUE：丢弃所有剩余分支
				 * 如果第一个非 FALSE 分支是常量 TRUE，我们可以将整个 CASE 简化为该分支的
				 * 表达式。如果没有非 FALSE 分支，我们将整个 CASE 简化为默认结果（ELSE）。
				 *
				 * 如果面对的是带有常量测试表达式的简单形式 CASE，我们会将所包含的
				 * CaseTestExpr 占位符节点替换为该常量值，从而有机会归约常量测试条件。
				 * 例如，这使得
				 * 		CASE 0 WHEN 0 THEN 1 ELSE 1/0 END
				 * 可以归约为 1，而不会引发除零错误。注意当测试表达式是常量时，我们不必将其
				 * 包含在结果 CASE 中；例如
				 * 		CASE 0 WHEN x THEN y ELSE z END
				 * 会被解析器转换为
				 * 		CASE 0 WHEN CaseTestExpr = x THEN y ELSE z END
				 * 我们可以将其简化为
				 * 		CASE WHEN 0 = x THEN y ELSE z END
				 * 执行器在执行 CASE 时无需对 "arg" 表达式求值，因为任何可能引用它的
				 * CaseTestExpr 都已经被替换为常量了。
				 * ----------
				 */
				CaseExpr   *caseexpr = (CaseExpr *) node;
				CaseExpr   *newcase;
				Node	   *save_case_val;
				Node	   *newarg;
				List	   *newargs;
				bool		const_true_cond;
				Node	   *defresult = NULL;
				ListCell   *arg;

				/* 简化测试表达式（如果有） */
				newarg = eval_const_expressions_mutator((Node *) caseexpr->arg,
														context);

				/* 为所包含的 CaseTestExpr 节点做好设置 */
				save_case_val = context->case_val;
				if (newarg && IsA(newarg, Const))
				{
					context->case_val = newarg;
					newarg = NULL;	/* 不再需要，见上文 */
				}
				else
					context->case_val = NULL;

				/* 简化 WHEN 子句 */
				newargs = NIL;
				const_true_cond = false;
				foreach(arg, caseexpr->args)
				{
					CaseWhen   *oldcasewhen = lfirst_node(CaseWhen, arg);
					Node	   *casecond;
					Node	   *caseresult;

					/* 简化此分支的测试条件 */
					casecond = eval_const_expressions_mutator((Node *) oldcasewhen->expr,
															  context);

					/*
					 * 如果测试条件是常量 FALSE（或 NULL），则直接丢弃此 WHEN 子句，不处理其
					 * 结果。
					 */
					if (casecond && IsA(casecond, Const))
					{
						Const	   *const_input = (Const *) casecond;

						if (const_input->constisnull ||
							!DatumGetBool(const_input->constvalue))
							continue;	/* 丢弃条件为 FALSE 的分支 */
						/* 否则它是常量 TRUE */
						const_true_cond = true;
					}

					/* 简化此分支的结果值 */
					caseresult = eval_const_expressions_mutator((Node *) oldcasewhen->result,
																context);

					/* 如果测试条件不是常量，则发出一个新的 WHEN 节点 */
					if (!const_true_cond)
					{
						CaseWhen   *newcasewhen = makeNode(CaseWhen);

						newcasewhen->expr = (Expr *) casecond;
						newcasewhen->result = (Expr *) caseresult;
						newcasewhen->location = oldcasewhen->location;
						newargs = lappend(newargs, newcasewhen);
						continue;
					}

					/*
					 * 找到了 TRUE 条件，因此剩余所有分支都不可达。我们将该结果视为默认结果。
					 */
					defresult = caseresult;
					break;
				}

				/* 简化默认结果，除非我们在上面替换了它 */
				if (!const_true_cond)
					defresult = eval_const_expressions_mutator((Node *) caseexpr->defresult,
															   context);

				context->case_val = save_case_val;

				/*
				 * 如果没有非 FALSE 分支，CASE 简化为默认结果
				 */
				if (newargs == NIL)
					return defresult;
				/* 否则我们需要一个新的 CASE 节点 */
				newcase = makeNode(CaseExpr);
				newcase->casetype = caseexpr->casetype;
				newcase->casecollid = caseexpr->casecollid;
				newcase->arg = (Expr *) newarg;
				newcase->args = newargs;
				newcase->defresult = (Expr *) defresult;
				newcase->location = caseexpr->location;
				return (Node *) newcase;
			}
		case T_CaseTestExpr:
			{
				/*
				 * 如果我们知道当前 CASE 构造的常量测试值，就用它替换占位符。否则原样返回
				 * 占位符。
				 */
				if (context->case_val)
					return copyObject(context->case_val);
				else
					return copyObject(node);
			}
		case T_SubscriptingRef:
		case T_ArrayExpr:
		case T_RowExpr:
		case T_MinMaxExpr:
			{
				/*
				 * 对于自身处理已知为不可变、且除 "若所有输入都是常量则简化" 之外无需更多
				 * 技巧的节点类型的通用处理。
				 *
				 * 以这种方式处理 SubscriptingRef 假定下标读取和赋值都是不可变的。这限制
				 * 了特定类型的下标实现；也许将来我们应该放宽这一点。
				 *
				 * 以这种方式处理 MinMaxExpr 相当于假定它调用的 btree 比较函数是不可变的；
				 * 见 contain_mutable_functions_walker 中的推理。
				 */

				/* 拷贝该节点并对其参数做常量简化 */
				node = ece_generic_processing(node);
				/* 如果所有参数都是 Const，则可以折叠为常量 */
				if (ece_all_arguments_const(node))
					return ece_evaluate_expr(node);
				return node;
			}
		case T_CoalesceExpr:
			{
				CoalesceExpr *coalesceexpr = (CoalesceExpr *) node;
				CoalesceExpr *newcoalesce;
				List	   *newargs;
				ListCell   *arg;

				newargs = NIL;
				foreach(arg, coalesceexpr->args)
				{
					Node	   *e;

					e = eval_const_expressions_mutator((Node *) lfirst(arg),
													   context);

					/*
					 * 我们可以从列表中移除 NULL 常量。对于不可空表达式，如果它前面没有任何
					 * 非 NULL 常量表达式，那么它就是结果。否则它是下一个参数，但我们可以丢弃
					 * 后续参数，因为它们永远不会被到达。
					 */
					if (IsA(e, Const))
					{
						if (((Const *) e)->constisnull)
							continue;	/* 丢弃 NULL 常量 */
						if (newargs == NIL)
							return e;	/* 首个表达式 */
						newargs = lappend(newargs, e);
						break;
					}
					if (expr_is_nonnullable(context->root, (Expr *) e,
											NOTNULL_SOURCE_HASHTABLE))
					{
						if (newargs == NIL)
							return e;	/* 首个表达式 */
						newargs = lappend(newargs, e);
						break;
					}

					newargs = lappend(newargs, e);
				}

				/*
				 * 如果所有参数都是常量 NULL，结果就是 NULL
				 */
				if (newargs == NIL)
					return (Node *) makeNullConst(coalesceexpr->coalescetype,
												  -1,
												  coalesceexpr->coalescecollid);

				/*
				 * 如果恰好只剩一个存活参数，我们就不再需要 COALESCE 了：结果就是该参数
				 */
				if (list_length(newargs) == 1)
					return (Node *) linitial(newargs);

				newcoalesce = makeNode(CoalesceExpr);
				newcoalesce->coalescetype = coalesceexpr->coalescetype;
				newcoalesce->coalescecollid = coalesceexpr->coalescecollid;
				newcoalesce->args = newargs;
				newcoalesce->location = coalesceexpr->location;
				return (Node *) newcoalesce;
			}
		case T_SQLValueFunction:
			{
				/*
				 * SQLValueFunction 的所有变体都是稳定（stable）的，因此如果我们正在估算
				 * 表达式的值，就应该计算当前函数值。否则直接拷贝。
				 */
				SQLValueFunction *svf = (SQLValueFunction *) node;

				if (context->estimate)
					return (Node *) evaluate_expr((Expr *) svf,
												  svf->type,
												  svf->typmod,
												  InvalidOid);
				else
					return copyObject((Node *) svf);
			}
		case T_XmlExpr:
			{
				/*
				 * XmlExpr 的某些变体是不可变的。其他变体仅是稳定的，但在估算模式下仍然
				 * 可以简化它们。
				 */
				node = ece_generic_processing(node);
				if ((context->estimate ||
					 xmlexpr_is_immutable((XmlExpr *) node)) &&
					ece_all_arguments_const(node))
					return ece_evaluate_expr(node);
				return node;
			}
		case T_FieldSelect:
			{
				/*
				 * 我们可以将从整行 Var 中选择字段的操作优化为简单的 Var。（此情况不会由
				 * 解析器直接生成，因为 ParseComplexProjection 会将其短路。但在简化函数
				 * 时可能会出现。）此外，我们也可以优化从 RowExpr 构造（当然还有从常量）
				 * 中选择字段的操作。
				 *
				 * 然而，这样替换整行 Var 存在一个陷阱：如果我们已经为源关系构建了关系
				 * 目标列表，那么整行 Var 已被安排由关系扫描生成，而简单 Var 大概没有，
				 * 这将导致 setrefs.c 中出现失败。在处理简单的单层查询时这不是问题，因为
				 * 表达式简化总是先发生。但对于来自子查询的 lateral 引用，这是一个风险。
				 * 为避免此类失败，不要优化上层引用。
				 *
				 * 我们还必须检查该字段的声明类型是否仍与创建 FieldSelect 时一致 --- 如果
				 * 有人对行类型执行了 ALTER COLUMN TYPE，这可能会发生变化。如果不一致，
				 * 我们跳过该优化；该情况可能会在运行时失败，但那不是我们这里的问题。
				 */
				FieldSelect *fselect = (FieldSelect *) node;
				FieldSelect *newfselect;
				Node	   *arg;

				arg = eval_const_expressions_mutator((Node *) fselect->arg,
													 context);
				if (arg && IsA(arg, Var) &&
					((Var *) arg)->varattno == InvalidAttrNumber &&
					((Var *) arg)->varlevelsup == 0)
				{
					if (rowtype_field_matches(((Var *) arg)->vartype,
											  fselect->fieldnum,
											  fselect->resulttype,
											  fselect->resulttypmod,
											  fselect->resultcollid))
					{
						Var		   *newvar;

						newvar = makeVar(((Var *) arg)->varno,
										 fselect->fieldnum,
										 fselect->resulttype,
										 fselect->resulttypmod,
										 fselect->resultcollid,
										 ((Var *) arg)->varlevelsup);
						/* 新 Var 与旧 Var 具有相同的 OLD/NEW 返回类型 */
						newvar->varreturningtype = ((Var *) arg)->varreturningtype;
						/* 新 Var 可被与旧 Var 相同的关系置空 */
						newvar->varnullingrels = ((Var *) arg)->varnullingrels;
						return (Node *) newvar;
					}
				}
				if (arg && IsA(arg, RowExpr))
				{
					RowExpr    *rowexpr = (RowExpr *) arg;

					if (fselect->fieldnum > 0 &&
						fselect->fieldnum <= list_length(rowexpr->args))
					{
						Node	   *fld = (Node *) list_nth(rowexpr->args,
															fselect->fieldnum - 1);

						if (rowtype_field_matches(rowexpr->row_typeid,
												  fselect->fieldnum,
												  fselect->resulttype,
												  fselect->resulttypmod,
												  fselect->resultcollid) &&
							fselect->resulttype == exprType(fld) &&
							fselect->resulttypmod == exprTypmod(fld) &&
							fselect->resultcollid == exprCollation(fld))
							return fld;
					}
				}
				newfselect = makeNode(FieldSelect);
				newfselect->arg = (Expr *) arg;
				newfselect->fieldnum = fselect->fieldnum;
				newfselect->resulttype = fselect->resulttype;
				newfselect->resulttypmod = fselect->resulttypmod;
				newfselect->resultcollid = fselect->resultcollid;
				if (arg && IsA(arg, Const))
				{
					Const	   *con = (Const *) arg;

					if (rowtype_field_matches(con->consttype,
											  newfselect->fieldnum,
											  newfselect->resulttype,
											  newfselect->resulttypmod,
											  newfselect->resultcollid))
						return ece_evaluate_expr(newfselect);
				}
				return (Node *) newfselect;
			}
		case T_NullTest:
			{
				NullTest   *ntest = (NullTest *) node;
				NullTest   *newntest;
				Node	   *arg;

				arg = eval_const_expressions_mutator((Node *) ntest->arg,
													 context);
				if (ntest->argisrow && arg && IsA(arg, RowExpr))
				{
					/*
					 * 我们将 ROW(...) IS [NOT] NULL 拆分为对其各个组成字段的独立测试。这种
					 * 形式通常求值效率更高，也更易于优化。
					 */
					RowExpr    *rarg = (RowExpr *) arg;
					List	   *newargs = NIL;
					ListCell   *l;

					foreach(l, rarg->args)
					{
						Node	   *relem = (Node *) lfirst(l);

						/*
						 * 如果常量字段的可空性与测试相反，它会否定整个 NullTest；否则可以丢弃它。
						 */
						if (relem && IsA(relem, Const))
						{
							Const	   *carg = (Const *) relem;

							if (carg->constisnull ?
								(ntest->nulltesttype == IS_NOT_NULL) :
								(ntest->nulltesttype == IS_NULL))
								return makeBoolConst(false, false);
							continue;
						}

						/*
						 * 如果测试是 IS NULL，已证明非空的字段会否定整个 NullTest；否则可以丢弃它。
						 */
						if (relem &&
							expr_is_nonnullable(context->root, (Expr *) relem,
												NOTNULL_SOURCE_HASHTABLE))
						{
							if (ntest->nulltesttype == IS_NULL)
								return makeBoolConst(false, false);
							continue;
						}

						/*
						 * 否则，为此字段创建一个标量（argisrow == false）NullTest。需要标量语义
						 * 是因为 IS [NOT] NULL 不会递归；参见 ExecEvalRowNullInt() 中的注释。
						 */
						newntest = makeNode(NullTest);
						newntest->arg = (Expr *) relem;
						newntest->nulltesttype = ntest->nulltesttype;
						newntest->argisrow = false;
						newntest->location = ntest->location;
						newargs = lappend(newargs, newntest);
					}
					/* 如果所有输入都是常量，结果为 TRUE */
					if (newargs == NIL)
						return makeBoolConst(true, false);
					/* 如果只有一个非常量输入，它就是结果 */
					if (list_length(newargs) == 1)
						return (Node *) linitial(newargs);
					/* 否则需要一个 AND 节点 */
					return (Node *) make_andclause(newargs);
				}
				if (!ntest->argisrow && arg && IsA(arg, Const))
				{
					Const	   *carg = (Const *) arg;
					bool		result;

					switch (ntest->nulltesttype)
					{
						case IS_NULL:
							result = carg->constisnull;
							break;
						case IS_NOT_NULL:
							result = !carg->constisnull;
							break;
						default:
							elog(ERROR, "unrecognized nulltesttype: %d",
								 (int) ntest->nulltesttype);
							result = false; /* 避免编译器警告 */
							break;
					}

					return makeBoolConst(result, false);
				}
				if (!ntest->argisrow && arg &&
					expr_is_nonnullable(context->root, (Expr *) arg,
										NOTNULL_SOURCE_HASHTABLE))
				{
					bool		result;

					switch (ntest->nulltesttype)
					{
						case IS_NULL:
							result = false;
							break;
						case IS_NOT_NULL:
							result = true;
							break;
						default:
							elog(ERROR, "unrecognized nulltesttype: %d",
								 (int) ntest->nulltesttype);
							result = false; /* 避免编译器警告 */
							break;
					}

					return makeBoolConst(result, false);
				}

				newntest = makeNode(NullTest);
				newntest->arg = (Expr *) arg;
				newntest->nulltesttype = ntest->nulltesttype;
				newntest->argisrow = ntest->argisrow;
				newntest->location = ntest->location;
				return (Node *) newntest;
			}
		case T_BooleanTest:
			{
				/*
				 * 此分支本可以并入 ArrayExpr 等使用的通用处理中。但因为简化逻辑如此简单，
				 * 调用 evaluate_expr() 来执行它会带来沉重的开销。BooleanTest 大概足够常见，
				 * 值得保留这一专门实现。
				 */
				BooleanTest *btest = (BooleanTest *) node;
				BooleanTest *newbtest;
				Node	   *arg;

				arg = eval_const_expressions_mutator((Node *) btest->arg,
													 context);
				if (arg && IsA(arg, Const))
				{
					/*
					 * 如果 arg 是 Const，简化为常量。
					 */
					Const	   *carg = (Const *) arg;
					bool		result;

					switch (btest->booltesttype)
					{
						case IS_TRUE:
							result = (!carg->constisnull &&
									  DatumGetBool(carg->constvalue));
							break;
						case IS_NOT_TRUE:
							result = (carg->constisnull ||
									  !DatumGetBool(carg->constvalue));
							break;
						case IS_FALSE:
							result = (!carg->constisnull &&
									  !DatumGetBool(carg->constvalue));
							break;
						case IS_NOT_FALSE:
							result = (carg->constisnull ||
									  DatumGetBool(carg->constvalue));
							break;
						case IS_UNKNOWN:
							result = carg->constisnull;
							break;
						case IS_NOT_UNKNOWN:
							result = !carg->constisnull;
							break;
						default:
							elog(ERROR, "unrecognized booltesttype: %d",
								 (int) btest->booltesttype);
							result = false; /* 避免编译器警告 */
							break;
					}

					return makeBoolConst(result, false);
				}
				if (arg &&
					expr_is_nonnullable(context->root, (Expr *) arg,
										NOTNULL_SOURCE_HASHTABLE))
				{
					/*
					 * 如果 arg 已证明非空，简化为布尔表达式或常量。
					 */
					switch (btest->booltesttype)
					{
						case IS_TRUE:
						case IS_NOT_FALSE:
							return arg;

						case IS_FALSE:
						case IS_NOT_TRUE:
							return (Node *) make_notclause((Expr *) arg);

						case IS_UNKNOWN:
							return makeBoolConst(false, false);

						case IS_NOT_UNKNOWN:
							return makeBoolConst(true, false);

						default:
							elog(ERROR, "unrecognized booltesttype: %d",
								 (int) btest->booltesttype);
							break;
					}
				}

				newbtest = makeNode(BooleanTest);
				newbtest->arg = (Expr *) arg;
				newbtest->booltesttype = btest->booltesttype;
				newbtest->location = btest->location;
				return (Node *) newbtest;
			}
		case T_CoerceToDomain:
			{
				/*
				 * 如果该域当前没有约束，我们就用一个简单的 RelabelType 替换 CoerceToDomain
				 * 节点，这样既执行得快得多，也更易于后续优化。然后我们必须将计划标记为在域
				 * 约束发生变化时需要重建。
				 *
				 * 此外，在估算模式下，总是替换 CoerceToDomain 节点，相当于假设强制转换会
				 * 成功。
				 */
				CoerceToDomain *cdomain = (CoerceToDomain *) node;
				CoerceToDomain *newcdomain;
				Node	   *arg;

				arg = eval_const_expressions_mutator((Node *) cdomain->arg,
													 context);
				if (context->estimate ||
					!DomainHasConstraints(cdomain->resulttype, NULL))
				{
					/* 如果不是估算模式，则记录依赖 */
					if (context->root && !context->estimate)
						record_plan_type_dependency(context->root,
													cdomain->resulttype);

					/* 生成 RelabelType 以替代 CoerceToDomain */
					return applyRelabelType(arg,
											cdomain->resulttype,
											cdomain->resulttypmod,
											cdomain->resultcollid,
											cdomain->coercionformat,
											cdomain->location,
											true);
				}

				newcdomain = makeNode(CoerceToDomain);
				newcdomain->arg = (Expr *) arg;
				newcdomain->resulttype = cdomain->resulttype;
				newcdomain->resulttypmod = cdomain->resulttypmod;
				newcdomain->resultcollid = cdomain->resultcollid;
				newcdomain->coercionformat = cdomain->coercionformat;
				newcdomain->location = cdomain->location;
				return (Node *) newcdomain;
			}
		case T_PlaceHolderVar:
			{
				PlaceHolderVar *phv = (PlaceHolderVar *) node;

				/*
				 * 不要改动上层查询层级的 PHV：它的表达式属于那一层级，且已经由该层级预处理
				 * 过了。但我们确实会拷贝子树，只是为了符合此函数的 API 规范。
				 */
				if (phv->phlevelsup > 0)
					return copyObject(node);

				/*
				 * 在估算模式下，直接剥离整个 PlaceHolderVar 节点；这相当于估计其包含的值
				 * 不会被外连接置空。在常规模式下，我们只使用默认行为（即简化表达式但保留
				 * PlaceHolderVar 节点完好无损）。
				 */
				if (context->estimate)
					return eval_const_expressions_mutator((Node *) phv->phexpr,
														  context);
			}
			break;
		case T_ConvertRowtypeExpr:
			{
				ConvertRowtypeExpr *cre = castNode(ConvertRowtypeExpr, node);
				Node	   *arg;
				ConvertRowtypeExpr *newcre;

				arg = eval_const_expressions_mutator((Node *) cre->arg,
													 context);

				newcre = makeNode(ConvertRowtypeExpr);
				newcre->resulttype = cre->resulttype;
				newcre->convertformat = cre->convertformat;
				newcre->location = cre->location;

				/*
				 * 对于嵌套的 ConvertRowtypeExpr，我们可以将叶子行直接转换为最顶层的行格式，
				 * 而无需任何中间转换。（这之所以可行，是因为 ConvertRowtypeExpr 仅用于
				 * 继承树中的子到父转换，该转换按列名精确匹配，而中间结果中不存在的列不可能
				 * 出现在最终结果中。）
				 *
				 * 无需检查超过一层深度，因为上面的递归已经展平了其他所有嵌套。
				 */
				if (arg != NULL && IsA(arg, ConvertRowtypeExpr))
				{
					ConvertRowtypeExpr *argcre = (ConvertRowtypeExpr *) arg;

					arg = (Node *) argcre->arg;

					/*
					 * 确保外层隐式转换不会掩盖内层显式转换。
					 */
					if (newcre->convertformat == COERCE_IMPLICIT_CAST)
						newcre->convertformat = argcre->convertformat;
				}

				newcre->arg = (Expr *) arg;

				if (arg != NULL && IsA(arg, Const))
					return ece_evaluate_expr((Node *) newcre);
				return (Node *) newcre;
			}
		default:
			break;
	}

	/*
	 * 对于上面未处理的任何节点类型，原样拷贝节点但对其子表达式做常量简化。
	 * 对于行为在规划和执行之间可能变化的节点类型（例如 CurrentOfExpr），这是
	 * 正确的做法。对于本例程不认识的新节点类型，这也是安全的默认做法。
	 */
	return ece_generic_processing(node);
}

/*
 * eval_const_expressions 的子例程：检查非 Const 节点。
 *
 * 一旦发现非 Const 节点就可以立即中止递归。这对性能至关重要，否则
 * eval_const_expressions_mutator 在不可简化的树上会消耗 O(N^2) 时间。不过
 * 我们确实需要下降进入 List 节点，因为 expression_tree_walker 有时会直接在
 * List 子树上调用遍历函数。
 */
static bool
contain_non_const_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Const))
		return false;
	if (IsA(node, List))
		return expression_tree_walker(node, contain_non_const_walker, context);
	/* 否则，中止树遍历并返回 true */
	return true;
}

/*
 * eval_const_expressions 的子例程：检查函数是否允许求值
 */
static bool
ece_function_is_safe(Oid funcid, eval_const_expressions_context *context)
{
	char		provolatile = func_volatile(funcid);

	/*
	 * 通常我们只允许简化 immutable 函数。但为了估算，我们认为简化仅是 stable
	 * 的函数也是可以接受的；结果在规划期与执行期之间可能发生变化的风险，比起
	 * 完全无法估算该值来说是值得冒的。
	 */
	if (provolatile == PROVOLATILE_IMMUTABLE)
		return true;
	if (context->estimate && provolatile == PROVOLATILE_STABLE)
		return true;
	return false;
}

/*
 * eval_const_expressions 的子例程：处理 OR 子句的参数
 *
 * 这包括展平嵌套的 OR，以及递归调用 eval_const_expressions 来简化 OR 参数。
 *
 * 简化之后，OR 参数按如下方式处理：
 * 		非常量：保留
 * 		FALSE：丢弃（不影响结果）
 * 		TRUE：强制结果为 TRUE
 * 		NULL：仅保留一个
 * 我们必须保留一个 NULL 输入，因为当没有输入为 TRUE 且至少有一个为 NULL
 * 时，OR 表达式求值结果为 NULL。这里我们实际上并不把 NULL 加入结果，这应
 * 由调用方完成。
 *
 * 输出参数 *haveNull 和 *forceTrue 必须由调用方初始化为 false。如果在参数
 * 列表的任意位置检测到 NULL 常量或 TRUE 常量，它们将分别被设为 true。
 */
static List *
simplify_or_arguments(List *args,
					  eval_const_expressions_context *context,
					  bool *haveNull, bool *forceTrue)
{
	List	   *newargs = NIL;
	List	   *unprocessed_args;

	/*
	 * 我们希望确保紧跟在另一个 OR 下方的任何 OR 都被展平为单个 OR 列表，以便
	 * 简化后续推理。
	 *
	 * 为避免 eval_const_expressions 递归导致栈溢出，我们在这里采取了一些比较
	 * 紧张的写法：维护一个尚未处理的输入列表，通过将子项前置到待办列表而非递归
	 * 来处理嵌套 OR 的展平。现在解析器会从简单列表生成 N 参数 OR，因此这种
	 * 复杂度可能不像过去那么必要了，但我们不妨保留该逻辑。
	 */
	unprocessed_args = list_copy(args);
	while (unprocessed_args)
	{
		Node	   *arg = (Node *) linitial(unprocessed_args);

		unprocessed_args = list_delete_first(unprocessed_args);

		/* 按上述注释展平嵌套的 OR */
		if (is_orclause(arg))
		{
			List	   *subargs = ((BoolExpr *) arg)->args;
			List	   *oldlist = unprocessed_args;

			unprocessed_args = list_concat_copy(subargs, unprocessed_args);
			/* 也许过于紧张的代码，用于避免泄漏旧列表 */
			list_free(oldlist);
			continue;
		}

		/* 如果不是 OR，则简化它 */
		arg = eval_const_expressions_mutator(arg, context);

		/*
		 * 简化非 OR 子句产生一个 OR 虽然不太可能，但并非不可能。重新检查一下，
		 * 不过不必太紧张，因为这不是主流情况。特别是我们不担心把输入常量简化两次，
		 * 也不担心列表泄漏。
		 */
		if (is_orclause(arg))
		{
			List	   *subargs = ((BoolExpr *) arg)->args;

			unprocessed_args = list_concat_copy(subargs, unprocessed_args);
			continue;
		}

		/*
		 * 好的，我们得到了一个已常量简化的非 OR 参数。按上述注释处理它。
		 */
		if (IsA(arg, Const))
		{
			Const	   *const_input = (Const *) arg;

			if (const_input->constisnull)
				*haveNull = true;
			else if (DatumGetBool(const_input->constvalue))
			{
				*forceTrue = true;

				/*
				 * 一旦检测到 TRUE 结果，我们就可以立即退出循环。然而，如果将来我们增加了
				 * 不可移除函数的概念，就需要继续扫描。
				 */
				return NIL;
			}
			/* 否则可以丢弃常量 FALSE 输入 */
			continue;
		}

		/* 否则将简化后的参数发出到结果列表 */
		newargs = lappend(newargs, arg);
	}

	return newargs;
}

/*
 * eval_const_expressions 的子例程：处理 AND 子句的参数
 *
 * 这包括展平嵌套的 AND，以及递归调用 eval_const_expressions 来简化 AND
 * 参数。
 *
 * 简化之后，AND 参数按如下方式处理：
 * 		非常量：保留
 * 		TRUE：丢弃（不影响结果）
 * 		FALSE：强制结果为 FALSE
 * 		NULL：仅保留一个
 * 我们必须保留一个 NULL 输入，因为当没有输入为 FALSE 且至少有一个为 NULL
 * 时，AND 表达式求值结果为 NULL。这里我们实际上并不把 NULL 加入结果，这应
 * 由调用方完成。
 *
 * 输出参数 *haveNull 和 *forceFalse 必须由调用方初始化为 false。如果在参数
 * 列表的任意位置检测到 NULL 常量或 FALSE 常量，它们将分别被设为 true。
 */
static List *
simplify_and_arguments(List *args,
					   eval_const_expressions_context *context,
					   bool *haveNull, bool *forceFalse)
{
	List	   *newargs = NIL;
	List	   *unprocessed_args;

	/* 参见 simplify_or_arguments 中的注释 */
	unprocessed_args = list_copy(args);
	while (unprocessed_args)
	{
		Node	   *arg = (Node *) linitial(unprocessed_args);

		unprocessed_args = list_delete_first(unprocessed_args);

		/* 按上述注释展平嵌套的 AND */
		if (is_andclause(arg))
		{
			List	   *subargs = ((BoolExpr *) arg)->args;
			List	   *oldlist = unprocessed_args;

			unprocessed_args = list_concat_copy(subargs, unprocessed_args);
			/* 也许过于紧张的代码，用于避免泄漏旧列表 */
			list_free(oldlist);
			continue;
		}

		/* 如果不是 AND，则简化它 */
		arg = eval_const_expressions_mutator(arg, context);

		/*
		 * 简化非 AND 子句产生一个 AND 虽然不太可能，但并非不可能。重新检查一下，
		 * 不过不必太紧张，因为这不是主流情况。特别是我们不担心把输入常量简化两次，
		 * 也不担心列表泄漏。
		 */
		if (is_andclause(arg))
		{
			List	   *subargs = ((BoolExpr *) arg)->args;

			unprocessed_args = list_concat_copy(subargs, unprocessed_args);
			continue;
		}

		/*
		 * 好的，我们得到了一个已常量简化的非 AND 参数。按上述注释处理它。
		 */
		if (IsA(arg, Const))
		{
			Const	   *const_input = (Const *) arg;

			if (const_input->constisnull)
				*haveNull = true;
			else if (!DatumGetBool(const_input->constvalue))
			{
				*forceFalse = true;

				/*
				 * 一旦检测到 FALSE 结果，我们就可以立即退出循环。然而，如果将来我们增加了
				 * 不可移除函数的概念，就需要继续扫描。
				 */
				return NIL;
			}
			/* 否则可以丢弃常量 TRUE 输入 */
			continue;
		}

		/* 否则将简化后的参数发出到结果列表 */
		newargs = lappend(newargs, arg);
	}

	return newargs;
}

/*
 * eval_const_expressions 的子例程：尝试简化布尔相等或不等条件
 *
 * 输入为操作符 OID 以及该操作符已简化的参数。如果成功则返回简化后的表达式，
 * 如果无法简化则返回 NULL。
 *
 * 这里的思路是将 "x = true" 归约为 "x"、将 "x = false" 归约为 "NOT x"，
 * 或类似地将 "x <> true" 归约为 "NOT x"、将 "x <> false" 归约为 "x"。
 * 这本身只有微小的用处，但在常量折叠阶段完成它可确保我们在例如部分索引匹配
 * 时能够将这些形式识别为等价。
 *
 * 只有在 simplify_function 失败时我们才会来到这里；因此不可能看到两个常量
 * 输入，也不可能看到常量 NULL 输入。
 */
static Node *
simplify_boolean_equality(Oid opno, List *args)
{
	Node	   *leftop;
	Node	   *rightop;

	Assert(list_length(args) == 2);
	leftop = linitial(args);
	rightop = lsecond(args);
	if (leftop && IsA(leftop, Const))
	{
		Assert(!((Const *) leftop)->constisnull);
		if (opno == BooleanEqualOperator)
		{
			if (DatumGetBool(((Const *) leftop)->constvalue))
				return rightop; /* true = foo */
			else
				return negate_clause(rightop);	/* false = foo */
		}
		else
		{
			if (DatumGetBool(((Const *) leftop)->constvalue))
				return negate_clause(rightop);	/* true <> foo */
			else
				return rightop; /* false <> foo */
		}
	}
	if (rightop && IsA(rightop, Const))
	{
		Assert(!((Const *) rightop)->constisnull);
		if (opno == BooleanEqualOperator)
		{
			if (DatumGetBool(((Const *) rightop)->constvalue))
				return leftop;	/* foo = true */
			else
				return negate_clause(leftop);	/* foo = false */
		}
		else
		{
			if (DatumGetBool(((Const *) rightop)->constvalue))
				return negate_clause(leftop);	/* foo <> true */
			else
				return leftop;	/* foo <> false */
		}
	}
	return NULL;
}

/*
 * eval_const_expressions 的子例程：尝试简化函数调用（原本可能是一个操作符；
 * 我们不关心）
 *
 * 输入为函数 OID、实际结果类型 OID（多态函数需要）、结果 typmod、结果排序
 * 规则、要用于该函数的输入排序规则、原始参数列表（除非 process_args 为
 * false，否则尚未常量简化）、以及一些标志；另外还有 eval_const_expressions
 * 的上下文数据。
 *
 * 如果成功则返回简化后的表达式，如果无法简化该函数调用则返回 NULL。
 *
 * 此函数还负责将命名表示法的参数列表转换为位置表示法，和/或添加所需的任何
 * 默认参数表达式；这有点粗糙，但它避免了额外获取该函数的 pg_proc 元组。
 * 出于这个原因，args 列表是按引用传递的。即使函数调用本身无法简化，也会完成
 * args 列表的转换和常量简化。
 */
static Expr *
simplify_function(Oid funcid, Oid result_type, int32 result_typmod,
				  Oid result_collid, Oid input_collid, List **args_p,
				  bool funcvariadic, bool process_args, bool allow_non_const,
				  eval_const_expressions_context *context)
{
	List	   *args = *args_p;
	HeapTuple	func_tuple;
	Form_pg_proc func_form;
	Expr	   *newexpr;

	/*
	 * 我们有三种简化策略：执行该函数以得到常量结果、使用变换函数生成替代节点树，
	 * 或内联展开函数定义体（仅适用于简单的 SQL 语言函数，但那是常见情况）。
	 * 每种情况都需要访问该函数的 pg_proc 元组，因此只获取一次。
	 *
	 * 注意：allow_non_const 标志会同时抑制第二种和第三种策略；因此如果
	 * !allow_non_const，simplify_function 只能返回 Const 或 NULL。不过参数列表
	 * 的重写无论如何都会发生。
	 */
	func_tuple = SearchSysCache1(PROCOID, ObjectIdGetDatum(funcid));
	if (!HeapTupleIsValid(func_tuple))
		elog(ERROR, "cache lookup failed for function %u", funcid);
	func_form = (Form_pg_proc) GETSTRUCT(func_tuple);

	/*
	 * 处理函数参数，除非调用方已经处理过了。
	 *
	 * 这里我们必须处理命名参数或默认参数，然后对整个参数列表递归应用
	 * eval_const_expressions。
	 */
	if (process_args)
	{
		args = expand_function_arguments(args, false, result_type, func_tuple);
		args = (List *) expression_tree_mutator((Node *) args,
												eval_const_expressions_mutator,
												context);
		/* 参数处理完毕，返回给调用方 */
		*args_p = args;
	}

	/* 现在尝试简化函数调用本身。 */

	newexpr = evaluate_function(funcid, result_type, result_typmod,
								result_collid, input_collid,
								args, funcvariadic,
								func_tuple, context);

	if (!newexpr && allow_non_const && OidIsValid(func_form->prosupport))
	{
		/*
		 * 构建一个 SupportRequestSimplify 节点传递给支持函数，指向一个包含已简化
		 * 参数列表的哑 FuncExpr 节点。我们采用这种方式，是为了无论目标函数实际如何
		 * 调用，都向支持函数呈现统一的接口。
		 */
		SupportRequestSimplify req;
		FuncExpr	fexpr;

		fexpr.xpr.type = T_FuncExpr;
		fexpr.funcid = funcid;
		fexpr.funcresulttype = result_type;
		fexpr.funcretset = func_form->proretset;
		fexpr.funcvariadic = funcvariadic;
		fexpr.funcformat = COERCE_EXPLICIT_CALL;
		fexpr.funccollid = result_collid;
		fexpr.inputcollid = input_collid;
		fexpr.args = args;
		fexpr.location = -1;

		req.type = T_SupportRequestSimplify;
		req.root = context->root;
		req.fcall = &fexpr;

		newexpr = (Expr *)
			DatumGetPointer(OidFunctionCall1(func_form->prosupport,
											 PointerGetDatum(&req)));

		/* 捕获可能出现的 API 误解 */
		Assert(newexpr != (Expr *) &fexpr);
	}

	if (!newexpr && allow_non_const)
		newexpr = inline_function(funcid, result_type, result_collid,
								  input_collid, args, funcvariadic,
								  func_tuple, context);

	ReleaseSysCache(func_tuple);

	return newexpr;
}

/*
 * simplify_aggref
 * 		调用 Aggref.aggfnoid 的 prosupport 函数，允许其判断能否简化该
 * 		Aggref。如果发生了转换，则返回新简化的节点；否则返回原始 Aggref。
 *
 * 更多细节见 supportnodes.h 中 SupportRequestSimplifyAggref 的注释。
 */
static Node *
simplify_aggref(Aggref *aggref, eval_const_expressions_context *context)
{
	Oid			prosupport = get_func_support(aggref->aggfnoid);

	if (OidIsValid(prosupport))
	{
		SupportRequestSimplifyAggref req;
		Node	   *newnode;

		/*
		 * 构建一个 SupportRequestSimplifyAggref 节点传递给支持函数。
		 */
		req.type = T_SupportRequestSimplifyAggref;
		req.root = context->root;
		req.aggref = aggref;

		newnode = (Node *) DatumGetPointer(OidFunctionCall1(prosupport,
															PointerGetDatum(&req)));

		/*
		 * 我们预期支持函数要么返回一个新 Node，要么返回 NULL（当无法简化时）。
		 */
		Assert(newnode != (Node *) aggref || newnode == NULL);

		if (newnode != NULL)
			return newnode;
	}

	return (Node *) aggref;
}

/*
 * var_is_nonnullable: 检查 Var 是否不可能为 NULL
 *
 * 如果该 Var 定义为 NOT NULL，且未被任何外连接或分组集置空，那么我们就能
 * 知道它不可能为 NULL。
 *
 * "source" 指定我们应从何处查找 NOT NULL 证明。
 */
bool
var_is_nonnullable(PlannerInfo *root, Var *var, NotNullSource source)
{
	Assert(IsA(var, Var));

	/* 跳过上层 Var */
	if (var->varlevelsup != 0)
		return false;

	/* 该 Var 是否可能被任何外连接或分组集置空？ */
	if (!bms_is_empty(var->varnullingrels))
		return false;

	/*
	 * 如果该 Var 具有非默认返回类型，那么无论是否存在任何 NOT NULL 约束，
	 * 它都可能为 NULL。例如，对于 INSERT，OLD.col 为 NULL；对于 DELETE，
	 * NEW.col 为 NULL。
	 */
	if (var->varreturningtype != VAR_RETURNING_DEFAULT)
		return false;

	/* 系统列不可能为 NULL */
	if (var->varattno < 0)
		return true;

	/* 我们不信任整行 Var */
	if (var->varattno == 0)
		return false;

	/* 检查该 Var 是否定义为 NOT NULL。 */
	switch (source)
	{
		case NOTNULL_SOURCE_RELOPT:
			{
				/*
				 * 我们从对应的 RelOptInfo 获取列的 NOT NULL 约束信息。
				 */
				RelOptInfo *rel;
				Bitmapset  *notnullattnums;

				rel = find_base_rel(root, var->varno);
				notnullattnums = rel->notnullattnums;

				return bms_is_member(var->varattno, notnullattnums);
			}
		case NOTNULL_SOURCE_HASHTABLE:
			{
				/*
				 * 我们从哈希表获取列的 NOT NULL 约束信息。
				 */
				RangeTblEntry *rte;
				Bitmapset  *notnullattnums;

				rte = planner_rt_fetch(var->varno, root);

				/* 我们只能对普通关系进行推理 */
				if (rte->rtekind != RTE_RELATION)
					return false;

				/*
				 * 我们必须跳过继承父表，因为部分子表可能对某列有 NOT NULL 约束，而其他子表
				 * 可能没有。不过分区表不会出现这种情况。
				 */
				if (rte->inh && rte->relkind != RELKIND_PARTITIONED_TABLE)
					return false;

				notnullattnums = find_relation_notnullatts(root, rte->relid);

				return bms_is_member(var->varattno, notnullattnums);
			}
		case NOTNULL_SOURCE_CATALOG:
			{
				/*
				 * 我们检查元组描述符中的 attnullability 字段。必须这样做而不是检查属性关系
				 * 中的 attnotnull 字段，因为对于无效（NOT VALID）的 NOT NULL 约束，
				 * attnotnull 也会被设置，而它不能保证不存在 NULL。
				 */
				RangeTblEntry *rte;
				Relation	rel;
				CompactAttribute *attr;
				bool		result;

				rte = planner_rt_fetch(var->varno, root);

				/* 我们只能对普通关系进行推理 */
				if (rte->rtekind != RTE_RELATION)
					return false;

				/*
				 * 我们必须跳过继承父表，因为部分子表可能对某列有 NOT NULL 约束，而其他子表
				 * 可能没有。不过分区表不会出现这种情况。
				 *
				 * 注意我们需要检查该关系是否确实有子表，因为我们可能尚未做过该检查。
				 */
				if (rte->inh && has_subclass(rte->relid) &&
					rte->relkind != RELKIND_PARTITIONED_TABLE)
					return false;

				/* 无需对关系加锁，因为它已经被锁住了 */
				rel = table_open(rte->relid, NoLock);
				attr = TupleDescCompactAttr(RelationGetDescr(rel),
											var->varattno - 1);
				result = (attr->attnullability == ATTNULLABLE_VALID);
				table_close(rel, NoLock);

				return result;
			}
		default:
			elog(ERROR, "unrecognized NotNullSource: %d",
				 (int) source);
			break;
	}

	return false;
}

/*
 * expr_is_nonnullable: 检查 Expr 是否不可能为 NULL
 *
 * 当且仅当给定的 "expr" 不可能产生 SQL NULL 时返回 true。
 *
 * source：指定我们应从何处查找 Var 的 NOT NULL 证明。
 * 	- NOTNULL_SOURCE_RELOPT：在已生成 RelOptInfo 时使用。我们直接从
 * 	该 Var 对应的 RelOptInfo 中获取可空性信息。
 * 	- NOTNULL_SOURCE_HASHTABLE：在尚无 RelOptInfo、但已将关系级非空约束
 * 	收集到全局哈希表时使用。
 * 	- NOTNULL_SOURCE_CATALOG：用于既无 RelOptInfo 也无哈希表的原始语法
 * 	解析树。在这种情况下，我们检查元组描述符中该列的 attnullability。
 *
 * 目前我们只支持有限的表达式类型集合。未来可以添加对更多节点类型的支持。
 */
bool
expr_is_nonnullable(PlannerInfo *root, Expr *expr, NotNullSource source)
{
	/* 由于此函数会递归，可能会被驱动至栈溢出 */
	check_stack_depth();

	switch (nodeTag(expr))
	{
		case T_Var:
			{
				if (root)
					return var_is_nonnullable(root, (Var *) expr, source);
			}
			break;
		case T_Const:
			return !((Const *) expr)->constisnull;
		case T_CoalesceExpr:
			{
				/*
				 * 当且仅当所有参数均为 NULL 时，CoalesceExpr 才返回 NULL。因此，如果至少
				 * 有一个参数可以证明非空，我们就能确定 CoalesceExpr 不可能为 NULL。
				 */
				CoalesceExpr *coalesceexpr = (CoalesceExpr *) expr;

				foreach_ptr(Expr, arg, coalesceexpr->args)
				{
					if (expr_is_nonnullable(root, arg, source))
						return true;
				}
			}
			break;
		case T_MinMaxExpr:
			{
				/*
				 * 与 CoalesceExpr 一样，只有当所有参数求值结果均为 NULL 时，MinMaxExpr
				 * 才返回 NULL。
				 */
				MinMaxExpr *minmaxexpr = (MinMaxExpr *) expr;

				foreach_ptr(Expr, arg, minmaxexpr->args)
				{
					if (expr_is_nonnullable(root, arg, source))
						return true;
				}
			}
			break;
		case T_CaseExpr:
			{
				/*
				 * 如果所有分支结果都非空，CASE 表达式就是非空的。我们还必须验证默认结果
				 * （ELSE）存在且非空。
				 */
				CaseExpr   *caseexpr = (CaseExpr *) expr;

				/* 默认结果必须存在且非空 */
				if (caseexpr->defresult == NULL ||
					!expr_is_nonnullable(root, caseexpr->defresult, source))
					return false;

				/* 所有分支结果都必须非空 */
				foreach_ptr(CaseWhen, casewhen, caseexpr->args)
				{
					if (!expr_is_nonnullable(root, casewhen->result, source))
						return false;
				}

				return true;
			}
			break;
		case T_ArrayExpr:
			{
				/*
				 * ARRAY[] 表达式始终返回一个有效的 Array 对象，即使它为空（ARRAY[]）或包含
				 * NULL（ARRAY[NULL]）。它永远不会求值为 SQL NULL。
				 */
				return true;
			}
		case T_NullTest:
			{
				/*
				 * IS NULL / IS NOT NULL 表达式始终返回布尔值。它永远不会返回 SQL NULL。
				 */
				return true;
			}
		case T_BooleanTest:
			{
				/*
				 * BooleanTest 表达式始终求值为布尔值。它永远不会返回 SQL NULL。
				 */
				return true;
			}
		case T_DistinctExpr:
			{
				/*
				 * IS DISTINCT FROM 永远不会返回 NULL，实际表现得好像 NULL 是一个普通数据
				 * 值一样。
				 */
				return true;
			}
		case T_RelabelType:
			{
				/*
				 * RelabelType 不会改变数据的可空性。当且仅当参数非空时，结果非空。
				 */
				return expr_is_nonnullable(root, ((RelabelType *) expr)->arg,
										   source);
			}
		default:
			break;
	}

	return false;
}

/*
 * expand_function_arguments: 根据需要将命名表示法参数转换为位置参数，和/或
 * 插入默认参数
 *
 * 返回 args 列表可能经过变换的版本。
 *
 * 如果 include_out_arguments 为 true，则 args 列表和结果包含 OUT 参数。
 *
 * 为了健全性检查，必须给定调用的预期结果类型。另外，我们要求调用方提供函数
 * 实际的 pg_proc 元组，而不仅仅是其 OID。
 *
 * 如果需要修改任何内容，输入参数列表会被拷贝而不是被修改。
 *
 * 注意：此函数也会应用于操作符参数列表，尽管它处理的情况在那里绝不应该出现。
 * 这应该没问题，因为如果无事可做，它会很快贯通返回。
 */
List *
expand_function_arguments(List *args, bool include_out_arguments,
						  Oid result_type, HeapTuple func_tuple)
{
	Form_pg_proc funcform = (Form_pg_proc) GETSTRUCT(func_tuple);
	Oid		   *proargtypes = funcform->proargtypes.values;
	int			pronargs = funcform->pronargs;
	bool		has_named_args = false;
	ListCell   *lc;

	/*
	 * 如果要求我们匹配 OUT 参数，则使用 proallargtypes 数组（它包含 OUT 参数）；
	 * 否则使用 proargtypes（它不包含）。当然，如果 proallargtypes 为空，我们
	 * 总是使用 proargtypes。（考虑到我们在这里可能无事可做，获取 proallargtypes
	 * 的开销高得令人讨厌，但幸好常见情况是 include_out_arguments == false。）
	 */
	if (include_out_arguments)
	{
		Datum		proallargtypes;
		bool		isNull;

		proallargtypes = SysCacheGetAttr(PROCOID, func_tuple,
										 Anum_pg_proc_proallargtypes,
										 &isNull);
		if (!isNull)
		{
			ArrayType  *arr = DatumGetArrayTypeP(proallargtypes);

			pronargs = ARR_DIMS(arr)[0];
			if (ARR_NDIM(arr) != 1 ||
				pronargs < 0 ||
				ARR_HASNULL(arr) ||
				ARR_ELEMTYPE(arr) != OIDOID)
				elog(ERROR, "proallargtypes is not a 1-D Oid array or it contains nulls");
			Assert(pronargs >= funcform->pronargs);
			proargtypes = (Oid *) ARR_DATA_PTR(arr);
		}
	}

	/* 是否存在任何命名参数？ */
	foreach(lc, args)
	{
		Node	   *arg = (Node *) lfirst(lc);

		if (IsA(arg, NamedArgExpr))
		{
			has_named_args = true;
			break;
		}
	}

	/* 如果是，必须应用 reorder_function_arguments */
	if (has_named_args)
	{
		args = reorder_function_arguments(args, pronargs, func_tuple);
		/* 重新检查参数类型并在需要时添加强制类型转换 */
		recheck_cast_function_args(args, result_type,
								   proargtypes, pronargs,
								   func_tuple);
	}
	else if (list_length(args) < pronargs)
	{
		/* 没有命名参数，但我们似乎缺少一些默认参数 */
		args = add_function_defaults(args, pronargs, func_tuple);
		/* 重新检查参数类型并在需要时添加强制类型转换 */
		recheck_cast_function_args(args, result_type,
								   proargtypes, pronargs,
								   func_tuple);
	}

	return args;
}

/*
 * reorder_function_arguments: 将命名表示法参数转换为位置参数
 *
 * 此函数还会根据需要插入默认参数值，因为不这样做就无法构成真正有效的位置
 * 调用。
 */
static List *
reorder_function_arguments(List *args, int pronargs, HeapTuple func_tuple)
{
	Form_pg_proc funcform = (Form_pg_proc) GETSTRUCT(func_tuple);
	int			nargsprovided = list_length(args);
	Node	   *argarray[FUNC_MAX_ARGS];
	ListCell   *lc;
	int			i;

	Assert(nargsprovided <= pronargs);
	if (pronargs < 0 || pronargs > FUNC_MAX_ARGS)
		elog(ERROR, "too many function arguments");
	memset(argarray, 0, pronargs * sizeof(Node *));

	/* 将参数列表解构为按 argnumber 索引的数组 */
	i = 0;
	foreach(lc, args)
	{
		Node	   *arg = (Node *) lfirst(lc);

		if (!IsA(arg, NamedArgExpr))
		{
			/* 位置参数，假定位于所有命名参数之前 */
			Assert(argarray[i] == NULL);
			argarray[i++] = arg;
		}
		else
		{
			NamedArgExpr *na = (NamedArgExpr *) arg;

			Assert(na->argnumber >= 0 && na->argnumber < pronargs);
			Assert(argarray[na->argnumber] == NULL);
			argarray[na->argnumber] = (Node *) na->arg;
		}
	}

	/*
	 * 如果需要，获取默认表达式并插入到数组的正确位置（它们未必连续，也未必全部
	 * 都会用到）
	 */
	if (nargsprovided < pronargs)
	{
		List	   *defaults = fetch_function_defaults(func_tuple);

		i = pronargs - funcform->pronargdefaults;
		foreach(lc, defaults)
		{
			if (argarray[i] == NULL)
				argarray[i] = (Node *) lfirst(lc);
			i++;
		}
	}

	/* 现在按正确顺序重建 args 列表 */
	args = NIL;
	for (i = 0; i < pronargs; i++)
	{
		Assert(argarray[i] != NULL);
		args = lappend(args, argarray[i]);
	}

	return args;
}

/*
 * add_function_defaults: 从函数的默认值补全缺少的函数参数
 *
 * 仅当参数列表最初就是位置表示法时才使用此函数，因此我们知道只需在末尾追加
 * 默认参数。
 */
static List *
add_function_defaults(List *args, int pronargs, HeapTuple func_tuple)
{
	int			nargsprovided = list_length(args);
	List	   *defaults;
	int			ndelete;

	/* 从 pg_proc 元组获取所有默认表达式 */
	defaults = fetch_function_defaults(func_tuple);

	/* 从列表中删除所有未使用的默认参数 */
	ndelete = nargsprovided + list_length(defaults) - pronargs;
	if (ndelete < 0)
		elog(ERROR, "not enough default arguments");
	if (ndelete > 0)
		defaults = list_delete_first_n(defaults, ndelete);

	/* 并形成合并后的参数列表，不修改输入列表 */
	return list_concat_copy(args, defaults);
}

/*
 * fetch_function_defaults: 获取函数的默认参数作为表达式列表
 */
static List *
fetch_function_defaults(HeapTuple func_tuple)
{
	List	   *defaults;
	Datum		proargdefaults;
	char	   *str;

	proargdefaults = SysCacheGetAttrNotNull(PROCOID, func_tuple,
											Anum_pg_proc_proargdefaults);
	str = TextDatumGetCString(proargdefaults);
	defaults = castNode(List, stringToNode(str));
	pfree(str);
	return defaults;
}

/*
 * recheck_cast_function_args: 在添加默认参数后重新检查函数参数并按需做类型转换
 *
 * 部分默认参数可能是多态的；因此我们不能假定默认表达式已经具有正确的数据
 * 类型。我们必须像解析器那样重新解析多态类型并执行强制转换。
 *
 * 如果没有多态参数，这应该是一个空操作，但无论如何我们都会执行以确保安全。
 *
 * 注意：如果需要任何类型转换，args 列表会被原地修改；调用方应当已经拷贝了
 * 列表结构。
 */
static void
recheck_cast_function_args(List *args, Oid result_type,
						   Oid *proargtypes, int pronargs,
						   HeapTuple func_tuple)
{
	Form_pg_proc funcform = (Form_pg_proc) GETSTRUCT(func_tuple);
	int			nargs;
	Oid			actual_arg_types[FUNC_MAX_ARGS] = {0};
	Oid			declared_arg_types[FUNC_MAX_ARGS];
	Oid			rettype;
	ListCell   *lc;

	if (list_length(args) > FUNC_MAX_ARGS)
		elog(ERROR, "too many function arguments");
	nargs = 0;
	foreach(lc, args)
	{
		actual_arg_types[nargs++] = exprType((Node *) lfirst(lc));
	}
	Assert(nargs == pronargs);
	memcpy(declared_arg_types, proargtypes, pronargs * sizeof(Oid));
	rettype = enforce_generic_type_consistency(actual_arg_types,
											   declared_arg_types,
											   nargs,
											   funcform->prorettype,
											   false);
	/* 检查一下我们得到的结果是否与解析器一致 ... */
	if (rettype != result_type)
		elog(ERROR, "function's resolved result type changed during planning");

	/* 对参数执行必要的类型转换 */
	make_fn_arguments(NULL, args, actual_arg_types, declared_arg_types);
}

/*
 * evaluate_function: 尝试预先求值函数调用
 *
 * 如果函数是严格的且有任何常量 NULL 输入（直接返回 NULL 常量），或者如果
 * 函数是不可变的且所有输入都是常量（调用它并将结果作为 Const 节点返回），
 * 我们就可以这样做。在估算模式下，我们也愿意预先求值稳定（stable）函数。
 *
 * 如果成功则返回简化后的表达式，如果无法简化该函数则返回 NULL。
 */
static Expr *
evaluate_function(Oid funcid, Oid result_type, int32 result_typmod,
				  Oid result_collid, Oid input_collid, List *args,
				  bool funcvariadic,
				  HeapTuple func_tuple,
				  eval_const_expressions_context *context)
{
	Form_pg_proc funcform = (Form_pg_proc) GETSTRUCT(func_tuple);
	bool		has_nonconst_input = false;
	bool		has_null_input = false;
	ListCell   *arg;
	FuncExpr   *newexpr;

	/*
	 * 如果它返回集合，则无法简化。
	 */
	if (funcform->proretset)
		return NULL;

	/*
	 * 如果它返回 RECORD，则无法简化。最直接的问题是它需要一个我们在这里无法
	 * 提供的预期 tupdesc。
	 *
	 * 在它有 OUT 参数的情况下，我们可以从那些参数构建预期 tupdesc，但可能还有
	 * 其他潜在陷阱。特别是，如果函数返回 NULL，我们会生成一个 NULL 常量，而
	 * 没有任何残留信息表明它属于哪个具体记录类型。目前，似乎最好让该函数调用
	 * 保持未归约状态。
	 */
	if (funcform->prorettype == RECORDOID)
		return NULL;

	/*
	 * 检查常量输入，尤其是常量 NULL 输入。
	 */
	foreach(arg, args)
	{
		if (IsA(lfirst(arg), Const))
			has_null_input |= ((Const *) lfirst(arg))->constisnull;
		else
			has_nonconst_input = true;
	}

	/*
	 * 如果函数是严格的且有常量 NULL 输入，它根本不会被调用，因此我们可以将该
	 * 调用替换为 NULL 常量，即使还有其他非常量输入，即使该函数本身不是不可变
	 * 的。
	 */
	if (funcform->proisstrict && has_null_input)
		return (Expr *) makeNullConst(result_type, result_typmod,
									  result_collid);

	/*
	 * 否则，仅当所有输入都是常量时才能简化。（对于非严格函数，常量 NULL 输入
	 * 与常量非 NULL 输入一视同仁。）
	 */
	if (has_nonconst_input)
		return NULL;

	/*
	 * 通常我们只允许简化 immutable 函数。但为了估算，我们认为简化仅是 stable
	 * 的函数也是可以接受的；结果在规划期与执行期之间可能发生变化的风险，比起
	 * 完全无法估算该值来说是值得冒的。
	 */
	if (funcform->provolatile == PROVOLATILE_IMMUTABLE)
		 /* okay */ ;
	else if (context->estimate && funcform->provolatile == PROVOLATILE_STABLE)
		 /* okay */ ;
	else
		return NULL;

	/*
	 * 好的，看起来我们可以简化该操作符/函数。
	 *
	 * 构建一个新的 FuncExpr 节点，包含已经简化的参数。
	 */
	newexpr = makeNode(FuncExpr);
	newexpr->funcid = funcid;
	newexpr->funcresulttype = result_type;
	newexpr->funcretset = false;
	newexpr->funcvariadic = funcvariadic;
	newexpr->funcformat = COERCE_EXPLICIT_CALL; /* 无关紧要 */
	newexpr->funccollid = result_collid;	/* 无关紧要 */
	newexpr->inputcollid = input_collid;
	newexpr->args = args;
	newexpr->location = -1;

	return evaluate_expr((Expr *) newexpr, result_type, result_typmod,
						 result_collid);
}

/*
 * inline_function: 尝试内联展开函数调用
 *
 * 如果函数是一个足够简单的 SQL 语言函数（只是 "SELECT expression"），那么
 * 我们可以内联它，避免 SQL 函数相当高的逐次调用开销。此外，这还可以在函数
 * 表达式内部暴露出常量折叠的机会。
 *
 * 不过我们必须小心一些特殊情况。直接或间接递归的函数会导致我们永远递归，
 * 因此我们记录已经在展开的函数，不再重复展开它们。此外，如果某个参数在 SQL
 * 函数体中使用了不止一次，我们要求它不包含任何易变函数（易变函数可能返回
 * 不一致的答案），也不要求值代价过高。代价检查不仅防止在运行时对高代价参数
 * 进行多次求值，也是一个安全阀，用于限制因重复内联导致的表达式膨胀。
 *
 * 我们还必须小心不要因内联而改变函数的易变性或严格性状态。
 *
 * 此外，目前我们无法内联返回 RECORD 的函数。这在一般情况下行不通，因为它
 * 会丢弃诸如 OUT 参数声明之类的信息。
 *
 * 此外，参数列表中的上下文相关表达式节点也是麻烦。
 *
 * 如果成功则返回简化后的表达式，如果无法简化该函数则返回 NULL。
 */
static Expr *
inline_function(Oid funcid, Oid result_type, Oid result_collid,
				Oid input_collid, List *args,
				bool funcvariadic,
				HeapTuple func_tuple,
				eval_const_expressions_context *context)
{
	Form_pg_proc funcform = (Form_pg_proc) GETSTRUCT(func_tuple);
	char	   *src;
	Datum		tmp;
	bool		isNull;
	MemoryContext oldcxt;
	MemoryContext mycxt;
	inline_error_callback_arg callback_arg;
	ErrorContextCallback sqlerrcontext;
	FuncExpr   *fexpr;
	SQLFunctionParseInfoPtr pinfo;
	TupleDesc	rettupdesc;
	ParseState *pstate;
	List	   *raw_parsetree_list;
	List	   *querytree_list;
	Query	   *querytree;
	Node	   *newexpr;
	int		   *usecounts;
	ListCell   *arg;
	int			i;

	/*
	 * 如果函数不是 SQL 语言或具有其他致命阻碍属性，则放弃。（prokind 和 nargs
	 * 检查只是出于偏执。）
	 */
	if (funcform->prolang != SQLlanguageId ||
		funcform->prokind != PROKIND_FUNCTION ||
		funcform->prosecdef ||
		funcform->proretset ||
		funcform->prorettype == RECORDOID ||
		!heap_attisnull(func_tuple, Anum_pg_proc_proconfig, NULL) ||
		funcform->pronargs != list_length(args))
		return NULL;

	/* 检查是否为递归函数，如果是则放弃尝试展开 */
	if (list_member_oid(context->active_fns, funcid))
		return NULL;

	/* 检查调用该函数的权限（若无权限，留到之后失败） */
	if (object_aclcheck(ProcedureRelationId, funcid, GetUserId(), ACL_EXECUTE) != ACLCHECK_OK)
		return NULL;

	/* 检查插件是否希望挂钩函数进入/退出 */
	if (FmgrHookIsNeeded(funcid))
		return NULL;

	/*
	 * 创建一个临时内存上下文，避免泄漏解析过程中可能创建的全部内容。
	 */
	mycxt = AllocSetContextCreate(CurrentMemoryContext,
								  "inline_function",
								  ALLOCSET_DEFAULT_SIZES);
	oldcxt = MemoryContextSwitchTo(mycxt);

	/*
	 * 我们需要一个包含已简化参数的哑 FuncExpr 节点。（某些情况下我们并不真正
	 * 需要它，但构建它的开销足够低，不值得费力绕开。）
	 */
	fexpr = makeNode(FuncExpr);
	fexpr->funcid = funcid;
	fexpr->funcresulttype = result_type;
	fexpr->funcretset = false;
	fexpr->funcvariadic = funcvariadic;
	fexpr->funcformat = COERCE_EXPLICIT_CALL;	/* 无关紧要 */
	fexpr->funccollid = result_collid;	/* 无关紧要 */
	fexpr->inputcollid = input_collid;
	fexpr->args = args;
	fexpr->location = -1;

	/* 获取函数体 */
	tmp = SysCacheGetAttrNotNull(PROCOID, func_tuple, Anum_pg_proc_prosrc);
	src = TextDatumGetCString(tmp);

	/*
	 * 为 ereport() 设置错误回溯支持，以便我们能够指出错误信息来自哪个函数。
	 */
	callback_arg.proname = NameStr(funcform->proname);
	callback_arg.prosrc = src;

	sqlerrcontext.callback = sql_inline_error_callback;
	sqlerrcontext.arg = &callback_arg;
	sqlerrcontext.previous = error_context_stack;
	error_context_stack = &sqlerrcontext;

	/* 如果存在 prosqlbody，则使用它而非 prosrc */
	tmp = SysCacheGetAttr(PROCOID,
						  func_tuple,
						  Anum_pg_proc_prosqlbody,
						  &isNull);
	if (!isNull)
	{
		Node	   *n;
		List	   *query_list;

		n = stringToNode(TextDatumGetCString(tmp));
		if (IsA(n, List))
			query_list = linitial_node(List, castNode(List, n));
		else
			query_list = list_make1(n);
		if (list_length(query_list) != 1)
			goto fail;
		querytree = linitial(query_list);

		/*
		 * 因为下面我们会坚持要求查询树具有空的 rtable 且没有 sublink，所以它不可能
		 * 包含任何需要加锁或重写的关系引用。因此我们可以省略这些步骤。
		 */
	}
	else
	{
		/* 设置以在解析函数体期间处理参数。 */
		pinfo = prepare_sql_fn_parse_info(func_tuple,
										  (Node *) fexpr,
										  input_collid);

		/*
		 * 我们只做解析和语义分析，不做重写，因为重写不会影响我们唯一关心的无表纯
		 * SELECT 查询。此外，一旦检测到函数体中有多于一条命令，就可以直接放弃。
		 */
		raw_parsetree_list = pg_parse_query(src);
		if (list_length(raw_parsetree_list) != 1)
			goto fail;

		pstate = make_parsestate(NULL);
		pstate->p_sourcetext = src;
		sql_fn_parser_setup(pstate, pinfo);

		querytree = transformTopLevelStmt(pstate, linitial(raw_parsetree_list));

		free_parsestate(pstate);
	}

	/*
	 * 那条单一命令必须是简单的 "SELECT expression"。
	 *
	 * 注意：如果你修改了此处涉及的测试条件，也请参见 plpgsql 的
	 * exec_simple_check_plan()。它通常需要对什么是 "简单表达式" 保持相同的
	 * 认识，以免内联一个以前未内联的函数时改变 plpgsql 的结论。
	 */
	if (!IsA(querytree, Query) ||
		querytree->commandType != CMD_SELECT ||
		querytree->hasAggs ||
		querytree->hasWindowFuncs ||
		querytree->hasTargetSRFs ||
		querytree->hasSubLinks ||
		querytree->cteList ||
		querytree->rtable ||
		querytree->jointree->fromlist ||
		querytree->jointree->quals ||
		querytree->groupClause ||
		querytree->groupingSets ||
		querytree->havingQual ||
		querytree->windowClause ||
		querytree->distinctClause ||
		querytree->sortClause ||
		querytree->limitOffset ||
		querytree->limitCount ||
		querytree->setOperations ||
		list_length(querytree->targetList) != 1)
		goto fail;

	/* 如果函数结果是复合类型，则解析它 */
	(void) get_expr_result_type((Node *) fexpr,
								NULL,
								&rettupdesc);

	/*
	 * 确保该函数（仍然）返回其声明的类型。如果不正确则会报错，但这没关系，因为
	 * 该函数在运行时无论如何都会失败。注意如果需要，check_sql_fn_retval 还会
	 * 插入强制类型转换，使目标列表表达式匹配函数的声明类型。
	 *
	 * 注意：在确认不需要重写之前我们不会尝试此操作；这大概不重要，但还是谨慎
	 * 一些。
	 */
	querytree_list = list_make1(querytree);
	if (check_sql_fn_retval(list_make1(querytree_list),
							result_type, rettupdesc,
							funcform->prokind,
							false))
		goto fail;				/* 拒绝整元组结果的情况 */

	/*
	 * 鉴于上面的测试，check_sql_fn_retval 不应当决定注入投影步骤，但还是确认
	 * 一下为好。
	 */
	if (querytree != linitial(querytree_list))
		goto fail;

	/* 现在我们可以获取目标列表表达式了 */
	newexpr = (Node *) ((TargetEntry *) linitial(querytree->targetList))->expr;

	/*
	 * 如果 SQL 函数返回 VOID，我们仅当它是返回 VOID 的表达式的 SELECT（即只是
	 * 重定向到另一个返回 VOID 的函数）时才能内联它。在所有非 VOID 返回情况下，
	 * check_sql_fn_retval 都应确保 newexpr 返回函数声明的结果类型，因此否则
	 * 该测试不应失败；但万一失败了我们不妨优雅地处理。
	 */
	if (exprType(newexpr) != result_type)
		goto fail;

	/*
	 * 对表达式的额外有效性检查。它的易变性不得高于外围函数（这是为了避免破坏
	 * 那些假装函数是不可变、而实际上并非如此的变通做法）。如果外围函数声明为
	 * strict，那么表达式必须只包含严格构造，且必须使用该函数的所有参数（这有些
	 * 过度严格，但精确分析很困难）。
	 */
	if (funcform->provolatile == PROVOLATILE_IMMUTABLE &&
		contain_mutable_functions(newexpr))
		goto fail;
	else if (funcform->provolatile == PROVOLATILE_STABLE &&
			 contain_volatile_functions(newexpr))
		goto fail;

	if (funcform->proisstrict &&
		contain_nonstrict_functions(newexpr))
		goto fail;

	/*
	 * 如果任何参数表达式包含上下文相关节点，我们不能内联，以免将此类节点放入
	 * 错误的上下文中。
	 */
	if (contain_context_dependent_node((Node *) args))
		goto fail;

	/*
	 * 我们也许能够内联；对参数使用情况还有些检查要做，但结合实际输入替换一起
	 * 完成它们最为方便。因此开始构建已替换输入后的表达式。
	 */
	usecounts = (int *) palloc0(funcform->pronargs * sizeof(int));
	newexpr = substitute_actual_parameters(newexpr, funcform->pronargs,
										   args, usecounts);

	/* 现在检查参数使用情况 */
	i = 0;
	foreach(arg, args)
	{
		Node	   *param = lfirst(arg);

		if (usecounts[i] == 0)
		{
			/* 参数完全未使用：如果函数是 strict 的则不妥 */
			if (funcform->proisstrict)
				goto fail;
		}
		else if (usecounts[i] != 1)
		{
			/* 参数被使用了多次：如果代价高或易变则不妥 */
			QualCost	eval_cost;

			/*
			 * 我们将 "代价高" 定义为 "包含任何子计划或多于 10 个操作符"。注意子计划
			 * 搜索必须显式进行，因为 cost_qual_eval() 遇到未规划的子查询会出错。
			 */
			if (contain_subplans(param))
				goto fail;
			cost_qual_eval(&eval_cost, list_make1(param), NULL);
			if (eval_cost.startup + eval_cost.per_tuple >
				10 * cpu_operator_cost)
				goto fail;

			/*
			 * 最后检查易变性，因为这比上述测试开销更高
			 */
			if (contain_volatile_functions(param))
				goto fail;
		}
		i++;
	}

	/*
	 * 呼 --- 我们可以执行替换了。将修改后的表达式拷贝出临时内存上下文并清理。
	 */
	MemoryContextSwitchTo(oldcxt);

	newexpr = copyObject(newexpr);

	MemoryContextDelete(mycxt);

	/*
	 * 如果结果是可应用排序规则的类型，则强制结果暴露正确的排序规则。大多数
	 * 情况下这无关紧要，但函数结果可能被直接用作排序键，或用于其他我们预期
	 * exprCollation() 会如实报告的地方。
	 */
	if (OidIsValid(result_collid))
	{
		Oid			exprcoll = exprCollation(newexpr);

		if (OidIsValid(exprcoll) && exprcoll != result_collid)
		{
			CollateExpr *newnode = makeNode(CollateExpr);

			newnode->arg = (Expr *) newexpr;
			newnode->collOid = result_collid;
			newnode->location = -1;

			newexpr = (Node *) newnode;
		}
	}

	/*
	 * 由于计划树中现在已无该函数的痕迹，我们必须显式记录计划对该函数的依赖。
	 */
	if (context->root)
		record_plan_function_dependency(context->root, funcid);

	/*
	 * 递归尝试简化修改后的表达式。这里必须将当前函数添加到上下文的活动函数
	 * 列表中。
	 */
	context->active_fns = lappend_oid(context->active_fns, funcid);
	newexpr = eval_const_expressions_mutator(newexpr, context);
	context->active_fns = list_delete_last(context->active_fns);

	error_context_stack = sqlerrcontext.previous;

	return (Expr *) newexpr;

	/* 如果函数不可内联则跳到这里：释放临时内存并返回 NULL */
fail:
	MemoryContextSwitchTo(oldcxt);
	MemoryContextDelete(mycxt);
	error_context_stack = sqlerrcontext.previous;

	return NULL;
}

/*
 * 将 Param 节点替换为相应的实际参数
 */
static Node *
substitute_actual_parameters(Node *expr, int nargs, List *args,
							 int *usecounts)
{
	substitute_actual_parameters_context context;

	context.nargs = nargs;
	context.args = args;
	context.usecounts = usecounts;

	return substitute_actual_parameters_mutator(expr, &context);
}

static Node *
substitute_actual_parameters_mutator(Node *node,
									 substitute_actual_parameters_context *context)
{
	if (node == NULL)
		return NULL;
	if (IsA(node, Param))
	{
		Param	   *param = (Param *) node;

		if (param->paramkind != PARAM_EXTERN)
			elog(ERROR, "unexpected paramkind: %d", (int) param->paramkind);
		if (param->paramid <= 0 || param->paramid > context->nargs)
			elog(ERROR, "invalid paramid: %d", param->paramid);

		/* 统计参数使用次数 */
		context->usecounts[param->paramid - 1]++;

		/* 选择相应的实际参数并用它替换 Param */
		/* 此时无需拷贝（稍后会做） */
		return list_nth(context->args, param->paramid - 1);
	}
	return expression_tree_mutator(node, substitute_actual_parameters_mutator, context);
}

/*
 * 错误上下文回调，用于提供调用栈回溯
 */
static void
sql_inline_error_callback(void *arg)
{
	inline_error_callback_arg *callback_arg = (inline_error_callback_arg *) arg;
	int			syntaxerrposition;

	/* 如果是语法错误，则转换为内部语法错误报告 */
	syntaxerrposition = geterrposition();
	if (syntaxerrposition > 0)
	{
		errposition(0);
		internalerrposition(syntaxerrposition);
		internalerrquery(callback_arg->prosrc);
	}

	errcontext("SQL function \"%s\" during inlining", callback_arg->proname);
}

/*
 * evaluate_expr: 预先求值常量表达式
 *
 * 我们使用执行器的例程 ExecEvalExpr() 来避免代码重复，并确保得到与执行器
 * 相同的结果。
 */
Expr *
evaluate_expr(Expr *expr, Oid result_type, int32 result_typmod,
			  Oid result_collation)
{
	EState	   *estate;
	ExprState  *exprstate;
	MemoryContext oldcontext;
	Datum		const_val;
	bool		const_is_null;
	int16		resultTypLen;
	bool		resultTypByVal;

	/*
	 * 要使用执行器，需要一个 EState。
	 */
	estate = CreateExecutorState();

	/* 我们可以使用 estate 的工作上下文来避免内存泄漏。 */
	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	/* 确保所有 opfuncid 都已填充。 */
	fix_opfuncids((Node *) expr);

	/*
	 * 为执行准备 expr。（注意：不能使用 ExecPrepareExpr，因为那会导致递归调用
	 * eval_const_expressions。）
	 */
	exprstate = ExecInitExpr(expr, NULL);

	/*
	 * 然后对其进行求值。
	 *
	 * 使用默认 econtext 是可以的，因为此场景下用到的 ExecEvalExpr() 代码都
	 * 不会使用 econtext。这看起来似乎很凑巧，但其实也不算不合理 --- 按定义，
	 * 常量表达式本来就不依赖上下文，不是吗？
	 */
	const_val = ExecEvalExprSwitchContext(exprstate,
										  GetPerTupleExprContext(estate),
										  &const_is_null);

	/* 获取有关结果数据类型的必要信息 */
	get_typlenbyval(result_type, &resultTypLen, &resultTypByVal);

	/* 切回外层内存上下文 */
	MemoryContextSwitchTo(oldcontext);

	/*
	 * 必须将结果拷贝出表达式求值所使用的子上下文。
	 *
	 * 此外，如果它是 varlena，强制对其进行 detoast。这可防止我们在生命周期
	 * 可能超过所引用数据的计划中存储 TOAST 指针。（makeConst 无论如何都会处理
	 * detoast，但这里多写几行就能一步完成拷贝和 detoast，还是值得的。）
	 */
	if (!const_is_null)
	{
		if (resultTypLen == -1)
			const_val = PointerGetDatum(PG_DETOAST_DATUM_COPY(const_val));
		else
			const_val = datumCopy(const_val, resultTypByVal, resultTypLen);
	}

	/* 释放刚才创建的全部临时对象 */
	FreeExecutorState(estate);

	/*
	 * 构建常量结果节点。
	 */
	return (Expr *) makeConst(result_type, result_typmod, result_collation,
							  resultTypLen,
							  const_val, const_is_null,
							  resultTypByVal);
}


/*
 * inline_function_in_from
 * 		尝试 "内联" FROM 子句中的函数。
 *
 * "rte" 是一个 RTE_FUNCTION 范围表项。如果它表示一个可内联函数的调用，
 * 则展开该函数并返回替代的 Query 结构体。否则返回 NULL。
 *
 * 我们假定该 RTE 的表达式已经经过 eval_const_expressions()，其中除了其他
 * 事情外，还会处理默认参数和命名参数表示法。
 *
 * 此函数与 inline_function() 有很大相似之处，但后者面向通用表达式情况，
 * 且两者的差异足以分别实现为独立函数。
 */
Query *
inline_function_in_from(PlannerInfo *root, RangeTblEntry *rte)
{
	RangeTblFunction *rtfunc;
	FuncExpr   *fexpr;
	Oid			func_oid;
	HeapTuple	func_tuple;
	Form_pg_proc funcform;
	MemoryContext oldcxt;
	MemoryContext mycxt;
	Datum		tmp;
	char	   *src;
	inline_error_callback_arg callback_arg;
	ErrorContextCallback sqlerrcontext;
	Query	   *querytree = NULL;

	Assert(rte->rtekind == RTE_FUNCTION);

	/*
	 * 通过检查栈溢出来防止展开期间发生无限递归。（无需做更多处理。）
	 */
	check_stack_depth();

	/* 如果 RTE 带有 ORDINALITY 则失败 - 我们在此不实现该功能。 */
	if (rte->funcordinality)
		return NULL;

	/* 如果 RTE 不是单个简单的 FuncExpr 则失败 */
	if (list_length(rte->functions) != 1)
		return NULL;
	rtfunc = (RangeTblFunction *) linitial(rte->functions);

	if (!IsA(rtfunc->funcexpr, FuncExpr))
		return NULL;
	fexpr = (FuncExpr *) rtfunc->funcexpr;

	func_oid = fexpr->funcid;

	/*
	 * 如果参数包含任何易变函数或子查询，则拒绝内联。拒绝易变函数是因为内联可能
	 * 导致参数被多次求值，从而冒着改变行为的风险。拒绝子查询一部分是出于实现
	 * 原因（将其再下推一层可能会改变其行为），一部分是因为它们可能代价很高，
	 * 多次求值会很糟糕。
	 */
	if (contain_volatile_functions((Node *) fexpr->args) ||
		contain_subplans((Node *) fexpr->args))
		return NULL;

	/* 检查调用该函数的权限（若无权限，留到之后失败） */
	if (object_aclcheck(ProcedureRelationId, func_oid, GetUserId(), ACL_EXECUTE) != ACLCHECK_OK)
		return NULL;

	/* 检查插件是否希望挂钩函数进入/退出 */
	if (FmgrHookIsNeeded(func_oid))
		return NULL;

	/*
	 * 好的，来看看该函数的 pg_proc 条目。
	 */
	func_tuple = SearchSysCache1(PROCOID, ObjectIdGetDatum(func_oid));
	if (!HeapTupleIsValid(func_tuple))
		elog(ERROR, "cache lookup failed for function %u", func_oid);
	funcform = (Form_pg_proc) GETSTRUCT(func_tuple);

	/*
	 * 如果该函数通过 SET 设置了任何配置参数，内联会导致我们漏掉这些更改。
	 */
	if (!heap_attisnull(func_tuple, Anum_pg_proc_proconfig, NULL))
	{
		ReleaseSysCache(func_tuple);
		return NULL;
	}

	/*
	 * 创建一个临时内存上下文，避免泄漏解析和重写可能创建的全部内容。如果成功，
	 * 我们会仅将完成的查询树拷贝回调用方的上下文。
	 */
	mycxt = AllocSetContextCreate(CurrentMemoryContext,
								  "inline_function_in_from",
								  ALLOCSET_DEFAULT_SIZES);
	oldcxt = MemoryContextSwitchTo(mycxt);

	/* 获取函数体 */
	tmp = SysCacheGetAttrNotNull(PROCOID, func_tuple, Anum_pg_proc_prosrc);
	src = TextDatumGetCString(tmp);

	/*
	 * 如果该函数附带了能够处理 SupportRequestInlineInFrom 的支持函数，则尝试
	 * 用它进行内联。
	 */
	if (funcform->prosupport)
	{
		SupportRequestInlineInFrom req;

		req.type = T_SupportRequestInlineInFrom;
		req.root = root;
		req.rtfunc = rtfunc;
		req.proc = func_tuple;

		querytree = (Query *)
			DatumGetPointer(OidFunctionCall1(funcform->prosupport,
											 PointerGetDatum(&req)));
	}

	/*
	 * 为 ereport() 设置错误回溯支持，以便我们能够指出错误信息来自哪个函数。
	 * 运行支持函数期间我们不安装它，因为它很可能做错事：在此期间报告的任何
	 * 语法错误很可能不是针对原始函数源文本的。
	 */
	callback_arg.proname = NameStr(funcform->proname);
	callback_arg.prosrc = src;

	sqlerrcontext.callback = sql_inline_error_callback;
	sqlerrcontext.arg = &callback_arg;
	sqlerrcontext.previous = error_context_stack;
	error_context_stack = &sqlerrcontext;

	/*
	 * 如果 SupportRequestInlineInFrom 不起作用，则尝试我们内置的内联机制。
	 */
	if (!querytree)
		querytree = inline_sql_function_in_from(root, rtfunc, fexpr,
												func_tuple, funcform, src);

	if (!querytree)
		goto fail;				/* 那里也没成功，失败 */

	/*
	 * 结果最好是一个 SELECT Query。
	 */
	Assert(IsA(querytree, Query));
	Assert(querytree->commandType == CMD_SELECT);

	/*
	 * 看起来不错 --- 将参数替换到查询中。
	 */
	querytree = substitute_actual_parameters_in_from(querytree,
													 funcform->pronargs,
													 fexpr->args);

	/*
	 * 将修改后的查询拷贝出临时内存上下文并清理。
	 */
	MemoryContextSwitchTo(oldcxt);

	querytree = copyObject(querytree);

	MemoryContextDelete(mycxt);
	error_context_stack = sqlerrcontext.previous;
	ReleaseSysCache(func_tuple);

	/*
	 * 此处无需修复排序规则，因为上层查询已经被解析过了，也就是说，RTE 中的
	 * 排序规则才是算数的。
	 */

	/*
	 * 由于计划树中现在已无该函数的痕迹，我们必须显式记录计划对该函数的依赖。
	 */
	record_plan_function_dependency(root, func_oid);

	/*
	 * 我们还必须注意插入的查询是否因 RLS 过滤条件而增加了对调用角色的依赖。
	 */
	if (querytree->hasRowSecurity)
		root->glob->dependsOnRole = true;

	return querytree;

	/* 如果函数不可内联则跳到这里：释放临时内存并返回 NULL */
fail:
	MemoryContextSwitchTo(oldcxt);
	MemoryContextDelete(mycxt);
	error_context_stack = sqlerrcontext.previous;
	ReleaseSysCache(func_tuple);

	return NULL;
}

/*
 * inline_sql_function_in_from
 *
 * 此函数为 SQL 语言函数实现 inline_function_in_from。如果函数无法内联，则
 * 返回 NULL。
 *
 * 本函数与 inline_function_in_from 之间的分工基于如下规则：
 * inline_function_in_from 应执行所有在当前情况和支持函数情况下都肯定需要
 * 的检查。支持函数可能也想执行与此处类似的检查，但也可能不想，或者可能
 * 直接假定它所附着的函数可以合法地内联。
 */
static Query *
inline_sql_function_in_from(PlannerInfo *root,
							RangeTblFunction *rtfunc,
							FuncExpr *fexpr,
							HeapTuple func_tuple,
							Form_pg_proc funcform,
							const char *src)
{
	Datum		sqlbody;
	bool		isNull;
	List	   *querytree_list;
	Query	   *querytree;
	TypeFuncClass functypclass;
	TupleDesc	rettupdesc;

	/*
	 * 该函数必须声明为返回集合，否则如果其中的 SELECT 未恰好返回一行，内联
	 * 就会改变结果。
	 */
	if (!fexpr->funcretset)
		return NULL;

	/*
	 * 如果函数不是 SQL 语言或具有其他致命阻碍属性，则放弃。特别是它不得声明
	 * 为 STRICT，因为我们无法强制执行这一点。它也不得是 VOLATILE，因为那应当
	 * 导致它使用自己的快照执行，而不是共享调用查询的快照。我们还禁止返回
	 * SETOF VOID，因为内联会导致暴露该函数最后一条 SELECT 的实际结果，而在
	 * 那种情况下不应发生此事。（重新检查 prokind、proretset 和 pronargs 只是
	 * 出于偏执。）
	 */
	if (funcform->prolang != SQLlanguageId ||
		funcform->prokind != PROKIND_FUNCTION ||
		funcform->proisstrict ||
		funcform->provolatile == PROVOLATILE_VOLATILE ||
		funcform->prorettype == VOIDOID ||
		funcform->prosecdef ||
		!funcform->proretset ||
		list_length(fexpr->args) != funcform->pronargs)
		return NULL;

	/* 如果存在 prosqlbody，则使用它而非 prosrc */
	sqlbody = SysCacheGetAttr(PROCOID,
							  func_tuple,
							  Anum_pg_proc_prosqlbody,
							  &isNull);
	if (!isNull)
	{
		Node	   *n;

		n = stringToNode(TextDatumGetCString(sqlbody));
		if (IsA(n, List))
			querytree_list = linitial_node(List, castNode(List, n));
		else
			querytree_list = list_make1(n);
		if (list_length(querytree_list) != 1)
			return NULL;
		querytree = linitial(querytree_list);

		/* 获取必要的锁，然后应用重写器。 */
		AcquireRewriteLocks(querytree, true, false);
		querytree_list = pg_rewrite_query(querytree);
		if (list_length(querytree_list) != 1)
			return NULL;
		querytree = linitial(querytree_list);
	}
	else
	{
		SQLFunctionParseInfoPtr pinfo;
		List	   *raw_parsetree_list;

		/*
		 * 设置以在解析函数体期间处理参数。我们可以将刚创建的 FuncExpr 用作
		 * prepare_sql_fn_parse_info 的输入。
		 */
		pinfo = prepare_sql_fn_parse_info(func_tuple,
										  (Node *) fexpr,
										  fexpr->inputcollid);

		/*
		 * 解析、分析并重写（与 inline_function() 不同，此处不能跳过重写）。不过
		 * 一旦发现有多于一个查询，就可以失败返回。
		 */
		raw_parsetree_list = pg_parse_query(src);
		if (list_length(raw_parsetree_list) != 1)
			return NULL;

		querytree_list = pg_analyze_and_rewrite_withcb(linitial(raw_parsetree_list),
													   src,
													   (ParserSetupHook) sql_fn_parser_setup,
													   pinfo, NULL);
		if (list_length(querytree_list) != 1)
			return NULL;
		querytree = linitial(querytree_list);
	}

	/*
	 * 如果是复合类型，还要解析实际的函数结果 tupdesc。如果有 coldeflist，就
	 * 信任它；否则使用 get_expr_result_type。（此逻辑应与
	 * ExecInitFunctionScan 保持一致。）
	 */
	if (rtfunc->funccolnames != NIL)
	{
		functypclass = TYPEFUNC_RECORD;
		rettupdesc = BuildDescFromLists(rtfunc->funccolnames,
										rtfunc->funccoltypes,
										rtfunc->funccoltypmods,
										rtfunc->funccolcollations);
	}
	else
		functypclass = get_expr_result_type((Node *) fexpr, NULL, &rettupdesc);

	/*
	 * 那条单一命令必须是普通 SELECT。
	 */
	if (!IsA(querytree, Query) ||
		querytree->commandType != CMD_SELECT)
		return NULL;

	/*
	 * 确保该函数（仍然）返回其声明的类型。如果不正确则会报错，但这没关系，因为
	 * 该函数在运行时无论如何都会失败。注意如果需要，check_sql_fn_retval 还会
	 * 插入强制类型转换，使目标列表表达式匹配函数的声明类型。我们还会要求它为
	 * rettupdesc 中所有已删除的列插入哑 NULL 列，以便修改后的目标列表元素与
	 * 属性号对齐。
	 *
	 * 如果函数返回复合类型，除非检查显示它返回的是整元组结果，否则不要内联；
	 * 否则它返回的是单个复合列，那不是我们所需要的。
	 */
	if (!check_sql_fn_retval(list_make1(querytree_list),
							 fexpr->funcresulttype, rettupdesc,
							 funcform->prokind,
							 true) &&
		(functypclass == TYPEFUNC_COMPOSITE ||
		 functypclass == TYPEFUNC_COMPOSITE_DOMAIN ||
		 functypclass == TYPEFUNC_RECORD))
		return NULL;			/* 拒绝非整元组结果的情况 */

	/*
	 * check_sql_fn_retval 可能已经插入了一个投影步骤，但这没关系；只需确保
	 * 我们使用上层的 Query。
	 */
	querytree = linitial_node(Query, querytree_list);

	return querytree;
}

/*
 * 将 Param 节点替换为相应的实际参数
 *
 * 这与 substitute_actual_parameters() 存在恰好足够多的差异，因此需要独立
 * 的代码。
 */
static Query *
substitute_actual_parameters_in_from(Query *expr, int nargs, List *args)
{
	substitute_actual_parameters_in_from_context context;

	context.nargs = nargs;
	context.args = args;
	context.sublevels_up = 1;

	return query_tree_mutator(expr,
							  substitute_actual_parameters_in_from_mutator,
							  &context,
							  0);
}

static Node *
substitute_actual_parameters_in_from_mutator(Node *node,
											 substitute_actual_parameters_in_from_context *context)
{
	Node	   *result;

	if (node == NULL)
		return NULL;
	if (IsA(node, Query))
	{
		context->sublevels_up++;
		result = (Node *) query_tree_mutator((Query *) node,
											 substitute_actual_parameters_in_from_mutator,
											 context,
											 0);
		context->sublevels_up--;
		return result;
	}
	if (IsA(node, Param))
	{
		Param	   *param = (Param *) node;

		if (param->paramkind == PARAM_EXTERN)
		{
			if (param->paramid <= 0 || param->paramid > context->nargs)
				elog(ERROR, "invalid paramid: %d", param->paramid);

			/*
			 * 由于该参数正在被插入到子查询中，我们必须调整层级。
			 */
			result = copyObject(list_nth(context->args, param->paramid - 1));
			IncrementVarSublevelsUp(result, context->sublevels_up, 0);
			return result;
		}
	}
	return expression_tree_mutator(node,
								   substitute_actual_parameters_in_from_mutator,
								   context);
}

/*
 * pull_paramids
 * 		返回一个 Bitmapset，包含 "expr" 中所有 Param 的 paramid。
 */
Bitmapset *
pull_paramids(Expr *expr)
{
	Bitmapset  *result = NULL;

	(void) pull_paramids_walker((Node *) expr, &result);

	return result;
}

static bool
pull_paramids_walker(Node *node, Bitmapset **context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Param))
	{
		Param	   *param = (Param *) node;

		*context = bms_add_member(*context, param->paramid);
		return false;
	}
	return expression_tree_walker(node, pull_paramids_walker, context);
}

/*
 * expression_has_grouping_conflict
 * 	  检测 "expr" 是否会区分某个分组机制（GROUP BY、DISTINCT、
 * 	  DISTINCT ON、窗口 PARTITION BY 或集合操作）视为相等的行。
 *
 * 调用方提供一个 get_eqop 回调（见 clauses.h），以便同一个遍历器服务于
 * 所有分组上下文。该回调通过为其 Var 返回有效的 eqop 来标识分组列。仅当
 * 某引用对于分组视为相等的每个值都产生相同结果时，引用该分组列才是安全的。
 * 否则，将该子句下推/越过分组可能会丢弃原本会被分组合并进同一组的行。
 *
 * 仅当分组列是测试分组自身相等性之比较的直接操作数时，该引用才可证明是安全
 * 的。当比较操作符的相等语义与分组 eqop 不兼容时，或者对于非确定性排序规则
 * 而言当比较应用的排序规则不同于该列的排序规则时，这样的操作数会被拒绝。
 *
 * 对于非确定性排序规则，其他所有引用都会被拒绝：使用不同排序规则的比较，
 * 以及作用于该列上的任何函数或操作符，因为我们无法判断该函数对于分组视为
 * 相等的值是否产生相同结果，而实际上很多函数并非如此。具有确定性排序规则
 * 的列不受此限制。
 *
 * 这会漏掉一种情况：对于确定性排序规则，作用于该列上的函数仍可能馈入一个比
 * 直接操作数检查所能看到的更精细的比较，例如在重建记录上的 record_image_ops，
 * 或在 numeric 上的 scale()（两个相等的值可能有不同的标度）。要捕获它就
 * 需要知道某类型的相等性是否为按位相等，而我们这里并不测试这一点。
 *
 * 如果存在任何此类冲突，则返回 true。
 */
bool
expression_has_grouping_conflict(Node *expr,
								 grouping_eqop_callback get_eqop,
								 void *context)
{
	grouping_walker_ctx ctx;

	if (expr == NULL)
		return false;

	ctx.get_eqop = get_eqop;
	ctx.cb_context = context;
	ctx.case_var = NULL;

	return grouping_conflict_walker(expr, &ctx);
}

/*
 * expression_has_grouping_conflict 的遍历器函数。
 *
 * 比较节点会使用 grouping_check_operand 检查其直接操作数，且不会递归进入
 * 分组列操作数。因此，分组列仅在以其他方式被引用时才会到达 Var 分支：被
 * 包裹在函数或其他表达式中、用作整个过滤条件（裸布尔列），或用作非 btree/
 * hash 成员（因此在此不被视为比较）之操作符的操作数。
 *
 * 比较节点是指其操作符为 btree/hash 成员的 OpExpr/ScalarArrayOpExpr，以及
 * RowCompareExpr（每列一个操作符和排序规则）。简单 CASE（带有非 NULL arg
 * 的 CaseExpr）是伪装起来的比较：语义分析将每个 WHEN 构建为
 * "OpExpr(CaseTestExpr op val)"，其中 CaseTestExpr 代替 arg。如果 arg 是
 * Var（穿透 RelabelType 之后），在遍历 WHEN 条件期间它会被绑定到
 * ctx->case_var，每个 CaseTestExpr 都会解析为它，因此该 Var 会完全按照每个
 * WHEN 使用它的方式接受检查。其他任何 arg 都会作为非操作数遍历一次，其
 * CaseTestExpr 会被忽略；ArrayCoerceExpr 的 elemexpr 和 JsonConstructorExpr
 * 的 coercion 中的 CaseTestExpr 同样如此，因为它们代表其他东西。
 */
static bool
grouping_conflict_walker(Node *node, grouping_walker_ctx *ctx)
{
	if (node == NULL)
		return false;

	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		/*
		 * 当分组列未被上述比较节点作为直接操作数处理时（见函数头），就会到达这里。
		 * 这对确定性排序规则是安全的，但对非确定性排序规则不安全，因为该引用可能会
		 * 区分分组视为相等的值。裸布尔过滤条件也是安全的：boolean 不可应用排序规则，
		 * 因此在这里会走确定性路径。
		 */
		if (OidIsValid(ctx->get_eqop(var, ctx->cb_context)) &&
			OidIsValid(var->varcollid) &&
			!get_collation_isdeterministic(var->varcollid))
			return true;
		return false;
	}
	else if (IsA(node, OpExpr))
	{
		OpExpr	   *opexpr = (OpExpr *) node;

		if (op_is_safe_index_member(opexpr->opno))
			return grouping_check_operands(opexpr->opno, opexpr->inputcollid,
										   opexpr->args, ctx);
		/* fall through */
	}
	else if (IsA(node, ScalarArrayOpExpr))
	{
		ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) node;

		if (op_is_safe_index_member(saop->opno))
			return grouping_check_operands(saop->opno, saop->inputcollid,
										   saop->args, ctx);
		/* fall through */
	}
	else if (IsA(node, RowCompareExpr))
	{
		RowCompareExpr *rcexpr = (RowCompareExpr *) node;
		ListCell   *lc_l;
		ListCell   *lc_r;
		ListCell   *lc_o;
		ListCell   *lc_c;

		/* 每列都使用其自己的操作符和 inputcollid 进行比较。 */
		forfour(lc_l, rcexpr->largs,
				lc_r, rcexpr->rargs,
				lc_o, rcexpr->opnos,
				lc_c, rcexpr->inputcollids)
		{
			Oid			opno = lfirst_oid(lc_o);
			Oid			collid = lfirst_oid(lc_c);

			if (grouping_check_operand((Node *) lfirst(lc_l), opno, collid, ctx) ||
				grouping_check_operand((Node *) lfirst(lc_r), opno, collid, ctx))
				return true;
		}
		return false;
	}
	else if (IsA(node, CaseTestExpr))
	{
		/*
		 * 比较的直接操作数由 grouping_check_operand 处理；其他任何用法都是对其所
		 * 代表之 Var（如果有）的非操作数引用。
		 */
		return grouping_conflict_walker((Node *) ctx->case_var, ctx);
	}
	else if (IsA(node, ArrayCoerceExpr))
	{
		ArrayCoerceExpr *acexpr = (ArrayCoerceExpr *) node;
		Var		   *save_case_var = ctx->case_var;
		bool		result;

		if (grouping_conflict_walker((Node *) acexpr->arg, ctx))
			return true;

		/* elemexpr 中的 CaseTestExpr 是数组元素，而不是 case_var。 */
		ctx->case_var = NULL;
		result = grouping_conflict_walker((Node *) acexpr->elemexpr, ctx);
		ctx->case_var = save_case_var;
		return result;
	}
	else if (IsA(node, JsonConstructorExpr))
	{
		JsonConstructorExpr *ctor = (JsonConstructorExpr *) node;
		Var		   *save_case_var = ctx->case_var;
		bool		result;

		if (grouping_conflict_walker((Node *) ctor->args, ctx))
			return true;
		if (grouping_conflict_walker((Node *) ctor->func, ctx))
			return true;

		/* coercion 中的 CaseTestExpr 是 JSON 结果，而不是 case_var。 */
		ctx->case_var = NULL;
		result = grouping_conflict_walker((Node *) ctor->coercion, ctx);
		ctx->case_var = save_case_var;
		return result;
	}
	else if (IsA(node, CaseExpr) && ((CaseExpr *) node)->arg != NULL)
	{
		CaseExpr   *cexpr = (CaseExpr *) node;
		Node	   *arg = (Node *) cexpr->arg;
		Var		   *save_case_var = ctx->case_var;
		bool		result = false;

		/* 穿透 RelabelType 查找直接的 Var arg。 */
		while (arg && IsA(arg, RelabelType))
			arg = (Node *) ((RelabelType *) arg)->arg;

		/*
		 * Var arg 本身无需遍历：每个 WHEN 条件都通过 CaseTestExpr 引用它，而
		 * CaseTestExpr 会被解析为该 Var 并按 WHEN 使用它的方式接受检查。其他任何
		 * arg 本身都是非操作数引用：在这里遍历它一次并忽略其 CaseTestExpr。
		 */
		if (arg && IsA(arg, Var))
			ctx->case_var = (Var *) arg;
		else
		{
			if (grouping_conflict_walker(arg, ctx))
				return true;
			ctx->case_var = NULL;
		}
		foreach_node(CaseWhen, cw, cexpr->args)
		{
			if (grouping_conflict_walker((Node *) cw->expr, ctx))
			{
				result = true;
				break;
			}
		}
		ctx->case_var = save_case_var;
		if (result)
			return true;

		/* 结果和默认结果不包含 CaseTestExpr。 */
		foreach_node(CaseWhen, cw, cexpr->args)
		{
			if (grouping_conflict_walker((Node *) cw->result, ctx))
				return true;
		}
		return grouping_conflict_walker((Node *) cexpr->defresult, ctx);
	}

	return expression_tree_walker(node, grouping_conflict_walker, ctx);
}

/*
 * grouping_check_operands
 * 		将比较节点的每个参数作为该比较的操作符 "opno" 和排序规则
 * 		"inputcollid" 的直接操作数进行检查。
 */
static bool
grouping_check_operands(Oid opno, Oid inputcollid, List *args,
						grouping_walker_ctx *ctx)
{
	ListCell   *lc;

	foreach(lc, args)
	{
		if (grouping_check_operand((Node *) lfirst(lc), opno, inputcollid, ctx))
			return true;
	}
	return false;
}

/*
 * grouping_check_operand
 * 		处理使用操作符 "opno" 和排序规则 "inputcollid" 的比较中的一个操作数
 * 		"arg"。
 *
 * 如果 "arg" 是分组列（在穿透 RelabelType 之后，或通过 CaseTestExpr 穿透到
 * 它所代表的 Var），则验证比较操作符的相等语义是否与分组 eqop 兼容，并且对于
 * 非确定性排序规则验证是否使用了相同的排序规则；这样的直接操作数随后就已完全
 * 处理完毕，不再递归进入。其他任何操作数都会正常遍历，因此埋在其中的分组列
 * 会被视为非操作数引用。
 */
static bool
grouping_check_operand(Node *arg, Oid opno, Oid inputcollid,
					   grouping_walker_ctx *ctx)
{
	Node	   *node = arg;

	while (node && IsA(node, RelabelType))
		node = (Node *) ((RelabelType *) node)->arg;

	if (node && IsA(node, CaseTestExpr))
		node = (Node *) ctx->case_var;

	if (node && IsA(node, Var))
	{
		Var		   *var = (Var *) node;
		Oid			grouping_eqop = ctx->get_eqop(var, ctx->cb_context);

		if (OidIsValid(grouping_eqop))
		{
			/* 不兼容的相等语义 */
			if (!equality_ops_are_compatible(opno, grouping_eqop))
				return true;
			/* 非确定性排序规则在不同排序规则下进行比较 */
			if (OidIsValid(var->varcollid) &&
				!get_collation_isdeterministic(var->varcollid) &&
				inputcollid != var->varcollid)
				return true;
		}
		return false;			/* 直接操作数已处理；不要递归 */
	}

	return grouping_conflict_walker(arg, ctx);
}

/*
 * 在 "exprs" 之上构建 ScalarArrayOpExpr。"haveNonConst" 指示是否至少有一个
 * 表达式不是 Const。为 false 时直接构建数组常量；否则必须构建子 ArrayExpr。
 * 如果未直接用于输出表达式树，则释放 "exprs" 列表。
 */
ScalarArrayOpExpr *
make_SAOP_expr(Oid oper, Node *leftexpr, Oid coltype, Oid arraycollid,
			   Oid inputcollid, List *exprs, bool haveNonConst)
{
	Node	   *arrayNode = NULL;
	ScalarArrayOpExpr *saopexpr = NULL;
	Oid			arraytype = get_array_type(coltype);

	if (!OidIsValid(arraytype))
		return NULL;

	/*
	 * 从常量列表组装数组。构建常量数组似乎更划算。但在存在其他节点的情况下，
	 * 我们在这里没有具体值，必须改用 ArrayExpr。
	 */
	if (haveNonConst)
	{
		ArrayExpr  *arrayExpr = makeNode(ArrayExpr);

		/* array_collid 将由 parse_collate.c 设置 */
		arrayExpr->element_typeid = coltype;
		arrayExpr->array_typeid = arraytype;
		arrayExpr->multidims = false;
		arrayExpr->elements = exprs;
		arrayExpr->location = -1;

		arrayNode = (Node *) arrayExpr;
	}
	else
	{
		int16		typlen;
		bool		typbyval;
		char		typalign;
		Datum	   *elems;
		bool	   *nulls;
		int			i = 0;
		ArrayType  *arrayConst;
		int			dims[1] = {list_length(exprs)};
		int			lbs[1] = {1};

		get_typlenbyvalalign(coltype, &typlen, &typbyval, &typalign);

		elems = palloc_array(Datum, list_length(exprs));
		nulls = palloc_array(bool, list_length(exprs));
		foreach_node(Const, value, exprs)
		{
			elems[i] = value->constvalue;
			nulls[i++] = value->constisnull;
		}

		arrayConst = construct_md_array(elems, nulls, 1, dims, lbs,
										coltype, typlen, typbyval, typalign);
		arrayNode = (Node *) makeConst(arraytype, -1, arraycollid,
									   -1, PointerGetDatum(arrayConst),
									   false, false);

		pfree(elems);
		pfree(nulls);
		list_free(exprs);
	}

	/* 构建 SAOP 表达式节点 */
	saopexpr = makeNode(ScalarArrayOpExpr);
	saopexpr->opno = oper;
	saopexpr->opfuncid = get_opcode(oper);
	saopexpr->hashfuncid = InvalidOid;
	saopexpr->negfuncid = InvalidOid;
	saopexpr->useOr = true;
	saopexpr->inputcollid = inputcollid;
	saopexpr->args = list_make2(leftexpr, arrayNode);
	saopexpr->location = -1;

	return saopexpr;
}
