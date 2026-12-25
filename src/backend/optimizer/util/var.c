/*-------------------------------------------------------------------------
 *
 * var.c
 * 	  Var 节点操作例程
 *
 * 注意：在大多数情况下，PlaceHolderVar 也被视为 Var，即使它包含的表达式
 * 不含变量。此外，在判断表达式是否包含变量时，CurrentOfExpr 也被当作
 * Var 处理。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/var.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/sysattr.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/clauses.h"
#include "optimizer/optimizer.h"
#include "optimizer/placeholder.h"
#include "optimizer/prep.h"
#include "parser/parsetree.h"
#include "rewrite/rewriteManip.h"


typedef struct
{
	Relids		varnos;
	PlannerInfo *root;
	int			sublevels_up;
} pull_varnos_context;

typedef struct
{
	Bitmapset  *varattnos;
	Index		varno;
} pull_varattnos_context;

typedef struct
{
	List	   *vars;
	int			sublevels_up;
} pull_vars_context;

typedef struct
{
	int			var_location;
	int			sublevels_up;
} locate_var_of_level_context;

typedef struct
{
	List	   *varlist;
	int			flags;
} pull_var_clause_context;

typedef struct
{
	PlannerInfo *root;			/* 可能为 NULL！ */
	Query	   *query;			/* 外层 Query */
	int			sublevels_up;
	bool		possible_sublink;	/* 别名中是否可能包含 SubLink？ */
	bool		inserted_sublink;	/* 是否已插入 SubLink？ */
} flatten_join_alias_vars_context;

static bool pull_varnos_walker(Node *node,
							   pull_varnos_context *context);
static bool pull_varattnos_walker(Node *node, pull_varattnos_context *context);
static bool pull_vars_walker(Node *node, pull_vars_context *context);
static bool contain_var_clause_walker(Node *node, void *context);
static bool contain_vars_of_level_walker(Node *node, int *sublevels_up);
static bool contain_vars_returning_old_or_new_walker(Node *node, void *context);
static bool locate_var_of_level_walker(Node *node,
									   locate_var_of_level_context *context);
static bool pull_var_clause_walker(Node *node,
								   pull_var_clause_context *context);
static Node *flatten_join_alias_vars_mutator(Node *node,
											 flatten_join_alias_vars_context *context);
static Node *flatten_group_exprs_mutator(Node *node,
										 flatten_join_alias_vars_context *context);
static Node *mark_nullable_by_grouping(PlannerInfo *root, Node *newnode,
									   Var *oldvar);
static Node *add_nullingrels_if_needed(PlannerInfo *root, Node *newnode,
									   Var *oldvar);
static bool is_standard_join_alias_expression(Node *newnode, Var *oldvar);
static void adjust_standard_join_alias_expression(Node *newnode, Var *oldvar);
static Relids alias_relid_set(Query *query, Relids relids);


/*
 * pull_varnos
 * 		创建解析树中出现的所有不同 varno 的集合。仅考虑引用零级范围表
 * 		条目的 varno。
 *
 * 结果包含解析树中 Var.varnullingrels 和 PlaceHolderVar.phnullingrels
 * 字段里提及的外连接 relids。
 *
 * 如果不需要处理 PlaceHolderVar，可将 "root" 传入 NULL。
 *
 * 注意：此函数用于尚未规划的表达式。因此它可能会遇到裸 SubLink，此时需要
 * 递归进入它们，查找对目标范围表层级的上层引用！但遇到已完成的 SubPlan 时，
 * 只需查看传递给该子计划的参数即可。
 */
Relids
pull_varnos(PlannerInfo *root, Node *node)
{
	pull_varnos_context context;

	context.varnos = NULL;
	context.root = root;
	context.sublevels_up = 0;

	/*
	 * 必须准备好从 Query 或裸表达式树开始遍历；如果是 Query，则不希望递增
	 * sublevels_up。
	 */
	query_or_expression_tree_walker(node,
									pull_varnos_walker,
									&context,
									0);

	return context.varnos;
}

/*
 * pull_varnos_of_level
 * 		创建解析树中出现的所有不同 varno 的集合。仅考虑指定层级的 Var。
 */
Relids
pull_varnos_of_level(PlannerInfo *root, Node *node, int levelsup)
{
	pull_varnos_context context;

	context.varnos = NULL;
	context.root = root;
	context.sublevels_up = levelsup;

	/*
	 * 必须准备好从 Query 或裸表达式树开始遍历；如果是 Query，则不希望递增
	 * sublevels_up。
	 */
	query_or_expression_tree_walker(node,
									pull_varnos_walker,
									&context,
									0);

	return context.varnos;
}

static bool
pull_varnos_walker(Node *node, pull_varnos_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		if (var->varlevelsup == context->sublevels_up)
		{
			context->varnos = bms_add_member(context->varnos, var->varno);
			context->varnos = bms_add_members(context->varnos,
											  var->varnullingrels);
		}
		return false;
	}
	if (IsA(node, CurrentOfExpr))
	{
		CurrentOfExpr *cexpr = (CurrentOfExpr *) node;

		if (context->sublevels_up == 0)
			context->varnos = bms_add_member(context->varnos, cexpr->cvarno);
		return false;
	}
	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		/*
		 * 如果 PlaceHolderVar 不属于目标查询层级，则忽略它，转而递归进入其表达式，
		 * 查看是否包含任何属于目标层级的 Var。当调用方未传入 "root" 指针时也这样
		 * 做。（在那种情况下也许根本不应看到 PlaceHolderVar，但如果遇到了，这是
		 * 一种合理的行为。）
		 */
		if (phv->phlevelsup == context->sublevels_up &&
			context->root != NULL)
		{
			/*
			 * 理想情况下，PHV 对 context->varnos 的贡献是其 ph_eval_at 集合。不过，
			 * 此代码可能在 ph_eval_at 计算完成之前就被调用。如果找不到
			 * PlaceHolderInfo，则退回到保守假设：PHV 将在其语法层级（phv->phrels）
			 * 处求值。
			 *
			 * 另一个问题是，PlaceHolderVar 可能出现在已为子 appendrel 转换过的 qual
			 * 或 tlist 中。通常这样的 PHV 是源于其他某个关系的参数表达式，因此从父
			 * appendrel 到子关系的转换不会改变其 phrels，我们仍可直接采信 ph_eval_at。
			 * 但在边缘情况下，PHV 的原始 phrels 可能包含父 appendrel 本身，此时转换后
			 * 的 PHV 在 phrels 中会包含子 appendrel，必须相应地转换 ph_eval_at。
			 */
			PlaceHolderInfo *phinfo = NULL;

			if (phv->phlevelsup == 0)
			{
				if (phv->phid < context->root->placeholder_array_size)
					phinfo = context->root->placeholder_array[phv->phid];
			}
			if (phinfo == NULL)
			{
				/* 尚无 PlaceHolderInfo，使用 phrels */
				context->varnos = bms_add_members(context->varnos,
												  phv->phrels);
			}
			else if (bms_equal(phv->phrels, phinfo->ph_var->phrels))
			{
				/* 正常情况：使用 ph_eval_at */
				context->varnos = bms_add_members(context->varnos,
												  phinfo->ph_eval_at);
			}
			else
			{
				/* 已转换的 PlaceHolderVar：相应地转换 ph_eval_at */
				Relids		newevalat,
							delta;

				/* 移除从 phv->phrels 中移除的内容... */
				delta = bms_difference(phinfo->ph_var->phrels, phv->phrels);
				newevalat = bms_difference(phinfo->ph_eval_at, delta);
				/* ... 然后如果那确实是 ph_eval_at 的一部分... */
				if (!bms_equal(newevalat, phinfo->ph_eval_at))
				{
					/* ... 添加新增的内容 */
					delta = bms_difference(phv->phrels, phinfo->ph_var->phrels);
					newevalat = bms_join(newevalat, delta);
				}
				context->varnos = bms_join(context->varnos,
										   newevalat);
			}

			/*
			 * 在所有三种情况下，都在结果中包含 phnullingrels。不担心可能需要转换它，
			 * 因为 appendrel 只转换基关系的 varno，不转换外连接的 varno。
			 */
			context->varnos = bms_add_members(context->varnos,
											  phv->phnullingrels);
			return false;		/* 不递归进入表达式 */
		}
	}
	else if (IsA(node, Query))
	{
		/* 递归进入 RTE 子查询或尚未规划的 SubLink 子查询 */
		bool		result;

		context->sublevels_up++;
		result = query_tree_walker((Query *) node, pull_varnos_walker,
								   context, 0);
		context->sublevels_up--;
		return result;
	}
	return expression_tree_walker(node, pull_varnos_walker, context);
}


/*
 * pull_varattnos
 * 		查找表达式树中出现的所有不同属性号，并将它们添加到 *varattnos 的
 * 		初始内容中。仅考虑给定 varno 和零级范围表的 Var。
 *
 * 属性号偏移 FirstLowInvalidHeapAttributeNumber，以便在位图表示中包含
 * 系统属性（例如 OID）。
 *
 * 目前不支持未规划的子查询；现有用途不需要它。不过它会处理已规划的
 * SubPlan 节点，但只查看 "testexpr" 和 "args" 列表。（子计划不可能包含对
 * 当前层级 Var 的任何其他引用。）
 */
void
pull_varattnos(Node *node, Index varno, Bitmapset **varattnos)
{
	pull_varattnos_context context;

	context.varattnos = *varattnos;
	context.varno = varno;

	(void) pull_varattnos_walker(node, &context);

	*varattnos = context.varattnos;
}

static bool
pull_varattnos_walker(Node *node, pull_varattnos_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		if (var->varno == context->varno && var->varlevelsup == 0)
			context->varattnos =
				bms_add_member(context->varattnos,
							   var->varattno - FirstLowInvalidHeapAttributeNumber);
		return false;
	}

	/* 不应遇到未规划的子查询 */
	Assert(!IsA(node, Query));

	return expression_tree_walker(node, pull_varattnos_walker, context);
}


/*
 * pull_vars_of_level
 * 		创建给定解析树中引用指定查询层级的所有 Var（和 PlaceHolderVar）
 * 		的列表。
 *
 * 注意：Var 未被复制，只是链接到列表中。
 */
List *
pull_vars_of_level(Node *node, int levelsup)
{
	pull_vars_context context;

	context.vars = NIL;
	context.sublevels_up = levelsup;

	/*
	 * 必须准备好从 Query 或裸表达式树开始遍历；如果是 Query，则不希望递增
	 * sublevels_up。
	 */
	query_or_expression_tree_walker(node,
									pull_vars_walker,
									&context,
									0);

	return context.vars;
}

static bool
pull_vars_walker(Node *node, pull_vars_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		if (var->varlevelsup == context->sublevels_up)
			context->vars = lappend(context->vars, var);
		return false;
	}
	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		if (phv->phlevelsup == context->sublevels_up)
			context->vars = lappend(context->vars, phv);
		/* 不希望查看所包含的表达式内部 */
		return false;
	}
	if (IsA(node, Query))
	{
		/* 递归进入 RTE 子查询或尚未规划的 SubLink 子查询 */
		bool		result;

		context->sublevels_up++;
		result = query_tree_walker((Query *) node, pull_vars_walker,
								   context, 0);
		context->sublevels_up--;
		return result;
	}
	return expression_tree_walker(node, pull_vars_walker, context);
}


/*
 * contain_var_clause
 * 	  递归扫描子句以发现它是否包含任何 Var 节点（属于当前查询层级）。
 *
 * 	  如果找到任何 Var 节点，则返回 true。
 *
 * 不检查子查询，因此仅能在 SubLink 化简为 SubPlan 之后使用！
 */
bool
contain_var_clause(Node *node)
{
	return contain_var_clause_walker(node, NULL);
}

static bool
contain_var_clause_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Var))
	{
		if (((Var *) node)->varlevelsup == 0)
			return true;		/* 中止树遍历并返回 true */
		return false;
	}
	if (IsA(node, CurrentOfExpr))
		return true;
	if (IsA(node, PlaceHolderVar))
	{
		if (((PlaceHolderVar *) node)->phlevelsup == 0)
			return true;		/* 中止树遍历并返回 true */
		/* else fall through to check the contained expr */
	}
	return expression_tree_walker(node, contain_var_clause_walker, context);
}


/*
 * contain_vars_of_level
 * 	  递归扫描子句以发现它是否包含指定查询层级的任何 Var 节点。
 *
 * 	  如果找到任何此类 Var，则返回 true。
 *
 * 会递归进入 SubLink。此外，也可以直接对 Query 调用。
 */
bool
contain_vars_of_level(Node *node, int levelsup)
{
	int			sublevels_up = levelsup;

	return query_or_expression_tree_walker(node,
										   contain_vars_of_level_walker,
										   &sublevels_up,
										   0);
}

static bool
contain_vars_of_level_walker(Node *node, int *sublevels_up)
{
	if (node == NULL)
		return false;
	if (IsA(node, Var))
	{
		if (((Var *) node)->varlevelsup == *sublevels_up)
			return true;		/* 中止树遍历并返回 true */
		return false;
	}
	if (IsA(node, CurrentOfExpr))
	{
		if (*sublevels_up == 0)
			return true;
		return false;
	}
	if (IsA(node, PlaceHolderVar))
	{
		if (((PlaceHolderVar *) node)->phlevelsup == *sublevels_up)
			return true;		/* 中止树遍历并返回 true */
		/* else fall through to check the contained expr */
	}
	if (IsA(node, Query))
	{
		/* 递归进入子查询 */
		bool		result;

		(*sublevels_up)++;
		result = query_tree_walker((Query *) node,
								   contain_vars_of_level_walker,
								   sublevels_up,
								   0);
		(*sublevels_up)--;
		return result;
	}
	return expression_tree_walker(node,
								  contain_vars_of_level_walker,
								  sublevels_up);
}


/*
 * contain_vars_returning_old_or_new
 * 	  递归扫描子句以发现它是否包含任何 varreturningtype 为
 * 	  VAR_RETURNING_OLD 或 VAR_RETURNING_NEW 的（当前查询层级的）Var 节点。
 *
 * 	  如果找到任何此类节点，则返回 true。
 *
 * 也会检测任何 ReturningExpr --- 如果 OLD/NEW Var 已被重写，我们仍将其视为
 * 返回 OLD/NEW 值的子句。
 *
 * 不检查子查询，因此仅能在 SubLink 化简为 SubPlan 之后使用！
 */
bool
contain_vars_returning_old_or_new(Node *node)
{
	return contain_vars_returning_old_or_new_walker(node, NULL);
}

static bool
contain_vars_returning_old_or_new_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Var))
	{
		if (((Var *) node)->varlevelsup == 0 &&
			((Var *) node)->varreturningtype != VAR_RETURNING_DEFAULT)
			return true;		/* 中止树遍历并返回 true */
		return false;
	}
	if (IsA(node, ReturningExpr))
	{
		if (((ReturningExpr *) node)->retlevelsup == 0)
			return true;		/* 中止树遍历并返回 true */
		return false;
	}
	return expression_tree_walker(node, contain_vars_returning_old_or_new_walker,
								  context);
}


/*
 * locate_var_of_level
 * 	  查找指定查询层级的任意 Var 的解析位置。
 *
 * 如果查询树中没有此类 Var，或者它们全都没有已知的解析位置，则返回 -1。
 * （前一种情况可能是调用方错误，但不费心将其与后一种情况区分开。）
 *
 * 会递归进入 SubLink。此外，也可以直接对 Query 调用。
 *
 * 注意：将此功能合并到 contain_vars_of_level 中似乎很合适，但那会使该函数的
 * API 复杂化。目前，此函数仅用于错误报告，因此节省 CPU 周期可能并不重要。
 */
int
locate_var_of_level(Node *node, int levelsup)
{
	locate_var_of_level_context context;

	context.var_location = -1;	/* 以防什么也找不到 */
	context.sublevels_up = levelsup;

	(void) query_or_expression_tree_walker(node,
										   locate_var_of_level_walker,
										   &context,
										   0);

	return context.var_location;
}

static bool
locate_var_of_level_walker(Node *node,
						   locate_var_of_level_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		if (var->varlevelsup == context->sublevels_up &&
			var->location >= 0)
		{
			context->var_location = var->location;
			return true;		/* 中止树遍历并返回 true */
		}
		return false;
	}
	if (IsA(node, CurrentOfExpr))
	{
		/* 由于 CurrentOfExpr 不携带位置信息，无能为力 */
		return false;
	}
	/* PlaceHolderVar 无需额外代码；只需查看所包含的表达式 */
	if (IsA(node, Query))
	{
		/* 递归进入子查询 */
		bool		result;

		context->sublevels_up++;
		result = query_tree_walker((Query *) node,
								   locate_var_of_level_walker,
								   context,
								   0);
		context->sublevels_up--;
		return result;
	}
	return expression_tree_walker(node,
								  locate_var_of_level_walker,
								  context);
}


/*
 * pull_var_clause
 * 	  递归地从表达式子句中提取所有 Var 节点。
 *
 * 	  根据 'flags' 中的以下标志位处理 Aggref：
 * 		PVC_INCLUDE_AGGREGATES		在输出列表中包含 Aggref
 * 		PVC_RECURSE_AGGREGATES		递归进入 Aggref 参数
 * 		两者均未设置				发现 Aggref 时抛出错误
 * 	  仅当指定了 PVC_RECURSE_AGGREGATES 时，Aggref 表达式内的 Var 才会
 * 	  包含在结果中。
 *
 * 	  根据 'flags' 中的以下标志位处理 WindowFunc：
 * 		PVC_INCLUDE_WINDOWFUNCS		在输出列表中包含 WindowFunc
 * 		PVC_RECURSE_WINDOWFUNCS		递归进入 WindowFunc 参数
 * 		两者均未设置				发现 WindowFunc 时抛出错误
 * 	  仅当指定了 PVC_RECURSE_WINDOWFUNCS 时，WindowFunc 表达式内的 Var
 * 	  才会包含在结果中。
 *
 * 	  根据 'flags' 中的以下标志位处理 PlaceHolderVar：
 * 		PVC_INCLUDE_PLACEHOLDERS	在输出列表中包含 PlaceHolderVar
 * 		PVC_RECURSE_PLACEHOLDERS	递归进入 PlaceHolderVar 参数
 * 		两者均未设置				发现 PlaceHolderVar 时抛出错误
 * 	  仅当指定了 PVC_RECURSE_PLACEHOLDERS 时，PHV 表达式内的 Var 才会
 * 	  包含在结果中。
 *
 * 	  GroupingFunc 的处理方式与 Aggref 完全相同，因此不需要自己的标志位。
 *
 * 	  在所有情况下都忽略 CurrentOfExpr 节点。
 *
 * 	  此处不应见到上层 Var（varlevelsup > 0），上层 Aggref 和
 * 	  PlaceHolderVar 亦同。
 *
 * 	  返回找到的节点列表。注意节点本身未被复制，只是被引用。
 *
 * 不检查子查询，因此仅能在 SubLink 化简为 SubPlan 之后使用！
 */
List *
pull_var_clause(Node *node, int flags)
{
	pull_var_clause_context context;

	/* 断言调用方未指定不一致的标志 */
	Assert((flags & (PVC_INCLUDE_AGGREGATES | PVC_RECURSE_AGGREGATES))
		   != (PVC_INCLUDE_AGGREGATES | PVC_RECURSE_AGGREGATES));
	Assert((flags & (PVC_INCLUDE_WINDOWFUNCS | PVC_RECURSE_WINDOWFUNCS))
		   != (PVC_INCLUDE_WINDOWFUNCS | PVC_RECURSE_WINDOWFUNCS));
	Assert((flags & (PVC_INCLUDE_PLACEHOLDERS | PVC_RECURSE_PLACEHOLDERS))
		   != (PVC_INCLUDE_PLACEHOLDERS | PVC_RECURSE_PLACEHOLDERS));

	context.varlist = NIL;
	context.flags = flags;

	pull_var_clause_walker(node, &context);
	return context.varlist;
}

static bool
pull_var_clause_walker(Node *node, pull_var_clause_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Var))
	{
		if (((Var *) node)->varlevelsup != 0)
			elog(ERROR, "Upper-level Var found where not expected");
		context->varlist = lappend(context->varlist, node);
		return false;
	}
	else if (IsA(node, Aggref))
	{
		if (((Aggref *) node)->agglevelsup != 0)
			elog(ERROR, "Upper-level Aggref found where not expected");
		if (context->flags & PVC_INCLUDE_AGGREGATES)
		{
			context->varlist = lappend(context->varlist, node);
			/* 不向下进入所包含的表达式 */
			return false;
		}
		else if (context->flags & PVC_RECURSE_AGGREGATES)
		{
			/* fall through to recurse into the aggregate's arguments */
		}
		else
			elog(ERROR, "Aggref found where not expected");
	}
	else if (IsA(node, GroupingFunc))
	{
		if (((GroupingFunc *) node)->agglevelsup != 0)
			elog(ERROR, "Upper-level GROUPING found where not expected");
		if (context->flags & PVC_INCLUDE_AGGREGATES)
		{
			context->varlist = lappend(context->varlist, node);
			/* 不向下进入所包含的表达式 */
			return false;
		}
		else if (context->flags & PVC_RECURSE_AGGREGATES)
		{
			/* fall through to recurse into the GroupingFunc's arguments */
		}
		else
			elog(ERROR, "GROUPING found where not expected");
	}
	else if (IsA(node, WindowFunc))
	{
		/* WindowFunc 没有可检查的 levelsup 字段... */
		if (context->flags & PVC_INCLUDE_WINDOWFUNCS)
		{
			context->varlist = lappend(context->varlist, node);
			/* 不向下进入所包含的表达式 */
			return false;
		}
		else if (context->flags & PVC_RECURSE_WINDOWFUNCS)
		{
			/* fall through to recurse into the windowfunc's arguments */
		}
		else
			elog(ERROR, "WindowFunc found where not expected");
	}
	else if (IsA(node, PlaceHolderVar))
	{
		if (((PlaceHolderVar *) node)->phlevelsup != 0)
			elog(ERROR, "Upper-level PlaceHolderVar found where not expected");
		if (context->flags & PVC_INCLUDE_PLACEHOLDERS)
		{
			context->varlist = lappend(context->varlist, node);
			/* 不向下进入所包含的表达式 */
			return false;
		}
		else if (context->flags & PVC_RECURSE_PLACEHOLDERS)
		{
			/* fall through to recurse into the placeholder's expression */
		}
		else
			elog(ERROR, "PlaceHolderVar found where not expected");
	}
	return expression_tree_walker(node, pull_var_clause_walker, context);
}


/*
 * flatten_join_alias_vars
 * 	  将引用 JOIN 输出的 Var 替换为对原始关系变量的引用。这使得涉及此类
 * 	  Var 的 qual 能够下推。引用 JOIN 关系的整行 Var 会被展开为命名各个
 * 	  输出 Var 的 RowExpr 构造。这是必需的，因为我们不会将 JOIN 作为基关系
 * 	  扫描，而那是执行器能直接处理整行 Var 的唯一方式。
 *
 * 这还会调整某些表达式节点类型中的 relid 集合，以用包含的基关系和外连接关系
 * 替换任何连接 relid。
 *
 * 如果 JOIN 包含已扁平化的子查询，其连接别名条目现在可能是任意表达式，而
 * 不仅是 Var。这在两个重要方面影响此函数。首先，我们可能会发现自己正在向
 * 子查询中插入 SubLink 表达式，如果是这样，必须确保它们的 Query.hasSubLinks
 * 字段被设为 true。如果连接别名列表中存在任何 SubLink，外层 Query 应当已经
 * 有 hasSubLinks = true，因此这仅与未扁平化的子查询相关。其次，必须保留
 * 附加在所替换别名 Var 上的任何 varnullingrels 信息。如果替换表达式是 Var、
 * PlaceHolderVar 或由它们构建而成，可以直接将 varnullingrels 位添加到现有
 * nullingrels 字段；否则必须添加 PlaceHolderVar 包装。
 */
Node *
flatten_join_alias_vars(PlannerInfo *root, Query *query, Node *node)
{
	flatten_join_alias_vars_context context;

	/*
	 * 不期望此函数应用于整个 Query，仅应用于表达式或 LATERAL 子查询。因此，如果
	 * 顶层节点是 Query，可以立即递增 sublevels_up。
	 */
	Assert(node != (Node *) query);

	context.root = root;
	context.query = query;
	context.sublevels_up = 0;
	/* 标记连接别名是否可能包含 SubLink */
	context.possible_sublink = query->hasSubLinks;
	/* 如果 hasSubLinks 已为 true，无需费力检查 */
	context.inserted_sublink = query->hasSubLinks;

	return flatten_join_alias_vars_mutator(node, &context);
}

/*
 * flatten_join_alias_for_parser
 *
 * flatten_join_alias_vars 的这个变体由解析器使用，用于在检查 GROUP BY
 * 有效性之前展开连接别名 Var。在那种情况下我们没有 root 结构体。幸运的是，
 * 我们仅在创建 PlaceHolderVar 时才需要 root。在解析器的用法中可以避免创建
 * PlaceHolderVar，因为它不会处理任意表达式：只要
 * adjust_standard_join_alias_expression 能处理解析器可能作为连接别名表达式
 * 创建的所有内容，就没有问题。
 *
 * "node" 可能是待展开连接别名 Var 的 Query 的某个子查询的一部分。
 * "sublevels_up" 表示我们从给定查询下方多深处开始。
 */
Node *
flatten_join_alias_for_parser(Query *query, Node *node, int sublevels_up)
{
	flatten_join_alias_vars_context context;

	/*
	 * 不期望此函数应用于整个 Query，仅应用于表达式或 LATERAL 子查询。因此，如果
	 * 顶层节点是 Query，可以立即递增 sublevels_up。
	 */
	Assert(node != (Node *) query);

	context.root = NULL;
	context.query = query;
	context.sublevels_up = sublevels_up;
	/* 标记连接别名是否可能包含 SubLink */
	context.possible_sublink = query->hasSubLinks;
	/* 如果 hasSubLinks 已为 true，无需费力检查 */
	context.inserted_sublink = query->hasSubLinks;

	return flatten_join_alias_vars_mutator(node, &context);
}

static Node *
flatten_join_alias_vars_mutator(Node *node,
								flatten_join_alias_vars_context *context)
{
	if (node == NULL)
		return NULL;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;
		RangeTblEntry *rte;
		Node	   *newvar;

		/* 除非 Var 属于目标层级的 JOIN，否则不做修改 */
		if (var->varlevelsup != context->sublevels_up)
			return node;		/* 实际上无需复制 */
		rte = rt_fetch(var->varno, context->query->rtable);
		if (rte->rtekind != RTE_JOIN)
			return node;
		if (var->varattno == InvalidAttrNumber)
		{
			/* 必须展开整行引用 */
			RowExpr    *rowexpr;
			List	   *fields = NIL;
			List	   *colnames = NIL;
			ListCell   *lv;
			ListCell   *ln;

			Assert(list_length(rte->joinaliasvars) == list_length(rte->eref->colnames));
			forboth(lv, rte->joinaliasvars, ln, rte->eref->colnames)
			{
				newvar = (Node *) lfirst(lv);
				/* 忽略已删除列 */
				if (newvar == NULL)
					continue;
				newvar = copyObject(newvar);

				/*
				 * 如果正在展开从上层查询向下传递的别名，则必须调整其 varlevelsup 字段。
				 */
				if (context->sublevels_up != 0)
					IncrementVarSublevelsUp(newvar, context->sublevels_up, 0);
				/* 如果可能，保留原始 Var 的位置 */
				if (IsA(newvar, Var))
					((Var *) newvar)->location = var->location;
				/* 递归处理，以防连接输入本身也是连接 */
				/* （如需要，还会负责设置 inserted_sublink） */
				newvar = flatten_join_alias_vars_mutator(newvar, context);
				fields = lappend(fields, newvar);
				/* 还需要未删除列的名称 */
				colnames = lappend(colnames, copyObject((Node *) lfirst(ln)));
			}
			rowexpr = makeNode(RowExpr);
			rowexpr->args = fields;
			rowexpr->row_typeid = var->vartype;
			rowexpr->row_format = COERCE_IMPLICIT_CAST;
			/* vartype 将始终为 RECORDOID，因此始终需要 colnames */
			rowexpr->colnames = colnames;
			rowexpr->location = var->location;

			/* 最后，向替换表达式添加任何 varnullingrels */
			return add_nullingrels_if_needed(context->root, (Node *) rowexpr,
											 var);
		}

		/* 展开连接别名引用 */
		Assert(var->varattno > 0);
		newvar = (Node *) list_nth(rte->joinaliasvars, var->varattno - 1);
		Assert(newvar != NULL);
		newvar = copyObject(newvar);

		/*
		 * 如果正在展开从上层查询向下传递的别名，则必须调整其 varlevelsup 字段。
		 */
		if (context->sublevels_up != 0)
			IncrementVarSublevelsUp(newvar, context->sublevels_up, 0);

		/* 如果可能，保留原始 Var 的位置 */
		if (IsA(newvar, Var))
			((Var *) newvar)->location = var->location;

		/* 递归处理，以防连接输入本身也是连接 */
		newvar = flatten_join_alias_vars_mutator(newvar, context);

		/* 检测是否正在向查询添加 SubLink */
		if (context->possible_sublink && !context->inserted_sublink)
			context->inserted_sublink = checkExprHasSubLink(newvar);

		/* 最后，向替换表达式添加任何 varnullingrels */
		return add_nullingrels_if_needed(context->root, newvar, var);
	}
	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		/*
		 * 高于目标层级的 PHV 不可能包含目标层级的连接别名，也没有需要修正的 relid
		 * 集合，因此原样返回。
		 */
		if (phv->phlevelsup > context->sublevels_up)
			return node;		/* 实际上无需复制 */

		/*
		 * 目标层级 PHV 的下推副本已由 preprocess_subquery_phvs 预处理，因此可能
		 * 包含 SubPlan 且不含未扁平化的目标层级别名；对它执行浅拷贝而非递归。其他
		 * 任何 PHV 都会递归处理，因为它可能仍持有目标层级别名。
		 */
		if (phv->phlevelsup == context->sublevels_up &&
			context->sublevels_up > 0)
		{
			PlaceHolderVar *newphv = makeNode(PlaceHolderVar);

			memcpy(newphv, phv, sizeof(PlaceHolderVar));
			phv = newphv;
		}
		else
			phv = (PlaceHolderVar *) expression_tree_mutator(node,
															 flatten_join_alias_vars_mutator,
															 context);
		/* 现在修正 PlaceHolderVar 的 relid 集合 */
		if (phv->phlevelsup == context->sublevels_up)
		{
			phv->phrels = alias_relid_set(context->query,
										  phv->phrels);
			/* *不*修改 phnullingrels */
		}
		return (Node *) phv;
	}

	if (IsA(node, Query))
	{
		/* 递归进入 RTE 子查询或尚未规划的 SubLink 子查询 */
		Query	   *newnode;
		bool		save_inserted_sublink;

		context->sublevels_up++;
		save_inserted_sublink = context->inserted_sublink;
		context->inserted_sublink = ((Query *) node)->hasSubLinks;
		newnode = query_tree_mutator((Query *) node,
									 flatten_join_alias_vars_mutator,
									 context,
									 QTW_IGNORE_JOINALIASES);
		newnode->hasSubLinks |= context->inserted_sublink;
		context->inserted_sublink = save_inserted_sublink;
		context->sublevels_up--;
		return (Node *) newnode;
	}
	/* 不支持已规划的树 */
	Assert(!IsA(node, SubPlan));
	Assert(!IsA(node, AlternativeSubPlan));
	/* 此处不应需要处理这些规划器辅助节点 */
	Assert(!IsA(node, SpecialJoinInfo));
	Assert(!IsA(node, PlaceHolderInfo));
	Assert(!IsA(node, MinMaxAggInfo));

	return expression_tree_mutator(node, flatten_join_alias_vars_mutator, context);
}

/*
 * flatten_group_exprs
 * 	  将引用 GROUP 输出的 Var 替换为底层分组表达式。
 *
 * 必须保留附加在所替换分组 Var 上的任何 varnullingrels 信息。如果替换表达式
 * 是 Var、PlaceHolderVar 或由它们构建而成，可以直接将 varnullingrels 位添加
 * 到现有 nullingrels 字段；否则必须添加 PlaceHolderVar 包装。
 *
 * 注意：root 可以传入 NULL，这就是必须单独传入 Query 的原因。仅在保留
 * varnullingrels 时才需要 root 本身。如果特定用例不需要保留 varnullingrels
 * （例如反解析源文本或扫描易变函数），或者已经确保查询不可能包含分组集，
 * 调用方可以安全地传入 NULL。
 */
Node *
flatten_group_exprs(PlannerInfo *root, Query *query, Node *node)
{
	flatten_join_alias_vars_context context;

	/*
	 * 不期望此函数应用于整个 Query，仅应用于表达式或 LATERAL 子查询。因此，如果
	 * 顶层节点是 Query，可以立即递增 sublevels_up。
	 */
	Assert(node != (Node *) query);

	context.root = root;
	context.query = query;
	context.sublevels_up = 0;
	/* 标记分组表达式是否可能包含 SubLink */
	context.possible_sublink = query->hasSubLinks;
	/* 如果 hasSubLinks 已为 true，无需费力检查 */
	context.inserted_sublink = query->hasSubLinks;

	return flatten_group_exprs_mutator(node, &context);
}

static Node *
flatten_group_exprs_mutator(Node *node,
							flatten_join_alias_vars_context *context)
{
	if (node == NULL)
		return NULL;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;
		RangeTblEntry *rte;
		Node	   *newvar;

		/* 除非 Var 属于目标层级的 GROUP，否则不做修改 */
		if (var->varlevelsup != context->sublevels_up)
			return node;		/* 实际上无需复制 */
		rte = rt_fetch(var->varno, context->query->rtable);
		if (rte->rtekind != RTE_GROUP)
			return node;

		/* 展开分组表达式引用 */
		Assert(var->varattno > 0);
		newvar = (Node *) list_nth(rte->groupexprs, var->varattno - 1);
		Assert(newvar != NULL);
		newvar = copyObject(newvar);

		/*
		 * 如果正在展开从上层查询向下传递的表达式，则必须调整其 varlevelsup 字段。
		 */
		if (context->sublevels_up != 0)
			IncrementVarSublevelsUp(newvar, context->sublevels_up, 0);

		/* 如果可能，保留原始 Var 的位置 */
		if (IsA(newvar, Var))
			((Var *) newvar)->location = var->location;

		/* 检测是否正在向查询添加 SubLink */
		if (context->possible_sublink && !context->inserted_sublink)
			context->inserted_sublink = checkExprHasSubLink(newvar);

		/* 最后，向替换表达式添加任何 varnullingrels */
		return mark_nullable_by_grouping(context->root, newvar, var);
	}

	if (IsA(node, Aggref))
	{
		Aggref	   *agg = (Aggref *) node;

		if ((int) agg->agglevelsup == context->sublevels_up)
		{
			/*
			 * 如果遇到原始层级的聚合调用，不要递归进入其普通参数、ORDER BY 参数或过滤
			 * 条件；那里不存在分组 Var。但应像直接参数不在聚合中一样检查它们。
			 */
			agg = copyObject(agg);
			agg->aggdirectargs = (List *)
				flatten_group_exprs_mutator((Node *) agg->aggdirectargs, context);

			return (Node *) agg;
		}

		/*
		 * 可以完全跳过递归进入更高层级的聚合，因为它们不可能包含我们关注的 Var
		 * （见 transformAggregateCall）。不过确实需要检查更低层级的聚合。
		 */
		if ((int) agg->agglevelsup > context->sublevels_up)
			return node;
	}

	if (IsA(node, GroupingFunc))
	{
		GroupingFunc *grp = (GroupingFunc *) node;

		/*
		 * 如果遇到原始层级或更高层级的 GroupingFunc 节点，不要递归进入其参数；那里
		 * 不存在分组 Var。
		 */
		if ((int) grp->agglevelsup >= context->sublevels_up)
			return node;
	}

	if (IsA(node, Query))
	{
		/* 递归进入 RTE 子查询或尚未规划的 SubLink 子查询 */
		Query	   *newnode;
		bool		save_inserted_sublink;

		context->sublevels_up++;
		save_inserted_sublink = context->inserted_sublink;
		context->inserted_sublink = ((Query *) node)->hasSubLinks;
		newnode = query_tree_mutator((Query *) node,
									 flatten_group_exprs_mutator,
									 context,
									 QTW_IGNORE_GROUPEXPRS);
		newnode->hasSubLinks |= context->inserted_sublink;
		context->inserted_sublink = save_inserted_sublink;
		context->sublevels_up--;
		return (Node *) newnode;
	}

	return expression_tree_mutator(node, flatten_group_exprs_mutator,
								   context);
}

/*
 * 将 oldvar 的 varnullingrels（如果有）添加到扁平化的分组表达式中。newnode
 * 已经过复制，因此可以自由修改。
 */
static Node *
mark_nullable_by_grouping(PlannerInfo *root, Node *newnode, Var *oldvar)
{
	Relids		relids;

	if (root == NULL)
		return newnode;
	if (oldvar->varnullingrels == NULL)
		return newnode;			/* 无需操作 */

	Assert(bms_equal(oldvar->varnullingrels,
					 bms_make_singleton(root->group_rtindex)));

	relids = pull_varnos_of_level(root, newnode, oldvar->varlevelsup);

	if (!bms_is_empty(relids))
	{
		/*
		 * 如果 newnode 不是无变量的，则设置该表达式内包含的 Var 或 PHV 的
		 * nullingrels。这在理论上并不真正"正确"，因为可能因分组集而可空的是整个
		 * 表达式，而不是它的各个 Var。但在实践中有效，因为我们所需要的是该表达式能
		 * 以某种方式与等价类中的同一表达式区分开来，而标记其 Var 足以达到此目的。
		 */
		newnode = add_nulling_relids(newnode,
									 relids,
									 oldvar->varnullingrels);
	}
	else						/* 无变量？ */
	{
		/*
		 * 如果 newnode 无变量且不包含易变函数或集合返回函数，则可将其视为冗余的
		 * 等价类成员。因此用新的 PlaceHolderVar 包装它以携带 nullingrels。否则
		 * 不费心做任何更改。
		 *
		 * 分组表达式中不允许使用聚合函数和窗口函数。
		 */
		Assert(!contain_agg_clause(newnode));
		Assert(!contain_window_function(newnode));

		if (!contain_volatile_functions(newnode) &&
			!expression_returns_set(newnode))
		{
			PlaceHolderVar *newphv;
			Relids		phrels;

			phrels = get_relids_in_jointree((Node *) root->parse->jointree,
											true, false);
			Assert(!bms_is_empty(phrels));

			newphv = make_placeholder_expr(root, (Expr *) newnode, phrels);
			/* newphv 的 phlevelsup 为零且 phnullingrels 为 NULL；修正它 */
			newphv->phlevelsup = oldvar->varlevelsup;
			newphv->phnullingrels = bms_copy(oldvar->varnullingrels);
			newnode = (Node *) newphv;
		}
	}

	return newnode;
}

/*
 * 将 oldvar 的 varnullingrels（如果有）添加到扁平化的连接别名表达式中。
 * newnode 已经过复制，因此可以自由修改。
 */
static Node *
add_nullingrels_if_needed(PlannerInfo *root, Node *newnode, Var *oldvar)
{
	if (oldvar->varnullingrels == NULL)
		return newnode;			/* 无需操作 */
	/* 如果可能，通过添加到现有的 nullingrel 字段来实现 */
	if (is_standard_join_alias_expression(newnode, oldvar))
		adjust_standard_join_alias_expression(newnode, oldvar);
	else if (root)
	{
		/*
		 * 可以插入一个 PlaceHolderVar 来携带 nullingrels。不过，决定在何处对该 PHV
		 * 求值略微棘手。我们先尝试在新表达式的自然语义层级求值；但如果该表达式
		 * 无变量，则退回到在 oldvar 作为别名 Var 所对应的连接处求值。
		 */
		PlaceHolderVar *newphv;
		Index		levelsup = oldvar->varlevelsup;
		Relids		phrels = pull_varnos_of_level(root, newnode, levelsup);

		if (bms_is_empty(phrels))	/* 无变量？ */
		{
			if (levelsup != 0)	/* 否则这行不通 */
				elog(ERROR, "unsupported join alias expression");
			phrels = get_relids_for_join(root->parse, oldvar->varno);
			/* 如果是外连接，在连接下方而非上方求值 */
			phrels = bms_del_member(phrels, oldvar->varno);
			Assert(!bms_is_empty(phrels));
		}
		newphv = make_placeholder_expr(root, (Expr *) newnode, phrels);
		/* newphv 的 phlevelsup 为零且 phnullingrels 为 NULL；修正它 */
		newphv->phlevelsup = levelsup;
		newphv->phnullingrels = bms_copy(oldvar->varnullingrels);
		newnode = (Node *) newphv;
	}
	else
	{
		/* 糟糕，缺少对解析器可能构造的某种表达式的支持 */
		elog(ERROR, "unsupported join alias expression");
	}
	return newnode;
}

/*
 * 检查能否在不单独使用 PlaceHolderVar 的情况下将 nullingrels 插入此连接
 * 别名表达式。
 *
 * 此函数处理 Var、PlaceHolderVar 以及由它们构建的隐式强制转换和 COALESCE
 * 表达式。其覆盖范围需要处理解析器可能放入 joinaliasvars 的所有内容。
 */
static bool
is_standard_join_alias_expression(Node *newnode, Var *oldvar)
{
	if (newnode == NULL)
		return false;
	if (IsA(newnode, Var) &&
		((Var *) newnode)->varlevelsup == oldvar->varlevelsup)
		return true;
	else if (IsA(newnode, PlaceHolderVar) &&
			 ((PlaceHolderVar *) newnode)->phlevelsup == oldvar->varlevelsup)
		return true;
	else if (IsA(newnode, FuncExpr))
	{
		FuncExpr   *fexpr = (FuncExpr *) newnode;

		/*
		 * 需要假设该函数不会由 NULL 产生非 NULL 值，这对隐式强制转换而言是合理的，
		 * 但对其他情况则未必。（查看其 strictness 可能过于繁琐，而且如果有人忘记将
		 * 某个隐式强制转换标记为 strict，那会导致我们失败。）
		 */
		if (fexpr->funcformat != COERCE_IMPLICIT_CAST ||
			fexpr->args == NIL)
			return false;

		/*
		 * 仅检查第一个参数 --- 强制转换可能带有作为常量的附加参数。
		 */
		return is_standard_join_alias_expression(linitial(fexpr->args), oldvar);
	}
	else if (IsA(newnode, RelabelType))
	{
		RelabelType *relabel = (RelabelType *) newnode;

		/* 这绝对不会由 NULL 产生非 NULL 值 */
		return is_standard_join_alias_expression((Node *) relabel->arg, oldvar);
	}
	else if (IsA(newnode, CoerceViaIO))
	{
		CoerceViaIO *iocoerce = (CoerceViaIO *) newnode;

		/* 这绝对不会由 NULL 产生非 NULL 值 */
		return is_standard_join_alias_expression((Node *) iocoerce->arg, oldvar);
	}
	else if (IsA(newnode, ArrayCoerceExpr))
	{
		ArrayCoerceExpr *acoerce = (ArrayCoerceExpr *) newnode;

		/* 这绝对不会由 NULL 产生非 NULL 值（在数组层级） */
		return is_standard_join_alias_expression((Node *) acoerce->arg, oldvar);
	}
	else if (IsA(newnode, CoalesceExpr))
	{
		CoalesceExpr *cexpr = (CoalesceExpr *) newnode;
		ListCell   *lc;

		Assert(cexpr->args != NIL);
		foreach(lc, cexpr->args)
		{
			if (!is_standard_join_alias_expression(lfirst(lc), oldvar))
				return false;
		}
		return true;
	}
	else
		return false;
}

/*
 * 将 nullingrels 插入 is_standard_join_alias_expression 所接受的表达式中。
 */
static void
adjust_standard_join_alias_expression(Node *newnode, Var *oldvar)
{
	if (IsA(newnode, Var) &&
		((Var *) newnode)->varlevelsup == oldvar->varlevelsup)
	{
		Var		   *newvar = (Var *) newnode;

		newvar->varnullingrels = bms_add_members(newvar->varnullingrels,
												 oldvar->varnullingrels);
	}
	else if (IsA(newnode, PlaceHolderVar) &&
			 ((PlaceHolderVar *) newnode)->phlevelsup == oldvar->varlevelsup)
	{
		PlaceHolderVar *newphv = (PlaceHolderVar *) newnode;

		newphv->phnullingrels = bms_add_members(newphv->phnullingrels,
												oldvar->varnullingrels);
	}
	else if (IsA(newnode, FuncExpr))
	{
		FuncExpr   *fexpr = (FuncExpr *) newnode;

		adjust_standard_join_alias_expression(linitial(fexpr->args), oldvar);
	}
	else if (IsA(newnode, RelabelType))
	{
		RelabelType *relabel = (RelabelType *) newnode;

		adjust_standard_join_alias_expression((Node *) relabel->arg, oldvar);
	}
	else if (IsA(newnode, CoerceViaIO))
	{
		CoerceViaIO *iocoerce = (CoerceViaIO *) newnode;

		adjust_standard_join_alias_expression((Node *) iocoerce->arg, oldvar);
	}
	else if (IsA(newnode, ArrayCoerceExpr))
	{
		ArrayCoerceExpr *acoerce = (ArrayCoerceExpr *) newnode;

		adjust_standard_join_alias_expression((Node *) acoerce->arg, oldvar);
	}
	else if (IsA(newnode, CoalesceExpr))
	{
		CoalesceExpr *cexpr = (CoalesceExpr *) newnode;
		ListCell   *lc;

		Assert(cexpr->args != NIL);
		foreach(lc, cexpr->args)
		{
			adjust_standard_join_alias_expression(lfirst(lc), oldvar);
		}
	}
	else
		Assert(false);
}

/*
 * alias_relid_set：在 RT 索引集合中，用底层的基关系与外连接 relids 替换连接
 */
static Relids
alias_relid_set(Query *query, Relids relids)
{
	Relids		result = NULL;
	int			rtindex;

	rtindex = -1;
	while ((rtindex = bms_next_member(relids, rtindex)) >= 0)
	{
		RangeTblEntry *rte = rt_fetch(rtindex, query->rtable);

		if (rte->rtekind == RTE_JOIN)
			result = bms_join(result, get_relids_for_join(query, rtindex));
		else
			result = bms_add_member(result, rtindex);
	}
	return result;
}
