/*-------------------------------------------------------------------------
 *
 * placeholder.c
 * 	  PlaceHolderVar 与 PlaceHolderInfo 操作例程
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/placeholder.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "nodes/nodeFuncs.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/placeholder.h"
#include "optimizer/planmain.h"
#include "utils/lsyscache.h"


typedef struct contain_placeholder_references_context
{
	int			relid;
	int			sublevels_up;
} contain_placeholder_references_context;

/* 局部函数 */
static void find_placeholders_recurse(PlannerInfo *root, Node *jtnode);
static void find_placeholders_in_expr(PlannerInfo *root, Node *expr);
static bool contain_placeholder_references_walker(Node *node,
												  contain_placeholder_references_context *context);
static bool contain_noop_phv_walker(Node *node, void *context);
static Node *strip_noop_phvs_mutator(Node *node, void *context);


/*
 * make_placeholder_expr
 * 		为给定表达式创建一个 PlaceHolderVar。
 *
 * phrels 是要归属给该表达式的语法位置（表示为 relid 集合）。
 *
 * 调用者负责按需调整 phlevelsup 和 phnullingrels。由于此处不知道该 PHV
 * 将与哪个查询层级关联，此函数只触及 root->glob 这一点很重要；修改
 * PlannerInfo 的其他部分很可能会出错。
 */
PlaceHolderVar *
make_placeholder_expr(PlannerInfo *root, Expr *expr, Relids phrels)
{
	PlaceHolderVar *phv = makeNode(PlaceHolderVar);

	phv->phexpr = expr;
	phv->phrels = phrels;
	phv->phnullingrels = NULL;	/* 调用者稍后可能会更改此值 */
	phv->phid = ++(root->glob->lastPHId);
	phv->phlevelsup = 0;		/* 调用者稍后可能会更改此值 */

	return phv;
}

/*
 * find_placeholder_info
 * 		获取给定 PHV 对应的 PlaceHolderInfo
 *
 * 如果 PlaceHolderInfo 尚不存在，且我们尚未冻结查询的 PlaceHolderInfo
 * 集合，则创建它；否则抛出错误。
 *
 * 之所以将其与 make_placeholder_expr 分开，是因为子查询上拉必须为那些
 * 可能根本不会在上层查询中使用、或在常量表达式简化后可能不再保留的表达式
 * 创建 PlaceHolderVar。我们只为传递给 query_planner() 的简化查询中仍然
 * 存在的 PHV 构建 PlaceHolderInfo。
 *
 * 注意：此函数只能在 query_planner() 开始之后调用。
 */
PlaceHolderInfo *
find_placeholder_info(PlannerInfo *root, PlaceHolderVar *phv)
{
	PlaceHolderInfo *phinfo;
	Relids		rels_used;

	/* 如果这一点不成立，我们就需要能够查找父列表 */
	Assert(phv->phlevelsup == 0);

	/* 使用 placeholder_array 快速查找现有 PlaceHolderInfo */
	if (phv->phid < root->placeholder_array_size)
		phinfo = root->placeholder_array[phv->phid];
	else
		phinfo = NULL;
	if (phinfo != NULL)
	{
		Assert(phinfo->phid == phv->phid);
		return phinfo;
	}

	/* 未找到，因此创建它 */
	if (root->placeholdersFrozen)
		elog(ERROR, "too late to create a new PlaceHolderInfo");

	phinfo = makeNode(PlaceHolderInfo);

	phinfo->phid = phv->phid;
	phinfo->ph_var = copyObject(phv);

	/*
	 * 按惯例，phinfo->ph_var->phnullingrels 始终为空，因为 PlaceHolderInfo
	 * 表示 PlaceHolderVar 的初始计算状态。出现在查询树中的 PlaceHolderVar
	 * 可能具有不同的 phnullingrels 值，反映应用在计算层级之上的外连接。
	 */
	phinfo->ph_var->phnullingrels = NULL;

	/*
	 * 位于 PHV 语法作用域之外的任何被引用关系都是横向（LATERAL）引用，它们应
	 * 包含在 ph_lateral 中而不包含在 ph_eval_at 中。如果没有任何被引用关系位于
	 * 语法作用域内，则强制在语法位置求值。
	 */
	rels_used = pull_varnos(root, (Node *) phv->phexpr);
	phinfo->ph_lateral = bms_difference(rels_used, phv->phrels);
	phinfo->ph_eval_at = bms_int_members(rels_used, phv->phrels);
	/* 如果没有包含任何 Var，则强制在语法位置求值 */
	if (bms_is_empty(phinfo->ph_eval_at))
	{
		phinfo->ph_eval_at = bms_copy(phv->phrels);
		Assert(!bms_is_empty(phinfo->ph_eval_at));
	}
	phinfo->ph_needed = NULL;	/* 初始时未使用 */
	/* 目前仅使用数据类型信息估算宽度 */
	phinfo->ph_width = get_typavgwidth(exprType((Node *) phv->phexpr),
									   exprTypmod((Node *) phv->phexpr));

	/*
	 * 同时添加到 placeholder_list 和 placeholder_array。注意：由于我们在两个数据
	 * 结构中存储指向 PlaceHolderInfo 的指针，将整个 placeholder_list 结构传入
	 * expression_tree_mutator 之类的函数是不安全的 --- 或者至少事后必须重建
	 * placeholder_array。
	 */
	root->placeholder_list = lappend(root->placeholder_list, phinfo);

	if (phinfo->phid >= root->placeholder_array_size)
	{
		/* 必须分配或扩大 placeholder_array */
		int			new_size;

		new_size = root->placeholder_array_size ? root->placeholder_array_size * 2 : 8;
		while (phinfo->phid >= new_size)
			new_size *= 2;
		if (root->placeholder_array)
			root->placeholder_array =
				repalloc0_array(root->placeholder_array, PlaceHolderInfo *, root->placeholder_array_size, new_size);
		else
			root->placeholder_array =
				palloc0_array(PlaceHolderInfo *, new_size);
		root->placeholder_array_size = new_size;
	}
	root->placeholder_array[phinfo->phid] = phinfo;

	/*
	 * PHV 包含的表达式可能包含其他较低层级的 PHV。现在我们知道也需要将它们放入
	 * PlaceHolderInfo 列表中，因此不妨立即处理。
	 */
	find_placeholders_in_expr(root, (Node *) phinfo->ph_var->phexpr);

	return phinfo;
}

/*
 * find_placeholders_in_jointree
 * 		在连接树中搜索 PlaceHolderVar，并构建 PlaceHolderInfo
 *
 * 我们不需要查看目标列表，因为 build_base_rel_tlists() 已经为目标列表中的
 * 任何 PHV 创建了表项。
 */
void
find_placeholders_in_jointree(PlannerInfo *root)
{
	/* 这必须在冻结 PHI 集合之前完成 */
	Assert(!root->placeholdersFrozen);

	/* 如果查询不包含 PlaceHolderVar，我们什么也不用做 */
	if (root->glob->lastPHId != 0)
	{
		/* 从连接树顶部开始递归 */
		Assert(root->parse->jointree != NULL &&
			   IsA(root->parse->jointree, FromExpr));
		find_placeholders_recurse(root, (Node *) root->parse->jointree);
	}
}

/*
 * find_placeholders_recurse
 * 	  find_placeholders_in_jointree 的一层递归。
 *
 * jtnode 是当前要检查的连接树节点。
 */
static void
find_placeholders_recurse(PlannerInfo *root, Node *jtnode)
{
	if (jtnode == NULL)
		return;
	if (IsA(jtnode, RangeTblRef))
	{
		/* 此处没有要处理的过滤条件 */
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		/*
		 * 首先，递归处理子连接。
		 */
		foreach(l, f->fromlist)
		{
			find_placeholders_recurse(root, lfirst(l));
		}

		/*
		 * 现在处理顶层过滤条件。
		 */
		find_placeholders_in_expr(root, f->quals);
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		/*
		 * 首先，递归处理子连接。
		 */
		find_placeholders_recurse(root, j->larg);
		find_placeholders_recurse(root, j->rarg);

		/* 处理过滤子句 */
		find_placeholders_in_expr(root, j->quals);
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
}

/*
 * find_placeholders_in_expr
 * 		查找给定表达式中的所有 PlaceHolderVar，并为它们创建 PlaceHolderInfo
 * 		表项。
 */
static void
find_placeholders_in_expr(PlannerInfo *root, Node *expr)
{
	List	   *vars;
	ListCell   *vl;

	/*
	 * pull_var_clause 做的比我们这里需要的多，但它能胜任且使用方便。
	 */
	vars = pull_var_clause(expr,
						   PVC_RECURSE_AGGREGATES |
						   PVC_RECURSE_WINDOWFUNCS |
						   PVC_INCLUDE_PLACEHOLDERS);
	foreach(vl, vars)
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) lfirst(vl);

		/* 忽略所有普通 Var */
		if (!IsA(phv, PlaceHolderVar))
			continue;

		/* 如果尚不存在，则创建 PlaceHolderInfo 表项 */
		(void) find_placeholder_info(root, phv);
	}
	list_free(vars);
}

/*
 * fix_placeholder_input_needed_levels
 * 		调整占位符输入所需的层级（"needed at" levels）
 *
 * 在确定所有占位符的 eval_at 层级后调用此函数。我们需要确保求值每个占位符
 * 所需的所有 Var 和占位符，在执行求值的扫描层或连接层都是可用的。（可能
 * 看起来扫描层求值没什么意思，但并非如此：占位符表达式内的 LATERAL 引用
 * 需要使被引用的 Var 或占位符在执行求值的扫描中被标记为需要。）注意，此循环
 * 可能会对其他 PlaceHolderInfo 的 ph_needed 集合产生副作用；这没有关系，
 * 因为我们不在此处检查 ph_needed，因此无需担心顺序问题。
 */
void
fix_placeholder_input_needed_levels(PlannerInfo *root)
{
	ListCell   *lc;

	foreach(lc, root->placeholder_list)
	{
		PlaceHolderInfo *phinfo = (PlaceHolderInfo *) lfirst(lc);
		List	   *vars = pull_var_clause((Node *) phinfo->ph_var->phexpr,
										   PVC_RECURSE_AGGREGATES |
										   PVC_RECURSE_WINDOWFUNCS |
										   PVC_INCLUDE_PLACEHOLDERS);

		add_vars_to_targetlist(root, vars, phinfo->ph_eval_at);
		list_free(vars);
	}
}

/*
 * add_placeholders_to_base_rels
 * 		将所有必需的 PlaceHolderVar 添加到基关系的目标列表中。
 *
 * 如果任何占位符可以在某个基关系处计算且在其上方需要，则将其添加到该关系的
 * 目标列表中。这看起来似乎可以与 fix_placeholder_input_needed_levels 合并，
 * 但必须分开，因为其间会发生连接移除，它可能会修改 ph_eval_at 集合。
 * add_placeholders_to_joinrel 中基本有相同的逻辑，但在形成 joinrel 之前
 * 我们无法执行那部分。
 */
void
add_placeholders_to_base_rels(PlannerInfo *root)
{
	ListCell   *lc;

	foreach(lc, root->placeholder_list)
	{
		PlaceHolderInfo *phinfo = (PlaceHolderInfo *) lfirst(lc);
		Relids		eval_at = phinfo->ph_eval_at;
		int			varno;

		if (bms_get_singleton_member(eval_at, &varno) &&
			bms_nonempty_difference(phinfo->ph_needed, eval_at))
		{
			RelOptInfo *rel = find_base_rel(root, varno);

			/*
			 * 与 add_vars_to_targetlist() 中一样，在扫描层计算的值尚未被任何外连接置空，
			 * 因此其 phnullingrels 应为空。
			 */
			Assert(phinfo->ph_var->phnullingrels == NULL);

			/* 此处拷贝 PHV 也许不必要，但为安全起见还是拷贝 */
			rel->reltarget->exprs = lappend(rel->reltarget->exprs,
											copyObject(phinfo->ph_var));
			/* reltarget 的代价与宽度字段将在稍后更新 */
		}
	}
}

/*
 * add_placeholders_to_joinrel
 * 		将任何新近可计算的 PlaceHolderVar 添加到连接关系的目标列表中；
 * 		如果可计算的 PHV 包含横向引用，则将这些引用添加到该 joinrel 的
 * 		direct_lateral_relids 中。
 *
 * 如果满足 (a) 该 PHV 可以在此连接层或下方计算，并且 (b) 在此层之上仍需要
 * 该 PHV，那么连接关系就应当输出该 PlaceHolderVar。我们的调用者
 * build_join_rel() 已经添加了在任一连接输入关系中计算的 PHV，因此我们只需
 * 将新近可计算的 PHV 添加到目标列表中。不过，对于可在此连接或下方计算的
 * 每一个 PHV，都必须更新 direct_lateral_relids，如下所述。
 */
void
add_placeholders_to_joinrel(PlannerInfo *root, RelOptInfo *joinrel,
							RelOptInfo *outer_rel, RelOptInfo *inner_rel,
							SpecialJoinInfo *sjinfo)
{
	Relids		relids = joinrel->relids;
	int64		tuple_width = joinrel->reltarget->width;
	ListCell   *lc;

	foreach(lc, root->placeholder_list)
	{
		PlaceHolderInfo *phinfo = (PlaceHolderInfo *) lfirst(lc);

		/* 在此处可计算吗？ */
		if (bms_is_subset(phinfo->ph_eval_at, relids))
		{
			/* 在此 joinrel 之上仍需要吗？ */
			if (bms_nonempty_difference(phinfo->ph_needed, relids))
			{
				/*
				 * 是的，但仅当它在任一输入中都未计算时才添加到 tlist；否则它应该已经在那里了。
				 * 此外，如果该 PHV 可在此处计算但不能在任一输入中计算，我们会把求值其包含
				 * 表达式的代价计入。这有点不准确，因为我们是基于为该 joinrel 考虑的第一对
				 * 可能输入关系做出的决定。对于其他输入对，也许可以在某个输入中计算该 PHV，
				 * 那样我们就会对某些连接路径重复计算 PHV 的代价。目前暂且接受这一点；但稍后
				 * 我们或许可以通过为每对输入重新计算 reltarget 代价来改进它。
				 */
				if (!bms_is_subset(phinfo->ph_eval_at, outer_rel->relids) &&
					!bms_is_subset(phinfo->ph_eval_at, inner_rel->relids))
				{
					/* 此处拷贝也许不必要，但为安全起见还是拷贝 */
					PlaceHolderVar *phv = copyObject(phinfo->ph_var);
					QualCost	cost;

					/*
					 * 开始时它不会被任何连接置空。其上方的连接稍后可能会向其 phnullingrels
					 * 添加内容，方式与 Var 大致相同。
					 */
					Assert(phv->phnullingrels == NULL);

					joinrel->reltarget->exprs = lappend(joinrel->reltarget->exprs,
														phv);
					cost_qual_eval_node(&cost, (Node *) phv->phexpr, root);
					joinrel->reltarget->cost.startup += cost.startup;
					joinrel->reltarget->cost.per_tuple += cost.per_tuple;
					tuple_width += phinfo->ph_width;
				}
			}

			/*
			 * 同时调整 joinrel 的 direct_lateral_relids 以包含 PHV 的源关系。即使我们
			 * 实际上并不打算输出该 PHV，也必须这样做，否则 join_is_legal() 将拒绝
			 * 有效的连接顺序。（原则上我们也许可以改为移除 joinrel 的 lateral_relids
			 * 依赖；但那样很难做对，而且不打算输出 PHV 的情形过于罕见，不值得费这个功夫。）
			 *
			 * 原则上我们应该只在连接尚未包含 PHV 的源关系时才这样做。但我们的调用者
			 * build_join_rel() 会通过从 direct_lateral_relids 中移除连接自身的 relid
			 * 来清理现场，因此这里无需考虑这一点。
			 */
			joinrel->direct_lateral_relids =
				bms_add_members(joinrel->direct_lateral_relids,
								phinfo->ph_lateral);
		}
	}

	joinrel->reltarget->width = clamp_width_est(tuple_width);
}

/*
 * contain_placeholder_references_to
 * 		检测给定子句中的任何 PlaceHolderVar 是否包含对给定 relid（通常是
 * 		OJ relid）的引用。
 *
 * "包含"是指 PHV 所含表达式内部使用了该 relid，因此更改该关系的可空性状态
 * 可能会改变 PHV 的计算结果。
 *
 * 此处用于处理上层 PHV 的代码很可能已是死代码，但为防万一仍保留它。
 */
bool
contain_placeholder_references_to(PlannerInfo *root, Node *clause,
								  int relid)
{
	contain_placeholder_references_context context;

	/* 在根本没有任何 PHV 的常见情形下，我们可以快速作答 */
	if (root->glob->lastPHId == 0)
		return false;
	/* 否则运行递归搜索 */
	context.relid = relid;
	context.sublevels_up = 0;
	return contain_placeholder_references_walker(clause, &context);
}

static bool
contain_placeholder_references_walker(Node *node,
									  contain_placeholder_references_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		/* 对于其他查询层级的 PHV，我们只需透传查找 */
		if (phv->phlevelsup == context->sublevels_up)
		{
			/* 如果 phrels 匹配，就找到了我们要找的东西 */
			if (bms_is_member(context->relid, phv->phrels))
				return true;

			/*
			 * 我们不应检查 phnullingrels：我们要寻找的是所含表达式内的引用，而不是之后
			 * 可能将结果置空的外连接。此外，我们也不需要递归进入所含表达式，因为 phrels
			 * 应当已充分概括了其中内容。因此此处已完成。
			 */
			return false;
		}
	}
	else if (IsA(node, Query))
	{
		/* 递归进入 RTE 子查询或尚未规划的子链接子查询 */
		bool		result;

		context->sublevels_up++;
		result = query_tree_walker((Query *) node,
								   contain_placeholder_references_walker,
								   context,
								   0);
		context->sublevels_up--;
		return result;
	}
	return expression_tree_walker(node, contain_placeholder_references_walker,
								  context);
}

/*
 * 计算可能使某个占位符置空的外连接 relid 集合。
 *
 * 这类似于 Var 对应的 RelOptInfo.nulling_relids，但我们按需即时计算，
 * 而非将其保存在某处。目前该值在每个查询中最多需要一次，因此没有太大价值
 * 采取其他做法。如果它将来得到更广泛的使用，也许我们应该将结果缓存在
 * PlaceHolderInfo 中。
 */
Relids
get_placeholder_nulling_relids(PlannerInfo *root, PlaceHolderInfo *phinfo)
{
	Relids		result = NULL;
	int			relid = -1;

	/*
	 * 对 ph_eval_at 中包含的每个基关系，求所有潜在置空外连接的并集。
	 */
	while ((relid = bms_next_member(phinfo->ph_eval_at, relid)) > 0)
	{
		RelOptInfo *rel = root->simple_rel_array[relid];

		/* 忽略 RTE_GROUP RTE */
		if (relid == root->group_rtindex)
			continue;

		if (rel == NULL)		/* 必须是外连接 */
		{
			Assert(bms_is_member(relid, root->outer_join_rels));
			continue;
		}
		result = bms_add_members(result, rel->nulling_relids);
	}

	/* 现在移除任何已包含在 ph_eval_at 中的外连接，即告完成。 */
	result = bms_del_members(result, phinfo->ph_eval_at);
	return result;
}

/*
 * strip_noop_phvs
 * 	  剥离给定表达式树中的空操作 PlaceHolderVar 节点。
 *
 * 未标记为可置空（即其 phnullingrels 为空）的 PlaceHolderVar 在关系扫描级
 * 表达式中出现时，实际上是一个空操作。此函数剥离此类 PlaceHolderVar，这在
 * 表达式于子查询上拉期间被包装进 PlaceHolderVar 后、需要将其匹配到索引键或
 * 分区键的情形下很有用。
 *
 * 重要提示：调用者必须确保该表达式是扫描级表达式，从而其中的非可置空
 * PlaceHolderVar 确实是空操作。
 *
 * 移除过程是递归进行的，因为 PlaceHolderVar 可以嵌套或与其他节点类型交错。
 * 我们必须剥离所有层次以暴露基础表达式。
 *
 * 作为一项性能优化，我们首先使用轻量级 walker 检查是否存在可剥离的
 * PlaceHolderVar。仅当找到候选时才调用开销较大的 mutator，从而在不存在
 * PlaceHolderVar 的常见情形下避免不必要的内存分配和树拷贝。
 */
Node *
strip_noop_phvs(Node *node)
{
	/* 如果不存在目标 PHV，则不修改/拷贝 */
	if (!contain_noop_phv_walker(node, NULL))
		return node;

	return strip_noop_phvs_mutator(node, NULL);
}

/*
 * contain_noop_phv_walker
 * 	  检测树中是否存在任何可剥离的 PlaceHolderVar 候选。
 *
 * 仅当 PlaceHolderVar 的 phnullingrels 为空时，我们才将其识别为可剥离。
 */
static bool
contain_noop_phv_walker(Node *node, void *context)
{
	if (node == NULL)
		return false;

	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		if (bms_is_empty(phv->phnullingrels))
			return true;
	}

	return expression_tree_walker(node, contain_noop_phv_walker,
								  context);
}

/*
 * strip_noop_phvs_mutator
 * 	  递归移除未标记为可置空的 PlaceHolderVar。
 *
 * 仅当 PlaceHolderVar 的 phnullingrels 为空时，我们才剥离它，并将其替换为
 * 所包含的表达式。
 */
static Node *
strip_noop_phvs_mutator(Node *node, void *context)
{
	if (node == NULL)
		return NULL;

	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		if (bms_is_empty(phv->phnullingrels))
		{
			/* 在其所含表达式上递归 */
			return strip_noop_phvs_mutator((Node *) phv->phexpr,
										   context);
		}

		/* 否则保留此 PHV，但检查其所含表达式 */
	}

	return expression_tree_mutator(node, strip_noop_phvs_mutator,
								   context);
}
