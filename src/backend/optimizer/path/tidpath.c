/*-------------------------------------------------------------------------
 *
 * tidpath.c
 * 	  用于确定哪些 TID 条件可用于扫描给定关系，并据此创建 TidPath 和
 * 	  TidRangePath 的例程。
 *
 * 对于 TidPath，我们查找形如 "CTID = pseudoconstant" 的 WHERE 条件，它们可以
 * 直接通过 heap_fetch() 获取元组来实现。我们还可以处理 OR 组合的条件，例如
 * (CTID = const1) OR (CTID = const2)，以及形如 CTID = ANY(pseudoconstant_array)
 * 的 ScalarArrayOpExpr 条件。特别是这允许
 * 		WHERE ctid IN (tid1, tid2, ...)
 *
 * 与索引扫描一样，我们对 "pseudoconstant" 的定义相当宽松：我们允许任何不涉及
 * 易变函数或当前所考虑关系的 Var 的表达式。属于查询中其他关系的 Var 是允许的，
 * 从而产生参数化 TID 扫描。
 *
 * 我们还支持 "WHERE CURRENT OF cursor" 条件（CurrentOfExpr），它等价于
 * "CTID = 运行时确定的 TID"。理论上这些条件可以翻译为将 CTID 与函数结果进行
 * 简单比较，但实践中一路保留这种特殊节点表示直至执行阶段效果更好。
 *
 * 此外，还可以为形如 "CTID relop pseudoconstant"（其中 relop 是 >、>=、<、<=
 * 之一）以及由此类条件构成的 AND 子句创建 TidRangePath。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/path/tidpath.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/sysattr.h"
#include "catalog/pg_operator.h"
#include "catalog/pg_type.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/restrictinfo.h"


/*
 * 该 Var 是否表示指定基关系的 CTID 列？
 */
static inline bool
IsCTIDVar(Var *var, RelOptInfo *rel)
{
	/* 检查 vartype 纯粹是为了保险 */
	if (var->varattno == SelfItemPointerAttributeNumber &&
		var->vartype == TIDOID &&
		var->varno == rel->relid &&
		var->varnullingrels == NULL &&
		var->varlevelsup == 0)
		return true;
	return false;
}

/*
 * 检查 RestrictInfo 是否形如
 * 		CTID OP pseudoconstant
 * 或
 * 		pseudoconstant OP CTID
 * 其中 OP 是二元操作，CTID Var 属于关系 "rel"，且子句另一侧没有任何内容属于
 * "rel"。
 */
static bool
IsBinaryTidClause(RestrictInfo *rinfo, RelOptInfo *rel)
{
	OpExpr	   *node;
	Node	   *arg1,
			   *arg2,
			   *other;
	Relids		other_relids;

	/* 必须是 OpExpr */
	if (!is_opclause(rinfo->clause))
		return false;
	node = (OpExpr *) rinfo->clause;

	/* OpExpr 必须有两个参数 */
	if (list_length(node->args) != 2)
		return false;
	arg1 = linitial(node->args);
	arg2 = lsecond(node->args);

	/* 在任一参数中查找 CTID */
	other = NULL;
	other_relids = NULL;
	if (arg1 && IsA(arg1, Var) &&
		IsCTIDVar((Var *) arg1, rel))
	{
		other = arg2;
		other_relids = rinfo->right_relids;
	}
	if (!other && arg2 && IsA(arg2, Var) &&
		IsCTIDVar((Var *) arg2, rel))
	{
		other = arg1;
		other_relids = rinfo->left_relids;
	}
	if (!other)
		return false;

	/* 另一个参数必须是伪常量 */
	if (bms_is_member(rel->relid, other_relids) ||
		contain_volatile_functions(other))
		return false;

	return true;				/* success */
}

/*
 * 检查 RestrictInfo 是否形如
 * 		CTID = pseudoconstant
 * 或
 * 		pseudoconstant = CTID
 * 其中 CTID Var 属于关系 "rel"，且子句另一侧没有任何内容属于 "rel"。
 */
static bool
IsTidEqualClause(RestrictInfo *rinfo, RelOptInfo *rel)
{
	if (!IsBinaryTidClause(rinfo, rel))
		return false;

	if (((OpExpr *) rinfo->clause)->opno == TIDEqualOperator)
		return true;

	return false;
}

/*
 * 检查 RestrictInfo 是否形如
 * 		CTID OP pseudoconstant
 * 或
 * 		pseudoconstant OP CTID
 * 其中 OP 是范围操作符（如 <、<=、> 或 >=），CTID Var 属于关系 "rel"，且子句
 * 另一侧没有任何内容属于 "rel"。
 */
static bool
IsTidRangeClause(RestrictInfo *rinfo, RelOptInfo *rel)
{
	Oid			opno;

	if (!IsBinaryTidClause(rinfo, rel))
		return false;
	opno = ((OpExpr *) rinfo->clause)->opno;

	if (opno == TIDLessOperator || opno == TIDLessEqOperator ||
		opno == TIDGreaterOperator || opno == TIDGreaterEqOperator)
		return true;

	return false;
}

/*
 * 检查 RestrictInfo 是否形如
 * 		CTID = ANY (pseudoconstant_array)
 * 其中 CTID Var 属于关系 "rel"，且子句另一侧没有任何内容属于 "rel"。
 */
static bool
IsTidEqualAnyClause(PlannerInfo *root, RestrictInfo *rinfo, RelOptInfo *rel)
{
	ScalarArrayOpExpr *node;
	Node	   *arg1,
			   *arg2;

	/* 必须是 ScalarArrayOpExpr */
	if (!(rinfo->clause && IsA(rinfo->clause, ScalarArrayOpExpr)))
		return false;
	node = (ScalarArrayOpExpr *) rinfo->clause;

	/* 操作符必须是 tideq */
	if (node->opno != TIDEqualOperator)
		return false;
	if (!node->useOr)
		return false;
	Assert(list_length(node->args) == 2);
	arg1 = linitial(node->args);
	arg2 = lsecond(node->args);

	/* CTID 必须是第一个参数 */
	if (arg1 && IsA(arg1, Var) &&
		IsCTIDVar((Var *) arg1, rel))
	{
		/* 另一个参数必须是伪常量 */
		if (bms_is_member(rel->relid, pull_varnos(root, arg2)) ||
			contain_volatile_functions(arg2))
			return false;

		return true;			/* success */
	}

	return false;
}

/*
 * 检查 RestrictInfo 是否为引用 "rel" 的 CurrentOfExpr。
 */
static bool
IsCurrentOfClause(RestrictInfo *rinfo, RelOptInfo *rel)
{
	CurrentOfExpr *node;

	/* 必须是 CurrentOfExpr */
	if (!(rinfo->clause && IsA(rinfo->clause, CurrentOfExpr)))
		return false;
	node = (CurrentOfExpr *) rinfo->clause;

	/* 如果它引用此关系，就可以使用 */
	if (node->cvarno == rel->relid)
		return true;

	return false;
}

/*
 * 该 RestrictInfo 是否可用作指定关系的 CTID 过滤条件？
 *
 * 此函数仅考虑基本情况；AND/OR 组合在下文处理。
 */
static bool
RestrictInfoIsTidQual(PlannerInfo *root, RestrictInfo *rinfo, RelOptInfo *rel)
{
	/*
	 * 我们可以忽略伪常量子句（它们不能包含 Var，因此无论如何都无法匹配）。
	 */
	if (rinfo->pseudoconstant)
		return false;

	/*
	 * 如果子句必须等到某个较低安全级别的约束子句之后才能执行，则拒绝它。
	 */
	if (!restriction_is_securely_promotable(rinfo, rel))
		return false;

	/*
	 * 检查所有基本情况。
	 */
	if (IsTidEqualClause(rinfo, rel) ||
		IsTidEqualAnyClause(root, rinfo, rel) ||
		IsCurrentOfClause(rinfo, rel))
		return true;

	return false;
}

/*
 * 从隐式 AND 的 RestrictInfo 列表中提取一组 CTID 条件
 *
 * 返回指定关系的 CTID 过滤条件 RestrictInfo 列表（列表内为隐式 OR 语义）；如果
 * 没有可用的等值条件，则返回 NIL。
 *
 * 此函数主要负责处理 AND/OR 递归。不过，我们确实需要强制执行一条特殊规则：如果
 * 存在 CurrentOfExpr 过滤条件，我们 *必须* 返回它且仅返回它，否则执行器可能会
 * 失败。通常由于语法限制 CurrentOfExpr 本来就是单独存在的，但 RLS 过滤条件可能
 * 与它进行 AND 组合。甚至 RLS 过滤条件本身也可能是 CTID 过滤条件（尽管相当没用）。
 * 因此我们必须扫描整个 rlist 以查看是否存在 CurrentOfExpr。既然必须这样做，在存在
 * 多个选择的不太可能的情况下，我们也应用一些非常简单的偏好规则来选择其他可能项。
 */
static List *
TidQualFromRestrictInfoList(PlannerInfo *root, List *rlist, RelOptInfo *rel,
							bool *isCurrentOf)
{
	RestrictInfo *tidclause = NULL; /* 迄今为止最好的简单 CTID 过滤条件 */
	List	   *orlist = NIL;	/* 迄今为止最好的 OR 组合 CTID 过滤条件 */
	ListCell   *l;

	*isCurrentOf = false;

	foreach(l, rlist)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);

		if (restriction_is_or_clause(rinfo))
		{
			List	   *rlst = NIL;
			ListCell   *j;

			/*
			 * 我们必须能够从 OR 的每个子句中都提取出 CTID 条件，否则就无法使用它。
			 */
			foreach(j, ((BoolExpr *) rinfo->orclause)->args)
			{
				Node	   *orarg = (Node *) lfirst(j);
				List	   *sublist;

				/* OR 参数应当是 AND 或子 RestrictInfo */
				if (is_andclause(orarg))
				{
					List	   *andargs = ((BoolExpr *) orarg)->args;
					bool		sublistIsCurrentOf;

					/* 递归以防存在子 OR */
					sublist = TidQualFromRestrictInfoList(root, andargs, rel,
														  &sublistIsCurrentOf);
					if (sublistIsCurrentOf)
						elog(ERROR, "IS CURRENT OF within OR clause");
				}
				else
				{
					RestrictInfo *ri = castNode(RestrictInfo, orarg);

					Assert(!restriction_is_or_clause(ri));
					if (RestrictInfoIsTidQual(root, ri, rel))
						sublist = list_make1(ri);
					else
						sublist = NIL;
				}

				/*
				 * 如果此分支中未找到任何内容，我们就无法处理这个 OR 子句。
				 */
				if (sublist == NIL)
				{
					rlst = NIL; /* 丢弃已收集的任何内容 */
					break;		/* 跳出遍历 OR 参数的循环 */
				}

				/*
				 * 好的，继续构造隐式 OR 的结果列表。
				 */
				rlst = list_concat(rlst, sublist);
			}

			if (rlst)
			{
				/*
				 * 如果这是第一个 OR 列表，或者它比前一个更短，则接受它。
				 */
				if (orlist == NIL || list_length(rlst) < list_length(orlist))
					orlist = rlst;
			}
		}
		else
		{
			/* 不是 OR 子句，因此处理基本情况 */
			if (RestrictInfoIsTidQual(root, rinfo, rel))
			{
				/* 如果是 CurrentOfExpr，可以立即停止 */
				if (IsCurrentOfClause(rinfo, rel))
				{
					*isCurrentOf = true;
					return list_make1(rinfo);
				}

				/*
				 * 否则，记住第一个非 OR 的 CTID 过滤条件。如果存在多个，我们可以尝试应用某种
				 * 优先级顺序，但这种用法似乎非常不可能，所以就不费事了。
				 */
				if (tidclause == NULL)
					tidclause = rinfo;
			}
		}
	}

	/*
	 * 相对于 OR 列表，优先选择任何单一 CTID 过滤条件。同样，似乎不太值得做更复杂的
	 * 考虑。
	 */
	if (tidclause)
		return list_make1(tidclause);
	return orlist;
}

/*
 * 从隐式 AND 的 RestrictInfo 列表中提取一组 CTID 范围条件
 *
 * 返回指定关系的 CTID 范围过滤条件 RestrictInfo 列表（列表内为隐式 AND 语义）；
 * 如果没有可用的范围条件，或该关系的表 AM 不支持 TID 范围扫描，则返回 NIL。
 */
static List *
TidRangeQualFromRestrictInfoList(List *rlist, RelOptInfo *rel)
{
	List	   *rlst = NIL;
	ListCell   *l;

	if ((rel->amflags & AMFLAG_HAS_TID_RANGE) == 0)
		return NIL;

	foreach(l, rlist)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);

		if (IsTidRangeClause(rinfo, rel))
			rlst = lappend(rlst, rinfo);
	}

	return rlst;
}

/*
 * 给定涉及当前关系的连接子句列表，为每个合适的 TidEqual 子句创建一条参数化
 * TidPath。
 *
 * 原则上我们可以合并引用相同外层关系的子句，但这种情况似乎不会经常出现，不值得
 * 费心处理。
 */
static void
BuildParameterizedTidPaths(PlannerInfo *root, RelOptInfo *rel, List *clauses)
{
	ListCell   *l;

	foreach(l, clauses)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);
		List	   *tidquals;
		Relids		required_outer;

		/*
		 * 验证每个子句是否确实可用；即使在检查由 EquivalenceClass 生成的子句时也必须做
		 * 此检查，因为它们可能不满足另一侧不含当前关系 Var 的限制，或者有人可能构建了
		 * 接受 "tid" 类型但包含其他操作符的操作符类。
		 *
		 * 我们目前仅考虑 TidEqual 连接子句。原则上我们可能在关系的 joininfo 列表中找到
		 * 合适的 ScalarArrayOpExpr，但似乎不值得花费周期去检查。而且这里肯定不会出现
		 * CurrentOfExpr。因此，我们不使用 RestrictInfoIsTidQual；不过其他方面此逻辑必须
		 * 与该函数保持一致。
		 */
		if (rinfo->pseudoconstant ||
			!restriction_is_securely_promotable(rinfo, rel) ||
			!IsTidEqualClause(rinfo, rel))
			continue;

		/*
		 * 检查子句是否可以移动到此关系；在考虑 EC 派生的子句时这可能是冗余的，但对于
		 * "loose" 连接子句我们必须检查它。
		 */
		if (!join_clause_is_movable_to(rinfo, rel))
			continue;

		/* 好的，为此路径构建子句列表 */
		tidquals = list_make1(rinfo);

		/* 计算此路径所需的外部关系 */
		required_outer = bms_union(rinfo->required_relids, rel->lateral_relids);
		required_outer = bms_del_member(required_outer, rel->relid);

		add_path(rel, (Path *) create_tidscan_path(root, rel, tidquals,
												   required_outer));
	}
}

/*
 * 测试 EquivalenceClass 成员是否匹配当前关系的 CTID Var。
 *
 * 这是供 generate_implied_equalities_for_column 使用的回调。
 */
static bool
ec_member_matches_ctid(PlannerInfo *root, RelOptInfo *rel,
					   EquivalenceClass *ec, EquivalenceMember *em,
					   void *arg)
{
	if (em->em_expr && IsA(em->em_expr, Var) &&
		IsCTIDVar((Var *) em->em_expr, rel))
		return true;
	return false;
}

/*
 * create_tidscan_paths
 * 	  创建对应于给定关系直接 TID 扫描的路径，并通过 add_path 或 add_partial_path
 * 	  将它们添加到相应的路径列表中。
 */
bool
create_tidscan_paths(PlannerInfo *root, RelOptInfo *rel)
{
	List	   *tidquals;
	List	   *tidrangequals;
	bool		isCurrentOf;
	bool		enabled = (rel->pgs_mask & PGS_TIDSCAN) != 0;

	/*
	 * 如果关系的 baserestrict 列表中存在任何合适的过滤条件，则使用它们生成一条普通
	 * （非参数化）TidPath。
	 *
	 * 当禁用 TID 扫描时我们跳过此步骤，但过滤条件为 CurrentOfExpr 时除外。在这种
	 * 情况下，TID 扫描是唯一正确的路径。
	 */
	tidquals = TidQualFromRestrictInfoList(root, rel->baserestrictinfo, rel,
										   &isCurrentOf);

	if (tidquals != NIL && (enabled || isCurrentOf))
	{
		/*
		 * 此路径不使用连接子句，但由于其目标列表中的 LATERAL 引用，它仍可能需要参数化。
		 */
		Relids		required_outer = rel->lateral_relids;

		add_path(rel, (Path *) create_tidscan_path(root, rel, tidquals,
												   required_outer));

		/*
		 * 当过滤条件为 CurrentOfExpr 时，我们刚刚添加的路径是执行器能够处理的唯一路径，
		 * 因此我们应在添加任何其他路径之前返回。返回 true 可让调用者知道也不要添加任何
		 * 其他路径。
		 */
		if (isCurrentOf)
			return true;
	}

	/* 如果禁用 TID 扫描，跳过其余部分。 */
	if (!enabled)
		return false;

	/*
	 * 如果 baserestrict 列表中有范围过滤条件，则生成一条 TidRangePath。
	 */
	tidrangequals = TidRangeQualFromRestrictInfoList(rel->baserestrictinfo,
													 rel);

	if (tidrangequals != NIL)
	{
		/*
		 * 此路径不使用连接子句，但由于其目标列表中的 LATERAL 引用，它仍可能需要参数化。
		 */
		Relids		required_outer = rel->lateral_relids;

		add_path(rel, (Path *) create_tidrangescan_path(root, rel,
														tidrangequals,
														required_outer,
														0));

		/* 如果合适，考虑并行 TID 范围扫描。 */
		if (rel->consider_parallel && required_outer == NULL)
		{
			int			parallel_workers;

			parallel_workers = compute_parallel_worker(rel, rel->pages, -1,
													   max_parallel_workers_per_gather);

			if (parallel_workers > 0)
				add_partial_path(rel, (Path *) create_tidrangescan_path(root,
																		rel,
																		tidrangequals,
																		required_outer,
																		parallel_workers));
		}
	}

	/*
	 * 尝试使用从 EquivalenceClass 提取的等值子句生成参数化 TidPath。（这很重要，
	 * 因为简单的 "t1.ctid = t2.ctid" 子句会转化为 EC。）
	 */
	if (rel->has_eclass_joins)
	{
		List	   *clauses;

		/* 生成子句，跳过任何连接到 lateral_referencers 的子句 */
		clauses = generate_implied_equalities_for_column(root,
														 rel,
														 ec_member_matches_ctid,
														 NULL,
														 rel->lateral_referencers);

		/* 为每个可用的连接子句生成一条路径 */
		BuildParameterizedTidPaths(root, rel, clauses);
	}

	/*
	 * 同时考虑使用 "loose" 连接过滤条件的参数化 TidPath。例如，如果形如
	 * "t1.ctid = t2.ctid" 的过滤条件是外连接过滤条件，它们就会变成这种形式。
	 */
	BuildParameterizedTidPaths(root, rel, rel->joininfo);

	return false;
}
