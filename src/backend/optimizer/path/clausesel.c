/*-------------------------------------------------------------------------
 *
 * clausesel.c
 * 	  用于计算子句选择率的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/path/clausesel.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "nodes/nodeFuncs.h"
#include "optimizer/clauses.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/plancat.h"
#include "statistics/statistics.h"
#include "utils/fmgroids.h"
#include "utils/lsyscache.h"
#include "utils/selfuncs.h"

/*
 * 用于在 clauselist_selectivity 中累积潜在范围查询
 * 子句对信息的数据结构。
 */
typedef struct RangeQueryClause
{
	struct RangeQueryClause *next;	/* 链表中的下一个节点 */
	Node	   *var;			/* 这些子句共同引用的变量 */
	bool		have_lobound;	/* 是否已找到下界子句？ */
	bool		have_hibound;	/* 是否已找到上界子句？ */
	Selectivity lobound;		/* 形如 var > something 的子句的选择率 */
	Selectivity hibound;		/* 形如 var < something 的子句的选择率 */
} RangeQueryClause;

static void addRangeClause(RangeQueryClause **rqlist, Node *clause,
						   bool varonleft, bool isLTsel, Selectivity s2);
static RelOptInfo *find_single_rel_for_clauses(PlannerInfo *root,
											   List *clauses);
static Selectivity clauselist_selectivity_or(PlannerInfo *root,
											 List *clauses,
											 int varRelid,
											 JoinType jointype,
											 SpecialJoinInfo *sjinfo,
											 bool use_extended_stats);

/****************************************************************************
 * 		用于计算选择率的例程
 ****************************************************************************/

/*
 * clauselist_selectivity -
 * 	  计算隐式 AND 连接的布尔表达式子句列表的选择率。
 * 	  该列表可为空，此时必须返回 1.0。列表元素可以是 RestrictInfo
 * 	  或裸表达式子句——推荐使用前者，因为它允许缓存结果。
 *
 * 附加参数的含义参见 clause_selectivity()。
 *
 * 基本思路是先尽可能对更多子句应用扩展统计信息，
 * 以捕获跨列依赖关系等。
 * 其余子句随后通过取各自选择率的乘积来估算，
 * 但这仅在各子句概率相互独立时才正确；而现实中，
 * 即使各子句仅引用同一列，它们往往也不独立。
 * 因此，我们希望在可行之处采取更智能的处理方式。
 *
 * 我们还会识别 "range queries"（范围查询），例如 "x > 34 AND x < 42"。
 * 如果约束操作符子句的操作符以 scalarltsel 或相关函数作为其约束选择率估算函数，
 * 则将其识别为潜在的范围查询分量。我们会配对引用同一变量的此类子句。
 * 无法配对的此类子句直接按常规方式乘入选择率乘积。
 * 但当找到一对子句时，我们知道其选择率表示上下界在该列值域中的相对位置，
 * 因此不再将选择率算作 hisel * losel，而是算作 hisel + losel - 1。
 * （直观上看，hisel 是低于上界的值域比例，losel 是高于下界的值域比例；
 * 因此 hisel 可直接解释为 0..1 的值，而我们需要先将 losel 转换为 1-losel 才能这样解释。
 * 那么可用范围就是 1-losel 到 hisel。不过，此计算会重复排除 NULL，
 * 因此实际上需要计算 hisel + losel + null_frac - 1。）
 *
 * 如果任一选择率恰好等于 DEFAULT_INEQ_SEL，我们放弃该公式，
 * 改用 DEFAULT_RANGE_INEQ_SEL。若该公式得出不可能的（负）结果，亦同。
 *
 * 一个附带好处是能够识别冗余不等式，
 * 例如 "x < 4 AND x < 5"；仅计入更严格的约束。
 *
 * 当然，这一切高度依赖不等式选择率函数的行为；
 * 也许将来我们可以推广这一方法。
 */
Selectivity
clauselist_selectivity(PlannerInfo *root,
					   List *clauses,
					   int varRelid,
					   JoinType jointype,
					   SpecialJoinInfo *sjinfo)
{
	return clauselist_selectivity_ext(root, clauses, varRelid,
									  jointype, sjinfo, true);
}

/*
 * clauselist_selectivity_ext -
 * 	  clauselist_selectivity() 的扩展版本。如果 "use_extended_stats"
 * 	  为 false，将忽略所有扩展统计信息，仅使用单列统计信息。
 */
Selectivity
clauselist_selectivity_ext(PlannerInfo *root,
						   List *clauses,
						   int varRelid,
						   JoinType jointype,
						   SpecialJoinInfo *sjinfo,
						   bool use_extended_stats)
{
	Selectivity s1 = 1.0;
	RelOptInfo *rel;
	Bitmapset  *estimatedclauses = NULL;
	RangeQueryClause *rqlist = NULL;
	ListCell   *l;
	int			listidx;

	/*
	 * 如果恰好只有一个子句，直接转入 clause_selectivity_ext()。
	 * 下方可能执行的任何逻辑均不适用。
	 */
	if (list_length(clauses) == 1)
		return clause_selectivity_ext(root, (Node *) linitial(clauses),
									  varRelid, jointype, sjinfo,
									  use_extended_stats);

	/*
	 * 判断这些子句是否仅引用单个关系。若是，且该关系有扩展统计信息，
	 * 则尝试应用这些统计信息。
	 */
	rel = find_single_rel_for_clauses(root, clauses);
	if (use_extended_stats && rel && rel->rtekind == RTE_RELATION && rel->statlist != NIL)
	{
		/*
		 * 尽可能使用扩展统计信息估算更多子句。
		 *
		 * "estimatedclauses" 会记录此处已估算子句的从 0 开始的列表位置索引，
		 * 下文应忽略这些子句。
		 */
		s1 = statext_clauselist_selectivity(root, clauses, varRelid,
											jointype, sjinfo, rel,
											&estimatedclauses, false);
	}

	/*
	 * 对剩余子句应用常规选择率估算。我们会小心跳过
	 * 上述已估算的所有子句。
	 *
	 * 凡是不像潜在范围查询子句的内容，都会乘入 s1 后忽略。
	 * 符合条件的子句则插入 rqlist 条目中。
	 */
	listidx = -1;
	foreach(l, clauses)
	{
		Node	   *clause = (Node *) lfirst(l);
		RestrictInfo *rinfo;
		Selectivity s2;

		listidx++;

		/*
		 * 如果该子句已由上文其他统计信息估算过，则跳过。
		 */
		if (bms_is_member(listidx, estimatedclauses))
			continue;

		/* 单独计算该子句的选择率 */
		s2 = clause_selectivity_ext(root, clause, varRelid, jointype, sjinfo,
									use_extended_stats);

		/*
		 * 检查传入的是否为 RestrictInfo。
		 *
		 * 如果是伪常量 RestrictInfo，则 s2 要么为 1.0 要么为 0.0；
		 * 直接使用该值，而不再寻找范围对。
		 */
		if (IsA(clause, RestrictInfo))
		{
			rinfo = (RestrictInfo *) clause;
			if (rinfo->pseudoconstant)
			{
				s1 = s1 * s2;
				continue;
			}
			clause = (Node *) rinfo->clause;
		}
		else
			rinfo = NULL;

		/*
		 * 检查其是否像是其中一侧为伪常量的约束子句。
		 * （任何更复杂的形式都可能不按我们预期的简单方式表现。）
		 * 此处的多数测试在有 rinfo 时执行得更高效。
		 */
		if (is_opclause(clause) && list_length(((OpExpr *) clause)->args) == 2)
		{
			OpExpr	   *expr = (OpExpr *) clause;
			bool		varonleft = true;
			bool		ok;

			if (rinfo)
			{
				ok = (rinfo->num_base_rels == 1) &&
					(is_pseudo_constant_clause_relids(lsecond(expr->args),
													  rinfo->right_relids) ||
					 (varonleft = false,
					  is_pseudo_constant_clause_relids(linitial(expr->args),
													   rinfo->left_relids)));
			}
			else
			{
				ok = (NumRelids(root, clause) == 1) &&
					(is_pseudo_constant_clause(lsecond(expr->args)) ||
					 (varonleft = false,
					  is_pseudo_constant_clause(linitial(expr->args))));
			}

			if (ok)
			{
				/*
				 * 如果它不是 "<"/"<="/">"/">=" 操作符，就按通用方式合并选择率。
				 * 但如果是合适的 oprrest，则将该子句加入 rqlist 供后续处理。
				 */
				switch (get_oprrest(expr->opno))
				{
					case F_SCALARLTSEL:
					case F_SCALARLESEL:
						addRangeClause(&rqlist, clause,
									   varonleft, true, s2);
						break;
					case F_SCALARGTSEL:
					case F_SCALARGESEL:
						addRangeClause(&rqlist, clause,
									   varonleft, false, s2);
						break;
					default:
						/* 直接按通用方式合并选择率 */
						s1 = s1 * s2;
						break;
				}
				continue;		/* 落到循环末尾 */
			}
		}

		/* 形式不符合要求，按通用方式处理。 */
		s1 = s1 * s2;
	}

	/*
	 * 现在扫描范围查询配对列表。
	 */
	while (rqlist != NULL)
	{
		RangeQueryClause *rqnext;

		if (rqlist->have_lobound && rqlist->have_hibound)
		{
			/* 成功匹配一对范围子句 */
			Selectivity s2;

			/*
			 * 恰好等于默认值可能意味着选择率函数放弃了精确估算。
			 * 这一判断并非滴水不漏，但应该足够可靠。
			 */
			if (rqlist->hibound == DEFAULT_INEQ_SEL ||
				rqlist->lobound == DEFAULT_INEQ_SEL)
			{
				s2 = DEFAULT_RANGE_INEQ_SEL;
			}
			else
			{
				s2 = rqlist->hibound + rqlist->lobound - 1.0;

				/* 修正对 NULL 的重复排除 */
				s2 += nulltestsel(root, IS_NULL, rqlist->var,
								  varRelid, jointype, sjinfo);

				/*
				 * 零或略微为负的 s2 应转换为一个很小的正值；
				 * 我们很可能面对一个非常窄的范围，并因舍入误差得到了错误结果。
				 * 不过，如果 s2 为很大的负数，则可能是范围的一侧或两侧
				 * 使用了我们上述未能识别出来的默认选择率估算值。
				 */
				if (s2 <= 0.0)
				{
					if (s2 < -0.01)
					{
						/*
						 * 无可用数据——使用一个较小但不过小的默认估算值。
						 */
						s2 = DEFAULT_RANGE_INEQ_SEL;
					}
					else
					{
						/*
						 * 只是舍入误差；使用一个很小的正值
						 */
						s2 = 1.0e-10;
					}
				}
			}
			/* 合并该子句对的选择率 */
			s1 *= s2;
		}
		else
		{
			/* 仅找到成对子句中的一个，按通用方式合并 */
			if (rqlist->have_lobound)
				s1 *= rqlist->lobound;
			else
				s1 *= rqlist->hibound;
		}
		/* 释放存储空间并前进到下一项 */
		rqnext = rqlist->next;
		pfree(rqlist);
		rqlist = rqnext;
	}

	return s1;
}

/*
 * clauselist_selectivity_or -
 * 	  计算隐式 OR 连接的布尔表达式子句列表的选择率。
 * 	  该列表可为空，此时必须返回 0.0。列表元素可以是 RestrictInfo
 * 	  或裸表达式子句——推荐使用前者，因为它允许缓存结果。
 *
 * 附加参数的含义参见 clause_selectivity()。
 *
 * 基本思路是先尽可能对更多子句应用扩展统计信息，
 * 以捕获跨列依赖关系等。
 * 其余子句随后视作相互独立进行估算。
 */
static Selectivity
clauselist_selectivity_or(PlannerInfo *root,
						  List *clauses,
						  int varRelid,
						  JoinType jointype,
						  SpecialJoinInfo *sjinfo,
						  bool use_extended_stats)
{
	Selectivity s1 = 0.0;
	RelOptInfo *rel;
	Bitmapset  *estimatedclauses = NULL;
	ListCell   *lc;
	int			listidx;

	/*
	 * 判断这些子句是否仅引用单个关系。若是，且该关系有扩展统计信息，
	 * 则尝试应用这些统计信息。
	 */
	rel = find_single_rel_for_clauses(root, clauses);
	if (use_extended_stats && rel && rel->rtekind == RTE_RELATION && rel->statlist != NIL)
	{
		/*
		 * 尽可能使用扩展统计信息估算更多子句。
		 *
		 * "estimatedclauses" 会记录此处已估算子句的从 0 开始的列表位置索引，
		 * 下文应忽略这些子句。
		 */
		s1 = statext_clauselist_selectivity(root, clauses, varRelid,
											jointype, sjinfo, rel,
											&estimatedclauses, true);
	}

	/*
	 * 将剩余子句视作相互独立进行估算。
	 *
	 * OR 子句的选择率按 s1+s2 - s1*s2 计算，以考虑所选元组集合
	 * 可能存在的重叠。
	 *
	 * XXX 这是否过于保守？
	 */
	listidx = -1;
	foreach(lc, clauses)
	{
		Selectivity s2;

		listidx++;

		/*
		 * 如果该子句已由上文其他统计信息估算过，则跳过。
		 */
		if (bms_is_member(listidx, estimatedclauses))
			continue;

		s2 = clause_selectivity_ext(root, (Node *) lfirst(lc), varRelid,
									jointype, sjinfo, use_extended_stats);

		s1 = s1 + s2 - s1 * s2;
	}

	return s1;
}

/*
 * addRangeClause --- 为 clauselist_selectivity 添加新的范围子句
 *
 * 此处尝试配对成组的范围查询子句
 */
static void
addRangeClause(RangeQueryClause **rqlist, Node *clause,
			   bool varonleft, bool isLTsel, Selectivity s2)
{
	RangeQueryClause *rqelem;
	Node	   *var;
	bool		is_lobound;

	if (varonleft)
	{
		var = get_leftop((Expr *) clause);
		is_lobound = !isLTsel;	/* x < something 是上界 */
	}
	else
	{
		var = get_rightop((Expr *) clause);
		is_lobound = isLTsel;	/* something < x 是下界 */
	}

	for (rqelem = *rqlist; rqelem; rqelem = rqelem->next)
	{
		/*
		 * 此处使用完整的 equal()，因为 "var" 可能是同一关系中
		 * 一个或多个属性的函数...
		 */
		if (!equal(var, rqelem->var))
			continue;
		/* 找到放置该子句的正确分组 */
		if (is_lobound)
		{
			if (!rqelem->have_lobound)
			{
				rqelem->have_lobound = true;
				rqelem->lobound = s2;
			}
			else
			{

				/*------
				 * 找到两个相似子句，例如
				 * x < y AND x <= z。
				 * 仅保留更具限制性的那个。
				 * ------
				 */
				if (rqelem->lobound > s2)
					rqelem->lobound = s2;
			}
		}
		else
		{
			if (!rqelem->have_hibound)
			{
				rqelem->have_hibound = true;
				rqelem->hibound = s2;
			}
			else
			{

				/*------
				 * 找到两个相似子句，例如
				 * x > y AND x >= z。
				 * 仅保留更具限制性的那个。
				 * ------
				 */
				if (rqelem->hibound > s2)
					rqelem->hibound = s2;
			}
		}
		return;
	}

	/* 未找到匹配的 var，因此创建新的子句对数据结构 */
	rqelem = palloc_object(RangeQueryClause);
	rqelem->var = var;
	if (is_lobound)
	{
		rqelem->have_lobound = true;
		rqelem->have_hibound = false;
		rqelem->lobound = s2;
	}
	else
	{
		rqelem->have_lobound = false;
		rqelem->have_hibound = true;
		rqelem->hibound = s2;
	}
	rqelem->next = *rqlist;
	*rqlist = rqelem;
}

/*
 * find_single_rel_for_clauses
 * 		检查 "clauses" 中的每个子句，判断所有子句是否仅引用单个关系。
 * 		若是则返回该关系，否则返回 NULL。
 */
static RelOptInfo *
find_single_rel_for_clauses(PlannerInfo *root, List *clauses)
{
	int			lastrelid = 0;
	ListCell   *l;

	foreach(l, clauses)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(l);
		int			relid;

		/*
		 * 如果传入的是裸子句列表而非 RestrictInfo 列表，我们本可以
		 * 用 pull_varnos() 费力提取它们的 relid。不过，当前扩展统计信息机制
		 * 反正不会处理非 RestrictInfo 子句，因此没有必要多花开销；
		 * 直接返回失败即可。
		 *
		 * 该规则的一个例外是裸 BoolExpr AND 子句。
		 * 我们将其作为特例处理，因为 RestrictInfo 机制不会
		 * 在 AND 子句顶层构建 RestrictInfo。
		 */
		if (is_andclause(rinfo))
		{
			RelOptInfo *rel;

			rel = find_single_rel_for_clauses(root,
											  ((BoolExpr *) rinfo)->args);

			if (rel == NULL)
				return NULL;
			if (lastrelid == 0)
				lastrelid = rel->relid;
			else if (rel->relid != lastrelid)
				return NULL;

			continue;
		}

		if (!IsA(rinfo, RestrictInfo))
			return NULL;

		if (bms_is_empty(rinfo->clause_relids))
			continue;			/* 可忽略不含变量的子句 */
		if (!bms_get_singleton_member(rinfo->clause_relids, &relid))
			return NULL;		/* 该子句中涉及多个关系 */
		if (lastrelid == 0)
			lastrelid = relid;	/* 首个引用关系（relation）的子句 */
		else if (relid != lastrelid)
			return NULL;		/* 关系与上一个不同 */
	}

	if (lastrelid != 0)
		return find_base_rel(root, lastrelid);

	return NULL;				/* 没有子句 */
}

/*
 * treat_as_join_clause -
 * 	  决定操作符子句应由约束估算器还是连接估算器处理。
 * 	  clause_selectivity() 的子例程。
 */
static inline bool
treat_as_join_clause(PlannerInfo *root, Node *clause, RestrictInfo *rinfo,
					 int varRelid, SpecialJoinInfo *sjinfo)
{
	if (varRelid != 0)
	{
		/*
		 * 调用方强制使用约束模式（例如，因为我们正在检查内表索引扫描的
		 * 过滤条件）。
		 */
		return false;
	}
	else if (sjinfo == NULL)
	{
		/*
		 * 由于它正在扫描节点处求值，因此必须是约束子句。
		 */
		return false;
	}
	else
	{
		/*
		 * 否则，如果使用了不止一个基表关系，则为连接子句。
		 * 若传入了 rinfo，可优化该计算。
		 *
		 * XXX 由于我们知道该子句在连接处求值，它只可能因为被外连接延迟
		 * 而成为单关系子句。此处我们特意只统计基表关系，不计入可能出现在
		 * rinfo->clause_relids 中的外连接，从而将此类情形交给约束 qual 估算器
		 * 而非连接估算器。最终应该考虑可能注入的 NULL，
		 * 但我们更可能是在约束估算器中处理，而非开始将此类情形视为连接 qual。
		 */
		if (rinfo)
			return (rinfo->num_base_rels > 1);
		else
			return (NumRelids(root, clause) > 1);
	}
}


/*
 * clause_selectivity -
 * 	  计算通用布尔表达式子句的选择率。
 *
 * 子句可以是 RestrictInfo 或普通表达式。若为 RestrictInfo，
 * 我们会尝试缓存选择率以备复用，因此推荐传入 RestrictInfo。
 *
 * varRelid 为 0 或范围表索引。
 *
 * 当 varRelid 非 0 时，计算选择率仅考虑属于该关系的变量；
 * 其他 Var 视为值未知的常量。这适用于估算嵌套循环连接的内关系扫描中
 * 作为约束子句使用的连接子句选择率——此时 varRelid 应为内关系的 ID。
 *
 * 当 varRelid 为 0 时，所有变量都视作变量。
 * 这适用于普通连接子句和约束子句。
 *
 * jointype 为连接类型（若该子句是连接子句）。如果不是连接子句，
 * 传入 JOIN_INNER。
 *
 * 对于非连接子句，sjinfo 为 NULL；否则它提供有关正在执行连接的
 * 额外上下文信息。存在以下特殊情形：
 * 	1. 对于特殊连接（非 INNER），sjinfo 始终是 root->join_info_list 的成员。
 * 	2. 对于 INNER 连接，sjinfo 只是临时结构体，其中只有 relids 和 jointype 字段可信。
 * jointype 可能与 sjinfo->jointype 不同。这表示我们正在考虑某种变体连接：
 * 要么 LHS 与 RHS 互换，要么其中一个输入进行了去重。
 *
 * 注意：当传入非零 varRelid 时，通常应设置 jointype == JOIN_INNER、
 * sjinfo == NULL，即使该子句实质上是连接子句；因为我们并未将其作为连接子句处理。
 */
Selectivity
clause_selectivity(PlannerInfo *root,
				   Node *clause,
				   int varRelid,
				   JoinType jointype,
				   SpecialJoinInfo *sjinfo)
{
	return clause_selectivity_ext(root, clause, varRelid,
								  jointype, sjinfo, true);
}

/*
 * clause_selectivity_ext -
 * 	  clause_selectivity() 的扩展版本。如果 "use_extended_stats" 为 false，
 * 	  将忽略所有扩展统计信息，仅使用单列统计信息。
 */
Selectivity
clause_selectivity_ext(PlannerInfo *root,
					   Node *clause,
					   int varRelid,
					   JoinType jointype,
					   SpecialJoinInfo *sjinfo,
					   bool use_extended_stats)
{
	Selectivity s1 = 0.5;		/* 任何未处理子句类型的默认值 */
	RestrictInfo *rinfo = NULL;
	bool		cacheable = false;

	if (clause == NULL)			/* 这种情况还会发生吗？ */
		return s1;

	if (IsA(clause, RestrictInfo))
	{
		rinfo = (RestrictInfo *) clause;

		/*
		 * 如果子句标记为 pseudoconstant，则它将作为门控 qual 使用，
		 * 不应影响选择率估算；因此返回 1.0。唯一例外是常量 FALSE
		 * 可被视作选择率为 0.0，因为它肯定意味着计划不会输出任何行。
		 * 这一情形足够简单，无需费心缓存结果。
		 */
		if (rinfo->pseudoconstant)
		{
			if (!IsA(rinfo->clause, Const))
				return (Selectivity) 1.0;
		}

		/*
		 * 如果可能，缓存该子句的选择率计算结果。若 varRelid 为 0
		 * 或子句仅包含该 relid 的 Var，则可缓存——否则 varRelid 会影响结果，
		 * 因此不得缓存。外连接 qual 可能按其连接的实际 jointype 或按 JOIN_INNER 检查，
		 * 因此需要两个缓存变量来分别记录这两种情况。注意：我们假设如果互换输入关系
		 * 或考虑去重情形，结果不会改变，因此对所有非 JOIN_INNER 情形只需一个缓存变量。
		 */
		if (varRelid == 0 ||
			rinfo->num_base_rels == 0 ||
			(rinfo->num_base_rels == 1 &&
			 bms_is_member(varRelid, rinfo->clause_relids)))
		{
			/* 可缓存——是否已有结果？ */
			if (jointype == JOIN_INNER)
			{
				if (rinfo->norm_selec >= 0)
					return rinfo->norm_selec;
			}
			else
			{
				if (rinfo->outer_selec >= 0)
					return rinfo->outer_selec;
			}
			cacheable = true;
		}

		/*
		 * 继续检查所包含的子句。如果该子句是 OR 子句，
		 * 我们希望查看带有子 RestrictInfo 的变体，以便缓存各个子子句的选择率。
		 */
		if (rinfo->orclause)
			clause = (Node *) rinfo->orclause;
		else
			clause = (Node *) rinfo->clause;
	}

	if (IsA(clause, Var))
	{
		Var		   *var = (Var *) clause;

		/*
		 * 我们大概永远不应在此看到上层 Var，但如果确实遇到，
		 * 则返回默认选择率...
		 */
		if (var->varlevelsup == 0 &&
			(varRelid == 0 || varRelid == (int) var->varno))
		{
			/* 对布尔 Var 使用约束选择率函数 */
			s1 = boolvarsel(root, (Node *) var, varRelid);
		}
	}
	else if (IsA(clause, Const))
	{
		/* 布尔常量非常简单... */
		Const	   *con = (Const *) clause;

		s1 = con->constisnull ? 0.0 :
			DatumGetBool(con->constvalue) ? 1.0 : 0.0;
	}
	else if (IsA(clause, Param))
	{
		/* 看看是否能替换该 Param */
		Node	   *subst = estimate_expression_value(root, clause);

		if (IsA(subst, Const))
		{
			/* 布尔常量非常简单... */
			Const	   *con = (Const *) subst;

			s1 = con->constisnull ? 0.0 :
				DatumGetBool(con->constvalue) ? 1.0 : 0.0;
		}
		else
		{
			/* XXX 有没有比默认值更好的办法？ */
		}
	}
	else if (is_notclause(clause))
	{
		/* 底层子句选择率的补集 */
		s1 = 1.0 - clause_selectivity_ext(root,
										  (Node *) get_notclausearg((Expr *) clause),
										  varRelid,
										  jointype,
										  sjinfo,
										  use_extended_stats);
	}
	else if (is_andclause(clause))
	{
		/* 与 clauselist_selectivity() 共享代码 */
		s1 = clauselist_selectivity_ext(root,
										((BoolExpr *) clause)->args,
										varRelid,
										jointype,
										sjinfo,
										use_extended_stats);
	}
	else if (is_orclause(clause))
	{
		/*
		 * 与 clauselist_selectivity 几乎相同，只是子句之间以 OR 连接。
		 */
		s1 = clauselist_selectivity_or(root,
									   ((BoolExpr *) clause)->args,
									   varRelid,
									   jointype,
									   sjinfo,
									   use_extended_stats);
	}
	else if (is_opclause(clause) || IsA(clause, DistinctExpr))
	{
		OpExpr	   *opclause = (OpExpr *) clause;
		Oid			opno = opclause->opno;

		if (treat_as_join_clause(root, clause, rinfo, varRelid, sjinfo))
		{
			/* 估算连接子句的选择率。 */
			s1 = join_selectivity(root, opno,
								  opclause->args,
								  opclause->inputcollid,
								  jointype,
								  sjinfo);
		}
		else
		{
			/* 估算约束子句的选择率。 */
			s1 = restriction_selectivity(root, opno,
										 opclause->args,
										 opclause->inputcollid,
										 varRelid);
		}

		/*
		 * DistinctExpr 的表示与 OpExpr 相同，但包含的操作符是 "=" 而非 "<>"，
		 * 因此必须对结果取反。这种估算方法对 NULL 的行为并不准确，
		 * 但聊胜于无。
		 */
		if (IsA(clause, DistinctExpr))
			s1 = 1.0 - s1;
	}
	else if (is_funcclause(clause))
	{
		FuncExpr   *funcclause = (FuncExpr *) clause;

		/* 尝试从支持函数（若有）获取估算值 */
		s1 = function_selectivity(root,
								  funcclause->funcid,
								  funcclause->args,
								  funcclause->inputcollid,
								  treat_as_join_clause(root, clause, rinfo,
													   varRelid, sjinfo),
								  varRelid,
								  jointype,
								  sjinfo);

		/* 若无支持函数，则回退到 boolvarsel */
		if (s1 < 0)
			s1 = boolvarsel(root, clause, varRelid);
	}
	else if (IsA(clause, ScalarArrayOpExpr))
	{
		/* 使用节点专用的选择率计算函数 */
		s1 = scalararraysel(root,
							(ScalarArrayOpExpr *) clause,
							treat_as_join_clause(root, clause, rinfo,
												 varRelid, sjinfo),
							varRelid,
							jointype,
							sjinfo);
	}
	else if (IsA(clause, RowCompareExpr))
	{
		/* 使用节点专用的选择率计算函数 */
		s1 = rowcomparesel(root,
						   (RowCompareExpr *) clause,
						   varRelid,
						   jointype,
						   sjinfo);
	}
	else if (IsA(clause, NullTest))
	{
		/* 使用节点专用的选择率计算函数 */
		s1 = nulltestsel(root,
						 ((NullTest *) clause)->nulltesttype,
						 (Node *) ((NullTest *) clause)->arg,
						 varRelid,
						 jointype,
						 sjinfo);
	}
	else if (IsA(clause, BooleanTest))
	{
		/* 使用节点专用的选择率计算函数 */
		s1 = booltestsel(root,
						 ((BooleanTest *) clause)->booltesttype,
						 (Node *) ((BooleanTest *) clause)->arg,
						 varRelid,
						 jointype,
						 sjinfo);
	}
	else if (IsA(clause, CurrentOfExpr))
	{
		/* CURRENT OF 最多选择其表中的一行 */
		CurrentOfExpr *cexpr = (CurrentOfExpr *) clause;
		RelOptInfo *crel = find_base_rel(root, cexpr->cvarno);

		if (crel->tuples > 0)
			s1 = 1.0 / crel->tuples;
	}
	else if (IsA(clause, RelabelType))
	{
		/* 不确定是否需要此情形，但处理一下也无妨 */
		s1 = clause_selectivity_ext(root,
									(Node *) ((RelabelType *) clause)->arg,
									varRelid,
									jointype,
									sjinfo,
									use_extended_stats);
	}
	else if (IsA(clause, CoerceToDomain))
	{
		/* 不确定是否需要此情形，但处理一下也无妨 */
		s1 = clause_selectivity_ext(root,
									(Node *) ((CoerceToDomain *) clause)->arg,
									varRelid,
									jointype,
									sjinfo,
									use_extended_stats);
	}
	else
	{
		/*
		 * 对于其他任意情形，看看能否将其视作布尔变量。
		 * 这仅当它是单个关系 Var 上的不可变表达式时才有效；
		 * 但此处无需自行检查，因为 boolvarsel() 内部会进行检查，
		 * 并在不满足条件时返回合适的默认选择率。
		 */
		s1 = boolvarsel(root, clause, varRelid);
	}

	/* 如果可能，缓存结果 */
	if (cacheable)
	{
		if (jointype == JOIN_INNER)
			rinfo->norm_selec = s1;
		else
			rinfo->outer_selec = s1;
	}

#ifdef SELECTIVITY_DEBUG
	elog(DEBUG4, "clause_selectivity: s1 %f", s1);
#endif							/* SELECTIVITY_DEBUG */

	return s1;
}
