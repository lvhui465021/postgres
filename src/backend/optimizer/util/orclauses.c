/*-------------------------------------------------------------------------
 *
 * orclauses.c
 * 	  从连接 OR 子句中提取约束 OR 子句的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/orclauses.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/optimizer.h"
#include "optimizer/orclauses.h"
#include "optimizer/paths.h"
#include "optimizer/restrictinfo.h"


static bool is_safe_restriction_clause_for(RestrictInfo *rinfo, RelOptInfo *rel);
static Expr *extract_or_clause(RestrictInfo *or_rinfo, RelOptInfo *rel);
static void consider_new_or_clause(PlannerInfo *root, RelOptInfo *rel,
								   Expr *orclause, RestrictInfo *join_or_rinfo);


/*
 * extract_restriction_or_clauses
 * 	  检查连接 OR-of-AND 子句，看是否能提取任何有用的约束 OR 子句。
 * 	  如果可以，将其添加到查询中。
 *
 * 尽管连接子句整体上必须引用多个关系，但 OR-of-AND 子句可能包含仅引用
 * 单个关系的子句，可用于为该关系构建约束子句。例如考虑
 * 		WHERE ((a.x = 42 AND b.y = 43) OR (a.x = 44 AND b.z = 45));
 * 我们可以将其转换为
 * 		WHERE ((a.x = 42 AND b.y = 43) OR (a.x = 44 AND b.z = 45))
 * 			AND (a.x = 42 OR a.x = 44)
 * 			AND (b.y = 43 OR b.z = 45);
 * 这使得后两个子句可以在扫描 a 和 b 期间应用，也许作为索引过滤条件，
 * 无论如何都能减少到达连接的行数。本质上，这是向 CNF（AND-of-OR 格式）
 * 的部分转换。不过这并不完整，因为我们没有展开原始 OR --- 这样做通常会
 * 使过滤条件表达式膨胀而收益甚微。
 *
 * 添加的过滤条件与原始 OR 部分冗余，因此会在最终形成连接关系时导致低估
 * joinrel 的大小。（完全转换为 CNF 同样如此；问题其实不在于转换本身，
 * 而在于 clauselist_selectivity 无法识别冗余条件。）我们可以通过修改
 * 原始 OR 子句的缓存选择率来补偿这种冗余，抵消基关系估算大小中（合理
 * 的）缩减，从而使估算的 joinrel 大小保持不变。这是一个极其取巧的变通
 * 手段：它依赖于子句选择率会被缓存这一事实，也依赖于同一个 RestrictInfo
 * 节点会出现在形成 joinrel 时可能使用的每个 joininfo 列表中这一事实。
 * 而且它在大小估算呈非线性的情况下（即外连接和 IN 连接）不起作用。但它
 * 胜过什么都不做。
 *
 * 我们检查每个基关系，以查看与其关联的连接子句是否包含可提取的约束条件。
 * 如果包含，将这些条件添加到该关系的 baserestrictinfo 中，并更新连接
 * 子句的缓存选择率。注意，同一个连接子句会从参与其中的每个基关系的视角
 * 重新检查，因此其缓存选择率可能会被多次更新。
 */
void
extract_restriction_or_clauses(PlannerInfo *root)
{
	Index		rti;

	/* 检查每个基关系中潜在的连接 OR 子句 */
	for (rti = 1; rti < root->simple_rel_array_size; rti++)
	{
		RelOptInfo *rel = root->simple_rel_array[rti];
		ListCell   *lc;

		/* 可能存在对应于非基关系 RTE 的空槽 */
		if (rel == NULL)
			continue;

		Assert(rel->relid == rti);	/* 对数组进行合理性检查 */

		/* 忽略属于 "other rel" 的 RTE */
		if (rel->reloptkind != RELOPT_BASEREL)
			continue;

		/*
		 * 查找可能感兴趣的 OR 连接子句。我们可以使用任何被参数化路径机制视为可
		 * 安全移至该关系的连接子句，尽管我们要对它做的并不完全是参数化路径。
		 */
		foreach(lc, rel->joininfo)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

			if (restriction_is_or_clause(rinfo) &&
				join_clause_is_movable_to(rinfo, rel))
			{
				/* 尝试仅为此关系提取一个过滤条件 */
				Expr	   *orclause = extract_or_clause(rinfo, rel);

				/*
				 * 如果成功，决定是否要使用该子句，并在使用时将其插入该关系的
				 * restrictinfo 列表。
				 */
				if (orclause)
					consider_new_or_clause(root, rel, orclause, rinfo);
			}
		}
	}
}

/*
 * 给定的基本（非 OR）RestrictInfo 是否可安全移至该关系？
 */
static bool
is_safe_restriction_clause_for(RestrictInfo *rinfo, RelOptInfo *rel)
{
	/*
	 * 我们需要提及该关系且仅提及该关系的子句。因此，特别是伪常量子句可以
	 * 快速拒绝。然后检查该子句的 Var 成员资格。
	 */
	if (rinfo->pseudoconstant)
		return false;
	if (!bms_equal(rinfo->clause_relids, rel->relids))
		return false;

	/* 我们不想对任何易变函数执行额外求值 */
	if (contain_volatile_functions((Node *) rinfo->clause))
		return false;

	return true;
}

/*
 * 尝试从给定的连接 OR 子句中提取仅提及 "rel" 的约束子句。
 *
 * 我们必须能够从 OR 的每个分支中为此关系提取至少一个过滤条件，否则就
 * 无法使用它。
 *
 * 返回与 rel 相关的 OR 子句（而非 RestrictInfo！）；如果无法提取 OR
 * 子句，则返回 NULL。
 */
static Expr *
extract_or_clause(RestrictInfo *or_rinfo, RelOptInfo *rel)
{
	List	   *clauselist = NIL;
	ListCell   *lc;

	/*
	 * 扫描输入 OR 子句的每个分支。注意，我们深入到 or_rinfo->orclause
	 * 中，它在顶层 OR/AND 结构下方嵌入了 RestrictInfo 节点。这很有用，因为
	 * 我们可以利用这些节点中的信息使 is_safe_restriction_clause_for() 的
	 * 检查更廉价。不过，我们会从返回的树中剥离这些节点，这意味着如果该子句
	 * 被接受为约束子句，就会构建新的 RestrictInfo 节点。这看起来可能很浪费
	 * --- 我们不能复用现有的 RestrictInfo 吗？但那样就必须假定约束子句与连接
	 * 子句的选择率及其他缓存数据的计算方式完全相同，这似乎并不可取。
	 */
	Assert(is_orclause(or_rinfo->orclause));
	foreach(lc, ((BoolExpr *) or_rinfo->orclause)->args)
	{
		Node	   *orarg = (Node *) lfirst(lc);
		List	   *subclauses = NIL;
		Node	   *subclause;

		/* OR 参数应为 AND 或子 RestrictInfo */
		if (is_andclause(orarg))
		{
			List	   *andargs = ((BoolExpr *) orarg)->args;
			ListCell   *lc2;

			foreach(lc2, andargs)
			{
				RestrictInfo *rinfo = lfirst_node(RestrictInfo, lc2);

				if (restriction_is_or_clause(rinfo))
				{
					/*
					 * 递归以处理嵌套的 OR。注意，此处我们 *必须* 递归，这不只是过于激进的
					 * 优化：我们必须深入到足够深的层级，以查找并剥离表达式中的所有
					 * RestrictInfo。
					 */
					Expr	   *suborclause;

					suborclause = extract_or_clause(rinfo, rel);
					if (suborclause)
						subclauses = lappend(subclauses, suborclause);
				}
				else if (is_safe_restriction_clause_for(rinfo, rel))
					subclauses = lappend(subclauses, rinfo->clause);
			}
		}
		else
		{
			RestrictInfo *rinfo = castNode(RestrictInfo, orarg);

			Assert(!restriction_is_or_clause(rinfo));
			if (is_safe_restriction_clause_for(rinfo, rel))
				subclauses = lappend(subclauses, rinfo->clause);
		}

		/*
		 * 如果无法从此分支中提取任何内容，我们就无法使用此 OR 子句。
		 */
		if (subclauses == NIL)
			return NULL;

		/*
		 * 好了，将子句添加到结果 OR 中。如果找到多个，我们需要一个 AND 节点。
		 * 但如果只找到一个，且它本身就是一个 OR 节点，则改为将其子句添加到结果
		 * 中；这是为了维护 AND/OR 扁平性（即不得有 OR 直接位于 OR 之下）。
		 */
		subclause = (Node *) make_ands_explicit(subclauses);
		if (is_orclause(subclause))
			clauselist = list_concat(clauselist,
									 ((BoolExpr *) subclause)->args);
		else
			clauselist = lappend(clauselist, subclause);
	}

	/*
	 * 如果从每个分支都获取了约束子句，则将它们包装在 OR 节点中。（理论上
	 * 如果只有一个分支，OR 节点可能是不必要的 --- 但那样输入的 OR 节点本身
	 * 也是冗余的。）
	 */
	if (clauselist != NIL)
		return make_orclause(clauselist);
	return NULL;
}

/*
 * 考虑成功提取的约束 OR 子句是否确实值得使用。如果值得，将其添加到
 * 规划器的数据结构中，并调整原始连接子句（join_or_rinfo）以进行补偿。
 */
static void
consider_new_or_clause(PlannerInfo *root, RelOptInfo *rel,
					   Expr *orclause, RestrictInfo *join_or_rinfo)
{
	RestrictInfo *or_rinfo;
	Selectivity or_selec,
				orig_selec;

	/*
	 * 构建新 OR 子句的 RestrictInfo。我们可以假设它作为基本约束子句是有效
	 * 的。
	 */
	or_rinfo = make_restrictinfo(root,
								 orclause,
								 true,
								 false,
								 false,
								 false,
								 join_or_rinfo->security_level,
								 NULL,
								 NULL,
								 NULL);

	/*
	 * 估算其选择率。（我们本可以更早执行此操作，但在 RestrictInfo 表示上
	 * 执行允许缓存结果，从而节省后续工作。）
	 */
	or_selec = clause_selectivity(root, (Node *) or_rinfo,
								  0, JOIN_INNER, NULL);

	/*
	 * 只有当该子句能够拒绝基关系中相当比例的行时，才值得将其添加到查询中；
	 * 否则，它只会导致重复计算（因为形成连接时仍必须检查原始 OR 子句）。
	 * 我们多少有些随意地将选择率阈值设为 0.9。
	 */
	if (or_selec > 0.9)
		return;					/* 算了 */

	/*
	 * 好了，将其添加到该关系的约束子句列表中。
	 */
	rel->baserestrictinfo = lappend(rel->baserestrictinfo, or_rinfo);
	rel->baserestrict_min_security = Min(rel->baserestrict_min_security,
										 or_rinfo->security_level);

	/*
	 * 调整原始连接 OR 子句的缓存选择率，以补偿所添加的（但冗余的）下层过滤
	 * 条件的选择率。这应当使连接关系获得与不采用这些伎俩时大致相同的行数
	 * 估算值。
	 *
	 * XXX 重大取巧警示：这依赖于选择率将保持缓存状态这一假设。
	 *
	 * XXX 另一个重大取巧之处：我们仅调整 norm_selec（即 JOIN_INNER 语义下
	 * 的缓存选择率），即使连接子句可能是外连接子句。这部分是因为我们无法在
	 * 此处轻松识别相关的 SpecialJoinInfo，部分是因为我们所做的线性假设无论
	 * 如何都会失效。（如果它是外连接子句，"rel" 必定位于可为空的一侧，否则
	 * 我们不会到达此处。因此连接大小的计算相对于 "rel" 的大小将是高度非
	 * 线性的，即使能够正确计算其原始值，也不清楚应当如何调整 outer_selec。）
	 */
	if (or_selec > 0)
	{
		SpecialJoinInfo sjinfo;

		/*
		 * 构造一个用于 JOIN_INNER 语义的 SpecialJoinInfo。（对比 costsize.c 中
		 * 的 approx_tuple_count()。）
		 */
		init_dummy_sjinfo(&sjinfo,
						  bms_difference(join_or_rinfo->clause_relids,
										 rel->relids),
						  rel->relids);

		/* 计算内连接大小 */
		orig_selec = clause_selectivity(root, (Node *) join_or_rinfo,
										0, JOIN_INNER, &sjinfo);

		/* 并调整缓存选择率，使连接大小保持不变 */
		join_or_rinfo->norm_selec = orig_selec / or_selec;
		/* 确保结果保持在合理范围内 */
		if (join_or_rinfo->norm_selec > 1)
			join_or_rinfo->norm_selec = 1;
		/* 如上所述，我们不触动 outer_selec */
	}
}
