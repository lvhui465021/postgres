/*-------------------------------------------------------------------------
 *
 * restrictinfo.c
 * 	  RestrictInfo 节点操作例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/restrictinfo.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/clauses.h"
#include "optimizer/optimizer.h"
#include "optimizer/restrictinfo.h"


static Expr *make_sub_restrictinfos(PlannerInfo *root,
									Expr *clause,
									bool is_pushed_down,
									bool has_clone,
									bool is_clone,
									bool pseudoconstant,
									Index security_level,
									Relids required_relids,
									Relids incompatible_relids,
									Relids outer_relids);


/*
 * make_restrictinfo
 *
 * 构建一个包含给定子表达式的 RestrictInfo 节点。
 *
 * RestrictInfo 的 is_pushed_down、has_clone、is_clone 和 pseudoconstant 标志
 * 必须由调用者提供，同时还必须提供 security_level、incompatible_relids 和
 * outer_relids 的正确值。required_relids 可以为 NULL，此时它默认等于实际子句
 * 内容（即 clause_relids）。
 *
 * 我们初始化仅依赖给定子表达式的字段，而将依赖上下文（或可能根本不会用到）的
 * 其他字段留待稍后填充。
 */
RestrictInfo *
make_restrictinfo(PlannerInfo *root,
				  Expr *clause,
				  bool is_pushed_down,
				  bool has_clone,
				  bool is_clone,
				  bool pseudoconstant,
				  Index security_level,
				  Relids required_relids,
				  Relids incompatible_relids,
				  Relids outer_relids)
{
	/*
	 * 如果是 OR 子句，则构建一个修改后的副本，在顶层 AND/OR 结构的每个子句上方
	 * 插入 RestrictInfo。
	 */
	if (is_orclause(clause))
		return (RestrictInfo *) make_sub_restrictinfos(root,
													   clause,
													   is_pushed_down,
													   has_clone,
													   is_clone,
													   pseudoconstant,
													   security_level,
													   required_relids,
													   incompatible_relids,
													   outer_relids);

	/* 不应是 AND 子句，否则说明 AND/OR 展平出了问题 */
	Assert(!is_andclause(clause));

	return make_plain_restrictinfo(root,
								   clause,
								   NULL,
								   is_pushed_down,
								   has_clone,
								   is_clone,
								   pseudoconstant,
								   security_level,
								   required_relids,
								   incompatible_relids,
								   outer_relids);
}

/*
 * make_plain_restrictinfo
 *
 * 主入口点和递归情况的公共代码。在 OR 子句（其子句上方已有 RestrictInfo）上方
 * 构造 RestrictInfo 时也很有用。
 */
RestrictInfo *
make_plain_restrictinfo(PlannerInfo *root,
						Expr *clause,
						Expr *orclause,
						bool is_pushed_down,
						bool has_clone,
						bool is_clone,
						bool pseudoconstant,
						Index security_level,
						Relids required_relids,
						Relids incompatible_relids,
						Relids outer_relids)
{
	RestrictInfo *restrictinfo = makeNode(RestrictInfo);
	Relids		baserels;

	restrictinfo->clause = clause;
	restrictinfo->orclause = orclause;
	restrictinfo->is_pushed_down = is_pushed_down;
	restrictinfo->pseudoconstant = pseudoconstant;
	restrictinfo->has_clone = has_clone;
	restrictinfo->is_clone = is_clone;
	restrictinfo->can_join = false; /* 可能在下面设置 */
	restrictinfo->security_level = security_level;
	restrictinfo->incompatible_relids = incompatible_relids;
	restrictinfo->outer_relids = outer_relids;

	/*
	 * 如果它可能被较低级别的安全过滤条件推迟执行，则判断它是否防泄漏（leakproof）。
	 * 对于第零级过滤条件我们可以跳过此测试，因为它们无论如何都不会因安全原因被推迟。
	 */
	if (security_level > 0)
		restrictinfo->leakproof = !contain_leaked_vars((Node *) clause);
	else
		restrictinfo->leakproof = false;	/* 实际上就是 "不知道" */

	/*
	 * 将易变性标记为未知。contain_volatile_functions 函数在首次用此 RestrictInfo
	 * 调用时会确定是否存在任何易变函数。
	 */
	restrictinfo->has_volatile = VOLATILITY_UNKNOWN;

	/*
	 * 如果是二元 opclause，则设置 left/right relids 信息。无论如何都要设置总的
	 * clause relids 信息。
	 */
	if (is_opclause(clause) && list_length(((OpExpr *) clause)->args) == 2)
	{
		restrictinfo->left_relids = pull_varnos(root, get_leftop(clause));
		restrictinfo->right_relids = pull_varnos(root, get_rightop(clause));

		restrictinfo->clause_relids = bms_union(restrictinfo->left_relids,
												restrictinfo->right_relids);

		/*
		 * 它看起来像一个普通连接子句（即关联来自不同关系的表达式的二元操作符）吗？
		 * 如果是，我们或许能在连接算法中使用它。注意这是一项纯语法测试，与上下文无关。
		 */
		if (!bms_is_empty(restrictinfo->left_relids) &&
			!bms_is_empty(restrictinfo->right_relids) &&
			!bms_overlap(restrictinfo->left_relids,
						 restrictinfo->right_relids))
		{
			restrictinfo->can_join = true;
			/* pseudoconstant 肯定不应为 true */
			Assert(!restrictinfo->pseudoconstant);
		}
	}
	else
	{
		/* 不是二元 opclause，因此将 left/right relid 集合标记为空 */
		restrictinfo->left_relids = NULL;
		restrictinfo->right_relids = NULL;
		/* 并费力地获取总的 relid 集合 */
		restrictinfo->clause_relids = pull_varnos(root, (Node *) clause);
	}

	/* required_relids 默认等于 clause_relids */
	if (required_relids != NULL)
		restrictinfo->required_relids = required_relids;
	else
		restrictinfo->required_relids = restrictinfo->clause_relids;

	/*
	 * 统计 clause_relids 中出现的基关系数量。为此，我们只需删除
	 * root->outer_join_rels 中提及的关系并统计幸存数量。因为我们是在
	 * deconstruct_jointree（也就是填充 outer_join_rels 的同一趟树遍历）期间被
	 * 调用的，所以这看起来有点不安全；但应该没问题，因为 deconstruct_jointree 的
	 * 递归应当已经访问过此子句中可能提及的任何外连接。
	 */
	baserels = bms_difference(restrictinfo->clause_relids,
							  root->outer_join_rels);
	restrictinfo->num_base_rels = bms_num_members(baserels);
	bms_free(baserels);

	/*
	 * 用一个全新的序列号标记此 RestrictInfo。
	 */
	restrictinfo->rinfo_serial = ++(root->last_rinfo_serial);

	/*
	 * 用 "尚未设置" 标记填充所有可缓存字段。在需要之前/除非需要，否则这些字段都
	 * 不会被计算。特别注意我们不会在这里将二元 opclause 标记为可归并连接或可哈希
	 * 连接；这仅在它出现在正确上下文（连接子句列表的顶层）时才会发生。
	 */
	restrictinfo->parent_ec = NULL;

	restrictinfo->eval_cost.startup = -1;
	restrictinfo->norm_selec = -1;
	restrictinfo->outer_selec = -1;

	restrictinfo->mergeopfamilies = NIL;

	restrictinfo->left_ec = NULL;
	restrictinfo->right_ec = NULL;
	restrictinfo->left_em = NULL;
	restrictinfo->right_em = NULL;
	restrictinfo->scansel_cache = NIL;

	restrictinfo->outer_is_left = false;

	restrictinfo->hashjoinoperator = InvalidOid;

	restrictinfo->left_bucketsize = -1;
	restrictinfo->right_bucketsize = -1;
	restrictinfo->left_mcvfreq = -1;
	restrictinfo->right_mcvfreq = -1;

	restrictinfo->left_hasheqoperator = InvalidOid;
	restrictinfo->right_hasheqoperator = InvalidOid;

	return restrictinfo;
}

/*
 * 递归地将子 RestrictInfo 节点插入布尔表达式中。
 *
 * 我们将 RestrictInfo 放在简单（非 AND/OR）子句和子 OR 子句上方，但不放在子
 * AND 子句上方，因为没有必要。这看起来可能有点奇怪，但它与我们在 RestrictInfo
 * 列表顶层使用隐式 AND 列表这一事实密切相关。只有 OR 和简单子句才是有效的
 * RestrictInfo。
 *
 * 相同的 is_pushed_down、has_clone、is_clone 和 pseudoconstant 标志值可以应用
 * 于结果中的所有 RestrictInfo 节点。security_level、incompatible_relids 和
 * outer_relids 同理。
 *
 * 给定的 required_relids 会附加到我们的顶层输出上，但任何 OR 子句组成成分都
 * 允许默认仅使用其所包含的关系。
 */
static Expr *
make_sub_restrictinfos(PlannerInfo *root,
					   Expr *clause,
					   bool is_pushed_down,
					   bool has_clone,
					   bool is_clone,
					   bool pseudoconstant,
					   Index security_level,
					   Relids required_relids,
					   Relids incompatible_relids,
					   Relids outer_relids)
{
	if (is_orclause(clause))
	{
		List	   *orlist = NIL;
		ListCell   *temp;

		foreach(temp, ((BoolExpr *) clause)->args)
			orlist = lappend(orlist,
							 make_sub_restrictinfos(root,
													lfirst(temp),
													is_pushed_down,
													has_clone,
													is_clone,
													pseudoconstant,
													security_level,
													NULL,
													incompatible_relids,
													outer_relids));
		return (Expr *) make_plain_restrictinfo(root,
												clause,
												make_orclause(orlist),
												is_pushed_down,
												has_clone,
												is_clone,
												pseudoconstant,
												security_level,
												required_relids,
												incompatible_relids,
												outer_relids);
	}
	else if (is_andclause(clause))
	{
		List	   *andlist = NIL;
		ListCell   *temp;

		foreach(temp, ((BoolExpr *) clause)->args)
			andlist = lappend(andlist,
							  make_sub_restrictinfos(root,
													 lfirst(temp),
													 is_pushed_down,
													 has_clone,
													 is_clone,
													 pseudoconstant,
													 security_level,
													 required_relids,
													 incompatible_relids,
													 outer_relids));
		return make_andclause(andlist);
	}
	else
		return (Expr *) make_plain_restrictinfo(root,
												clause,
												NULL,
												is_pushed_down,
												has_clone,
												is_clone,
												pseudoconstant,
												security_level,
												required_relids,
												incompatible_relids,
												outer_relids);
}

/*
 * commute_restrictinfo
 *
 * 给定一个包含二元 opclause 的 RestrictInfo，生成一个表示该子句交换形式的
 * RestrictInfo。调用者必须传入交换操作符的 OID（想必调用者已经查找过它，否则
 * 不会知道这样做有效）。
 *
 * 请注意结果与给定的 RestrictInfo 共享子结构。这对于搭配派生索引过滤条件的预期
 * 用法没有问题，但如果源可能发生变更，就可能有危险。另外注意我们未经检查就假定
 * 交换操作符与原始操作符属于相同的 B-树和哈希操作符类。
 */
RestrictInfo *
commute_restrictinfo(RestrictInfo *rinfo, Oid comm_op)
{
	RestrictInfo *result;
	OpExpr	   *newclause;
	OpExpr	   *clause = castNode(OpExpr, rinfo->clause);

	Assert(list_length(clause->args) == 2);

	/* 浅拷贝 clause 的所有字段…… */
	newclause = makeNode(OpExpr);
	memcpy(newclause, clause, sizeof(OpExpr));

	/* ……并调整交换它所需修改的字段 */
	newclause->opno = comm_op;
	newclause->opfuncid = InvalidOid;
	newclause->args = list_make2(lsecond(clause->args),
								 linitial(clause->args));

	/* 同样，浅拷贝 rinfo 的所有字段…… */
	result = makeNode(RestrictInfo);
	memcpy(result, rinfo, sizeof(RestrictInfo));

	/*
	 * ……并调整我们需要修改的字段。特别注意我们可以保留任何已缓存的选择率或代价
	 * 估算，因为新子句的这些值应该相同。同样我们可以保留源的 parent_ec。保留相同
	 * 的 rinfo_serial 也很重要。
	 */
	result->clause = (Expr *) newclause;
	result->left_relids = rinfo->right_relids;
	result->right_relids = rinfo->left_relids;
	Assert(result->orclause == NULL);
	result->left_ec = rinfo->right_ec;
	result->right_ec = rinfo->left_ec;
	result->left_em = rinfo->right_em;
	result->right_em = rinfo->left_em;
	result->scansel_cache = NIL;	/* 不值得更新此字段 */
	if (rinfo->hashjoinoperator == clause->opno)
		result->hashjoinoperator = comm_op;
	else
		result->hashjoinoperator = InvalidOid;
	result->left_bucketsize = rinfo->right_bucketsize;
	result->right_bucketsize = rinfo->left_bucketsize;
	result->left_mcvfreq = rinfo->right_mcvfreq;
	result->right_mcvfreq = rinfo->left_mcvfreq;
	result->left_hasheqoperator = InvalidOid;
	result->right_hasheqoperator = InvalidOid;

	return result;
}

/*
 * restriction_is_or_clause
 *
 * 当且仅当 restrictinfo 节点包含 "or" 子句时返回 true。
 */
bool
restriction_is_or_clause(RestrictInfo *restrictinfo)
{
	if (restrictinfo->orclause != NULL)
		return true;
	else
		return false;
}

/*
 * restriction_is_securely_promotable
 *
 * 如果可以 "提前"（即在附加到指定关系的其他约束子句之前）对该子句求值，则返回
 * true。
 */
bool
restriction_is_securely_promotable(RestrictInfo *restrictinfo,
								   RelOptInfo *rel)
{
	/*
	 * 如果该关系没有任何需要排在此子句之前的 baserestrictinfo 子句，*或者*如果此
	 * 子句是防泄漏的，就没有问题。
	 */
	if (restrictinfo->security_level <= rel->baserestrict_min_security ||
		restrictinfo->leakproof)
		return true;
	else
		return false;
}

/*
 * 检测 RestrictInfo 的子句是否为常量 TRUE（注意它必然是 boolean 类型）。这样的
 * WHERE 子句无法在过滤条件规范化后留存下来，但 equivclass.c 出于其中讨论的原因
 * 可能会生成此类 RestrictInfo。我们应在创建最终计划时再次丢弃它们，这由接下来的
 * 几个函数处理。
 */
static inline bool
rinfo_is_constant_true(RestrictInfo *rinfo)
{
	return IsA(rinfo->clause, Const) &&
		!((Const *) rinfo->clause)->constisnull &&
		DatumGetBool(((Const *) rinfo->clause)->constvalue);
}

/*
 * get_actual_clauses
 *
 * 返回包含 "restrictinfo_list" 中裸子句的列表。
 *
 * 这仅应在没有任何 RestrictInfo 可能是伪常量子句的情况下使用（例如，在
 * indexqual 列表上使用是可以的）。
 */
List *
get_actual_clauses(List *restrictinfo_list)
{
	List	   *result = NIL;
	ListCell   *l;

	foreach(l, restrictinfo_list)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);

		Assert(!rinfo->pseudoconstant);
		Assert(!rinfo_is_constant_true(rinfo));

		result = lappend(result, rinfo->clause);
	}
	return result;
}

/*
 * extract_actual_clauses
 *
 * 从 "restrictinfo_list" 中提取裸子句，根据 "pseudoconstant" 返回常规子句
 * 或伪常量子句。无论哪种情况都会丢弃常量 TRUE 子句。
 */
List *
extract_actual_clauses(List *restrictinfo_list,
					   bool pseudoconstant)
{
	List	   *result = NIL;
	ListCell   *l;

	foreach(l, restrictinfo_list)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);

		if (rinfo->pseudoconstant == pseudoconstant &&
			!rinfo_is_constant_true(rinfo))
			result = lappend(result, rinfo->clause);
	}
	return result;
}

/*
 * extract_actual_join_clauses
 *
 * 从 "restrictinfo_list" 中提取裸子句，将语义上匹配连接层级的子句与下推子句
 * 分离开来。伪常量子句和常量 TRUE 子句都会从结果中排除。
 *
 * 这仅用于外连接，因为对于普通连接我们不关心是否下推。
 */
void
extract_actual_join_clauses(List *restrictinfo_list,
							Relids joinrelids,
							List **joinquals,
							List **otherquals)
{
	ListCell   *l;

	*joinquals = NIL;
	*otherquals = NIL;

	foreach(l, restrictinfo_list)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);

		if (RINFO_IS_PUSHED_DOWN(rinfo, joinrelids))
		{
			if (!rinfo->pseudoconstant &&
				!rinfo_is_constant_true(rinfo))
				*otherquals = lappend(*otherquals, rinfo->clause);
		}
		else
		{
			/* joinquals 不应被标记为 pseudoconstant */
			Assert(!rinfo->pseudoconstant);
			if (!rinfo_is_constant_true(rinfo))
				*joinquals = lappend(*joinquals, rinfo->clause);
		}
	}
}

/*
 * join_clause_is_movable_to
 * 		测试连接子句是否是用于参数化指定基关系扫描的安全候选子句。
 *
 * 可移动连接子句是指，如果提供了它从其他关系所需的变量值，就能安全地在其正常
 * 语义层级（即其 required_relids）之下的关系处求值的子句。
 *
 * 我们坚持要求该子句确实引用目标关系；这能防止退化连接子句发生不期望的移动，并
 * 确保子句可以下移到的位置是唯一的。
 *
 * 我们不能将外连接子句移动到其外连接的不可置空侧，因为那样会改变结果（行会被
 * 抑制而不是用空值扩展）。
 *
 * 此外，该子句下方不得有会将来自目标关系的 Var 置空的外连接。否则该子句可能
 * 会产生与其正常语义层级不同的结果。
 *
 * 此外，该连接子句不得使用任何对目标关系具有 LATERAL 引用的关系，因为我们无法
 * 将此类关系置于与目标关系进行的嵌套循环的外侧。
 *
 * 此外，我们拒绝外连接子句的 is_clone 版本。这会产生避免生成仅在哪些外连接会
 * 将参数化关系置空方面有所不同的参数化路径变体的效果。由最小参数化的 has_clone
 * 版本生成一条路径就足够了。
 */
bool
join_clause_is_movable_to(RestrictInfo *rinfo, RelOptInfo *baserel)
{
	/* 子句必须物理引用目标关系 */
	if (!bms_is_member(baserel->relid, rinfo->clause_relids))
		return false;

	/* 不能将外连接子句移动到该连接的外侧 */
	if (bms_is_member(baserel->relid, rinfo->outer_relids))
		return false;

	/*
	 * 目标关系的 Var 不得被任何外连接置空。无需遍历各个 Var，我们只需查看
	 * clause_relids（它包含所有此类 Var 的 varnullingrels）是否包含任何能够将目标
	 * 关系置空的外连接即可完成检查。你可能会反对说，这可能会根据来自其他关系 Var
	 * 的 OJ relid 来拒绝该子句。然而，这仍然意味着该子句来自该外连接之上而不应被
	 * 下推；因此不会有假阳性。
	 */
	if (bms_overlap(rinfo->clause_relids, baserel->nulling_relids))
		return false;

	/* 子句不得使用任何对此关系具有 LATERAL 引用的关系 */
	if (bms_overlap(baserel->lateral_referencers, rinfo->clause_relids))
		return false;

	/* 同时忽略克隆 */
	if (rinfo->is_clone)
		return false;

	return true;
}

/*
 * join_clause_is_movable_into
 * 		测试连接子句是否可移动并能在当前连接上下文中求值。
 *
 * currentrelids：建议求值位置的 relid 集合
 * current_and_outer：currentrelids 与 required_outer relid（参数化的外关系）
 * 		的并集
 *
 * 如果我们分别传入当前 relid 和外 relid 并在内部执行 bms_union，API 会更清晰
 * 一些；但由于大多数调用者需要对多个子句应用此函数，我们让调用者执行并集操作。
 *
 * 显然，该子句只能引用当前关系加外关系中可用的 Var。我们还检查它确实引用了至少
 * 一个当前 Var，以确保该子句将被下推到参数化连接树中的唯一位置。并且我们检查
 * 没有将该子句推入其所属外连接的外侧。
 *
 * 我们过去需要检查是否将该子句推入较低层外连接的内侧。不过，现在 clause_relids
 * 包含了对可能置空的外连接的引用，其他测试已经处理了这个担忧。如果该子句引用了
 * 来自较低层外连接内侧的任何 Var，其 clause_relids 将提及该外连接，导致可求值性
 * 检查失败；而如果它不引用任何此类 Var，引用目标关系检查将会失败。
 *
 * 这里没有与 join_clause_is_movable_to 中对 lateral_referencers 的测试等价的
 * 检查。我们假定调用者只有在验证过建议的外关系不包含对当前关系的横向引用后才会
 * 发起询问。（如果我们正在考虑外关系在外侧、当前关系在内侧的连接路径，那么应该
 * 在一开始考虑时就已经检查过这一点；参见 join_is_legal 和 joinpath.c 中的路径
 * 参数化检查。）另一方面，在 join_clause_is_movable_to 中我们是在询问该子句
 * 是否可以对某组有效的外关系移动，因此无法依赖预先进行的横向引用有效性检查。
 *
 * 同样，我们不在这里检查 is_clone：拒绝克隆子句的不合适变体必须在上游处理。
 *
 * 注意：如果返回 true，说明该子句可以移动到此连接关系，但这并不意味着这是它可以
 * 移动到的最低连接。调用者可能需要进行额外调用，以验证在建议连接的任一输入上这
 * 都不会成功。
 *
 * 注意：get_joinrel_parampathinfo 依赖这样一个事实：如果 current_and_outer 为
 * NULL，此函数将始终返回 false（因为前两项测试之一必然失败）。
 */
bool
join_clause_is_movable_into(RestrictInfo *rinfo,
							Relids currentrelids,
							Relids current_and_outer)
{
	/* 在给定可用上下文下子句必须可求值 */
	if (!bms_is_subset(rinfo->clause_relids, current_and_outer))
		return false;

	/* 子句必须物理引用至少一个目标关系 */
	if (!bms_overlap(currentrelids, rinfo->clause_relids))
		return false;

	/* 不能将外连接子句移动到该连接的外侧 */
	if (bms_overlap(currentrelids, rinfo->outer_relids))
		return false;

	return true;
}
