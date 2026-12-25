/*-------------------------------------------------------------------------
 *
 * predtest.c
 * 	  用于尝试证明谓词表达式之间逻辑蕴含关系的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/predtest.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "catalog/pg_operator.h"
#include "catalog/pg_proc.h"
#include "catalog/pg_type.h"
#include "executor/executor.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "nodes/pathnodes.h"
#include "optimizer/optimizer.h"
#include "utils/array.h"
#include "utils/hsearch.h"
#include "utils/inval.h"
#include "utils/lsyscache.h"
#include "utils/syscache.h"


/*
 * 涉及 ScalarArrayOpExpr 节点中大型数组的证明尝试可能需要 O(N^2) 时间，
 * 而且多半最终还是会失败。因此我们设定一个经验上限，限制允许被视为 AND
 * 或 OR 子句的数组元素数量。
 * XXX 是否值得将其暴露为 GUC 参数？
 */
#define MAX_SAOP_ARRAY_SIZE		100

/*
 * 为避免在 predicate_implied_by_recurse 和 predicate_refuted_by_recurse
 * 中编写冗余代码，我们需要抽象出遍历逻辑上呈 AND 或 OR 结构的表达式各
 * 组成部分的概念。有多种表达式节点可被视为 AND 或 OR，而我们不希望分别
 * 为每一种编写代码。因此引入这些类型和支持例程。
 */
typedef enum
{
	CLASS_ATOM,					/* 既不是 AND 也不是 OR 的表达式 */
	CLASS_AND,					/* 具有 AND 语义的表达式 */
	CLASS_OR,					/* 具有 OR 语义的表达式 */
} PredClass;

typedef struct PredIterInfoData *PredIterInfo;

typedef struct PredIterInfoData
{
	/* 特定于节点类型的迭代状态 */
	void	   *state;
	List	   *state_list;
	/* 初始化以执行迭代 */
	void		(*startup_fn) (Node *clause, PredIterInfo info);
	/* 获取下一组成部分的迭代函数 */
	Node	   *(*next_fn) (PredIterInfo info);
	/* 迭代结束时释放资源 */
	void		(*cleanup_fn) (PredIterInfo info);
} PredIterInfoData;

#define iterate_begin(item, clause, info)	\
	do { \
		Node   *item; \
		(info).startup_fn((clause), &(info)); \
		while ((item = (info).next_fn(&(info))) != NULL)

#define iterate_end(info)	\
		(info).cleanup_fn(&(info)); \
	} while (0)


static bool predicate_implied_by_recurse(Node *clause, Node *predicate,
										 bool weak);
static bool predicate_refuted_by_recurse(Node *clause, Node *predicate,
										 bool weak);
static PredClass predicate_classify(Node *clause, PredIterInfo info);
static void list_startup_fn(Node *clause, PredIterInfo info);
static Node *list_next_fn(PredIterInfo info);
static void list_cleanup_fn(PredIterInfo info);
static void boolexpr_startup_fn(Node *clause, PredIterInfo info);
static void arrayconst_startup_fn(Node *clause, PredIterInfo info);
static Node *arrayconst_next_fn(PredIterInfo info);
static void arrayconst_cleanup_fn(PredIterInfo info);
static void arrayexpr_startup_fn(Node *clause, PredIterInfo info);
static Node *arrayexpr_next_fn(PredIterInfo info);
static void arrayexpr_cleanup_fn(PredIterInfo info);
static bool predicate_implied_by_simple_clause(Expr *predicate, Node *clause,
											   bool weak);
static bool predicate_refuted_by_simple_clause(Expr *predicate, Node *clause,
											   bool weak);
static Node *extract_not_arg(Node *clause);
static Node *extract_strong_not_arg(Node *clause);
static bool clause_is_strict_for(Node *clause, Node *subexpr, bool allow_false);
static bool operator_predicate_proof(Expr *predicate, Node *clause,
									 bool refute_it, bool weak);
static bool operator_same_subexprs_proof(Oid pred_op, Oid clause_op,
										 bool refute_it);
static bool operator_same_subexprs_lookup(Oid pred_op, Oid clause_op,
										  bool refute_it);
static Oid	get_btree_test_op(Oid pred_op, Oid clause_op, bool refute_it);
static void InvalidateOprProofCacheCallBack(Datum arg, SysCacheIdentifier cacheid,
											uint32 hashvalue);


/*
 * predicate_implied_by
 * 	  递归检查 clause_list 中的子句是否蕴含给定谓词为真。
 *
 * 我们支持两种蕴含定义：
 *
 * "强"蕴含：A 蕴含 B 意味着 A 为真可推出 B 为真。我们用它来证明满足某个
 * WHERE 子句或索引谓词的行必定满足另一个子句或谓词。
 *
 * "弱"蕴含：A 蕴含 B 意味着 A 不为假可推出 B 不为假（"不为假"意为"为真或
 * 为 NULL"）。我们用它来证明满足某个 CHECK 约束的行必定满足另一个 CHECK 约束。
 *
 * 强蕴含也可用于证明 WHERE 子句蕴含 CHECK 约束，尽管在少数本可安全得出
 * 蕴含结论的情况下它会证明失败。不支持证明反向情况，因为只有极少数
 * CHECK 约束允许推导出任何结论。
 *
 * 每个列表的顶层 List 结构对应一个 AND 列表。我们假设已经应用了
 * eval_const_expressions()，因此不存在未展平的 AND 或 OR（例如 AND 内
 * 紧接着出现 AND，包括顶层 List 结构之下的 AND）。如果情况并非如此，我们
 * 可能会无法证明某个有效的蕴含关系，但不会产生更坏的后果。
 *
 * 我们假设已经检查过谓词仅包含不可变（immutable）函数和操作符。（在许多
 * 当前用法中，已知这一点为真，因为谓词是已通过 CheckPredicate() 的索引
 * 谓词的一部分；否则调用方必须自行检查。）我们不敢基于非不可变函数进行
 * 推导，因为它们可能在规划时刻与执行时刻之间改变结果。必要时在此处检查
 * clause_list 中函数的不可变性。
 */
bool
predicate_implied_by(List *predicate_list, List *clause_list,
					 bool weak)
{
	Node	   *p,
			   *c;

	if (predicate_list == NIL)
		return true;			/* 无谓词：蕴含空洞成立 */
	if (clause_list == NIL)
		return false;			/* 无约束：蕴含必定失败 */

	/*
	 * 如果任一输入是单元素列表，就将其替换为它唯一的成员；这可以避免一层无用
	 * 的 AND 递归。我们只需在顶层关心这一点，因为 eval_const_expressions
	 * 应当已经清除了其下方任何平凡的 AND 或 OR。
	 */
	if (list_length(predicate_list) == 1)
		p = (Node *) linitial(predicate_list);
	else
		p = (Node *) predicate_list;
	if (list_length(clause_list) == 1)
		c = (Node *) linitial(clause_list);
	else
		c = (Node *) clause_list;

	/* 开始递归证明 ... */
	return predicate_implied_by_recurse(c, p, weak);
}

/*
 * predicate_refuted_by
 * 	  递归检查 clause_list 中的子句是否反驳给定谓词（即证明其为假）。
 *
 * 这与 !(predicate_implied_by) 不同，尽管在技术和代码结构上相似。
 *
 * 我们支持两种反驳定义：
 *
 * "强"反驳：A 反驳 B 意味着 A 为真可推出 B 为假。我们用它来在给定 WHERE
 * 子句下证伪 CHECK 约束，即证明满足该 WHERE 子句的任何行都会违反该 CHECK
 * 约束。（注意，必须证明 B 返回 false，而不只是非 true。）
 *
 * "弱"反驳：A 反驳 B 意味着 A 为真可推出 B 不为真（即 B 必须返回 false 或
 * NULL）。我们用它来检测相互矛盾的 WHERE 子句。
 *
 * 在强反驳不成立的某些情况下，弱反驳可以被证明，因此尽可能使用它是很有用
 * 的。目前我们不支持基于一个 CHECK 约束证伪另一个，也不支持基于 CHECK 证伪
 * WHERE。（与蕴含一样，后一种情况似乎不太实用。CHECK 对 CHECK 可能有用，
 * 但目前任何地方都不需要。）
 *
 * 每个列表的顶层 List 结构对应一个 AND 列表。我们假设已经应用了
 * eval_const_expressions()，因此不存在未展平的 AND 或 OR（例如 AND 内
 * 紧接着出现 AND，包括顶层 List 结构之下的 AND）。如果情况并非如此，我们
 * 可能会无法证明某个有效的蕴含关系，但不会产生更坏的后果。
 *
 * 我们假设已经检查过谓词仅包含不可变（immutable）函数和操作符。我们不敢
 * 基于非不可变函数进行推导，因为它们可能在规划时刻与执行时刻之间改变结果。
 * 必要时在此处检查 clause_list 中函数的不可变性。
 */
bool
predicate_refuted_by(List *predicate_list, List *clause_list,
					 bool weak)
{
	Node	   *p,
			   *c;

	if (predicate_list == NIL)
		return false;			/* 无谓词：无法进行反驳 */
	if (clause_list == NIL)
		return false;			/* 无约束：反驳必定失败 */

	/*
	 * 如果任一输入是单元素列表，就将其替换为它唯一的成员；这可以避免一层无用
	 * 的 AND 递归。我们只需在顶层关心这一点，因为 eval_const_expressions
	 * 应当已经清除了其下方任何平凡的 AND 或 OR。
	 */
	if (list_length(predicate_list) == 1)
		p = (Node *) linitial(predicate_list);
	else
		p = (Node *) predicate_list;
	if (list_length(clause_list) == 1)
		c = (Node *) linitial(clause_list);
	else
		c = (Node *) clause_list;

	/* 开始递归证明 ... */
	return predicate_refuted_by_recurse(c, p, weak);
}

/*----------
 * predicate_implied_by_recurse
 * 	  对非 NULL 的约束子句和谓词子句执行谓词蕴含测试。
 *
 * 这里遵循的逻辑如下（"=>" 表示"蕴含"）：
 * 	原子 A => 原子 B 当且仅当：			predicate_implied_by_simple_clause 返回 true
 * 	原子 A => AND 表达式 B 当且仅当：	A => B 的每个分量
 * 	原子 A => OR 表达式 B 当且仅当：	A => B 的任一分量
 * 	AND 表达式 A => 原子 B 当且仅当：	A 的任一分量 => B
 * 	AND 表达式 A => AND 表达式 B 当且仅当：A => B 的每个分量
 * 	AND 表达式 A => OR 表达式 B 当且仅当： A => B 的任一分量，
 * 										*或* A 的任一分量 => B
 * 	OR 表达式 A => 原子 B 当且仅当：	A 的每个分量 => B
 * 	OR 表达式 A => AND 表达式 B 当且仅当： A => B 的每个分量
 * 	OR 表达式 A => OR 表达式 B 当且仅当：  A 的每个分量 => B 的任一分量
 *
 * "原子"指除 AND 或 OR 节点以外的任何表达式。注意，我们没有任何用于处理
 * NOT 节点的特殊逻辑；在 eval_const_expressions() 期间，可行之处应已将它们
 * 下推或消除。
 *
 * 以上所有规则同样适用于强蕴含和弱蕴含。
 *
 * 我们不能先递归展开其中一侧，而必须按上述规则交错展开，以确保能处理所有
 * 这些示例：
 * 		(x OR y) => (x OR y OR z)
 * 		(x AND y AND z) => (x AND y)
 * 		(x AND y) => ((x AND y) OR z)
 * 		((x OR y) AND z) => (x OR y)
 * 这仍不是穷尽测试，但在假设两个输入都已做过 AND/OR 展平的前提下，它能
 * 处理大多数常规情况。
 *
 * 我们必须准备好在 restrictinfo 树中处理 RestrictInfo 节点，但在谓词树中则不必。
 * ----------
 */
static bool
predicate_implied_by_recurse(Node *clause, Node *predicate,
							 bool weak)
{
	PredIterInfoData clause_info;
	PredIterInfoData pred_info;
	PredClass	pclass;
	bool		result;

	/* 跳过 RestrictInfo */
	Assert(clause != NULL);
	if (IsA(clause, RestrictInfo))
		clause = (Node *) ((RestrictInfo *) clause)->clause;

	pclass = predicate_classify(predicate, &pred_info);

	switch (predicate_classify(clause, &clause_info))
	{
		case CLASS_AND:
			switch (pclass)
			{
				case CLASS_AND:

					/*
					 * 如果 A 蕴含 B 的每一项，则 AND 子句 => AND 子句
					 */
					result = true;
					iterate_begin(pitem, predicate, pred_info)
					{
						if (!predicate_implied_by_recurse(clause, pitem,
														  weak))
						{
							result = false;
							break;
						}
					}
					iterate_end(pred_info);
					return result;

				case CLASS_OR:

					/*
					 * 如果 A 蕴含 B 的任一项，则 AND 子句 => OR 子句
					 *
					 * 用于处理 (x AND y) => ((x AND y) OR z)
					 */
					result = false;
					iterate_begin(pitem, predicate, pred_info)
					{
						if (predicate_implied_by_recurse(clause, pitem,
														 weak))
						{
							result = true;
							break;
						}
					}
					iterate_end(pred_info);
					if (result)
						return result;

					/*
					 * 同时检查 A 的任一项是否蕴含 B
					 *
					 * 用于处理 ((x OR y) AND z) => (x OR y)
					 */
					iterate_begin(citem, clause, clause_info)
					{
						if (predicate_implied_by_recurse(citem, predicate,
														 weak))
						{
							result = true;
							break;
						}
					}
					iterate_end(clause_info);
					return result;

				case CLASS_ATOM:

					/*
					 * 如果 A 的任一项蕴含 B，则 AND 子句 => 原子
					 */
					result = false;
					iterate_begin(citem, clause, clause_info)
					{
						if (predicate_implied_by_recurse(citem, predicate,
														 weak))
						{
							result = true;
							break;
						}
					}
					iterate_end(clause_info);
					return result;
			}
			break;

		case CLASS_OR:
			switch (pclass)
			{
				case CLASS_OR:

					/*
					 * 如果 A 的每一项蕴含 B 的任一项，则 OR 子句 => OR 子句。
					 * 虽然繁琐，但没有更简单的做法。
					 */
					result = true;
					iterate_begin(citem, clause, clause_info)
					{
						bool		presult = false;

						iterate_begin(pitem, predicate, pred_info)
						{
							if (predicate_implied_by_recurse(citem, pitem,
															 weak))
							{
								presult = true;
								break;
							}
						}
						iterate_end(pred_info);
						if (!presult)
						{
							result = false; /* 不蕴含 B 的任何一项 */
							break;
						}
					}
					iterate_end(clause_info);
					return result;

				case CLASS_AND:
				case CLASS_ATOM:

					/*
					 * 如果 A 的每一项蕴含 B，则 OR 子句 => AND 子句
					 *
					 * 如果 A 的每一项蕴含 B，则 OR 子句 => 原子
					 */
					result = true;
					iterate_begin(citem, clause, clause_info)
					{
						if (!predicate_implied_by_recurse(citem, predicate,
														  weak))
						{
							result = false;
							break;
						}
					}
					iterate_end(clause_info);
					return result;
			}
			break;

		case CLASS_ATOM:
			switch (pclass)
			{
				case CLASS_AND:

					/*
					 * 如果 A 蕴含 B 的每一项，则原子 => AND 子句
					 */
					result = true;
					iterate_begin(pitem, predicate, pred_info)
					{
						if (!predicate_implied_by_recurse(clause, pitem,
														  weak))
						{
							result = false;
							break;
						}
					}
					iterate_end(pred_info);
					return result;

				case CLASS_OR:

					/*
					 * 如果 A 蕴含 B 的任一项，则原子 => OR 子句
					 */
					result = false;
					iterate_begin(pitem, predicate, pred_info)
					{
						if (predicate_implied_by_recurse(clause, pitem,
														 weak))
						{
							result = true;
							break;
						}
					}
					iterate_end(pred_info);
					return result;

				case CLASS_ATOM:

					/*
					 * 原子 => 原子 是基本情况
					 */
					return
						predicate_implied_by_simple_clause((Expr *) predicate,
														   clause,
														   weak);
			}
			break;
	}

	/* 不可能到达此处 */
	elog(ERROR, "predicate_classify returned a bogus value");
	return false;
}

/*----------
 * predicate_refuted_by_recurse
 * 	  对非 NULL 的约束子句和谓词子句执行谓词反驳测试。
 *
 * 这里遵循的逻辑如下（"R=>" 表示"反驳"）：
 * 	原子 A R=> 原子 B 当且仅当：			predicate_refuted_by_simple_clause 返回 true
 * 	原子 A R=> AND 表达式 B 当且仅当：		A R=> B 的任一分量
 * 	原子 A R=> OR 表达式 B 当且仅当：		A R=> B 的每个分量
 * 	AND 表达式 A R=> 原子 B 当且仅当：		A 的任一分量 R=> B
 * 	AND 表达式 A R=> AND 表达式 B 当且仅当：A R=> B 的任一分量，
 * 											*或* A 的任一分量 R=> B
 * 	AND 表达式 A R=> OR 表达式 B 当且仅当： A R=> B 的每个分量
 * 	OR 表达式 A R=> 原子 B 当且仅当：		A 的每个分量 R=> B
 * 	OR 表达式 A R=> AND 表达式 B 当且仅当： A 的每个分量 R=> B 的任一分量
 * 	OR 表达式 A R=> OR 表达式 B 当且仅当：  A R=> B 的每个分量
 *
 * 以上所有规则同样适用于强反驳和弱反驳。
 *
 * 此外，如果谓词是 NOT 子句，则可以使用
 * 	A R=> NOT B 如果：						A => B
 * 这适用于断言其参数不为真的几种不同 SQL 构造，即 NOT、IS FALSE、
 * IS NOT TRUE、IS UNKNOWN，不过其中某些构造要求我们证明强蕴含。同样地，
 * 也可以使用
 * 	NOT A R=> B 如果：						B => A
 * 但这里必须小心区分强反驳与弱反驳，并相应地执行适当类型的蕴含证明
 * （分别是弱蕴含或强蕴含）。
 *
 * 其他注释与 predicate_implied_by_recurse() 相同。
 * ----------
 */
static bool
predicate_refuted_by_recurse(Node *clause, Node *predicate,
							 bool weak)
{
	PredIterInfoData clause_info;
	PredIterInfoData pred_info;
	PredClass	pclass;
	Node	   *not_arg;
	bool		result;

	/* 跳过 RestrictInfo */
	Assert(clause != NULL);
	if (IsA(clause, RestrictInfo))
		clause = (Node *) ((RestrictInfo *) clause)->clause;

	pclass = predicate_classify(predicate, &pred_info);

	switch (predicate_classify(clause, &clause_info))
	{
		case CLASS_AND:
			switch (pclass)
			{
				case CLASS_AND:

					/*
					 * 如果 A 反驳 B 的任一项，则 AND 子句 R=> AND 子句
					 *
					 * 用于处理 (x AND y) R=> ((!x OR !y) AND z)
					 */
					result = false;
					iterate_begin(pitem, predicate, pred_info)
					{
						if (predicate_refuted_by_recurse(clause, pitem,
														 weak))
						{
							result = true;
							break;
						}
					}
					iterate_end(pred_info);
					if (result)
						return result;

					/*
					 * 同时检查 A 的任一项是否反驳 B
					 *
					 * 用于处理 ((x OR y) AND z) R=> (!x AND !y)
					 */
					iterate_begin(citem, clause, clause_info)
					{
						if (predicate_refuted_by_recurse(citem, predicate,
														 weak))
						{
							result = true;
							break;
						}
					}
					iterate_end(clause_info);
					return result;

				case CLASS_OR:

					/*
					 * 如果 A 反驳 B 的每一项，则 AND 子句 R=> OR 子句
					 */
					result = true;
					iterate_begin(pitem, predicate, pred_info)
					{
						if (!predicate_refuted_by_recurse(clause, pitem,
														  weak))
						{
							result = false;
							break;
						}
					}
					iterate_end(pred_info);
					return result;

				case CLASS_ATOM:

					/*
					 * 如果 B 是 NOT 类子句，且 A => B 的参数，则 A R=> B
					 *
					 * 由于对于两种反驳类型，我们都从 A 为真这一前提出发，因此在所有情况下
					 * 都可以使用强蕴含测试。这证明了 B 的参数为真；若 B 是简单 NOT，对于
					 * 弱反驳来说这比所需条件更强，但它使我们不必关心面对的究竟是哪一种否定
					 * 子句。
					 */
					not_arg = extract_not_arg(predicate);
					if (not_arg &&
						predicate_implied_by_recurse(clause, not_arg,
													 false))
						return true;

					/*
					 * 如果 A 的任一项反驳 B，则 AND 子句 R=> 原子
					 */
					result = false;
					iterate_begin(citem, clause, clause_info)
					{
						if (predicate_refuted_by_recurse(citem, predicate,
														 weak))
						{
							result = true;
							break;
						}
					}
					iterate_end(clause_info);
					return result;
			}
			break;

		case CLASS_OR:
			switch (pclass)
			{
				case CLASS_OR:

					/*
					 * 如果 A 反驳 B 的每一项，则 OR 子句 R=> OR 子句
					 */
					result = true;
					iterate_begin(pitem, predicate, pred_info)
					{
						if (!predicate_refuted_by_recurse(clause, pitem,
														  weak))
						{
							result = false;
							break;
						}
					}
					iterate_end(pred_info);
					return result;

				case CLASS_AND:

					/*
					 * 如果 A 的每一项反驳 B 的任一项，则 OR 子句 R=> AND 子句。
					 */
					result = true;
					iterate_begin(citem, clause, clause_info)
					{
						bool		presult = false;

						iterate_begin(pitem, predicate, pred_info)
						{
							if (predicate_refuted_by_recurse(citem, pitem,
															 weak))
							{
								presult = true;
								break;
							}
						}
						iterate_end(pred_info);
						if (!presult)
						{
							result = false; /* citem 不反驳任何项 */
							break;
						}
					}
					iterate_end(clause_info);
					return result;

				case CLASS_ATOM:

					/*
					 * 如果 B 是 NOT 类子句，且 A => B 的参数，则 A R=> B
					 *
					 * 与上方 AND 子句情况的逻辑相同。
					 */
					not_arg = extract_not_arg(predicate);
					if (not_arg &&
						predicate_implied_by_recurse(clause, not_arg,
													 false))
						return true;

					/*
					 * 如果 A 的每一项反驳 B，则 OR 子句 R=> 原子
					 */
					result = true;
					iterate_begin(citem, clause, clause_info)
					{
						if (!predicate_refuted_by_recurse(citem, predicate,
														  weak))
						{
							result = false;
							break;
						}
					}
					iterate_end(clause_info);
					return result;
			}
			break;

		case CLASS_ATOM:

			/*
			 * 如果 A 是强 NOT 子句，且 B => A 的参数，则 A R=> B
			 *
			 * 由于 A 是强的，我们可以假设 A 的参数为假（而不只是非真）。如果 B 弱蕴含
			 * A 的参数，则 B 既不可能为真也不可能为 NULL，因此强反驳成立。如果 B 强蕴含
			 * A 的参数，则 B 不可能为真，因此弱反驳成立。
			 */
			not_arg = extract_strong_not_arg(clause);
			if (not_arg &&
				predicate_implied_by_recurse(predicate, not_arg,
											 !weak))
				return true;

			switch (pclass)
			{
				case CLASS_AND:

					/*
					 * 如果 A 反驳 B 的任一项，则原子 R=> AND 子句
					 */
					result = false;
					iterate_begin(pitem, predicate, pred_info)
					{
						if (predicate_refuted_by_recurse(clause, pitem,
														 weak))
						{
							result = true;
							break;
						}
					}
					iterate_end(pred_info);
					return result;

				case CLASS_OR:

					/*
					 * 如果 A 反驳 B 的每一项，则原子 R=> OR 子句
					 */
					result = true;
					iterate_begin(pitem, predicate, pred_info)
					{
						if (!predicate_refuted_by_recurse(clause, pitem,
														  weak))
						{
							result = false;
							break;
						}
					}
					iterate_end(pred_info);
					return result;

				case CLASS_ATOM:

					/*
					 * 如果 B 是 NOT 类子句，且 A => B 的参数，则 A R=> B
					 *
					 * 与上方 AND 子句情况的逻辑相同。
					 */
					not_arg = extract_not_arg(predicate);
					if (not_arg &&
						predicate_implied_by_recurse(clause, not_arg,
													 false))
						return true;

					/*
					 * 原子 R=> 原子 是基本情况
					 */
					return
						predicate_refuted_by_simple_clause((Expr *) predicate,
														   clause,
														   weak);
			}
			break;
	}

	/* 不可能到达此处 */
	elog(ERROR, "predicate_classify returned a bogus value");
	return false;
}


/*
 * predicate_classify
 * 	  将表达式节点分类为 AND 类型、OR 类型，或两者皆非（原子）。
 *
 * 如果表达式被分类为 AND 或 OR 类型，则会填充 *info，提供遍历其组成部分
 * 所需的函数。
 *
 * 此函数还负责执行 MAX_SAOP_ARRAY_SIZE 限制：如果 ScalarArrayOpExpr 的
 * 数组包含过多元素，我们直接将其分类为原子。（这会导致它被原样传递给
 * simple_clause 函数，其中大多数函数将无法证明有关它的任何结论。）注意，
 * 我们不能只在检查完 MAX_SAOP_ARRAY_SIZE 个元素后直接停止；一般而言，
 * 那样会导致错误的证明，而不只是无法证明任何结论。
 */
static PredClass
predicate_classify(Node *clause, PredIterInfo info)
{
	/* 调用方不应传入 NULL，也不应传入 RestrictInfo 子句 */
	Assert(clause != NULL);
	Assert(!IsA(clause, RestrictInfo));

	/*
	 * 如果看到 List，假设它是一个隐式 AND 列表；对于 RestrictInfo 节点列表，
	 * 这是正确的语义。
	 */
	if (IsA(clause, List))
	{
		info->startup_fn = list_startup_fn;
		info->next_fn = list_next_fn;
		info->cleanup_fn = list_cleanup_fn;
		return CLASS_AND;
	}

	/* 处理常规的 AND 和 OR 布尔子句 */
	if (is_andclause(clause))
	{
		info->startup_fn = boolexpr_startup_fn;
		info->next_fn = list_next_fn;
		info->cleanup_fn = list_cleanup_fn;
		return CLASS_AND;
	}
	if (is_orclause(clause))
	{
		info->startup_fn = boolexpr_startup_fn;
		info->next_fn = list_next_fn;
		info->cleanup_fn = list_cleanup_fn;
		return CLASS_OR;
	}

	/* 处理 ScalarArrayOpExpr */
	if (IsA(clause, ScalarArrayOpExpr))
	{
		ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) clause;
		Node	   *arraynode = (Node *) lsecond(saop->args);

		/*
		 * 我们可以将其分解为 AND 或 OR 结构，但前提是我们知道如何遍历数组元素的
		 * 表达式。如果数组操作数是非空常量或简单的 ArrayExpr，我们就可以做到。
		 */
		if (arraynode && IsA(arraynode, Const) &&
			!((Const *) arraynode)->constisnull)
		{
			ArrayType  *arrayval;
			int			nelems;

			arrayval = DatumGetArrayTypeP(((Const *) arraynode)->constvalue);
			nelems = ArrayGetNItems(ARR_NDIM(arrayval), ARR_DIMS(arrayval));
			if (nelems <= MAX_SAOP_ARRAY_SIZE)
			{
				info->startup_fn = arrayconst_startup_fn;
				info->next_fn = arrayconst_next_fn;
				info->cleanup_fn = arrayconst_cleanup_fn;
				return saop->useOr ? CLASS_OR : CLASS_AND;
			}
		}
		else if (arraynode && IsA(arraynode, ArrayExpr) &&
				 !((ArrayExpr *) arraynode)->multidims &&
				 list_length(((ArrayExpr *) arraynode)->elements) <= MAX_SAOP_ARRAY_SIZE)
		{
			info->startup_fn = arrayexpr_startup_fn;
			info->next_fn = arrayexpr_next_fn;
			info->cleanup_fn = arrayexpr_cleanup_fn;
			return saop->useOr ? CLASS_OR : CLASS_AND;
		}
	}

	/* 以上皆非，因此它是原子 */
	return CLASS_ATOM;
}

/*
 * 用于遍历常规 List 的 PredIterInfo 例程。迭代状态变量是下一个要访问的
 * ListCell。
 */
static void
list_startup_fn(Node *clause, PredIterInfo info)
{
	info->state_list = (List *) clause;
	info->state = list_head(info->state_list);
}

static Node *
list_next_fn(PredIterInfo info)
{
	ListCell   *l = (ListCell *) info->state;
	Node	   *n;

	if (l == NULL)
		return NULL;
	n = lfirst(l);
	info->state = lnext(info->state_list, l);
	return n;
}

static void
list_cleanup_fn(PredIterInfo info)
{
	/* 无需清理 */
}

/*
 * BoolExpr 需要自己的启动函数，但可以复用 list_next_fn 和 list_cleanup_fn。
 */
static void
boolexpr_startup_fn(Node *clause, PredIterInfo info)
{
	info->state_list = ((BoolExpr *) clause)->args;
	info->state = list_head(info->state_list);
}

/*
 * 用于遍历带常量数组操作数的 ScalarArrayOpExpr 的 PredIterInfo 例程。
 */
typedef struct
{
	OpExpr		opexpr;
	Const		const_expr;
	int			next_elem;
	int			num_elems;
	Datum	   *elem_values;
	bool	   *elem_nulls;
} ArrayConstIterState;

static void
arrayconst_startup_fn(Node *clause, PredIterInfo info)
{
	ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) clause;
	ArrayConstIterState *state;
	Const	   *arrayconst;
	ArrayType  *arrayval;
	int16		elmlen;
	bool		elmbyval;
	char		elmalign;

	/* 创建工作状态结构体 */
	state = palloc_object(ArrayConstIterState);
	info->state = state;

	/* 解构数组字面值 */
	arrayconst = (Const *) lsecond(saop->args);
	arrayval = DatumGetArrayTypeP(arrayconst->constvalue);
	get_typlenbyvalalign(ARR_ELEMTYPE(arrayval),
						 &elmlen, &elmbyval, &elmalign);
	deconstruct_array(arrayval,
					  ARR_ELEMTYPE(arrayval),
					  elmlen, elmbyval, elmalign,
					  &state->elem_values, &state->elem_nulls,
					  &state->num_elems);

	/* 设置一个临时 OpExpr 作为每项返回的节点 */
	state->opexpr.xpr.type = T_OpExpr;
	state->opexpr.opno = saop->opno;
	state->opexpr.opfuncid = saop->opfuncid;
	state->opexpr.opresulttype = BOOLOID;
	state->opexpr.opretset = false;
	state->opexpr.opcollid = InvalidOid;
	state->opexpr.inputcollid = saop->inputcollid;
	state->opexpr.args = list_copy(saop->args);

	/* 设置一个临时 Const 节点以保存每个元素的值 */
	state->const_expr.xpr.type = T_Const;
	state->const_expr.consttype = ARR_ELEMTYPE(arrayval);
	state->const_expr.consttypmod = -1;
	state->const_expr.constcollid = arrayconst->constcollid;
	state->const_expr.constlen = elmlen;
	state->const_expr.constbyval = elmbyval;
	lsecond(state->opexpr.args) = &state->const_expr;

	/* 初始化迭代状态 */
	state->next_elem = 0;
}

static Node *
arrayconst_next_fn(PredIterInfo info)
{
	ArrayConstIterState *state = (ArrayConstIterState *) info->state;

	if (state->next_elem >= state->num_elems)
		return NULL;
	state->const_expr.constvalue = state->elem_values[state->next_elem];
	state->const_expr.constisnull = state->elem_nulls[state->next_elem];
	state->next_elem++;
	return (Node *) &(state->opexpr);
}

static void
arrayconst_cleanup_fn(PredIterInfo info)
{
	ArrayConstIterState *state = (ArrayConstIterState *) info->state;

	pfree(state->elem_values);
	pfree(state->elem_nulls);
	list_free(state->opexpr.args);
	pfree(state);
}

/*
 * 用于遍历带一维 ArrayExpr 数组操作数的 ScalarArrayOpExpr 的 PredIterInfo 例程。
 */
typedef struct
{
	OpExpr		opexpr;
	ListCell   *next;
} ArrayExprIterState;

static void
arrayexpr_startup_fn(Node *clause, PredIterInfo info)
{
	ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) clause;
	ArrayExprIterState *state;
	ArrayExpr  *arrayexpr;

	/* 创建工作状态结构体 */
	state = palloc_object(ArrayExprIterState);
	info->state = state;

	/* 设置一个临时 OpExpr 作为每项返回的节点 */
	state->opexpr.xpr.type = T_OpExpr;
	state->opexpr.opno = saop->opno;
	state->opexpr.opfuncid = saop->opfuncid;
	state->opexpr.opresulttype = BOOLOID;
	state->opexpr.opretset = false;
	state->opexpr.opcollid = InvalidOid;
	state->opexpr.inputcollid = saop->inputcollid;
	state->opexpr.args = list_copy(saop->args);

	/* 将迭代变量初始化为 ArrayExpr 的第一个成员 */
	arrayexpr = (ArrayExpr *) lsecond(saop->args);
	info->state_list = arrayexpr->elements;
	state->next = list_head(arrayexpr->elements);
}

static Node *
arrayexpr_next_fn(PredIterInfo info)
{
	ArrayExprIterState *state = (ArrayExprIterState *) info->state;

	if (state->next == NULL)
		return NULL;
	lsecond(state->opexpr.args) = lfirst(state->next);
	state->next = lnext(info->state_list, state->next);
	return (Node *) &(state->opexpr);
}

static void
arrayexpr_cleanup_fn(PredIterInfo info)
{
	ArrayExprIterState *state = (ArrayExprIterState *) info->state;

	list_free(state->opexpr.args);
	pfree(state);
}


/*
 * predicate_implied_by_simple_clause
 * 	  对"简单子句"谓词和"简单子句"约束执行谓词蕴含测试。
 *
 * 如果能够证明蕴含关系则返回 true，否则返回 false。
 */
static bool
predicate_implied_by_simple_clause(Expr *predicate, Node *clause,
								   bool weak)
{
	/* 允许中断耗时较长的证明尝试 */
	CHECK_FOR_INTERRUPTS();

	/*
	 * 一条简单且通用的规则是子句蕴含其自身，因此我们检查它们是否满足 equal()；
	 * 这对任何类型的表达式以及两种蕴含定义都有效。（实际上，这隐含了一个假设，
	 * 即表达式中的函数都是不可变的（immutable）——但调用方已对谓词检查过这一点。）
	 */
	if (equal((Node *) predicate, clause))
		return true;

	/* 接下来是一些特定于子句类型的策略 */
	switch (nodeTag(clause))
	{
		case T_OpExpr:
			{
				OpExpr	   *op = (OpExpr *) clause;

				/*----------
				 * 对于布尔值 x，"x = TRUE" 等价于 "x"，同样 "x = FALSE" 等价于 "NOT x"。
				 * 这些情况值得检查，因为尽管我们优先将布尔比较化简为 "x" 和 "NOT x"，
				 * 但在索引条件的上下文中仍必须处理另一种形式。
				 *
				 * 同样，我们也可以检查谓词是否是与常量的布尔相等比较；但假设谓词已经过
				 * 常量折叠，目前没有已知的使用场景需要这样做。
				 * ----------
				 */
				if (op->opno == BooleanEqualOperator)
				{
					Node	   *rightop;

					Assert(list_length(op->args) == 2);
					rightop = lsecond(op->args);
					/* 也许在这里永远看不到空值 Const，但最好还是检查一下 */
					if (rightop && IsA(rightop, Const) &&
						!((Const *) rightop)->constisnull)
					{
						Node	   *leftop = linitial(op->args);

						if (DatumGetBool(((Const *) rightop)->constvalue))
						{
							/* X = true 蕴含 X */
							if (equal(predicate, leftop))
								return true;
						}
						else
						{
							/* X = false 蕴含 NOT X */
							if (is_notclause(predicate) &&
								equal(get_notclausearg(predicate), leftop))
								return true;
						}
					}
				}
			}
			break;
		default:
			break;
	}

	/* ... 以及一些特定于谓词类型的策略 */
	switch (nodeTag(predicate))
	{
		case T_NullTest:
			{
				NullTest   *predntest = (NullTest *) predicate;

				switch (predntest->nulltesttype)
				{
					case IS_NOT_NULL:

						/*
						 * 如果谓词形如 "foo IS NOT NULL"，且我们正在考虑强蕴含，那么如果子句对
						 * "foo" 是严格的（strict，即当 "foo" 为 NULL 时必定返回 false 或 NULL），
						 * 就可以得出该谓词被蕴含的结论。在这种情况下，子句为真确保了 "foo" 不为
						 * NULL。（同样，这是一个安全的结论，因为 "foo" 必须是不可变的。）不过，
						 * 这对弱蕴含不适用。此外，"row IS NOT NULL" 并不以我们考虑的这种简单
						 * 方式工作。
						 */
						if (!weak &&
							!predntest->argisrow &&
							clause_is_strict_for(clause,
												 (Node *) predntest->arg,
												 true))
							return true;
						break;
					case IS_NULL:
						break;
				}
			}
			break;
		default:
			break;
	}

	/*
	 * 最后，如果两个子句都是二元操作符表达式，我们或许能够利用系统关于操作符
	 * 的知识证明某些结论；这些证明规则封装在 operator_predicate_proof() 中。
	 */
	return operator_predicate_proof(predicate, clause, false, weak);
}

/*
 * predicate_refuted_by_simple_clause
 * 	  对"简单子句"谓词和"简单子句"约束执行谓词反驳测试。
 *
 * 如果能够证明反驳关系则返回 true，否则返回 false。
 *
 * 覆盖 IS [NOT] NULL 情况的主要动机，是为了支持使用 IS NULL/IS NOT NULL
 * 作为分区定义约束。
 */
static bool
predicate_refuted_by_simple_clause(Expr *predicate, Node *clause,
								   bool weak)
{
	/* 允许中断耗时较长的证明尝试 */
	CHECK_FOR_INTERRUPTS();

	/*
	 * 简单子句不能反驳自身，因此与蕴含情况不同，检查子句是否满足 equal()
	 * 没有帮助。
	 *
	 * 但是，relation_excluded_by_constraints() 会检查子句列表中的自相矛盾，
	 * 因此到达此处时 predicate 和 clause 实际上可能指针相等，快速排除这种
	 * 情况是值得的。
	 */
	if ((Node *) predicate == clause)
		return false;

	/* 接下来是一些特定于子句类型的策略 */
	switch (nodeTag(clause))
	{
		case T_NullTest:
			{
				NullTest   *clausentest = (NullTest *) clause;

				/* row IS NULL 并不以我们考虑的这种简单方式工作 */
				if (clausentest->argisrow)
					return false;

				switch (clausentest->nulltesttype)
				{
					case IS_NULL:
						{
							switch (nodeTag(predicate))
							{
								case T_NullTest:
									{
										NullTest   *predntest = (NullTest *) predicate;

										/*
										 * row IS NULL 并不以我们考虑的这种简单方式工作
										 */
										if (predntest->argisrow)
											return false;

										/*
										 * 至少在非行情况下，无论是强反驳还是弱反驳，foo IS NULL 都反驳
										 * foo IS NOT NULL
										 */
										if (predntest->nulltesttype == IS_NOT_NULL &&
											equal(predntest->arg, clausentest->arg))
											return true;
									}
									break;
								default:
									break;
							}

							/*
							 * foo IS NULL 弱反驳任何对 foo 严格的谓词，因为此时谓词必定返回 false
							 * 或 NULL（且由于 foo 出现在谓词中，已知它是不可变的）。
							 */
							if (weak &&
								clause_is_strict_for((Node *) predicate,
													 (Node *) clausentest->arg,
													 true))
								return true;

							return false;	/* 下方不可能成功... */
						}
						break;
					case IS_NOT_NULL:
						break;
				}
			}
			break;
		default:
			break;
	}

	/* ... 以及一些特定于谓词类型的策略 */
	switch (nodeTag(predicate))
	{
		case T_NullTest:
			{
				NullTest   *predntest = (NullTest *) predicate;

				/* row IS NULL 并不以我们考虑的这种简单方式工作 */
				if (predntest->argisrow)
					return false;

				switch (predntest->nulltesttype)
				{
					case IS_NULL:
						{
							switch (nodeTag(clause))
							{
								case T_NullTest:
									{
										NullTest   *clausentest = (NullTest *) clause;

										/*
										 * row IS NULL 并不以我们考虑的这种简单方式工作
										 */
										if (clausentest->argisrow)
											return false;

										/*
										 * 无论是强反驳还是弱反驳，foo IS NOT NULL 都反驳 foo IS NULL
										 */
										if (clausentest->nulltesttype == IS_NOT_NULL &&
											equal(clausentest->arg, predntest->arg))
											return true;
									}
									break;
								default:
									break;
							}

							/*
							 * 当谓词形如 "foo IS NULL" 时，如果子句对 "foo" 是严格的（参见蕴含情况
							 * 的注释），我们可以得出谓词被反驳的结论。这对强反驳和弱反驳都适用。
							 */
							if (clause_is_strict_for(clause,
													 (Node *) predntest->arg,
													 true))
								return true;
						}
						break;
					case IS_NOT_NULL:
						break;
				}

				return false;	/* 下方不可能成功... */
			}
			break;
		default:
			break;
	}

	/*
	 * 最后，如果两个子句都是二元操作符表达式，我们或许能够利用系统关于操作符
	 * 的知识证明某些结论。
	 */
	return operator_predicate_proof(predicate, clause, true, weak);
}


/*
 * 如果子句断言某个子句不为真，则返回该子句；否则返回 NULL。
 */
static Node *
extract_not_arg(Node *clause)
{
	if (clause == NULL)
		return NULL;
	if (IsA(clause, BoolExpr))
	{
		BoolExpr   *bexpr = (BoolExpr *) clause;

		if (bexpr->boolop == NOT_EXPR)
			return (Node *) linitial(bexpr->args);
	}
	else if (IsA(clause, BooleanTest))
	{
		BooleanTest *btest = (BooleanTest *) clause;

		if (btest->booltesttype == IS_NOT_TRUE ||
			btest->booltesttype == IS_FALSE ||
			btest->booltesttype == IS_UNKNOWN)
			return (Node *) btest->arg;
	}
	return NULL;
}

/*
 * 如果子句断言某个子句为假，则返回该子句；否则返回 NULL。
 */
static Node *
extract_strong_not_arg(Node *clause)
{
	if (clause == NULL)
		return NULL;
	if (IsA(clause, BoolExpr))
	{
		BoolExpr   *bexpr = (BoolExpr *) clause;

		if (bexpr->boolop == NOT_EXPR)
			return (Node *) linitial(bexpr->args);
	}
	else if (IsA(clause, BooleanTest))
	{
		BooleanTest *btest = (BooleanTest *) clause;

		if (btest->booltesttype == IS_FALSE)
			return (Node *) btest->arg;
	}
	return NULL;
}


/*
 * 如果假设 "subexpr" 求值为 NULL，我们能否证明 "clause" 返回 NULL（或 FALSE）？
 *
 * 在规划器的大多数地方，"严格性"指保证表达式在输入为 NULL 时输出 NULL，
 * 这主要也是我们此处寻找的性质。但是，在已知子句返回布尔值的顶层，只要能
 * 证明它在 "subexpr" 为 NULL 时不能返回 TRUE 可能就足够了。当这一较弱性质
 * 可以接受时，调用方应传入 allow_false = true。（当此函数在内部递归时，
 * 我们向下传入 allow_false = false，因为我们需要证明子表达式确实为 NULL。）
 *
 * 我们假设调用方已检查过至少有一个输入表达式是不可变的。此处的所有证明规则
 * 都涉及将 "subexpr" 匹配到 "clause" 的某一部分，因此这允许我们在不单独
 * 检查的情况下假设 "subexpr" 是不可变的。
 *
 * 基本情况是 clause 和 subexpr 满足 equal()。
 *
 * 如果 subexpr 作为 "clause" 的子表达式出现在会强制整体结果为 NULL 的位置，
 * 我们也可以报告成功。
 */
static bool
clause_is_strict_for(Node *clause, Node *subexpr, bool allow_false)
{
	ListCell   *lc;

	/* 安全性检查 */
	if (clause == NULL || subexpr == NULL)
		return false;

	/*
	 * 穿透任何 RelabelType 节点，以便能够匹配例如 varcharcol 与
	 * lower(varcharcol::text)。（一般而言，我们可以递归穿过任何保持空值性质的
	 * 不可变操作。）此处不应看到堆叠的 RelabelType。
	 */
	if (IsA(clause, RelabelType))
		clause = (Node *) ((RelabelType *) clause)->arg;
	if (IsA(subexpr, RelabelType))
		subexpr = (Node *) ((RelabelType *) subexpr)->arg;

	/* 基本情况 */
	if (equal(clause, subexpr))
		return true;

	/*
	 * 如果是一个严格的操作符或函数，那么只要有任何输入被 subexpr 强制为 NULL，
	 * 就能保证结果为 NULL。即使该操作符或函数不是不可变的也没关系，因为面对
	 * NULL 输入时它根本不会被调用。
	 */
	if (is_opclause(clause) &&
		op_strict(((OpExpr *) clause)->opno))
	{
		foreach(lc, ((OpExpr *) clause)->args)
		{
			if (clause_is_strict_for((Node *) lfirst(lc), subexpr, false))
				return true;
		}
		return false;
	}
	if (is_funcclause(clause) &&
		func_strict(((FuncExpr *) clause)->funcid))
	{
		foreach(lc, ((FuncExpr *) clause)->args)
		{
			if (clause_is_strict_for((Node *) lfirst(lc), subexpr, false))
				return true;
		}
		return false;
	}

	/*
	 * CoerceViaIO 是严格的（无论它调用的 I/O 函数是否严格）。同样地，
	 * ArrayCoerceExpr 对其数组参数是严格的（无论逐元素表达式是什么），
	 * ConvertRowtypeExpr 在行级别是严格的，CoerceToDomain 也是严格的。
	 * 这些情况值得检查，主要是因为这省去了向用户解释为什么某些类型强制转换
	 * 已知是严格的而另一些不是。
	 */
	if (IsA(clause, CoerceViaIO))
		return clause_is_strict_for((Node *) ((CoerceViaIO *) clause)->arg,
									subexpr, false);
	if (IsA(clause, ArrayCoerceExpr))
		return clause_is_strict_for((Node *) ((ArrayCoerceExpr *) clause)->arg,
									subexpr, false);
	if (IsA(clause, ConvertRowtypeExpr))
		return clause_is_strict_for((Node *) ((ConvertRowtypeExpr *) clause)->arg,
									subexpr, false);
	if (IsA(clause, CoerceToDomain))
		return clause_is_strict_for((Node *) ((CoerceToDomain *) clause)->arg,
									subexpr, false);

	/*
	 * ScalarArrayOpExpr 是一个特例。注意，只有当我们未能将 ScalarArrayOpExpr
	 * 子句解构为 AND 或 OR 树（例如它的数组元素过多）时，才会到达此处。
	 */
	if (IsA(clause, ScalarArrayOpExpr))
	{
		ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) clause;
		Node	   *scalarnode = (Node *) linitial(saop->args);
		Node	   *arraynode = (Node *) lsecond(saop->args);

		/*
		 * 如果能证明标量输入为 NULL 且操作符是严格的，那么 SAOP 的结果必定为
		 * NULL——除非数组为空。对于空数组，我们会得到 false（对于 ANY）或 true
		 * （对于 ALL）。因此，如果 allow_false = true，对于 ANY 情况证明无论如何
		 * 都能成功；否则，只有在能证明数组非空时才能完成证明。
		 */
		if (clause_is_strict_for(scalarnode, subexpr, false) &&
			op_strict(saop->opno))
		{
			int			nelems = 0;

			if (allow_false && saop->useOr)
				return true;	/* 即使数组为空也能成功 */

			if (arraynode && IsA(arraynode, Const))
			{
				Const	   *arrayconst = (Const *) arraynode;
				ArrayType  *arrval;

				/*
				 * 如果数组是常量 NULL，则可以像下方情况一样成功。
				 */
				if (arrayconst->constisnull)
					return true;

				/* 否则，我们可以计算元素个数。 */
				arrval = DatumGetArrayTypeP(arrayconst->constvalue);
				nelems = ArrayGetNItems(ARR_NDIM(arrval), ARR_DIMS(arrval));
			}
			else if (arraynode && IsA(arraynode, ArrayExpr) &&
					 !((ArrayExpr *) arraynode)->multidims)
			{
				/*
				 * 如果输入是非多维的 ARRAY[] 表达式，我们也可以可靠地计算数组元素个数。
				 */
				nelems = list_length(((ArrayExpr *) arraynode)->elements);
			}

			/* 如果数组确定非空，则证明成功 */
			if (nelems > 0)
				return true;
		}

		/*
		 * 如果能证明数组输入为 NULL，则在所有情况下证明都成功，因为面对 NULL 数组
		 * 时 ScalarArrayOpExpr 始终返回 NULL。否则，此处处理结束。
		 */
		return clause_is_strict_for(arraynode, subexpr, false);
	}

	/*
	 * 递归深入表达式时，可能会遇到 NULL 常量。无论它是否匹配 subexpr，
	 * 它无疑都是 NULL。
	 */
	if (IsA(clause, Const))
		return ((Const *) clause)->constisnull;

	return false;
}


/*
 * 为索引操作符（"cmptypes"）定义"操作符蕴含表"，并为反驳定义类似的表格。
 *
 * 索引定义的行比较编号（参见 access/cmptype.h）为：
 * 		1 <		2 <=	3 =		4 >=	5 >		6 <>
 * 此外我们用 6 表示 <>。<> 不是 B-树可索引的操作符，但此处假设如果 B-树
 * 操作符族的相等操作符存在否定子操作符，则该否定子对于该操作符族的行为与 <>
 * 一致。（这一约定也为 get_op_index_interpretation() 所知。）
 *
 * RC_implies_table[] 和 RC_refutes_table[] 用于拥有两个相同子表达式、
 * 并希望判断一个操作符表达式是否蕴含或反驳另一个操作符表达式的情况。即，
 * 如果对于相同的两个（不可变）子表达式，"clause" 是 EXPR1 clause_op EXPR2
 * 且 "predicate" 是 EXPR1 pred_op EXPR2：
 * 		RC_implies_table[clause_op-1][pred_op-1]
 * 			若子句蕴含谓词，则为 true
 * 		RC_refutes_table[clause_op-1][pred_op-1]
 * 			若子句反驳谓词，则为 true
 * 其中 clause_op 和 pred_op 是同一操作符族中的 cmptype 编号（从 1 到 6）。
 * 例如，"x < y" 蕴含 "x <= y" 并反驳 "x > y"。
 *
 * RC_implic_table[] 和 RC_refute_table[] 用于需要比较两个常量的情况。
 *
 * 		test_op = RC_implic_table[clause_op-1][pred_op-1]
 *
 * （其中 test_op、clause_op 和 pred_op 是索引操作符的 cmptype，范围 1 到 6）
 * 的含义如下：
 *
 * 	 如果对于某个 EXPR，已知 "EXPR clause_op CONST1" 为真，且想要确定
 * 	 "EXPR pred_op CONST2" 是否也必定为真，则可以用 "CONST2 test_op CONST1"
 * 	 作为测试。如果该测试返回 true，则谓词表达式必定为真；如果返回 false，
 * 	 则谓词表达式可能为假。
 *
 * 例如，如果子句是 "Quantity > 10" 且谓词是 "Quantity > 5"，则我们测试
 * "5 <= 10"，结果为 true，因此子句蕴含谓词。
 *
 * 类似地，RC_refute_table 表项的含义是：
 *
 * 	 如果对于某个 EXPR，已知 "EXPR clause_op CONST1" 为真，且想要确定
 * 	 "EXPR pred_op CONST2" 是否必定为假，则可以用 "CONST2 test_op CONST1"
 * 	 作为测试。如果该测试返回 true，则谓词表达式必定为假；如果返回 false，
 * 	 则谓词表达式可能为真。
 *
 * 例如，如果子句是 "Quantity > 10" 且谓词是 "Quantity < 5"，则我们测试
 * "5 <= 10"，结果为 true，因此子句反驳谓词。
 *
 * test_op == 0 的表项表示无法确定蕴含关系。
 */

#define RCLT COMPARE_LT
#define RCLE COMPARE_LE
#define RCEQ COMPARE_EQ
#define RCGE COMPARE_GE
#define RCGT COMPARE_GT
#define RCNE COMPARE_NE

/* 我们用 "none" 表示 0/false，以使表格对齐美观 */
#define none 0

static const bool RC_implies_table[6][6] = {
/*
 * 			谓词操作符：
 * 	 LT    LE	 EQ    GE	 GT    NE
 */
	{true, true, none, none, none, true},	/* LT */
	{none, true, none, none, none, none},	/* LE */
	{none, true, true, true, none, none},	/* EQ */
	{none, none, none, true, none, none},	/* GE */
	{none, none, none, true, true, true},	/* GT */
	{none, none, none, none, none, true}	/* NE */
};

static const bool RC_refutes_table[6][6] = {
/*
 * 			谓词操作符：
 * 	 LT    LE	 EQ    GE	 GT    NE
 */
	{none, none, true, true, true, none},	/* LT */
	{none, none, none, none, true, none},	/* LE */
	{true, none, none, none, true, true},	/* EQ */
	{true, none, none, none, none, none},	/* GE */
	{true, true, true, none, none, none},	/* GT */
	{none, none, true, none, none, none}	/* NE */
};

static const CompareType RC_implic_table[6][6] = {
/*
 * 			谓词操作符：
 * 	 LT    LE	 EQ    GE	 GT    NE
 */
	{RCGE, RCGE, none, none, none, RCGE},	/* LT */
	{RCGT, RCGE, none, none, none, RCGT},	/* LE */
	{RCGT, RCGE, RCEQ, RCLE, RCLT, RCNE},	/* EQ */
	{none, none, none, RCLE, RCLT, RCLT},	/* GE */
	{none, none, none, RCLE, RCLE, RCLE},	/* GT */
	{none, none, none, none, none, RCEQ}	/* NE */
};

static const CompareType RC_refute_table[6][6] = {
/*
 * 			谓词操作符：
 * 	 LT    LE	 EQ    GE	 GT    NE
 */
	{none, none, RCGE, RCGE, RCGE, none},	/* LT */
	{none, none, RCGT, RCGT, RCGE, none},	/* LE */
	{RCLE, RCLT, RCNE, RCGT, RCGE, RCEQ},	/* EQ */
	{RCLE, RCLT, RCLT, none, none, none},	/* GE */
	{RCLE, RCLE, RCLE, none, none, none},	/* GT */
	{none, none, RCEQ, none, none, none}	/* NE */
};


/*
 * operator_predicate_proof
 * 	  当谓词和约束都是使用相关操作符和相同输入表达式的操作符子句时，
 * 	  对"简单子句"谓词和"简单子句"约束执行谓词蕴含或反驳测试。
 *
 * 当 refute_it == false 时，我们希望证明谓词为真；当 refute_it == true 时，
 * 我们希望证明谓词为假。（公共代码足够多，适合在一个例程中处理这两种情况。）
 * 如果能够完成证明则返回 true，无法证明则返回 false。
 *
 * 这里大多无需区分强与弱的蕴含/反驳。这依赖如下假设：一对相关操作符
 * （即交换子、否定子或同一 B-树操作符族中的成员）对相同输入不会返回一个
 * NULL 和一个非 NULL。那么，对于以子句为真作为前提的证明类型，谓词操作符
 * 也不可能返回 NULL，因此我们试图做的究竟是强证明还是弱证明无关紧要。对于
 * 弱蕴含，子句操作符可能返回 NULL，但那样谓词操作符也会返回 NULL，因此
 * 弱蕴含依然成立。这一论证不适用于考虑两个不同常量值的情况，因为那时传给
 * 操作符的输入并不相同。但我们只对 B-树操作符支持这种情况，对于它们可以
 * 假设所有非 NULL 输入都会产生非 NULL 输出，因此考虑哪两个非 NULL 常量
 * 无关紧要。如果任一常量为 NULL，我们就必须更仔细地思考，不过有时证明
 * 仍能成立，如下所述。
 *
 * 我们可以对以下几种表达式形式进行证明（此处 "foo" 和 "bar" 表示按 equal()
 * 判断相同的子表达式）：
 * 	如果 op1 是 op2 的否定子，"foo op1 bar" 反驳 "foo op2 bar"
 * 	如果 op1 是 op2 的交换子，"foo op1 bar" 蕴含 "bar op2 foo"
 * 	如果 op1 是 op2 交换子的否定子，"foo op1 bar" 反驳 "bar op2 foo"
 * 	"foo op1 bar" 可基于 B-树语义蕴含/反驳 "foo op2 bar"
 * 	"foo op1 bar" 可基于 B-树语义蕴含/反驳 "bar op2 foo"
 * 	"foo op1 const1" 可基于 B-树语义蕴含/反驳 "foo op2 const2"
 *
 * 对于后三种情况，op1 和 op2 必须是同一 B-树操作符族的成员。当两个子表达式
 * 相同时，思路是：例如 x < y 蕴含 x <= y，这与 x 和 y 具体是什么无关。
 * 如果将两个不同的常量与同一表达式 foo 比较，我们就必须执行两个常量值之间
 * 的比较以确定结果；例如，若 c1 <= c2，则 foo < c1 蕴含 foo < c2。我们假设
 * 只要比较操作符是不可变的（immutable），在规划期比较常量就是安全的。
 *
 * 注意：所有操作符和子表达式都必须是不可变的，证明才是安全的。我们假设
 * 谓词表达式完全不可变，因此此处无需对子表达式做显式检查，但在某些情况下
 * 需要对操作符的不可变性做额外检查。特别是，B-树操作符族可能包含仅是
 * stable 的跨类型操作符，我们不敢用它们进行推导。
 */
static bool
operator_predicate_proof(Expr *predicate, Node *clause,
						 bool refute_it, bool weak)
{
	OpExpr	   *pred_opexpr,
			   *clause_opexpr;
	Oid			pred_collation,
				clause_collation;
	Oid			pred_op,
				clause_op,
				test_op;
	Node	   *pred_leftop,
			   *pred_rightop,
			   *clause_leftop,
			   *clause_rightop;
	Const	   *pred_const,
			   *clause_const;
	Expr	   *test_expr;
	ExprState  *test_exprstate;
	Datum		test_result;
	bool		isNull;
	EState	   *estate;
	MemoryContext oldcontext;

	/*
	 * 两个表达式都必须是二元操作符子句，否则无能为力。
	 *
	 * 注意：未来我们或许可以将此逻辑扩展到其他基于操作符的构造，例如
	 * DistinctExpr。但规划器通常对 DistinctExpr 并不算聪明，如果想改进那一点，
	 * 此处大概不是第一个需要修改的地方。
	 */
	if (!is_opclause(predicate))
		return false;
	pred_opexpr = (OpExpr *) predicate;
	if (list_length(pred_opexpr->args) != 2)
		return false;
	if (!is_opclause(clause))
		return false;
	clause_opexpr = (OpExpr *) clause;
	if (list_length(clause_opexpr->args) != 2)
		return false;

	/*
	 * 如果它们标记有不同的排序规则，我们就无能为力。这是一个低开销检查，
	 * 因此尽早把它排除掉。
	 */
	pred_collation = pred_opexpr->inputcollid;
	clause_collation = clause_opexpr->inputcollid;
	if (pred_collation != clause_collation)
		return false;

	/* 现在也取出操作符 OID。下文可能会交换它们。 */
	pred_op = pred_opexpr->opno;
	clause_op = clause_opexpr->opno;

	/*
	 * 我们必须至少匹配上一对输入表达式。
	 */
	pred_leftop = (Node *) linitial(pred_opexpr->args);
	pred_rightop = (Node *) lsecond(pred_opexpr->args);
	clause_leftop = (Node *) linitial(clause_opexpr->args);
	clause_rightop = (Node *) lsecond(clause_opexpr->args);

	if (equal(pred_leftop, clause_leftop))
	{
		if (equal(pred_rightop, clause_rightop))
		{
			/* 形式为 x op1 y 和 x op2 y */
			return operator_same_subexprs_proof(pred_op, clause_op, refute_it);
		}
		else
		{
			/* 除非右侧操作数都是 Const，否则失败 */
			if (pred_rightop == NULL || !IsA(pred_rightop, Const))
				return false;
			pred_const = (Const *) pred_rightop;
			if (clause_rightop == NULL || !IsA(clause_rightop, Const))
				return false;
			clause_const = (Const *) clause_rightop;
		}
	}
	else if (equal(pred_rightop, clause_rightop))
	{
		/* 除非左侧操作数都是 Const，否则失败 */
		if (pred_leftop == NULL || !IsA(pred_leftop, Const))
			return false;
		pred_const = (Const *) pred_leftop;
		if (clause_leftop == NULL || !IsA(clause_leftop, Const))
			return false;
		clause_const = (Const *) clause_leftop;
		/* 交换两个操作符，以便可以假设 Const 在右侧 */
		pred_op = get_commutator(pred_op);
		if (!OidIsValid(pred_op))
			return false;
		clause_op = get_commutator(clause_op);
		if (!OidIsValid(clause_op))
			return false;
	}
	else if (equal(pred_leftop, clause_rightop))
	{
		if (equal(pred_rightop, clause_leftop))
		{
			/* 形式为 x op1 y 和 y op2 x */
			/* 交换 pred_op，以便将其当作直接匹配处理 */
			pred_op = get_commutator(pred_op);
			if (!OidIsValid(pred_op))
				return false;
			return operator_same_subexprs_proof(pred_op, clause_op, refute_it);
		}
		else
		{
			/* 除非 pred_rightop/clause_leftop 都是 Const，否则失败 */
			if (pred_rightop == NULL || !IsA(pred_rightop, Const))
				return false;
			pred_const = (Const *) pred_rightop;
			if (clause_leftop == NULL || !IsA(clause_leftop, Const))
				return false;
			clause_const = (Const *) clause_leftop;
			/* 交换 clause_op，以便可以假设 Const 在右侧 */
			clause_op = get_commutator(clause_op);
			if (!OidIsValid(clause_op))
				return false;
		}
	}
	else if (equal(pred_rightop, clause_leftop))
	{
		/* 除非 pred_leftop/clause_rightop 都是 Const，否则失败 */
		if (pred_leftop == NULL || !IsA(pred_leftop, Const))
			return false;
		pred_const = (Const *) pred_leftop;
		if (clause_rightop == NULL || !IsA(clause_rightop, Const))
			return false;
		clause_const = (Const *) clause_rightop;
		/* 交换 pred_op，以便可以假设 Const 在右侧 */
		pred_op = get_commutator(pred_op);
		if (!OidIsValid(pred_op))
			return false;
	}
	else
	{
		/* 未能匹配任何子表达式，因此放弃 */
		return false;
	}

	/*
	 * 我们有两个相同的子表达式，以及两个不相同但都是 Const 的子表达式；
	 * 并且在必要时已交换操作符，使 Const 位于右侧。我们需要比较这两个 Const
	 * 的值。如果其中任一为 NULL，就无法比较，因此证明通常失败……但在某些情况
	 * 下仍可宣告成功。
	 */
	if (clause_const->constisnull)
	{
		/* 如果 clause_op 不严格，则无法证明任何结论 */
		if (!op_strict(clause_op))
			return false;

		/*
		 * 此时已知子句返回 NULL。对于假设子句为真的证明类型，这意味着证明空洞
		 * 成立（又称"假蕴含一切"）。这涵盖了除弱蕴含之外的所有证明类型。
		 */
		if (!(weak && !refute_it))
			return true;

		/*
		 * 对于弱蕴含，如果谓词也可被证明为 NULL，证明仍有可能成功。在那种情况下，
		 * 我们得到 NULL => NULL，这对该证明类型是有效的。
		 */
		if (pred_const->constisnull && op_strict(pred_op))
			return true;
		/* 否则证明失败 */
		return false;
	}
	if (pred_const->constisnull)
	{
		/*
		 * 如果 pred_op 是严格的，我们知道谓词返回 NULL，这意味着对于弱蕴含或弱反驳
		 * 证明都成立。
		 */
		if (weak && op_strict(pred_op))
			return true;
		/* 否则证明失败 */
		return false;
	}

	/*
	 * 使用系统目录和操作符蕴含表查找常量比较操作符。
	 */
	test_op = get_btree_test_op(pred_op, clause_op, refute_it);

	if (!OidIsValid(test_op))
	{
		/* 未能找到合适的比较操作符 */
		return false;
	}

	/*
	 * 对测试求值。为此我们需要一个 EState。
	 */
	estate = CreateExecutorState();

	/* 我们可以使用 estate 的工作内存上下文以避免内存泄漏。 */
	oldcontext = MemoryContextSwitchTo(estate->es_query_cxt);

	/* 构建表达式树 */
	test_expr = make_opclause(test_op,
							  BOOLOID,
							  false,
							  (Expr *) pred_const,
							  (Expr *) clause_const,
							  InvalidOid,
							  pred_collation);

	/* 填入 opfuncid */
	fix_opfuncids((Node *) test_expr);

	/* 为其执行做准备 */
	test_exprstate = ExecInitExpr(test_expr, NULL);

	/* 并执行它。 */
	test_result = ExecEvalExprSwitchContext(test_exprstate,
											GetPerTupleExprContext(estate),
											&isNull);

	/* 切回外层内存上下文 */
	MemoryContextSwitchTo(oldcontext);

	/* 释放刚才创建的所有临时对象 */
	FreeExecutorState(estate);

	if (isNull)
	{
		/* 将空值结果视为未能证明……不过这有点可疑…… */
		elog(DEBUG2, "null predicate test result");
		return false;
	}
	return DatumGetBool(test_result);
}


/*
 * operator_same_subexprs_proof
 * 	  假设 EXPR1 clause_op EXPR2 为真，尝试证明或反驳 EXPR1 pred_op EXPR2。
 *
 * 如果能够完成证明则返回 true，无法证明则返回 false。
 */
static bool
operator_same_subexprs_proof(Oid pred_op, Oid clause_op, bool refute_it)
{
	/*
	 * 一条简单且通用的规则是：如果 clause_op 和 pred_op 相同则谓词得证，
	 * 如果它们互为否定子则谓词被反驳。我们无需检查不可变性，因为已知 pred_op
	 * 是不可变的。（实际上，此时我们可能持有已知不可变的 pred_op 的交换子，
	 * 但那当然也应当是不可变的。同样，我们也不必担心 pred_op 的否定子是否
	 * 不可变。）
	 *
	 * 注意：如果实际输入就是 EXPR1 clause_op EXPR2 和 EXPR1 pred_op EXPR2，
	 * "相同"的情况不会到达此处，因为 predicate_implied_by_simple_clause 中的
	 * 整体表达式相等测试早已捕获了它。但在交换 pred_op 之后，我们可能会遇到
	 * 相同的操作符。
	 */
	if (refute_it)
	{
		if (get_negator(pred_op) == clause_op)
			return true;
	}
	else
	{
		if (pred_op == clause_op)
			return true;
	}

	/*
	 * 否则，尝试通过某个 B-树操作符族找出两个操作符之间的关系，看能否确定
	 * 蕴含关系。
	 */
	return operator_same_subexprs_lookup(pred_op, clause_op, refute_it);
}


/*
 * 我们使用旁路查找表来缓存 B-树证明操作符查找的结果，因为实际查找代价
 * 相当高，而且对于任意给定的操作符对，结果不会改变（至少只要 pg_amop
 * 不变）。单个哈希项同时存储给定操作符对的蕴含和反驳结果；但请注意，
 * 目前我们可能只确定了其中一组结果。
 */
typedef struct OprProofCacheKey
{
	Oid			pred_op;		/* 谓词操作符 */
	Oid			clause_op;		/* 子句操作符 */
} OprProofCacheKey;

typedef struct OprProofCacheEntry
{
	/* 哈希查找键必须位于首位 */
	OprProofCacheKey key;

	bool		have_implic;	/* 是否已知蕴含结果？ */
	bool		have_refute;	/* 是否已知反驳结果？ */
	bool		same_subexprs_implies;	/* X clause_op Y 是否蕴含 X pred_op Y？ */
	bool		same_subexprs_refutes;	/* X clause_op Y 是否反驳 X pred_op Y？ */
	Oid			implic_test_op; /* 测试操作符的 OID；如果没有则为 0 */
	Oid			refute_test_op; /* 测试操作符的 OID；如果没有则为 0 */
} OprProofCacheEntry;

static HTAB *OprProofCacheHash = NULL;


/*
 * lookup_proof_cache
 * 	  获取并在必要时填充对应的缓存条目。
 */
static OprProofCacheEntry *
lookup_proof_cache(Oid pred_op, Oid clause_op, bool refute_it)
{
	OprProofCacheKey key;
	OprProofCacheEntry *cache_entry;
	bool		cfound;
	bool		same_subexprs = false;
	Oid			test_op = InvalidOid;
	bool		found = false;
	List	   *pred_op_infos,
			   *clause_op_infos;
	ListCell   *lcp,
			   *lcc;

	/*
	 * 为这对操作符查找或创建缓存条目。
	 */
	if (OprProofCacheHash == NULL)
	{
		/* 首次调用：初始化哈希表 */
		HASHCTL		ctl;

		ctl.keysize = sizeof(OprProofCacheKey);
		ctl.entrysize = sizeof(OprProofCacheEntry);
		OprProofCacheHash = hash_create("Btree proof lookup cache", 256,
										&ctl, HASH_ELEM | HASH_BLOBS);

		/* 注册回调，在 pg_amop 变更时刷新缓存 */
		CacheRegisterSyscacheCallback(AMOPOPID,
									  InvalidateOprProofCacheCallBack,
									  (Datum) 0);
	}

	key.pred_op = pred_op;
	key.clause_op = clause_op;
	cache_entry = (OprProofCacheEntry *) hash_search(OprProofCacheHash,
													 &key,
													 HASH_ENTER, &cfound);
	if (!cfound)
	{
		/* 新建缓存条目，将其设为无效 */
		cache_entry->have_implic = false;
		cache_entry->have_refute = false;
	}
	else
	{
		/* 已有缓存条目，检查是否已获知答案 */
		if (refute_it ? cache_entry->have_refute : cache_entry->have_implic)
			return cache_entry;
	}

	/*
	 * 尝试查找包含给定两个操作符的 B-树操作符族。
	 *
	 * 我们必须找到一个同时包含这两个操作符的 B-树操作符族，否则无法确定
	 * 蕴含关系。此外，该操作符族必须包含一个接收这两个操作符右侧数据类型的
	 * 合适测试操作符。
	 *
	 * 如果存在多个匹配的操作符族，假设我们可以使用其中任意一个来确定这两个
	 * 操作符的逻辑关系以及对应的正确测试操作符。这对任何逻辑一致的操作符族
	 * 都应当成立。
	 *
	 * 注意：即使某个操作符族缺乏可用的测试操作符，我们也能从该操作符族确定
	 * 同子表达式情况下的操作符关系。这在跨类型比较操作符集合不完整的情况下
	 * 可能会发生。
	 */
	clause_op_infos = get_op_index_interpretation(clause_op);
	if (clause_op_infos)
		pred_op_infos = get_op_index_interpretation(pred_op);
	else						/* 没有必要继续查找 */
		pred_op_infos = NIL;

	foreach(lcp, pred_op_infos)
	{
		OpIndexInterpretation *pred_op_info = lfirst(lcp);
		Oid			opfamily_id = pred_op_info->opfamily_id;

		foreach(lcc, clause_op_infos)
		{
			OpIndexInterpretation *clause_op_info = lfirst(lcc);
			CompareType pred_cmptype,
						clause_cmptype,
						test_cmptype;

			/* 必须在同一操作符族中找到它们 */
			if (opfamily_id != clause_op_info->opfamily_id)
				continue;
			/* 左侧类型应当匹配 */
			Assert(clause_op_info->oplefttype == pred_op_info->oplefttype);

			pred_cmptype = pred_op_info->cmptype;
			clause_cmptype = clause_op_info->cmptype;

			/*
			 * 检查能否根据这两个操作符在该操作符族中的关系，为同子表达式情况完成证明。
			 */
			if (refute_it)
				same_subexprs |= RC_refutes_table[clause_cmptype - 1][pred_cmptype - 1];
			else
				same_subexprs |= RC_implies_table[clause_cmptype - 1][pred_cmptype - 1];

			/*
			 * 在蕴含表中查找"测试" cmptype 编号
			 */
			if (refute_it)
				test_cmptype = RC_refute_table[clause_cmptype - 1][pred_cmptype - 1];
			else
				test_cmptype = RC_implic_table[clause_cmptype - 1][pred_cmptype - 1];

			if (test_cmptype == 0)
			{
				/* 无法使用此解释确定蕴含关系 */
				continue;
			}

			/*
			 * 查看操作符族是否包含对应于该测试 cmptype 和数据类型的操作符。
			 */
			if (test_cmptype == RCNE)
			{
				test_op = get_opfamily_member_for_cmptype(opfamily_id,
														  pred_op_info->oprighttype,
														  clause_op_info->oprighttype,
														  COMPARE_EQ);
				if (OidIsValid(test_op))
					test_op = get_negator(test_op);
			}
			else
			{
				test_op = get_opfamily_member_for_cmptype(opfamily_id,
														  pred_op_info->oprighttype,
														  clause_op_info->oprighttype,
														  test_cmptype);
			}

			if (!OidIsValid(test_op))
				continue;

			/*
			 * 最后一项检查：test_op 必须是不可变的（immutable）。
			 *
			 * 注意，我们只要求 test_op 是不可变的，而不要求原始的 clause_op 是不可变的。
			 * （假定调用方已检查过 pred_op 是不可变的。）本质上，我们假设即使操作符族
			 * 包含仅是 stable 的操作符，该操作符族也是一致的。
			 */
			if (op_volatile(test_op) == PROVOLATILE_IMMUTABLE)
			{
				found = true;
				break;
			}
		}

		if (found)
			break;
	}

	list_free_deep(pred_op_infos);
	list_free_deep(clause_op_infos);

	if (!found)
	{
		/* 未能找到合适的比较操作符 */
		test_op = InvalidOid;
	}

	/*
	 * 如果我们认为自己能够证明同子表达式情况的某些结论，在完全采信之前先检查
	 * 确保 clause_op 是不可变的。（通常，如果 pred_op 是不可变的，clause_op
	 * 也会是不可变的，但并不完全清楚这在所有情况下都必然成立，因此检查一下。）
	 */
	if (same_subexprs &&
		op_volatile(clause_op) != PROVOLATILE_IMMUTABLE)
		same_subexprs = false;

	/* 缓存结果，无论正反 */
	if (refute_it)
	{
		cache_entry->refute_test_op = test_op;
		cache_entry->same_subexprs_refutes = same_subexprs;
		cache_entry->have_refute = true;
	}
	else
	{
		cache_entry->implic_test_op = test_op;
		cache_entry->same_subexprs_implies = same_subexprs;
		cache_entry->have_implic = true;
	}

	return cache_entry;
}

/*
 * operator_same_subexprs_lookup
 * 	  用于查找同子表达式情况缓存答案的便捷子例程。
 */
static bool
operator_same_subexprs_lookup(Oid pred_op, Oid clause_op, bool refute_it)
{
	OprProofCacheEntry *cache_entry;

	cache_entry = lookup_proof_cache(pred_op, clause_op, refute_it);
	if (refute_it)
		return cache_entry->same_subexprs_refutes;
	else
		return cache_entry->same_subexprs_implies;
}

/*
 * get_btree_test_op
 * 	  识别涉及常量比较的 B-树操作符证明或反驳所需的比较操作符。
 *
 * 给定子句 "var clause_op const1" 为真，我们试图证明或反驳谓词
 * "var pred_op const2"。两个操作符的身份足以确定用哪一个操作符（如果有）
 * 将 const2 与 const1 进行比较。
 *
 * 返回要使用的操作符 OID；如果无法证明，则返回 InvalidOid。
 */
static Oid
get_btree_test_op(Oid pred_op, Oid clause_op, bool refute_it)
{
	OprProofCacheEntry *cache_entry;

	cache_entry = lookup_proof_cache(pred_op, clause_op, refute_it);
	if (refute_it)
		return cache_entry->refute_test_op;
	else
		return cache_entry->implic_test_op;
}


/*
 * pg_amop 失效事件的回调
 */
static void
InvalidateOprProofCacheCallBack(Datum arg, SysCacheIdentifier cacheid,
								uint32 hashvalue)
{
	HASH_SEQ_STATUS status;
	OprProofCacheEntry *hentry;

	Assert(OprProofCacheHash != NULL);

	/* 目前我们只是重置所有条目；很难做得更聪明…… */
	hash_seq_init(&status, OprProofCacheHash);

	while ((hentry = (OprProofCacheEntry *) hash_seq_search(&status)) != NULL)
	{
		hentry->have_implic = false;
		hentry->have_refute = false;
	}
}
