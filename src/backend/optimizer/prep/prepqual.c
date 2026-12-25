/*-------------------------------------------------------------------------
 *
 * prepqual.c
 * 	  预处理过滤条件表达式的例程
 *
 *
 * 虽然解析器会从简单的 AND 或 OR 子句序列生成展平的（N 参数）AND/OR 树，
 * 但如果输入括号嵌套奇特，仍可能在某个 AND 子句正下方直接出现另一个 AND，
 * 或在 OR 下方出现 OR。此外，规则展开和子查询展平也可能产生此类解析树。
 * 规划器希望展平所有这类情况，以确保一致的优化行为。
 *
 * 此前本模块负责执行初始展平，但现在我们将这项工作交给
 * eval_const_expressions，因为它无论如何都必须对表达式树进行一次完整遍历。
 * 取而代之，我们只需确保自己的操作保持 AND/OR 展平性。pull_ands() 和
 * pull_ors() 用于在可能引入嵌套 AND/OR 的局部变换之后维持 AND/OR 树的
 * 展平性。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/prep/prepqual.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/optimizer.h"
#include "utils/lsyscache.h"


static List *pull_ands(List *andlist);
static List *pull_ors(List *orlist);
static Expr *find_duplicate_ors(Expr *qual, bool is_check);
static Expr *process_duplicate_ors(List *orlist);


/*
 * negate_clause
 * 	  对布尔表达式取反。
 *
 * 输入是要取反的子句（例如 NOT 子句的参数）。返回一个与给定子句取反结果
 * 等价的新子句。
 *
 * 虽然此函数可以单独调用，但它主要用作 eval_const_expressions() 的辅助
 * 函数，这一上下文驱动了若干设计决策。特别是，如果输入已经是 AND/OR
 * 展平的，我们必须保持该性质。在我们能够假设更低层对
 * eval_const_expressions 的调用已经简化了输入子句的情况下，我们也不再
 * 费力递归。
 *
 * 本函数与简单的 make_notclause() 的区别在于，它会尝试通过逻辑简化来消除
 * NOT 节点。如果能完全消除 NOT 节点，显然总是有利的。然而，使用德摩根
 * 定律可能会导致 NOT 节点变多而不是变少。即便如此我们仍无条件应用它，
 * 因为在 WHERE 子句中尽量暴露顶层 AND/OR 结构非常重要。此外，消除中间的
 * NOT 可能让我们把原本无法展平的两层 AND 或 OR 展平到一起。最后，这样做
 * 的动机之一是确保逻辑上等价的表达式在物理上会被判定为 equal()，因此我们
 * 应当始终应用相同的变换。
 */
Node *
negate_clause(Node *node)
{
	if (node == NULL)			/* 不应该发生 */
		elog(ERROR, "can't negate an empty subexpression");
	switch (nodeTag(node))
	{
		case T_Const:
			{
				Const	   *c = (Const *) node;

				/* NOT NULL 仍然是 NULL */
				if (c->constisnull)
					return makeBoolConst(false, true);
				/* 否则相当简单 */
				return makeBoolConst(!DatumGetBool(c->constvalue), false);
			}
			break;
		case T_OpExpr:
			{
				/*
				 * 如果可能，对操作符取反：(NOT (< A B)) => (>= A B)
				 */
				OpExpr	   *opexpr = (OpExpr *) node;
				Oid			negator = get_negator(opexpr->opno);

				if (negator)
				{
					OpExpr	   *newopexpr = makeNode(OpExpr);

					newopexpr->opno = negator;
					newopexpr->opfuncid = InvalidOid;
					newopexpr->opresulttype = opexpr->opresulttype;
					newopexpr->opretset = opexpr->opretset;
					newopexpr->opcollid = opexpr->opcollid;
					newopexpr->inputcollid = opexpr->inputcollid;
					newopexpr->args = opexpr->args;
					newopexpr->location = opexpr->location;
					return (Node *) newopexpr;
				}
			}
			break;
		case T_ScalarArrayOpExpr:
			{
				/*
				 * 如果 ScalarArrayOpExpr 的操作符有取反操作符，则对其取反；例如
				 * x = ANY (list) 变为 x <> ALL (list)
				 */
				ScalarArrayOpExpr *saopexpr = (ScalarArrayOpExpr *) node;
				Oid			negator = get_negator(saopexpr->opno);

				if (negator)
				{
					ScalarArrayOpExpr *newopexpr = makeNode(ScalarArrayOpExpr);

					newopexpr->opno = negator;
					newopexpr->opfuncid = InvalidOid;
					newopexpr->hashfuncid = InvalidOid;
					newopexpr->negfuncid = InvalidOid;
					newopexpr->useOr = !saopexpr->useOr;
					newopexpr->inputcollid = saopexpr->inputcollid;
					newopexpr->args = saopexpr->args;
					newopexpr->location = saopexpr->location;
					return (Node *) newopexpr;
				}
			}
			break;
		case T_BoolExpr:
			{
				BoolExpr   *expr = (BoolExpr *) node;

				switch (expr->boolop)
				{
						/*--------------------
						 * 应用德摩根定律：
						 * 		(NOT (AND A B)) => (OR (NOT A) (NOT B))
						 * 		(NOT (OR A B))	=> (AND (NOT A) (NOT B))
						 * 即交换 AND 与 OR 并对每个子句取反。
						 *
						 * 如果输入已经是 AND/OR 展平的，且没有任何 NOT 直接位于 AND 或 OR 上方，
						 * 此变换会保持这些性质。例如，如果给定 AND 子句没有任何直接子节点是 AND
						 * 或位于 OR 上方的 NOT，那么对 negate_clause() 的递归调用不可能返回任何
						 * OR 子句。因此我们在构建新的 OR 子句前无需调用 pull_ors()。OR 情况同理。
						 * --------------------
						 */
					case AND_EXPR:
						{
							List	   *nargs = NIL;
							ListCell   *lc;

							foreach(lc, expr->args)
							{
								nargs = lappend(nargs,
												negate_clause(lfirst(lc)));
							}
							return (Node *) make_orclause(nargs);
						}
						break;
					case OR_EXPR:
						{
							List	   *nargs = NIL;
							ListCell   *lc;

							foreach(lc, expr->args)
							{
								nargs = lappend(nargs,
												negate_clause(lfirst(lc)));
							}
							return (Node *) make_andclause(nargs);
						}
						break;
					case NOT_EXPR:

						/*
						 * NOT 下方的 NOT：二者抵消。我们假设输入已经被简化，因此无需递归。
						 */
						return (Node *) linitial(expr->args);
					default:
						elog(ERROR, "unrecognized boolop: %d",
							 (int) expr->boolop);
						break;
				}
			}
			break;
		case T_NullTest:
			{
				NullTest   *expr = (NullTest *) node;

				/*
				 * 在行类型情况下，两种 NullTest 并非逻辑上的互逆操作，因此我们无法简化。
				 * 但对于标量数据类型它是可行的。
				 */
				if (!expr->argisrow)
				{
					NullTest   *newexpr = makeNode(NullTest);

					newexpr->arg = expr->arg;
					newexpr->nulltesttype = (expr->nulltesttype == IS_NULL ?
											 IS_NOT_NULL : IS_NULL);
					newexpr->argisrow = expr->argisrow;
					newexpr->location = expr->location;
					return (Node *) newexpr;
				}
			}
			break;
		case T_BooleanTest:
			{
				BooleanTest *expr = (BooleanTest *) node;
				BooleanTest *newexpr = makeNode(BooleanTest);

				newexpr->arg = expr->arg;
				switch (expr->booltesttype)
				{
					case IS_TRUE:
						newexpr->booltesttype = IS_NOT_TRUE;
						break;
					case IS_NOT_TRUE:
						newexpr->booltesttype = IS_TRUE;
						break;
					case IS_FALSE:
						newexpr->booltesttype = IS_NOT_FALSE;
						break;
					case IS_NOT_FALSE:
						newexpr->booltesttype = IS_FALSE;
						break;
					case IS_UNKNOWN:
						newexpr->booltesttype = IS_NOT_UNKNOWN;
						break;
					case IS_NOT_UNKNOWN:
						newexpr->booltesttype = IS_UNKNOWN;
						break;
					default:
						elog(ERROR, "unrecognized booltesttype: %d",
							 (int) expr->booltesttype);
						break;
				}
				newexpr->location = expr->location;
				return (Node *) newexpr;
			}
			break;
		default:
			/* else fall through */
			break;
	}

	/*
	 * 否则我们不知道该如何简化它，因此直接加上一个显式的 NOT 节点。
	 */
	return (Node *) make_notclause((Expr *) node);
}


/*
 * canonicalize_qual
 * 	  将过滤条件表达式转换为最有用的形式。
 *
 * 此函数主要用于顶层 WHERE（或 JOIN/ON）子句。它也可以用于顶层 CHECK
 * 约束，此时传入 is_check = true。不要对既非前者也非后者的任何表达式调用
 * 此函数，因为它可能会应用不恰当的简化。
 *
 * 此例程的名称是历史遗留，源于过去它曾试图将表达式强制转换为规范的合取范式
 * （AND-of-ORs）或析取范式（OR-of-ANDs）。最终我们认识到那样理论纯粹性大过
 * 实际用处，因此现在的变换不再涉及达到某种规范形式的概念。
 *
 * 注意：我们假定输入已经经过 eval_const_expressions，因此具备 AND/OR
 * 展平性。此前该函数包含自己的展平逻辑，但那需要对树多做一次无用的遍历。
 *
 * 返回修改后的过滤条件。
 */
Expr *
canonicalize_qual(Expr *qual, bool is_check)
{
	Expr	   *newqual;

	/* 空过滤条件的快速退出 */
	if (qual == NULL)
		return NULL;

	/* 不应在隐式 AND 格式的过滤条件上调用此函数 */
	Assert(!IsA(qual, List));

	/*
	 * 在 OR-of-AND 树中上拉冗余子句。我们仅在顶层 AND/OR 结构内执行此操作；
	 * 没有必要往更深处查找。同时移除顶层结构中的任何 NULL 常量。
	 */
	newqual = find_duplicate_ors(qual, is_check);

	return newqual;
}


/*
 * pull_ands
 * 	  递归地将嵌套的 AND 子句展平为单个 AND 子句列表。
 *
 * 输入是一个 AND 子句的参数列表。
 * 返回重建后的参数列表（注意不改动原始列表结构）。
 */
static List *
pull_ands(List *andlist)
{
	List	   *out_list = NIL;
	ListCell   *arg;

	foreach(arg, andlist)
	{
		Node	   *subexpr = (Node *) lfirst(arg);

		if (is_andclause(subexpr))
			out_list = list_concat(out_list,
								   pull_ands(((BoolExpr *) subexpr)->args));
		else
			out_list = lappend(out_list, subexpr);
	}
	return out_list;
}

/*
 * pull_ors
 * 	  递归地将嵌套的 OR 子句展平为单个 OR 子句列表。
 *
 * 输入是一个 OR 子句的参数列表。
 * 返回重建后的参数列表（注意不改动原始列表结构）。
 */
static List *
pull_ors(List *orlist)
{
	List	   *out_list = NIL;
	ListCell   *arg;

	foreach(arg, orlist)
	{
		Node	   *subexpr = (Node *) lfirst(arg);

		if (is_orclause(subexpr))
			out_list = list_concat(out_list,
								   pull_ors(((BoolExpr *) subexpr)->args));
		else
			out_list = lappend(out_list, subexpr);
	}
	return out_list;
}


/*--------------------
 * 以下代码尝试应用反向 OR 分配律：
 * 		((A AND B) OR (A AND C))  =>  (A AND (B OR C))
 * 即定位每个子句中都包含相同项的 OR 子句，并将重复项提取出来。
 *
 * 这看起来似乎没什么用，但实际上适用于许多机器生成的查询，而且部分 TPC
 * 基准测试中也有查询需要它。事实上，这几乎是旧 prepqual 代码试图将查询
 * 强制转换为规范 AND-of-ORs 形式时唯一有用的副作用：
 * 		((A AND B) OR (A AND C))
 * 的规范等价形式是
 * 		((A OR A) AND (A OR C) AND (B OR A) AND (B OR C))
 * 代码能够将其简化为
 * 		(A AND (A OR C) AND (B OR A) AND (B OR C))
 * 从而成功提取出公共条件 A --- 但代价是在过滤条件中塞满了许多冗余子句。
 * --------------------
 */

/*
 * find_duplicate_ors
 * 	  给定一棵已将 NOT 下推的过滤条件树，搜索可能适用反向 OR 分配律的 OR
 * 	  子句。仅搜索顶层 AND/OR 结构。
 *
 * 顺便，我们移除顶层 AND/OR 结构中的所有 NULL 常量，例如在 WHERE 子句中，
 * "x OR NULL::boolean" 被简化为 "x"。一般来说那会改变结果，因此
 * eval_const_expressions 不能这样做；但在 WHERE 顶层，我们不需要区分
 * FALSE 和 NULL 结果，因此可以将 NULL::boolean 视同 FALSE 并相应地简化
 * AND/OR。相反，在顶层 CHECK 约束中，我们可以将 NULL 视同 TRUE。
 *
 * 返回修改后的过滤条件。保持 AND/OR 展平性。
 */
static Expr *
find_duplicate_ors(Expr *qual, bool is_check)
{
	if (is_orclause(qual))
	{
		List	   *orlist = NIL;
		ListCell   *temp;

		/* Recurse */
		foreach(temp, ((BoolExpr *) qual)->args)
		{
			Expr	   *arg = (Expr *) lfirst(temp);

			arg = find_duplicate_ors(arg, is_check);

			/* 清除所有常量输入 */
			if (arg && IsA(arg, Const))
			{
				Const	   *carg = (Const *) arg;

				if (is_check)
				{
					/* 在 CHECK 中的 OR 内，丢弃常量 FALSE */
					if (!carg->constisnull && !DatumGetBool(carg->constvalue))
						continue;
					/* 常量 TRUE 或 NULL，因此 OR 简化为 TRUE */
					return (Expr *) makeBoolConst(true, false);
				}
				else
				{
					/* 在 WHERE 中的 OR 内，丢弃常量 FALSE 或 NULL */
					if (carg->constisnull || !DatumGetBool(carg->constvalue))
						continue;
					/* 常量 TRUE，因此 OR 简化为 TRUE */
					return arg;
				}
			}

			orlist = lappend(orlist, arg);
		}

		/* 展平任何被上拉到此处正下方的 OR */
		orlist = pull_ors(orlist);

		/* 现在可以查找重复的 OR 了 */
		return process_duplicate_ors(orlist);
	}
	else if (is_andclause(qual))
	{
		List	   *andlist = NIL;
		ListCell   *temp;

		/* Recurse */
		foreach(temp, ((BoolExpr *) qual)->args)
		{
			Expr	   *arg = (Expr *) lfirst(temp);

			arg = find_duplicate_ors(arg, is_check);

			/* 清除所有常量输入 */
			if (arg && IsA(arg, Const))
			{
				Const	   *carg = (Const *) arg;

				if (is_check)
				{
					/* 在 CHECK 中的 AND 内，丢弃常量 TRUE 或 NULL */
					if (carg->constisnull || DatumGetBool(carg->constvalue))
						continue;
					/* 常量 FALSE，因此 AND 简化为 FALSE */
					return arg;
				}
				else
				{
					/* 在 WHERE 中的 AND 内，丢弃常量 TRUE */
					if (!carg->constisnull && DatumGetBool(carg->constvalue))
						continue;
					/* 常量 FALSE 或 NULL，因此 AND 简化为 FALSE */
					return (Expr *) makeBoolConst(false, false);
				}
			}

			andlist = lappend(andlist, arg);
		}

		/* 展平任何在此处正下方引入的 AND */
		andlist = pull_ands(andlist);

		/* 无输入的 AND 简化为 TRUE */
		if (andlist == NIL)
			return (Expr *) makeBoolConst(true, false);

		/* 单表达式的 AND 直接简化为该表达式 */
		if (list_length(andlist) == 1)
			return (Expr *) linitial(andlist);

		/* 否则仍需要一个 AND 节点 */
		return make_andclause(andlist);
	}
	else
		return qual;
}

/*
 * process_duplicate_ors
 * 	  给定一组以 OR 连接的表达式列表，尝试应用反向 OR 分配律。
 *
 * 返回结果表达式（可能是 AND 子句、OR 子句，甚至单个子表达式）。
 */
static Expr *
process_duplicate_ors(List *orlist)
{
	List	   *reference = NIL;
	int			num_subclauses = 0;
	List	   *winners;
	List	   *neworlist;
	ListCell   *temp;

	/* 无输入的 OR 简化为 FALSE */
	if (orlist == NIL)
		return (Expr *) makeBoolConst(false, false);

	/* 单表达式的 OR 直接简化为该表达式 */
	if (list_length(orlist) == 1)
		return (Expr *) linitial(orlist);

	/*
	 * 选择最短的 AND 子句作为参考列表 --- 显然，不在此子句中的任何子子句
	 * 肯定不会出现在所有子句中。如果我们发现一个不是 AND 的子句，可以将其
	 * 视作单元素 AND 子句，它必然是最短的。
	 */
	foreach(temp, orlist)
	{
		Expr	   *clause = (Expr *) lfirst(temp);

		if (is_andclause(clause))
		{
			List	   *subclauses = ((BoolExpr *) clause)->args;
			int			nclauses = list_length(subclauses);

			if (reference == NIL || nclauses < num_subclauses)
			{
				reference = subclauses;
				num_subclauses = nclauses;
			}
		}
		else
		{
			reference = list_make1(clause);
			break;
		}
	}

	/*
	 * 为防万一，消除参考列表中的任何重复项。
	 */
	reference = list_union(NIL, reference);

	/*
	 * 检查参考列表中的每个元素，看它是否出现在所有 OR 子句中。构建包含胜出
	 * 子句的新列表。
	 */
	winners = NIL;
	foreach(temp, reference)
	{
		Expr	   *refclause = (Expr *) lfirst(temp);
		bool		win = true;
		ListCell   *temp2;

		foreach(temp2, orlist)
		{
			Expr	   *clause = (Expr *) lfirst(temp2);

			if (is_andclause(clause))
			{
				if (!list_member(((BoolExpr *) clause)->args, refclause))
				{
					win = false;
					break;
				}
			}
			else
			{
				if (!equal(refclause, clause))
				{
					win = false;
					break;
				}
			}
		}

		if (win)
			winners = lappend(winners, refclause);
	}

	/*
	 * 如果没有胜出子句，就无法变换该 OR
	 */
	if (winners == NIL)
		return make_orclause(orlist);

	/*
	 * 生成由剩余子子句组成的新 OR 列表。
	 *
	 * 如果任何子句退化为空，那么我们面对的就是类似 (A AND B) OR (A) 的情况，
	 * 可以简化为 A --- 即 OR 的其他分支中的附加条件无关紧要。
	 *
	 * 注意由于我们使用了 list_difference，某个胜出子句在 AND 子子句中的多次
	 * 出现会被自动移除。
	 */
	neworlist = NIL;
	foreach(temp, orlist)
	{
		Expr	   *clause = (Expr *) lfirst(temp);

		if (is_andclause(clause))
		{
			List	   *subclauses = ((BoolExpr *) clause)->args;

			subclauses = list_difference(subclauses, winners);
			if (subclauses != NIL)
			{
				if (list_length(subclauses) == 1)
					neworlist = lappend(neworlist, linitial(subclauses));
				else
					neworlist = lappend(neworlist, make_andclause(subclauses));
			}
			else
			{
				neworlist = NIL;	/* 退化情况，见上文 */
				break;
			}
		}
		else
		{
			if (!list_member(winners, clause))
				neworlist = lappend(neworlist, clause);
			else
			{
				neworlist = NIL;	/* 退化情况，见上文 */
				break;
			}
		}
	}

	/*
	 * 如果简化后的 OR 未退化，则将其追加到胜出列表，同时正确处理单元素的特殊
	 * 情况（真的可能发生吗？）。还要小心维持 AND/OR 展平性，以防我们上拉了
	 * 一个次级子 OR 子句。
	 */
	if (neworlist != NIL)
	{
		if (list_length(neworlist) == 1)
			winners = lappend(winners, linitial(neworlist));
		else
			winners = lappend(winners, make_orclause(pull_ors(neworlist)));
	}

	/*
	 * 返回构建好的 AND 节点，同样要留意单元素情况以及 AND/OR 展平性。
	 */
	if (list_length(winners) == 1)
		return (Expr *) linitial(winners);
	else
		return make_andclause(pull_ands(winners));
}
