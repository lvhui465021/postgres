/*-------------------------------------------------------------------------
 *
 * tlist.c
 * 	  目标列表操作例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/tlist.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/tlist.h"
#include "rewrite/rewriteManip.h"


/*
 * 测试表达式节点是否表示 SRF 调用。注意避免多次求值！
 *
 * 请注意，此宏仅用于 split_pathtarget_at_srfs() 中；如果在其他任何地方
 * 使用它，对于嵌套在表达式中的 SRF，你的代码几乎肯定是错误的。请改用
 * expression_returns_set()。
 */
#define IS_SRF_CALL(node) \
	((IsA(node, FuncExpr) && ((FuncExpr *) (node))->funcretset) || \
	 (IsA(node, OpExpr) && ((OpExpr *) (node))->opretset))

/*
 * split_pathtarget_at_srfs() 的数据结构。为了即使在 sortgroupref 项在
 * 文本上 equal() 时也保持其唯一标识，我们跟踪的不仅是裸表达式，而是
 * 表达式及其 sortgroupref 索引。
 */
typedef struct
{
	Node	   *expr;			/* PathTarget 的某个子表达式 */
	Index		sortgroupref;	/* 其 sortgroupref，若无则为 0 */
} split_pathtarget_item;

typedef struct
{
	PlannerInfo *root;
	bool		is_grouping_target; /* 如果正在处理分组目标，则为 true */
	/* 这是一个裸表达式 List： */
	List	   *input_target_exprs; /* 来自输入的可用表达式 */
	/* 这些是 split_pathtarget_item 的 List 之 List： */
	List	   *level_srfs;		/* 各层级待求值的 SRF 表达式 */
	List	   *level_input_vars;	/* 各层级所需的输入 Var */
	List	   *level_input_srfs;	/* 各层级所需的输入 SRF */
	/* 这些是 split_pathtarget_item 的 List： */
	List	   *current_input_vars; /* 当前子表达式中所需的 Var */
	List	   *current_input_srfs; /* 当前子表达式中所需的 SRF */
	/* 当前 split_pathtarget_walker 遍历的辅助数据： */
	int			current_depth;	/* 当前子表达式中的最大 SRF 深度 */
	Index		current_sgref;	/* 当前子表达式的 sortgroupref，若无则为 0 */
} split_pathtarget_context;

static void split_pathtarget_at_srfs_extended(PlannerInfo *root,
											  PathTarget *target,
											  PathTarget *input_target,
											  List **targets,
											  List **targets_contain_srfs,
											  bool is_grouping_target);
static bool split_pathtarget_walker(Node *node,
									split_pathtarget_context *context);
static void add_sp_item_to_pathtarget(PathTarget *target,
									  split_pathtarget_item *item);
static void add_sp_items_to_pathtarget(PathTarget *target, List *items);


/*****************************************************************************
 * 		目标列表创建与搜索工具函数
 *****************************************************************************/

/*
 * tlist_member
 * 	  查找给定 tlist 中表达式与给定表达式 equal() 的（第一个）成员。
 * 	  如果不存在此类成员，则返回 NULL。
 */
TargetEntry *
tlist_member(Expr *node, List *targetlist)
{
	ListCell   *temp;

	foreach(temp, targetlist)
	{
		TargetEntry *tlentry = (TargetEntry *) lfirst(temp);

		if (equal(node, tlentry->expr))
			return tlentry;
	}
	return NULL;
}

/*
 * tlist_member_match_var
 * 	  与上面相同，只不过我们仅依据 varno/varattno/varlevelsup/vartype 来匹配
 * 	  提供的 Var，而不是进行完整的 equal() 比较。
 *
 * 在某些无法确定 typmod 精确匹配的情况下需要这样做。但为安全起见，
 * 我们坚持要求 vartype 匹配。
 */
static TargetEntry *
tlist_member_match_var(Var *var, List *targetlist)
{
	ListCell   *temp;

	foreach(temp, targetlist)
	{
		TargetEntry *tlentry = (TargetEntry *) lfirst(temp);
		Var		   *tlvar = (Var *) tlentry->expr;

		if (!tlvar || !IsA(tlvar, Var))
			continue;
		if (var->varno == tlvar->varno &&
			var->varattno == tlvar->varattno &&
			var->varlevelsup == tlvar->varlevelsup &&
			var->vartype == tlvar->vartype)
			return tlentry;
	}
	return NULL;
}

/*
 * add_to_flat_tlist
 * 		向已展平的目标列表添加更多项（如果它们尚不在其中）
 *
 * 'tlist' 是已展平的目标列表
 * 'exprs' 是表达式列表（通常是 Var，但不一定）
 *
 * 返回扩展后的目标列表。
 */
List *
add_to_flat_tlist(List *tlist, List *exprs)
{
	int			next_resno = list_length(tlist) + 1;
	ListCell   *lc;

	foreach(lc, exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);

		if (!tlist_member(expr, tlist))
		{
			TargetEntry *tle;

			tle = makeTargetEntry(copyObject(expr), /* 是否需要复制？？ */
								  next_resno++,
								  NULL,
								  false);
			tlist = lappend(tlist, tle);
		}
	}
	return tlist;
}


/*
 * get_tlist_exprs
 * 		仅获取目标列表的表达式子树
 *
 * 除非 includeJunk 为 true，否则忽略 resjunk 列
 */
List *
get_tlist_exprs(List *tlist, bool includeJunk)
{
	List	   *result = NIL;
	ListCell   *l;

	foreach(l, tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);

		if (tle->resjunk && !includeJunk)
			continue;

		result = lappend(result, tle->expr);
	}
	return result;
}


/*
 * count_nonjunk_tlist_entries
 * 		顾名思义 ...
 */
int
count_nonjunk_tlist_entries(List *tlist)
{
	int			len = 0;
	ListCell   *l;

	foreach(l, tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);

		if (!tle->resjunk)
			len++;
	}
	return len;
}


/*
 * tlist_same_exprs
 * 		检查两个目标列表是否包含相同的表达式
 *
 * 注意：此函数用于决定将新目标列表强行塞入不支持投影的计划节点是否安全。
 * 显然，除非该节点的目标列表表明它已经返回我们所需的列值，否则我们不能
 * 这样做。不过，我们可以忽略 TargetEntry 属性 resname、ressortgroupref、
 * resorigtbl、resorigcol 和 resjunk，因为它们只是不影响该节点所计算行值
 * 的标签。（此外，如果我们不忽略它们，就会经常无法完成期望的优化，因为
 * 规划器往往不会费心在中间计划节点中维护有效的 resname 等属性。）注意，
 * 成功后调用方仍必须将期望的目标列表写入该计划节点，否则它将不具备所需的
 * 标签字段。
 */
bool
tlist_same_exprs(List *tlist1, List *tlist2)
{
	ListCell   *lc1,
			   *lc2;

	if (list_length(tlist1) != list_length(tlist2))
		return false;			/* 长度不同，因此不可能匹配 */

	forboth(lc1, tlist1, lc2, tlist2)
	{
		TargetEntry *tle1 = (TargetEntry *) lfirst(lc1);
		TargetEntry *tle2 = (TargetEntry *) lfirst(lc2);

		if (!equal(tle1->expr, tle2->expr))
			return false;
	}

	return true;
}


/*
 * tlist 是否具有与 colTypes 中列出的相同的输出数据类型？
 *
 * 如果 junkOK 为 true，则忽略 resjunk 列；否则存在 resjunk 列时将始终
 * 返回 'false'。
 *
 * 注意：目前没有任何调用方关心比较 typmod。
 */
bool
tlist_same_datatypes(List *tlist, List *colTypes, bool junkOK)
{
	ListCell   *l;
	ListCell   *curColType = list_head(colTypes);

	foreach(l, tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);

		if (tle->resjunk)
		{
			if (!junkOK)
				return false;
		}
		else
		{
			if (curColType == NULL)
				return false;	/* tlist 比 colTypes 长 */
			if (exprType((Node *) tle->expr) != lfirst_oid(curColType))
				return false;
			curColType = lnext(colTypes, curColType);
		}
	}
	if (curColType != NULL)
		return false;			/* tlist 比 colTypes 短 */
	return true;
}

/*
 * tlist 是否具有与 colCollations 中列出的相同的显式排序规则？
 *
 * 逻辑与上面完全相同，只是针对排序规则。
 */
bool
tlist_same_collations(List *tlist, List *colCollations, bool junkOK)
{
	ListCell   *l;
	ListCell   *curColColl = list_head(colCollations);

	foreach(l, tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);

		if (tle->resjunk)
		{
			if (!junkOK)
				return false;
		}
		else
		{
			if (curColColl == NULL)
				return false;	/* tlist 比 colCollations 长 */
			if (exprCollation((Node *) tle->expr) != lfirst_oid(curColColl))
				return false;
			curColColl = lnext(colCollations, curColColl);
		}
	}
	if (curColColl != NULL)
		return false;			/* tlist 比 colCollations 短 */
	return true;
}

/*
 * apply_tlist_labeling
 * 		将 src_tlist 的 TargetEntry 标签属性应用到 dest_tlist
 *
 * 这对于将列名等属性重新附着到计划的最终输出目标列表很有用。
 */
void
apply_tlist_labeling(List *dest_tlist, List *src_tlist)
{
	ListCell   *ld,
			   *ls;

	Assert(list_length(dest_tlist) == list_length(src_tlist));
	forboth(ld, dest_tlist, ls, src_tlist)
	{
		TargetEntry *dest_tle = (TargetEntry *) lfirst(ld);
		TargetEntry *src_tle = (TargetEntry *) lfirst(ls);

		Assert(dest_tle->resno == src_tle->resno);
		dest_tle->resname = src_tle->resname;
		dest_tle->ressortgroupref = src_tle->ressortgroupref;
		dest_tle->resorigtbl = src_tle->resorigtbl;
		dest_tle->resorigcol = src_tle->resorigcol;
		dest_tle->resjunk = src_tle->resjunk;
	}
}


/*
 * get_sortgroupref_tle
 * 		查找与给定 SortGroupRef 索引匹配的目标列表项并返回它。
 */
TargetEntry *
get_sortgroupref_tle(Index sortref, List *targetList)
{
	ListCell   *l;

	foreach(l, targetList)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);

		if (tle->ressortgroupref == sortref)
			return tle;
	}

	elog(ERROR, "ORDER/GROUP BY expression not found in targetlist");
	return NULL;				/* 让编译器保持安静 */
}

/*
 * get_sortgroupclause_tle
 * 		按 ressortgroupref 查找与给定 SortGroupClause 匹配的目标列表项
 * 		并返回它。
 */
TargetEntry *
get_sortgroupclause_tle(SortGroupClause *sgClause,
						List *targetList)
{
	return get_sortgroupref_tle(sgClause->tleSortGroupRef, targetList);
}

/*
 * get_sortgroupclause_expr
 * 		按 ressortgroupref 查找与给定 SortGroupClause 匹配的目标列表项
 * 		并返回其表达式。
 */
Node *
get_sortgroupclause_expr(SortGroupClause *sgClause, List *targetList)
{
	TargetEntry *tle = get_sortgroupclause_tle(sgClause, targetList);

	return (Node *) tle->expr;
}

/*
 * get_sortgrouplist_exprs
 * 		给定一个 SortGroupClause 列表，构建被引用的目标列表表达式列表。
 */
List *
get_sortgrouplist_exprs(List *sgClauses, List *targetList)
{
	List	   *result = NIL;
	ListCell   *l;

	foreach(l, sgClauses)
	{
		SortGroupClause *sortcl = (SortGroupClause *) lfirst(l);
		Node	   *sortexpr;

		sortexpr = get_sortgroupclause_expr(sortcl, targetList);
		result = lappend(result, sortexpr);
	}
	return result;
}


/*****************************************************************************
 * 		从 SortGroupClause 列表中提取数据的函数
 *
 * 这些函数其实不太属于 tlist.c，但它们与上面的函数多少有些相关，
 * 而且似乎不值得单独为它们建一个文件。
 *****************************************************************************/

/*
 * get_sortgroupref_clause
 * 		查找与给定 SortGroupRef 索引匹配的 SortGroupClause 并返回它。
 */
SortGroupClause *
get_sortgroupref_clause(Index sortref, List *clauses)
{
	ListCell   *l;

	foreach(l, clauses)
	{
		SortGroupClause *cl = (SortGroupClause *) lfirst(l);

		if (cl->tleSortGroupRef == sortref)
			return cl;
	}

	elog(ERROR, "ORDER/GROUP BY expression not found in list");
	return NULL;				/* 让编译器保持安静 */
}

/*
 * get_sortgroupref_clause_noerr
 * 		与上面相同，但未找到时返回 NULL 而非抛出错误。
 */
SortGroupClause *
get_sortgroupref_clause_noerr(Index sortref, List *clauses)
{
	ListCell   *l;

	foreach(l, clauses)
	{
		SortGroupClause *cl = (SortGroupClause *) lfirst(l);

		if (cl->tleSortGroupRef == sortref)
			return cl;
	}

	return NULL;
}

/*
 * extract_grouping_ops - 为 SortGroupClause 列表生成相等操作符 OID 数组
 */
Oid *
extract_grouping_ops(List *groupClause)
{
	int			numCols = list_length(groupClause);
	int			colno = 0;
	Oid		   *groupOperators;
	ListCell   *glitem;

	groupOperators = palloc_array(Oid, numCols);

	foreach(glitem, groupClause)
	{
		SortGroupClause *groupcl = (SortGroupClause *) lfirst(glitem);

		groupOperators[colno] = groupcl->eqop;
		Assert(OidIsValid(groupOperators[colno]));
		colno++;
	}

	return groupOperators;
}

/*
 * extract_grouping_collations - 为 SortGroupClause 列表生成分组列排序规则数组
 */
Oid *
extract_grouping_collations(List *groupClause, List *tlist)
{
	int			numCols = list_length(groupClause);
	int			colno = 0;
	Oid		   *grpCollations;
	ListCell   *glitem;

	grpCollations = palloc_array(Oid, numCols);

	foreach(glitem, groupClause)
	{
		SortGroupClause *groupcl = (SortGroupClause *) lfirst(glitem);
		TargetEntry *tle = get_sortgroupclause_tle(groupcl, tlist);

		grpCollations[colno++] = exprCollation((Node *) tle->expr);
	}

	return grpCollations;
}

/*
 * extract_grouping_cols - 为 SortGroupClause 列表生成分组列 resno 数组
 */
AttrNumber *
extract_grouping_cols(List *groupClause, List *tlist)
{
	AttrNumber *grpColIdx;
	int			numCols = list_length(groupClause);
	int			colno = 0;
	ListCell   *glitem;

	grpColIdx = palloc_array(AttrNumber, numCols);

	foreach(glitem, groupClause)
	{
		SortGroupClause *groupcl = (SortGroupClause *) lfirst(glitem);
		TargetEntry *tle = get_sortgroupclause_tle(groupcl, tlist);

		grpColIdx[colno++] = tle->resno;
	}

	return grpColIdx;
}

/*
 * grouping_is_sortable - 是否可以通过排序实现分组列表？
 *
 * 这很简单，因为如果存在 sortop，解析器就已经将它包含进去了。
 */
bool
grouping_is_sortable(List *groupClause)
{
	ListCell   *glitem;

	foreach(glitem, groupClause)
	{
		SortGroupClause *groupcl = (SortGroupClause *) lfirst(glitem);

		if (!OidIsValid(groupcl->sortop))
			return false;
	}
	return true;
}

/*
 * grouping_is_hashable - 是否可以通过哈希实现分组列表？
 *
 * 我们依赖解析器正确设置了 hashable 标志。
 */
bool
grouping_is_hashable(List *groupClause)
{
	ListCell   *glitem;

	foreach(glitem, groupClause)
	{
		SortGroupClause *groupcl = (SortGroupClause *) lfirst(glitem);

		if (!groupcl->hashable)
			return false;
	}
	return true;
}


/*****************************************************************************
 * 		PathTarget 操作函数
 *
 * PathTarget 是完整目标列表的某种精简版本；它省略了除（可选的）
 * sortgroupref 数据外的所有 TargetEntry 修饰，并增加了求值代价和
 * 输出数据宽度信息。
 *****************************************************************************/

/*
 * make_pathtarget_from_tlist
 * 	  构建等价于给定目标列表的 PathTarget。
 *
 * 这将代价和宽度字段保留为零。大多数调用方会希望使用 create_pathtarget()
 * 以便设置这些字段。
 */
PathTarget *
make_pathtarget_from_tlist(List *tlist)
{
	PathTarget *target = makeNode(PathTarget);
	int			i;
	ListCell   *lc;

	target->sortgrouprefs = (Index *) palloc(list_length(tlist) * sizeof(Index));

	i = 0;
	foreach(lc, tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(lc);

		target->exprs = lappend(target->exprs, tle->expr);
		target->sortgrouprefs[i] = tle->ressortgroupref;
		i++;
	}

	/*
	 * 将易变性标记为未知。首次使用该 PathTarget 调用
	 * contain_volatile_functions 函数时，会确定是否存在任何易变函数。
	 */
	target->has_volatile_expr = VOLATILITY_UNKNOWN;

	return target;
}

/*
 * make_tlist_from_pathtarget
 * 	  从 PathTarget 构建目标列表。
 */
List *
make_tlist_from_pathtarget(PathTarget *target)
{
	List	   *tlist = NIL;
	int			i;
	ListCell   *lc;

	i = 0;
	foreach(lc, target->exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);
		TargetEntry *tle;

		tle = makeTargetEntry(expr,
							  i + 1,
							  NULL,
							  false);
		if (target->sortgrouprefs)
			tle->ressortgroupref = target->sortgrouprefs[i];
		tlist = lappend(tlist, tle);
		i++;
	}

	return tlist;
}

/*
 * copy_pathtarget
 * 	  复制一个 PathTarget。
 *
 * 新的 PathTarget 拥有自己的 exprs List，但与旧的共享底层的目标表达式树。
 */
PathTarget *
copy_pathtarget(PathTarget *src)
{
	PathTarget *dst = makeNode(PathTarget);

	/* 复制标量字段 */
	memcpy(dst, src, sizeof(PathTarget));
	/* 浅拷贝表达式列表 */
	dst->exprs = list_copy(src->exprs);
	/* 如有 sortgrouprefs 则复制（若无，memcpy 已处理） */
	if (src->sortgrouprefs)
	{
		Size		nbytes = list_length(src->exprs) * sizeof(Index);

		dst->sortgrouprefs = (Index *) palloc(nbytes);
		memcpy(dst->sortgrouprefs, src->sortgrouprefs, nbytes);
	}
	return dst;
}

/*
 * create_empty_pathtarget
 * 	  创建一个空的（零列、零代价）PathTarget。
 */
PathTarget *
create_empty_pathtarget(void)
{
	/* 这很简单，但我们不想让调用方硬编码它 ... */
	return makeNode(PathTarget);
}

/*
 * add_column_to_pathtarget
 * 		向 PathTarget 追加一目标列。
 *
 * 与 make_pathtarget_from_tlist 一样，更新代价和宽度字段的工作留给调用方。
 */
void
add_column_to_pathtarget(PathTarget *target, Expr *expr, Index sortgroupref)
{
	/* 更新 exprs 列表很简单 ... */
	target->exprs = lappend(target->exprs, expr);
	/* ... 更新 sortgroupref 数据则没那么简单 */
	if (target->sortgrouprefs)
	{
		int			nexprs = list_length(target->exprs);

		/* 这看起来可能效率不高，但实际上通常开销很小 */
		target->sortgrouprefs = (Index *)
			repalloc(target->sortgrouprefs, nexprs * sizeof(Index));
		target->sortgrouprefs[nexprs - 1] = sortgroupref;
	}
	else if (sortgroupref)
	{
		/* 向先前未标记的目标添加 sortgroupref 标签 */
		int			nexprs = list_length(target->exprs);

		target->sortgrouprefs = (Index *) palloc0(nexprs * sizeof(Index));
		target->sortgrouprefs[nexprs - 1] = sortgroupref;
	}

	/*
	 * 将 has_volatile_expr 重置为 UNKNOWN。我们留待 contain_volatile_functions
	 * 再次正确设置此标志。从技术上讲，我们可以在这里省点力气，仅检查新的 Expr，
	 * 但似乎最好将设置此标志的逻辑集中在一处，而不是在这里重复逻辑。
	 */
	if (target->has_volatile_expr == VOLATILITY_NOVOLATILE)
		target->has_volatile_expr = VOLATILITY_UNKNOWN;
}

/*
 * add_new_column_to_pathtarget
 * 		向 PathTarget 追加一目标列，但仅当它与任何已有目标表达式都不
 * 		equal() 时才追加。
 *
 * 调用方无法指定 sortgroupref，因为不清楚如何将其与已有列合并。
 *
 * 与 make_pathtarget_from_tlist 一样，更新代价和宽度字段的工作留给调用方。
 */
void
add_new_column_to_pathtarget(PathTarget *target, Expr *expr)
{
	if (!list_member(target->exprs, expr))
		add_column_to_pathtarget(target, expr, 0);
}

/*
 * add_new_columns_to_pathtarget
 * 		对列表中的每个元素应用 add_new_column_to_pathtarget()。
 */
void
add_new_columns_to_pathtarget(PathTarget *target, List *exprs)
{
	ListCell   *lc;

	foreach(lc, exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);

		add_new_column_to_pathtarget(target, expr);
	}
}

/*
 * apply_pathtarget_labeling_to_tlist
 * 		将 PathTarget 中的所有 sortgrouprefs 应用到匹配的 tlist 项
 *
 * 在这里，我们不假定 tlist 项与 PathTarget 一一对应。此函数的预期用途是
 * 处理 createplan.c 决定使用其他某个 tlist、而我们必须找出存在哪些匹配项
 * 的情况。
 */
void
apply_pathtarget_labeling_to_tlist(List *tlist, PathTarget *target)
{
	int			i;
	ListCell   *lc;

	/* 如果 PathTarget 没有 sortgrouprefs 数据，则无事可做 */
	if (target->sortgrouprefs == NULL)
		return;

	i = 0;
	foreach(lc, target->exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);
		TargetEntry *tle;

		if (target->sortgrouprefs[i])
		{
			/*
			 * 对于 Var，使用 tlist_member_match_var 的弱化匹配规则；这使我们能够
			 * 处理某些集合返回函数已被内联的情况，此时我们比创建原始 Var 时更了解它
			 * 返回什么。否则，使用常规 equal() 来查找匹配的 TLE。（在当前用法中，
			 * 实际只需要 Var 的情况；但对于非 Var 也保持合理的行为似乎最好。）
			 */
			if (expr && IsA(expr, Var))
				tle = tlist_member_match_var((Var *) expr, tlist);
			else
				tle = tlist_member(expr, tlist);

			/*
			 * 如果没有地方放置 sortgrouprefs 标签，或者我们不得不给同一列打两次
			 * 标签，则报错。（它已经具有所需标签的情况可能不会发生，但我们不妨允许
			 * 它。）
			 */
			if (!tle)
				elog(ERROR, "ORDER/GROUP BY expression not found in targetlist");
			if (tle->ressortgroupref != 0 &&
				tle->ressortgroupref != target->sortgrouprefs[i])
				elog(ERROR, "targetlist item has multiple sortgroupref labels");

			tle->ressortgroupref = target->sortgrouprefs[i];
		}
		i++;
	}
}

/*
 * split_pathtarget_at_srfs
 * 		将给定的 PathTarget 拆分为多个层级以安全地放置 SRF，
 * 		同时针对 input_target 执行精确匹配。
 *
 * 这是 split_pathtarget_at_srfs_extended() 的包装函数，用于两个目标位于
 * 分组边界同一侧（即两者都在分组前或都在分组后）的情况。在这种情况下，
 * 不需要对分组置空位（grouping nulling bit）进行特殊处理。
 *
 * 更多细节参见 split_pathtarget_at_srfs_extended()。
 */
void
split_pathtarget_at_srfs(PlannerInfo *root,
						 PathTarget *target, PathTarget *input_target,
						 List **targets, List **targets_contain_srfs)
{
	split_pathtarget_at_srfs_extended(root, target, input_target,
									  targets, targets_contain_srfs,
									  false);
}

/*
 * split_pathtarget_at_srfs_grouping
 * 		将给定的 PathTarget 拆分为多个层级以安全地放置 SRF，
 * 		在与 input_target 匹配时忽略分组置空位。
 *
 * 此变体用于目标跨越分组边界（即 target 在分组后，而 input_target 在
 * 分组前）的情况。在这种情况下，我们在检查表达式可用性时需要忽略分组
 * 置空位，以避免错误地重新求值已在 input_target 中计算过的 SRF。
 *
 * 更多细节参见 split_pathtarget_at_srfs_extended()。
 */
void
split_pathtarget_at_srfs_grouping(PlannerInfo *root,
								  PathTarget *target, PathTarget *input_target,
								  List **targets, List **targets_contain_srfs)
{
	split_pathtarget_at_srfs_extended(root, target, input_target,
									  targets, targets_contain_srfs,
									  true);
}

/*
 * split_pathtarget_at_srfs_extended
 * 		将给定的 PathTarget 拆分为多个层级以安全地放置 SRF
 *
 * 执行器只能处理出现在 ProjectSet 计划节点目标列表顶层的集合返回函数。
 * 如果有任何 SRF 不在顶层，我们需要将求值拆分到多个计划层级，使每个层级
 * 都满足这一约束。此函数为每个层级创建适当的 PathTarget。
 *
 * 作为示例，考虑目标列表表达式
 * 		x + srf1(srf2(y + z))
 * 此表达式应当原样出现在顶层 PathTarget 中，但在其下方我们必须有一个
 * 包含
 * 		x, srf1(srf2(y + z))
 * 的 PathTarget，在它下方还需要另一个包含
 * 		x, srf2(y + z)
 * 的 PathTarget，在它下方还需要另一个包含
 * 		x, y, z
 * 的 PathTarget。当这些目标列表由 setrefs.c 处理时，与下一较低层目标列表
 * 输出表达式匹配的子表达式将被替换为 Var，因此执行器收到的目标列表看起来
 * 像是
 * 		Var1 + Var2
 * 		Var1, srf1(Var2)
 * 		Var1, srf2(Var2 + Var3)
 * 		x, y, z
 * 它们满足所需属性。
 *
 * 另一个示例是
 * 		srf1(x), srf2(srf3(y))
 * 它必须原样出现在顶层 PathTarget 中，但在其下方我们需要
 * 		srf1(x), srf3(y)
 * 也就是说，每个 SRF 都必须在与其参数中 SRF 嵌套深度相对应的层级计算。
 *
 * 在某些情况下，某个 SRF 已在之前的某个计划层级中求值过，我们不应再次
 * 展开它（也就是说，我们在 target 中看到的内容本身就旨在引用更低层的
 * 子表达式）。因此，如果 input_target 不为 NULL，不要展开出现在
 * input_target 中的任何目标列表表达式。
 *
 * 在处理分组目标（由 is_grouping_target 标志指示）时，此检查需要格外小心。
 * 在这种情况下，input_target 位于分组前而 target 位于分组后，因此后者
 * 可能携带前者所没有的分组步骤 nullingrels 位。我们必须忽略这些位，才能
 * 正确识别目标列表表达式在 input_target 中已可用。
 *
 * 保留给定目标中出现的任何 sortgroupref 注解也很重要，尤其是在匹配
 * input_target 项的表达式上。
 *
 * 此函数的输出是两个平行列表：一个是 PathTarget 列表，另一个是 bool
 * 标志整数列表，指示相应的 PathTarget 是否包含任何可求值的 SRF。
 * 列表按需要求值的顺序给出，"最低"的 PathTarget 排在最前。因此最后一个
 * 列表元素总是原始给定的 PathTarget，它之前的任何元素都指示必须插入在
 * 它下方的求值层级。第一个列表元素不得包含任何 SRF（与 input_target 项
 * 重复的除外），因为它通常会附着在无法求值 SRF 的计划节点上。
 *
 * 注意：为标志使用列表似乎有点小题大做，因为哪些层级包含 SRF 只有少数
 * 几种可能模式。但这种表示方式将调用方与该知识解耦。
 */
static void
split_pathtarget_at_srfs_extended(PlannerInfo *root,
								  PathTarget *target, PathTarget *input_target,
								  List **targets, List **targets_contain_srfs,
								  bool is_grouping_target)
{
	split_pathtarget_context context;
	int			max_depth;
	bool		need_extra_projection;
	List	   *prev_level_tlist;
	int			lci;
	ListCell   *lc,
			   *lc1,
			   *lc2,
			   *lc3;

	/*
	 * planner.c 向我们传入两个物理上完全相同的目标并不罕见，在这种情况下
	 * 我们可以无需多言直接得出所有表达式均可从输入获取的结论。（下面的逻辑
	 * 会得出相同的结论，但要繁琐得多。）
	 */
	if (target == input_target)
	{
		*targets = list_make1(target);
		*targets_contain_srfs = list_make1_int(false);
		return;
	}

	/*
	 * 将 'root'、is_grouping_target 标志以及所有 input_target 表达式传递给
	 * split_pathtarget_walker()。
	 */
	context.root = root;
	context.is_grouping_target = is_grouping_target;
	context.input_target_exprs = input_target ? input_target->exprs : NIL;

	/*
	 * 用空的第零层列表初始化，其后没有其他层级。（注意：我们本可以不显式
	 * 表示第零层，因为它永远不会接收任何 SRF，但那样在构建结果 PathTarget
	 * 时就必须对该层级做特殊处理。第零层描述将交给输入计划节点的不含 SRF
	 * 的 PathTarget。）
	 */
	context.level_srfs = list_make1(NIL);
	context.level_input_vars = list_make1(NIL);
	context.level_input_srfs = list_make1(NIL);

	/* 初始化我们将在所有目标表达式之间累积的数据 */
	context.current_input_vars = NIL;
	context.current_input_srfs = NIL;
	max_depth = 0;
	need_extra_projection = false;

	/* 扫描 PathTarget 中的每个表达式以查找 SRF */
	lci = 0;
	foreach(lc, target->exprs)
	{
		Node	   *node = (Node *) lfirst(lc);

		/* 将此表达式的 sortgroupref 告知 split_pathtarget_walker */
		context.current_sgref = get_pathtarget_sortgroupref(target, lci);
		lci++;

		/*
		 * 查找此表达式中的所有 SRF 和 Var（以及类似 Var 的节点），并将它们填入
		 * context 结构体中的相应列表。
		 */
		context.current_depth = 0;
		split_pathtarget_walker(node, &context);

		/* 不包含任何 SRF 的表达式无需进一步关注 */
		if (context.current_depth == 0)
			continue;

		/*
		 * 跟踪整个 PathTarget 上的最大 SRF 嵌套深度。另外，如果此表达式确立了
		 * 新的最大深度，我们就不再关心先前的表达式是否包含嵌套 SRF；我们可以在
		 * 最终的 ProjectSet 节点中处理它们所需的任何投影。
		 */
		if (max_depth < context.current_depth)
		{
			max_depth = context.current_depth;
			need_extra_projection = false;
		}

		/*
		 * 如果任何最大深度的 SRF 不在其表达式的顶层，我们就需要一个额外的 Result
		 * 节点来计算顶层标量表达式。
		 */
		if (max_depth == context.current_depth && !IS_SRF_CALL(node))
			need_extra_projection = true;
	}

	/*
	 * 如果没有发现需要求值的 SRF（也许它们都已存在于 input_target 中，或者
	 * 都已被常量简化移除了），那么不需要 ProjectSet；直接退出。
	 */
	if (max_depth == 0)
	{
		*targets = list_make1(target);
		*targets_contain_srfs = list_make1_int(false);
		return;
	}

	/*
	 * 如果不需要额外的投影步骤，顶层所需的 Var 和 SRF 输出可以添加到最后的
	 * level_input 列表中。如果需要额外的投影步骤，则向这些列表添加一个不含
	 * SRF 的层级。
	 */
	if (need_extra_projection)
	{
		context.level_srfs = lappend(context.level_srfs, NIL);
		context.level_input_vars = lappend(context.level_input_vars,
										   context.current_input_vars);
		context.level_input_srfs = lappend(context.level_input_srfs,
										   context.current_input_srfs);
	}
	else
	{
		lc = list_nth_cell(context.level_input_vars, max_depth);
		lfirst(lc) = list_concat(lfirst(lc), context.current_input_vars);
		lc = list_nth_cell(context.level_input_srfs, max_depth);
		lfirst(lc) = list_concat(lfirst(lc), context.current_input_srfs);
	}

	/*
	 * 现在构建输出 PathTarget。原始目标可以原样用作最后一个，但我们需要构建
	 * 一个新的不含 SRF 的目标（表示前一个计划节点必须输出什么），以及为每个
	 * 中间 ProjectSet 节点构建一个目标。
	 */
	*targets = *targets_contain_srfs = NIL;
	prev_level_tlist = NIL;

	forthree(lc1, context.level_srfs,
			 lc2, context.level_input_vars,
			 lc3, context.level_input_srfs)
	{
		List	   *level_srfs = (List *) lfirst(lc1);
		PathTarget *ntarget;

		if (lnext(context.level_srfs, lc1) == NULL)
		{
			ntarget = target;
		}
		else
		{
			ntarget = create_empty_pathtarget();

			/*
			 * 此目标应当实际求值当前层级的任何 SRF，并且需要将后续层级所需的所有
			 * Var 以及更早计算且后续层级所需的 SRF 向前传播。
			 */
			add_sp_items_to_pathtarget(ntarget, level_srfs);
			for_each_cell(lc, context.level_input_vars,
						  lnext(context.level_input_vars, lc2))
			{
				List	   *input_vars = (List *) lfirst(lc);

				add_sp_items_to_pathtarget(ntarget, input_vars);
			}
			for_each_cell(lc, context.level_input_srfs,
						  lnext(context.level_input_srfs, lc3))
			{
				List	   *input_srfs = (List *) lfirst(lc);
				ListCell   *lcx;

				foreach(lcx, input_srfs)
				{
					split_pathtarget_item *item = lfirst(lcx);

					if (list_member(prev_level_tlist, item->expr))
						add_sp_item_to_pathtarget(ntarget, item);
				}
			}
			set_pathtarget_cost_width(root, ntarget);
		}

		/*
		 * 将当前目标以及它是否计算 SRF 的标志添加到输出列表。
		 */
		*targets = lappend(*targets, ntarget);
		*targets_contain_srfs = lappend_int(*targets_contain_srfs,
											(level_srfs != NIL));

		/* 记住此层级的输出以供下一趟使用 */
		prev_level_tlist = ntarget->exprs;
	}
}

/*
 * 为 split_pathtarget_at_srfs 递归检查表达式。
 *
 * 注意我们在此处不做任何努力来防止输出列表中出现重复项。重复项将在稍后去除。
 */
static bool
split_pathtarget_walker(Node *node, split_pathtarget_context *context)
{
	Node	   *sanitized_node = node;

	if (node == NULL)
		return false;

	/*
	 * 如果正在跨越分组边界（分组后 target 与分组前 input_target），我们必须
	 * 忽略分组置空位，以正确检查该子表达式在 input_target 中是否可用。这与
	 * set_upper_references() 中的匹配逻辑一致。
	 */
	if (context->is_grouping_target &&
		context->root->parse->hasGroupRTE &&
		context->root->parse->groupingSets != NIL)
	{
		sanitized_node =
			remove_nulling_relids(node,
								  bms_make_singleton(context->root->group_rtindex),
								  NULL);
	}

	/*
	 * 与 input_target 中已计算表达式相匹配的子表达式可以被视为 Var（在
	 * setrefs.c 处理之后它确实会变成 Var），即使它实际上是一个 SRF。将其
	 * 记录为当前表达式所需，并忽略任何子结构。（特别注意，这保留了在
	 * input_target 中作为 sortgroupref 出现的任何表达式的标识。）
	 */
	if (list_member(context->input_target_exprs, sanitized_node))
	{
		split_pathtarget_item *item = palloc_object(split_pathtarget_item);

		item->expr = node;
		item->sortgroupref = context->current_sgref;
		context->current_input_vars = lappend(context->current_input_vars,
											  item);
		return false;
	}

	/*
	 * Var 和类似 Var 的构造也预期从输入获取。我们假定这些构造不能包含任何
	 * SRF（如果包含，则会因 SRF 位置错误导致执行器失败）。
	 */
	if (IsA(node, Var) ||
		IsA(node, PlaceHolderVar) ||
		IsA(node, Aggref) ||
		IsA(node, GroupingFunc) ||
		IsA(node, WindowFunc))
	{
		split_pathtarget_item *item = palloc_object(split_pathtarget_item);

		item->expr = node;
		item->sortgroupref = context->current_sgref;
		context->current_input_vars = lappend(context->current_input_vars,
											  item);
		return false;
	}

	/*
	 * 如果它是 SRF，则递归检查其输入，确定其层级，并在输出列表中创建相应条目。
	 */
	if (IS_SRF_CALL(node))
	{
		split_pathtarget_item *item = palloc_object(split_pathtarget_item);
		List	   *save_input_vars = context->current_input_vars;
		List	   *save_input_srfs = context->current_input_srfs;
		int			save_current_depth = context->current_depth;
		int			srf_depth;
		ListCell   *lc;

		item->expr = node;
		item->sortgroupref = context->current_sgref;

		context->current_input_vars = NIL;
		context->current_input_srfs = NIL;
		context->current_depth = 0;
		context->current_sgref = 0; /* 子表达式不是排序分组项 */

		(void) expression_tree_walker(node, split_pathtarget_walker, context);

		/* 深度比其下方的任何 SRF 多 1 */
		srf_depth = context->current_depth + 1;

		/* 如果达到新的最大深度，则初始化另一层输出列表 */
		if (srf_depth >= list_length(context->level_srfs))
		{
			context->level_srfs = lappend(context->level_srfs, NIL);
			context->level_input_vars = lappend(context->level_input_vars, NIL);
			context->level_input_srfs = lappend(context->level_input_srfs, NIL);
		}

		/* 将该 SRF 记录为需要在适当层级求值 */
		lc = list_nth_cell(context->level_srfs, srf_depth);
		lfirst(lc) = lappend(lfirst(lc), item);

		/* 将其输入记录为在同一层级需要 */
		lc = list_nth_cell(context->level_input_vars, srf_depth);
		lfirst(lc) = list_concat(lfirst(lc), context->current_input_vars);
		lc = list_nth_cell(context->level_input_srfs, srf_depth);
		lfirst(lc) = list_concat(lfirst(lc), context->current_input_srfs);

		/*
		 * 恢复调用方层级的状态，并针对该 SRF 的存在更新它。注意我们报告该 SRF
		 * 本身为外围表达式求值所需。
		 */
		context->current_input_vars = save_input_vars;
		context->current_input_srfs = lappend(save_input_srfs, item);
		context->current_depth = Max(save_current_depth, srf_depth);

		/* 此处完成 */
		return false;
	}

	/*
	 * 否则，该节点是标量（非集合）表达式，因此递归检查其输入。
	 */
	context->current_sgref = 0; /* 子表达式不是排序分组项 */
	return expression_tree_walker(node, split_pathtarget_walker, context);
}

/*
 * 将 split_pathtarget_item 添加到 PathTarget，除非已存在匹配项。这类似
 * 于 add_new_column_to_pathtarget，但允许处理 sortgroupref。sortgroupref
 * 为零的项可以与具有 sortgroupref 的项合并，并获得后者的 sortgroupref。
 *
 * 注意，我们不担心可能会向 PathTarget 添加重复的 sortgroupref。那样会很糟，
 * 但除非传入 split_pathtarget_at_srfs 的目标本来就有重复项，否则这应当是不
 * 可能的。只要没有重复，对于任何特定的非零 sortgroupref，我们最多只能有
 * 一个 split_pathtarget_item。
 */
static void
add_sp_item_to_pathtarget(PathTarget *target, split_pathtarget_item *item)
{
	int			lci;
	ListCell   *lc;

	/*
	 * 查找一个与当前项 equal() 且尚不具有冲突 sortgroupref 的已有条目。
	 */
	lci = 0;
	foreach(lc, target->exprs)
	{
		Node	   *node = (Node *) lfirst(lc);
		Index		sgref = get_pathtarget_sortgroupref(target, lci);

		if ((item->sortgroupref == sgref ||
			 item->sortgroupref == 0 ||
			 sgref == 0) &&
			equal(item->expr, node))
		{
			/* 找到匹配项。如果该项有 sortgroupref，则赋给它。 */
			if (item->sortgroupref)
			{
				if (target->sortgrouprefs == NULL)
				{
					target->sortgrouprefs = (Index *)
						palloc0(list_length(target->exprs) * sizeof(Index));
				}
				target->sortgrouprefs[lci] = item->sortgroupref;
			}
			return;
		}
		lci++;
	}

	/*
	 * 未找到匹配项，因此将该项添加到 PathTarget。为安全起见复制 expr。
	 */
	add_column_to_pathtarget(target, (Expr *) copyObject(item->expr),
							 item->sortgroupref);
}

/*
 * 对列表中的每个元素应用 add_sp_item_to_pathtarget。
 */
static void
add_sp_items_to_pathtarget(PathTarget *target, List *items)
{
	ListCell   *lc;

	foreach(lc, items)
	{
		split_pathtarget_item *item = lfirst(lc);

		add_sp_item_to_pathtarget(target, item);
	}
}
