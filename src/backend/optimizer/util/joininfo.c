/*-------------------------------------------------------------------------
 *
 * joininfo.c
 * 	  joininfo 列表操作例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/joininfo.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "nodes/makefuncs.h"
#include "optimizer/joininfo.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/planmain.h"
#include "optimizer/restrictinfo.h"


/*
 * have_relevant_joinclause
 * 		检测是否存在涉及给定的两个关系的连接子句。
 *
 * 注意：连接子句不必仅凭这两个关系即可求值。这是有意为之。例如，考虑
 * 		SELECT * FROM a, b, c WHERE a.x = (b.y + c.z)
 * 如果 a 比其他表大得多，可能值得先对 b 和 c 做交叉连接，再对 a.x 使用
 * 内侧索引扫描。因此应将此连接子句视为连接 b 与 c 的理由，即使在该连接
 * 步骤中还无法应用它。
 */
bool
have_relevant_joinclause(PlannerInfo *root,
						 RelOptInfo *rel1, RelOptInfo *rel2)
{
	bool		result = false;
	List	   *joininfo;
	Relids		other_relids;
	ListCell   *l;

	/*
	 * 可以扫描任一关系的 joininfo 列表；不妨使用较短的那个。
	 */
	if (list_length(rel1->joininfo) <= list_length(rel2->joininfo))
	{
		joininfo = rel1->joininfo;
		other_relids = rel2->relids;
	}
	else
	{
		joininfo = rel2->joininfo;
		other_relids = rel1->relids;
	}

	foreach(l, joininfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(l);

		if (bms_overlap(other_relids, rinfo->required_relids))
		{
			result = true;
			break;
		}
	}

	/*
	 * 还需要检查 EquivalenceClass 数据结构，它可能包含未输出到 joininfo 列表
	 * 中的关系。
	 */
	if (!result && rel1->has_eclass_joins && rel2->has_eclass_joins)
		result = have_relevant_eclass_joinclause(root, rel1, rel2);

	return result;
}


/*
 * add_join_clause_to_rels
 * 	  将 'restrictinfo' 添加到它所需的每个关系的 joininfo 列表中。
 *
 * 注意，它所在的全部列表都链接到同一份 restrictinfo 节点副本。这使我们能够
 * 利用有关约束子句的缓存信息（但必须小心该信息不依赖于上下文）。
 *
 * 'restrictinfo' 描述连接子句
 * 'join_relids' 是参与该连接子句的关系集合（其中某些可能是外连接）
 */
void
add_join_clause_to_rels(PlannerInfo *root,
						RestrictInfo *restrictinfo,
						Relids join_relids)
{
	int			cur_relid;

	/* 如果子句恒为真，则不要添加它 */
	if (restriction_is_always_true(root, restrictinfo))
		return;

	/*
	 * 如果可证明原始 qual 恒为假，则用常量 FALSE 替换它。
	 *
	 * 注意，需要保留相同的 rinfo_serial，因为它实际上是同一个条件。还需要重置
	 * last_rinfo_serial 计数器，这对于确保代表"相同" qual 条件的
	 * RestrictInfo 获得相同的序列号至关重要（见 deconstruct_distribute_oj_quals）。
	 */
	if (restriction_is_always_false(root, restrictinfo))
	{
		int			save_rinfo_serial = restrictinfo->rinfo_serial;
		int			save_last_rinfo_serial = root->last_rinfo_serial;

		restrictinfo = make_restrictinfo(root,
										 (Expr *) makeBoolConst(false, false),
										 restrictinfo->is_pushed_down,
										 restrictinfo->has_clone,
										 restrictinfo->is_clone,
										 restrictinfo->pseudoconstant,
										 0, /* security_level */
										 restrictinfo->required_relids,
										 restrictinfo->incompatible_relids,
										 restrictinfo->outer_relids);
		restrictinfo->rinfo_serial = save_rinfo_serial;
		root->last_rinfo_serial = save_last_rinfo_serial;
	}

	cur_relid = -1;
	while ((cur_relid = bms_next_member(join_relids, cur_relid)) >= 0)
	{
		RelOptInfo *rel = find_base_rel_ignore_join(root, cur_relid);

		/* 只需将该子句添加到基关系中 */
		if (rel == NULL)
			continue;
		rel->joininfo = lappend(rel->joininfo, restrictinfo);
	}
}
