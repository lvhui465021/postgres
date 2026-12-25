/*-------------------------------------------------------------------------
 *
 * joinrels.c
 * 	  确定应连接哪些关系的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/path/joinrels.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "miscadmin.h"
#include "optimizer/appendinfo.h"
#include "optimizer/cost.h"
#include "optimizer/joininfo.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/planner.h"
#include "partitioning/partbounds.h"
#include "utils/memutils.h"


static void make_rels_by_clause_joins(PlannerInfo *root,
									  RelOptInfo *old_rel,
									  List *other_rels,
									  int first_rel_idx);
static void make_rels_by_clauseless_joins(PlannerInfo *root,
										  RelOptInfo *old_rel,
										  List *other_rels);
static bool has_join_restriction(PlannerInfo *root, RelOptInfo *rel);
static bool has_legal_joinclause(PlannerInfo *root, RelOptInfo *rel);
static bool restriction_is_constant_false(List *restrictlist,
										  RelOptInfo *joinrel,
										  bool only_pushed_down);
static void make_grouped_join_rel(PlannerInfo *root, RelOptInfo *rel1,
								  RelOptInfo *rel2, RelOptInfo *joinrel,
								  SpecialJoinInfo *sjinfo, List *restrictlist);
static void populate_joinrel_with_paths(PlannerInfo *root, RelOptInfo *rel1,
										RelOptInfo *rel2, RelOptInfo *joinrel,
										SpecialJoinInfo *sjinfo, List *restrictlist);
static void try_partitionwise_join(PlannerInfo *root, RelOptInfo *rel1,
								   RelOptInfo *rel2, RelOptInfo *joinrel,
								   SpecialJoinInfo *parent_sjinfo,
								   List *parent_restrictlist);
static SpecialJoinInfo *build_child_join_sjinfo(PlannerInfo *root,
												SpecialJoinInfo *parent_sjinfo,
												Relids left_relids, Relids right_relids);
static void free_child_join_sjinfo(SpecialJoinInfo *child_sjinfo,
								   SpecialJoinInfo *parent_sjinfo);
static void compute_partition_bounds(PlannerInfo *root, RelOptInfo *rel1,
									 RelOptInfo *rel2, RelOptInfo *joinrel,
									 SpecialJoinInfo *parent_sjinfo,
									 List **parts1, List **parts2);
static void get_matching_part_pairs(PlannerInfo *root, RelOptInfo *joinrel,
									RelOptInfo *rel1, RelOptInfo *rel2,
									List **parts1, List **parts2);


/*
 * join_search_one_level
 * 	  考虑生成恰好包含 "level" 个连接树项的连接关系的方法。（这是
 * 	  standard_join_search 所体现的动态规划方法中的一步。）为低层关系
 * 	  的每种可行组合创建连接关系节点，并在列表中返回。同时也会为每个
 * 	  此类 joinrel 创建实现路径。
 *
 * level：本次希望构建的关系层级
 * root->join_rel_level[j]（1 <= j < level）是包含 j 个项的关系列表
 *
 * 结果在 root->join_rel_level[level] 中返回。
 */
void
join_search_one_level(PlannerInfo *root, int level)
{
	List	  **joinrels = root->join_rel_level;
	ListCell   *r;
	int			k;

	Assert(joinrels[level] == NIL);

	/* 设置 join_cur_level，使新的 joinrel 被添加到正确的列表中 */
	root->join_cur_level = level;

	/*
	 * 首先考虑左深和右深计划：将恰好包含 level-1 个成员关系的连接关系与
	 * 初始关系连接。我们优先使用连接子句进行连接，但如果发现某个包含
	 * level-1 个成员的关系没有任何连接子句，就会与所有尚未包含在其中的
	 * 初始关系生成笛卡尔积连接。
	 */
	foreach(r, joinrels[level - 1])
	{
		RelOptInfo *old_rel = (RelOptInfo *) lfirst(r);

		if (old_rel->joininfo != NIL || old_rel->has_eclass_joins ||
			has_join_restriction(root, old_rel))
		{
			int			first_rel;

			/*
			 * 存在与该关系相关的连接子句或连接顺序限制，因此只考虑该关系与那些
			 * 通过子句或限制与之相连的初始关系之间的连接。
			 *
			 * 在第 2 层，该条件是对称的，因此无需查看列表中位于该关系之前的初始
			 * 关系；我们在处理前面的关系时已经考虑过这些连接了。（镜像连接会由
			 * make_join_rel 自动处理。）在后续轮次（level > 2）中，我们将上一层的
			 * 关系与每个它尚未包含、但与之存在连接子句或限制的初始关系进行连接。
			 */
			if (level == 2)		/* 考虑剩余的初始关系 */
				first_rel = foreach_current_index(r) + 1;
			else
				first_rel = 0;

			make_rels_by_clause_joins(root, old_rel, joinrels[1], first_rel);
		}
		else
		{
			/*
			 * 哎呀，我们遇到了一个既不直接通过连接子句、也不通过连接顺序限制与
			 * 其他任何关系相连的关系。该构建笛卡尔积了。
			 *
			 * 我们会考虑与每个尚未包含的初始关系做笛卡尔积，无论该关系是否具有
			 * 其他连接子句。在第 2 层，如果有两个或更多无子句的初始关系，我们会
			 * 冗余地从两个方向考虑它们的连接；但这种情况并不常见，不足以为了避免
			 * 这点重复工作而增加复杂度。
			 */
			make_rels_by_clauseless_joins(root,
										  old_rel,
										  joinrels[1]);
		}
	}

	/*
	 * 现在考虑 "bushy plans"（浓密型计划）：对于 2 <= k <= level-2，将包含
	 * k 个初始关系的关系与包含 level-k 个初始关系的关系连接。
	 *
	 * 为了避免规划时间不合理地增长，我们只对存在合适连接子句（或连接顺序
	 * 限制）的关系对考虑浓密型计划连接。
	 */
	for (k = 2;; k++)
	{
		int			other_level = level - k;

		/*
		 * 由于 make_join_rel(x, y) 会同时处理 x,y 和 y,x 两种情况，我们只需
		 * 循环到中点即可。
		 */
		if (k > other_level)
			break;

		foreach(r, joinrels[k])
		{
			RelOptInfo *old_rel = (RelOptInfo *) lfirst(r);
			int			first_rel;
			ListCell   *r2;

			/*
			 * 此处可以忽略没有连接子句的关系，除非它们参与了连接顺序限制 ---
			 * 那样的话我们可能不得不强制构建浓密型连接计划。
			 */
			if (old_rel->joininfo == NIL && !old_rel->has_eclass_joins &&
				!has_join_restriction(root, old_rel))
				continue;

			if (k == other_level)	/* 仅考虑剩余关系 */
				first_rel = foreach_current_index(r) + 1;
			else
				first_rel = 0;

			for_each_from(r2, joinrels[other_level], first_rel)
			{
				RelOptInfo *new_rel = (RelOptInfo *) lfirst(r2);

				if (!bms_overlap(old_rel->relids, new_rel->relids))
				{
					/*
					 * 好的，我们可以用这对关系构建正确层级的关系。只要存在至少一个相关的
					 * 连接子句或连接顺序限制，就执行构建。
					 */
					if (have_relevant_joinclause(root, old_rel, new_rel) ||
						have_join_order_restriction(root, old_rel, new_rel))
					{
						(void) make_join_rel(root, old_rel, new_rel);
					}
				}
			}
		}
	}

	/*----------
	 * 最后手段：如果到目前为止仍未能找到任何可用连接，则强制生成一组
	 * 笛卡尔积连接。这用于处理这样一种特殊情况：所有可用关系都具有连接
	 * 子句，但我们目前还无法使用其中任何一个子句。这只可能发生在我们正在
	 * 处理某个连接子问题（子 joinlist），并且该子问题中的所有关系都只与
	 * 子问题外部的关系存在连接子句之时。例如：
	 *
	 * 		SELECT ... FROM a INNER JOIN b ON TRUE, c, d, ...
	 * 		WHERE a.w = c.x and b.y = d.z;
	 *
	 * 如果 "a INNER JOIN b" 子问题没有被展平到上层，我们必须愿意构建 a 与 b
	 * 的笛卡尔积连接；但上面的代码不会这样做，因为它认为 a 和 b 都有连接
	 * 子句。在这种情况下，我们只考虑左深和右深笛卡尔积连接（不考虑浓密型）。
	 * ----------
	 */
	if (joinrels[level] == NIL)
	{
		/*
		 * 该循环与第一个循环类似，区别在于我们总是调用
		 * make_rels_by_clauseless_joins()。
		 */
		foreach(r, joinrels[level - 1])
		{
			RelOptInfo *old_rel = (RelOptInfo *) lfirst(r);

			make_rels_by_clauseless_joins(root,
										  old_rel,
										  joinrels[1]);
		}

		/*----------
		 * 当涉及特殊连接时，对于某些 N 值可能不存在任何合法的 N 路连接方式。
		 * 例如考虑：
		 *
		 * SELECT ... FROM t1 WHERE
		 * 	 x IN (SELECT ... FROM t2,t3 WHERE ...) AND
		 * 	 y IN (SELECT ... FROM t4,t5 WHERE ...)
		 *
		 * 我们会将该查询展平为一个 5 路连接问题，但没有任何 4 路连接会被
		 * join_is_legal() 视为合法。我们必须接受在第 4 层失败，然后继续在第 5 层
		 * 发现一个可行的浓密型计划。
		 *
		 * 然而，如果没有特殊连接且没有 lateral 引用，那么 join_is_legal() 应该
		 * 永远不会失败，因此下面的健全性检查是有用的。
		 * ----------
		 */
		if (joinrels[level] == NIL &&
			root->join_info_list == NIL &&
			!root->hasLateralRTEs)
			elog(ERROR, "failed to build any %d-way joins", level);
	}
}

/*
 * make_rels_by_clause_joins
 * 	  在给定关系 "old_rel" 与其他参与了 "old_rel" 也参与的连接子句
 * 	  （或与之存在连接顺序限制）的关系之间构建连接。
 * 	  连接关系在 root->join_rel_level[join_cur_level] 中返回。
 *
 * 注意：在第 2 层以上，我们会通过多种方式生成同一个连接关系 --- 例如
 * (a join b) join c 与 (b join c) join a 是同一个 RelOptInfo，尽管第二种
 * 情况会向其中添加一组不同的 Path。这正是使用 join_rel_level 机制的原因，
 * 它会自动确保每个新的 joinrel 只被添加到列表中一次。
 *
 * "old_rel" 是待连接关系的关系项
 * "other_rels"：包含待考虑连接的其他关系的列表
 * "first_rel_idx"："other_rels" 中要考虑的第一个关系的索引
 *
 * 目前此函数仅用于 other_rels 为初始关系的情况，但也适用于连接到
 * joinrel 的情况。
 */
static void
make_rels_by_clause_joins(PlannerInfo *root,
						  RelOptInfo *old_rel,
						  List *other_rels,
						  int first_rel_idx)
{
	ListCell   *l;

	for_each_from(l, other_rels, first_rel_idx)
	{
		RelOptInfo *other_rel = (RelOptInfo *) lfirst(l);

		if (!bms_overlap(old_rel->relids, other_rel->relids) &&
			(have_relevant_joinclause(root, old_rel, other_rel) ||
			 have_join_order_restriction(root, old_rel, other_rel)))
		{
			(void) make_join_rel(root, old_rel, other_rel);
		}
	}
}

/*
 * make_rels_by_clauseless_joins
 * 	  给定一个关系 "old_rel" 和一组其他关系 "other_rels"，在 "old_rel"
 * 	  与 "other_rels" 中每个尚未包含于 "old_rel" 的成员之间创建连接关系。
 * 	  连接关系在 root->join_rel_level[join_cur_level] 中返回。
 *
 * "old_rel" 是待连接关系的关系项
 * "other_rels"：包含待考虑连接的其他关系的列表
 *
 * 目前此函数仅用于 other_rels 为初始关系的情况，但也同样适用于连接到
 * joinrel 的情况。
 */
static void
make_rels_by_clauseless_joins(PlannerInfo *root,
							  RelOptInfo *old_rel,
							  List *other_rels)
{
	ListCell   *l;

	foreach(l, other_rels)
	{
		RelOptInfo *other_rel = (RelOptInfo *) lfirst(l);

		if (!bms_overlap(other_rel->relids, old_rel->relids))
		{
			(void) make_join_rel(root, old_rel, other_rel);
		}
	}
}


/*
 * join_is_legal
 * 	   在给定查询的连接顺序约束下，判定建议的连接是否合法；如果合法，
 * 	   则确定其连接类型。
 *
 * 调用方不仅必须提供这两个关系，还必须提供它们 relids 的并集。
 * （我们也可以在本地计算 joinrelids 来简化 API，但在经过 make_join_rel 的
 * 常规路径上这会造成冗余工作。注意该值不包含此处可能需要执行的任何外连接
 * 的 RT 索引，因此它不是该连接关系的规范标识符。）
 *
 * 成功时，如果这是一个普通内连接，则 *sjinfo_p 被设为 NULL；否则被设为
 * 指向关联的 SpecialJoinInfo 节点。此外，如果给定关系需要交换顺序以匹配
 * SpecialJoinInfo 节点，则 *reversed_p 被设为 true。
 */
static bool
join_is_legal(PlannerInfo *root, RelOptInfo *rel1, RelOptInfo *rel2,
			  Relids joinrelids,
			  SpecialJoinInfo **sjinfo_p, bool *reversed_p)
{
	SpecialJoinInfo *match_sjinfo;
	bool		reversed;
	bool		unique_ified;
	bool		must_be_leftjoin;
	ListCell   *l;

	/*
	 * 确保在失败返回时输出参数已被设置。这只是为了抑制过于挑剔的编译器
	 * 发出的未初始化变量警告。
	 */
	*sjinfo_p = NULL;
	*reversed_p = false;

	/*
	 * 如果存在任何特殊连接，建议的连接可能是非法的；而且无论如何我们都必须
	 * 确定其连接类型。扫描连接信息列表以查找匹配项和冲突项。
	 */
	match_sjinfo = NULL;
	reversed = false;
	unique_ified = false;
	must_be_leftjoin = false;

	foreach(l, root->join_info_list)
	{
		SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(l);

		/*
		 * 除非该特殊连接的 RHS 与建议的连接重叠，否则该特殊连接不相关。
		 * （先检查此条件，作为快速排除大多数不相关 SJ 的快速路径。）
		 */
		if (!bms_overlap(sjinfo->min_righthand, joinrelids))
			continue;

		/*
		 * 同样，如果建议的连接完全包含在 RHS 内部（即我们仍在构建 RHS），
		 * 则该特殊连接不相关。
		 */
		if (bms_is_subset(joinrelids, sjinfo->min_righthand))
			continue;

		/*
		 * 同样，如果该 SJ 已在任一输入内部完成，则它也不相关。
		 */
		if (bms_is_subset(sjinfo->min_lefthand, rel1->relids) &&
			bms_is_subset(sjinfo->min_righthand, rel1->relids))
			continue;
		if (bms_is_subset(sjinfo->min_lefthand, rel2->relids) &&
			bms_is_subset(sjinfo->min_righthand, rel2->relids))
			continue;

		/*
		 * 如果这是一个半连接，并且我们已经在任一输入内将 RHS 与其他任何关系
		 * 连接过了，那么我们当时一定已经对 RHS 做了去重处理（见下文）。因此
		 * 在该连接路径中，该半连接不再相关。
		 */
		if (sjinfo->jointype == JOIN_SEMI)
		{
			if (bms_is_subset(sjinfo->syn_righthand, rel1->relids) &&
				!bms_equal(sjinfo->syn_righthand, rel1->relids))
				continue;
			if (bms_is_subset(sjinfo->syn_righthand, rel2->relids) &&
				!bms_equal(sjinfo->syn_righthand, rel2->relids))
				continue;
		}

		/*
		 * 如果一个输入包含 min_lefthand 而另一个包含 min_righthand，那么我们
		 * 可以在此连接处执行该 SJ。
		 *
		 * 如果匹配到多个 SJ，则拒绝；这意味着我们正在考虑的方案实际上并不合法。
		 */
		if (bms_is_subset(sjinfo->min_lefthand, rel1->relids) &&
			bms_is_subset(sjinfo->min_righthand, rel2->relids))
		{
			if (match_sjinfo)
				return false;	/* 无效的连接路径 */
			match_sjinfo = sjinfo;
			reversed = false;
		}
		else if (bms_is_subset(sjinfo->min_lefthand, rel2->relids) &&
				 bms_is_subset(sjinfo->min_righthand, rel1->relids))
		{
			if (match_sjinfo)
				return false;	/* 无效的连接路径 */
			match_sjinfo = sjinfo;
			reversed = true;
		}
		else if (sjinfo->jointype == JOIN_SEMI &&
				 bms_equal(sjinfo->syn_righthand, rel2->relids) &&
				 create_unique_paths(root, rel2, sjinfo) != NULL)
		{
			/*----------
			 * 对于半连接，我们可以通过对 RHS 去重（如果 RHS 可以去重）来将 RHS
			 * 与其他任何关系连接。只有当左侧少于 min_lefthand 而右侧包含完整 RHS
			 * 时，才会执行到这里。
			 *
			 * 考虑此类连接路径的原因可以用下面这个例子说明：
			 * 	SELECT ... FROM a,b WHERE (a.x,b.y) IN (SELECT c1,c2 FROM c)
			 * 如果我们坚持将其作为半连接执行，就必须先形成 A*B 的笛卡尔积。但如果
			 * 我们对 C 去重，该半连接就会变成普通内连接，我们就可以按任意顺序连接，
			 * 例如先将 C 连接到 A，再连接到 B。当 C 远小于 A 和 B 时，这可能带来
			 * 巨大收益。因此我们允许在此处将 C 仅与 A 或仅与 B 连接，然后由
			 * make_join_rel 正确处理该情况。
			 *
			 * 注意实际上我们在这里也会允许把去重后的 C 连接到其他某个关系 D。
			 * 虽然通常不算明智，但这是合法的；而本例程只关心合法性，不关心该连接
			 * 是否是好策略。
			 * ----------
			 */
			if (match_sjinfo)
				return false;	/* 无效的连接路径 */
			match_sjinfo = sjinfo;
			reversed = false;
			unique_ified = true;
		}
		else if (sjinfo->jointype == JOIN_SEMI &&
				 bms_equal(sjinfo->syn_righthand, rel1->relids) &&
				 create_unique_paths(root, rel1, sjinfo) != NULL)
		{
			/* 反向半连接情况 */
			if (match_sjinfo)
				return false;	/* 无效的连接路径 */
			match_sjinfo = sjinfo;
			reversed = true;
			unique_ified = true;
		}
		else
		{
			/*
			 * 否则，建议的连接与 RHS 重叠，但不是该 SJ 的有效实现。不过先别慌：
			 * 对 RHS 的违反可能之前已经在某一个或两个输入关系中发生过了，这种情况下
			 * 我们之前必定已决定允许其他某个 SJ 与此 SJ 交换。如果我们需要执行此连接
			 * 来完成 RHS 的构建，拒绝它可能会导致完全找不到任何计划。（这可能由本文件
			 * 其他地方推迟无子句连接的启发式规则引起：我们可能直到对无子句连接的一侧或
			 * 两侧执行了其他可合法交换的 SJ 之后，才会考虑在 RHS 内部执行该无子句连接。）
			 * 这一考量归结为如下规则：如果两个输入都与 RHS 重叠，我们可以允许该连接
			 * --- 它们要么完全位于 RHS 内部，要么代表先前已允许的与 RHS 外部关系的连接。
			 */
			if (bms_overlap(rel1->relids, sjinfo->min_righthand) &&
				bms_overlap(rel2->relids, sjinfo->min_righthand))
				continue;		/* 假定先前对 RHS 的违反是有效的 */

			/*
			 * 建议的连接仍可能是合法的，但这要求我们被允许通过结合律将其移入此 SJ 的
			 * RHS 中。这意味着此 SJ 必须是 LEFT 连接（不能是 SEMI 或 ANTI，更不能是
			 * FULL），且建议的连接不得与 LHS 重叠。
			 */
			if (sjinfo->jointype != JOIN_LEFT ||
				bms_overlap(joinrelids, sjinfo->min_lefthand))
				return false;	/* 无效的连接路径 */

			/*
			 * 为了合法，建议的连接必须是 LEFT 连接；否则它不能通过结合律移入此 SJ 的
			 * RHS。但我们可能尚未找到与建议的连接匹配的 SpecialJoinInfo，因此还无法
			 * 立即测试该条件。先记下此要求供后续检查。
			 */
			must_be_leftjoin = true;
		}
	}

	/*
	 * 如果违反了任何 SJ 的 RHS 且未能匹配到 LEFT SJ，则失败：建议的连接无法
	 * 通过结合律移入某个 SJ 的 RHS。
	 *
	 * 此外，如果建议连接的谓词不是严格的（strict），也要失败；我们本质上是在
	 * 检查是否可以应用外连接恒等式 3，而严格性是其必要条件。（此检查可能与
	 * make_outerjoininfo 中的检查冗余，但我不太确定，而且测试代价很低。）
	 */
	if (must_be_leftjoin &&
		(match_sjinfo == NULL ||
		 match_sjinfo->jointype != JOIN_LEFT ||
		 !match_sjinfo->lhs_strict))
		return false;			/* 无效的连接路径 */

	/*
	 * 我们还需要检查由 LATERAL 引用施加的约束。
	 */
	if (root->hasLateralRTEs)
	{
		bool		lateral_fwd;
		bool		lateral_rev;
		Relids		join_lateral_rels;

		/*
		 * 建议的两个关系可能各自包含对对方的 lateral 引用，这种情况下无法执行连接。
		 * 如果只在单方向存在 lateral 引用，那么连接必须通过嵌套循环实现，且含有
		 * lateral 引用的关系必须位于内侧。如果该连接匹配的 SJ 无法通过这种嵌套循环
		 * 实现，则无法执行连接。
		 *
		 * 此外，如果 lateral 引用只是间接的，我们应该拒绝该连接；必须先与引用链
		 * 所经过的关系进行连接。
		 */
		lateral_fwd = bms_overlap(rel1->relids, rel2->lateral_relids);
		lateral_rev = bms_overlap(rel2->relids, rel1->lateral_relids);
		if (lateral_fwd && lateral_rev)
			return false;		/* 两个方向都存在 lateral 引用 */
		if (lateral_fwd)
		{
			/* 必须作为 rel1 在左侧的嵌套循环实现 */
			if (match_sjinfo &&
				(reversed ||
				 unique_ified ||
				 match_sjinfo->jointype == JOIN_FULL))
				return false;	/* 无法作为嵌套循环实现 */
			/* 检查是否存在从 rel2 到 rel1 的直接引用 */
			if (!bms_overlap(rel1->relids, rel2->direct_lateral_relids))
				return false;	/* 只有间接引用，因此拒绝 */
		}
		else if (lateral_rev)
		{
			/* 必须作为 rel2 在左侧的嵌套循环实现 */
			if (match_sjinfo &&
				(!reversed ||
				 unique_ified ||
				 match_sjinfo->jointype == JOIN_FULL))
				return false;	/* 无法作为嵌套循环实现 */
			/* 检查是否存在从 rel1 到 rel2 的直接引用 */
			if (!bms_overlap(rel2->relids, rel1->direct_lateral_relids))
				return false;	/* 只有间接引用，因此拒绝 */
		}

		/*
		 * 如果接受此连接，LATERAL 引用还可能在后续引发问题：如果该连接的最小
		 * 参数化包含任何必须位于与该连接关系进行外连接的内侧的关系，那么就永远
		 * 不可能使用此连接来构建完整查询。我们应该拒绝此连接，不仅因为这能节省
		 * 工作，还因为如果不拒绝，无子句连接的启发式规则可能会认为该连接合法就
		 * 意味着不需要形成其他某些连接关系，从而导致完全找不到任何计划。我们不仅
		 * 要考虑直接位于与该 joinrel 进行的外连接内侧的关系，还要考虑间接如此的
		 * 关系，因此要搜索并找出所有这类关系。
		 */
		join_lateral_rels = min_join_parameterization(root, joinrelids,
													  rel1, rel2);
		if (join_lateral_rels)
		{
			Relids		join_plus_rhs = bms_copy(joinrelids);
			bool		more;

			do
			{
				more = false;
				foreach(l, root->join_info_list)
				{
					SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(l);

					/* 忽略全外连接 --- 它们的顺序是预先确定的 */
					if (sjinfo->jointype == JOIN_FULL)
						continue;

					if (bms_overlap(sjinfo->min_lefthand, join_plus_rhs) &&
						!bms_is_subset(sjinfo->min_righthand, join_plus_rhs))
					{
						join_plus_rhs = bms_add_members(join_plus_rhs,
														sjinfo->min_righthand);
						more = true;
					}
				}
			} while (more);
			if (bms_overlap(join_plus_rhs, join_lateral_rels))
				return false;	/* 将无法连接到某个 RHS 关系 */

			/*
			 * 此外，最小参数化不仅可能包含基本关系的 relid，还可能包含外连接的 relid。
			 * 在这种情况下，lateral 所需的值是该外连接的输出，因此该外连接必须在严格
			 * 位于此连接外侧的位置形成，才能向其提供该值。如果形成该外连接所需的任何
			 * 关系位于 join_plus_rhs 中，这是不可能的，因为所有这些关系都必须连接到
			 * 此连接自身的连接树中。如果我们仍然接受此连接，它的每条路径都会需要一个
			 * 永远无法提供的参数，因此它永远无法出现在完整计划中。
			 */
			if (bms_overlap(join_lateral_rels, root->outer_join_rels))
			{
				foreach(l, root->join_info_list)
				{
					SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(l);

					if (!bms_is_member(sjinfo->ojrelid, join_lateral_rels))
						continue;
					if (bms_overlap(join_plus_rhs, sjinfo->min_lefthand) ||
						bms_overlap(join_plus_rhs, sjinfo->min_righthand))
						return false;	/* 无法在该连接外侧形成 OJ */
				}
			}
		}
	}

	/* 否则这是一个有效的连接 */
	*sjinfo_p = match_sjinfo;
	*reversed_p = reversed;
	return true;
}

/*
 * init_dummy_sjinfo
 *    为分别由 left_relids 和 right_relids 指定的左右关系之间的普通内连接
 *    填充给定的 SpecialJoinInfo。
 *
 * 通常，内连接没有关联的 SpecialJoinInfo 节点。但参与连接规划的某些函数
 * 需要一个至少包含正在连接哪些关系之信息的节点。因此我们在这里初始化
 * 该信息。
 */
void
init_dummy_sjinfo(SpecialJoinInfo *sjinfo, Relids left_relids,
				  Relids right_relids)
{
	sjinfo->type = T_SpecialJoinInfo;
	sjinfo->min_lefthand = left_relids;
	sjinfo->min_righthand = right_relids;
	sjinfo->syn_lefthand = left_relids;
	sjinfo->syn_righthand = right_relids;
	sjinfo->jointype = JOIN_INNER;
	sjinfo->ojrelid = 0;
	sjinfo->commute_above_l = NULL;
	sjinfo->commute_above_r = NULL;
	sjinfo->commute_below_l = NULL;
	sjinfo->commute_below_r = NULL;
	/* 我们不费力去使剩余字段保持有效 */
	sjinfo->lhs_strict = false;
	sjinfo->semi_can_btree = false;
	sjinfo->semi_can_hash = false;
	sjinfo->semi_operators = NIL;
	sjinfo->semi_rhs_exprs = NIL;
}

/*
 * make_join_rel
 * 	   查找或创建一个表示给定两个关系之连接的连接 RelOptInfo，并向其中
 * 	   添加以这两个关系分别作为外侧和内侧关系而创建的路径信息。
 * 	   （该连接关系可能已经包含由组成相同基本关系集合的其他关系对生成的
 * 	   路径。）
 *
 * 注意：如果尝试的连接无效，则返回 NULL。这在处理外连接，或已转换为连接
 * 的 IN 或 EXISTS 子句时可能发生。
 */
RelOptInfo *
make_join_rel(PlannerInfo *root, RelOptInfo *rel1, RelOptInfo *rel2)
{
	Relids		joinrelids;
	SpecialJoinInfo *sjinfo;
	bool		reversed;
	List	   *pushed_down_joins = NIL;
	SpecialJoinInfo sjinfo_data;
	RelOptInfo *joinrel;
	List	   *restrictlist;

	/* 我们永远不应该尝试连接两个有重叠的关系集合。 */
	Assert(!bms_overlap(rel1->relids, rel2->relids));

	/* 构建标识该 joinrel 的 Relids 集合（暂不包含 OJ）。 */
	joinrelids = bms_union(rel1->relids, rel2->relids);

	/* 检查合法性并确定连接类型。 */
	if (!join_is_legal(root, rel1, rel2, joinrelids,
					   &sjinfo, &reversed))
	{
		/* 无效的连接路径 */
		bms_free(joinrelids);
		return NULL;
	}

	/*
	 * 添加外连接 relid 以形成规范的 relids。除 sjinfo 本身之外的所有新增外连接
	 * 都会追加到 pushed_down_joins 中。
	 */
	joinrelids = add_outer_joins_to_relids(root, joinrelids, sjinfo,
										   &pushed_down_joins);

	/* 如果需要，交换关系以匹配连接信息。 */
	if (reversed)
	{
		RelOptInfo *trel = rel1;

		rel1 = rel2;
		rel2 = trel;
	}

	/*
	 * 如果是普通内连接，我们就不会在 join_info_list 中找到任何项。构造一个
	 * SpecialJoinInfo，以便选择率估算函数知道正在连接什么。
	 */
	if (sjinfo == NULL)
	{
		sjinfo = &sjinfo_data;
		init_dummy_sjinfo(sjinfo, rel1->relids, rel2->relids);
	}

	/*
	 * 查找或构建连接 RelOptInfo，并计算与该特定连接配套的约束列表。
	 */
	joinrel = build_join_rel(root, joinrelids, rel1, rel2,
							 sjinfo, pushed_down_joins,
							 &restrictlist);

	/*
	 * 如果已经证明该连接为空，我们就不需要再为它考虑任何路径。
	 */
	if (is_dummy_rel(joinrel))
	{
		bms_free(joinrelids);
		return joinrel;
	}

	/* 如果可能，为 "joinrel" 构建分组连接关系。 */
	make_grouped_join_rel(root, rel1, rel2, joinrel, sjinfo,
						  restrictlist);

	/* 向该连接关系添加路径。 */
	populate_joinrel_with_paths(root, rel1, rel2, joinrel, sjinfo,
								restrictlist);

	bms_free(joinrelids);

	return joinrel;
}

/*
 * add_outer_joins_to_relids
 * 	  向 input_relids 添加 relid，以表示将在此连接处计算的任意外连接。
 *
 * input_relids 是两个输入关系 relid 集合的并集。注意我们会原地修改它并
 * 返回它；如果需要保留独立副本，调用方必须先调用 bms_copy()。
 *
 * sjinfo 表示正在执行的连接。
 *
 * 如果当前连接完成了任何根据外连接恒等式 3 下推的外连接的计算，这些 relid
 * 将连同 sjinfo 自身的 relid 一起添加到结果中。如果 pushed_down_joins
 * 不为 NULL，则此类新增外连接的 SpecialJoinInfo 也会被追加到
 * *pushed_down_joins 中（因此调用方必须将其初始化为 NIL）。
 */
Relids
add_outer_joins_to_relids(PlannerInfo *root, Relids input_relids,
						  SpecialJoinInfo *sjinfo,
						  List **pushed_down_joins)
{
	/* 如果这不是带已分配 relid 的外连接，则无需执行任何操作。 */
	if (sjinfo == NULL || sjinfo->ojrelid == 0)
		return input_relids;

	/*
	 * 如果不是左连接，我们没有任何规则允许以非语法顺序执行它，因此直接形成
	 * 语法上的 relid 集合即可。（这只是一个快速退出测试；无论如何我们都会
	 * 得出相同结论，因为它的 commute_below_l 和 commute_above_l 集合必然为空。）
	 */
	if (sjinfo->jointype != JOIN_LEFT)
		return bms_add_member(input_relids, sjinfo->ojrelid);

	/*
	 * 如果该连接已根据 OJ 恒等式 3 被下推到某个在语法上更低层的左连接的 RHS 中，
	 * 我们就不能添加该 OJ relid。（如果已被下推，我们就不能声称其输出代表了其
	 * RHS 的最终状态。）此时也不会有其他可添加的 OJ，因此直接结束。
	 */
	if (!bms_is_subset(sjinfo->commute_below_l, input_relids))
		return input_relids;

	/* 可以添加该 OJ 自身的 relid */
	input_relids = bms_add_member(input_relids, sjinfo->ojrelid);

	/*
	 * 相反，如果我们现在正在形成这样一对可交换 OJ 的最终结果，就到了添加那些
	 * 被下推连接 relid 的时候了。如果该连接从来就不是可上推的候选者，则可以
	 * 跳过此步骤。
	 */
	if (sjinfo->commute_above_l)
	{
		Relids		commute_above_rels = bms_copy(sjinfo->commute_above_l);
		ListCell   *lc;

		/*
		 * 当前连接可能完成多个被下推连接的置空（nulling）操作，因此我们必须检查
		 * 所有 SpecialJoinInfo。由于 join_info_list 是按自底向上顺序构建的，只需
		 * 遍历一次即可：某次循环迭代中添加的 ojrelid 不会影响先前迭代的决策。
		 */
		foreach(lc, root->join_info_list)
		{
			SpecialJoinInfo *othersj = (SpecialJoinInfo *) lfirst(lc);

			if (othersj == sjinfo ||
				othersj->ojrelid == 0 || othersj->jointype != JOIN_LEFT)
				continue;		/* 肯定不感兴趣 */

			if (!bms_is_member(othersj->ojrelid, commute_above_rels))
				continue;

			/* 如果尚未存在但现在条件已满足，则添加它 */
			if (!bms_is_member(othersj->ojrelid, input_relids) &&
				bms_is_subset(othersj->min_lefthand, input_relids) &&
				bms_is_subset(othersj->min_righthand, input_relids) &&
				bms_is_subset(othersj->commute_below_l, input_relids))
			{
				input_relids = bms_add_member(input_relids, othersj->ojrelid);
				/* 如果调用方要求，则报告此类被下推的外连接 */
				if (pushed_down_joins != NULL)
					*pushed_down_joins = lappend(*pushed_down_joins, othersj);

				/*
				 * 我们还必须检查所有可能与 othersj 交换的连接。它们同样一定在
				 * join_info_list 中排在 othersj 之后，因此可以在本循环的后续迭代中访问它们。
				 */
				commute_above_rels = bms_add_members(commute_above_rels,
													 othersj->commute_above_l);
			}
		}
	}

	return input_relids;
}

/*
 * make_grouped_join_rel
 * 	  如果即时聚合（eager aggregation）适用且所产生的分组路径被认为有用，
 * 	  则为给定的 "joinrel" 构建一个分组连接关系。
 *
 * 为连接关系生成分组路径有两种策略：
 *
 * 1. 将一个已分组（部分聚合）的输入关系与一个未分组的输入连接
 * （例如，AGG(B) JOIN A）。
 *
 * 2. 在现有的未分组连接路径之上应用部分聚合（排序或哈希）
 * （例如，AGG(A JOIN B)）。
 *
 * 为了限制规划开销并避免备选方案爆炸，我们采用这样一种策略：只将部分聚合
 * 下推到连接树中被认为有用的最低可能层级。也就是说，如果可以使用第一种策略
 * 构建分组路径，我们就在同一连接层级跳过对第二种策略的考虑。
 *
 * 此外，如果有多个可应用部分聚合的最低有用层级，例如在包含关系 A、B 和 C
 * 的连接树中，"AGG(A JOIN B) JOIN C" 和 "A JOIN AGG(B JOIN C)" 都是有效的
 * 放置位置，我们只选择在连接搜索期间最先遇到的那一个。这避免了对同一分组
 * 关系基于不同聚合放置位置生成多个版本。
 *
 * 这些启发式规则还确保同一分组关系的所有分组路径产生相同的行集，这是规划器
 * 中的一个基本假设。
 */
static void
make_grouped_join_rel(PlannerInfo *root, RelOptInfo *rel1,
					  RelOptInfo *rel2, RelOptInfo *joinrel,
					  SpecialJoinInfo *sjinfo, List *restrictlist)
{
	RelOptInfo *grouped_rel;
	RelOptInfo *grouped_rel1;
	RelOptInfo *grouped_rel2;
	bool		rel1_empty;
	bool		rel2_empty;
	Relids		apply_agg_at;

	/*
	 * 如果没有聚合表达式或分组表达式，则无法进行即时聚合。
	 */
	if (root->agg_clause_list == NIL ||
		root->group_expr_list == NIL)
		return;

	/* 获取两个输入关系的分组关系 */
	grouped_rel1 = rel1->grouped_rel;
	grouped_rel2 = rel2->grouped_rel;

	rel1_empty = (grouped_rel1 == NULL || IS_DUMMY_REL(grouped_rel1));
	rel2_empty = (grouped_rel2 == NULL || IS_DUMMY_REL(grouped_rel2));

	/* 查找或构建此 joinrel 的分组 joinrel */
	grouped_rel = joinrel->grouped_rel;
	if (grouped_rel == NULL)
	{
		RelAggInfo *agg_info = NULL;

		/*
		 * 准备为此连接关系创建分组路径所需的信息。
		 */
		agg_info = create_rel_agg_info(root, joinrel, rel1_empty == rel2_empty);
		if (agg_info == NULL)
			return;

		/*
		 * 如果给定连接关系的分组路径被认为无用，且无法通过连接已分组的输入关系来
		 * 构建分组路径，则跳过构建分组连接关系。
		 */
		if (!agg_info->agg_useful &&
			(rel1_empty == rel2_empty))
			return;

		/* 构建该分组关系 */
		grouped_rel = build_grouped_rel(root, joinrel);
		grouped_rel->reltarget = agg_info->target;

		if (rel1_empty != rel2_empty)
		{
			/*
			 * 如果恰好有一个已分组的输入关系，那么我们可以通过连接输入关系来构建分组
			 * 路径。基于输入关系设置该分组连接关系的大小估算，并将应用部分聚合的 relid
			 * 集合更新为该已分组输入关系的集合。
			 */
			set_joinrel_size_estimates(root, grouped_rel,
									   rel1_empty ? rel1 : grouped_rel1,
									   rel2_empty ? rel2 : grouped_rel2,
									   sjinfo, restrictlist);
			agg_info->apply_agg_at = rel1_empty ?
				grouped_rel2->agg_info->apply_agg_at :
				grouped_rel1->agg_info->apply_agg_at;
		}
		else
		{
			/*
			 * 否则，可以通过在现有的未分组连接路径之上应用部分聚合来构建分组路径。
			 * 根据估算的组数设置该分组连接关系的大小估算，并记录应用部分聚合的 relid
			 * 集合。注意如果后续确定可以通过连接其他输入关系来构建分组路径，这些值
			 * 可能会被更新。
			 */
			grouped_rel->rows = agg_info->grouped_rows;
			agg_info->apply_agg_at = bms_copy(joinrel->relids);
		}

		grouped_rel->agg_info = agg_info;
		joinrel->grouped_rel = grouped_rel;
	}

	Assert(IS_GROUPED_REL(grouped_rel));

	/* 我们可能已经证明此分组连接关系为哑关系（dummy）。 */
	if (IS_DUMMY_REL(grouped_rel))
		return;

	/*
	 * 如果没有已分组的输入关系，则无需操作。此外，目前不支持连接两个已分组
	 * 关系。
	 */
	if (rel1_empty == rel2_empty)
		return;

	/*
	 * 获取给定输入关系中应用部分聚合的 relid 集合。
	 */
	apply_agg_at = rel1_empty ?
		grouped_rel2->agg_info->apply_agg_at :
		grouped_rel1->agg_info->apply_agg_at;

	/*
	 * 如果不是指定层级，则跳过构建分组路径。
	 *
	 * 一个例外是当它是先前记录层级的子集时。在这种情况下，我们需要将指定层级
	 * 更新为当前层级，并相应地调整分组连接关系的大小估算。例如，假设部分聚合
	 * 可以应用于 (B JOIN C) 之上。如果我们先将连接构建为 ((A JOIN B) JOIN C)，
	 * 就会将指定层级记录为包含全部三个关系 (A B C)。后来当我们考虑
	 * (A JOIN (B JOIN C)) 时，会直接遇到更小的 (B C) 连接层级。由于这是先前
	 * 层级的子集且对于部分聚合仍然有效，我们把指定层级更新为 (B C)，并相应
	 * 调整大小估算。
	 */
	if (!bms_equal(apply_agg_at, grouped_rel->agg_info->apply_agg_at))
	{
		if (bms_is_subset(apply_agg_at, grouped_rel->agg_info->apply_agg_at))
		{
			/* 调整该分组连接关系的大小估算。 */
			set_joinrel_size_estimates(root, grouped_rel,
									   rel1_empty ? rel1 : grouped_rel1,
									   rel2_empty ? rel2 : grouped_rel2,
									   sjinfo, restrictlist);
			grouped_rel->agg_info->apply_agg_at = apply_agg_at;
		}
		else
			return;
	}

	/* 为该分组连接关系生成路径。 */
	populate_joinrel_with_paths(root,
								rel1_empty ? rel1 : grouped_rel1,
								rel2_empty ? rel2 : grouped_rel2,
								grouped_rel,
								sjinfo,
								restrictlist);
}

/*
 * populate_joinrel_with_paths
 * 	  为给定的待连接关系对向指定的 joinrel 添加路径。SpecialJoinInfo
 * 	  提供有关该连接的详细信息，而 restrictlist 包含适用于该对连接关系
 * 	  的连接子句和其他子句。
 */
static void
populate_joinrel_with_paths(PlannerInfo *root, RelOptInfo *rel1,
							RelOptInfo *rel2, RelOptInfo *joinrel,
							SpecialJoinInfo *sjinfo, List *restrictlist)
{
	RelOptInfo *unique_rel2;

	/*
	 * 考虑将每个关系分别作为外侧和内侧关系来生成路径。根据连接类型，一个可证明
	 * 为空的外侧或内侧关系可能意味着该连接也可证明为空；这种情况下丢弃此前
	 * 计算的所有路径并将该连接标记为哑关系（dummy）。（我们之所以这样做，是
	 * 因为多元素连接的哑关系特性有可能只在特定的构建路径上才显现出来。）
	 *
	 * 此外，一个可证明为常量 FALSE 的连接约束通常意味着我们可以跳过对连接
	 * 一侧或两侧的求值。我们通过将相应的关系标记为哑关系来实现这一点。对于
	 * 外连接，一个已下推的常量 FALSE 约束仍意味着整个连接是哑关系，而未下推
	 * 的常量 FALSE 约束则意味着没有内侧行会匹配，因此我们可以把内侧关系视作
	 * 哑关系。
	 *
	 * 我们只需要考虑出现在 join_info_list 中的连接类型，外加 JOIN_INNER。
	 */
	switch (sjinfo->jointype)
	{
		case JOIN_INNER:
			if (is_dummy_rel(rel1) || is_dummy_rel(rel2) ||
				restriction_is_constant_false(restrictlist, joinrel, false))
			{
				mark_dummy_rel(joinrel);
				break;
			}
			add_paths_to_joinrel(root, joinrel, rel1, rel2,
								 JOIN_INNER, sjinfo,
								 restrictlist);
			add_paths_to_joinrel(root, joinrel, rel2, rel1,
								 JOIN_INNER, sjinfo,
								 restrictlist);
			break;
		case JOIN_LEFT:
			if (is_dummy_rel(rel1) ||
				restriction_is_constant_false(restrictlist, joinrel, true))
			{
				mark_dummy_rel(joinrel);
				break;
			}
			if (restriction_is_constant_false(restrictlist, joinrel, false) &&
				bms_is_subset(rel2->relids, sjinfo->syn_righthand))
				mark_dummy_rel(rel2);
			add_paths_to_joinrel(root, joinrel, rel1, rel2,
								 JOIN_LEFT, sjinfo,
								 restrictlist);
			add_paths_to_joinrel(root, joinrel, rel2, rel1,
								 JOIN_RIGHT, sjinfo,
								 restrictlist);
			break;
		case JOIN_FULL:
			if ((is_dummy_rel(rel1) && is_dummy_rel(rel2)) ||
				restriction_is_constant_false(restrictlist, joinrel, true))
			{
				mark_dummy_rel(joinrel);
				break;
			}
			add_paths_to_joinrel(root, joinrel, rel1, rel2,
								 JOIN_FULL, sjinfo,
								 restrictlist);
			add_paths_to_joinrel(root, joinrel, rel2, rel1,
								 JOIN_FULL, sjinfo,
								 restrictlist);

			/*
			 * 如果存在不可归并也不可哈希的连接过滤条件，我们可能无法构建出任何有效
			 * 计划。在此处报错，以便给出还算有用的错误信息。（由于全外连接的规划
			 * 没有灵活性，后续换用另一对输入关系也不可能成功。）
			 */
			if (joinrel->pathlist == NIL)
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
						 errmsg("FULL JOIN is only supported with merge-joinable or hash-joinable join conditions")));
			break;
		case JOIN_SEMI:

			/*
			 * 我们面对的可能是一个普通半连接，也可能是一种没有足够关系来执行半连接、
			 * 但可以先对 RHS 去重再执行内连接的情况（见 join_is_legal 中的注释）。
			 * 在后一种情况下，我们不能应用 JOIN_SEMI 连接。
			 */
			if (bms_is_subset(sjinfo->min_lefthand, rel1->relids) &&
				bms_is_subset(sjinfo->min_righthand, rel2->relids))
			{
				if (is_dummy_rel(rel1) || is_dummy_rel(rel2) ||
					restriction_is_constant_false(restrictlist, joinrel, false))
				{
					mark_dummy_rel(joinrel);
					break;
				}
				add_paths_to_joinrel(root, joinrel, rel1, rel2,
									 JOIN_SEMI, sjinfo,
									 restrictlist);
				add_paths_to_joinrel(root, joinrel, rel2, rel1,
									 JOIN_RIGHT_SEMI, sjinfo,
									 restrictlist);
			}

			/*
			 * 如果我们知道如何对 RHS 去重，并且某个输入关系恰好就是 RHS（而不是其
			 * 超集），就可以考虑先对其进行去重再执行常规连接。（这里的
			 * create_unique_paths 检查可能与 join_is_legal 所做的检查冗余，但即使
			 * 如此，因为有缓存所以该检查代价很低。因此还是再测试一遍以确保安全。）
			 */
			if (bms_equal(sjinfo->syn_righthand, rel2->relids) &&
				(unique_rel2 = create_unique_paths(root, rel2, sjinfo)) != NULL)
			{
				if (is_dummy_rel(rel1) || is_dummy_rel(rel2) ||
					restriction_is_constant_false(restrictlist, joinrel, false))
				{
					mark_dummy_rel(joinrel);
					break;
				}
				add_paths_to_joinrel(root, joinrel, rel1, unique_rel2,
									 JOIN_UNIQUE_INNER, sjinfo,
									 restrictlist);
				add_paths_to_joinrel(root, joinrel, unique_rel2, rel1,
									 JOIN_UNIQUE_OUTER, sjinfo,
									 restrictlist);
			}
			break;
		case JOIN_ANTI:
			if (is_dummy_rel(rel1) ||
				restriction_is_constant_false(restrictlist, joinrel, true))
			{
				mark_dummy_rel(joinrel);
				break;
			}
			if (restriction_is_constant_false(restrictlist, joinrel, false) &&
				bms_is_subset(rel2->relids, sjinfo->syn_righthand))
				mark_dummy_rel(rel2);
			add_paths_to_joinrel(root, joinrel, rel1, rel2,
								 JOIN_ANTI, sjinfo,
								 restrictlist);
			add_paths_to_joinrel(root, joinrel, rel2, rel1,
								 JOIN_RIGHT_ANTI, sjinfo,
								 restrictlist);
			break;
		default:
			/* 此处不应出现其他值 */
			elog(ERROR, "unrecognized join type: %d", (int) sjinfo->jointype);
			break;
	}

	/* 如果可能，应用分区级连接技术。 */
	try_partitionwise_join(root, rel1, rel2, joinrel, sjinfo, restrictlist);
}


/*
 * have_join_order_restriction
 * 		检测两个关系是否应连接以满足由特殊连接或 lateral 连接引发的
 * 		连接顺序限制。
 *
 * 实际上此函数总是与 have_relevant_joinclause() 一起使用，因此本可以
 * 合并到那个函数中，但把两个关注点分开似乎更清晰。我们需要此测试是因为
 * 存在一些退化情况，其中必须执行无子句连接以满足连接顺序限制。此外，
 * 如果一个关系对另一个关系有 lateral 引用，或者计算某个 PHV 同时需要
 * 这两个关系，那么即使连接将是无子句的，我们也应考虑连接它们。
 *
 * 注意：这只在退化外连接的一侧包含多个关系、或者 IN/EXISTS 的 RHS 内部
 * 需要无子句连接时才会成为问题；否则我们会通过 join_search_one_level()
 * 中的 "最后手段" 分支找到连接路径。如果我们愿意在 "最后手段" 分支中
 * 尝试浓密型计划，就可以省去此测试，但那样似乎效率低得多。
 */
bool
have_join_order_restriction(PlannerInfo *root,
							RelOptInfo *rel1, RelOptInfo *rel2)
{
	bool		result = false;
	ListCell   *l;

	/*
	 * 如果任一侧对另一侧有直接 lateral 引用，则不管外连接方面的考虑，都尝试
	 * 连接。
	 */
	if (bms_overlap(rel1->relids, rel2->direct_lateral_relids) ||
		bms_overlap(rel2->relids, rel1->direct_lateral_relids))
		return true;

	/*
	 * 类似地，如果计算某个 PlaceHolderVar 同时需要这两个关系，则不管外连接
	 * 方面的考虑，都尝试连接。（这不太理想，因为具有很大 eval_at 集合的 PHV
	 * 会导致考虑大量可能无用的连接；但不这样做可能会导致我们完全无法构建出
	 * 计划。）
	 */
	foreach(l, root->placeholder_list)
	{
		PlaceHolderInfo *phinfo = (PlaceHolderInfo *) lfirst(l);

		if (bms_is_subset(rel1->relids, phinfo->ph_eval_at) &&
			bms_is_subset(rel2->relids, phinfo->ph_eval_at))
			return true;
	}

	/*
	 * 这两个关系可能对应于一个退化外连接的左右两侧，即没有任何连接子句提及
	 * 不可空侧的那种外连接；在这种情况下，我们应该强制执行该连接。
	 *
	 * 此外，这两个关系也可能代表一个必须完成以构建某个外连接 LHS 或 RHS 的
	 * 无子句连接。
	 */
	foreach(l, root->join_info_list)
	{
		SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(l);

		/* 忽略全外连接 --- 其他机制会处理它们 */
		if (sjinfo->jointype == JOIN_FULL)
			continue;

		/* 能否用这两个关系执行该 SJ？ */
		if (bms_is_subset(sjinfo->min_lefthand, rel1->relids) &&
			bms_is_subset(sjinfo->min_righthand, rel2->relids))
		{
			result = true;
			break;
		}
		if (bms_is_subset(sjinfo->min_lefthand, rel2->relids) &&
			bms_is_subset(sjinfo->min_righthand, rel1->relids))
		{
			result = true;
			break;
		}

		/*
		 * 我们是否可能需要连接这两个关系来完成 RHS 的构建？这里必须使用 "overlap"
		 * 测试，因为任一关系中可能包含已证明可与此 SJ 交换的更低层 SJ。
		 */
		if (bms_overlap(sjinfo->min_righthand, rel1->relids) &&
			bms_overlap(sjinfo->min_righthand, rel2->relids))
		{
			result = true;
			break;
		}

		/* LHS 同理。 */
		if (bms_overlap(sjinfo->min_lefthand, rel1->relids) &&
			bms_overlap(sjinfo->min_lefthand, rel2->relids))
		{
			result = true;
			break;
		}
	}

	/*
	 * 如果任一输入关系能够合法地通过连接子句与其他任何关系连接，我们就不会
	 * 强制执行此连接。这本质上意味着将无子句的浓密型连接推迟到尽可能晚。
	 * 原因在于，当连接树高处存在连接顺序限制（即 LHS 或 RHS 内部有很多关系）
	 * 时，如果不这样做，我们会耗费大量精力去考虑其 LHS 或 RHS 内部非常
	 * 愚蠢的连接组合。
	 */
	if (result)
	{
		if (has_legal_joinclause(root, rel1) ||
			has_legal_joinclause(root, rel2))
			result = false;
	}

	return result;
}


/*
 * has_join_restriction
 * 		检测指定关系是否因为处于外连接或 IN (sub-SELECT) 内部，或者参与
 * 		了任何 LATERAL 引用或多关系 PHV，而具有连接顺序限制。
 *
 * 本质上，这测试的是 have_join_order_restriction() 能否在该关系与某个
 * 其他关系之间成功。有时误报 "true" 也没关系。（因此，我们不费力去执行
 * 代价相对较高的 has_legal_joinclause 测试。）
 */
static bool
has_join_restriction(PlannerInfo *root, RelOptInfo *rel)
{
	ListCell   *l;

	if (rel->lateral_relids != NULL || rel->lateral_referencers != NULL)
		return true;

	foreach(l, root->placeholder_list)
	{
		PlaceHolderInfo *phinfo = (PlaceHolderInfo *) lfirst(l);

		if (bms_is_subset(rel->relids, phinfo->ph_eval_at) &&
			!bms_equal(rel->relids, phinfo->ph_eval_at))
			return true;
	}

	foreach(l, root->join_info_list)
	{
		SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(l);

		/* 忽略全外连接 --- 其他机制会保留它们的顺序 */
		if (sjinfo->jointype == JOIN_FULL)
			continue;

		/* 如果该 SJ 已包含于 rel 中，则忽略 */
		if (bms_is_subset(sjinfo->min_lefthand, rel->relids) &&
			bms_is_subset(sjinfo->min_righthand, rel->relids))
			continue;

		/* 如果与 LHS 或 RHS 重叠但并未包含该 SJ，则受限制 */
		if (bms_overlap(sjinfo->min_lefthand, rel->relids) ||
			bms_overlap(sjinfo->min_righthand, rel->relids))
			return true;
	}

	return false;
}


/*
 * has_legal_joinclause
 * 		检测指定关系是否能够通过连接子句合法地连接到任何其他关系。
 *
 * 我们只考虑连接到当前 initial_rels 列表中的单个其他关系。这在大多数实际
 * 查询中足以获得 "true" 结果，而偶尔误判 "false" 只会多花一点规划时间。
 * 这样限制的原因在于，若考虑连接到其他连接关系，就需要证明另一个连接关系
 * 可以合法地形成，而对于一个仅用于节省规划时间的启发式规则来说这太麻烦了。
 * （注意：我们必须查看 initial_rels 而非整个查询，因为在规划某个子 joinlist
 * 时，即使存在链接到查询其他部分的连接子句，我们也可能被迫在 initial_rels
 * 内部执行无子句连接。）
 */
static bool
has_legal_joinclause(PlannerInfo *root, RelOptInfo *rel)
{
	ListCell   *lc;

	foreach(lc, root->initial_rels)
	{
		RelOptInfo *rel2 = (RelOptInfo *) lfirst(lc);

		/* 忽略已经位于 "rel" 中的关系 */
		if (bms_overlap(rel->relids, rel2->relids))
			continue;

		if (have_relevant_joinclause(root, rel, rel2))
		{
			Relids		joinrelids;
			SpecialJoinInfo *sjinfo;
			bool		reversed;

			/* join_is_legal 需要并集的 relids */
			joinrelids = bms_union(rel->relids, rel2->relids);

			if (join_is_legal(root, rel, rel2, joinrelids,
							  &sjinfo, &reversed))
			{
				/* 是的，这可以工作 */
				bms_free(joinrelids);
				return true;
			}

			bms_free(joinrelids);
		}
	}

	return false;
}


/*
 * is_dummy_rel --- 关系是否已被证明为空？
 */
bool
is_dummy_rel(RelOptInfo *rel)
{
	Path	   *path;

	/*
	 * 已知为哑关系的关系将只有一条路径，即无子节点的 Append。（即使不知为何
	 * 它有多条路径，无子节点的 Append 代价也为零，因此应该位于 pathlist 的
	 * 最前面。）
	 */
	if (rel->pathlist == NIL)
		return false;
	path = (Path *) linitial(rel->pathlist);

	/*
	 * 起初，哑路径只是无子节点的 Append。但在后续规划阶段，我们可能会在其上
	 * 挂一个 ProjectSetPath 和/或 ProjectionPath，因为 Append 无法做投影。
	 * 与其对可能出现的组合做假设，不如顺着找到的路径向下遍历。
	 */
	for (;;)
	{
		if (IsA(path, ProjectionPath))
			path = ((ProjectionPath *) path)->subpath;
		else if (IsA(path, ProjectSetPath))
			path = ((ProjectSetPath *) path)->subpath;
		else
			break;
	}
	if (IS_DUMMY_APPEND(path))
		return true;
	return false;
}

/*
 * 将关系标记为已证明为空。
 *
 * 在 GEQO 规划期间，此函数可能对同一个 baserel 结构体被调用不止一次，
 * 因此值得检查该关系是否已经被标记为哑关系。
 *
 * 此外，在 GEQO 连接规划期间调用时，我们处于一个短生命周期的内存上下文中。
 * 我们必须确保附加在 baserel 上的哑路径在 GEQO 周期之后依然存活，否则
 * 该 baserel 在后续 GEQO 周期中会被破坏。另一方面，在 GEQO 期间标记一个
 * joinrel 时，我们不希望哑路径弄脏主规划上下文。最终最好的解决办法是显式
 * 在给定 RelOptInfo 所在的同一个内存上下文中创建哑路径。
 */
void
mark_dummy_rel(RelOptInfo *rel)
{
	MemoryContext oldcontext;
	AppendPathInput in = {0};

	/* 已经标记过了？ */
	if (is_dummy_rel(rel))
		return;

	/* 否，因此选择正确的内存上下文来创建哑路径 */
	oldcontext = MemoryContextSwitchTo(GetMemoryChunkContext(rel));

	/* 设置哑关系的大小估算 */
	rel->rows = 0;

	/* 清除此前选中的任何路径 */
	rel->pathlist = NIL;
	rel->partial_pathlist = NIL;

	/* 建立哑路径 */
	add_path(rel, (Path *) create_append_path(NULL, rel, in,
											  NIL, rel->lateral_relids,
											  0, false, -1));

	/* 设置或更新 cheapest_total_path 及相关字段 */
	set_cheapest(rel);

	MemoryContextSwitchTo(oldcontext);
}


/*
 * restriction_is_constant_false --- 约束列表是否仅为 FALSE？
 *
 * 在过滤条件可证明为常量 FALSE 的情况下，eval_const_expressions 通常会丢弃
 * 与之做 AND 运算的任何其他条件。在外连接场景下，这会导致我们白白计算
 * 笛卡尔积，只为判断外侧行没有匹配项，这相当愚蠢。因此我们需要检测这种
 * 情况。
 *
 * 如果 only_pushed_down 为 true，则只考虑从该 joinrel 视角看属于已下推的
 * 过滤条件。
 */
static bool
restriction_is_constant_false(List *restrictlist,
							  RelOptInfo *joinrel,
							  bool only_pushed_down)
{
	ListCell   *lc;

	/*
	 * 尽管有上述注释，我们在这里看到的约束列表除 FALSE 常量外可能还有其他
	 * 成员，因为其他过滤条件可能已被 "下推" 到外连接层级。因此我们检查列表
	 * 中的每个成员。
	 */
	foreach(lc, restrictlist)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, lc);

		if (only_pushed_down && !RINFO_IS_PUSHED_DOWN(rinfo, joinrel->relids))
			continue;

		if (rinfo->clause && IsA(rinfo->clause, Const))
		{
			Const	   *con = (Const *) rinfo->clause;

			/* 就我们的目的而言，常量 NULL 与常量 FALSE 效果相同 */
			if (con->constisnull)
				return true;
			if (!DatumGetBool(con->constvalue))
				return true;
		}
	}
	return false;
}

/*
 * 评估给定两个分区关系之间的连接是否可以分解为匹配分区之间的连接；这种
 * 技术称为 "分区级连接（partitionwise join）"
 *
 * 当满足以下条件时，分区级连接可行：a. 待连接关系具有相同的分区方案；
 * b. 两个关系的分区键之间存在等值连接。
 *
 * 分区级连接的规划过程如下（详见 optimizer/README）：
 *
 * 1. 为匹配分区之间的连接（即子连接）创建 RelOptInfo，并向其中添加路径。
 *
 * 2. 在子连接集合之上构建 Append 或 MergeAppend 路径。这第二阶段由
 * generate_partitionwise_join_paths() 实现。
 *
 * 每个子连接的 RelOptInfo、SpecialJoinInfo 和 restrictlist 都是通过转换
 * 相应的父连接结构得到的。
 */
static void
try_partitionwise_join(PlannerInfo *root, RelOptInfo *rel1, RelOptInfo *rel2,
					   RelOptInfo *joinrel, SpecialJoinInfo *parent_sjinfo,
					   List *parent_restrictlist)
{
	bool		rel1_is_simple = IS_SIMPLE_REL(rel1);
	bool		rel2_is_simple = IS_SIMPLE_REL(rel2);
	List	   *parts1 = NIL;
	List	   *parts2 = NIL;
	ListCell   *lcr1 = NULL;
	ListCell   *lcr2 = NULL;
	int			cnt_parts;

	/* 防止因分区层次过深而导致栈溢出。 */
	check_stack_depth();

	/* 如果该连接关系未分区，则无需执行任何操作。 */
	if (joinrel->part_scheme == NULL || joinrel->nparts == 0)
		return;

	/* 该连接关系应当已设置 consider_partitionwise_join。 */
	Assert(joinrel->consider_partitionwise_join);

	/*
	 * 如果任一待连接关系未分区，则无法执行分区级连接。
	 */
	if (!IS_PARTITIONED_REL(rel1) || !IS_PARTITIONED_REL(rel2))
		return;

	Assert(REL_HAS_ALL_PART_PROPS(rel1) && REL_HAS_ALL_PART_PROPS(rel2));

	/* 待连接关系应当已设置 consider_partitionwise_join。 */
	Assert(rel1->consider_partitionwise_join &&
		   rel2->consider_partitionwise_join);

	/*
	 * 连接关系的分区方案应当与待连接关系的分区方案匹配。
	 */
	Assert(joinrel->part_scheme == rel1->part_scheme &&
		   joinrel->part_scheme == rel2->part_scheme);

	Assert(!(joinrel->partbounds_merged && (joinrel->nparts <= 0)));

	compute_partition_bounds(root, rel1, rel2, joinrel, parent_sjinfo,
							 &parts1, &parts2);

	if (joinrel->partbounds_merged)
	{
		lcr1 = list_head(parts1);
		lcr2 = list_head(parts2);
	}

	/*
	 * 如果此分区连接的子连接关系尚不存在，则创建它们。为对应于给定父关系对
	 * 的一对子关系向子连接添加路径。
	 */
	for (cnt_parts = 0; cnt_parts < joinrel->nparts; cnt_parts++)
	{
		RelOptInfo *child_rel1;
		RelOptInfo *child_rel2;
		bool		rel1_empty;
		bool		rel2_empty;
		SpecialJoinInfo *child_sjinfo;
		List	   *child_restrictlist;
		RelOptInfo *child_joinrel;
		AppendRelInfo **appinfos;
		int			nappinfos;
		Relids		child_relids;

		if (joinrel->partbounds_merged)
		{
			child_rel1 = lfirst_node(RelOptInfo, lcr1);
			child_rel2 = lfirst_node(RelOptInfo, lcr2);
			lcr1 = lnext(parts1, lcr1);
			lcr2 = lnext(parts2, lcr2);
		}
		else
		{
			child_rel1 = rel1->part_rels[cnt_parts];
			child_rel2 = rel2->part_rels[cnt_parts];
		}

		rel1_empty = (child_rel1 == NULL || IS_DUMMY_REL(child_rel1));
		rel2_empty = (child_rel2 == NULL || IS_DUMMY_REL(child_rel2));

		/*
		 * 检查我们是否可以证明连接的这一分片因一个或两个输入为空（包括已被完全
		 * 剪枝的输入）而不返回任何行。如果可以，就直接忽略它。这些规则等价于
		 * populate_joinrel_with_paths 中处理哑输入关系的规则。
		 */
		switch (parent_sjinfo->jointype)
		{
			case JOIN_INNER:
			case JOIN_SEMI:
				if (rel1_empty || rel2_empty)
					continue;	/* 忽略此连接分片 */
				break;
			case JOIN_LEFT:
			case JOIN_ANTI:
				if (rel1_empty)
					continue;	/* 忽略此连接分片 */
				break;
			case JOIN_FULL:
				if (rel1_empty && rel2_empty)
					continue;	/* 忽略此连接分片 */
				break;
			default:
				/* 此处不应出现其他值 */
				elog(ERROR, "unrecognized join type: %d",
					 (int) parent_sjinfo->jointype);
				break;
		}

		/*
		 * 如果某个子关系已被完全剪枝，我们就无法为其生成路径，因此除非在上面
		 * 能够消除该分区，否则必须拒绝分区级连接。
		 */
		if (child_rel1 == NULL || child_rel2 == NULL)
		{
			/*
			 * 将该 joinrel 标记为未分区，以便后续函数正确处理它。
			 */
			joinrel->nparts = 0;
			return;
		}

		/*
		 * 如果某个叶子关系的 consider_partitionwise_join=false，说明它是一个
		 * 哑关系，我们在 set_append_rel_size() 中跳过了为其设置目标列表表达式
		 * 和添加等价类成员的操作，因此此处同样必须失败。
		 */
		if (rel1_is_simple && !child_rel1->consider_partitionwise_join)
		{
			Assert(child_rel1->reloptkind == RELOPT_OTHER_MEMBER_REL);
			Assert(IS_DUMMY_REL(child_rel1));
			joinrel->nparts = 0;
			return;
		}
		if (rel2_is_simple && !child_rel2->consider_partitionwise_join)
		{
			Assert(child_rel2->reloptkind == RELOPT_OTHER_MEMBER_REL);
			Assert(IS_DUMMY_REL(child_rel2));
			joinrel->nparts = 0;
			return;
		}

		/* 我们永远不应该尝试连接两个有重叠的关系集合。 */
		Assert(!bms_overlap(child_rel1->relids, child_rel2->relids));

		/*
		 * 从父连接关系的 SpecialJoinInfo 构建子连接的 SpecialJoinInfo。
		 */
		child_sjinfo = build_child_join_sjinfo(root, parent_sjinfo,
											   child_rel1->relids,
											   child_rel2->relids);

		/* 查找 AppendRelInfo 结构体 */
		child_relids = bms_union(child_rel1->relids, child_rel2->relids);
		appinfos = find_appinfos_by_relids(root, child_relids,
										   &nappinfos);

		/*
		 * 从适用于父连接的约束构建适用于子连接的约束。
		 */
		child_restrictlist =
			(List *) adjust_appendrel_attrs(root,
											(Node *) parent_restrictlist,
											nappinfos, appinfos);

		/* 查找或构建该子连接的 RelOptInfo */
		child_joinrel = joinrel->part_rels[cnt_parts];
		if (!child_joinrel)
		{
			child_joinrel = build_child_join_rel(root, child_rel1, child_rel2,
												 joinrel, child_restrictlist,
												 child_sjinfo, nappinfos, appinfos);
			joinrel->part_rels[cnt_parts] = child_joinrel;
			joinrel->live_parts = bms_add_member(joinrel->live_parts, cnt_parts);
			joinrel->all_partrels = bms_add_members(joinrel->all_partrels,
													child_joinrel->relids);
		}

		/* 断言我们得到了正确的那个 */
		Assert(bms_equal(child_joinrel->relids,
						 adjust_child_relids(joinrel->relids,
											 nappinfos, appinfos)));

		/* 如果可能，为 "child_joinrel" 构建分组连接关系 */
		make_grouped_join_rel(root, child_rel1, child_rel2,
							  child_joinrel, child_sjinfo,
							  child_restrictlist);

		/* 并为该子连接生成路径 */
		populate_joinrel_with_paths(root, child_rel1, child_rel2,
									child_joinrel, child_sjinfo,
									child_restrictlist);

		/*
		 * 当涉及数千个分区时，该循环会因仅在循环内需要的对象而累积大量内存占用。
		 * 在每次迭代结束时及时释放这些局部对象。
		 */
		pfree(appinfos);
		bms_free(child_relids);
		free_child_join_sjinfo(child_sjinfo, parent_sjinfo);
	}
}

/*
 * 通过转换父级之间连接的 SpecialJoinInfo 来为子连接构建 SpecialJoinInfo。
 * left_relids 和 right_relids 分别是该连接左侧和右侧的 relid 集合。
 *
 * 如果向此函数添加或从中移除转换操作，请考虑相应地更新
 * free_child_join_sjinfo()。
 */
static SpecialJoinInfo *
build_child_join_sjinfo(PlannerInfo *root, SpecialJoinInfo *parent_sjinfo,
						Relids left_relids, Relids right_relids)
{
	SpecialJoinInfo *sjinfo = makeNode(SpecialJoinInfo);
	AppendRelInfo **left_appinfos;
	int			left_nappinfos;
	AppendRelInfo **right_appinfos;
	int			right_nappinfos;

	/* 哑 SpecialJoinInfo 无需任何转换即可创建。 */
	if (parent_sjinfo->jointype == JOIN_INNER)
	{
		Assert(parent_sjinfo->ojrelid == 0);
		init_dummy_sjinfo(sjinfo, left_relids, right_relids);
		return sjinfo;
	}

	memcpy(sjinfo, parent_sjinfo, sizeof(SpecialJoinInfo));
	left_appinfos = find_appinfos_by_relids(root, left_relids,
											&left_nappinfos);
	right_appinfos = find_appinfos_by_relids(root, right_relids,
											 &right_nappinfos);

	sjinfo->min_lefthand = adjust_child_relids(sjinfo->min_lefthand,
											   left_nappinfos, left_appinfos);
	sjinfo->min_righthand = adjust_child_relids(sjinfo->min_righthand,
												right_nappinfos,
												right_appinfos);
	sjinfo->syn_lefthand = adjust_child_relids(sjinfo->syn_lefthand,
											   left_nappinfos, left_appinfos);
	sjinfo->syn_righthand = adjust_child_relids(sjinfo->syn_righthand,
												right_nappinfos,
												right_appinfos);
	/* 外连接 relid 无需调整 */
	sjinfo->semi_rhs_exprs = (List *) adjust_appendrel_attrs(root,
															 (Node *) sjinfo->semi_rhs_exprs,
															 right_nappinfos,
															 right_appinfos);

	pfree(left_appinfos);
	pfree(right_appinfos);

	return sjinfo;
}

/*
 * free_child_join_sjinfo
 * 		释放由 build_child_join_sjinfo() 创建的 SpecialJoinInfo 所占用的
 * 		内存
 *
 * 此处仅释放那些从父 SpecialJoinInfo 中对应成员转换拷贝而来的成员。
 */
static void
free_child_join_sjinfo(SpecialJoinInfo *child_sjinfo,
					   SpecialJoinInfo *parent_sjinfo)
{
	/*
	 * 内连接的哑 SpecialJoinInfo 没有任何转换后的字段，因此没有需要释放的
	 * 字段。
	 */
	if (child_sjinfo->jointype != JOIN_INNER)
	{
		if (child_sjinfo->min_lefthand != parent_sjinfo->min_lefthand)
			bms_free(child_sjinfo->min_lefthand);

		if (child_sjinfo->min_righthand != parent_sjinfo->min_righthand)
			bms_free(child_sjinfo->min_righthand);

		if (child_sjinfo->syn_lefthand != parent_sjinfo->syn_lefthand)
			bms_free(child_sjinfo->syn_lefthand);

		if (child_sjinfo->syn_righthand != parent_sjinfo->syn_righthand)
			bms_free(child_sjinfo->syn_righthand);

		Assert(child_sjinfo->commute_above_l == parent_sjinfo->commute_above_l);
		Assert(child_sjinfo->commute_above_r == parent_sjinfo->commute_above_r);
		Assert(child_sjinfo->commute_below_l == parent_sjinfo->commute_below_l);
		Assert(child_sjinfo->commute_below_r == parent_sjinfo->commute_below_r);

		Assert(child_sjinfo->semi_operators == parent_sjinfo->semi_operators);

		/*
		 * semi_rhs_exprs 原则上可以释放，但简单的 pfree() 不够用，因此我们不去
		 * 管它。
		 */
	}

	pfree(child_sjinfo);
}

/*
 * compute_partition_bounds
 * 		根据输入关系的分区边界计算连接关系的分区边界
 */
static void
compute_partition_bounds(PlannerInfo *root, RelOptInfo *rel1,
						 RelOptInfo *rel2, RelOptInfo *joinrel,
						 SpecialJoinInfo *parent_sjinfo,
						 List **parts1, List **parts2)
{
	/*
	 * 如果我们尚未得到该连接关系的分区边界，则尝试计算它们以及待连接的分区对。
	 */
	if (joinrel->nparts == -1)
	{
		PartitionScheme part_scheme = joinrel->part_scheme;
		PartitionBoundInfo boundinfo = NULL;
		int			nparts = 0;

		Assert(joinrel->boundinfo == NULL);
		Assert(joinrel->part_rels == NULL);

		/*
		 * 检查输入关系的分区边界是否完全相同；如果是，我们就无需大费周章：该连接
		 * 关系将与输入具有相同的分区边界，且相同序位上的分区将组成配对。
		 *
		 * 注意：即使在一个或两个输入具有已合并边界的情况下，两个边界仍有可能完全
		 * 相同，但似乎不值得为此耗费 CPU 周期去检查。
		 */
		if (!rel1->partbounds_merged &&
			!rel2->partbounds_merged &&
			rel1->nparts == rel2->nparts &&
			partition_bounds_equal(part_scheme->partnatts,
								   part_scheme->parttyplen,
								   part_scheme->parttypbyval,
								   rel1->boundinfo, rel2->boundinfo))
		{
			boundinfo = rel1->boundinfo;
			nparts = rel1->nparts;
		}
		else
		{
			/* 尝试合并输入关系的分区边界。 */
			boundinfo = partition_bounds_merge(part_scheme->partnatts,
											   part_scheme->partsupfunc,
											   part_scheme->partcollation,
											   rel1, rel2,
											   parent_sjinfo->jointype,
											   parts1, parts2);
			if (boundinfo == NULL)
			{
				joinrel->nparts = 0;
				return;
			}
			nparts = list_length(*parts1);
			joinrel->partbounds_merged = true;
		}

		Assert(nparts > 0);
		joinrel->boundinfo = boundinfo;
		joinrel->nparts = nparts;
		joinrel->part_rels = palloc0_array(RelOptInfo *, nparts);
	}
	else
	{
		Assert(joinrel->nparts > 0);
		Assert(joinrel->boundinfo);
		Assert(joinrel->part_rels);

		/*
		 * 如果连接关系的 partbounds_merged 标志为 true，说明输入不保证具有相同
		 * 的分区边界，因此我们不能假定相同序位上的分区构成配对；让
		 * get_matching_part_pairs() 生成配对。否则既然可以这么假定，就无需做任何
		 * 操作。
		 */
		if (joinrel->partbounds_merged)
		{
			get_matching_part_pairs(root, joinrel, rel1, rel2,
									parts1, parts2);
			Assert(list_length(*parts1) == joinrel->nparts);
			Assert(list_length(*parts2) == joinrel->nparts);
		}
	}
}

/*
 * get_matching_part_pairs
 * 		从输入关系生成待连接的分区对
 */
static void
get_matching_part_pairs(PlannerInfo *root, RelOptInfo *joinrel,
						RelOptInfo *rel1, RelOptInfo *rel2,
						List **parts1, List **parts2)
{
	bool		rel1_is_simple = IS_SIMPLE_REL(rel1);
	bool		rel2_is_simple = IS_SIMPLE_REL(rel2);
	int			cnt_parts;

	*parts1 = NIL;
	*parts2 = NIL;

	for (cnt_parts = 0; cnt_parts < joinrel->nparts; cnt_parts++)
	{
		RelOptInfo *child_joinrel = joinrel->part_rels[cnt_parts];
		RelOptInfo *child_rel1;
		RelOptInfo *child_rel2;
		Relids		child_relids1;
		Relids		child_relids2;

		/*
		 * 如果连接的这一分片为空，说明此前在 try_partitionwise_join() 中为其创建
		 * 子连接路径时，因一个或两个输入为空而忽略了该分片（它不会对连接结果产生
		 * 贡献）；向每个给定列表中添加 NULL，以便在该函数中再次忽略此分片。
		 */
		if (!child_joinrel)
		{
			*parts1 = lappend(*parts1, NULL);
			*parts2 = lappend(*parts2, NULL);
			continue;
		}

		/*
		 * 获取该连接分片中来自 rel1 一侧的分区 relid 集合。
		 */
		child_relids1 = bms_intersect(child_joinrel->relids,
									  rel1->all_partrels);
		Assert(bms_num_members(child_relids1) == bms_num_members(rel1->relids));

		/*
		 * 获取具有该 relids 的 rel1 子关系。注意即使 rel1 是连接关系，我们也应当
		 * 拥有该子关系，因为在这种情况下 relids 中指定的分区具有匹配/重叠的边界，
		 * 因此在规划 rel1 的分区级连接时这些指定分区应被视为待连接对象，这意味着
		 * 到此处时该子关系应该已经构建好了。
		 */
		if (rel1_is_simple)
		{
			int			varno = bms_singleton_member(child_relids1);

			child_rel1 = find_base_rel(root, varno);
		}
		else
			child_rel1 = find_join_rel(root, child_relids1);
		Assert(child_rel1);

		/*
		 * 获取该连接分片中来自 rel2 一侧的分区 relid 集合。
		 */
		child_relids2 = bms_intersect(child_joinrel->relids,
									  rel2->all_partrels);
		Assert(bms_num_members(child_relids2) == bms_num_members(rel2->relids));

		/*
		 * 获取具有该 relids 的 rel2 子关系。见上面的注释。
		 */
		if (rel2_is_simple)
		{
			int			varno = bms_singleton_member(child_relids2);

			child_rel2 = find_base_rel(root, varno);
		}
		else
			child_rel2 = find_join_rel(root, child_relids2);
		Assert(child_rel2);

		/*
		 * rel1 和 rel2 的连接是合法的，因此上面获取的子关系的连接也是合法的；将
		 * 它们作为生成该连接分片的连接对添加到给定列表中。
		 */
		*parts1 = lappend(*parts1, child_rel1);
		*parts2 = lappend(*parts2, child_rel2);
	}
}
