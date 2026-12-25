/*------------------------------------------------------------------------
 *
 * geqo_eval.c
 * 	  评估查询树的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * src/backend/optimizer/geqo/geqo_eval.c
 *
 *-------------------------------------------------------------------------
 */

/*
 * 贡献者：
 * =*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=
 * *  Martin Utesch				 * Institute of Automatic Control	   *
 * =							 = University of Mining and Technology =
 * *  utesch@aut.tu-freiberg.de  * Freiberg, Germany				   *
 * =*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=
 */

#include "postgres.h"

#include <float.h>
#include <limits.h>

#include "optimizer/geqo.h"
#include "optimizer/joininfo.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "utils/memutils.h"


/* gimme_tree 中已连接关系的 "clump"（簇） */
typedef struct
{
	RelOptInfo *joinrel;		/* 该关系集合对应的 joinrel */
	int			size;			/* clump 中输入关系的数量 */
} Clump;

static List *merge_clump(PlannerInfo *root, List *clumps, Clump *new_clump,
						 int num_gene, bool force);
static bool desirable_join(PlannerInfo *root,
						   RelOptInfo *outer_rel, RelOptInfo *inner_rel);


/*
 * geqo_eval
 *
 * 返回查询树作为种群中某个个体的代价。
 *
 * 如果无法从建议的 tour 中提取出合法的连接顺序，
 * 则返回 DBL_MAX。
 */
Cost
geqo_eval(PlannerInfo *root, Gene *tour, int num_gene)
{
	MemoryContext mycontext;
	MemoryContext oldcxt;
	RelOptInfo *joinrel;
	Cost		fitness;
	int			savelength;
	struct HTAB *savehash;

	/*
	 * 创建一个私有内存上下文，用于保存 gimme_tree() 内部分配的全部
	 * 临时存储。
	 *
	 * 由于 geqo_eval() 会被调用很多次，我们不能让这些内存一直到语句结束
	 * 才回收。注意我们将该临时上下文设为规划器常规上下文的子上下文，这样
	 * 即使通过 ereport(ERROR) 中止，它也会被释放。
	 */
	mycontext = AllocSetContextCreate(CurrentMemoryContext,
									  "GEQO",
									  ALLOCSET_DEFAULT_SIZES);
	oldcxt = MemoryContextSwitchTo(mycontext);

	/*
	 * gimme_tree 会向 root->join_rel_list 添加条目，而该列表原本可能已包含
	 * 一些条目，也可能为空。新增的条目会由下面的 MemoryContextDelete 回收，
	 * 因此我们必须确保在退出前将列表恢复为原来的状态。我们可以通过将列表
	 * 截断到原始长度来实现。注意这假定所有新增条目都是追加在末尾的！
	 *
	 * 如果有外层的 join_rel_hash，我们也必须小心不要破坏它。只需临时将该
	 * 链接设为 NULL 即可。（如果我们正在处理足够多的连接关系——大概率确实
	 * 如此——那么将会在本地构建并使用一个新的哈希表。）
	 *
	 * join_rel_level[] 此时不应处于使用状态，因此直接 Assert 检查它没有被使用。
	 */
	savelength = list_length(root->join_rel_list);
	savehash = root->join_rel_hash;
	Assert(root->join_rel_level == NULL);

	root->join_rel_hash = NULL;

	/* 为给定的关系组合构建最优路径 */
	joinrel = gimme_tree(root, tour, num_gene);

	/*
	 * 如果找到了有效的连接，则计算适应度
	 *
	 * XXX geqo 目前不支持针对部分结果检索的优化，也没有考虑可能使用
	 * 参数化路径的情况 --- 该如何修复？
	 */
	if (joinrel)
	{
		Path	   *best_path = joinrel->cheapest_total_path;

		fitness = best_path->total_cost;
	}
	else
		fitness = DBL_MAX;

	/*
	 * 将 join_rel_list 恢复为之前的状态，并放回原来的哈希表（如果有）。
	 */
	root->join_rel_list = list_truncate(root->join_rel_list,
										savelength);
	root->join_rel_hash = savehash;

	/* 释放 gimme_tree 内获取的所有内存 */
	MemoryContextSwitchTo(oldcxt);
	MemoryContextDelete(mycontext);

	return fitness;
}

/*
 * gimme_tree
 * 	  为按指定顺序构建的连接树生成规划器估算。
 *
 * 	 "tour" 是建议的连接顺序，长度为 "num_gene"
 *
 * 返回一个新的连接关系，其最便宜的路径即为该连接顺序下的最优计划。
 * 注意：如果连接顺序无效且我们无法将其修改为有效顺序，则返回 NULL。
 *
 * 该例程最初的实现总是严格按指定顺序连接，因此只能构建左深计划
 * （以及由于 make_join_rel() 是对称的而附带产生的右深计划和混合计划）。
 * 它永远无法生成 "bushy"（浓密型）计划。这带来了几个大问题，其中最严重
 * 的是在存在连接顺序限制的某些场景下，唯一有效的计划就是浓密型计划。
 *
 * 当前实现将给定的 tour 作为指导，但会根据一些启发式规则推迟非法或
 * 看起来不合适的连接。这使得在需要时能够生成正确的浓密型计划，并且
 * 还有一个很好的副作用：似乎显著提高了所生成计划的质量。但要注意，
 * 由于它只是一个启发式方法，在某些情况下仍可能失败。（特别是，我们
 * 可能会把因 LATERAL 限制而实际尚不能连接的关系聚到同一 clump 中；
 * 由于没有拆散 clump 的机制，这必然会导致失败。）
 */
RelOptInfo *
gimme_tree(PlannerInfo *root, Gene *tour, int num_gene)
{
	GeqoPrivateData *private = GetGeqoPrivateData(root);
	List	   *clumps;
	int			rel_count;

	/*
	 * 有时，由于启发式规则或实际的语义限制，某个关系还不能与其他关系连接。
	 * 我们维护一个由已成功连接关系组成的 "clump" 列表，较大的 clump 排在前面。
	 * tour 中的每个新关系都会被添加到它可以连接的第一个 clump 中；如果没有
	 * 这样的 clump，它就单独成为一个新的 clump。每当扩大一个现有 clump 时，
	 * 我们会检查它现在是否能与任何其他 clump 合并。扫描完整个 tour 之后，
	 * 我们不再顾及启发式规则，尝试强制连接剩余的所有 clump。如果无法将
	 * 所有 clump 合并为一个，则失败。
	 */
	clumps = NIL;

	for (rel_count = 0; rel_count < num_gene; rel_count++)
	{
		int			cur_rel_index;
		RelOptInfo *cur_rel;
		Clump	   *cur_clump;

		/* 获取下一个输入关系 */
		cur_rel_index = (int) tour[rel_count];
		cur_rel = (RelOptInfo *) list_nth(private->initial_rels,
										  cur_rel_index - 1);

		/* 将其封装为单关系 clump */
		cur_clump = palloc_object(Clump);
		cur_clump->joinrel = cur_rel;
		cur_clump->size = 1;

		/* 仅使用理想连接将其合并到 clumps 列表中 */
		clumps = merge_clump(root, clumps, cur_clump, num_gene, false);
	}

	if (list_length(clumps) > 1)
	{
		/* 按某种合法顺序强制连接剩余的 clump */
		List	   *fclumps;
		ListCell   *lc;

		fclumps = NIL;
		foreach(lc, clumps)
		{
			Clump	   *clump = (Clump *) lfirst(lc);

			fclumps = merge_clump(root, fclumps, clump, num_gene, true);
		}
		clumps = fclumps;
	}

	/* 是否成功形成了单个连接关系？ */
	if (list_length(clumps) != 1)
		return NULL;

	return ((Clump *) linitial(clumps))->joinrel;
}

/*
 * 为 gimme_tree 将一个 "clump" 合并到现有 clumps 列表中。
 *
 * 我们尝试将该 clump 合并进某个现有 clump，如果成功则重复这一过程。
 * 当无法继续合并时，将该 clump 插入列表，同时保持列表的排序规则
 * （即尺寸较大的 clump 排在前面）。
 *
 * 如果 force 为 true，则在任何合法连接位置都进行合并，即使这会导致
 * 执行笛卡尔积连接。当 force 为 false 时，只执行 "理想" 连接。
 */
static List *
merge_clump(PlannerInfo *root, List *clumps, Clump *new_clump, int num_gene,
			bool force)
{
	ListCell   *lc;
	int			pos;

	/* 查找 new_clump 可以连接到的 clump */
	foreach(lc, clumps)
	{
		Clump	   *old_clump = (Clump *) lfirst(lc);

		if (force ||
			desirable_join(root, old_clump->joinrel, new_clump->joinrel))
		{
			RelOptInfo *joinrel;

			/*
			 * 构建一个表示这两个输入关系之连接的 RelOptInfo。注意我们预期该
			 * joinrel 尚未存在于 root->join_rel_list 中，因此为其构建的路径
			 * 将只包含我们想要的路径。
			 */
			joinrel = make_join_rel(root,
									old_clump->joinrel,
									new_clump->joinrel);

			/* 如果连接顺序无效，则继续搜索 */
			if (joinrel)
			{
				bool		is_top_rel = bms_equal(joinrel->relids,
												   root->all_query_rels);

				/* 为分区级连接创建路径。 */
				generate_partitionwise_join_paths(root, joinrel);

				/*
				 * 除最顶层的扫描/连接关系外，考虑汇总（Gather）部分路径。一旦我们
				 * 知道了最终目标列表，也会对最顶层的扫描/连接关系执行相同的操作
				 * （见 grouping_planner）。
				 */
				if (!is_top_rel)
					generate_useful_gather_paths(root, joinrel, false);

				/* 查找并保存此 joinrel 的最便宜路径 */
				set_cheapest(joinrel);

				/*
				 * 除最顶层的扫描/连接关系外，考虑在该关系的路径之上为分组关系生成
				 * 部分聚合路径。此后，该分组关系的路径创建即已完成，因此运行
				 * set_cheapest()。
				 */
				if (joinrel->grouped_rel != NULL && !is_top_rel)
				{
					RelOptInfo *grouped_rel = joinrel->grouped_rel;

					Assert(IS_GROUPED_REL(grouped_rel));

					generate_grouped_paths(root, grouped_rel, joinrel);
					set_cheapest(grouped_rel);
				}

				/* 将新 clump 并入旧 clump */
				old_clump->joinrel = joinrel;
				old_clump->size += new_clump->size;
				pfree(new_clump);

				/* 从列表中移除 old_clump */
				clumps = foreach_delete_current(clumps, lc);

				/*
				 * 递归尝试将扩大后的 old_clump 与其他 clump 合并。当无法进一步
				 * 合并时，我们会将其重新插入列表。
				 */
				return merge_clump(root, clumps, old_clump, num_gene, force);
			}
		}
	}

	/*
	 * 无法合并，因此将 new_clump 作为独立 clump 按尺寸以正确顺序添加。
	 * 对于尺寸为 1 的常见情况可以走快速路径 --- 它总是应该放在末尾。
	 */
	if (clumps == NIL || new_clump->size == 1)
		return lappend(clumps, new_clump);

	/* 否则搜索插入位置 */
	for (pos = 0; pos < list_length(clumps); pos++)
	{
		Clump	   *old_clump = (Clump *) list_nth(clumps, pos);

		if (new_clump->size > old_clump->size)
			break;				/* new_clump 应排在 old_clump 之前 */
	}
	clumps = list_insert_nth(clumps, pos, new_clump);

	return clumps;
}

/*
 * gimme_tree 的启发式规则：是否应该连接这两个关系？
 */
static bool
desirable_join(PlannerInfo *root,
			   RelOptInfo *outer_rel, RelOptInfo *inner_rel)
{
	/*
	 * 如果存在适用的连接子句，或者存在强制连接这两个关系的连接顺序限制，
	 * 则进行连接。
	 */
	if (have_relevant_joinclause(root, outer_rel, inner_rel) ||
		have_join_order_restriction(root, outer_rel, inner_rel))
		return true;

	/* 否则将此连接推迟到稍后再做。 */
	return false;
}
