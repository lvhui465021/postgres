/*------------------------------------------------------------------------
 *
 * geqo_erx.c
 * 	 边重组交叉 [ER]
 *
 * src/backend/optimizer/geqo/geqo_erx.c
 *
 * -------------------------------------------------------------------------
*/

/*
 * 贡献者：
 * =*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=
 * *  Martin Utesch				 * Institute of Automatic Control	   *
 * =							 = University of Mining and Technology =
 * *  utesch@aut.tu-freiberg.de  * Freiberg, Germany				   *
 * =*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=*=
 */

/* 边重组算法改编自 Genitor： */
/*************************************************************/
/*															 */
/* Copyright (c) 1990 */
/* Darrell L. Whitley */
/* Computer Science Department */
/* Colorado State University */
/*															 */
/* 版权许可：Permission is hereby granted to copy all or any part of */
/* 版权许可：this program for free distribution.   The author's name */
/* 版权许可：and this copyright notice must be included in any copy. */
/*															 */
/*************************************************************/


#include "postgres.h"
#include "optimizer/geqo.h"

#if defined(ERX)

#include "optimizer/geqo_random.h"
#include "optimizer/geqo_recombination.h"

static int	gimme_edge(PlannerInfo *root, Gene gene1, Gene gene2, Edge *edge_table);
static void remove_gene(PlannerInfo *root, Gene gene, Edge edge, Edge *edge_table);
static Gene gimme_gene(PlannerInfo *root, Edge edge, Edge *edge_table);

static Gene edge_failure(PlannerInfo *root, Gene *gene, int index, Edge *edge_table, int num_gene);


/*
 * alloc_edge_table
 *
 * 	 为边表分配内存
 */

Edge *
alloc_edge_table(PlannerInfo *root, int num_gene)
{
	Edge	   *edge_table;

	/*
	 * 多 palloc 一个位置，以便编号为 1..n 的节点可以直接索引；
	 * 0 号位置不会被使用
	 */

	edge_table = palloc_array(Edge, num_gene + 1);

	return edge_table;
}

/*
 * free_edge_table
 *
 * 	  释放边表占用的内存
 */
void
free_edge_table(PlannerInfo *root, Edge *edge_table)
{
	pfree(edge_table);
}

/*
 * gimme_edge_table
 *
 * 	 填充一个数据结构，用于表示两条输入基因中各点之间的
 * 	 显式边集合
 *
 * 	 假设路径为环形且边为双向
 *
 * 	 gimme_edge() 会将"共享"边设置为负值
 *
 * 	 返回平均每个城市的边数，范围为 2.0 - 4.0
 * 	 其中 2.0 表示同质；4.0 表示多样
 */
float
gimme_edge_table(PlannerInfo *root, Gene *tour1, Gene *tour2,
				 int num_gene, Edge *edge_table)
{
	int			i,
				index1,
				index2;
	int			edge_total;		/* 两条基因中唯一边的总数 */

	/* 首先清除边表中的旧数据 */
	for (i = 1; i <= num_gene; i++)
	{
		edge_table[i].total_edges = 0;
		edge_table[i].unused_edges = 0;
	}

	/* 用新数据填充边表 */

	edge_total = 0;

	for (index1 = 0; index1 < num_gene; index1++)
	{
		/*
		 * 假定路径是环形的，即 1->2, 2->3, 3->1，该操作
		 * 将 n 映射回 1
		 */

		index2 = (index1 + 1) % num_gene;

		/*
		 * 边是双向的，即 1->2 与 2->1 相同；每条边调用
		 * 两次 gimme_edge
		 */

		edge_total += gimme_edge(root, tour1[index1], tour1[index2], edge_table);
		gimme_edge(root, tour1[index2], tour1[index1], edge_table);

		edge_total += gimme_edge(root, tour2[index1], tour2[index2], edge_table);
		gimme_edge(root, tour2[index2], tour2[index1], edge_table);
	}

	/* 返回每个索引的平均边数 */
	return ((float) (edge_total * 2) / (float) num_gene);
}

/*
 * gimme_edge
 *
 * 	  在输入边表中注册从 city1 到 city2 的边
 *
 * 	  不对方向性作任何假设；
 * 	  因此由调用例程负责调用两次 gimme_edge，
 * 	  以在 city1 与 city2 之间建立双向边；
 * 	  也可以建立单向边（只需按 city1 到 city2 的方向
 * 	  调用一次 gimme_edge）
 *
 * 	  若边尚未注册且刚添加，则返回 1；
 * 	  若边已注册且 edge_table 未修改，则返回 0
 */
static int
gimme_edge(PlannerInfo *root, Gene gene1, Gene gene2, Edge *edge_table)
{
	int			i;
	int			edges;
	int			city1 = (int) gene1;
	int			city2 = (int) gene2;


	/* 检查边 city1->city2 是否已存在 */
	edges = edge_table[city1].total_edges;

	for (i = 0; i < edges; i++)
	{
		if ((Gene) abs(edge_table[city1].edge_list[i]) == city2)
		{

			/* 将共享边标记为负值 */
			edge_table[city1].edge_list[i] = 0 - city2;

			return 0;
		}
	}

	/* 添加 city1->city2； */
	edge_table[city1].edge_list[edges] = city2;

	/* 递增从 city1 出发的边数 */
	edge_table[city1].total_edges++;
	edge_table[city1].unused_edges++;

	return 1;
}

/*
 * gimme_tour
 *
 * 	  使用边表中的边创建新路径。
 * 	  优先选择"共享"边（即所有父代基因都拥有
 * 	  并在边表中标记为负值的边）。
 */
int
gimme_tour(PlannerInfo *root, Edge *edge_table, Gene *new_gene, int num_gene)
{
	int			i;
	int			edge_failures = 0;

	/* 在 1 到 num_gene 之间选择整数 */
	new_gene[0] = (Gene) geqo_randint(root, num_gene, 1);

	for (i = 1; i < num_gene; i++)
	{
		/*
		 * 每当一个点加入路径时，将其从边表中
		 * 移除
		 */

		remove_gene(root, new_gene[i - 1], edge_table[(int) new_gene[i - 1]], edge_table);

		/* 为新加入的点寻找目标点 */

		if (edge_table[new_gene[i - 1]].unused_edges > 0)
			new_gene[i] = gimme_gene(root, edge_table[(int) new_gene[i - 1]], edge_table);

		else
		{						/* 处理故障 */
			edge_failures++;

			new_gene[i] = edge_failure(root, new_gene, i - 1, edge_table, num_gene);
		}

		/* 将该节点标记为已并入 */
		edge_table[(int) new_gene[i - 1]].unused_edges = -1;
	}							/* 结束循环：for (i=1; i<num_gene; i++) */

	return edge_failures;
}

/*
 * remove_gene
 *
 * 	 从 edge_table 中移除输入基因。
 * 	 输入的 edge 用于确定
 * 	 在边表中执行删除的位置。
 */
static void
remove_gene(PlannerInfo *root, Gene gene, Edge edge, Edge *edge_table)
{
	int			i,
				j;
	int			possess_edge;
	int			genes_remaining;

	/*
	 * 对每个已知存在连向输入基因的边的基因（即位于输入 edge
	 * 的 edge_list 中的基因）执行操作
	 */

	for (i = 0; i < edge.unused_edges; i++)
	{
		possess_edge = abs(edge.edge_list[i]);
		genes_remaining = edge_table[possess_edge].unused_edges;

		/* 在所有 edge_list 中查找输入基因并删除 */
		for (j = 0; j < genes_remaining; j++)
		{

			if ((Gene) abs(edge_table[possess_edge].edge_list[j]) == gene)
			{

				edge_table[possess_edge].unused_edges--;

				edge_table[possess_edge].edge_list[j] =
					edge_table[possess_edge].edge_list[genes_remaining - 1];

				break;
			}
		}
	}
}

/*
 * gimme_gene
 *
 * 	  优先选择"共享"边
 * 	  （即两条基因都拥有的边）
 */
static Gene
gimme_gene(PlannerInfo *root, Edge edge, Edge *edge_table)
{
	int			i;
	Gene		friend;
	int			minimum_edges;
	int			minimum_count = -1;
	int			rand_decision;

	/*
	 * 没有任何点连接超过 4 个其他点，因此这个人为设定的
	 * 最小值将被替换
	 */

	minimum_edges = 5;

	/* 考察边表中的候选目标点 */

	for (i = 0; i < edge.unused_edges; i++)
	{
		friend = (Gene) edge.edge_list[i];

		/*
		 * 优先选择为负值的共享边，因此直接返回它们
		 */

		/*
		 * 这里会捕获负值，因此无需担心
		 * 将其转换为绝对值
		 */
		if (friend < 0)
			return (Gene) abs(friend);


		/*
		 * 优先选择剩余未使用边数最少的候选点；
		 * 找出最小未使用边数 (minimum_edges)；
		 * 如果有多个候选点具有最小未使用边数，
		 * 则记录其数量 (minimum_count)；
		 */

		/*
		 * 对 minimum_count 的测试未来或许可以移除，
		 * 但注释中应明确说明为何可以保证该测试在首次执行时
		 * 必然成功。如果它可能失败，则说明代码存在错误
		 */


		if (edge_table[(int) friend].unused_edges < minimum_edges)
		{
			minimum_edges = edge_table[(int) friend].unused_edges;
			minimum_count = 1;
		}
		else if (minimum_count == -1)
			elog(ERROR, "minimum_count not set");
		else if (edge_table[(int) friend].unused_edges == minimum_edges)
			minimum_count++;
	}							/* 结束循环：for (i=0; i<edge.unused_edges; i++) */


	/* 从可用候选中随机选取 */
	rand_decision = geqo_randint(root, minimum_count - 1, 0);


	for (i = 0; i < edge.unused_edges; i++)
	{
		friend = (Gene) edge.edge_list[i];

		/* 返回选中的候选点 */
		if (edge_table[(int) friend].unused_edges == minimum_edges)
		{
			minimum_count--;

			if (minimum_count == rand_decision)
				return friend;
		}
	}

	/* ... 永远不应到达此处 */
	elog(ERROR, "neither shared nor minimum number nor random edge found");
	return 0;					/* 用于消除编译器警告 */
}

/*
 * edge_failure
 *
 * 	  处理边故障的例程
 */
static Gene
edge_failure(PlannerInfo *root, Gene *gene, int index, Edge *edge_table, int num_gene)
{
	int			i;
	Gene		fail_gene = gene[index];
	int			remaining_edges = 0;
	int			four_count = 0;
	int			rand_decision;


	/*
	 * 还剩多少条边？还剩多少个初始总边数为 4 的
	 * 基因？
	 */

	for (i = 1; i <= num_gene; i++)
	{
		if ((edge_table[i].unused_edges != -1) && (i != (int) fail_gene))
		{
			remaining_edges++;

			if (edge_table[i].total_edges == 4)
				four_count++;
		}
	}

	/*
	 * 从仍有剩余边且 total_edges == 4 的基因中
	 * 随机选取
	 */

	if (four_count != 0)
	{

		rand_decision = geqo_randint(root, four_count - 1, 0);

		for (i = 1; i <= num_gene; i++)
		{

			if ((Gene) i != fail_gene &&
				edge_table[i].unused_edges != -1 &&
				edge_table[i].total_edges == 4)
			{

				four_count--;

				if (rand_decision == four_count)
					return (Gene) i;
			}
		}

		elog(LOG, "no edge found via random decision and total_edges == 4");
	}
	else if (remaining_edges != 0)
	{
		/* 从仍有剩余边的基因中随机选取 */
		rand_decision = geqo_randint(root, remaining_edges - 1, 0);

		for (i = 1; i <= num_gene; i++)
		{

			if ((Gene) i != fail_gene &&
				edge_table[i].unused_edges != -1)
			{

				remaining_edges--;

				if (rand_decision == remaining_edges)
					return i;
			}
		}

		elog(LOG, "no edge found via random decision with remaining edges");
	}

	/*
	 * 边表似乎已空；这有时会发生在最后一个点上，
	 * 原因是第一个点虽然只确定了它的一条边，
	 * 但仍被从边表中移除了
	 */

	else
	{							/* 仅发生在路径的最后一个点；
 * 只需查找尚未使用的点即可 */

		for (i = 1; i <= num_gene; i++)
			if (edge_table[i].unused_edges >= 0)
				return (Gene) i;

		elog(LOG, "no edge found via looking for the last unused point");
	}


	/* ... 永远不应到达此处 */
	elog(ERROR, "no edge found");
	return 0;					/* 用于消除编译器警告 */
}

#endif							/* defined(ERX) */
