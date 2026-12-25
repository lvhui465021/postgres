/*------------------------------------------------------------------------
 *
 * geqo_recombination.c
 * 	 杂项重组（recombination）过程
 *
 * src/backend/optimizer/geqo/geqo_recombination.c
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

/* -- 本文件的部分内容改编自 D. Whitley 的 Genitor 算法 -- */

#include "postgres.h"

#include "optimizer/geqo_random.h"
#include "optimizer/geqo_recombination.h"


/*
 * init_tour
 *
 * 	 随机生成一个合法的"旅行商"巡游路径
 * 	 （即每个节点只访问一次。）
 */
void
init_tour(PlannerInfo *root, Gene *tour, int num_gene)
{
	int			i,
				j;

	/*
	 * 我们必须用 1 .. num_gene 的随机排列填充 tour[] 数组。
	 * 使用 Fisher-Yates 洗牌算法的"由内而外"（inside-out）变体可以在一次遍历内完成。
	 * 从概念上讲，我们先把每个新值追加到数组末尾，再将其与一个随机选中的数组元素
	 * 交换（可能包括它本身，否则就无法生成最后一个城市仍在末尾的排列）。
	 * 可以通过将交换步骤与插入步骤合并来优化该过程。
	 */
	if (num_gene > 0)
		tour[0] = (Gene) 1;

	for (i = 1; i < num_gene; i++)
	{
		j = geqo_randint(root, i, 0);
		/* 检查 i != j 以避免读取未初始化的数组元素 */
		if (i != j)
			tour[i] = tour[j];
		tour[j] = (Gene) (i + 1);
	}
}

/* 城市表（city table）用于以下重组方法： */
#if defined(CX) || defined(PX) || defined(OX1) || defined(OX2)

/*
 * alloc_city_table
 *
 * 	 为城市表分配内存
 */
City *
alloc_city_table(PlannerInfo *root, int num_gene)
{
	City	   *city_table;

	/*
	 * 多 palloc 一个位置，使编号为 1..n 的节点可以直接作为下标索引；
	 * 下标 0 不使用
	 */
	city_table = palloc_array(City, num_gene + 1);

	return city_table;
}

/*
 * free_city_table
 *
 * 	  释放城市表的内存
 */
void
free_city_table(PlannerInfo *root, City * city_table)
{
	pfree(city_table);
}

#endif							/* CX || PX || OX1 || OX2 */
