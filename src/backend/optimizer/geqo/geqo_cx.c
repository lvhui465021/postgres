/*------------------------------------------------------------------------
 *
 * geqo_cx.c
 *
 * 	 循环交叉（CX）例程；
 * 	 根据 Oliver 等人的研究实现的 CX 算子
 * 	 （Proc 2nd Int'l Conf on GA's）
 *
 * src/backend/optimizer/geqo/geqo_cx.c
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

/* CX 算法采纳自 Genitor： */
/*************************************************************/
/*															 */
/* 版权声明：Copyright (c) 1990 */
/* 作者：Darrell L. Whitley */
/* 计算机科学系（Computer Science Department） */
/* 科罗拉多州立大学（Colorado State University） */
/*															 */
/* 特此授权免费分发和复制本程序的全部或任何部分， */
/* 但任何副本中都必须保留作者姓名 */
/* 以及本版权声明。 */
/*															 */
/*************************************************************/


#include "postgres.h"
#include "optimizer/geqo.h"

#if defined(CX)

#include "optimizer/geqo_random.h"
#include "optimizer/geqo_recombination.h"

/*
 * cx
 *
 * 	 循环交叉
 */
int
cx(PlannerInfo *root, Gene *tour1, Gene *tour2, Gene *offspring,
   int num_gene, City * city_table)
{
	int			i,
				start_pos,
				curr_pos;
	int			count = 0;
	int			num_diffs = 0;

	/* 初始化城市表 */
	for (i = 1; i <= num_gene; i++)
	{
		city_table[i].used = 0;
		city_table[tour2[i - 1]].tour2_position = i - 1;
		city_table[tour1[i - 1]].tour1_position = i - 1;
	}

	/* 随机选择循环起始位置 */
	start_pos = geqo_randint(root, num_gene - 1, 0);

	/* 子代继承第一个城市 */
	offspring[start_pos] = tour1[start_pos];

	/* 从 tour1 开始构建循环 */
	curr_pos = start_pos;
	city_table[(int) tour1[start_pos]].used = 1;

	count++;

	/* CX 主体部分 */


/* STEP 1 */

	while (tour2[curr_pos] != tour1[start_pos])
	{
		city_table[(int) tour2[curr_pos]].used = 1;
		curr_pos = city_table[(int) tour2[curr_pos]].tour1_position;
		offspring[curr_pos] = tour1[curr_pos];
		count++;
	}


/* STEP 2 */

	/* 未能生成完整路径（tour） */
	if (count < num_gene)
	{
		for (i = 1; i <= num_gene; i++)
		{
			if (!city_table[i].used)
			{
				offspring[city_table[i].tour2_position] =
					tour2[(int) city_table[i].tour2_position];
				count++;
			}
		}
	}


/* STEP 3 */

	/* 仍未能生成完整路径（tour） */
	if (count < num_gene)
	{

		/* 统计母代与子代之间的差异数量 */
		for (i = 0; i < num_gene; i++)
			if (tour1[i] != offspring[i])
				num_diffs++;
	}

	return num_diffs;
}

#endif							/* defined(CX) */
