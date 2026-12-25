/*------------------------------------------------------------------------
 *
 * geqo_ox2.c
 *
 * 	 顺序交叉 [OX] 例程；
 * 	 根据 Syswerda 实现的 OX2 算子
 * 	 （参见 L. Davis 主编的 The Genetic Algorithms Handbook）
 *
 * src/backend/optimizer/geqo/geqo_ox2.c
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

/* ox 算法改编自 Genitor： */
/*************************************************************/
/*															 */
/* Copyright (c) 1990 */
/* Darrell L. Whitley */
/* Computer Science Department */
/* Colorado State University */
/*															 */
/* 许可声明：Permission is hereby granted to copy all or any part of */
/* 许可声明：this program for free distribution.   The author's name */
/* 许可声明：and this copyright notice must be included in any copy. */
/*															 */
/*************************************************************/

#include "postgres.h"
#include "optimizer/geqo.h"

#if defined(OX2)

#include "optimizer/geqo_random.h"
#include "optimizer/geqo_recombination.h"

/*
 * ox2
 *
 * 	 位置交叉
 */
void
ox2(PlannerInfo *root, Gene *tour1, Gene *tour2, Gene *offspring, int num_gene, City * city_table)
{
	int			k,
				j,
				count,
				pos,
				select,
				num_positions;

	/* 初始化城市表 */
	for (k = 1; k <= num_gene; k++)
	{
		city_table[k].used = 0;
		city_table[k - 1].select_list = -1;
	}

	/* 确定要从 tour1 继承的位置数量 */
	num_positions = geqo_randint(root, 2 * num_gene / 3, num_gene / 3);

	/* 生成已选城市列表 */
	for (k = 0; k < num_positions; k++)
	{
		pos = geqo_randint(root, num_gene - 1, 0);
		city_table[pos].select_list = (int) tour1[pos];
		city_table[(int) tour1[pos]].used = 1;	/* 标记为已使用 */
	}


	count = 0;
	k = 0;

	/* 将选择列表压缩至相邻位置 */
	while (count < num_positions)
	{
		if (city_table[k].select_list == -1)
		{
			j = k + 1;
			while ((city_table[j].select_list == -1) && (j < num_gene))
				j++;

			city_table[k].select_list = city_table[j].select_list;
			city_table[j].select_list = -1;
			count++;
		}
		else
			count++;
		k++;
	}

	select = 0;

	for (k = 0; k < num_gene; k++)
	{
		if (city_table[(int) tour2[k]].used)
		{
			offspring[k] = (Gene) city_table[select].select_list;
			select++;			/* 选择列表中的下一座城市 */
		}
		else
			/* 该城市尚未使用，因此从 tour2 继承 */
			offspring[k] = tour2[k];
	}
}

#endif							/* defined(OX2) */
