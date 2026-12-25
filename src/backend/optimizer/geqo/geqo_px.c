/*------------------------------------------------------------------------
 *
 * geqo_px.c
 *
 * 	 位置交叉（PX）例程；
 * 	 依据 Syswerda 提出的 PX 算子
 * 	 (The Genetic Algorithms Handbook, L Davis 编)
 *
 * src/backend/optimizer/geqo/geqo_px.c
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

/* px 算法借鉴自 Genitor： */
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

#if defined(PX)

#include "optimizer/geqo_random.h"
#include "optimizer/geqo_recombination.h"

/*
 * px
 *
 * 	 位置交叉
 */
void
px(PlannerInfo *root, Gene *tour1, Gene *tour2, Gene *offspring, int num_gene,
   City * city_table)
{
	int			num_positions;
	int			i,
				pos,
				tour2_index,
				offspring_index;

	/* 初始化城市表 */
	for (i = 1; i <= num_gene; i++)
		city_table[i].used = 0;

	/* 选择将直接从父代继承的随机位置 */
	num_positions = geqo_randint(root, 2 * num_gene / 3, num_gene / 3);

	/* 选择随机位置 */
	for (i = 0; i < num_positions; i++)
	{
		pos = geqo_randint(root, num_gene - 1, 0);

		offspring[pos] = tour1[pos];	/* 将城市传递给子代 */
		city_table[(int) tour1[pos]].used = 1;	/* 标记城市已使用 */
	}

	tour2_index = 0;
	offspring_index = 0;


	/* px 主体部分 */

	while (offspring_index < num_gene)
	{

		/* 子代中的下一个位置已填充 */
		if (!city_table[(int) tour1[offspring_index]].used)
		{

			/* tour1 中的下一个城市未使用 */
			if (!city_table[(int) tour2[tour2_index]].used)
			{

				/* 从 tour1 继承 */
				offspring[offspring_index] = tour2[tour2_index];

				tour2_index++;
				offspring_index++;
			}
			else
			{					/* tour2 中的下一个城市已使用 */
				tour2_index++;
			}
		}
		else
		{						/* 子代中的下一个位置已填充 */
			offspring_index++;
		}
	}
}

#endif							/* defined(PX) */
