/*------------------------------------------------------------------------
 *
 * geqo_ox1.c
 *
 * 	 顺序交叉 [OX] 例程；
 * 	 依据 Davis 提出的 OX1 算子
 * 	 (Proc Int'l Joint Conf on AI)
 *
 * src/backend/optimizer/geqo/geqo_ox1.c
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

/* 该 OX 算法采纳自 Genitor： */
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

#if defined(OX1)

#include "optimizer/geqo_random.h"
#include "optimizer/geqo_recombination.h"

/*
 * ox1
 *
 * 	 位置交叉
 */
void
ox1(PlannerInfo *root, Gene *tour1, Gene *tour2, Gene *offspring, int num_gene,
	City * city_table)
{
	int			left,
				right,
				k,
				p,
				temp;

	/* 初始化城市表 */
	for (k = 1; k <= num_gene; k++)
		city_table[k].used = 0;

	/* 选择要从 tour1 复制的片段 */
	left = geqo_randint(root, num_gene - 1, 0);
	right = geqo_randint(root, num_gene - 1, 0);

	if (left > right)
	{
		temp = left;
		left = right;
		right = temp;
	}

	/* 将片段从 tour1 复制到 offspring */
	for (k = left; k <= right; k++)
	{
		offspring[k] = tour1[k];
		city_table[(int) tour1[k]].used = 1;
	}

	k = (right + 1) % num_gene; /* 指向 offspring 的索引 */
	p = k;						/* 指向 tour2 的索引 */

	/* 将内容从 tour2 复制到 offspring */
	while (k != left)
	{
		if (!city_table[(int) tour2[p]].used)
		{
			offspring[k] = tour2[p];
			k = (k + 1) % num_gene;
			city_table[(int) tour2[p]].used = 1;
		}
		p = (p + 1) % num_gene; /* 递增 tour2 索引 */
	}
}

#endif							/* defined(OX1) */
