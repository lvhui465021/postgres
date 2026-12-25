/*------------------------------------------------------------------------
 *
 * geqo_pmx.c
 *
 * 	 部分匹配交叉 [PMX] 例程；
 * 	 根据 Goldberg & Lingle 提出的 PMX 操作符
 * 	 (Proc Int'l Conf on GA's)
 *
 * src/backend/optimizer/geqo/geqo_pmx.c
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

/* PMX 算法引自 Genitor： */
/*************************************************************/
/*															 */
/* Copyright (c) 1990 */
/* Darrell L. Whitley */
/* Computer Science Department */
/* Colorado State University */
/*															 */
/* 版权声明：Permission is hereby granted to copy all or any part of */
/* 版权声明：this program for free distribution.   The author's name */
/* 版权声明：and this copyright notice must be included in any copy. */
/*															 */
/*************************************************************/

#include "postgres.h"
#include "optimizer/geqo.h"

#if defined(PMX)

#include "optimizer/geqo_random.h"
#include "optimizer/geqo_recombination.h"

/*
 * pmx
 *
 * 	 部分匹配交叉
 */
void
pmx(PlannerInfo *root, Gene *tour1, Gene *tour2, Gene *offspring, int num_gene)
{
	int		   *failed = palloc_array(int, num_gene + 1);
	int		   *from = palloc_array(int, num_gene + 1);
	int		   *indx = palloc_array(int, num_gene + 1);
	int		   *check_list = palloc_array(int, num_gene + 1);

	int			left,
				right,
				temp,
				i,
				j,
				k;
	int			mx_fail,
				found,
				mx_hold;


/* 无变异，因此启动 PMX 替换算法 */
/* 初始化 failed[]、from[]、check_list[] */
	for (k = 0; k < num_gene; k++)
	{
		failed[k] = -1;
		from[k] = -1;
		check_list[k + 1] = 0;
	}

/* 定位交叉点 */
	left = geqo_randint(root, num_gene - 1, 0);
	right = geqo_randint(root, num_gene - 1, 0);

	if (left > right)
	{
		temp = left;
		left = right;
		right = temp;
	}


/* 复制 tour2 到 offspring */
	for (k = 0; k < num_gene; k++)
	{
		offspring[k] = tour2[k];
		from[k] = DAD;
		check_list[tour2[k]]++;
	}

/* 复制 tour1 到 offspring */
	for (k = left; k <= right; k++)
	{
		check_list[offspring[k]]--;
		offspring[k] = tour1[k];
		from[k] = MOM;
		check_list[tour1[k]]++;
	}


/* PMX 主体部分 */

	mx_fail = 0;

/* STEP 1 */

	for (k = left; k <= right; k++)
	{							/* 对于 tour1-2 中的所有元素 */

		if (tour1[k] == tour2[k])
			found = 1;			/* 在 tour2 中查找匹配项 */

		else
		{
			found = 0;			/* 替换元素 */

			j = 0;
			while (!(found) && (j < num_gene))
			{
				if ((offspring[j] == tour1[k]) && (from[j] == DAD))
				{

					check_list[offspring[j]]--;
					offspring[j] = tour2[k];
					found = 1;
					check_list[tour2[k]]++;
				}

				j++;
			}
		}

		if (!(found))
		{						/* 替换基因失败 */
			failed[mx_fail] = (int) tour1[k];
			indx[mx_fail] = k;
			mx_fail++;
		}
	}							/* ... for */


/* STEP 2 */

	/* 检查是否有任何基因无法替换 */
	if (mx_fail > 0)
	{
		mx_hold = mx_fail;

		for (k = 0; k < mx_hold; k++)
		{
			found = 0;

			j = 0;
			while (!(found) && (j < num_gene))
			{

				if ((failed[k] == (int) offspring[j]) && (from[j] == DAD))
				{
					check_list[offspring[j]]--;
					offspring[j] = tour2[indx[k]];
					check_list[tour2[indx[k]]]++;

					found = 1;
					failed[k] = -1;
					mx_fail--;
				}

				j++;
			}
		}						/* ... for	 */
	}							/* ... if	 */


/* STEP 3 */

	for (k = 1; k <= num_gene; k++)
	{

		if (check_list[k] > 1)
		{
			i = 0;

			while (i < num_gene)
			{
				if ((offspring[i] == (Gene) k) && (from[i] == DAD))
				{
					j = 1;

					while (j <= num_gene)
					{
						if (check_list[j] == 0)
						{
							offspring[i] = (Gene) j;
							check_list[k]--;
							check_list[j]++;
							i = num_gene + 1;
							j = i;
						}

						j++;
					}
				}				/* ... if	 */

				i++;
			}					/* while 结束 */
		}
	}							/* ... for	 */

	pfree(failed);
	pfree(from);
	pfree(indx);
	pfree(check_list);
}

#endif							/* defined(PMX) */
