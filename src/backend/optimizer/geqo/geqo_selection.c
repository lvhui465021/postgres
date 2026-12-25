/*-------------------------------------------------------------------------
 *
 * geqo_selection.c
 * 	  遗传查询优化器的线性选择方案
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * src/backend/optimizer/geqo/geqo_selection.c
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

/* 该算法采纳自 D. Whitley 的 Genitor 算法 */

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

#include <math.h>

#include "optimizer/geqo_copy.h"
#include "optimizer/geqo_random.h"
#include "optimizer/geqo_selection.h"

static int	linear_rand(PlannerInfo *root, int pool_size, double bias);


/*
 * geqo_selection
 * 	 根据输入参数所描述的偏置，
 * 	 从种群池中选择第一个和第二个基因
 */
void
geqo_selection(PlannerInfo *root, Chromosome *momma, Chromosome *daddy,
			   Pool *pool, double bias)
{
	int			first,
				second;

	first = linear_rand(root, pool->size, bias);
	second = linear_rand(root, pool->size, bias);

	/*
	 * 确保选出的是不同基因；但若种群池大小仅为 1，
	 * 则无法做到这一点。
	 */
	if (pool->size > 1)
	{
		while (first == second)
			second = linear_rand(root, pool->size, bias);
	}

	geqo_copy(root, momma, &pool->data[first], pool->string_length);
	geqo_copy(root, daddy, &pool->data[second], pool->string_length);
}

/*
 * linear_rand
 * 	  使用输入的线性偏置在 0 与输入最大值之间
 * 	  生成随机整数
 *
 * 	  bias 是线性分布的 y 轴截距
 *
 * 	  概率分布函数为：f(x) = bias - 2(bias - 1)x
 * 			 bias = (第一条规则的概率) / (中间规则的概率)
 */
static int
linear_rand(PlannerInfo *root, int pool_size, double bias)
{
	double		index;			/* 位于 0 到 pool_size 之间的索引 */
	double		max = (double) pool_size;

	/*
	 * geqo_rand() 本不应返回 1.0，但如果确实返回了 1.0，该公式
	 * 将精确得出 max，而我们需要的是 0 <= index < max。
	 * 此外，舍入误差似乎也可能产生略微超出范围的值；特别是要
	 * 避免向 sqrt() 传入略小于 0 的值。如果得到无效值，只需重试。
	 */
	do
	{
		double		sqrtval;

		sqrtval = (bias * bias) - 4.0 * (bias - 1.0) * geqo_rand(root);
		if (sqrtval > 0.0)
			sqrtval = sqrt(sqrtval);
		index = max * (bias - sqrtval) / 2.0 / (bias - 1.0);
	} while (index < 0.0 || index >= max);

	return (int) index;
}
