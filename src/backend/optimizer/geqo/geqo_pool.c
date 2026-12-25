/*------------------------------------------------------------------------
 *
 * geqo_pool.c
 * 	  遗传算法（GA）种群池相关实现
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * src/backend/optimizer/geqo/geqo_pool.c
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

/* -- 本文件的部分内容改编自 D. Whitley 的 Genitor 算法 -- */

#include "postgres.h"

#include <float.h>
#include <limits.h>

#include "optimizer/geqo_copy.h"
#include "optimizer/geqo_pool.h"
#include "optimizer/geqo_recombination.h"


static int	compare(const void *arg1, const void *arg2);

/*
 * alloc_pool
 * 		为遗传算法（GA）种群池分配内存
 */
Pool *
alloc_pool(PlannerInfo *root, int pool_size, int string_length)
{
	Pool	   *new_pool;
	Chromosome *chromo;
	int			i;

	/* pool */
	new_pool = palloc_object(Pool);
	new_pool->size = pool_size;
	new_pool->string_length = string_length;

	/* 所有染色体 */
	new_pool->data = palloc_array(Chromosome, pool_size);

	/* 所有基因 */
	chromo = (Chromosome *) new_pool->data; /* 包含所有染色体的数组 */
	for (i = 0; i < pool_size; i++)
		chromo[i].string = palloc_array(Gene, string_length + 1);

	return new_pool;
}

/*
 * free_pool
 * 		释放遗传算法（GA）种群池的内存
 */
void
free_pool(PlannerInfo *root, Pool *pool)
{
	Chromosome *chromo;
	int			i;

	/* 所有基因 */
	chromo = (Chromosome *) pool->data; /* 包含所有染色体的数组 */
	for (i = 0; i < pool->size; i++)
		pfree(chromo[i].string);

	/* 所有染色体 */
	pfree(pool->data);

	/* pool */
	pfree(pool);
}

/*
 * random_init_pool
 * 		初始化遗传种群池
 */
void
random_init_pool(PlannerInfo *root, Pool *pool)
{
	Chromosome *chromo = (Chromosome *) pool->data;
	int			i;
	int			bad = 0;

	/*
	 * 我们会立即丢弃任何无效个体（即 geqo_eval 返回 DBL_MAX 的个体），
	 * 从而避免浪费种群池空间。
	 *
	 * 如果在 10000 次尝试后仍无法生成任何有效个体，就放弃；
	 * 这可能意味着某处出了问题，我们不应让自己陷入死循环。
	 */
	i = 0;
	while (i < pool->size)
	{
		init_tour(root, chromo[i].string, pool->string_length);
		pool->data[i].worth = geqo_eval(root, chromo[i].string,
										pool->string_length);
		if (pool->data[i].worth < DBL_MAX)
			i++;
		else
		{
			bad++;
			if (i == 0 && bad >= 10000)
				elog(ERROR, "geqo failed to make a valid plan");
		}
	}

#ifdef GEQO_DEBUG
	if (bad > 0)
		elog(DEBUG1, "%d invalid tours found while selecting %d pool entries",
			 bad, pool->size);
#endif
}

/*
 * sort_pool
 * 	 按适应度（worth）从最小到最大对输入种群池排序
 *
 * 	 如需不同的排序顺序，可能需要修改 compare() ...
 */
void
sort_pool(PlannerInfo *root, Pool *pool)
{
	qsort(pool->data, pool->size, sizeof(Chromosome), compare);
}

/*
 * compare
 * 	 供 sort_pool 使用的 qsort 比较函数
 */
static int
compare(const void *arg1, const void *arg2)
{
	const Chromosome *chromo1 = (const Chromosome *) arg1;
	const Chromosome *chromo2 = (const Chromosome *) arg2;

	if (chromo1->worth == chromo2->worth)
		return 0;
	else if (chromo1->worth > chromo2->worth)
		return 1;
	else
		return -1;
}

/*
 * alloc_chromo
 * 	  分配一个染色体及其基因串空间
 */
Chromosome *
alloc_chromo(PlannerInfo *root, int string_length)
{
	Chromosome *chromo;

	chromo = palloc_object(Chromosome);
	chromo->string = palloc_array(Gene, string_length + 1);

	return chromo;
}

/*
 * free_chromo
 * 	  释放一个染色体及其基因串空间
 */
void
free_chromo(PlannerInfo *root, Chromosome *chromo)
{
	pfree(chromo->string);
	pfree(chromo);
}

/*
 * spread_chromo
 * 	 将新染色体插入种群池，挤掉池中最差的基因
 * 	 假设 最优->最差 对应 最小->最大
 */
void
spread_chromo(PlannerInfo *root, Chromosome *chromo, Pool *pool)
{
	int			top,
				mid,
				bot;
	int			i,
				index;
	Chromosome	swap_chromo,
				tmp_chromo;

	/* 新染色体过差，无法使用 */
	if (chromo->worth > pool->data[pool->size - 1].worth)
		return;

	/* 执行二分查找以确定新染色体的下标位置 */

	top = 0;
	mid = pool->size / 2;
	bot = pool->size - 1;
	index = -1;

	while (index == -1)
	{
		/* 这 4 种情况用于确定新位置 */

		if (chromo->worth <= pool->data[top].worth)
			index = top;
		else if (chromo->worth == pool->data[mid].worth)
			index = mid;
		else if (chromo->worth == pool->data[bot].worth)
			index = bot;
		else if (bot - top <= 1)
			index = bot;


		/*
		 * 由于尚未找到新位置，这 2 种情况用于移动搜索区间下标。
		 */

		else if (chromo->worth < pool->data[mid].worth)
		{
			bot = mid;
			mid = top + ((bot - top) / 2);
		}
		else
		{						/* 即 (chromo->worth > pool->data[mid].worth) */
			top = mid;
			mid = top + ((bot - top) / 2);
		}
	}							/* ... while */

	/* 现在已得到 chromo 的插入下标 */

	/*
	 * 将从 index 开始的每个基因向后移动一位，为 chromo 腾出空间
	 */

	/*
	 * 将新基因拷贝到种群池存储空间中；总是替换池中最差的基因
	 */

	geqo_copy(root, &pool->data[pool->size - 1], chromo, pool->string_length);

	swap_chromo.string = pool->data[pool->size - 1].string;
	swap_chromo.worth = pool->data[pool->size - 1].worth;

	for (i = index; i < pool->size; i++)
	{
		tmp_chromo.string = pool->data[i].string;
		tmp_chromo.worth = pool->data[i].worth;

		pool->data[i].string = swap_chromo.string;
		pool->data[i].worth = swap_chromo.worth;

		swap_chromo.string = tmp_chromo.string;
		swap_chromo.worth = tmp_chromo.worth;
	}
}
