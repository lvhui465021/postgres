/*-------------------------------------------------------------------------
 *
 * execJunk.c
 * 	  Junk（垃圾）属性支持相关代码....
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/execJunk.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "executor/executor.h"

/*-------------------------------------------------------------------------
 * 		XXX 此处代码应重写，以利用 ExecProject() 和 ProjectionInfo 节点。
 * 			-cim 6/3/91
 *
 * 生活在执行器内部的元组属性可以是普通属性，也可以是 "junk"（垃圾）属性。
 * "junk" 属性永远不会走出执行器，即它们不会被打印、返回或存储到磁盘上。
 * 它们存在的唯一目的是保存一些仅对执行器有用的信息，主要是诸如 "ctid"
 * 之类的系统属性值，或不应输出的排序键列。
 *
 * 总体思路如下：目标列表由包含表达式的 TargetEntry 节点组成。每个
 * TargetEntry 都有一个名为 'resjunk' 的字段。如果该字段的值为 true，
 * 则对应属性是一个 "junk" 属性。
 *
 * 初始化计划时，我们调用 ExecInitJunkFilter 来创建过滤器。
 *
 * 然后我们执行计划，像对待其他属性一样处理 resjunk 属性。
 *
 * 最后，在顶层取回元组时，我们可以调用
 * ExecFindJunkAttribute/ExecGetJunkAttribute 获取所关注的垃圾属性的值，
 * 并调用 ExecFilterJunk 从元组中移除所有垃圾属性。然后这个新的 "clean"
 * （干净）元组就会被打印、插入或更新。
 *
 * -------------------------------------------------------------------------
 */

/*
 * ExecInitJunkFilter
 *
 * 初始化 Junk 过滤器。
 *
 * 传入源目标列表。输出元组描述符由非垃圾 tlist 条目构建而成。
 * 也可以传入一个可选的 resultSlot；否则由我们创建一个。
 */
JunkFilter *
ExecInitJunkFilter(List *targetList, TupleTableSlot *slot)
{
	JunkFilter *junkfilter;
	TupleDesc	cleanTupType;
	int			cleanLength;
	AttrNumber *cleanMap;

	/*
	 * 计算清理后元组的元组描述符。
	 */
	cleanTupType = ExecCleanTypeFromTL(targetList);

	/*
	 * 使用传入的槽；如果未传入，则创建一个新槽。
	 */
	if (slot)
		ExecSetSlotDescriptor(slot, cleanTupType);
	else
		slot = MakeSingleTupleTableSlot(cleanTupType, &TTSOpsVirtual);

	/*
	 * 现在计算原始元组属性与 "clean" 元组属性之间的映射关系。
	 *
	 * "map" 是一个长度为 "cleanLength" 的属性号数组，即对应 "clean" 元组
	 * 的每个属性都有一个条目。该条目的值是 "original"（原始）元组中对应
	 * 属性的属性号。（0 表示输出属性为 NULL，但本例程不使用该特性。）
	 */
	cleanLength = cleanTupType->natts;
	if (cleanLength > 0)
	{
		AttrNumber	cleanResno;
		ListCell   *t;

		cleanMap = (AttrNumber *) palloc(cleanLength * sizeof(AttrNumber));
		cleanResno = 0;
		foreach(t, targetList)
		{
			TargetEntry *tle = lfirst(t);

			if (!tle->resjunk)
			{
				cleanMap[cleanResno] = tle->resno;
				cleanResno++;
			}
		}
		Assert(cleanResno == cleanLength);
	}
	else
		cleanMap = NULL;

	/*
	 * 最后创建并初始化 JunkFilter 结构体。
	 */
	junkfilter = makeNode(JunkFilter);

	junkfilter->jf_targetList = targetList;
	junkfilter->jf_cleanTupType = cleanTupType;
	junkfilter->jf_cleanMap = cleanMap;
	junkfilter->jf_resultSlot = slot;

	return junkfilter;
}

/*
 * ExecInitJunkFilterConversion
 *
 * 初始化用于行类型转换的 JunkFilter。
 *
 * 这里，我们获得的是目标 "clean" 元组描述符，而不是从目标列表推断。
 * 目标描述符可能包含已删除的列。假定调用方已检查未删除的列与目标列表中的
 * 非垃圾列相匹配。
 */
JunkFilter *
ExecInitJunkFilterConversion(List *targetList,
							 TupleDesc cleanTupType,
							 TupleTableSlot *slot)
{
	JunkFilter *junkfilter;
	int			cleanLength;
	AttrNumber *cleanMap;
	ListCell   *t;
	int			i;

	/*
	 * 使用传入的槽；如果未传入，则创建一个新槽。
	 */
	if (slot)
		ExecSetSlotDescriptor(slot, cleanTupType);
	else
		slot = MakeSingleTupleTableSlot(cleanTupType, &TTSOpsVirtual);

	/*
	 * 计算原始元组属性与 "clean" 元组属性之间的映射关系。
	 *
	 * "map" 是一个长度为 "cleanLength" 的属性号数组，即对应 "clean" 元组
	 * 的每个属性都有一个条目。该条目的值是 "original" 元组中对应属性的属性号。
	 * 对于任何已删除的属性，我们存储 0，标记输出元组中需要一个 NULL。
	 */
	cleanLength = cleanTupType->natts;
	if (cleanLength > 0)
	{
		cleanMap = (AttrNumber *) palloc0(cleanLength * sizeof(AttrNumber));
		t = list_head(targetList);
		for (i = 0; i < cleanLength; i++)
		{
			if (TupleDescCompactAttr(cleanTupType, i)->attisdropped)
				continue;		/* map 条目已经为 0 */
			for (;;)
			{
				TargetEntry *tle = lfirst(t);

				t = lnext(targetList, t);
				if (!tle->resjunk)
				{
					cleanMap[i] = tle->resno;
					break;
				}
			}
		}
	}
	else
		cleanMap = NULL;

	/*
	 * 最后创建并初始化 JunkFilter 结构体。
	 */
	junkfilter = makeNode(JunkFilter);

	junkfilter->jf_targetList = targetList;
	junkfilter->jf_cleanTupType = cleanTupType;
	junkfilter->jf_cleanMap = cleanMap;
	junkfilter->jf_resultSlot = slot;

	return junkfilter;
}

/*
 * ExecFindJunkAttribute
 *
 * 在垃圾过滤器的目标列表中定位指定的垃圾属性，并返回其 resno。
 * 如果未找到，则返回 InvalidAttrNumber。
 */
AttrNumber
ExecFindJunkAttribute(JunkFilter *junkfilter, const char *attrName)
{
	return ExecFindJunkAttributeInTlist(junkfilter->jf_targetList, attrName);
}

/*
 * ExecFindJunkAttributeInTlist
 *
 * 在给定子计划的目标列表（不一定属于某个 JunkFilter）中查找垃圾属性。
 */
AttrNumber
ExecFindJunkAttributeInTlist(List *targetlist, const char *attrName)
{
	ListCell   *t;

	foreach(t, targetlist)
	{
		TargetEntry *tle = lfirst(t);

		if (tle->resjunk && tle->resname &&
			(strcmp(tle->resname, attrName) == 0))
		{
			/* 找到了！ */
			return tle->resno;
		}
	}

	return InvalidAttrNumber;
}

/*
 * ExecFilterJunk
 *
 * 构造并返回一个移除了所有垃圾属性的槽。
 */
TupleTableSlot *
ExecFilterJunk(JunkFilter *junkfilter, TupleTableSlot *slot)
{
	TupleTableSlot *resultSlot;
	AttrNumber *cleanMap;
	TupleDesc	cleanTupType;
	int			cleanLength;
	int			i;
	Datum	   *values;
	bool	   *isnull;
	Datum	   *old_values;
	bool	   *old_isnull;

	/*
	 * 提取旧元组的所有值。
	 */
	slot_getallattrs(slot);
	old_values = slot->tts_values;
	old_isnull = slot->tts_isnull;

	/*
	 * 从垃圾过滤器获取信息
	 */
	cleanTupType = junkfilter->jf_cleanTupType;
	cleanLength = cleanTupType->natts;
	cleanMap = junkfilter->jf_cleanMap;
	resultSlot = junkfilter->jf_resultSlot;

	/*
	 * 准备构建虚拟结果元组。
	 */
	ExecClearTuple(resultSlot);
	values = resultSlot->tts_values;
	isnull = resultSlot->tts_isnull;

	/*
	 * 将数据转置到新元组的相应字段中。
	 */
	for (i = 0; i < cleanLength; i++)
	{
		int			j = cleanMap[i];

		if (j == 0)
		{
			values[i] = (Datum) 0;
			isnull[i] = true;
		}
		else
		{
			values[i] = old_values[j - 1];
			isnull[i] = old_isnull[j - 1];
		}
	}

	/*
	 * 然后返回该虚拟元组。
	 */
	return ExecStoreVirtualTuple(resultSlot);
}
