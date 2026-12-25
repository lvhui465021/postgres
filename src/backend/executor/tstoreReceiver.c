/*-------------------------------------------------------------------------
 *
 * tstoreReceiver.c
 * 	  将结果元组存储在 Tuplestore 中的 DestReceiver 实现。
 *
 * 可选地，我们可以强制对行外（out-of-line）TOAST 值进行 detoast（但不解压）。
 * 这用于支持 WITH HOLD 游标，即使底层表被删除，这类游标也必须保留数据。
 *
 * 同样可选地，我们可以在存储之前应用元组转换映射。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/tstoreReceiver.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/detoast.h"
#include "access/tupconvert.h"
#include "executor/tstoreReceiver.h"
#include "varatt.h"


typedef struct
{
	DestReceiver pub;
	/* parameters: */
	Tuplestorestate *tstore;	/* 数据存放位置 */
	MemoryContext cxt;			/* 包含 tstore 的内存上下文 */
	bool		detoast;		/* 是否要求我们执行 detoast？ */
	TupleDesc	target_tupdesc; /* 目标 tupdesc，如果无则为 NULL */
	const char *map_failure_msg;	/* tupdesc 映射失败消息 */
	/* workspace: */
	Datum	   *outvalues;		/* 结果元组的 values 数组 */
	Datum	   *tofree;			/* 待 pfree 释放的临时值 */
	TupleConversionMap *tupmap; /* 转换映射（如果需要） */
	TupleTableSlot *mapslot;	/* 用于映射后元组的槽 */
} TStoreState;


static bool tstoreReceiveSlot_notoast(TupleTableSlot *slot, DestReceiver *self);
static bool tstoreReceiveSlot_detoast(TupleTableSlot *slot, DestReceiver *self);
static bool tstoreReceiveSlot_tupmap(TupleTableSlot *slot, DestReceiver *self);


/*
 * 准备从执行器接收元组。
 */
static void
tstoreStartupReceiver(DestReceiver *self, int operation, TupleDesc typeinfo)
{
	TStoreState *myState = (TStoreState *) self;
	bool		needtoast = false;
	int			natts = typeinfo->natts;
	int			i;

	/* 检查是否有列需要执行 detoast 工作 */
	if (myState->detoast)
	{
		for (i = 0; i < natts; i++)
		{
			CompactAttribute *attr = TupleDescCompactAttr(typeinfo, i);

			if (attr->attisdropped)
				continue;
			if (attr->attlen == -1)
			{
				needtoast = true;
				break;
			}
		}
	}

	/* 检查是否需要元组转换 */
	if (myState->target_tupdesc)
		myState->tupmap = convert_tuples_by_position(typeinfo,
													 myState->target_tupdesc,
													 myState->map_failure_msg);
	else
		myState->tupmap = NULL;

	/* 设置合适的回调 */
	if (needtoast)
	{
		Assert(!myState->tupmap);
		myState->pub.receiveSlot = tstoreReceiveSlot_detoast;
		/* 创建工作区 */
		myState->outvalues = (Datum *)
			MemoryContextAlloc(myState->cxt, natts * sizeof(Datum));
		myState->tofree = (Datum *)
			MemoryContextAlloc(myState->cxt, natts * sizeof(Datum));
		myState->mapslot = NULL;
	}
	else if (myState->tupmap)
	{
		myState->pub.receiveSlot = tstoreReceiveSlot_tupmap;
		myState->outvalues = NULL;
		myState->tofree = NULL;
		myState->mapslot = MakeSingleTupleTableSlot(myState->target_tupdesc,
													&TTSOpsVirtual);
	}
	else
	{
		myState->pub.receiveSlot = tstoreReceiveSlot_notoast;
		myState->outvalues = NULL;
		myState->tofree = NULL;
		myState->mapslot = NULL;
	}
}

/*
 * 从执行器接收元组并将其存入 tuplestore。这适用于无需执行任何 detoast
 * 或映射的简单情况。
 */
static bool
tstoreReceiveSlot_notoast(TupleTableSlot *slot, DestReceiver *self)
{
	TStoreState *myState = (TStoreState *) self;

	tuplestore_puttupleslot(myState->tstore, slot);

	return true;
}

/*
 * 从执行器接收元组并将其存入 tuplestore。这适用于必须对任何 TOAST 值执行
 * detoast 的情况。
 */
static bool
tstoreReceiveSlot_detoast(TupleTableSlot *slot, DestReceiver *self)
{
	TStoreState *myState = (TStoreState *) self;
	TupleDesc	typeinfo = slot->tts_tupleDescriptor;
	int			natts = typeinfo->natts;
	int			nfree;
	int			i;
	MemoryContext oldcxt;

	/* 确保元组已完全解构 */
	slot_getallattrs(slot);

	/*
	 * 取回任何行外 datum。我们在 myState->outvalues[] 中构建新的 datum 数组
	 * （但可以复用槽的 isnull 数组）。同时记住取回的值以便随后释放。
	 */
	nfree = 0;
	for (i = 0; i < natts; i++)
	{
		Datum		val = slot->tts_values[i];
		CompactAttribute *attr = TupleDescCompactAttr(typeinfo, i);

		if (!attr->attisdropped && attr->attlen == -1 && !slot->tts_isnull[i])
		{
			if (VARATT_IS_EXTERNAL(DatumGetPointer(val)))
			{
				val = PointerGetDatum(detoast_external_attr((varlena *)
															DatumGetPointer(val)));
				myState->tofree[nfree++] = val;
			}
		}

		myState->outvalues[i] = val;
	}

	/*
	 * 将修改后的元组推入 tuplestore。
	 */
	oldcxt = MemoryContextSwitchTo(myState->cxt);
	tuplestore_putvalues(myState->tstore, typeinfo,
						 myState->outvalues, slot->tts_isnull);
	MemoryContextSwitchTo(oldcxt);

	/* 并释放任何临时的 detoast 值 */
	for (i = 0; i < nfree; i++)
		pfree(DatumGetPointer(myState->tofree[i]));

	return true;
}

/*
 * 从执行器接收元组并将其存入 tuplestore。这适用于必须应用元组转换映射的
 * 情况。
 */
static bool
tstoreReceiveSlot_tupmap(TupleTableSlot *slot, DestReceiver *self)
{
	TStoreState *myState = (TStoreState *) self;

	execute_attr_map_slot(myState->tupmap->attrMap, slot, myState->mapslot);
	tuplestore_puttupleslot(myState->tstore, myState->mapslot);

	return true;
}

/*
 * 在执行器运行结束时进行清理
 */
static void
tstoreShutdownReceiver(DestReceiver *self)
{
	TStoreState *myState = (TStoreState *) self;

	/* 如有工作区则予以释放 */
	if (myState->outvalues)
		pfree(myState->outvalues);
	myState->outvalues = NULL;
	if (myState->tofree)
		pfree(myState->tofree);
	myState->tofree = NULL;
	if (myState->tupmap)
		free_conversion_map(myState->tupmap);
	myState->tupmap = NULL;
	if (myState->mapslot)
		ExecDropSingleTupleTableSlot(myState->mapslot);
	myState->mapslot = NULL;
}

/*
 * 使用完毕后销毁接收器
 */
static void
tstoreDestroyReceiver(DestReceiver *self)
{
	pfree(self);
}

/*
 * 初始创建 DestReceiver 对象。
 */
DestReceiver *
CreateTuplestoreDestReceiver(void)
{
	TStoreState *self = palloc0_object(TStoreState);

	self->pub.receiveSlot = tstoreReceiveSlot_notoast;	/* 可能会改变 */
	self->pub.rStartup = tstoreStartupReceiver;
	self->pub.rShutdown = tstoreShutdownReceiver;
	self->pub.rDestroy = tstoreDestroyReceiver;
	self->pub.mydest = DestTuplestore;

	/* 私有字段将由 SetTuplestoreDestReceiverParams 设置 */

	return (DestReceiver *) self;
}

/*
 * 为 TuplestoreDestReceiver 设置参数
 *
 * tStore：存放元组的位置
 * tContext：包含 tStore 的内存上下文
 * detoast：是否强制 detoast 所包含的数据？
 * target_tupdesc：如果不为 NULL，则强制将元组转换为该行类型
 * map_failure_msg：如果映射到 target_tupdesc 失败时使用的错误消息
 *
 * 我们目前不同时支持 detoast 和 target_tupdesc，只是因为没有现有调用方
 * 需要这种组合。
 */
void
SetTuplestoreDestReceiverParams(DestReceiver *self,
								Tuplestorestate *tStore,
								MemoryContext tContext,
								bool detoast,
								TupleDesc target_tupdesc,
								const char *map_failure_msg)
{
	TStoreState *myState = (TStoreState *) self;

	Assert(!(detoast && target_tupdesc));

	Assert(myState->pub.mydest == DestTuplestore);
	myState->tstore = tStore;
	myState->cxt = tContext;
	myState->detoast = detoast;
	myState->target_tupdesc = target_tupdesc;
	myState->map_failure_msg = map_failure_msg;
}
