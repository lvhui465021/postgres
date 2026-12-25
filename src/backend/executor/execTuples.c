/*-------------------------------------------------------------------------
 *
 * execTuples.c
 * 	  处理 TupleTableSlot 的例程。它们用于与元组相关的资源管理（例如，
 * 	  释放磁盘缓冲区中元组的缓冲区钉住，或释放临时元组占用的内存）。
 * 	  槽还提供访问抽象，使我们能够实现"虚拟"元组以减少数据复制开销。
 *
 * 	  处理元组类型信息的例程。目前，元组的类型信息是 FormData_pg_attribute
 * 	  数组。操作元组的例程（getattribute、formtuple 等）需要这些信息。
 *
 *
 * 	 表例程工作原理示例
 * 		假设我们有查询 SELECT emp.name FROM emp，并且查询计划中只有一个
 * 		SeqScan 节点。
 *
 * 		在 ExecutorStart() 阶段
 * 		----------------
 *
 * 		- ExecInitSeqScan() 调用 ExecInitScanTupleSlot() 为访问方法返回的
 * 		  元组构造 TupleTableSlot，并调用 ExecInitResultTypeTL() 定义节点的
 * 		  返回类型。如有必要，ExecAssignScanProjectionInfo() 会为执行目标
 * 		  列表投影产生的元组创建另一个 TupleTableSlot。
 *
 * 		在 ExecutorRun() 阶段
 * 		----------------
 * 		- SeqNext() 调用 ExecStoreBufferHeapTuple() 将访问方法返回的元组
 * 		  放入扫描元组槽中。
 *
 * 		- ExecSeqScan()（通过 ExecScan）在必要时调用 ExecProject()，将投影
 * 		  结果放入结果元组槽中。如果不需要投影，它直接返回 SeqNext() 返回的槽。
 *
 * 		- ExecutePlan() 调用输出函数。
 *
 * 		执行器代码中需要重点关注的是：传递的是指向包含元组的槽的指针，而不是
 * 		元组本身。这便于传递相关信息（例如是否应当 pfree 元组、哪个缓冲区
 * 		包含此元组、元组的元组描述符等）。这还使我们在许多情况下能够避免
 * 		物理构造投影元组。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/execTuples.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/heaptoast.h"
#include "access/htup_details.h"
#include "access/tupdesc_details.h"
#include "access/xact.h"
#include "catalog/pg_type.h"
#include "funcapi.h"
#include "nodes/nodeFuncs.h"
#include "storage/bufmgr.h"
#include "utils/builtins.h"
#include "utils/expandeddatum.h"
#include "utils/lsyscache.h"
#include "utils/typcache.h"

static TupleDesc ExecTypeFromTLInternal(List *targetList,
										bool skipjunk);
static pg_always_inline void slot_deform_heap_tuple(TupleTableSlot *slot, HeapTuple tuple, uint32 *offp,
													int reqnatts, bool support_cstring);
static inline void tts_buffer_heap_store_tuple(TupleTableSlot *slot,
											   HeapTuple tuple,
											   Buffer buffer,
											   bool transfer_pin);
static void tts_heap_store_tuple(TupleTableSlot *slot, HeapTuple tuple, bool shouldFree);


const TupleTableSlotOps TTSOpsVirtual;
const TupleTableSlotOps TTSOpsHeapTuple;
const TupleTableSlotOps TTSOpsMinimalTuple;
const TupleTableSlotOps TTSOpsBufferHeapTuple;


/*
 * TupleTableSlotOps 的实现。
 */

/*
 * VirtualTupleTableSlot 的 TupleTableSlotOps 实现。
 */
static void
tts_virtual_init(TupleTableSlot *slot)
{
}

static void
tts_virtual_release(TupleTableSlot *slot)
{
}

static void
tts_virtual_clear(TupleTableSlot *slot)
{
	if (unlikely(TTS_SHOULDFREE(slot)))
	{
		VirtualTupleTableSlot *vslot = (VirtualTupleTableSlot *) slot;

		pfree(vslot->data);
		vslot->data = NULL;

		slot->tts_flags &= ~TTS_FLAG_SHOULDFREE;
	}

	slot->tts_nvalid = 0;
	slot->tts_flags |= TTS_FLAG_EMPTY;
	ItemPointerSetInvalid(&slot->tts_tid);
}

/*
 * VirtualTupleTableSlot 始终具有完整填充的 tts_values 和 tts_isnull 数组。
 * 因此，此函数永远不应被调用。
 */
static void
tts_virtual_getsomeattrs(TupleTableSlot *slot, int natts)
{
	elog(ERROR, "getsomeattrs is not required to be called on a virtual tuple table slot");
}

/*
 * VirtualTupleTableSlot 从不提供系统属性（通用处理的属性除外，例如 tableoid）。
 * 通常我们不应到达这里，但如果到达了，则提供一条对用户友好的消息。
 */
static Datum
tts_virtual_getsysattr(TupleTableSlot *slot, int attnum, bool *isnull)
{
	Assert(!TTS_EMPTY(slot));

	ereport(ERROR,
			(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
			 errmsg("cannot retrieve a system column in this context")));

	return 0;					/* 消除编译器警告 */
}

/*
 * VirtualTupleTableSlot 从不持有存储元组。通常我们不应到达这里，但如果到达了，
 * 则提供一条对用户友好的消息。
 */
static bool
tts_virtual_is_current_xact_tuple(TupleTableSlot *slot)
{
	Assert(!TTS_EMPTY(slot));

	ereport(ERROR,
			(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
			 errmsg("don't have transaction information for this type of tuple")));

	return false;				/* 消除编译器警告 */
}

/*
 * 要物化一个虚拟槽，必须将所有不是按值传递的 datum 复制到该槽的内存上下文中。
 * 为此，先计算所需大小，并分配足够的内存以存储所有属性。这对缓存命中率有利，
 * 更重要的是只需要一次内存分配/释放。
 */
static void
tts_virtual_materialize(TupleTableSlot *slot)
{
	VirtualTupleTableSlot *vslot = (VirtualTupleTableSlot *) slot;
	TupleDesc	desc = slot->tts_tupleDescriptor;
	Size		sz = 0;
	char	   *data;

	/* 已经物化 */
	if (TTS_SHOULDFREE(slot))
		return;

	/* 计算所需的内存大小 */
	for (int natt = 0; natt < desc->natts; natt++)
	{
		CompactAttribute *att = TupleDescCompactAttr(desc, natt);
		Datum		val;

		if (att->attbyval || slot->tts_isnull[natt])
			continue;

		val = slot->tts_values[natt];

		if (att->attlen == -1 &&
			VARATT_IS_EXTERNAL_EXPANDED(DatumGetPointer(val)))
		{
			/*
			 * 我们希望展平扩展值（expanded value），以便物化槽不依赖它。
			 */
			sz = att_nominal_alignby(sz, att->attalignby);
			sz += EOH_get_flat_size(DatumGetEOHP(val));
		}
		else
		{
			sz = att_nominal_alignby(sz, att->attalignby);
			sz = att_addlength_datum(sz, att->attlen, val);
		}
	}

	/* 所有数据都是按值传递 */
	if (sz == 0)
		return;

	/* 分配内存 */
	vslot->data = data = MemoryContextAlloc(slot->tts_mcxt, sz);
	slot->tts_flags |= TTS_FLAG_SHOULDFREE;

	/* 并将所有属性复制到预分配空间中 */
	for (int natt = 0; natt < desc->natts; natt++)
	{
		CompactAttribute *att = TupleDescCompactAttr(desc, natt);
		Datum		val;

		if (att->attbyval || slot->tts_isnull[natt])
			continue;

		val = slot->tts_values[natt];

		if (att->attlen == -1 &&
			VARATT_IS_EXTERNAL_EXPANDED(DatumGetPointer(val)))
		{
			Size		data_length;

			/*
			 * 我们希望展平扩展值（expanded value），以便物化槽不依赖它。
			 */
			ExpandedObjectHeader *eoh = DatumGetEOHP(val);

			data = (char *) att_nominal_alignby(data,
												att->attalignby);
			data_length = EOH_get_flat_size(eoh);
			EOH_flatten_into(eoh, data, data_length);

			slot->tts_values[natt] = PointerGetDatum(data);
			data += data_length;
		}
		else
		{
			Size		data_length = 0;

			data = (char *) att_nominal_alignby(data, att->attalignby);
			data_length = att_addlength_datum(data_length, att->attlen, val);

			memcpy(data, DatumGetPointer(val), data_length);

			slot->tts_values[natt] = PointerGetDatum(data);
			data += data_length;
		}
	}
}

static void
tts_virtual_copyslot(TupleTableSlot *dstslot, TupleTableSlot *srcslot)
{
	TupleDesc	srcdesc = srcslot->tts_tupleDescriptor;

	tts_virtual_clear(dstslot);

	slot_getallattrs(srcslot);

	for (int natt = 0; natt < srcdesc->natts; natt++)
	{
		dstslot->tts_values[natt] = srcslot->tts_values[natt];
		dstslot->tts_isnull[natt] = srcslot->tts_isnull[natt];
	}

	dstslot->tts_nvalid = srcdesc->natts;
	dstslot->tts_flags &= ~TTS_FLAG_EMPTY;

	/* 确保存储不依赖外部内存 */
	tts_virtual_materialize(dstslot);
}

static HeapTuple
tts_virtual_copy_heap_tuple(TupleTableSlot *slot)
{
	Assert(!TTS_EMPTY(slot));

	return heap_form_tuple(slot->tts_tupleDescriptor,
						   slot->tts_values,
						   slot->tts_isnull);
}

static MinimalTuple
tts_virtual_copy_minimal_tuple(TupleTableSlot *slot, Size extra)
{
	Assert(!TTS_EMPTY(slot));

	return heap_form_minimal_tuple(slot->tts_tupleDescriptor,
								   slot->tts_values,
								   slot->tts_isnull,
								   extra);
}


/*
 * HeapTupleTableSlot 的 TupleTableSlotOps 实现。
 */

static void
tts_heap_init(TupleTableSlot *slot)
{
}

static void
tts_heap_release(TupleTableSlot *slot)
{
}

static void
tts_heap_clear(TupleTableSlot *slot)
{
	HeapTupleTableSlot *hslot = (HeapTupleTableSlot *) slot;

	/* 如果允许，则释放堆元组的内存。 */
	if (TTS_SHOULDFREE(slot))
	{
		heap_freetuple(hslot->tuple);
		slot->tts_flags &= ~TTS_FLAG_SHOULDFREE;
	}

	slot->tts_nvalid = 0;
	slot->tts_flags |= TTS_FLAG_EMPTY;
	ItemPointerSetInvalid(&slot->tts_tid);
	hslot->off = 0;
	hslot->tuple = NULL;
}

static void
tts_heap_getsomeattrs(TupleTableSlot *slot, int natts)
{
	HeapTupleTableSlot *hslot = (HeapTupleTableSlot *) slot;

	Assert(!TTS_EMPTY(slot));

	slot_deform_heap_tuple(slot, hslot->tuple, &hslot->off, natts, false);
}

static Datum
tts_heap_getsysattr(TupleTableSlot *slot, int attnum, bool *isnull)
{
	HeapTupleTableSlot *hslot = (HeapTupleTableSlot *) slot;

	Assert(!TTS_EMPTY(slot));

	/*
	 * 在某些代码路径中，可能会带着未物化的槽到达这里，这种情况下我们无法
	 * 获取系统列。
	 */
	if (!hslot->tuple)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("cannot retrieve a system column in this context")));

	return heap_getsysattr(hslot->tuple, attnum,
						   slot->tts_tupleDescriptor, isnull);
}

static bool
tts_heap_is_current_xact_tuple(TupleTableSlot *slot)
{
	HeapTupleTableSlot *hslot = (HeapTupleTableSlot *) slot;
	TransactionId xmin;

	Assert(!TTS_EMPTY(slot));

	/*
	 * 在某些代码路径中，可能会带着未物化的槽到达这里，这种情况下我们无法
	 * 检查元组是否由当前事务创建。
	 */
	if (!hslot->tuple)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("don't have a storage tuple in this context")));

	xmin = HeapTupleHeaderGetRawXmin(hslot->tuple->t_data);

	return TransactionIdIsCurrentTransactionId(xmin);
}

static void
tts_heap_materialize(TupleTableSlot *slot)
{
	HeapTupleTableSlot *hslot = (HeapTupleTableSlot *) slot;
	MemoryContext oldContext;

	Assert(!TTS_EMPTY(slot));

	/* 如果槽的元组已经物化，则无需做任何事情。 */
	if (TTS_SHOULDFREE(slot))
		return;

	oldContext = MemoryContextSwitchTo(slot->tts_mcxt);

	/*
	 * 必须从头开始拆解（deform），否则 tts_values[] 项可能指向未物化的元组
	 * （在访问时该元组可能已经消失）。
	 */
	slot->tts_nvalid = 0;
	hslot->off = 0;

	if (!hslot->tuple)
		hslot->tuple = heap_form_tuple(slot->tts_tupleDescriptor,
									   slot->tts_values,
									   slot->tts_isnull);
	else
	{
		/*
		 * 此槽中包含的元组不是在该槽的内存上下文中分配的（否则它会设置
		 * TTS_FLAG_SHOULDFREE）。将该元组复制到指定槽的内存上下文中。
		 */
		hslot->tuple = heap_copytuple(hslot->tuple);
	}

	slot->tts_flags |= TTS_FLAG_SHOULDFREE;

	MemoryContextSwitchTo(oldContext);
}

static void
tts_heap_copyslot(TupleTableSlot *dstslot, TupleTableSlot *srcslot)
{
	HeapTuple	tuple;
	MemoryContext oldcontext;

	oldcontext = MemoryContextSwitchTo(dstslot->tts_mcxt);
	tuple = ExecCopySlotHeapTuple(srcslot);
	MemoryContextSwitchTo(oldcontext);

	ExecStoreHeapTuple(tuple, dstslot, true);
}

static HeapTuple
tts_heap_get_heap_tuple(TupleTableSlot *slot)
{
	HeapTupleTableSlot *hslot = (HeapTupleTableSlot *) slot;

	Assert(!TTS_EMPTY(slot));
	if (!hslot->tuple)
		tts_heap_materialize(slot);

	return hslot->tuple;
}

static HeapTuple
tts_heap_copy_heap_tuple(TupleTableSlot *slot)
{
	HeapTupleTableSlot *hslot = (HeapTupleTableSlot *) slot;

	Assert(!TTS_EMPTY(slot));
	if (!hslot->tuple)
		tts_heap_materialize(slot);

	return heap_copytuple(hslot->tuple);
}

static MinimalTuple
tts_heap_copy_minimal_tuple(TupleTableSlot *slot, Size extra)
{
	HeapTupleTableSlot *hslot = (HeapTupleTableSlot *) slot;

	if (!hslot->tuple)
		tts_heap_materialize(slot);

	return minimal_tuple_from_heap_tuple(hslot->tuple, extra);
}

static void
tts_heap_store_tuple(TupleTableSlot *slot, HeapTuple tuple, bool shouldFree)
{
	HeapTupleTableSlot *hslot = (HeapTupleTableSlot *) slot;

	tts_heap_clear(slot);

	slot->tts_nvalid = 0;
	hslot->tuple = tuple;
	hslot->off = 0;
	slot->tts_flags &= ~(TTS_FLAG_EMPTY | TTS_FLAG_SHOULDFREE);
	slot->tts_tid = tuple->t_self;

	if (shouldFree)
		slot->tts_flags |= TTS_FLAG_SHOULDFREE;
}


/*
 * MinimalTupleTableSlot 的 TupleTableSlotOps 实现。
 */

static void
tts_minimal_init(TupleTableSlot *slot)
{
	MinimalTupleTableSlot *mslot = (MinimalTupleTableSlot *) slot;

	/*
	 * 初始化堆元组指针，以便像访问堆元组一样访问槽中所含最小元组的属性。
	 */
	mslot->tuple = &mslot->minhdr;
}

static void
tts_minimal_release(TupleTableSlot *slot)
{
}

static void
tts_minimal_clear(TupleTableSlot *slot)
{
	MinimalTupleTableSlot *mslot = (MinimalTupleTableSlot *) slot;

	if (TTS_SHOULDFREE(slot))
	{
		heap_free_minimal_tuple(mslot->mintuple);
		slot->tts_flags &= ~TTS_FLAG_SHOULDFREE;
	}

	slot->tts_nvalid = 0;
	slot->tts_flags |= TTS_FLAG_EMPTY;
	ItemPointerSetInvalid(&slot->tts_tid);
	mslot->off = 0;
	mslot->mintuple = NULL;
}

static void
tts_minimal_getsomeattrs(TupleTableSlot *slot, int natts)
{
	MinimalTupleTableSlot *mslot = (MinimalTupleTableSlot *) slot;

	Assert(!TTS_EMPTY(slot));

	slot_deform_heap_tuple(slot, mslot->tuple, &mslot->off, natts, true);
}

/*
 * MinimalTupleTableSlot 从不提供系统属性。通常我们不应到达这里，但如果
 * 到达了，则提供一条对用户友好的消息。
 */
static Datum
tts_minimal_getsysattr(TupleTableSlot *slot, int attnum, bool *isnull)
{
	Assert(!TTS_EMPTY(slot));

	ereport(ERROR,
			(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
			 errmsg("cannot retrieve a system column in this context")));

	return 0;					/* 消除编译器警告 */
}

/*
 * 在 MinimalTuple 抽象中，事务信息不可用。通常我们不应到达这里，但如果
 * 到达了，则提供一条对用户友好的消息。
 */
static bool
tts_minimal_is_current_xact_tuple(TupleTableSlot *slot)
{
	Assert(!TTS_EMPTY(slot));

	ereport(ERROR,
			(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
			 errmsg("don't have transaction information for this type of tuple")));

	return false;				/* 消除编译器警告 */
}

static void
tts_minimal_materialize(TupleTableSlot *slot)
{
	MinimalTupleTableSlot *mslot = (MinimalTupleTableSlot *) slot;
	MemoryContext oldContext;

	Assert(!TTS_EMPTY(slot));

	/* 如果槽的元组已经物化，则无需做任何事情。 */
	if (TTS_SHOULDFREE(slot))
		return;

	oldContext = MemoryContextSwitchTo(slot->tts_mcxt);

	/*
	 * 必须从头开始拆解，否则 tts_values[] 项可能指向未物化的元组（在访问时
	 * 该元组可能已经消失）。
	 */
	slot->tts_nvalid = 0;
	mslot->off = 0;

	if (!mslot->mintuple)
	{
		mslot->mintuple = heap_form_minimal_tuple(slot->tts_tupleDescriptor,
												  slot->tts_values,
												  slot->tts_isnull,
												  0);
	}
	else
	{
		/*
		 * 此槽中包含的最小元组不是在该槽的内存上下文中分配的（否则它会设置
		 * TTS_FLAG_SHOULDFREE）。将该最小元组复制到指定槽的内存上下文中。
		 */
		mslot->mintuple = heap_copy_minimal_tuple(mslot->mintuple, 0);
	}

	slot->tts_flags |= TTS_FLAG_SHOULDFREE;

	Assert(mslot->tuple == &mslot->minhdr);

	mslot->minhdr.t_len = mslot->mintuple->t_len + MINIMAL_TUPLE_OFFSET;
	mslot->minhdr.t_data = (HeapTupleHeader) ((char *) mslot->mintuple - MINIMAL_TUPLE_OFFSET);

	MemoryContextSwitchTo(oldContext);
}

static void
tts_minimal_copyslot(TupleTableSlot *dstslot, TupleTableSlot *srcslot)
{
	MemoryContext oldcontext;
	MinimalTuple mintuple;

	oldcontext = MemoryContextSwitchTo(dstslot->tts_mcxt);
	mintuple = ExecCopySlotMinimalTuple(srcslot);
	MemoryContextSwitchTo(oldcontext);

	ExecStoreMinimalTuple(mintuple, dstslot, true);
}

static MinimalTuple
tts_minimal_get_minimal_tuple(TupleTableSlot *slot)
{
	MinimalTupleTableSlot *mslot = (MinimalTupleTableSlot *) slot;

	if (!mslot->mintuple)
		tts_minimal_materialize(slot);

	return mslot->mintuple;
}

static HeapTuple
tts_minimal_copy_heap_tuple(TupleTableSlot *slot)
{
	MinimalTupleTableSlot *mslot = (MinimalTupleTableSlot *) slot;

	if (!mslot->mintuple)
		tts_minimal_materialize(slot);

	return heap_tuple_from_minimal_tuple(mslot->mintuple);
}

static MinimalTuple
tts_minimal_copy_minimal_tuple(TupleTableSlot *slot, Size extra)
{
	MinimalTupleTableSlot *mslot = (MinimalTupleTableSlot *) slot;

	if (!mslot->mintuple)
		tts_minimal_materialize(slot);

	return heap_copy_minimal_tuple(mslot->mintuple, extra);
}

static void
tts_minimal_store_tuple(TupleTableSlot *slot, MinimalTuple mtup, bool shouldFree)
{
	MinimalTupleTableSlot *mslot = (MinimalTupleTableSlot *) slot;

	tts_minimal_clear(slot);

	Assert(!TTS_SHOULDFREE(slot));
	Assert(TTS_EMPTY(slot));

	slot->tts_flags &= ~TTS_FLAG_EMPTY;
	slot->tts_nvalid = 0;
	mslot->off = 0;

	mslot->mintuple = mtup;
	Assert(mslot->tuple == &mslot->minhdr);
	mslot->minhdr.t_len = mtup->t_len + MINIMAL_TUPLE_OFFSET;
	mslot->minhdr.t_data = (HeapTupleHeader) ((char *) mtup - MINIMAL_TUPLE_OFFSET);
	/* 由于我们不允许访问 t_self 或 t_tableOid，因此无需设置它们 */

	if (shouldFree)
		slot->tts_flags |= TTS_FLAG_SHOULDFREE;
}


/*
 * BufferHeapTupleTableSlot 的 TupleTableSlotOps 实现。
 */

static void
tts_buffer_heap_init(TupleTableSlot *slot)
{
}

static void
tts_buffer_heap_release(TupleTableSlot *slot)
{
}

static void
tts_buffer_heap_clear(TupleTableSlot *slot)
{
	BufferHeapTupleTableSlot *bslot = (BufferHeapTupleTableSlot *) slot;

	/*
	 * 如果允许，则释放堆元组的内存。来自缓冲区的元组永远不能释放，但我们可能
	 * 已经将来自缓冲区的元组物化，这样的元组是可以释放的。
	 */
	if (TTS_SHOULDFREE(slot))
	{
		/* 在物化元组时，我们应该已经取消了对缓冲区的钉住。 */
		Assert(!BufferIsValid(bslot->buffer));

		heap_freetuple(bslot->base.tuple);
		slot->tts_flags &= ~TTS_FLAG_SHOULDFREE;
	}

	if (BufferIsValid(bslot->buffer))
		ReleaseBuffer(bslot->buffer);

	slot->tts_nvalid = 0;
	slot->tts_flags |= TTS_FLAG_EMPTY;
	ItemPointerSetInvalid(&slot->tts_tid);
	bslot->base.tuple = NULL;
	bslot->base.off = 0;
	bslot->buffer = InvalidBuffer;
}

static void
tts_buffer_heap_getsomeattrs(TupleTableSlot *slot, int natts)
{
	BufferHeapTupleTableSlot *bslot = (BufferHeapTupleTableSlot *) slot;

	Assert(!TTS_EMPTY(slot));

	slot_deform_heap_tuple(slot, bslot->base.tuple, &bslot->base.off, natts, false);
}

static Datum
tts_buffer_heap_getsysattr(TupleTableSlot *slot, int attnum, bool *isnull)
{
	BufferHeapTupleTableSlot *bslot = (BufferHeapTupleTableSlot *) slot;

	Assert(!TTS_EMPTY(slot));

	/*
	 * 在某些代码路径中，可能会带着未物化的槽到达这里，这种情况下我们无法
	 * 获取系统列。
	 */
	if (!bslot->base.tuple)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("cannot retrieve a system column in this context")));

	return heap_getsysattr(bslot->base.tuple, attnum,
						   slot->tts_tupleDescriptor, isnull);
}

static bool
tts_buffer_is_current_xact_tuple(TupleTableSlot *slot)
{
	BufferHeapTupleTableSlot *bslot = (BufferHeapTupleTableSlot *) slot;
	TransactionId xmin;

	Assert(!TTS_EMPTY(slot));

	/*
	 * 在某些代码路径中，可能会带着未物化的槽到达这里，这种情况下我们无法
	 * 检查元组是否由当前事务创建。
	 */
	if (!bslot->base.tuple)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("don't have a storage tuple in this context")));

	xmin = HeapTupleHeaderGetRawXmin(bslot->base.tuple->t_data);

	return TransactionIdIsCurrentTransactionId(xmin);
}

static void
tts_buffer_heap_materialize(TupleTableSlot *slot)
{
	BufferHeapTupleTableSlot *bslot = (BufferHeapTupleTableSlot *) slot;
	MemoryContext oldContext;

	Assert(!TTS_EMPTY(slot));

	/* 如果槽的元组已经物化，则无需做任何事情。 */
	if (TTS_SHOULDFREE(slot))
		return;

	oldContext = MemoryContextSwitchTo(slot->tts_mcxt);

	/*
	 * 必须从头开始拆解，否则 tts_values[] 项可能指向未物化的元组（在访问时
	 * 该元组可能已经消失）。
	 */
	bslot->base.off = 0;
	slot->tts_nvalid = 0;

	if (!bslot->base.tuple)
	{
		/*
		 * 通常 BufferHeapTupleTableSlot 应当有一个关联的元组和缓冲区，除非它已
		 * 物化（那会在上面提前返回）。但有时允许在缓冲区槽中存储虚拟元组也很
		 * 有用，而这种槽同样需要支持物化。
		 */
		bslot->base.tuple = heap_form_tuple(slot->tts_tupleDescriptor,
											slot->tts_values,
											slot->tts_isnull);
	}
	else
	{
		bslot->base.tuple = heap_copytuple(bslot->base.tuple);

		/*
		 * 存储在 BufferHeapTupleTableSlot 中的堆元组应当有一个关联的缓冲区，
		 * 除非它是物化的或虚拟的。
		 */
		if (likely(BufferIsValid(bslot->buffer)))
			ReleaseBuffer(bslot->buffer);
		bslot->buffer = InvalidBuffer;
	}

	/*
	 * 在释放缓冲区（如有）之前，我们不会设置 TTS_FLAG_SHOULDFREE。这避免了
	 * 出现违背断言的瞬态状态（断言要求带有 TTS_FLAG_SHOULDFREE 的槽不拥有
	 * 缓冲区）。在极不可能发生的情况下，如果上面的 ReleaseBuffer() 报错，
	 * 我们实际上会泄漏复制的元组，但这似乎相当无害。
	 */
	slot->tts_flags |= TTS_FLAG_SHOULDFREE;

	MemoryContextSwitchTo(oldContext);
}

static void
tts_buffer_heap_copyslot(TupleTableSlot *dstslot, TupleTableSlot *srcslot)
{
	BufferHeapTupleTableSlot *bsrcslot = (BufferHeapTupleTableSlot *) srcslot;
	BufferHeapTupleTableSlot *bdstslot = (BufferHeapTupleTableSlot *) dstslot;

	/*
	 * 如果源槽属于不同类型，或者是一个已经物化/虚拟的缓冲区槽，则创建元组的
	 * 新副本。否则，创建指向缓冲区内元组的新引用。
	 */
	if (dstslot->tts_ops != srcslot->tts_ops ||
		TTS_SHOULDFREE(srcslot) ||
		!bsrcslot->base.tuple)
	{
		MemoryContext oldContext;

		ExecClearTuple(dstslot);
		dstslot->tts_flags &= ~TTS_FLAG_EMPTY;
		oldContext = MemoryContextSwitchTo(dstslot->tts_mcxt);
		bdstslot->base.tuple = ExecCopySlotHeapTuple(srcslot);
		dstslot->tts_flags |= TTS_FLAG_SHOULDFREE;
		MemoryContextSwitchTo(oldContext);
	}
	else
	{
		Assert(BufferIsValid(bsrcslot->buffer));

		tts_buffer_heap_store_tuple(dstslot, bsrcslot->base.tuple,
									bsrcslot->buffer, false);

		/*
		 * 源元组的 HeapTupleData 部分可能比目标槽的生命周期短。因此将 HeapTuple
		 * 复制到我们槽的 tupdata 中，该 tupdata 保证存活足够长的时间（但仍将
		 * 指向缓冲区内部）。
		 */
		memcpy(&bdstslot->base.tupdata, bdstslot->base.tuple, sizeof(HeapTupleData));
		bdstslot->base.tuple = &bdstslot->base.tupdata;
	}
}

static HeapTuple
tts_buffer_heap_get_heap_tuple(TupleTableSlot *slot)
{
	BufferHeapTupleTableSlot *bslot = (BufferHeapTupleTableSlot *) slot;

	Assert(!TTS_EMPTY(slot));

	if (!bslot->base.tuple)
		tts_buffer_heap_materialize(slot);

	return bslot->base.tuple;
}

static HeapTuple
tts_buffer_heap_copy_heap_tuple(TupleTableSlot *slot)
{
	BufferHeapTupleTableSlot *bslot = (BufferHeapTupleTableSlot *) slot;

	Assert(!TTS_EMPTY(slot));

	if (!bslot->base.tuple)
		tts_buffer_heap_materialize(slot);

	return heap_copytuple(bslot->base.tuple);
}

static MinimalTuple
tts_buffer_heap_copy_minimal_tuple(TupleTableSlot *slot, Size extra)
{
	BufferHeapTupleTableSlot *bslot = (BufferHeapTupleTableSlot *) slot;

	Assert(!TTS_EMPTY(slot));

	if (!bslot->base.tuple)
		tts_buffer_heap_materialize(slot);

	return minimal_tuple_from_heap_tuple(bslot->base.tuple, extra);
}

static inline void
tts_buffer_heap_store_tuple(TupleTableSlot *slot, HeapTuple tuple,
							Buffer buffer, bool transfer_pin)
{
	BufferHeapTupleTableSlot *bslot = (BufferHeapTupleTableSlot *) slot;

	if (TTS_SHOULDFREE(slot))
	{
		/* 已物化的槽不应有需要释放的缓冲区 */
		Assert(!BufferIsValid(bslot->buffer));

		heap_freetuple(bslot->base.tuple);
		slot->tts_flags &= ~TTS_FLAG_SHOULDFREE;
	}

	slot->tts_flags &= ~TTS_FLAG_EMPTY;
	slot->tts_nvalid = 0;
	bslot->base.tuple = tuple;
	bslot->base.off = 0;
	slot->tts_tid = tuple->t_self;

	/*
	 * 如果元组位于磁盘页上，只要我们仍持有指向它的指针，就保持该页被钉住。
	 * 我们假定调用方已经持有这样的钉住。如果 transfer_pin 为 true，我们将
	 * 该钉住转移到此槽；否则，我们自己再次钉住该页。
	 *
	 * 这样编码是为了优化槽之前持有同一磁盘页上元组的情况：此时释放并重新获取
	 * 钉住纯粹是浪费 CPU 周期。这在顺序扫描期间很常见，因此值得费心优化。
	 */
	if (bslot->buffer != buffer)
	{
		if (BufferIsValid(bslot->buffer))
			ReleaseBuffer(bslot->buffer);

		bslot->buffer = buffer;

		if (!transfer_pin && BufferIsValid(buffer))
			IncrBufferRefCount(buffer);
	}
	else if (transfer_pin && BufferIsValid(buffer))
	{
		/*
		 * 在 transfer_pin 模式下，调用方不会知道同页优化，所以我们必须释放它的钉住。
		 */
		ReleaseBuffer(buffer);
	}
}

/*
 * slot_deform_heap_tuple
 * 		给定一个 TupleTableSlot，从槽的物理元组中将数据提取到其 Datum/isnull
 * 		数组中。数据提取到第 reqnatts 列为止。如果给定元组中的属性不足，
 * 		则调用 slot_getmissingattrs() 填充其余属性。如果 reqnatts 大于槽的
 * 		TupleDesc 中的属性数量，则报错。
 *
 * 		这本质上是 heap_deform_tuple 的增量版本：在每次调用时，我们提取直到
 * 		所需列为止的属性，而无需重新计算之前已提取属性的信息。
 * 		slot->tts_nvalid 是已经提取的属性数量。
 *
 * 此函数被标记为始终内联，以便不同类型槽的不同 offp 可以被优化掉。
 *
 * support_cstring 应作为常量传入，以允许编译器仅在需要时于内联期间生成用于
 * 拆解 cstring 的代码。cstring 可以存在于 MinimalTuple 中，但不能存在于
 * HeapTuple 中。
 */
static pg_always_inline void
slot_deform_heap_tuple(TupleTableSlot *slot, HeapTuple tuple, uint32 *offp,
					   int reqnatts, bool support_cstring)
{
	CompactAttribute *cattrs;
	CompactAttribute *cattr;
	TupleDesc	tupleDesc = slot->tts_tupleDescriptor;
	HeapTupleHeader tup = tuple->t_data;
	size_t		attnum;
	int			firstNonCacheOffsetAttr;
	int			firstNonGuaranteedAttr;
	int			firstNullAttr;
	int			natts;
	Datum	   *values;
	bool	   *isnull;
	char	   *tp;				/* 指向元组数据的指针 */
	uint32		off;			/* 元组数据中的偏移量 */

	/* 是不是有人忘了调用 TupleDescFinalize()？ */
	Assert(tupleDesc->firstNonCachedOffsetAttr >= 0);

	isnull = slot->tts_isnull;

	/*
	 * 某些调用方可能会在检查 NOT NULL 约束之前构造和拆解元组。这里我们希望
	 * 优化仅需获取保证存在于元组中的属性（或直到该属性为止）的情况。我们依赖
	 * 槽标志被正确设置，从而仅在该优化有效时才启用它。此优化使我们能够省去从
	 * 元组读取属性数量的操作，并省去处理非按值传递属性的额外开销。
	 */
	firstNonGuaranteedAttr = Min(reqnatts, slot->tts_first_nonguaranteed);

	firstNonCacheOffsetAttr = tupleDesc->firstNonCachedOffsetAttr;

	if (HeapTupleHasNulls(tuple))
	{
		natts = HeapTupleHeaderGetNatts(tup);
		tp = (char *) tup + MAXALIGN(offsetof(HeapTupleHeaderData, t_bits) +
									 BITMAPLEN(natts));

		natts = Min(natts, reqnatts);
		if (natts > firstNonGuaranteedAttr)
		{
			uint8	   *bp = tup->t_bits;

			/* 查找第一个 NULL 属性 */
			firstNullAttr = first_null_attr(bp, natts);

			/*
			 * 并为正在从元组中获取的所有属性填充 isnull 数组。
			 */
			populate_isnull_array(bp, natts, isnull);
		}
		else
		{
			/* 否则，所有需要的列都保证存在 */
			firstNullAttr = natts;

			/*
			 * 检查 TupleDescFinalize() 在设置 firstNonGuaranteedAttr 时没有出错。
			 * 保证存在的列中永远不应该有 NULL。
			 */
			Assert(first_null_attr(tup->t_bits, natts) >= firstNullAttr);
		}
	}
	else
	{
		tp = (char *) tup + MAXALIGN(offsetof(HeapTupleHeaderData, t_bits));

		/*
		 * 仅当我们需要的列数超过保证存在的列数时，才需要查看元组的 natts
		 */
		if (reqnatts > firstNonGuaranteedAttr)
			natts = Min(HeapTupleHeaderGetNatts(tup), reqnatts);
		else
		{
			/* 无需访问元组中的属性数量 */
			natts = reqnatts;
		}

		/* 所有属性都可以在不检查 NULL 的情况下获取 */
		firstNullAttr = natts;
	}

	attnum = slot->tts_nvalid;
	values = slot->tts_values;
	slot->tts_nvalid = reqnatts;

	/*
	 * 我们将 tupleDesc 的 CompactAttribute 数组保存在 'cattrs' 中，因为通过
	 * TupleDescCompactAttr() 访问时，gcc 似乎不愿意高效地优化对
	 * CompactAttribute 元素的访问。
	 */
	cattrs = tupleDesc->compact_attrs;

	/* 确保我们正确计算了 tp */
	Assert(tp == (char *) tup + tup->t_hoff);

	if (attnum < firstNonGuaranteedAttr)
	{
		int			attlen;

		do
		{
			isnull[attnum] = false;
			cattr = &cattrs[attnum];
			attlen = cattr->attlen;

			/* 我们不预期出现任何非按值传递的类型 */
			pg_assume(attlen > 0);
			Assert(cattr->attbyval == true);

			off = cattr->attcacheoff;
			values[attnum] = fetch_att_noerr(tp + off, true, attlen);
			attnum++;
		} while (attnum < firstNonGuaranteedAttr);

		off += attlen;

		if (attnum == reqnatts)
			goto done;
	}
	else
	{
		/*
		 * 我们可能正在增量拆解元组，因此将 'off' 设为先前缓存的值。如果槽刚接收
		 * 到一个新元组，该值可能为 0。
		 */
		off = *offp;

		/* 我们预期当 attnum == 0 时 *offp 被设为 0 */
		Assert(off == 0 || attnum > 0);
	}

	/* 在第一个 NULL 之前，我们可以使用 attcacheoff */
	firstNonCacheOffsetAttr = Min(firstNonCacheOffsetAttr, firstNullAttr);

	/*
	 * 处理元组中直到第一个 NULL 属性之前、我们已缓存偏移量的部分。这些属性的
	 * 偏移量实际上是固定的，因此我们可以使用 CompactAttribute 的 attcacheoff。
	 */
	if (attnum < firstNonCacheOffsetAttr)
	{
		int			attlen;

		do
		{
			isnull[attnum] = false;
			cattr = &cattrs[attnum];
			attlen = cattr->attlen;
			off = cattr->attcacheoff;
			values[attnum] = fetch_att_noerr(tp + off,
											 cattr->attbyval,
											 attlen);
			attnum++;
		} while (attnum < firstNonCacheOffsetAttr);

		/*
		 * 将偏移量指向最后一个具有缓存偏移量的属性末尾之后。我们预期最后一个缓存
		 * 偏移量的属性具有固定宽度，因此只需将 attlen 加到 attcacheoff 上
		 */
		Assert(attlen > 0);
		off += attlen;
	}

	/*
	 * 处理元组中直到第一个 NULL 属性之前、没有固定偏移量的任何部分。此循环
	 * 与之后的循环仅在于缺少 NULL 检查。
	 */
	for (; attnum < firstNullAttr; attnum++)
	{
		int			attlen;

		isnull[attnum] = false;
		cattr = &cattrs[attnum];
		attlen = cattr->attlen;

		/*
		 * 仅当需要 cstring 支持时，才在 align_fetch_then_add() 中生成与 cstring
		 * 相关的代码。我们假定 support_cstring 会作为常量传入，以允许编译器消除
		 * 此分支。
		 */
		if (!support_cstring)
			pg_assume(attlen > 0 || attlen == -1);

		/* 对齐 'off'，获取 datum，并将 off 递增到该 datum 之后 */
		values[attnum] = align_fetch_then_add(tp,
											  &off,
											  cattr->attbyval,
											  attlen,
											  cattr->attalignby);
	}

	/*
	 * 现在处理元组中直到所请求 attnum 为止的任何剩余属性。这一次需要包含
	 * NULL 检查，因为我们现在已经到达第一个 NULL 属性。
	 */
	for (; attnum < natts; attnum++)
	{
		int			attlen;

		if (isnull[attnum])
		{
			values[attnum] = (Datum) 0;
			continue;
		}

		cattr = &cattrs[attnum];
		attlen = cattr->attlen;

		/* 同上，仅在需要时生成 cstring 代码。 */
		if (!support_cstring)
			pg_assume(attlen > 0 || attlen == -1);

		/* 对齐 'off'，获取 datum，并将 off 递增到该 datum 之后 */
		values[attnum] = align_fetch_then_add(tp,
											  &off,
											  cattr->attbyval,
											  attlen,
											  cattr->attalignby);
	}

	/* 获取任何缺失属性，如果 reqnatts 无效则报错 */
	if (unlikely(attnum < reqnatts))
	{
		/*
		 * 在调用函数之前缓存偏移量，以允许编译器实现尾调用优化
		 */
		*offp = off;

		Assert(HeapTupleHeaderGetNatts(tup) <= attnum);

		/*
		 * 获取所有缺失属性。我们传入 natts 而不是 attnum，因为如果我们在已经拆解
		 * 了一些缺失属性之后再拆解属性，调用 populate_isnull_array() 可能会覆盖
		 * 上一次调用 slot_getmissingattrs() 时所存储的 tts_isnull 值。
		 */
		slot_getmissingattrs(slot, HeapTupleHeaderGetNatts(tup), reqnatts);
		return;
	}
done:

	/* 保存当前偏移量以供下次执行使用 */
	*offp = off;
}

const TupleTableSlotOps TTSOpsVirtual = {
	.base_slot_size = sizeof(VirtualTupleTableSlot),
	.init = tts_virtual_init,
	.release = tts_virtual_release,
	.clear = tts_virtual_clear,
	.getsomeattrs = tts_virtual_getsomeattrs,
	.getsysattr = tts_virtual_getsysattr,
	.materialize = tts_virtual_materialize,
	.is_current_xact_tuple = tts_virtual_is_current_xact_tuple,
	.copyslot = tts_virtual_copyslot,

	/*
	 * 虚拟元组表槽不能"拥有"堆元组或最小元组。
	 */
	.get_heap_tuple = NULL,
	.get_minimal_tuple = NULL,
	.copy_heap_tuple = tts_virtual_copy_heap_tuple,
	.copy_minimal_tuple = tts_virtual_copy_minimal_tuple
};

const TupleTableSlotOps TTSOpsHeapTuple = {
	.base_slot_size = sizeof(HeapTupleTableSlot),
	.init = tts_heap_init,
	.release = tts_heap_release,
	.clear = tts_heap_clear,
	.getsomeattrs = tts_heap_getsomeattrs,
	.getsysattr = tts_heap_getsysattr,
	.is_current_xact_tuple = tts_heap_is_current_xact_tuple,
	.materialize = tts_heap_materialize,
	.copyslot = tts_heap_copyslot,
	.get_heap_tuple = tts_heap_get_heap_tuple,

	/* 堆元组表槽不能"拥有"最小元组。 */
	.get_minimal_tuple = NULL,
	.copy_heap_tuple = tts_heap_copy_heap_tuple,
	.copy_minimal_tuple = tts_heap_copy_minimal_tuple
};

const TupleTableSlotOps TTSOpsMinimalTuple = {
	.base_slot_size = sizeof(MinimalTupleTableSlot),
	.init = tts_minimal_init,
	.release = tts_minimal_release,
	.clear = tts_minimal_clear,
	.getsomeattrs = tts_minimal_getsomeattrs,
	.getsysattr = tts_minimal_getsysattr,
	.is_current_xact_tuple = tts_minimal_is_current_xact_tuple,
	.materialize = tts_minimal_materialize,
	.copyslot = tts_minimal_copyslot,

	/* 最小元组表槽不能"拥有"堆元组。 */
	.get_heap_tuple = NULL,
	.get_minimal_tuple = tts_minimal_get_minimal_tuple,
	.copy_heap_tuple = tts_minimal_copy_heap_tuple,
	.copy_minimal_tuple = tts_minimal_copy_minimal_tuple
};

const TupleTableSlotOps TTSOpsBufferHeapTuple = {
	.base_slot_size = sizeof(BufferHeapTupleTableSlot),
	.init = tts_buffer_heap_init,
	.release = tts_buffer_heap_release,
	.clear = tts_buffer_heap_clear,
	.getsomeattrs = tts_buffer_heap_getsomeattrs,
	.getsysattr = tts_buffer_heap_getsysattr,
	.is_current_xact_tuple = tts_buffer_is_current_xact_tuple,
	.materialize = tts_buffer_heap_materialize,
	.copyslot = tts_buffer_heap_copyslot,
	.get_heap_tuple = tts_buffer_heap_get_heap_tuple,

	/* 缓冲区堆元组表槽不能"拥有"最小元组。 */
	.get_minimal_tuple = NULL,
	.copy_heap_tuple = tts_buffer_heap_copy_heap_tuple,
	.copy_minimal_tuple = tts_buffer_heap_copy_minimal_tuple
};


/* ----------------------------------------------------------------
 * 				  元组表创建/删除函数
 * ----------------------------------------------------------------
 */

/* --------------------------------
 * 		MakeTupleTableSlot
 *
 * 		用于创建给定 TupleTableSlotType 的空 TupleTableSlot 的基本例程。
 * 		如果指定了 tupleDesc，则槽的描述符在其生命周期内固定，可获得一定
 * 		效率提升。如果不需要这样，则传入 NULL。'flags' 允许在 tts_flags
 * 		中设置任何非 TTS_FLAGS_TRANSIENT 标志。
 * --------------------------------
 */
TupleTableSlot *
MakeTupleTableSlot(TupleDesc tupleDesc,
				   const TupleTableSlotOps *tts_ops, uint16 flags)
{
	Size		basesz,
				allocsz;
	TupleTableSlot *slot;

	basesz = tts_ops->base_slot_size;

	/* 确保调用方没有任何办法永久设置瞬态标志 */
	flags &= ~TTS_FLAGS_TRANSIENT;

	/*
	 * 当指定了固定描述符时，我们可以通过一次性分配整个槽来减少开销。
	 *
	 * 我们将 tts_isnull 的大小向上舍入到下一个 8 的倍数。这是必需的，因为
	 * populate_isnull_array() 在将元组的 NULL 位图转换为布尔数组时，每次操作
	 * 8 个元素。
	 */
	if (tupleDesc)
		allocsz = MAXALIGN(basesz) +
			MAXALIGN(tupleDesc->natts * sizeof(Datum)) +
			TYPEALIGN(8, tupleDesc->natts * sizeof(bool));
	else
		allocsz = basesz;

	slot = palloc0(allocsz);
	/* 出于优化目的设为 const，在分配时修改是允许的 */
	*((const TupleTableSlotOps **) &slot->tts_ops) = tts_ops;
	slot->type = T_TupleTableSlot;
	slot->tts_flags = TTS_FLAG_EMPTY | flags;
	if (tupleDesc != NULL)
		slot->tts_flags |= TTS_FLAG_FIXED;
	slot->tts_tupleDescriptor = tupleDesc;
	slot->tts_mcxt = CurrentMemoryContext;
	slot->tts_nvalid = 0;

	if (tupleDesc != NULL)
	{
		slot->tts_values = (Datum *)
			(((char *) slot)
			 + MAXALIGN(basesz));

		slot->tts_isnull = (bool *)
			(((char *) slot)
			 + MAXALIGN(basesz)
			 + MAXALIGN(tupleDesc->natts * sizeof(Datum)));

		PinTupleDesc(tupleDesc);

		/*
		 * 预先计算保证存在于每个拆解到此槽中的元组里的最大属性号。当启用
		 * TTS_FLAG_OBEYS_NOT_NULL_CONSTRAINTS 标志时，我们直接从 tupleDesc 获取
		 * 预计算的值；否则禁用该优化，并将该值设为 0。
		 */
		if ((flags & TTS_FLAG_OBEYS_NOT_NULL_CONSTRAINTS) != 0)
			slot->tts_first_nonguaranteed = tupleDesc->firstNonGuaranteedAttr;
		else
			slot->tts_first_nonguaranteed = 0;
	}

	/*
	 * 并允许特定于槽类型的初始化。
	 */
	slot->tts_ops->init(slot);

	return slot;
}

/* --------------------------------
 * 		ExecAllocTableSlot
 *
 * 		在元组表（其实就是一个 List）中创建一个元组表槽。
 * --------------------------------
 */
TupleTableSlot *
ExecAllocTableSlot(List **tupleTable, TupleDesc desc,
				   const TupleTableSlotOps *tts_ops, uint16 flags)
{
	TupleTableSlot *slot = MakeTupleTableSlot(desc, tts_ops, flags);

	*tupleTable = lappend(*tupleTable, slot);

	return slot;
}

/* --------------------------------
 * 		ExecResetTupleTable
 *
 * 		这会释放元组表持有的所有资源（缓冲区钉住、tupdesc 引用计数），
 * 		并可选地释放元组表数据结构占用的内存。预期此例程由 ExecEndPlan()
 * 		调用。
 * --------------------------------
 */
void
ExecResetTupleTable(List *tupleTable,	/* 元组表 */
					bool shouldFree)	/* 如果应当释放内存，则为 true */
{
	ListCell   *lc;

	foreach(lc, tupleTable)
	{
		TupleTableSlot *slot = lfirst_node(TupleTableSlot, lc);

		/* 始终释放资源并将槽重置为空 */
		ExecClearTuple(slot);
		slot->tts_ops->release(slot);
		if (slot->tts_tupleDescriptor)
		{
			ReleaseTupleDesc(slot->tts_tupleDescriptor);
			slot->tts_tupleDescriptor = NULL;
		}

		/* 如果 shouldFree 为真，则释放槽自身占用的内存 */
		if (shouldFree)
		{
			if (!TTS_FIXED(slot))
			{
				if (slot->tts_values)
					pfree(slot->tts_values);
				if (slot->tts_isnull)
					pfree(slot->tts_isnull);
			}
			pfree(slot);
		}
	}

	/* 如果 shouldFree 为真，则释放链表结构 */
	if (shouldFree)
		list_free(tupleTable);
}

/* --------------------------------
 * 		MakeSingleTupleTableSlot
 *
 * 		这是一个便捷例程，用于需要一个并非来自主执行器元组表的独立
 * 		TupleTableSlot 的操作。它会创建一个给定 TupleTableSlotType 的单个
 * 		槽，并初始化其使用给定的元组描述符。
 * --------------------------------
 */
TupleTableSlot *
MakeSingleTupleTableSlot(TupleDesc tupdesc,
						 const TupleTableSlotOps *tts_ops)
{
	TupleTableSlot *slot = MakeTupleTableSlot(tupdesc, tts_ops, 0);

	return slot;
}

/* --------------------------------
 * 		ExecDropSingleTupleTableSlot
 *
 * 		释放由 MakeSingleTupleTableSlot 创建的 TupleTableSlot。
 * 		不要对属于元组表链表的槽使用此函数！
 * --------------------------------
 */
void
ExecDropSingleTupleTableSlot(TupleTableSlot *slot)
{
	/* 这应当与 ExecResetTupleTable 对单个槽的处理一致 */
	Assert(IsA(slot, TupleTableSlot));
	ExecClearTuple(slot);
	slot->tts_ops->release(slot);
	if (slot->tts_tupleDescriptor)
		ReleaseTupleDesc(slot->tts_tupleDescriptor);
	if (!TTS_FIXED(slot))
	{
		if (slot->tts_values)
			pfree(slot->tts_values);
		if (slot->tts_isnull)
			pfree(slot->tts_isnull);
	}
	pfree(slot);
}


/* ----------------------------------------------------------------
 * 				  元组表槽访问器函数
 * ----------------------------------------------------------------
 */

/* --------------------------------
 * 		ExecSetSlotDescriptor
 *
 * 		此函数用于设置与槽中元组关联的元组描述符。传入的描述符必须至少具有
 * 		与槽相同的生命周期。如果它是引用计数描述符，则在槽持有引用期间，其
 * 		引用计数会被递增。
 * --------------------------------
 */
void
ExecSetSlotDescriptor(TupleTableSlot *slot, /* 要修改的槽 */
					  TupleDesc tupdesc)	/* 新的元组描述符 */
{
	Assert(!TTS_FIXED(slot));

	/* 为了安全，在修改之前确保槽为空 */
	ExecClearTuple(slot);

	/*
	 * 释放任何旧的描述符。如果存在旧的 Datum/isnull 数组，也一并释放（我们不
	 * 费心检查它们是否可以复用）。
	 */
	if (slot->tts_tupleDescriptor)
		ReleaseTupleDesc(slot->tts_tupleDescriptor);

	if (slot->tts_values)
		pfree(slot->tts_values);
	if (slot->tts_isnull)
		pfree(slot->tts_isnull);

	/*
	 * 安装新的描述符；如果它是引用计数的，则增加其引用计数。
	 */
	slot->tts_tupleDescriptor = tupdesc;
	PinTupleDesc(tupdesc);

	/*
	 * 分配适当大小的 Datum/isnull 数组。它们必须与槽具有相同的生命周期，
	 * 因此要在槽自身的内存上下文中分配。
	 */
	slot->tts_values = (Datum *)
		MemoryContextAlloc(slot->tts_mcxt, tupdesc->natts * sizeof(Datum));

	/*
	 * 我们将 tts_isnull 的大小向上舍入到下一个 8 的倍数。这是必需的，因为
	 * populate_isnull_array() 在将元组的 NULL 位图转换为布尔数组时，每次操作
	 * 8 个元素。
	 */
	slot->tts_isnull = (bool *)
		MemoryContextAlloc(slot->tts_mcxt, TYPEALIGN(8, tupdesc->natts * sizeof(bool)));
}

/* --------------------------------
 * 		ExecStoreHeapTuple
 *
 * 		此函数用于将动态构造的物理元组存储到元组表中的指定槽内。
 *
 * 		tuple： 要存储的元组
 * 		slot：  要存入的 TTSOpsHeapTuple 类型槽
 * 		shouldFree：如果使用完毕后 ExecClearTuple 应当 pfree() 该元组，
 * 					则为 true
 *
 * 对于动态构造的元组，shouldFree 通常设为 'true'。但当所引用的元组保存在
 * 属于较低层执行器 Proc 节点的元组表槽中时，它可以设为 'false'。在这种
 * 情况下，较低层的槽保留所有权并负责最终释放该元组。使用此方法时，我们
 * 必须确信上层 Proc 节点会比下层节点更早失去对该元组的兴趣！如果不确定，
 * 请用 heap_copytuple 复制下层元组，并让上层元组表槽拥有该副本的所有权！
 *
 * 返回值就是传入的槽指针。
 *
 * 如果目标槽不能保证是 TTSOpsHeapTuple 类型槽，请使用开销更高的
 * ExecForceStoreHeapTuple()。
 * --------------------------------
 */
TupleTableSlot *
ExecStoreHeapTuple(HeapTuple tuple,
				   TupleTableSlot *slot,
				   bool shouldFree)
{
	/*
	 * 合理性检查
	 */
	Assert(tuple != NULL);
	Assert(slot != NULL);
	Assert(slot->tts_tupleDescriptor != NULL);

	if (unlikely(!TTS_IS_HEAPTUPLE(slot)))
		elog(ERROR, "trying to store a heap tuple into wrong type of slot");
	tts_heap_store_tuple(slot, tuple, shouldFree);

	slot->tts_tableOid = tuple->t_tableOid;

	return slot;
}

/* --------------------------------
 * 		ExecStoreBufferHeapTuple
 *
 * 		此函数用于将来自缓冲区的磁盘物理元组存储到元组表中的指定槽内。
 *
 * 		tuple： 要存储的元组
 * 		slot：  要存入的 TTSOpsBufferHeapTuple 类型槽
 * 		buffer：如果元组位于磁盘页中，则为磁盘缓冲区，否则为 InvalidBuffer
 *
 * 元组表代码会获取该缓冲区的钉住并一直持有到槽被清空，以便元组不会在我们
 * 眼皮底下消失。
 *
 * 返回值就是传入的槽指针。
 *
 * 如果目标槽不能保证是 TTSOpsBufferHeapTuple 类型槽，请使用开销更高的
 * ExecForceStoreHeapTuple()。
 * --------------------------------
 */
TupleTableSlot *
ExecStoreBufferHeapTuple(HeapTuple tuple,
						 TupleTableSlot *slot,
						 Buffer buffer)
{
	/*
	 * 合理性检查
	 */
	Assert(tuple != NULL);
	Assert(slot != NULL);
	Assert(slot->tts_tupleDescriptor != NULL);
	Assert(BufferIsValid(buffer));

	if (unlikely(!TTS_IS_BUFFERTUPLE(slot)))
		elog(ERROR, "trying to store an on-disk heap tuple into wrong type of slot");
	tts_buffer_heap_store_tuple(slot, tuple, buffer, false);

	slot->tts_tableOid = tuple->t_tableOid;

	return slot;
}

/*
 * 类似于 ExecStoreBufferHeapTuple，但将已有的钉住从调用方转移给槽，即
 * 调用方不需要、也不得释放该钉住。
 */
TupleTableSlot *
ExecStorePinnedBufferHeapTuple(HeapTuple tuple,
							   TupleTableSlot *slot,
							   Buffer buffer)
{
	/*
	 * 合理性检查
	 */
	Assert(tuple != NULL);
	Assert(slot != NULL);
	Assert(slot->tts_tupleDescriptor != NULL);
	Assert(BufferIsValid(buffer));

	if (unlikely(!TTS_IS_BUFFERTUPLE(slot)))
		elog(ERROR, "trying to store an on-disk heap tuple into wrong type of slot");
	tts_buffer_heap_store_tuple(slot, tuple, buffer, true);

	slot->tts_tableOid = tuple->t_tableOid;

	return slot;
}

/*
 * 将最小元组存入 TTSOpsMinimalTuple 类型槽中。
 *
 * 如果目标槽不能保证是 TTSOpsMinimalTuple 类型槽，请使用开销更高的
 * ExecForceStoreMinimalTuple()。
 */
TupleTableSlot *
ExecStoreMinimalTuple(MinimalTuple mtup,
					  TupleTableSlot *slot,
					  bool shouldFree)
{
	/*
	 * 合理性检查
	 */
	Assert(mtup != NULL);
	Assert(slot != NULL);
	Assert(slot->tts_tupleDescriptor != NULL);

	if (unlikely(!TTS_IS_MINIMALTUPLE(slot)))
		elog(ERROR, "trying to store a minimal tuple into wrong type of slot");
	tts_minimal_store_tuple(slot, mtup, shouldFree);

	return slot;
}

/*
 * 将 HeapTuple 存入任意类型的槽中，必要时执行转换。
 */
void
ExecForceStoreHeapTuple(HeapTuple tuple,
						TupleTableSlot *slot,
						bool shouldFree)
{
	if (TTS_IS_HEAPTUPLE(slot))
	{
		ExecStoreHeapTuple(tuple, slot, shouldFree);
	}
	else if (TTS_IS_BUFFERTUPLE(slot))
	{
		MemoryContext oldContext;
		BufferHeapTupleTableSlot *bslot = (BufferHeapTupleTableSlot *) slot;

		ExecClearTuple(slot);
		slot->tts_flags &= ~TTS_FLAG_EMPTY;
		oldContext = MemoryContextSwitchTo(slot->tts_mcxt);
		bslot->base.tuple = heap_copytuple(tuple);
		slot->tts_flags |= TTS_FLAG_SHOULDFREE;
		MemoryContextSwitchTo(oldContext);

		if (shouldFree)
			pfree(tuple);
	}
	else
	{
		ExecClearTuple(slot);
		heap_deform_tuple(tuple, slot->tts_tupleDescriptor,
						  slot->tts_values, slot->tts_isnull);
		ExecStoreVirtualTuple(slot);

		if (shouldFree)
		{
			ExecMaterializeSlot(slot);
			pfree(tuple);
		}
	}
}

/*
 * 将 MinimalTuple 存入任意类型的槽中，必要时执行转换。
 */
void
ExecForceStoreMinimalTuple(MinimalTuple mtup,
						   TupleTableSlot *slot,
						   bool shouldFree)
{
	if (TTS_IS_MINIMALTUPLE(slot))
	{
		tts_minimal_store_tuple(slot, mtup, shouldFree);
	}
	else
	{
		HeapTupleData htup;

		ExecClearTuple(slot);

		htup.t_len = mtup->t_len + MINIMAL_TUPLE_OFFSET;
		htup.t_data = (HeapTupleHeader) ((char *) mtup - MINIMAL_TUPLE_OFFSET);
		heap_deform_tuple(&htup, slot->tts_tupleDescriptor,
						  slot->tts_values, slot->tts_isnull);
		ExecStoreVirtualTuple(slot);

		if (shouldFree)
		{
			ExecMaterializeSlot(slot);
			pfree(mtup);
		}
	}
}

/* --------------------------------
 * 		ExecStoreVirtualTuple
 * 			将槽标记为包含一个虚拟元组。
 *
 * 向槽中加载虚拟元组数据的协议为：
 * 		* 调用 ExecClearTuple 将槽标记为空。
 * 		* 将数据存入 Datum/isnull 数组。
 * 		* 调用 ExecStoreVirtualTuple 将槽标记为有效。
 * 这有点不够整洁，但避免了一轮数据复制。
 * --------------------------------
 */
TupleTableSlot *
ExecStoreVirtualTuple(TupleTableSlot *slot)
{
	/*
	 * 合理性检查
	 */
	Assert(slot != NULL);
	Assert(slot->tts_tupleDescriptor != NULL);
	Assert(TTS_EMPTY(slot));

	slot->tts_flags &= ~TTS_FLAG_EMPTY;
	slot->tts_nvalid = slot->tts_tupleDescriptor->natts;

	return slot;
}

/* --------------------------------
 * 		ExecStoreAllNullTuple
 * 			设置槽使其每一列都包含 NULL。
 *
 * 乍一看这听起来很像 ExecClearTuple，但它完全不同：槽最终是满的，而不是空的。
 * --------------------------------
 */
TupleTableSlot *
ExecStoreAllNullTuple(TupleTableSlot *slot)
{
	/*
	 * 合理性检查
	 */
	Assert(slot != NULL);
	Assert(slot->tts_tupleDescriptor != NULL);

	/* 清除任何旧内容 */
	ExecClearTuple(slot);

	/*
	 * 用空值填充虚拟元组的所有列
	 */
	MemSet(slot->tts_values, 0,
		   slot->tts_tupleDescriptor->natts * sizeof(Datum));
	memset(slot->tts_isnull, true,
		   slot->tts_tupleDescriptor->natts * sizeof(bool));

	return ExecStoreVirtualTuple(slot);
}

/*
 * 将 datum 形式的 HeapTuple 存入槽中。这总是需要先将其拆解，再以虚拟形式
 * 存储。
 *
 * 在槽被物化之前，槽的内容依赖于该 datum。
 */
void
ExecStoreHeapTupleDatum(Datum data, TupleTableSlot *slot)
{
	HeapTupleData tuple = {0};
	HeapTupleHeader td;

	td = DatumGetHeapTupleHeader(data);

	tuple.t_len = HeapTupleHeaderGetDatumLength(td);
	tuple.t_self = td->t_ctid;
	tuple.t_data = td;

	ExecClearTuple(slot);

	heap_deform_tuple(&tuple, slot->tts_tupleDescriptor,
					  slot->tts_values, slot->tts_isnull);
	ExecStoreVirtualTuple(slot);
}

/*
 * ExecFetchSlotHeapTuple - 获取代表槽内容的 HeapTuple
 *
 * 返回的 HeapTuple 尽可能精确地代表槽的内容。
 *
 * 如果 materialize 为 true，槽的内容将变得独立于底层存储（即释放所有
 * 缓冲区钉住，在槽的内存上下文中分配内存）。
 *
 * 如果 shouldFree 不为 NULL，当返回元组是在调用方内存上下文中分配的且必须
 * 由调用方释放（通过显式 pfree() 或重置内存上下文）时，它将被设为 true。
 *
 * 注意：如果 materialize 为 true，则允许修改返回的元组。但此类修改是否
 * 也会影响槽的内容取决于槽的类型。尽管这不是最优雅的行为，但所有此类修改
 * 目前正在被移除。
 */
HeapTuple
ExecFetchSlotHeapTuple(TupleTableSlot *slot, bool materialize, bool *shouldFree)
{
	/*
	 * 合理性检查
	 */
	Assert(slot != NULL);
	Assert(!TTS_EMPTY(slot));

	/* 如果请求，则物化元组以便槽"拥有"它。 */
	if (materialize)
		slot->tts_ops->materialize(slot);

	if (slot->tts_ops->get_heap_tuple == NULL)
	{
		if (shouldFree)
			*shouldFree = true;
		return slot->tts_ops->copy_heap_tuple(slot);
	}
	else
	{
		if (shouldFree)
			*shouldFree = false;
		return slot->tts_ops->get_heap_tuple(slot);
	}
}

/* --------------------------------
 * 		ExecFetchSlotMinimalTuple
 * 			获取槽的最小物理元组。
 *
 * 		如果给定的元组表槽能够持有最小元组（由非 NULL 的 get_minimal_tuple
 * 		回调指示），本函数返回该回调所返回的最小元组。它假定该回调返回的
 * 		最小元组由槽"拥有"，即由槽负责释放该元组消耗的内存。因此它将
 * 		*shouldFree 设为 false，表明调用方不得释放该最小元组消耗的内存。
 * 		此时返回的最小元组应当被视为只读的。
 *
 * 		如果不支持该回调，它将调用 copy_minimal_tuple 回调，该回调预期返回
 * 		一份代表槽内容的最小元组副本。此时 *shouldFree 被设为 true，表明
 * 		调用方应当释放该最小元组消耗的内存。此时返回的最小元组可以被修改。
 * --------------------------------
 */
MinimalTuple
ExecFetchSlotMinimalTuple(TupleTableSlot *slot,
						  bool *shouldFree)
{
	/*
	 * 合理性检查
	 */
	Assert(slot != NULL);
	Assert(!TTS_EMPTY(slot));

	if (slot->tts_ops->get_minimal_tuple)
	{
		if (shouldFree)
			*shouldFree = false;
		return slot->tts_ops->get_minimal_tuple(slot);
	}
	else
	{
		if (shouldFree)
			*shouldFree = true;
		return slot->tts_ops->copy_minimal_tuple(slot, 0);
	}
}

/* --------------------------------
 * 		ExecFetchSlotHeapTupleDatum
 * 			以复合类型 Datum 的形式获取槽的元组。
 *
 * 		返回值总是在调用方的内存上下文中新执行 palloc 分配的。
 * --------------------------------
 */
Datum
ExecFetchSlotHeapTupleDatum(TupleTableSlot *slot)
{
	HeapTuple	tup;
	TupleDesc	tupdesc;
	bool		shouldFree;
	Datum		ret;

	/* 以常规物理元组形式获取槽的内容 */
	tup = ExecFetchSlotHeapTuple(slot, false, &shouldFree);
	tupdesc = slot->tts_tupleDescriptor;

	/* 转换为 Datum 形式 */
	ret = heap_copy_tuple_as_datum(tup, tupdesc);

	if (shouldFree)
		pfree(tup);

	return ret;
}

/* ----------------------------------------------------------------
 * 				便捷初始化例程
 * ----------------------------------------------------------------
 */

/* ----------------
 * 		ExecInitResultTypeTL
 *
 * 		使用计划节点的目标列表初始化结果类型。
 * ----------------
 */
void
ExecInitResultTypeTL(PlanState *planstate)
{
	TupleDesc	tupDesc = ExecTypeFromTL(planstate->plan->targetlist);

	planstate->ps_ResultTupleDesc = tupDesc;
}

/* --------------------------------
 * 		ExecInit{Result,Scan,Extra}TupleSlot[TL]
 *
 * 		这些是便捷例程，用于在继承了相应状态的节点中初始化指定的槽。
 * 		ExecInitExtraTupleSlot 用于初始化专用槽。
 * --------------------------------
 */

/* ----------------
 * 		ExecInitResultTupleSlotTL
 *
 * 		使用先前通过 ExecInitResultTypeTL() 计算的元组描述符初始化结果元组槽。
 * ----------------
 */
void
ExecInitResultSlot(PlanState *planstate, const TupleTableSlotOps *tts_ops)
{
	TupleTableSlot *slot;

	slot = ExecAllocTableSlot(&planstate->state->es_tupleTable,
							  planstate->ps_ResultTupleDesc, tts_ops, 0);
	planstate->ps_ResultTupleSlot = slot;

	planstate->resultopsfixed = planstate->ps_ResultTupleDesc != NULL;
	planstate->resultops = tts_ops;
	planstate->resultopsset = true;
}

/* ----------------
 * 		ExecInitResultTupleSlotTL
 *
 * 		使用计划节点的目标列表初始化结果元组槽。
 * ----------------
 */
void
ExecInitResultTupleSlotTL(PlanState *planstate,
						  const TupleTableSlotOps *tts_ops)
{
	ExecInitResultTypeTL(planstate);
	ExecInitResultSlot(planstate, tts_ops);
}

/* ----------------
 * 		ExecInitScanTupleSlot
 * ----------------
 */
void
ExecInitScanTupleSlot(EState *estate, ScanState *scanstate,
					  TupleDesc tupledesc, const TupleTableSlotOps *tts_ops,
					  uint16 flags)
{
	scanstate->ss_ScanTupleSlot = ExecAllocTableSlot(&estate->es_tupleTable,
													 tupledesc, tts_ops, flags);
	scanstate->ps.scandesc = tupledesc;
	scanstate->ps.scanopsfixed = tupledesc != NULL;
	scanstate->ps.scanops = tts_ops;
	scanstate->ps.scanopsset = true;
}

/* ----------------
 * 		ExecInitExtraTupleSlot
 *
 * 返回一个新创建的槽。如果 tupledesc 不为 NULL，槽将把它作为固定描述符。
 * 否则，调用方需要在使用前用 ExecSetSlotDescriptor() 设置描述符。
 * ----------------
 */
TupleTableSlot *
ExecInitExtraTupleSlot(EState *estate,
					   TupleDesc tupledesc,
					   const TupleTableSlotOps *tts_ops)
{
	return ExecAllocTableSlot(&estate->es_tupleTable, tupledesc, tts_ops, 0);
}

/* ----------------
 * 		ExecInitNullTupleSlot
 *
 * 构造一个包含给定类型全空值元组的槽。在执行外连接时，这用于替代输入元组。
 * ----------------
 */
TupleTableSlot *
ExecInitNullTupleSlot(EState *estate, TupleDesc tupType,
					  const TupleTableSlotOps *tts_ops)
{
	TupleTableSlot *slot = ExecInitExtraTupleSlot(estate, tupType, tts_ops);

	return ExecStoreAllNullTuple(slot);
}

/* ---------------------------------------------------------------
 *      用于设置/访问槽中属性的例程。
 * ---------------------------------------------------------------
 */

/*
 * 为 TupleTableSlot 填充缺失值。
 *
 * 此函数之所以暴露出来，仅仅是因为 JIT 编译的元组拆解需要它。除此例外之外，
 * 本文件外部不应该有任何调用方。
 */
void
slot_getmissingattrs(TupleTableSlot *slot, int startAttNum, int lastAttNum)
{
	AttrMissing *attrmiss = NULL;

	/* 检查无效的 attnum */
	if (unlikely(lastAttNum > slot->tts_tupleDescriptor->natts))
		elog(ERROR, "invalid attribute number %d", lastAttNum);

	if (slot->tts_tupleDescriptor->constr)
		attrmiss = slot->tts_tupleDescriptor->constr->missing;

	if (!attrmiss)
	{
		/* 完全没有缺失值数组，因此直接将所有值填为 NULL */
		for (int attnum = startAttNum; attnum < lastAttNum; attnum++)
		{
			slot->tts_values[attnum] = (Datum) 0;
			slot->tts_isnull[attnum] = true;
		}
	}
	else
	{
		/* 使用 attrmiss 设置缺失值 */
		for (int attnum = startAttNum; attnum < lastAttNum; attnum++)
		{
			slot->tts_values[attnum] = attrmiss[attnum].am_value;
			slot->tts_isnull[attnum] = !attrmiss[attnum].am_present;
		}
	}
}

/*
 * slot_getsomeattrs_int
 * 		用于供 JIT 调用 getsomeattrs() 的外部函数
 */
void
slot_getsomeattrs_int(TupleTableSlot *slot, int attnum)
{
	/* 检查调用方错误 */
	Assert(slot->tts_nvalid < attnum);	/* 已在 slot_getsomeattrs 中检查 */
	Assert(attnum > 0);

	/* 从底层元组中获取尽可能多的属性。 */
	slot->tts_ops->getsomeattrs(slot, attnum);

	/*
	 * 避免在这里添加新代码，因为那会阻止编译器对上述函数使用兄弟调用优化。
	 */
}

/* ----------------------------------------------------------------
 * 		ExecTypeFromTL
 *
 * 		为目标列表的结果元组生成元组描述符。（必须传入解析/计划 tlist，
 * 		而不是 ExprState tlist。）注意，如果存在 resjunk 列，它们会包含在
 * 		结果中。
 *
 * 		目前有大约 4 个不同的地方在创建 TupleDescriptor。它们应当全部合并，
 * 		或者也许可以重写为调用 BuildDesc()。
 * ----------------------------------------------------------------
 */
TupleDesc
ExecTypeFromTL(List *targetList)
{
	return ExecTypeFromTLInternal(targetList, false);
}

/* ----------------------------------------------------------------
 * 		ExecCleanTypeFromTL
 *
 * 		同上，但结果中会省略 resjunk 列。
 * ----------------------------------------------------------------
 */
TupleDesc
ExecCleanTypeFromTL(List *targetList)
{
	return ExecTypeFromTLInternal(targetList, true);
}

static TupleDesc
ExecTypeFromTLInternal(List *targetList, bool skipjunk)
{
	TupleDesc	typeInfo;
	ListCell   *l;
	int			len;
	int			cur_resno = 1;

	if (skipjunk)
		len = ExecCleanTargetListLength(targetList);
	else
		len = ExecTargetListLength(targetList);
	typeInfo = CreateTemplateTupleDesc(len);

	foreach(l, targetList)
	{
		TargetEntry *tle = lfirst(l);

		if (skipjunk && tle->resjunk)
			continue;
		TupleDescInitEntry(typeInfo,
						   cur_resno,
						   tle->resname,
						   exprType((Node *) tle->expr),
						   exprTypmod((Node *) tle->expr),
						   0);
		TupleDescInitEntryCollation(typeInfo,
									cur_resno,
									exprCollation((Node *) tle->expr));
		cur_resno++;
	}

	TupleDescFinalize(typeInfo);

	return typeInfo;
}

/*
 * ExecTypeFromExprList - 从 Expr 列表构造元组描述符
 *
 * 这大致类似于 ExecTypeFromTL，但我们基于裸表达式而不是 TargetEntry 工作。
 * tupledesc 的列没有附带列名。
 */
TupleDesc
ExecTypeFromExprList(List *exprList)
{
	TupleDesc	typeInfo;
	ListCell   *lc;
	int			cur_resno = 1;

	typeInfo = CreateTemplateTupleDesc(list_length(exprList));

	foreach(lc, exprList)
	{
		Node	   *e = lfirst(lc);

		TupleDescInitEntry(typeInfo,
						   cur_resno,
						   NULL,
						   exprType(e),
						   exprTypmod(e),
						   0);
		TupleDescInitEntryCollation(typeInfo,
									cur_resno,
									exprCollation(e));
		cur_resno++;
	}

	TupleDescFinalize(typeInfo);

	return typeInfo;
}

/*
 * ExecTypeSetColNames - 在 RECORD TupleDesc 中设置列名
 *
 * 列名必须以别名列表（String 节点列表）的形式提供。
 */
void
ExecTypeSetColNames(TupleDesc typeInfo, List *namesList)
{
	int			colno = 0;
	ListCell   *lc;

	/* 只有在尚未经过 bless 的 RECORD 类型中才允许修改列名 */
	Assert(typeInfo->tdtypeid == RECORDOID);
	Assert(typeInfo->tdtypmod < 0);

	foreach(lc, namesList)
	{
		char	   *cname = strVal(lfirst(lc));
		Form_pg_attribute attr;

		/* 防止名称列表过长（大概不可能发生） */
		if (colno >= typeInfo->natts)
			break;
		attr = TupleDescAttr(typeInfo, colno);
		colno++;

		/*
		 * 对于空别名或已删除列不做任何操作（这两种情况在 RECORD 类型中大概也
		 * 不会出现）
		 */
		if (cname[0] == '\0' || attr->attisdropped)
			continue;

		/* 好了，赋予列名 */
		namestrcpy(&(attr->attname), cname);
	}
}

/*
 * BlessTupleDesc - 使已完成的元组描述符可用于 SRF
 *
 * 函数返回的行类型 Datum 必须包含有效的类型信息。如果 tupdesc 来自
 * relcache 项，这会"免费"发生；但如果我们是为临时 RECORD 数据类型构造的
 * tupdesc，则不会如此。在这种情况下，我们必须通知 typcache.c 该类型的存在。
 *
 * 调用此函数之前，必须先对该 TupleDesc 调用 TupleDescFinalize()。
 */
TupleDesc
BlessTupleDesc(TupleDesc tupdesc)
{
	/* 是不是有人忘了调用 TupleDescFinalize()？ */
	Assert(tupdesc->firstNonCachedOffsetAttr >= 0);

	if (tupdesc->tdtypeid == RECORDOID &&
		tupdesc->tdtypmod < 0)
		assign_record_type_typmod(tupdesc);

	return tupdesc;				/* 仅仅为了书写方便 */
}

/*
 * TupleDescGetAttInMetadata - 基于提供的 TupleDesc 构建 AttInMetadata 结构。
 * AttInMetadata 可与 C 字符串结合使用，以生成格式正确的元组。
 */
AttInMetadata *
TupleDescGetAttInMetadata(TupleDesc tupdesc)
{
	int			natts = tupdesc->natts;
	int			i;
	Oid			atttypeid;
	Oid			attinfuncid;
	FmgrInfo   *attinfuncinfo;
	Oid		   *attioparams;
	int32	   *atttypmods;
	AttInMetadata *attinmeta;

	attinmeta = palloc_object(AttInMetadata);

	/* "Bless" 该 tupledesc，以便我们能用它生成行类型 datum */
	attinmeta->tupdesc = BlessTupleDesc(tupdesc);

	/*
	 * 收集稍后为每个属性调用 "in" 函数所需的信息
	 */
	attinfuncinfo = (FmgrInfo *) palloc0(natts * sizeof(FmgrInfo));
	attioparams = (Oid *) palloc0(natts * sizeof(Oid));
	atttypmods = (int32 *) palloc0(natts * sizeof(int32));

	for (i = 0; i < natts; i++)
	{
		Form_pg_attribute att = TupleDescAttr(tupdesc, i);

		/* 忽略已删除属性 */
		if (!att->attisdropped)
		{
			atttypeid = att->atttypid;
			getTypeInputInfo(atttypeid, &attinfuncid, &attioparams[i]);
			fmgr_info(attinfuncid, &attinfuncinfo[i]);
			atttypmods[i] = att->atttypmod;
		}
	}
	attinmeta->attinfuncs = attinfuncinfo;
	attinmeta->attioparams = attioparams;
	attinmeta->atttypmods = atttypmods;

	return attinmeta;
}

/*
 * BuildTupleFromCStrings - 给定 C 字符串形式的用户数据构造 HeapTuple。
 * values 是一个 C 字符串数组，对应返回元组的每个属性。NULL 字符串指针
 * 表示我们要创建一个 NULL 字段。
 */
HeapTuple
BuildTupleFromCStrings(AttInMetadata *attinmeta, char **values)
{
	TupleDesc	tupdesc = attinmeta->tupdesc;
	int			natts = tupdesc->natts;
	Datum	   *dvalues;
	bool	   *nulls;
	int			i;
	HeapTuple	tuple;

	dvalues = (Datum *) palloc(natts * sizeof(Datum));
	nulls = (bool *) palloc(natts * sizeof(bool));

	/*
	 * 为每个未删除属性调用 "in" 函数，即使是空值也如此，以支持域（domain）。
	 */
	for (i = 0; i < natts; i++)
	{
		if (!TupleDescCompactAttr(tupdesc, i)->attisdropped)
		{
			/* 未删除属性 */
			dvalues[i] = InputFunctionCall(&attinmeta->attinfuncs[i],
										   values[i],
										   attinmeta->attioparams[i],
										   attinmeta->atttypmods[i]);
			if (values[i] != NULL)
				nulls[i] = false;
			else
				nulls[i] = true;
		}
		else
		{
			/* 将已删除属性设为 NULL 以进行处理 */
			dvalues[i] = (Datum) 0;
			nulls[i] = true;
		}
	}

	/*
	 * 构造元组
	 */
	tuple = heap_form_tuple(tupdesc, dvalues, nulls);

	/*
	 * 释放局部 palloc 分配的空间。XXX 如果也释放按引用传递的 datum 值，大概
	 * 会更好。
	 */
	pfree(dvalues);
	pfree(nulls);

	return tuple;
}

/*
 * HeapTupleHeaderGetDatum - 将 HeapTupleHeader 指针转换为 Datum。
 *
 * 绝不能将其应用于磁盘上的元组；该元组应当是由 heap_form_tuple 或其某个
 * 包装例程（如 BuildTupleFromCStrings）新创建的。还需确保用于构造元组的
 * tupledesc 具有正确 "blessed" 的行类型。
 *
 * 以前这是一个等价于 PointerGetDatum 的宏，依赖于 heap_form_tuple 会为
 * 复合 Datum 填充适当的元组头字段。然而，我们现在要求复合 Datum 不包含任何
 * 外部 TOAST 指针。我们不希望 heap_form_tuple 本身强制执行这一点；更准确地
 * 说，该规则仅适用于实际的 Datum，而不适用于 HeapTuple 结构。因此，
 * HeapTupleHeaderGetDatum 现在是一个函数，它检测是否存在外部 TOAST 字段，
 * 若存在则构造一个包含内联字段的新元组。我们仍然需要 heap_form_tuple 插入
 * Datum 头字段，因为否则这段代码将无法获取该元组的 tupledesc。
 *
 * 注意，如果我们确实构造了新元组，它是在当前内存上下文中 palloc 分配的。
 * 要警惕在初始 heap_form_tuple 等调用与调用 HeapTuple(Header)GetDatum 之间
 * 切换内存上下文的代码。
 *
 * 对于性能关键的调用方，采取额外措施确保 heap_form_tuple 的输出中从一开始
 * 就不含 TOAST 指针可能是值得的。不过，typcache 查找以及元组拆解/重组的
 * 开销很可能被 TOAST 解引用开销淹没，因此这种额外努力带来的收益微乎其微。
 *
 * XXX 创建能够一步从字段值生成复合 Datum 的包装函数可能会更好。不过，使用
 * 现有 API 的代码实在太多，我们短期内无法摆脱这个变通方案。
 */
Datum
HeapTupleHeaderGetDatum(HeapTupleHeader tuple)
{
	Datum		result;
	TupleDesc	tupDesc;

	/* 如果元组中没有外部 TOAST 指针，则无需工作 */
	if (!HeapTupleHeaderHasExternal(tuple))
		return PointerGetDatum(tuple);

	/* 使用 heap_form_tuple 保存的类型数据来查找行类型 */
	tupDesc = lookup_rowtype_tupdesc(HeapTupleHeaderGetTypeId(tuple),
									 HeapTupleHeaderGetTypMod(tuple));

	/* 并执行展平操作 */
	result = toast_flatten_tuple_to_datum(tuple,
										  HeapTupleHeaderGetDatumLength(tuple),
										  tupDesc);

	ReleaseTupleDesc(tupDesc);

	return result;
}


/*
 * 用于像 SELECT 结果一样将元组发送给前端（或其他指定目标）的函数。这些
 * 函数由需要直接向目标投影、且不需要或不希望使用完整表函数功能的实用命令
 * 使用。目前由 EXPLAIN 和 SHOW ALL 使用。
 */
TupOutputState *
begin_tup_output_tupdesc(DestReceiver *dest,
						 TupleDesc tupdesc,
						 const TupleTableSlotOps *tts_ops)
{
	TupOutputState *tstate;

	tstate = palloc_object(TupOutputState);

	tstate->slot = MakeSingleTupleTableSlot(tupdesc, tts_ops);
	tstate->dest = dest;

	tstate->dest->rStartup(tstate->dest, (int) CMD_SELECT, tupdesc);

	return tstate;
}

/*
 * 写出单个元组
 */
void
do_tup_output(TupOutputState *tstate, const Datum *values, const bool *isnull)
{
	TupleTableSlot *slot = tstate->slot;
	int			natts = slot->tts_tupleDescriptor->natts;

	/* 确保槽为空 */
	ExecClearTuple(slot);

	/* 插入数据 */
	memcpy(slot->tts_values, values, natts * sizeof(Datum));
	memcpy(slot->tts_isnull, isnull, natts * sizeof(bool));

	/* 将槽标记为包含一个虚拟元组 */
	ExecStoreVirtualTuple(slot);

	/* 将元组发送给接收器 */
	(void) tstate->dest->receiveSlot(slot, tstate->dest);

	/* 清理 */
	ExecClearTuple(slot);
}

/*
 * 写出一段文本，在换行符处断开
 *
 * 应当仅用于单个 TEXT 属性的 tupdesc。
 */
void
do_text_output_multiline(TupOutputState *tstate, const char *txt)
{
	Datum		values[1];
	bool		isnull[1] = {false};

	while (*txt)
	{
		const char *eol;
		int			len;

		eol = strchr(txt, '\n');
		if (eol)
		{
			len = eol - txt;
			eol++;
		}
		else
		{
			len = strlen(txt);
			eol = txt + len;
		}

		values[0] = PointerGetDatum(cstring_to_text_with_len(txt, len));
		do_tup_output(tstate, values, isnull);
		pfree(DatumGetPointer(values[0]));
		txt = eol;
	}
}

void
end_tup_output(TupOutputState *tstate)
{
	tstate->dest->rShutdown(tstate->dest);
	/* 注意销毁 dest 不是我们的职责 */
	ExecDropSingleTupleTableSlot(tstate->slot);
	pfree(tstate);
}
