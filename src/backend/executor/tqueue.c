/*-------------------------------------------------------------------------
 *
 * tqueue.c
 * 	  使用 shm_mq 在并行后端之间发送和接收元组
 *
 * 类型为 DestTupleQueue 的 DestReceiver（底层为 TQueueDestReceiver）将元组
 * 从执行器写入 shm_mq。
 *
 * TupleQueueReader 从 shm_mq 读取元组并返回这些元组。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/tqueue.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/htup_details.h"
#include "executor/tqueue.h"

/*
 * DestReceiver 对象的私有内容
 *
 * queue 是指向由 DestReceiver 调用方提供的数据的指针。
 */
typedef struct TQueueDestReceiver
{
	DestReceiver pub;			/* 公共字段 */
	shm_mq_handle *queue;		/* 要发送到的 shm_mq */
} TQueueDestReceiver;

/*
 * TupleQueueReader 对象的私有内容
 *
 * queue 是指向由读取器调用方提供的数据的指针。
 *
 * "typedef struct TupleQueueReader TupleQueueReader" 位于 tqueue.h 中
 */
struct TupleQueueReader
{
	shm_mq_handle *queue;		/* 要从中接收的 shm_mq */
};

/*
 * 从查询接收一个元组，并将其发送到指定的 shm_mq。
 *
 * 如果成功则返回 true，如果 shm_mq 已分离（detached）则返回 false。
 */
static bool
tqueueReceiveSlot(TupleTableSlot *slot, DestReceiver *self)
{
	TQueueDestReceiver *tqueue = (TQueueDestReceiver *) self;
	MinimalTuple tuple;
	shm_mq_result result;
	bool		should_free;

	/* 发送元组本身。 */
	tuple = ExecFetchSlotMinimalTuple(slot, &should_free);
	result = shm_mq_send(tqueue->queue, tuple->t_len, tuple, false, false);

	if (should_free)
		pfree(tuple);

	/* 检查失败情况。 */
	if (result == SHM_MQ_DETACHED)
		return false;
	else if (result != SHM_MQ_SUCCESS)
		ereport(ERROR,
				(errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
				 errmsg("could not send tuple to shared-memory queue")));

	return true;
}

/*
 * 准备从执行器接收元组。
 */
static void
tqueueStartupReceiver(DestReceiver *self, int operation, TupleDesc typeinfo)
{
	/* 什么也不做 */
}

/*
 * 在执行器运行结束时进行清理
 */
static void
tqueueShutdownReceiver(DestReceiver *self)
{
	TQueueDestReceiver *tqueue = (TQueueDestReceiver *) self;

	if (tqueue->queue != NULL)
		shm_mq_detach(tqueue->queue);
	tqueue->queue = NULL;
}

/*
 * 使用完毕后销毁接收器
 */
static void
tqueueDestroyReceiver(DestReceiver *self)
{
	TQueueDestReceiver *tqueue = (TQueueDestReceiver *) self;

	/* 我们很可能已经与队列分离了，但还是确保一下 */
	if (tqueue->queue != NULL)
		shm_mq_detach(tqueue->queue);
	pfree(self);
}

/*
 * 创建一个向元组队列写入元组的 DestReceiver。
 */
DestReceiver *
CreateTupleQueueDestReceiver(shm_mq_handle *handle)
{
	TQueueDestReceiver *self;

	self = palloc0_object(TQueueDestReceiver);

	self->pub.receiveSlot = tqueueReceiveSlot;
	self->pub.rStartup = tqueueStartupReceiver;
	self->pub.rShutdown = tqueueShutdownReceiver;
	self->pub.rDestroy = tqueueDestroyReceiver;
	self->pub.mydest = DestTupleQueue;
	self->queue = handle;

	return (DestReceiver *) self;
}

/*
 * 创建一个元组队列读取器。
 */
TupleQueueReader *
CreateTupleQueueReader(shm_mq_handle *handle)
{
	TupleQueueReader *reader = palloc0_object(TupleQueueReader);

	reader->queue = handle;

	return reader;
}

/*
 * 销毁元组队列读取器。
 *
 * 注意：清理底层 shm_mq 是调用方的责任。我们不会在这里访问它，因为
 * 它可能已经分离。
 */
void
DestroyTupleQueueReader(TupleQueueReader *reader)
{
	pfree(reader);
}

/*
 * 从元组队列读取器获取一个元组。
 *
 * 如果没有剩余元组，或者 nowait = true 且没有就绪可返回的元组，则返回值为
 * NULL。如果 done 不为 NULL，则在没有剩余元组时设为 true，否则设为 false。
 *
 * 返回的元组（如果有）位于共享内存或私有缓冲区中，不应释放。该指针在下一次
 * 调用 TupleQueueReaderNext() 后失效。
 *
 * 即使 shm_mq_receive() 返回 SHM_MQ_WOULD_BLOCK，这仍可能从部分读取的
 * 消息中累积字节，因此即使未返回任何内容，用 nowait = true 调用此函数也是
 * 有用的。
 */
MinimalTuple
TupleQueueReaderNext(TupleQueueReader *reader, bool nowait, bool *done)
{
	MinimalTuple tuple;
	shm_mq_result result;
	Size		nbytes;
	void	   *data;

	if (done != NULL)
		*done = false;

	/* 尝试读取一条消息。 */
	result = shm_mq_receive(reader->queue, &nbytes, &data, nowait);

	/* 如果队列已分离，则设置 *done 并返回 NULL。 */
	if (result == SHM_MQ_DETACHED)
	{
		if (done != NULL)
			*done = true;
		return NULL;
	}

	/* 在非阻塞模式下，如果尚无就绪消息则退出。 */
	if (result == SHM_MQ_WOULD_BLOCK)
		return NULL;
	Assert(result == SHM_MQ_SUCCESS);

	/*
	 * 直接返回指向队列内存的指针（该内存最好已足够对齐）。
	 */
	tuple = (MinimalTuple) data;
	Assert(tuple->t_len == nbytes);

	return tuple;
}
