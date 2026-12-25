/*-------------------------------------------------------------------------
 *
 * nodeMemoize.c
 * 	  用于处理参数化节点结果缓存的例程
 *
 * Portions Copyright (c) 2021-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeMemoize.c
 *
 * Memoize nodes are intended to sit above parameterized nodes in the plan
 * tree in order to cache results from them.  The intention here is that a
 * repeat scan with a parameter value that has already been seen by the node
 * can fetch tuples from the cache rather than having to re-scan the inner
 * node all over again.  The query planner may choose to make use of one of
 * these when it thinks rescans for previously seen values are likely enough
 * to warrant adding the additional node.
 *
 * The method of cache we use is a hash table.  When the cache fills, we never
 * spill tuples to disk, instead, we choose to evict the least recently used
 * cache entry from the cache.  We remember the least recently used entry by
 * always pushing new entries and entries we look for onto the tail of a
 * doubly linked list.  This means that older items always bubble to the top
 * of this LRU list.
 *
 * Sometimes our callers won't run their scans to completion. For example a
 * semi-join only needs to run until it finds a matching tuple, and once it
 * does, the join operator skips to the next outer tuple and does not execute
 * the inner side again on that scan.  Because of this, we must keep track of
 * when a cache entry is complete, and by default, we know it is when we run
 * out of tuples to read during the scan.  However, there are cases where we
 * can mark the cache entry as complete without exhausting the scan of all
 * tuples.  One case is unique joins, where the join operator knows that there
 * will only be at most one match for any given outer tuple.  In order to
 * support such cases we allow the "singlerow" option to be set for the cache.
 * This option marks the cache entry as complete after we read the first tuple
 * from the subnode.
 *
 * It's possible when we're filling the cache for a given set of parameters
 * that we're unable to free enough memory to store any more tuples.  If this
 * happens then we'll have already evicted all other cache entries.  When
 * caching another tuple would cause us to exceed our memory budget, we must
 * free the entry that we're currently populating and move the state machine
 * into MEMO_CACHE_BYPASS_MODE.  This means that we'll not attempt to cache
 * any further tuples for this particular scan.  We don't have the memory for
 * it.  The state machine will be reset again on the next rescan.  If the
 * memory requirements to cache the next parameter's tuples are less
 * demanding, then that may allow us to start putting useful entries back into
 * the cache again.
 *
 *
 * INTERFACE ROUTINES
 *		ExecMemoize			- lookup cache, exec subplan when not found
 *		ExecInitMemoize		- initialize node and subnodes
 *		ExecEndMemoize		- shutdown node and subnodes
 *		ExecReScanMemoize	- rescan the memoize node
 *
 *		ExecMemoizeEstimate		estimates DSM space needed for parallel plan
 *		ExecMemoizeInitializeDSM initialize DSM for parallel plan
 *		ExecMemoizeInitializeWorker attach to DSM info in parallel worker
 *		ExecMemoizeRetrieveInstrumentation get instrumentation from worker
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/htup_details.h"
#include "common/hashfn.h"
#include "executor/executor.h"
#include "executor/nodeMemoize.h"
#include "lib/ilist.h"
#include "miscadmin.h"
#include "utils/datum.h"
#include "utils/lsyscache.h"

/* ExecMemoize 状态机的状态 */
#define MEMO_CACHE_LOOKUP			1	/* 尝试执行缓存查找 */
#define MEMO_CACHE_FETCH_NEXT_TUPLE	2	/* 从缓存获取另一个元组 */
#define MEMO_FILLING_CACHE			3	/* 读取外层节点以填充缓存 */
#define MEMO_CACHE_BYPASS_MODE		4	/* 旁路模式。直接从子计划读取而不缓存任何内容 */
#define MEMO_END_OF_SCAN			5	/* 准备就绪等待重新扫描 */


/* 用于内存统计的辅助宏 */
#define EMPTY_ENTRY_MEMORY_BYTES(e)		(sizeof(MemoizeEntry) + \
										 sizeof(MemoizeKey) + \
										 (e)->key->params->t_len);
#define CACHE_TUPLE_BYTES(t)			(sizeof(MemoizeTuple) + \
										 (t)->mintuple->t_len)

 /* MemoizeTuple 存储单个已缓存的元组 */
typedef struct MemoizeTuple
{
	MinimalTuple mintuple;		/* 已缓存的元组 */
	struct MemoizeTuple *next;	/* 具有相同参数值的下一个元组；如果是最后一个，则为 NULL */
} MemoizeTuple;

/*
 * MemoizeKey
 * 用于缓存条目的哈希表键，外加 LRU 链表链接
 */
typedef struct MemoizeKey
{
	MinimalTuple params;
	dlist_node	lru_node;		/* 指向 LRU 链表中下一个/前一个键的指针 */
} MemoizeKey;

/*
 * MemoizeEntry
 * 		缓存哈希表存储的数据结构体
 */
typedef struct MemoizeEntry
{
	MemoizeKey *key;			/* 用于哈希表查找的哈希键 */
	MemoizeTuple *tuplehead;	/* 指向第一个元组的指针；如果此条目未缓存任何元组，则为 NULL */
	uint32		hash;			/* 哈希值（已缓存） */
	char		status;			/* 哈希状态 */
	bool		complete;		/* 是否已将外层计划读取完毕？ */
} MemoizeEntry;


#define SH_PREFIX memoize
#define SH_ELEMENT_TYPE MemoizeEntry
#define SH_KEY_TYPE MemoizeKey *
#define SH_SCOPE static inline
#define SH_DECLARE
#include "lib/simplehash.h"

static uint32 MemoizeHash_hash(struct memoize_hash *tb,
							   const MemoizeKey *key);
static bool MemoizeHash_equal(struct memoize_hash *tb,
							  const MemoizeKey *key1,
							  const MemoizeKey *key2);

#define SH_PREFIX memoize
#define SH_ELEMENT_TYPE MemoizeEntry
#define SH_KEY_TYPE MemoizeKey *
#define SH_KEY key
#define SH_HASH_KEY(tb, key) MemoizeHash_hash(tb, key)
#define SH_EQUAL(tb, a, b) MemoizeHash_equal(tb, a, b)
#define SH_SCOPE static inline
#define SH_STORE_HASH
#define SH_GET_HASH(tb, a) a->hash
#define SH_DEFINE
#include "lib/simplehash.h"

/*
 * MemoizeHash_hash
 * 		simplehash 哈希表的哈希函数。此处不使用 'key'，因为我们要求所有
 * 		表查找都先用待查找的键值填充 MemoizeState 的 probeslot。
 */
static uint32
MemoizeHash_hash(struct memoize_hash *tb, const MemoizeKey *key)
{
	MemoizeState *mstate = (MemoizeState *) tb->private_data;
	ExprContext *econtext = mstate->ss.ps.ps_ExprContext;
	MemoryContext oldcontext;
	TupleTableSlot *pslot = mstate->probeslot;
	uint32		hashkey = 0;
	int			numkeys = mstate->nkeys;

	oldcontext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	if (mstate->binary_mode)
	{
		for (int i = 0; i < numkeys; i++)
		{
			/* 通过循环左移合并连续的哈希键 */
			hashkey = pg_rotate_left32(hashkey, 1);

			if (!pslot->tts_isnull[i])	/* 将空值视为具有哈希键 0 */
			{
				CompactAttribute *attr;
				uint32		hkey;

				attr = TupleDescCompactAttr(pslot->tts_tupleDescriptor, i);

				hkey = datum_image_hash(pslot->tts_values[i], attr->attbyval, attr->attlen);

				hashkey ^= hkey;
			}
		}
	}
	else
	{
		FmgrInfo   *hashfunctions = mstate->hashfunctions;
		Oid		   *collations = mstate->collations;

		for (int i = 0; i < numkeys; i++)
		{
			/* 通过循环左移合并连续的哈希键 */
			hashkey = pg_rotate_left32(hashkey, 1);

			if (!pslot->tts_isnull[i])	/* 将空值视为具有哈希键 0 */
			{
				uint32		hkey;

				hkey = DatumGetUInt32(FunctionCall1Coll(&hashfunctions[i],
														collations[i], pslot->tts_values[i]));
				hashkey ^= hkey;
			}
		}
	}

	MemoryContextSwitchTo(oldcontext);
	return murmurhash32(hashkey);
}

/*
 * MemoizeHash_equal
 * 		用于在哈希表查找期间确认哈希值匹配的相等性函数。从不使用 'key2'。
 * 		相反，MemoizeState 的 probeslot 总是填充有待查找内容的详细信息。
 */
static bool
MemoizeHash_equal(struct memoize_hash *tb, const MemoizeKey *key1,
				  const MemoizeKey *key2)
{
	MemoizeState *mstate = (MemoizeState *) tb->private_data;
	ExprContext *econtext = mstate->ss.ps.ps_ExprContext;
	TupleTableSlot *tslot = mstate->tableslot;
	TupleTableSlot *pslot = mstate->probeslot;

	/* probeslot 应已由 prepare_probe_slot() 准备好 */
	ExecStoreMinimalTuple(key1->params, tslot, false);

	if (mstate->binary_mode)
	{
		MemoryContext oldcontext;
		int			numkeys = mstate->nkeys;
		bool		match = true;

		oldcontext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

		slot_getallattrs(tslot);
		slot_getallattrs(pslot);

		for (int i = 0; i < numkeys; i++)
		{
			CompactAttribute *attr;

			if (tslot->tts_isnull[i] != pslot->tts_isnull[i])
			{
				match = false;
				break;
			}

			/* 两者均为 NULL？它们相等 */
			if (tslot->tts_isnull[i])
				continue;

			/* 对两个 datum 执行二进制比较 */
			attr = TupleDescCompactAttr(tslot->tts_tupleDescriptor, i);
			if (!datum_image_eq(tslot->tts_values[i], pslot->tts_values[i],
								attr->attbyval, attr->attlen))
			{
				match = false;
				break;
			}
		}

		MemoryContextSwitchTo(oldcontext);
		return match;
	}
	else
	{
		econtext->ecxt_innertuple = tslot;
		econtext->ecxt_outertuple = pslot;
		return ExecQual(mstate->cache_eq_expr, econtext);
	}
}

/*
 * 将哈希表初始化为空。MemoizeState 的 hashtable 字段必须指向 NULL。
 */
static void
build_hash_table(MemoizeState *mstate, uint32 size)
{
	Assert(mstate->hashtable == NULL);

	/* 当未给定有效大小时，猜测一个合适的大小。 */
	if (size == 0)
		size = 1024;

	/* memoize_create 会将大小转换为 2 的幂 */
	mstate->hashtable = memoize_create(mstate->tableContext, size, mstate);
}

/*
 * prepare_probe_slot
 * 		用存储在 'key' 中的元组值填充 mstate 的 probeslot。如果 'key'
 * 		为 NULL，则通过求值 mstate 的 param_exprs 来执行填充。
 */
static inline void
prepare_probe_slot(MemoizeState *mstate, MemoizeKey *key)
{
	TupleTableSlot *pslot = mstate->probeslot;
	TupleTableSlot *tslot = mstate->tableslot;
	int			numKeys = mstate->nkeys;

	ExecClearTuple(pslot);

	if (key == NULL)
	{
		ExprContext *econtext = mstate->ss.ps.ps_ExprContext;
		MemoryContext oldcontext;

		oldcontext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

		/* 根据当前参数值设置 probeslot 的值 */
		for (int i = 0; i < numKeys; i++)
			pslot->tts_values[i] = ExecEvalExpr(mstate->param_exprs[i],
												econtext,
												&pslot->tts_isnull[i]);

		MemoryContextSwitchTo(oldcontext);
	}
	else
	{
		/* 处理 key 的 MinimalTuple 并将值存入 probeslot */
		ExecStoreMinimalTuple(key->params, tslot, false);
		slot_getallattrs(tslot);
		memcpy(pslot->tts_values, tslot->tts_values, sizeof(Datum) * numKeys);
		memcpy(pslot->tts_isnull, tslot->tts_isnull, sizeof(bool) * numKeys);
	}

	ExecStoreVirtualTuple(pslot);
}

/*
 * entry_purge_tuples
 * 		从 'entry' 指向的缓存条目中移除所有元组。这会留下一个空的缓存条目。
 * 		同时更新内存统计以反映元组的移除。
 */
static inline void
entry_purge_tuples(MemoizeState *mstate, MemoizeEntry *entry)
{
	MemoizeTuple *tuple = entry->tuplehead;
	uint64		freed_mem = 0;

	while (tuple != NULL)
	{
		MemoizeTuple *next = tuple->next;

		freed_mem += CACHE_TUPLE_BYTES(tuple);

		/* 释放此元组使用的内存 */
		pfree(tuple->mintuple);
		pfree(tuple);

		tuple = next;
	}

	entry->complete = false;
	entry->tuplehead = NULL;

	/* 更新内存统计 */
	mstate->mem_used -= freed_mem;
}

/*
 * remove_cache_entry
 * 		从缓存中移除 'entry' 并释放其使用的内存。
 */
static void
remove_cache_entry(MemoizeState *mstate, MemoizeEntry *entry)
{
	MemoizeKey *key = entry->key;

	dlist_delete(&entry->key->lru_node);

	/* 从此条目中移除所有元组 */
	entry_purge_tuples(mstate, entry);

	/*
	 * 更新内存统计。entry_purge_tuples 应已减去了每个已缓存元组使用的内存。
	 * 这里我们只更新条目本身使用的内存量。
	 */
	mstate->mem_used -= EMPTY_ENTRY_MEMORY_BYTES(entry);

	/* 从缓存中移除该条目 */
	memoize_delete_item(mstate->hashtable, entry);

	pfree(key->params);
	pfree(key);
}

/*
 * cache_purge_all
 * 		从缓存中移除所有项
 */
static void
cache_purge_all(MemoizeState *mstate)
{
	uint64		evictions = 0;

	if (mstate->hashtable != NULL)
		evictions = mstate->hashtable->members;

	/*
	 * 移除所有项最高效的方法很可能是直接重置缓存的内存上下文，然后重建一个
	 * 全新的哈希表。这省去了逐一移除每一项和 pfree 每个已缓存元组的开销
	 */
	MemoryContextReset(mstate->tableContext);

	/* 置为 NULL 以便我们在下次调用时重建表 */
	mstate->hashtable = NULL;

	/* 重置 LRU 链表 */
	dlist_init(&mstate->lru_list);
	mstate->last_tuple = NULL;
	mstate->entry = NULL;

	mstate->mem_used = 0;

	/* XXX 我们是否应该添加新字段来跟踪这些清除操作？ */
	mstate->stats.cache_evictions += evictions; /* 更新统计信息 */
}

/*
 * cache_reduce_memory
 * 		从缓存中驱逐较旧和较不常用的项，以将内存消耗降回到 MemoizeState 的
 * 		mem_limit 以下。
 *
 * 如果 'specialkey' 非 NULL，则在该键所属的条目被从缓存中移除时导致函数
 * 返回 false。
 */
static bool
cache_reduce_memory(MemoizeState *mstate, MemoizeKey *specialkey)
{
	bool		specialkey_intact = true;	/* 目前如此 */
	dlist_mutable_iter iter;
	uint64		evictions = 0;

	/* 更新峰值内存使用量 */
	if (mstate->mem_used > mstate->stats.mem_peak)
		mstate->stats.mem_peak = mstate->mem_used;

	/* 我们预期仅在内存超出预算时才被调用 */
	Assert(mstate->mem_used > mstate->mem_limit);

	/* 从 LRU 链表头部开始执行驱逐过程。 */
	dlist_foreach_modify(iter, &mstate->lru_list)
	{
		MemoizeKey *key = dlist_container(MemoizeKey, lru_node, iter.cur);
		MemoizeEntry *entry;

		/*
		 * 填充哈希探测槽，准备查找此 LRU 条目。
		 */
		prepare_probe_slot(mstate, key);

		/*
		 * 理想情况下，LRU 链表指针应存储在条目本身中，而不是键中。不幸的是，
		 * 我们无法这样做，因为 simplehash.h 代码可能会调整表大小并为条目分配
		 * 新内存，这会导致这些指针指向旧桶。不过，用键来存储它是可以的，因为
		 * 键只由条目中的一个指针引用，每当哈希表调整大小时，该指针自然会跟随
		 * 条目移动。由于此处我们只有指向键的指针，因此必须执行一次哈希表查找，
		 * 以找到该键所属的条目。
		 */
		entry = memoize_lookup(mstate->hashtable, NULL);

		/*
		 * 完整性检查：确保找到了属于该 LRU 链表项的条目。行为不当的哈希函数
		 * 或相等性函数可能会导致找不到条目或找到错误的条目。
		 */
		if (unlikely(entry == NULL || entry->key != key))
			elog(ERROR, "could not find memoization table entry");

		/*
		 * 如果在用新元组填充缓存期间调用我们释放内存，那么最好小心一些，因为
		 * 我们可能会最终释放 'specialkey' 所属的条目。通常调用者会将当前正在
		 * 填充的缓存条目的键作为 'specialkey' 传入，因此我们必须将
		 * 'specialkey_intact' 设为 false，以通知调用者 specialkey 条目已被移除。
		 */
		if (key == specialkey)
			specialkey_intact = false;

		/*
		 * 最后移除该条目。这也会同时从 LRU 链表中将其移除。
		 */
		remove_cache_entry(mstate, entry);

		evictions++;

		/* 如果已释放足够内存则退出 */
		if (mstate->mem_used <= mstate->mem_limit)
			break;
	}

	mstate->stats.cache_evictions += evictions; /* 更新统计信息 */

	return specialkey_intact;
}

/*
 * cache_lookup
 * 		执行查找，查看我们是否已根据扫描的当前参数缓存了元组。如果找到
 * 		现有条目，则将其移至 LRU 链表末尾，将 *found 设为 true 并返回它。
 * 		如果未找到条目，则创建一个新条目并将其添加到 LRU 链表末尾。我们
 * 		还会更新缓存内存统计，并在超出内存预算时移除较旧的条目。如果设法
 * 		释放了足够内存，则返回新条目；否则返回 NULL。
 *
 * 当 *found 为 true 时，调用者可以假定我们绝不会返回 NULL。
 */
static MemoizeEntry *
cache_lookup(MemoizeState *mstate, bool *found)
{
	MemoizeKey *key;
	MemoizeEntry *entry;
	MemoryContext oldcontext;

	/* 用当前扫描参数准备探测槽 */
	prepare_probe_slot(mstate, NULL);

	/*
	 * 将新条目添加到缓存中。无需传入有效键，因为哈希函数使用我们上面填充
	 * 的 mstate 的 probeslot。
	 */
	entry = memoize_insert(mstate->hashtable, NULL, found);

	if (*found)
	{
		/*
		 * 将现有条目移至 LRU 链表尾部，以将其标记为最近使用的项。
		 */
		dlist_move_tail(&mstate->lru_list, &entry->key->lru_node);

		return entry;
	}

	oldcontext = MemoryContextSwitchTo(mstate->tableContext);

	/* 分配新键 */
	entry->key = key = palloc_object(MemoizeKey);
	key->params = ExecCopySlotMinimalTuple(mstate->probeslot);

	/* 更新缓存总内存使用量 */
	mstate->mem_used += EMPTY_ENTRY_MEMORY_BYTES(entry);

	/* 初始化此条目 */
	entry->complete = false;
	entry->tuplehead = NULL;

	/*
	 * 由于这是最近使用的条目，将该条目推至 LRU 链表末尾。
	 */
	dlist_push_tail(&mstate->lru_list, &entry->key->lru_node);

	mstate->last_tuple = NULL;

	MemoryContextSwitchTo(oldcontext);

	/*
	 * 如果已超出内存预算，我们将在缓存中释放一些空间。
	 */
	if (mstate->mem_used > mstate->mem_limit)
	{
		/*
		 * 尝试释放一些内存。在这里失败的可能性极小，因为我们刚添加的条目尚未
		 * 包含任何元组，而我们可以移除任何其他条目以降低内存消耗。
		 */
		if (unlikely(!cache_reduce_memory(mstate, key)))
			return NULL;

		/*
		 * 从缓存中移除条目的过程可能导致 simplehash.h 中的代码将元素重排到
		 * 哈希表中更靠前的桶中。如果发生了这种情况，我们将需要通过执行一次查找
		 * 来重新找到该条目。幸运的是，我们可以通过检查条目是否仍在使用中且键
		 * 指针是否匹配预期键来检测是否发生了这种情况。
		 */
		if (entry->status != memoize_SH_IN_USE || entry->key != key)
		{
			/*
			 * 我们需要重新填充 probeslot，因为上面缓存驱逐期间执行的查找会存入
			 * 其他键。
			 */
			prepare_probe_slot(mstate, key);

			/* 重新查找新添加的条目 */
			entry = memoize_lookup(mstate->hashtable, NULL);
			Assert(entry != NULL);
		}
	}

	return entry;
}

/*
 * cache_store_tuple
 * 		将存储在 'slot' 中的元组添加到 mstate 的当前缓存条目中。该缓存
 * 		条目必须已通过 cache_lookup() 创建。mstate 的 last_tuple 字段必须
 * 		指向 mstate->entry 元组链表的尾部。
 */
static bool
cache_store_tuple(MemoizeState *mstate, TupleTableSlot *slot)
{
	MemoizeTuple *tuple;
	MemoizeEntry *entry = mstate->entry;
	MemoryContext oldcontext;

	Assert(slot != NULL);
	Assert(entry != NULL);

	oldcontext = MemoryContextSwitchTo(mstate->tableContext);

	tuple = palloc_object(MemoizeTuple);
	tuple->mintuple = ExecCopySlotMinimalTuple(slot);
	tuple->next = NULL;

	/* 计入我们刚消耗的内存 */
	mstate->mem_used += CACHE_TUPLE_BYTES(tuple);

	if (entry->tuplehead == NULL)
	{
		/*
		 * 这是此条目的第一个元组，因此直接让链表头指向它。
		 */
		entry->tuplehead = tuple;
	}
	else
	{
		/* 将此元组推至链表尾部 */
		mstate->last_tuple->next = tuple;
	}

	mstate->last_tuple = tuple;
	MemoryContextSwitchTo(oldcontext);

	/*
	 * 如果已超出内存预算，则在缓存中释放一些空间。
	 */
	if (mstate->mem_used > mstate->mem_limit)
	{
		MemoizeKey *key = entry->key;

		if (!cache_reduce_memory(mstate, key))
			return false;

		/*
		 * 从缓存中移除条目的过程可能导致 simplehash.h 中的代码将元素重排到
		 * 哈希表中更靠前的桶中。如果发生了这种情况，我们将需要通过执行一次查找
		 * 来重新找到该条目。幸运的是，我们可以通过检查条目是否仍在使用中且键
		 * 指针是否匹配预期键来检测是否发生了这种情况。
		 */
		if (entry->status != memoize_SH_IN_USE || entry->key != key)
		{
			/*
			 * 我们需要重新填充 probeslot，因为上面缓存驱逐期间执行的查找会存入
			 * 其他键。
			 */
			prepare_probe_slot(mstate, key);

			/* 重新查找该条目 */
			mstate->entry = entry = memoize_lookup(mstate->hashtable, NULL);
			Assert(entry != NULL);
		}
	}

	return true;
}

static TupleTableSlot *
ExecMemoize(PlanState *pstate)
{
	MemoizeState *node = castNode(MemoizeState, pstate);
	ExprContext *econtext = node->ss.ps.ps_ExprContext;
	PlanState  *outerNode;
	TupleTableSlot *slot;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 重置每元组内存上下文，以释放在上一个元组周期中分配的所有表达式求值
	 * 存储空间。
	 */
	ResetExprContext(econtext);

	switch (node->mstatus)
	{
		case MEMO_CACHE_LOOKUP:
			{
				MemoizeEntry *entry;
				TupleTableSlot *outerslot;
				bool		found;

				Assert(node->entry == NULL);

				/* 首次调用？我们需要一个哈希表。 */
				if (unlikely(node->hashtable == NULL))
					build_hash_table(node, ((Memoize *) pstate->plan)->est_entries);

				/*
				 * 我们只在扫描的第一次调用时处于此状态。这里我们检查以前是否见过当前
				 * 参数，以及是否已为这些参数缓存了外层计划将返回的完整记录集合。
				 *
				 * 当找到有效的缓存条目时，我们将返回其中的第一个元组。如果未找到，我们
				 * 将创建一个缓存条目，然后尝试从外层扫描获取一个元组。如果在那里找到
				 * 一个元组，我们将尝试缓存它。
				 */

				/* 查看当前参数是否有任何已缓存内容 */
				entry = cache_lookup(node, &found);

				if (found && entry->complete)
				{
					node->stats.cache_hits += 1;	/* 更新统计信息 */

					/*
					 * 设置 last_tuple 和 entry，以便 MEMO_CACHE_FETCH_NEXT_TUPLE 状态能轻松
					 * 找到这些参数的下一个元组。
					 */
					node->last_tuple = entry->tuplehead;
					node->entry = entry;

					/* 获取第一个已缓存元组（如果有） */
					if (entry->tuplehead)
					{
						node->mstatus = MEMO_CACHE_FETCH_NEXT_TUPLE;

						slot = node->ss.ps.ps_ResultTupleSlot;
						ExecStoreMinimalTuple(entry->tuplehead->mintuple,
											  slot, false);

						return slot;
					}

					/* 该缓存条目没有任何元组。 */
					node->mstatus = MEMO_END_OF_SCAN;
					return NULL;
				}

				/* 处理缓存未命中 */
				node->stats.cache_misses += 1;	/* 更新统计信息 */

				if (found)
				{
					/*
					 * 找到了一个缓存条目，但该条目的扫描并未运行完成。我们将直接移除所有
					 * 元组并重新开始。从上次停下的地方继续或许很诱人，但无法保证外层节点
					 * 会按与上次相同的顺序产生元组。
					 */
					entry_purge_tuples(node, entry);
				}

				/* 扫描外层节点以获取要缓存的元组 */
				outerNode = outerPlanState(node);
				outerslot = ExecProcNode(outerNode);
				if (TupIsNull(outerslot))
				{
					/*
					 * cache_lookup 可能因无法释放足够的缓存空间而返回 NULL，因此请确保这里
					 * 不要做任何假定它成功的操作。无需在此进入旁路模式，因为我们将把
					 * mstatus 设为扫描结束。
					 */
					if (likely(entry))
						entry->complete = true;

					node->mstatus = MEMO_END_OF_SCAN;
					return NULL;
				}

				node->entry = entry;

				/*
				 * 如果创建条目失败或将元组存入条目失败，则进入旁路模式。
				 */
				if (unlikely(entry == NULL ||
							 !cache_store_tuple(node, outerslot)))
				{
					node->stats.cache_overflows += 1;	/* 更新统计信息 */

					node->mstatus = MEMO_CACHE_BYPASS_MODE;

					/*
					 * 无需清除 last_tuple，因为我们将一直保持在旁路模式直到扫描结束。
					 */
				}
				else
				{
					/*
					 * 如果此扫描预期只返回单行，我们就可以标记不再预期更多行。这使得即便
					 * 扫描尚未执行完毕，缓存查找也能正常工作。
					 */
					entry->complete = node->singlerow;
					node->mstatus = MEMO_FILLING_CACHE;
				}

				slot = node->ss.ps.ps_ResultTupleSlot;
				ExecCopySlot(slot, outerslot);
				return slot;
			}

		case MEMO_CACHE_FETCH_NEXT_TUPLE:
			{
				/* 如果未设置这些字段，我们不应处于此状态 */
				Assert(node->entry != NULL);
				Assert(node->last_tuple != NULL);

				/* 跳到下一个要输出的元组 */
				node->last_tuple = node->last_tuple->next;

				/* 缓存中没有更多元组 */
				if (node->last_tuple == NULL)
				{
					node->mstatus = MEMO_END_OF_SCAN;
					return NULL;
				}

				slot = node->ss.ps.ps_ResultTupleSlot;
				ExecStoreMinimalTuple(node->last_tuple->mintuple, slot,
									  false);

				return slot;
			}

		case MEMO_FILLING_CACHE:
			{
				TupleTableSlot *outerslot;
				MemoizeEntry *entry = node->entry;

				/* entry 应已由 MEMO_CACHE_LOOKUP 设置 */
				Assert(entry != NULL);

				/*
				 * 处于 MEMO_FILLING_CACHE 状态时，我们刚发生一次缓存未命中，并正在用
				 * 当前扫描元组填充缓存。
				 */
				outerNode = outerPlanState(node);
				outerslot = ExecProcNode(outerNode);
				if (TupIsNull(outerslot))
				{
					/* 没有更多元组。将其标记为完成 */
					entry->complete = true;
					node->mstatus = MEMO_END_OF_SCAN;
					return NULL;
				}

				/*
				 * 验证规划器是否正确设置了 singlerow 标志。它仅应在每个缓存条目最多
				 * 返回 1 行时才设置该标志。
				 */
				if (unlikely(entry->complete))
					elog(ERROR, "cache entry already complete");

				/* 将元组记录到当前缓存条目中 */
				if (unlikely(!cache_store_tuple(node, outerslot)))
				{
					/* 无法存储？处理溢出 */
					node->stats.cache_overflows += 1;	/* 更新统计信息 */

					node->mstatus = MEMO_CACHE_BYPASS_MODE;

					/*
					 * 无需清除 entry 或 last_tuple，因为我们将一直保持在旁路模式直到扫描
					 * 结束。
					 */
				}

				slot = node->ss.ps.ps_ResultTupleSlot;
				ExecCopySlot(slot, outerslot);
				return slot;
			}

		case MEMO_CACHE_BYPASS_MODE:
			{
				TupleTableSlot *outerslot;

				/*
				 * 处于旁路模式时，我们只是继续读取元组而不缓存。需要等到下一次重新扫描
				 * 才能退出此模式。
				 */
				outerNode = outerPlanState(node);
				outerslot = ExecProcNode(outerNode);
				if (TupIsNull(outerslot))
				{
					node->mstatus = MEMO_END_OF_SCAN;
					return NULL;
				}

				slot = node->ss.ps.ps_ResultTupleSlot;
				ExecCopySlot(slot, outerslot);
				return slot;
			}

		case MEMO_END_OF_SCAN:

			/*
			 * 对于本次扫描我们已经返回了 NULL，以防有代码误再次调用我们。
			 */
			return NULL;

		default:
			elog(ERROR, "unrecognized memoize state: %d",
				 (int) node->mstatus);
			return NULL;
	}							/* switch */
}

MemoizeState *
ExecInitMemoize(Memoize *node, EState *estate, int eflags)
{
	MemoizeState *mstate = makeNode(MemoizeState);
	Plan	   *outerNode;
	int			i;
	int			nkeys;
	Oid		   *eqfuncoids;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	mstate->ss.ps.plan = (Plan *) node;
	mstate->ss.ps.state = estate;
	mstate->ss.ps.ExecProcNode = ExecMemoize;

	/*
	 * 其他初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &mstate->ss.ps);

	outerNode = outerPlan(node);
	outerPlanState(mstate) = ExecInitNode(outerNode, estate, eflags);

	/*
	 * 初始化返回槽和类型。无需初始化投影信息，因为此节点不执行投影。
	 */
	ExecInitResultTupleSlotTL(&mstate->ss.ps, &TTSOpsMinimalTuple);
	mstate->ss.ps.ps_ProjInfo = NULL;

	/*
	 * 初始化扫描槽和类型。
	 */
	ExecCreateScanSlotFromOuterPlan(estate, &mstate->ss, &TTSOpsMinimalTuple);

	/*
	 * 将状态机设置为查找缓存。在缓存某些内容之前我们不会找到任何东西，但这
	 * 省去了创建第一个条目的特殊情况。
	 */
	mstate->mstatus = MEMO_CACHE_LOOKUP;

	mstate->nkeys = nkeys = node->numKeys;
	mstate->hashkeydesc = ExecTypeFromExprList(node->param_exprs);
	mstate->tableslot = MakeSingleTupleTableSlot(mstate->hashkeydesc,
												 &TTSOpsMinimalTuple);
	mstate->probeslot = MakeSingleTupleTableSlot(mstate->hashkeydesc,
												 &TTSOpsVirtual);

	mstate->param_exprs = (ExprState **) palloc(nkeys * sizeof(ExprState *));
	mstate->collations = node->collations;	/* 直接指向计划数据 */
	mstate->hashfunctions = (FmgrInfo *) palloc(nkeys * sizeof(FmgrInfo));

	eqfuncoids = palloc(nkeys * sizeof(Oid));

	for (i = 0; i < nkeys; i++)
	{
		Oid			hashop = node->hashOperators[i];
		Oid			left_hashfn;
		Oid			right_hashfn;
		Expr	   *param_expr = (Expr *) list_nth(node->param_exprs, i);

		if (!get_op_hash_functions(hashop, &left_hashfn, &right_hashfn))
			elog(ERROR, "could not find hash function for hash operator %u",
				 hashop);

		fmgr_info(left_hashfn, &mstate->hashfunctions[i]);

		mstate->param_exprs[i] = ExecInitExpr(param_expr, (PlanState *) mstate);
		eqfuncoids[i] = get_opcode(hashop);
	}

	mstate->cache_eq_expr = ExecBuildParamSetEqual(mstate->hashkeydesc,
												   &TTSOpsMinimalTuple,
												   &TTSOpsVirtual,
												   eqfuncoids,
												   node->collations,
												   node->param_exprs,
												   (PlanState *) mstate);

	pfree(eqfuncoids);
	mstate->mem_used = 0;

	/* 将缓存消耗的总内存限制为此值 */
	mstate->mem_limit = get_hash_memory_limit();

	/* 专用于缓存的内存上下文 */
	mstate->tableContext = AllocSetContextCreate(CurrentMemoryContext,
												 "MemoizeHashTable",
												 ALLOCSET_DEFAULT_SIZES);

	dlist_init(&mstate->lru_list);
	mstate->last_tuple = NULL;
	mstate->entry = NULL;

	/*
	 * 标记我们是否可以在获取第一条记录后就假定缓存条目已完成。某些调用者在
	 * 获取第一个匹配项后可能不会再次调用我们。例如，执行唯一连接的连接算子
	 * 在获取第一个匹配的内层元组后即可跳到下一个外层元组。在这种情况下，
	 * 缓存条目在获取第一个元组后就完成了。这使我们能够将其标记为已完成。
	 */
	mstate->singlerow = node->singlerow;
	mstate->keyparamids = node->keyparamids;

	/*
	 * 记录缓存键是应该逐位比较，还是使用类型的哈希相等操作符进行逻辑比较
	 */
	mstate->binary_mode = node->binary_mode;

	/* 将统计计数器清零 */
	memset(&mstate->stats, 0, sizeof(MemoizeInstrumentation));

	/*
	 * 由于可能需要大额分配，我们将哈希表的构建推迟到执行器运行时。
	 */
	mstate->hashtable = NULL;

	return mstate;
}

void
ExecEndMemoize(MemoizeState *node)
{
#ifdef USE_ASSERT_CHECKING
	/* 在启用断言的构建中验证内存统计代码是否正确。 */
	if (node->hashtable != NULL)
	{
		int			count;
		uint64		mem = 0;
		memoize_iterator i;
		MemoizeEntry *entry;

		memoize_start_iterate(node->hashtable, &i);

		count = 0;
		while ((entry = memoize_iterate(node->hashtable, &i)) != NULL)
		{
			MemoizeTuple *tuple = entry->tuplehead;

			mem += EMPTY_ENTRY_MEMORY_BYTES(entry);
			while (tuple != NULL)
			{
				mem += CACHE_TUPLE_BYTES(tuple);
				tuple = tuple->next;
			}
			count++;
		}

		Assert(count == node->hashtable->members);
		Assert(mem == node->mem_used);
	}
#endif

	/*
	 * 结束并行工作进程时，将该工作进程收集的统计信息拷贝回共享内存，以便
	 * 主进程提取并在 EXPLAIN ANALYZE 中报告。
	 */
	if (node->shared_info != NULL && IsParallelWorker())
	{
		MemoizeInstrumentation *si;

		/* 使 mem_peak 可供 EXPLAIN 使用 */
		if (node->stats.mem_peak == 0)
			node->stats.mem_peak = node->mem_used;

		Assert(ParallelWorkerNumber < node->shared_info->num_workers);
		si = &node->shared_info->sinstrument[ParallelWorkerNumber];
		memcpy(si, &node->stats, sizeof(MemoizeInstrumentation));
	}

	/* 移除缓存上下文 */
	MemoryContextDelete(node->tableContext);

	/*
	 * 关闭子计划
	 */
	ExecEndNode(outerPlanState(node));
}

void
ExecReScanMemoize(MemoizeState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	/* 标记我们必须为新的一组参数查找缓存 */
	node->mstatus = MEMO_CACHE_LOOKUP;

	/* 将上次扫描使用的指针置为 NULL */
	node->entry = NULL;
	node->last_tuple = NULL;

	/*
	 * 如果子节点的 chgParam 非 NULL，那么该计划将在首次 ExecProcNode 时被
	 * 重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);

	/*
	 * 如果发生变更的参数不属于缓存键的一部分，则清除整个缓存。
	 */
	if (bms_nonempty_difference(outerPlan->chgParam, node->keyparamids))
		cache_purge_all(node);
}

/*
 * ExecEstimateCacheEntryOverheadBytes
 * 		供查询规划器使用，以帮助其估算在缓存中存储单个条目所需的内存量。
 */
double
ExecEstimateCacheEntryOverheadBytes(double ntuples)
{
	return sizeof(MemoizeEntry) + sizeof(MemoizeKey) + sizeof(MemoizeTuple) *
		ntuples;
}

/* ----------------------------------------------------------------
 * 						并行查询支持
 * ----------------------------------------------------------------
 */

 /* ----------------------------------------------------------------
  * 		ExecMemoizeEstimate
  *
  * 		估算传播 memoize 统计信息所需的空间。
  * ----------------------------------------------------------------
  */
void
ExecMemoizeEstimate(MemoizeState *node, ParallelContext *pcxt)
{
	Size		size;

	/* 如果没有插桩或没有工作进程，则不需要此项 */
	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = mul_size(pcxt->nworkers, sizeof(MemoizeInstrumentation));
	size = add_size(size, offsetof(SharedMemoizeInfo, sinstrument));
	shm_toc_estimate_chunk(&pcxt->estimator, size);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/* ----------------------------------------------------------------
 * 		ExecMemoizeInitializeDSM
 *
 * 		为 memoize 统计信息初始化 DSM 空间。
 * ----------------------------------------------------------------
 */
void
ExecMemoizeInitializeDSM(MemoizeState *node, ParallelContext *pcxt)
{
	Size		size;

	/* 如果没有插桩或没有工作进程，则不需要此项 */
	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = offsetof(SharedMemoizeInfo, sinstrument)
		+ pcxt->nworkers * sizeof(MemoizeInstrumentation);
	node->shared_info = shm_toc_allocate(pcxt->toc, size);
	/* 确保所有未填充的槽都包含零值 */
	memset(node->shared_info, 0, size);
	node->shared_info->num_workers = pcxt->nworkers;
	shm_toc_insert(pcxt->toc, node->ss.ps.plan->plan_node_id,
				   node->shared_info);
}

/* ----------------------------------------------------------------
 * 		ExecMemoizeInitializeWorker
 *
 * 		将工作进程附着到 memoize 统计信息的 DSM 空间。
 * ----------------------------------------------------------------
 */
void
ExecMemoizeInitializeWorker(MemoizeState *node, ParallelWorkerContext *pwcxt)
{
	node->shared_info =
		shm_toc_lookup(pwcxt->toc, node->ss.ps.plan->plan_node_id, true);
}

/* ----------------------------------------------------------------
 * 		ExecMemoizeRetrieveInstrumentation
 *
 * 		将 memoize 统计信息从 DSM 传输到私有内存。
 * ----------------------------------------------------------------
 */
void
ExecMemoizeRetrieveInstrumentation(MemoizeState *node)
{
	Size		size;
	SharedMemoizeInfo *si;

	if (node->shared_info == NULL)
		return;

	size = offsetof(SharedMemoizeInfo, sinstrument)
		+ node->shared_info->num_workers * sizeof(MemoizeInstrumentation);
	si = palloc(size);
	memcpy(si, node->shared_info, size);
	node->shared_info = si;
}
