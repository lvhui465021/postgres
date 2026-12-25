/*-------------------------------------------------------------------------
 *
 * nodeIndexscan.c
 * 	  支持对关系进行索引扫描的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeIndexscan.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecIndexScan			使用索引扫描关系
 * 		IndexNext				使用索引检索下一个元组
 * 		IndexNextWithReorder	相同，但同时重新检查 ORDER BY 表达式
 * 		ExecInitIndexScan		创建并初始化状态信息。
 * 		ExecReScanIndexScan		重新扫描被索引的关系。
 * 		ExecEndIndexScan		释放所有存储。
 * 		ExecIndexMarkPos		标记扫描位置。
 * 		ExecIndexRestrPos		恢复扫描位置。
 * 		ExecIndexScanEstimate	估算并行索引扫描所需的 DSM 空间
 * 		ExecIndexScanInitializeDSM 为并行索引扫描初始化 DSM
 * 		ExecIndexScanReInitializeDSM 为新一轮扫描重新初始化 DSM
 * 		ExecIndexScanInitializeWorker 在并行工作进程中附着到 DSM 信息
 */
#include "postgres.h"

#include "access/nbtree.h"
#include "access/relscan.h"
#include "access/tableam.h"
#include "catalog/pg_am.h"
#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeIndexscan.h"
#include "lib/pairingheap.h"
#include "miscadmin.h"
#include "nodes/nodeFuncs.h"
#include "utils/array.h"
#include "utils/datum.h"
#include "utils/lsyscache.h"
#include "utils/rel.h"
#include "utils/sortsupport.h"

/*
 * 当使用排序操作符时，从索引获取且需要重新排序的元组会作为 ReorderTuples 入队到一个配对堆（pairing heap）中。
 */
typedef struct
{
	pairingheap_node ph_node;
	HeapTuple	htup;
	Datum	   *orderbyvals;
	bool	   *orderbynulls;
} ReorderTuple;

static TupleTableSlot *IndexNext(IndexScanState *node);
static TupleTableSlot *IndexNextWithReorder(IndexScanState *node);
static void EvalOrderByExpressions(IndexScanState *node, ExprContext *econtext);
static bool IndexRecheck(IndexScanState *node, TupleTableSlot *slot);
static int	cmp_orderbyvals(const Datum *adist, const bool *anulls,
							const Datum *bdist, const bool *bnulls,
							IndexScanState *node);
static int	reorderqueue_cmp(const pairingheap_node *a,
							 const pairingheap_node *b, void *arg);
static void reorderqueue_push(IndexScanState *node, TupleTableSlot *slot,
							  const Datum *orderbyvals, const bool *orderbynulls);
static HeapTuple reorderqueue_pop(IndexScanState *node);


/* ----------------------------------------------------------------
 * 		IndexNext
 *
 * 		使用 IndexScanState 信息中指定的索引，从 IndexScan 节点的 currentRelation 检索一个元组。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
IndexNext(IndexScanState *node)
{
	EState	   *estate;
	ExprContext *econtext;
	ScanDirection direction;
	IndexScanDesc scandesc;
	TupleTableSlot *slot;

	/*
	 * 从索引扫描节点提取必要信息
	 */
	estate = node->ss.ps.state;

	/*
	 * 根据计划的扫描方向和当前执行方向确定扫描索引的方向。
	 */
	direction = ScanDirectionCombine(estate->es_direction,
									 ((IndexScan *) node->ss.ps.plan)->indexorderdir);
	scandesc = node->iss_ScanDesc;
	econtext = node->ss.ps.ps_ExprContext;
	slot = node->ss.ss_ScanTupleSlot;

	if (scandesc == NULL)
	{
		/*
		 * 如果索引扫描不是并行的，或者我们正在串行执行一个规划为并行的索引扫描，则会执行到这里。
		 */
		scandesc = index_beginscan(node->ss.ss_currentRelation,
								   node->iss_RelationDesc,
								   estate->es_snapshot,
								   node->iss_Instrument,
								   node->iss_NumScanKeys,
								   node->iss_NumOrderByKeys,
								   ScanRelIsReadOnly(&node->ss) ?
								   SO_HINT_REL_READ_ONLY : SO_NONE);

		node->iss_ScanDesc = scandesc;

		/*
		 * 如果没有需要计算的运行期键或它们已准备就绪，就直接将扫描键传递给索引访问方法（AM）。
		 */
		if (node->iss_NumRuntimeKeys == 0 || node->iss_RuntimeKeysReady)
			index_rescan(scandesc,
						 node->iss_ScanKeys, node->iss_NumScanKeys,
						 node->iss_OrderByKeys, node->iss_NumOrderByKeys);
	}

	/*
	 * 好了，既然已有所需条件，获取下一个元组。
	 */
	while (index_getnext_slot(scandesc, direction, slot))
	{
		CHECK_FOR_INTERRUPTS();

		/*
		 * 如果索引是有损的，我们必须使用获取到的元组重新检查索引过滤条件。
		 */
		if (scandesc->xs_recheck)
		{
			econtext->ecxt_scantuple = slot;
			if (!ExecQualAndReset(node->indexqualorig, econtext))
			{
				/* 重新检查失败，因此丢弃并循环获取下一个 */
				InstrCountFiltered2(node, 1);
				continue;
			}
		}

		return slot;
	}

	/*
	 * 如果执行到这里，说明索引扫描失败，即已到达扫描末尾。
	 */
	node->iss_ReachedEnd = true;
	return ExecClearTuple(slot);
}

/* ----------------------------------------------------------------
 * 		IndexNextWithReorder
 *
 * 		与 IndexNext 类似，但此版本还可以重新检查 ORDER BY 表达式，并在必要时对元组重新排序。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
IndexNextWithReorder(IndexScanState *node)
{
	EState	   *estate;
	ExprContext *econtext;
	IndexScanDesc scandesc;
	TupleTableSlot *slot;
	ReorderTuple *topmost = NULL;
	bool		was_exact;
	Datum	   *lastfetched_vals;
	bool	   *lastfetched_nulls;
	int			cmp;

	estate = node->ss.ps.state;

	/*
	 * 重新排序时仅支持正向扫描。注意：这里可以直接使用 Assert，因为如果 ExecSupportsBackwardScan() 表明无法工作，系统就不会尝试反向运行该计划。目前这能得到保证，因为没有任何索引 AM 同时支持 amcanorderbyop 和 amcanbackward；如果以后有 AM 支持，ExecSupportsBackwardScan() 将需要显式考虑 indexorderbys。
	 */
	Assert(!ScanDirectionIsBackward(((IndexScan *) node->ss.ps.plan)->indexorderdir));
	Assert(ScanDirectionIsForward(estate->es_direction));

	scandesc = node->iss_ScanDesc;
	econtext = node->ss.ps.ps_ExprContext;
	slot = node->ss.ss_ScanTupleSlot;

	if (scandesc == NULL)
	{
		/*
		 * 如果索引扫描不是并行的，或者我们正在串行执行一个规划为并行的索引扫描，则会执行到这里。
		 */
		scandesc = index_beginscan(node->ss.ss_currentRelation,
								   node->iss_RelationDesc,
								   estate->es_snapshot,
								   node->iss_Instrument,
								   node->iss_NumScanKeys,
								   node->iss_NumOrderByKeys,
								   ScanRelIsReadOnly(&node->ss) ?
								   SO_HINT_REL_READ_ONLY : SO_NONE);

		node->iss_ScanDesc = scandesc;

		/*
		 * 如果没有需要计算的运行期键或它们已准备就绪，就直接将扫描键传递给索引访问方法（AM）。
		 */
		if (node->iss_NumRuntimeKeys == 0 || node->iss_RuntimeKeysReady)
			index_rescan(scandesc,
						 node->iss_ScanKeys, node->iss_NumScanKeys,
						 node->iss_OrderByKeys, node->iss_NumOrderByKeys);
	}

	for (;;)
	{
		CHECK_FOR_INTERRUPTS();

		/*
		 * 先检查重排队列。如果队首元组的 ORDER BY 值小于（或等于）索引上次返回的值，现在就可以返回它。
		 */
		if (!pairingheap_is_empty(node->iss_ReorderQueue))
		{
			topmost = (ReorderTuple *) pairingheap_first(node->iss_ReorderQueue);

			if (node->iss_ReachedEnd ||
				cmp_orderbyvals(topmost->orderbyvals,
								topmost->orderbynulls,
								scandesc->xs_orderbyvals,
								scandesc->xs_orderbynulls,
								node) <= 0)
			{
				HeapTuple	tuple;

				tuple = reorderqueue_pop(node);

				/* 传入 'true'，因为队列中的元组是经 palloc 分配的副本 */
				ExecForceStoreHeapTuple(tuple, slot, true);
				return slot;
			}
		}
		else if (node->iss_ReachedEnd)
		{
			/* 队列为空，且索引已无更多元组。我们完成了。 */
			return ExecClearTuple(slot);
		}

		/*
		 * 从索引获取下一个元组。
		 */
next_indextuple:
		if (!index_getnext_slot(scandesc, ForwardScanDirection, slot))
		{
			/*
			 * 索引已无更多元组。但在结束前，我们仍需排空队列中剩余的所有元组。
			 */
			node->iss_ReachedEnd = true;
			continue;
		}

		/*
		 * 如果索引是有损的，我们必须使用获取到的元组重新检查索引过滤条件和 ORDER BY 表达式。
		 */
		if (scandesc->xs_recheck)
		{
			econtext->ecxt_scantuple = slot;
			if (!ExecQualAndReset(node->indexqualorig, econtext))
			{
				/* 重新检查失败，因此丢弃并循环获取下一个 */
				InstrCountFiltered2(node, 1);
				/* 允许此循环被取消 */
				CHECK_FOR_INTERRUPTS();
				goto next_indextuple;
			}
		}

		if (scandesc->xs_recheckorderby)
		{
			econtext->ecxt_scantuple = slot;
			ResetExprContext(econtext);
			EvalOrderByExpressions(node, econtext);

			/*
			 * 索引返回的 ORDER BY 值是否准确？recheck 标志意味着索引可能返回不准确的值，但话说回来，对某个特定元组返回的值也可能完全准确。将索引返回的值与重新计算的值进行比较。（如果索引返回的值恰好完全正确，我们通常可以避免把元组压入队列再立刻弹出来。）
			 */
			cmp = cmp_orderbyvals(node->iss_OrderByValues,
								  node->iss_OrderByNulls,
								  scandesc->xs_orderbyvals,
								  scandesc->xs_orderbynulls,
								  node);
			if (cmp < 0)
				elog(ERROR, "index returned tuples in wrong order");
			else if (cmp == 0)
				was_exact = true;
			else
				was_exact = false;
			lastfetched_vals = node->iss_OrderByValues;
			lastfetched_nulls = node->iss_OrderByNulls;
		}
		else
		{
			was_exact = true;
			lastfetched_vals = scandesc->xs_orderbyvals;
			lastfetched_nulls = scandesc->xs_orderbynulls;
		}

		/*
		 * 我们可以立即返回这个元组，还是需要将其压入重排队列？如果索引返回的 ORDER BY 表达式值不准确，我们还不能返回它，因为索引中的下一个元组可能需要排在它前面。此外，如果队列中已经存在更小的元组，我们也不能返回它。
		 */
		if (!was_exact || (topmost && cmp_orderbyvals(lastfetched_vals,
													  lastfetched_nulls,
													  topmost->orderbyvals,
													  topmost->orderbynulls,
													  node) > 0))
		{
			/* 将此元组放入队列 */
			reorderqueue_push(node, slot, lastfetched_vals, lastfetched_nulls);
			continue;
		}
		else
		{
			/* 可以立即返回此元组。 */
			return slot;
		}
	}

	/*
	 * 如果执行到这里，说明索引扫描失败，即已到达扫描末尾。
	 */
	return ExecClearTuple(slot);
}

/*
 * 基于堆元组计算 ORDER BY 子句中的表达式。
 */
static void
EvalOrderByExpressions(IndexScanState *node, ExprContext *econtext)
{
	int			i;
	ListCell   *l;
	MemoryContext oldContext;

	oldContext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	i = 0;
	foreach(l, node->indexorderbyorig)
	{
		ExprState  *orderby = (ExprState *) lfirst(l);

		node->iss_OrderByValues[i] = ExecEvalExpr(orderby,
												  econtext,
												  &node->iss_OrderByNulls[i]);
		i++;
	}

	MemoryContextSwitchTo(oldContext);
}

/*
 * IndexRecheck -- 在 EvalPlanQual 中重新检查元组的访问方法例程
 */
static bool
IndexRecheck(IndexScanState *node, TupleTableSlot *slot)
{
	ExprContext *econtext;

	/*
	 * 从索引扫描节点提取必要信息
	 */
	econtext = node->ss.ps.ps_ExprContext;

	/* 元组是否满足 indexqual 条件？ */
	econtext->ecxt_scantuple = slot;
	return ExecQualAndReset(node->indexqualorig, econtext);
}


/*
 * 比较 ORDER BY 表达式的值。
 */
static int
cmp_orderbyvals(const Datum *adist, const bool *anulls,
				const Datum *bdist, const bool *bnulls,
				IndexScanState *node)
{
	int			i;
	int			result;

	for (i = 0; i < node->iss_NumOrderByKeys; i++)
	{
		SortSupport ssup = &node->iss_SortSupport[i];

		/*
		 * 处理空值。我们只需支持 NULLS LAST 排序，因为否则 match_pathkeys_to_index() 不会考虑 indexorderby 实现。
		 */
		if (anulls[i] && !bnulls[i])
			return 1;
		else if (!anulls[i] && bnulls[i])
			return -1;
		else if (anulls[i] && bnulls[i])
			return 0;

		result = ssup->comparator(adist[i], bdist[i], ssup);
		if (result != 0)
			return result;
	}

	return 0;
}

/*
 * 配对堆提供的是获取堆顶（最大）元素，而 KNN 需要升序排序。这就是我们反转排序顺序的原因。
 */
static int
reorderqueue_cmp(const pairingheap_node *a, const pairingheap_node *b,
				 void *arg)
{
	const ReorderTuple *rta = (const ReorderTuple *) a;
	const ReorderTuple *rtb = (const ReorderTuple *) b;
	IndexScanState *node = (IndexScanState *) arg;

	/* 交换参数顺序以反转排序顺序 */
	return cmp_orderbyvals(rtb->orderbyvals, rtb->orderbynulls,
						   rta->orderbyvals, rta->orderbynulls,
						   node);
}

/*
 * 将元组压入重排队列的辅助函数。
 */
static void
reorderqueue_push(IndexScanState *node, TupleTableSlot *slot,
				  const Datum *orderbyvals, const bool *orderbynulls)
{
	IndexScanDesc scandesc = node->iss_ScanDesc;
	EState	   *estate = node->ss.ps.state;
	MemoryContext oldContext = MemoryContextSwitchTo(estate->es_query_cxt);
	ReorderTuple *rt;
	int			i;

	rt = palloc_object(ReorderTuple);
	rt->htup = ExecCopySlotHeapTuple(slot);
	rt->orderbyvals = palloc_array(Datum, scandesc->numberOfOrderBys);
	rt->orderbynulls = palloc_array(bool, scandesc->numberOfOrderBys);
	for (i = 0; i < node->iss_NumOrderByKeys; i++)
	{
		if (!orderbynulls[i])
			rt->orderbyvals[i] = datumCopy(orderbyvals[i],
										   node->iss_OrderByTypByVals[i],
										   node->iss_OrderByTypLens[i]);
		else
			rt->orderbyvals[i] = (Datum) 0;
		rt->orderbynulls[i] = orderbynulls[i];
	}
	pairingheap_add(node->iss_ReorderQueue, &rt->ph_node);

	MemoryContextSwitchTo(oldContext);
}

/*
 * 从重排队列弹出下一个元组的辅助函数。
 */
static HeapTuple
reorderqueue_pop(IndexScanState *node)
{
	HeapTuple	result;
	ReorderTuple *topmost;
	int			i;

	topmost = (ReorderTuple *) pairingheap_remove_first(node->iss_ReorderQueue);

	result = topmost->htup;
	for (i = 0; i < node->iss_NumOrderByKeys; i++)
	{
		if (!node->iss_OrderByTypByVals[i] && !topmost->orderbynulls[i])
			pfree(DatumGetPointer(topmost->orderbyvals[i]));
	}
	pfree(topmost->orderbyvals);
	pfree(topmost->orderbynulls);
	pfree(topmost);

	return result;
}


/* ----------------------------------------------------------------
 * 		ExecIndexScan(node)
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecIndexScan(PlanState *pstate)
{
	IndexScanState *node = castNode(IndexScanState, pstate);

	/*
	 * 如果有运行期键且尚未设置，则现在设置。
	 */
	if (node->iss_NumRuntimeKeys != 0 && !node->iss_RuntimeKeysReady)
		ExecReScan((PlanState *) node);

	if (node->iss_NumOrderByKeys > 0)
		return ExecScan(&node->ss,
						(ExecScanAccessMtd) IndexNextWithReorder,
						(ExecScanRecheckMtd) IndexRecheck);
	else
		return ExecScan(&node->ss,
						(ExecScanAccessMtd) IndexNext,
						(ExecScanRecheckMtd) IndexRecheck);
}

/* ----------------------------------------------------------------
 * 		ExecReScanIndexScan(node)
 *
 * 		重新计算任何其值依赖于运行期信息的扫描键的值，然后重新扫描被索引的关系。
 *
 * 		更新扫描键过去在 ExecUpdateIndexScanKeys 中单独完成。将其集成到 ReScan 中使索引扫描与关系/通用流扫描更加统一。
 * ----------------------------------------------------------------
 */
void
ExecReScanIndexScan(IndexScanState *node)
{
	/*
	 * 如果正在执行运行期键计算（即任何索引键值不是简单的 Const），则计算新的键值。但首先重置上下文，以免在扫描每个外层元组时泄漏内存。注意：这假定我们在每次调用时都会重新计算*所有*运行期键。
	 */
	if (node->iss_NumRuntimeKeys != 0)
	{
		ExprContext *econtext = node->iss_RuntimeContext;

		ResetExprContext(econtext);
		ExecIndexEvalRuntimeKeys(econtext,
								 node->iss_RuntimeKeys,
								 node->iss_NumRuntimeKeys);
	}
	node->iss_RuntimeKeysReady = true;

	/* 清空重排队列 */
	if (node->iss_ReorderQueue)
	{
		HeapTuple	tuple;

		while (!pairingheap_is_empty(node->iss_ReorderQueue))
		{
			tuple = reorderqueue_pop(node);
			heap_freetuple(tuple);
		}
	}

	/* 重置索引扫描 */
	if (node->iss_ScanDesc)
		index_rescan(node->iss_ScanDesc,
					 node->iss_ScanKeys, node->iss_NumScanKeys,
					 node->iss_OrderByKeys, node->iss_NumOrderByKeys);
	node->iss_ReachedEnd = false;

	ExecScanReScan(&node->ss);
}


/*
 * ExecIndexEvalRuntimeKeys
 * 		求值所有运行期键值，并更新扫描键。
 */
void
ExecIndexEvalRuntimeKeys(ExprContext *econtext,
						 IndexRuntimeKeyInfo *runtimeKeys, int numRuntimeKeys)
{
	int			j;
	MemoryContext oldContext;

	/* 我们希望将键值保存在每元组内存中 */
	oldContext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	for (j = 0; j < numRuntimeKeys; j++)
	{
		ScanKey		scan_key = runtimeKeys[j].scan_key;
		ExprState  *key_expr = runtimeKeys[j].key_expr;
		Datum		scanvalue;
		bool		isNull;

		/*
		 * 对于每个运行期键，提取运行期表达式并在当前上下文中对其求值，然后将结果放入相应的扫描键中。
		 *
		 * 注意：求值结果可能是按引用传递的值，存储在某个外层扫描的元组中，而不是在 econtext->ecxt_per_tuple_memory 中。我们假定外层元组在我们的整个扫描期间保持不变。如果此假设不成立，我们可以显式将结果复制到我们的上下文中，但我认为没有必要。
		 *
		 * 求值结果也完全可能是经 TOAST 处理的值。这种情况下我们应该强制对其解 TOAST，以避免索引支撑函数每次检查该值时重复解 TOAST。
		 */
		scanvalue = ExecEvalExpr(key_expr,
								 econtext,
								 &isNull);
		if (isNull)
		{
			scan_key->sk_argument = scanvalue;
			scan_key->sk_flags |= SK_ISNULL;
		}
		else
		{
			if (runtimeKeys[j].key_toastable)
				scanvalue = PointerGetDatum(PG_DETOAST_DATUM(scanvalue));
			scan_key->sk_argument = scanvalue;
			scan_key->sk_flags &= ~SK_ISNULL;
		}
	}

	MemoryContextSwitchTo(oldContext);
}

/*
 * ExecIndexEvalArrayKeys
 * 		求值所有数组键值，并准备遍历数组。
 *
 * 如果存在待考虑的数组元素，则返回 true；false 表示至少存在一个 NULL 或空数组，因此不可能匹配。返回 true 时，扫描键会使用各数组的第一个元素进行初始化。
 */
bool
ExecIndexEvalArrayKeys(ExprContext *econtext,
					   IndexArrayKeyInfo *arrayKeys, int numArrayKeys)
{
	bool		result = true;
	int			j;
	MemoryContext oldContext;

	/* 我们希望将数组保存在每元组内存中 */
	oldContext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	for (j = 0; j < numArrayKeys; j++)
	{
		ScanKey		scan_key = arrayKeys[j].scan_key;
		ExprState  *array_expr = arrayKeys[j].array_expr;
		Datum		arraydatum;
		bool		isNull;
		ArrayType  *arrayval;
		int16		elmlen;
		bool		elmbyval;
		char		elmalign;
		int			num_elems;
		Datum	   *elem_values;
		bool	   *elem_nulls;

		/*
		 * 计算并解构数组表达式。（ExecIndexEvalRuntimeKeys() 中的说明同样适用于此处。）
		 */
		arraydatum = ExecEvalExpr(array_expr,
								  econtext,
								  &isNull);
		if (isNull)
		{
			result = false;
			break;				/* 无需继续求值更多内容 */
		}
		arrayval = DatumGetArrayTypeP(arraydatum);
		/* 我们可以缓存这些数据，但不确定是否值得 */
		get_typlenbyvalalign(ARR_ELEMTYPE(arrayval),
							 &elmlen, &elmbyval, &elmalign);
		deconstruct_array(arrayval,
						  ARR_ELEMTYPE(arrayval),
						  elmlen, elmbyval, elmalign,
						  &elem_values, &elem_nulls, &num_elems);
		if (num_elems <= 0)
		{
			result = false;
			break;				/* 无需继续求值更多内容 */
		}

		/*
		 * 注意：我们期望之前的数组数据（如有）在重置每元组上下文时自动释放；因此这里不调用 pfree。
		 */
		arrayKeys[j].elem_values = elem_values;
		arrayKeys[j].elem_nulls = elem_nulls;
		arrayKeys[j].num_elems = num_elems;
		scan_key->sk_argument = elem_values[0];
		if (elem_nulls[0])
			scan_key->sk_flags |= SK_ISNULL;
		else
			scan_key->sk_flags &= ~SK_ISNULL;
		arrayKeys[j].next_elem = 1;
	}

	MemoryContextSwitchTo(oldContext);

	return result;
}

/*
 * ExecIndexAdvanceArrayKeys
 * 		前进到下一组数组键值（如有）。
 *
 * 如果还有另一组值需要考虑，则返回 true；否则返回 false。返回 true 时，扫描键会使用下一组值进行初始化。
 */
bool
ExecIndexAdvanceArrayKeys(IndexArrayKeyInfo *arrayKeys, int numArrayKeys)
{
	bool		found = false;
	int			j;

	/*
	 * 注意：我们最快地推进最右侧的数组键，因为它在可用过滤条件中对应于最底层的索引列。据假设，这会在索引中带来更好的访问局部性。
	 */
	for (j = numArrayKeys - 1; j >= 0; j--)
	{
		ScanKey		scan_key = arrayKeys[j].scan_key;
		int			next_elem = arrayKeys[j].next_elem;
		int			num_elems = arrayKeys[j].num_elems;
		Datum	   *elem_values = arrayKeys[j].elem_values;
		bool	   *elem_nulls = arrayKeys[j].elem_nulls;

		if (next_elem >= num_elems)
		{
			next_elem = 0;
			found = false;		/* 需要推进下一个数组键 */
		}
		else
			found = true;
		scan_key->sk_argument = elem_values[next_elem];
		if (elem_nulls[next_elem])
			scan_key->sk_flags |= SK_ISNULL;
		else
			scan_key->sk_flags &= ~SK_ISNULL;
		arrayKeys[j].next_elem = next_elem + 1;
		if (found)
			break;
	}

	return found;
}


/* ----------------------------------------------------------------
 * 		ExecEndIndexScan
 * ----------------------------------------------------------------
 */
void
ExecEndIndexScan(IndexScanState *node)
{
	Relation	indexRelationDesc;
	IndexScanDesc indexScanDesc;

	/*
	 * 从节点提取信息
	 */
	indexRelationDesc = node->iss_RelationDesc;
	indexScanDesc = node->iss_ScanDesc;

	/*
	 * 在结束并行工作进程时，将工作进程收集的统计信息复制回共享内存，以便主进程拾取并在 EXPLAIN ANALYZE 中报告
	 */
	if (node->iss_SharedInfo != NULL && IsParallelWorker())
	{
		IndexScanInstrumentation *winstrument;

		Assert(ParallelWorkerNumber < node->iss_SharedInfo->num_workers);
		winstrument = &node->iss_SharedInfo->winstrument[ParallelWorkerNumber];

		/*
		 * 我们必须累加统计信息，而不是执行 memcpy。当 Gather/GatherMerge 节点完成时，它会关闭工作进程。在重新扫描时，它会启动新的工作进程，这些进程将拥有全新的 IndexOnlyScanState 和归零的统计信息。
		 */
		winstrument->nsearches += node->iss_Instrument->nsearches;
	}

	/*
	 * 关闭索引关系（若未打开则为空操作）
	 */
	if (indexScanDesc)
		index_endscan(indexScanDesc);
	if (indexRelationDesc)
		index_close(indexRelationDesc, NoLock);
}

/* ----------------------------------------------------------------
 * 		ExecIndexMarkPos
 *
 * 注意：我们假定没有调用方在尚未读取至少一个元组之前就试图设置标记。否则，iss_ScanDesc 可能仍为 NULL。
 * ----------------------------------------------------------------
 */
void
ExecIndexMarkPos(IndexScanState *node)
{
	EState	   *estate = node->ss.ps.state;
	EPQState   *epqstate = estate->es_epq_active;

	if (epqstate != NULL)
	{
		/*
		 * 我们位于 EvalPlanQual 重新检查内部。如果该关系存在测试元组，那么我们根本不应访问索引。否则我们需要保存并在稍后恢复 relsubs_done 标志的状态，以便能够重新获取测试元组。然而，基于没有任何调用方会在扫描开始时设置标记这一假设，只有当 relsubs_done[i] 已经设置时才会执行到这里，因此无需保存任何状态。
		 */
		Index		scanrelid = ((Scan *) node->ss.ps.plan)->scanrelid;

		Assert(scanrelid > 0);
		if (epqstate->relsubs_slot[scanrelid - 1] != NULL ||
			epqstate->relsubs_rowmark[scanrelid - 1] != NULL)
		{
			/* 验证上述论断 */
			if (!epqstate->relsubs_done[scanrelid - 1])
				elog(ERROR, "unexpected ExecIndexMarkPos call in EPQ recheck");
			return;
		}
	}

	index_markpos(node->iss_ScanDesc);
}

/* ----------------------------------------------------------------
 * 		ExecIndexRestrPos
 * ----------------------------------------------------------------
 */
void
ExecIndexRestrPos(IndexScanState *node)
{
	EState	   *estate = node->ss.ps.state;
	EPQState   *epqstate = estate->es_epq_active;

	if (estate->es_epq_active != NULL)
	{
		/* 参见 ExecIndexMarkPos 中的注释 */
		Index		scanrelid = ((Scan *) node->ss.ps.plan)->scanrelid;

		Assert(scanrelid > 0);
		if (epqstate->relsubs_slot[scanrelid - 1] != NULL ||
			epqstate->relsubs_rowmark[scanrelid - 1] != NULL)
		{
			/* 验证上述论断 */
			if (!epqstate->relsubs_done[scanrelid - 1])
				elog(ERROR, "unexpected ExecIndexRestrPos call in EPQ recheck");
			return;
		}
	}

	index_restrpos(node->iss_ScanDesc);
}

/* ----------------------------------------------------------------
 * 		ExecInitIndexScan
 *
 * 		初始化索引扫描的状态信息，创建扫描键，并打开基关系和索引关系。
 *
 * 		注意：索引扫描有 2 套状态信息，因为我们必须同时跟踪基关系和索引关系。
 * ----------------------------------------------------------------
 */
IndexScanState *
ExecInitIndexScan(IndexScan *node, EState *estate, int eflags)
{
	IndexScanState *indexstate;
	Relation	currentRelation;
	LOCKMODE	lockmode;

	/*
	 * 创建状态结构体
	 */
	indexstate = makeNode(IndexScanState);
	indexstate->ss.ps.plan = (Plan *) node;
	indexstate->ss.ps.state = estate;
	indexstate->ss.ps.ExecProcNode = ExecIndexScan;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &indexstate->ss.ps);

	/*
	 * 打开扫描关系
	 */
	currentRelation = ExecOpenScanRelation(estate, node->scan.scanrelid, eflags);

	indexstate->ss.ss_currentRelation = currentRelation;
	indexstate->ss.ss_currentScanDesc = NULL;	/* 此处没有堆扫描 */

	/*
	 * 从关系描述符获取扫描类型。
	 */
	ExecInitScanTupleSlot(estate, &indexstate->ss,
						  RelationGetDescr(currentRelation),
						  table_slot_callbacks(currentRelation),
						  TTS_FLAG_OBEYS_NOT_NULL_CONSTRAINTS);

	/*
	 * 初始化结果类型和投影。
	 */
	ExecInitResultTypeTL(&indexstate->ss.ps);
	ExecAssignScanProjectionInfo(&indexstate->ss);

	/*
	 * 初始化子表达式
	 *
	 * 注意：我们不会初始化全部 indexqual 表达式，仅初始化对应于运行期键的子部分（见下文）。indexorderby（如有）也是如此。但无论 indexqualorig 表达式是否仅在少数不常见情况下使用，它总是会被初始化 —— 能改进这一点就好了。（问题在于必须现在找出表达式中存在的任何 SubPlan ...）
	 */
	indexstate->ss.ps.qual =
		ExecInitQual(node->scan.plan.qual, (PlanState *) indexstate);
	indexstate->indexqualorig =
		ExecInitQual(node->indexqualorig, (PlanState *) indexstate);
	indexstate->indexorderbyorig =
		ExecInitExprList(node->indexorderbyorig, (PlanState *) indexstate);

	/*
	 * 如果只是执行 EXPLAIN（即不打算运行该计划），则在此停止。这允许索引顾问插件对包含不存在索引引用的计划执行 EXPLAIN。
	 */
	if (eflags & EXEC_FLAG_EXPLAIN_ONLY)
		return indexstate;

	/* 如有请求，设置索引扫描的性能插桩 */
	if (estate->es_instrument)
		indexstate->iss_Instrument = palloc0_object(IndexScanInstrumentation);

	/* 打开索引关系。 */
	lockmode = exec_rt_fetch(node->scan.scanrelid, estate)->rellockmode;
	indexstate->iss_RelationDesc = index_open(node->indexid, lockmode);

	/*
	 * 初始化索引特定的扫描状态
	 */
	indexstate->iss_RuntimeKeysReady = false;
	indexstate->iss_RuntimeKeys = NULL;
	indexstate->iss_NumRuntimeKeys = 0;

	/*
	 * 根据索引过滤条件构建索引扫描键
	 */
	ExecIndexBuildScanKeys((PlanState *) indexstate,
						   indexstate->iss_RelationDesc,
						   node->indexqual,
						   false,
						   &indexstate->iss_ScanKeys,
						   &indexstate->iss_NumScanKeys,
						   &indexstate->iss_RuntimeKeys,
						   &indexstate->iss_NumRuntimeKeys,
						   NULL,	/* 无 ArrayKeys */
						   NULL);

	/*
	 * 任何 ORDER BY 表达式都必须以相同方式转换为扫描键
	 */
	ExecIndexBuildScanKeys((PlanState *) indexstate,
						   indexstate->iss_RelationDesc,
						   node->indexorderby,
						   true,
						   &indexstate->iss_OrderByKeys,
						   &indexstate->iss_NumOrderByKeys,
						   &indexstate->iss_RuntimeKeys,
						   &indexstate->iss_NumRuntimeKeys,
						   NULL,	/* 无 ArrayKeys */
						   NULL);

	/* 如果需要重新检查 ORDER BY 表达式，则初始化排序支持 */
	if (indexstate->iss_NumOrderByKeys > 0)
	{
		int			numOrderByKeys = indexstate->iss_NumOrderByKeys;
		int			i;
		ListCell   *lco;
		ListCell   *lcx;

		/*
		 * 准备排序支持，并查找每个 ORDER BY 表达式的数据类型。
		 */
		Assert(numOrderByKeys == list_length(node->indexorderbyops));
		Assert(numOrderByKeys == list_length(node->indexorderbyorig));
		indexstate->iss_SortSupport = (SortSupportData *)
			palloc0(numOrderByKeys * sizeof(SortSupportData));
		indexstate->iss_OrderByTypByVals = (bool *)
			palloc(numOrderByKeys * sizeof(bool));
		indexstate->iss_OrderByTypLens = (int16 *)
			palloc(numOrderByKeys * sizeof(int16));
		i = 0;
		forboth(lco, node->indexorderbyops, lcx, node->indexorderbyorig)
		{
			Oid			orderbyop = lfirst_oid(lco);
			Node	   *orderbyexpr = (Node *) lfirst(lcx);
			Oid			orderbyType = exprType(orderbyexpr);
			Oid			orderbyColl = exprCollation(orderbyexpr);
			SortSupport orderbysort = &indexstate->iss_SortSupport[i];

			/* 初始化排序支持 */
			orderbysort->ssup_cxt = CurrentMemoryContext;
			orderbysort->ssup_collation = orderbyColl;
			/* 关于 NULLS LAST 请参见 cmp_orderbyvals() 注释 */
			orderbysort->ssup_nulls_first = false;
			/* ssup_attno 在此处及其他地方均未使用 */
			orderbysort->ssup_attno = 0;
			/* 无缩写键（abbreviation） */
			orderbysort->abbreviate = false;
			PrepareSortSupportFromOrderingOp(orderbyop, orderbysort);

			get_typlenbyval(orderbyType,
							&indexstate->iss_OrderByTypLens[i],
							&indexstate->iss_OrderByTypByVals[i]);
			i++;
		}

		/* 分配用于保存重新计算的距离的数组 */
		indexstate->iss_OrderByValues = (Datum *)
			palloc(numOrderByKeys * sizeof(Datum));
		indexstate->iss_OrderByNulls = (bool *)
			palloc(numOrderByKeys * sizeof(bool));

		/* 并初始化重排队列 */
		indexstate->iss_ReorderQueue = pairingheap_allocate(reorderqueue_cmp,
															indexstate);
	}

	/*
	 * 如果有运行期键，我们需要一个 ExprContext 来求值它们。节点的标准上下文不行，因为我们希望为每个元组重置该上下文。因此，构建另一个与之相同的上下文...
	 * -tgl 7/11/00
	 */
	if (indexstate->iss_NumRuntimeKeys != 0)
	{
		ExprContext *stdecontext = indexstate->ss.ps.ps_ExprContext;

		ExecAssignExprContext(estate, &indexstate->ss.ps);
		indexstate->iss_RuntimeContext = indexstate->ss.ps.ps_ExprContext;
		indexstate->ss.ps.ps_ExprContext = stdecontext;
	}
	else
	{
		indexstate->iss_RuntimeContext = NULL;
	}

	/*
	 * 全部完成。
	 */
	return indexstate;
}


/*
 * ExecIndexBuildScanKeys
 * 		根据索引限定条件表达式构建索引扫描键
 *
 * 索引过滤条件以 ScanKey 数组的形式传递给索引访问方法（AM）。此例程设置 ScanKey，填充 ScanKey 的所有常量字段，并为具有非常量比较值的键准备信息。我们将索引过滤条件表达式分为五种类型：
 *
 * 1. 带常量比较值的简单操作符（"indexkey op constant"）。对于此类表达式，只需填入包含常量值的 ScanKey。
 *
 * 2. 带非常量值的简单操作符（"indexkey op expression"）。对于此类表达式，创建一个除表达式值外均已填好的 ScanKey，并设置一个 IndexRuntimeKeyInfo 结构体以在合适时机驱动表达式求值。
 *
 * 3. RowCompareExpr（"(indexkey, indexkey, ...) op (expr, expr, ...)"）。对于此类表达式，按 access/skey.h 中的规定创建一个头 ScanKey 以及一个辅助 ScanKey 数组。行比较的各个元素既可以具有常量比较值，也可以具有非常量比较值。
 *
 * 4. ScalarArrayOpExpr（"indexkey op ANY (array-expression)"）。如果索引支持 amsearcharray，我们按简单操作符同样处理，设置 SK_SEARCHARRAY 标志通知 AM 对其进行处理。否则，创建一个除比较值外均已填好的 ScanKey，并设置一个 IndexArrayKeyInfo 结构体以驱动该过滤条件的处理。（注意：如果使用 IndexArrayKeyInfo 结构体，数组表达式即使本身是常量，也始终被视为需要运行期求值。）
 *
 * 5. NullTest（"indexkey IS NULL/IS NOT NULL"）。只需相应地填充 ScanKey。
 *
 * 此代码也用于为 amcanorderbyop 索引准备 ORDER BY 表达式。其行为完全相同，只是我们必须以不同方式查找操作符。注意：对于 ORDER BY，目前仅可能出现情况 1 和 2。
 *
 * 输入参数如下：
 *
 * planstate：我们为其工作的执行器状态节点
 * index：我们为其构建扫描键的索引
 * quals：indexquals（或 indexorderbys）表达式
 * isorderby：处理 ORDER BY 表达式时为 true，处理过滤条件时为 false
 * *runtimeKeys：指向既有 IndexRuntimeKeyInfo 的指针；若无则为 NULL
 * *numRuntimeKeys：既有运行期键的数量
 *
 * 输出参数如下：
 *
 * *scanKeys：接收指向 ScanKey 数组的指针
 * *numScanKeys：接收扫描键的数量
 * *runtimeKeys：接收指向 IndexRuntimeKeyInfo 数组的指针；若无则为 NULL
 * *numRuntimeKeys：接收运行期键的数量
 * *arrayKeys：接收指向 IndexArrayKeyInfo 数组的指针；若无则为 NULL
 * *numArrayKeys：接收数组键的数量
 *
 * 调用方可以对 arrayKeys 和 numArrayKeys 传入 NULL，以表明不支持 IndexArrayKeyInfo。
 */
void
ExecIndexBuildScanKeys(PlanState *planstate, Relation index,
					   List *quals, bool isorderby,
					   ScanKey *scanKeys, int *numScanKeys,
					   IndexRuntimeKeyInfo **runtimeKeys, int *numRuntimeKeys,
					   IndexArrayKeyInfo **arrayKeys, int *numArrayKeys)
{
	ListCell   *qual_cell;
	ScanKey		scan_keys;
	IndexRuntimeKeyInfo *runtime_keys;
	IndexArrayKeyInfo *array_keys;
	int			n_scan_keys;
	int			n_runtime_keys;
	int			max_runtime_keys;
	int			n_array_keys;
	int			j;

	/* 为 ScanKey 结构体分配数组：每个过滤条件一个 */
	n_scan_keys = list_length(quals);
	scan_keys = (ScanKey) palloc(n_scan_keys * sizeof(ScanKeyData));

	/*
	 * runtime_keys 数组按需动态调整大小。我们这样处理是为了让同一 runtime_keys 数组可以在 indexquals 和 indexorderbys 之间共享，它们将在对此函数的两次独立调用中处理。调用方必须确保首次调用时传入 NULL/0。
	 */
	runtime_keys = *runtimeKeys;
	n_runtime_keys = max_runtime_keys = *numRuntimeKeys;

	/* 按可能需要的最大尺寸分配 array_keys */
	array_keys = (IndexArrayKeyInfo *)
		palloc0(n_scan_keys * sizeof(IndexArrayKeyInfo));
	n_array_keys = 0;

	/*
	 * 对于给定过滤条件中的每个 opclause，将其转换为单个扫描键
	 */
	j = 0;
	foreach(qual_cell, quals)
	{
		Expr	   *clause = (Expr *) lfirst(qual_cell);
		ScanKey		this_scan_key = &scan_keys[j++];
		Oid			opno;		/* 操作符的 OID */
		RegProcedure opfuncid;	/* 扫描中使用的操作符函数 ID */
		Oid			opfamily;	/* 索引列的操作符族 */
		int			op_strategy;	/* 操作符的策略编号 */
		Oid			op_lefttype;	/* 操作符声明的输入类型 */
		Oid			op_righttype;
		Expr	   *leftop;		/* 操作符左侧的表达式 */
		Expr	   *rightop;	/* 右侧的表达式 ... */
		AttrNumber	varattno;	/* 扫描中使用的属性号 */
		int			indnkeyatts;

		indnkeyatts = IndexRelationGetNumberOfKeyAttributes(index);
		if (IsA(clause, OpExpr))
		{
			/* indexkey op const 或 indexkey op expression */
			int			flags = 0;
			Datum		scanvalue;

			opno = ((OpExpr *) clause)->opno;
			opfuncid = ((OpExpr *) clause)->opfuncid;

			/*
			 * leftop 应当是索引键 Var，可能带有 RelabelType 包装
			 */
			leftop = (Expr *) get_leftop(clause);

			if (leftop && IsA(leftop, RelabelType))
				leftop = ((RelabelType *) leftop)->arg;

			Assert(leftop != NULL);

			if (!(IsA(leftop, Var) &&
				  ((Var *) leftop)->varno == INDEX_VAR))
				elog(ERROR, "indexqual doesn't have key on left side");

			varattno = ((Var *) leftop)->varattno;
			if (varattno < 1 || varattno > indnkeyatts)
				elog(ERROR, "bogus index qualification");

			/*
			 * 我们必须查找操作符的策略编号。这提供了该操作符确实匹配此索引的交叉检查。
			 */
			opfamily = index->rd_opfamily[varattno - 1];

			get_op_opfamily_properties(opno, opfamily, isorderby,
									   &op_strategy,
									   &op_lefttype,
									   &op_righttype);

			if (isorderby)
				flags |= SK_ORDER_BY;

			/*
			 * rightop 是常量或变量比较值
			 */
			rightop = (Expr *) get_rightop(clause);

			if (rightop && IsA(rightop, RelabelType))
				rightop = ((RelabelType *) rightop)->arg;

			Assert(rightop != NULL);

			if (IsA(rightop, Const))
			{
				/* 好的，简单的常量比较值 */
				scanvalue = ((Const *) rightop)->constvalue;
				if (((Const *) rightop)->constisnull)
					flags |= SK_ISNULL;
			}
			else
			{
				/* 需要将其作为运行期键处理 */
				if (n_runtime_keys >= max_runtime_keys)
				{
					if (max_runtime_keys == 0)
					{
						max_runtime_keys = 8;
						runtime_keys = (IndexRuntimeKeyInfo *)
							palloc(max_runtime_keys * sizeof(IndexRuntimeKeyInfo));
					}
					else
					{
						max_runtime_keys *= 2;
						runtime_keys = (IndexRuntimeKeyInfo *)
							repalloc(runtime_keys, max_runtime_keys * sizeof(IndexRuntimeKeyInfo));
					}
				}
				runtime_keys[n_runtime_keys].scan_key = this_scan_key;
				runtime_keys[n_runtime_keys].key_expr =
					ExecInitExpr(rightop, planstate);
				runtime_keys[n_runtime_keys].key_toastable =
					TypeIsToastable(op_righttype);
				n_runtime_keys++;
				scanvalue = (Datum) 0;
			}

			/*
			 * 适当地初始化扫描键的字段
			 */
			ScanKeyEntryInitialize(this_scan_key,
								   flags,
								   varattno,	/* 要扫描的属性号 */
								   op_strategy, /* 操作符策略 */
								   op_righttype,	/* 策略子类型 */
								   ((OpExpr *) clause)->inputcollid,	/* collation */
								   opfuncid,	/* 要使用的 reg proc */
								   scanvalue);	/* constant */
		}
		else if (IsA(clause, RowCompareExpr))
		{
			/* 形式：(indexkey, indexkey, ...) op (expression, expression, ...) */
			RowCompareExpr *rc = (RowCompareExpr *) clause;
			ScanKey		first_sub_key;
			int			n_sub_key;
			ListCell   *largs_cell;
			ListCell   *rargs_cell;
			ListCell   *opnos_cell;
			ListCell   *collids_cell;

			Assert(!isorderby);

			first_sub_key = (ScanKey)
				palloc(list_length(rc->opnos) * sizeof(ScanKeyData));
			n_sub_key = 0;

			/* 扫描 RowCompare 列并生成辅助 ScanKey 项 */
			forfour(largs_cell, rc->largs, rargs_cell, rc->rargs,
					opnos_cell, rc->opnos, collids_cell, rc->inputcollids)
			{
				ScanKey		this_sub_key = &first_sub_key[n_sub_key];
				int			flags = SK_ROW_MEMBER;
				Datum		scanvalue;
				Oid			inputcollation;

				leftop = (Expr *) lfirst(largs_cell);
				rightop = (Expr *) lfirst(rargs_cell);
				opno = lfirst_oid(opnos_cell);
				inputcollation = lfirst_oid(collids_cell);

				/*
				 * leftop 应当是索引键 Var，可能带有 RelabelType 包装
				 */
				if (leftop && IsA(leftop, RelabelType))
					leftop = ((RelabelType *) leftop)->arg;

				Assert(leftop != NULL);

				if (!(IsA(leftop, Var) &&
					  ((Var *) leftop)->varno == INDEX_VAR))
					elog(ERROR, "indexqual doesn't have key on left side");

				varattno = ((Var *) leftop)->varattno;

				/*
				 * 我们必须查找该操作符关联的支撑函数
				 */
				if (!index->rd_indam->amcanorder ||
					varattno < 1 || varattno > indnkeyatts)
					elog(ERROR, "bogus RowCompare index qualification");
				opfamily = index->rd_opfamily[varattno - 1];

				get_op_opfamily_properties(opno, opfamily, isorderby,
										   &op_strategy,
										   &op_lefttype,
										   &op_righttype);

				if (op_strategy != rc->cmptype)
					elog(ERROR, "RowCompare index qualification contains wrong operator");

				opfuncid = get_opfamily_proc(opfamily,
											 op_lefttype,
											 op_righttype,
											 BTORDER_PROC);
				if (!RegProcedureIsValid(opfuncid))
					elog(ERROR, "missing support function %d(%u,%u) in opfamily %u",
						 BTORDER_PROC, op_lefttype, op_righttype, opfamily);

				/*
				 * rightop 是常量或变量比较值
				 */
				if (rightop && IsA(rightop, RelabelType))
					rightop = ((RelabelType *) rightop)->arg;

				Assert(rightop != NULL);

				if (IsA(rightop, Const))
				{
					/* 好的，简单的常量比较值 */
					scanvalue = ((Const *) rightop)->constvalue;
					if (((Const *) rightop)->constisnull)
						flags |= SK_ISNULL;
				}
				else
				{
					/* 需要将其作为运行期键处理 */
					if (n_runtime_keys >= max_runtime_keys)
					{
						if (max_runtime_keys == 0)
						{
							max_runtime_keys = 8;
							runtime_keys = (IndexRuntimeKeyInfo *)
								palloc(max_runtime_keys * sizeof(IndexRuntimeKeyInfo));
						}
						else
						{
							max_runtime_keys *= 2;
							runtime_keys = (IndexRuntimeKeyInfo *)
								repalloc(runtime_keys, max_runtime_keys * sizeof(IndexRuntimeKeyInfo));
						}
					}
					runtime_keys[n_runtime_keys].scan_key = this_sub_key;
					runtime_keys[n_runtime_keys].key_expr =
						ExecInitExpr(rightop, planstate);
					runtime_keys[n_runtime_keys].key_toastable =
						TypeIsToastable(op_righttype);
					n_runtime_keys++;
					scanvalue = (Datum) 0;
				}

				/*
				 * 适当地初始化辅助扫描键的字段
				 */
				ScanKeyEntryInitialize(this_sub_key,
									   flags,
									   varattno,	/* 属性号 */
									   op_strategy, /* 操作符策略 */
									   op_righttype,	/* 策略子类型 */
									   inputcollation,	/* collation */
									   opfuncid,	/* 要使用的 reg proc */
									   scanvalue);	/* constant */
				n_sub_key++;
			}

			/* 正确标记最后一个辅助扫描键 */
			first_sub_key[n_sub_key - 1].sk_flags |= SK_ROW_END;

			/*
			 * 我们不对头节点使用 ScanKeyEntryInitialize，因为它不会包含有效的 sk_func 指针。
			 */
			MemSet(this_scan_key, 0, sizeof(ScanKeyData));
			this_scan_key->sk_flags = SK_ROW_HEADER;
			this_scan_key->sk_attno = first_sub_key->sk_attno;
			this_scan_key->sk_strategy = rc->cmptype;
			/* sk_subtype、sk_collation、sk_func 在头节点中未使用 */
			this_scan_key->sk_argument = PointerGetDatum(first_sub_key);
		}
		else if (IsA(clause, ScalarArrayOpExpr))
		{
			/* 形式：indexkey op ANY (array-expression) */
			ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) clause;
			int			flags = 0;
			Datum		scanvalue;

			Assert(!isorderby);

			Assert(saop->useOr);
			opno = saop->opno;
			opfuncid = saop->opfuncid;

			/*
			 * leftop 应当是索引键 Var，可能带有 RelabelType 包装
			 */
			leftop = (Expr *) linitial(saop->args);

			if (leftop && IsA(leftop, RelabelType))
				leftop = ((RelabelType *) leftop)->arg;

			Assert(leftop != NULL);

			if (!(IsA(leftop, Var) &&
				  ((Var *) leftop)->varno == INDEX_VAR))
				elog(ERROR, "indexqual doesn't have key on left side");

			varattno = ((Var *) leftop)->varattno;
			if (varattno < 1 || varattno > indnkeyatts)
				elog(ERROR, "bogus index qualification");

			/*
			 * 我们必须查找操作符的策略编号。这提供了该操作符确实匹配此索引的交叉检查。
			 */
			opfamily = index->rd_opfamily[varattno - 1];

			get_op_opfamily_properties(opno, opfamily, isorderby,
									   &op_strategy,
									   &op_lefttype,
									   &op_righttype);

			/*
			 * rightop 是常量或变量数组值
			 */
			rightop = (Expr *) lsecond(saop->args);

			if (rightop && IsA(rightop, RelabelType))
				rightop = ((RelabelType *) rightop)->arg;

			Assert(rightop != NULL);

			if (index->rd_indam->amsearcharray)
			{
				/* 索引 AM 会将其当作简单操作符来处理 */
				flags |= SK_SEARCHARRAY;
				if (IsA(rightop, Const))
				{
					/* 好的，简单的常量比较值 */
					scanvalue = ((Const *) rightop)->constvalue;
					if (((Const *) rightop)->constisnull)
						flags |= SK_ISNULL;
				}
				else
				{
					/* 需要将其作为运行期键处理 */
					if (n_runtime_keys >= max_runtime_keys)
					{
						if (max_runtime_keys == 0)
						{
							max_runtime_keys = 8;
							runtime_keys = (IndexRuntimeKeyInfo *)
								palloc(max_runtime_keys * sizeof(IndexRuntimeKeyInfo));
						}
						else
						{
							max_runtime_keys *= 2;
							runtime_keys = (IndexRuntimeKeyInfo *)
								repalloc(runtime_keys, max_runtime_keys * sizeof(IndexRuntimeKeyInfo));
						}
					}
					runtime_keys[n_runtime_keys].scan_key = this_scan_key;
					runtime_keys[n_runtime_keys].key_expr =
						ExecInitExpr(rightop, planstate);

					/*
					 * 此处需小心：运行期表达式不是 op_righttype 类型，而是其数组类型；因此 TypeIsToastable() 派不上用场。不过，我们可以假定所有数组类型都是可 TOAST 的。
					 */
					runtime_keys[n_runtime_keys].key_toastable = true;
					n_runtime_keys++;
					scanvalue = (Datum) 0;
				}
			}
			else
			{
				/* 执行器必须展开该数组值 */
				array_keys[n_array_keys].scan_key = this_scan_key;
				array_keys[n_array_keys].array_expr =
					ExecInitExpr(rightop, planstate);
				/* 其余字段已由 palloc0 清零 */
				n_array_keys++;
				scanvalue = (Datum) 0;
			}

			/*
			 * 适当地初始化扫描键的字段
			 */
			ScanKeyEntryInitialize(this_scan_key,
								   flags,
								   varattno,	/* 要扫描的属性号 */
								   op_strategy, /* 操作符策略 */
								   op_righttype,	/* 策略子类型 */
								   saop->inputcollid,	/* collation */
								   opfuncid,	/* 要使用的 reg proc */
								   scanvalue);	/* constant */
		}
		else if (IsA(clause, NullTest))
		{
			/* indexkey IS NULL 或 indexkey IS NOT NULL */
			NullTest   *ntest = (NullTest *) clause;
			int			flags;

			Assert(!isorderby);

			/*
			 * 参数应当是索引键 Var，可能带有 RelabelType 包装
			 */
			leftop = ntest->arg;

			if (leftop && IsA(leftop, RelabelType))
				leftop = ((RelabelType *) leftop)->arg;

			Assert(leftop != NULL);

			if (!(IsA(leftop, Var) &&
				  ((Var *) leftop)->varno == INDEX_VAR))
				elog(ERROR, "NullTest indexqual has wrong key");

			varattno = ((Var *) leftop)->varattno;

			/*
			 * 适当地初始化扫描键的字段
			 */
			switch (ntest->nulltesttype)
			{
				case IS_NULL:
					flags = SK_ISNULL | SK_SEARCHNULL;
					break;
				case IS_NOT_NULL:
					flags = SK_ISNULL | SK_SEARCHNOTNULL;
					break;
				default:
					elog(ERROR, "unrecognized nulltesttype: %d",
						 (int) ntest->nulltesttype);
					flags = 0;	/* 避免编译器警告 */
					break;
			}

			ScanKeyEntryInitialize(this_scan_key,
								   flags,
								   varattno,	/* 要扫描的属性号 */
								   InvalidStrategy, /* 无策略 */
								   InvalidOid,	/* 无策略子类型 */
								   InvalidOid,	/* 无排序规则 */
								   InvalidOid,	/* 没有对应的 reg proc */
								   (Datum) 0);	/* constant */
		}
		else
			elog(ERROR, "unsupported indexqual type: %d",
				 (int) nodeTag(clause));
	}

	Assert(n_runtime_keys <= max_runtime_keys);

	/* 释放所有未使用的数组 */
	if (n_array_keys == 0)
	{
		pfree(array_keys);
		array_keys = NULL;
	}

	/*
	 * 将信息返回给调用方。
	 */
	*scanKeys = scan_keys;
	*numScanKeys = n_scan_keys;
	*runtimeKeys = runtime_keys;
	*numRuntimeKeys = n_runtime_keys;
	if (arrayKeys)
	{
		*arrayKeys = array_keys;
		*numArrayKeys = n_array_keys;
	}
	else if (n_array_keys != 0)
		elog(ERROR, "ScalarArrayOpExpr index qual found where not allowed");
}

/* ----------------------------------------------------------------
 * 						并行扫描支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		ExecIndexScanEstimate
 *
 * 		计算我们在并行查询 DSM 中所需的空间大小，并将需求通知 pcxt->estimator。
 * ----------------------------------------------------------------
 */
void
ExecIndexScanEstimate(IndexScanState *node,
					  ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;

	node->iss_PscanLen = index_parallelscan_estimate(node->iss_RelationDesc,
													 node->iss_NumScanKeys,
													 node->iss_NumOrderByKeys,
													 estate->es_snapshot);
	shm_toc_estimate_chunk(&pcxt->estimator, node->iss_PscanLen);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/* ----------------------------------------------------------------
 * 		ExecIndexScanInitializeDSM
 *
 * 		设置并行索引扫描描述符。
 * ----------------------------------------------------------------
 */
void
ExecIndexScanInitializeDSM(IndexScanState *node,
						   ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;
	ParallelIndexScanDesc piscan;

	piscan = shm_toc_allocate(pcxt->toc, node->iss_PscanLen);
	index_parallelscan_initialize(node->ss.ss_currentRelation,
								  node->iss_RelationDesc,
								  estate->es_snapshot,
								  piscan);
	shm_toc_insert(pcxt->toc, node->ss.ps.plan->plan_node_id, piscan);

	node->iss_ScanDesc =
		index_beginscan_parallel(node->ss.ss_currentRelation,
								 node->iss_RelationDesc,
								 node->iss_Instrument,
								 node->iss_NumScanKeys,
								 node->iss_NumOrderByKeys,
								 piscan,
								 ScanRelIsReadOnly(&node->ss) ?
								 SO_HINT_REL_READ_ONLY : SO_NONE);

	/*
	 * 如果没有需要计算的运行期键或它们已准备就绪，就直接将扫描键传递给索引访问方法（AM）。
	 */
	if (node->iss_NumRuntimeKeys == 0 || node->iss_RuntimeKeysReady)
		index_rescan(node->iss_ScanDesc,
					 node->iss_ScanKeys, node->iss_NumScanKeys,
					 node->iss_OrderByKeys, node->iss_NumOrderByKeys);
}

/* ----------------------------------------------------------------
 * 		ExecIndexScanReInitializeDSM
 *
 * 		在开始新一轮扫描前重置共享状态。
 * ----------------------------------------------------------------
 */
void
ExecIndexScanReInitializeDSM(IndexScanState *node,
							 ParallelContext *pcxt)
{
	Assert(node->ss.ps.plan->parallel_aware);
	index_parallelrescan(node->iss_ScanDesc);
}

/* ----------------------------------------------------------------
 * 		ExecIndexScanInitializeWorker
 *
 * 		将相关信息从 TOC 复制到 planstate。
 * ----------------------------------------------------------------
 */
void
ExecIndexScanInitializeWorker(IndexScanState *node,
							  ParallelWorkerContext *pwcxt)
{
	ParallelIndexScanDesc piscan;

	piscan = shm_toc_lookup(pwcxt->toc, node->ss.ps.plan->plan_node_id, false);

	node->iss_ScanDesc =
		index_beginscan_parallel(node->ss.ss_currentRelation,
								 node->iss_RelationDesc,
								 node->iss_Instrument,
								 node->iss_NumScanKeys,
								 node->iss_NumOrderByKeys,
								 piscan,
								 ScanRelIsReadOnly(&node->ss) ?
								 SO_HINT_REL_READ_ONLY : SO_NONE);

	/*
	 * 如果没有需要计算的运行期键或它们已准备就绪，就直接将扫描键传递给索引访问方法（AM）。
	 */
	if (node->iss_NumRuntimeKeys == 0 || node->iss_RuntimeKeysReady)
		index_rescan(node->iss_ScanDesc,
					 node->iss_ScanKeys, node->iss_NumScanKeys,
					 node->iss_OrderByKeys, node->iss_NumOrderByKeys);
}

/*
 * 计算共享性能插桩所需的空间大小，并将需求通知 pcxt->estimator。
 */
void
ExecIndexScanInstrumentEstimate(IndexScanState *node,
								ParallelContext *pcxt)
{
	Size		size;

	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	/*
	 * 此大小计算足够简单，无需将其保存在 IndexScanState 中。我们会在 ExecIndexScanInstrumentInitDSM() 中重新计算所需大小。
	 */
	size = add_size(offsetof(SharedIndexScanInstrumentation, winstrument),
					mul_size(pcxt->nworkers, sizeof(IndexScanInstrumentation)));
	shm_toc_estimate_chunk(&pcxt->estimator, size);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/*
 * 设置并行索引扫描的性能插桩信息。
 */
void
ExecIndexScanInstrumentInitDSM(IndexScanState *node,
							   ParallelContext *pcxt)
{
	Size		size;

	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = add_size(offsetof(SharedIndexScanInstrumentation, winstrument),
					mul_size(pcxt->nworkers, sizeof(IndexScanInstrumentation)));
	node->iss_SharedInfo =
		(SharedIndexScanInstrumentation *) shm_toc_allocate(pcxt->toc, size);

	/* 每个工作进程区域初始必须全为零 */
	memset(node->iss_SharedInfo, 0, size);
	node->iss_SharedInfo->num_workers = pcxt->nworkers;
	shm_toc_insert(pcxt->toc,
				   node->ss.ps.plan->plan_node_id +
				   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
				   node->iss_SharedInfo);
}

/*
 * 查找并保存共享性能插桩信息的位置。
 */
void
ExecIndexScanInstrumentInitWorker(IndexScanState *node,
								  ParallelWorkerContext *pwcxt)
{
	if (!node->ss.ps.instrument)
		return;

	node->iss_SharedInfo = (SharedIndexScanInstrumentation *)
		shm_toc_lookup(pwcxt->toc,
					   node->ss.ps.plan->plan_node_id +
					   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
					   false);
}

/* ----------------------------------------------------------------
 * ExecIndexScanRetrieveInstrumentation
 *
 * 		将索引扫描的统计信息从 DSM 传输到私有内存。
 * ----------------------------------------------------------------
 */
void
ExecIndexScanRetrieveInstrumentation(IndexScanState *node)
{
	SharedIndexScanInstrumentation *SharedInfo = node->iss_SharedInfo;
	size_t		size;

	if (SharedInfo == NULL)
		return;

	/* 在后端本地内存中创建 SharedInfo 的副本 */
	size = offsetof(SharedIndexScanInstrumentation, winstrument) +
		SharedInfo->num_workers * sizeof(IndexScanInstrumentation);
	node->iss_SharedInfo = palloc(size);
	memcpy(node->iss_SharedInfo, SharedInfo, size);
}
