/*-------------------------------------------------------------------------
 *
 * nodeIndexonlyscan.c
 * 	  支持仅索引扫描的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeIndexonlyscan.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecIndexOnlyScan			扫描索引
 * 		IndexOnlyNext				检索下一个元组
 * 		ExecInitIndexOnlyScan		创建并初始化状态信息。
 * 		ExecReScanIndexOnlyScan		重新扫描带索引的关系。
 * 		ExecEndIndexOnlyScan		释放所有存储。
 * 		ExecIndexOnlyMarkPos		标记扫描位置。
 * 		ExecIndexOnlyRestrPos		恢复扫描位置。
 * 		ExecIndexOnlyScanEstimate	估算并行仅索引扫描所需的 DSM 空间
 * 		ExecIndexOnlyScanInitializeDSM	为并行仅索引扫描初始化 DSM
 * 		ExecIndexOnlyScanReInitializeDSM	为全新扫描重新初始化 DSM
 * 		ExecIndexOnlyScanInitializeWorker 在并行工作进程中附加到 DSM 信息
 */
#include "postgres.h"

#include "access/genam.h"
#include "access/htup_details.h"
#include "access/relscan.h"
#include "access/tableam.h"
#include "access/tupdesc.h"
#include "access/visibilitymap.h"
#include "catalog/pg_type.h"
#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeIndexonlyscan.h"
#include "executor/nodeIndexscan.h"
#include "miscadmin.h"
#include "storage/bufmgr.h"
#include "storage/predicate.h"
#include "utils/builtins.h"
#include "utils/rel.h"


static TupleTableSlot *IndexOnlyNext(IndexOnlyScanState *node);
static void StoreIndexTuple(IndexOnlyScanState *node, TupleTableSlot *slot,
							IndexScanDesc scandesc);


/* ----------------------------------------------------------------
 * 		IndexOnlyNext
 *
 * 		从 IndexOnlyScan 节点的索引中检索一个元组。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
IndexOnlyNext(IndexOnlyScanState *node)
{
	EState	   *estate;
	ExprContext *econtext;
	ScanDirection direction;
	IndexScanDesc scandesc;
	TupleTableSlot *slot;
	ItemPointer tid;

	/*
	 * 从索引扫描节点提取必要信息
	 */
	estate = node->ss.ps.state;

	/*
	 * 根据计划的扫描方向和当前执行方向确定扫描索引的方向。
	 */
	direction = ScanDirectionCombine(estate->es_direction,
									 ((IndexOnlyScan *) node->ss.ps.plan)->indexorderdir);
	scandesc = node->ioss_ScanDesc;
	econtext = node->ss.ps.ps_ExprContext;
	slot = node->ss.ss_ScanTupleSlot;

	if (scandesc == NULL)
	{
		/*
		 * 如果仅索引扫描不是并行的，或者我们正在串行执行一个规划为并行的仅索引扫描，
		 * 就会到达此处。
		 */
		scandesc = index_beginscan(node->ss.ss_currentRelation,
								   node->ioss_RelationDesc,
								   estate->es_snapshot,
								   node->ioss_Instrument,
								   node->ioss_NumScanKeys,
								   node->ioss_NumOrderByKeys,
								   ScanRelIsReadOnly(&node->ss) ?
								   SO_HINT_REL_READ_ONLY : SO_NONE);

		node->ioss_ScanDesc = scandesc;


		/* 将其设置为仅索引扫描 */
		node->ioss_ScanDesc->xs_want_itup = true;
		node->ioss_VMBuffer = InvalidBuffer;

		/*
		 * 如果没有要计算的运行时键或运行时键已就绪，则直接将 scankey 传递给
		 * 索引访问方法（AM）。
		 */
		if (node->ioss_NumRuntimeKeys == 0 || node->ioss_RuntimeKeysReady)
			index_rescan(scandesc,
						 node->ioss_ScanKeys,
						 node->ioss_NumScanKeys,
						 node->ioss_OrderByKeys,
						 node->ioss_NumOrderByKeys);
	}

	/*
	 * 好了，既然已具备所需信息，获取下一个元组。
	 */
	while ((tid = index_getnext_tid(scandesc, direction)) != NULL)
	{
		bool		tuple_from_heap = false;

		CHECK_FOR_INTERRUPTS();

		/*
		 * 如果 TID 引用的堆页上所有元组都已知对所有人可见，我们可以跳过堆获取。
		 * 无论哪种情况，我们都会使用索引元组而不是堆元组作为数据源。
		 *
		 * 关于内存序效应的说明：visibilitymap_get_status 不锁定可见性映射
		 * 缓冲区，因此我们在此读取的结果可能略微过时。不过，它不可能过时到足以
		 * 引发问题的程度。
		 *
		 * 我们需要立即检测到因插入而清除的 VM 位，因为元组已存在于索引页中但
		 * 尚不可见。本扫描读取 TID（使用索引缓冲区的共享锁）与将 TID 插入索引
		 * （使用索引缓冲区的排他锁）是串行化的。由于 VM 位在更新索引之前被清除，
		 * 且对索引页的加锁/解锁充当全内存屏障，因此如果我们看到了最近插入的
		 * TID，就一定能看到已被清除的位。
		 *
		 * 删除操作不更新索引页（只有 VACUUM 才会清除 TID），因此删除操作清除
		 * VM 位与下面的测试不是串行化的，我们可能会看到一个明显过时的值。然而，
		 * 我们并不需要立即关心该删除，因为直到删除事务提交或语句结束（如果是
		 * 我们自己的事务），该元组仍然是可见的。无论哪种情况，清除该位之后都
		 * 已释放 VM 缓冲区的锁（充当写屏障）。而要让我们拥有一个包含该删除事务
		 * （使元组不可见）的快照，我们必然在此之后获取了 ProcArrayLock（充当
		 * 读屏障）。
		 *
		 * 为了避免需要锁定 VM 缓冲区（那可能会导致严重争用），经历这些复杂性
		 * 是值得的。
		 */
		if (!VM_ALL_VISIBLE(scandesc->heapRelation,
							ItemPointerGetBlockNumber(tid),
							&node->ioss_VMBuffer))
		{
			/*
			 * 糟糕，我们必须访问堆来检查可见性。
			 */
			InstrCountTuples2(node, 1);
			if (!index_fetch_heap(scandesc, node->ioss_TableSlot))
				continue;		/* 没有可见元组，尝试下一个索引条目 */

			ExecClearTuple(node->ioss_TableSlot);

			/*
			 * 此处仅支持 MVCC 快照，因此一旦找到可见条目，就不应该再需要继续沿着
			 * HOT 链跟踪。如果我们确实想允许这样做，就需要保留更多状态，以记住
			 * 下次不要调用 index_getnext_tid。
			 */
			if (scandesc->xs_heap_continue)
				elog(ERROR, "non-MVCC snapshots are not supported in index-only scans");

			/*
			 * 注意：此时我们在堆页上持有一个钉住（pin），记录在 scandesc->xs_cbuf
			 * 中。我们现在可以释放该钉住，但尚不清楚这样做是否划算。下一个索引条目
			 * 可能需要访问同一个堆页。
			 */

			tuple_from_heap = true;
		}

		/* 用来自索引的数据填充扫描元组槽 */
		StoreIndexTuple(node, slot, scandesc);

		/*
		 * 如果索引是有损的，我们必须重新检查索引过滤条件（qual）。
		 */
		if (scandesc->xs_recheck)
		{
			econtext->ecxt_scantuple = slot;
			if (!ExecQualAndReset(node->recheckqual, econtext))
			{
				/* 重检失败，因此丢弃它并循环回去获取另一个 */
				InstrCountFiltered2(node, 1);
				continue;
			}
		}

		/*
		 * 我们目前不支持重新检查 ORDER BY 距离。（原则上，如果索引能够支持检索
		 * 原始被索引的值，它也应该能够产生精确的距离计算。因此，尚不清楚在此
		 * 为重检/重排序添加代码是否值得。但如果有人尝试这样做，我们至少应该
		 * 抛出错误。）
		 */
		if (scandesc->numberOfOrderBys > 0 && scandesc->xs_recheckorderby)
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
					 errmsg("lossy distance functions are not supported in index-only scans")));

		/*
		 * 如果我们没有访问堆，则需要显式获取一个谓词锁，就像访问过堆一样。目前
		 * 我们在页级执行此操作。
		 */
		if (!tuple_from_heap)
			PredicateLockPage(scandesc->heapRelation,
							  ItemPointerGetBlockNumber(tid),
							  estate->es_snapshot);

		return slot;
	}

	/*
	 * 如果到达此处，说明索引扫描已失败（结束），因此我们已到达扫描末尾。
	 */
	return ExecClearTuple(slot);
}

/*
 * StoreIndexTuple
 * 		用索引访问方法（AM）返回的数据填充槽。
 *
 * 数据可能以 HeapTuple（xs_hitup）或 IndexTuple（xs_itup）格式提供。
 * 可以设想某个索引 AM 可能同时填充两个字段，此时我们优先选择堆格式，
 * 因为用它填充槽可能开销更低一些。
 *
 * 将来这也许会成为通用的有用功能，但目前我们在其他地方不需要它。
 */
static void
StoreIndexTuple(IndexOnlyScanState *node, TupleTableSlot *slot,
				IndexScanDesc scandesc)
{
	ExecClearTuple(slot);

	/*
	 * 我们必须使用索引 AM 构造元组时所用的 tupdesc（xs_hitupdesc 或
	 * xs_itupdesc）来拆解元组，而不是槽的 tupdesc。索引 AM 返回的 Datum
	 * 必须是二进制兼容的，但在某些罕见情况下，这些描述符可能以不同方式对齐
	 * 各个列。（实际上，B-树针对 "name" 的操作符类存储的是在最严格意义上
	 * 甚至不二进制兼容的 cstring 元组。我们在此直接处理这种情况。）
	 */
	if (scandesc->xs_hitup)
	{
		Assert(slot->tts_tupleDescriptor->natts == scandesc->xs_hitupdesc->natts);

		heap_deform_tuple(scandesc->xs_hitup, scandesc->xs_hitupdesc,
						  slot->tts_values, slot->tts_isnull);
	}
	else if (scandesc->xs_itup)
	{
		Assert(slot->tts_tupleDescriptor->natts == scandesc->xs_itupdesc->natts);

		index_deform_tuple(scandesc->xs_itup, scandesc->xs_itupdesc,
						   slot->tts_values, slot->tts_isnull);

		/*
		 * 将所有以 cstring 存储的 name 列复制回大小为 NAMEDATALEN 字节的分配
		 * 内存中。我们将此分支标记为 unlikely，因为通常 "name" 仅用于系统目录，
		 * 只有针对系统目录或某些在 name 列上建有索引的用户表运行用户查询时才会
		 * 走到这里。
		 */
		if (unlikely(node->ioss_NameCStringAttNums != NULL))
		{
			int			attcount = node->ioss_NameCStringCount;

			for (int idx = 0; idx < attcount; idx++)
			{
				int			attnum = node->ioss_NameCStringAttNums[idx];
				Name		name;

				/* 跳过空值 Datum */
				if (slot->tts_isnull[attnum])
					continue;

				/*
				 * 分配 NAMEDATALEN 字节，并将 Datum 复制到该内存中
				 */
				name = (Name) MemoryContextAlloc(node->ss.ps.ps_ExprContext->ecxt_per_tuple_memory,
												 NAMEDATALEN);

				/* 使用 namestrcpy 将所有尾随字节填零 */
				namestrcpy(name, DatumGetCString(slot->tts_values[attnum]));
				slot->tts_values[attnum] = NameGetDatum(name);
			}
		}
	}
	else
		elog(ERROR, "no data returned for index-only scan");

	ExecStoreVirtualTuple(slot);
}

/*
 * IndexOnlyRecheck -- 用于在 EvalPlanQual 中重检元组的访问方法例程
 *
 * 这种情况实际上不可能发生，因为索引无法提供 CTID，而 CTID 是任何潜在
 * EvalPlanQual 目标关系所必需的数据。如果真的发生了，EPQ 代码会传给我们
 * 错误的数据，即堆元组而不是索引元组。因此抛出错误。
 */
static bool
IndexOnlyRecheck(IndexOnlyScanState *node, TupleTableSlot *slot)
{
	elog(ERROR, "EvalPlanQual recheck is not supported in index-only scans");
	return false;				/* 让编译器保持安静 */
}

/* ----------------------------------------------------------------
 * 		ExecIndexOnlyScan(node)
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecIndexOnlyScan(PlanState *pstate)
{
	IndexOnlyScanState *node = castNode(IndexOnlyScanState, pstate);

	/*
	 * 如果我们有运行时键且它们尚未设置，现在就设置。
	 */
	if (node->ioss_NumRuntimeKeys != 0 && !node->ioss_RuntimeKeysReady)
		ExecReScan((PlanState *) node);

	return ExecScan(&node->ss,
					(ExecScanAccessMtd) IndexOnlyNext,
					(ExecScanRecheckMtd) IndexOnlyRecheck);
}

/* ----------------------------------------------------------------
 * 		ExecReScanIndexOnlyScan(node)
 *
 * 		重新计算值取决于运行时已知信息的任何扫描键的值，然后重新扫描带
 * 		索引的关系。
 *
 * 		更新扫描键以前在 ExecUpdateIndexScanKeys 中单独完成。将其集成到
 * 		ReScan 中使索引扫描与关系/通用流的重新扫描更加统一。
 * ----------------------------------------------------------------
 */
void
ExecReScanIndexOnlyScan(IndexOnlyScanState *node)
{
	/*
	 * 如果正在执行运行时键计算（即索引键值中有任何值不是简单的 Const），则
	 * 计算新的键值。但首先重置上下文，以免在扫描每个 outer 元组时泄漏内存。
	 * 注意，这假设我们在每次调用时都会重新计算全部运行时键。
	 */
	if (node->ioss_NumRuntimeKeys != 0)
	{
		ExprContext *econtext = node->ioss_RuntimeContext;

		ResetExprContext(econtext);
		ExecIndexEvalRuntimeKeys(econtext,
								 node->ioss_RuntimeKeys,
								 node->ioss_NumRuntimeKeys);
	}
	node->ioss_RuntimeKeysReady = true;

	/* 重置索引扫描 */
	if (node->ioss_ScanDesc)
		index_rescan(node->ioss_ScanDesc,
					 node->ioss_ScanKeys, node->ioss_NumScanKeys,
					 node->ioss_OrderByKeys, node->ioss_NumOrderByKeys);

	ExecScanReScan(&node->ss);
}


/* ----------------------------------------------------------------
 * 		ExecEndIndexOnlyScan
 * ----------------------------------------------------------------
 */
void
ExecEndIndexOnlyScan(IndexOnlyScanState *node)
{
	Relation	indexRelationDesc;
	IndexScanDesc indexScanDesc;

	/*
	 * 从节点提取信息
	 */
	indexRelationDesc = node->ioss_RelationDesc;
	indexScanDesc = node->ioss_ScanDesc;

	/* 如果持有 VM 缓冲区钉住，则释放它。 */
	if (node->ioss_VMBuffer != InvalidBuffer)
	{
		ReleaseBuffer(node->ioss_VMBuffer);
		node->ioss_VMBuffer = InvalidBuffer;
	}

	/*
	 * 结束并行工作进程时，将工作进程收集的统计信息复制回共享内存，以便主进程
	 * 获取并在 EXPLAIN ANALYZE 中报告
	 */
	if (node->ioss_SharedInfo != NULL && IsParallelWorker())
	{
		IndexScanInstrumentation *winstrument;

		Assert(ParallelWorkerNumber < node->ioss_SharedInfo->num_workers);
		winstrument = &node->ioss_SharedInfo->winstrument[ParallelWorkerNumber];

		/*
		 * 我们必须累加统计信息而不是执行 memcpy。当 Gather/GatherMerge 节点完成
		 * 时，它会在工作进程上执行规划器关闭逻辑。重新扫描时，它会启动新的工作
		 * 进程，这些工作进程将拥有新的 IndexOnlyScanState 和已清零的统计信息。
		 */
		winstrument->nsearches += node->ioss_Instrument->nsearches;
	}

	/*
	 * 关闭索引关系（如果我们没有打开它则是空操作）
	 */
	if (indexScanDesc)
		index_endscan(indexScanDesc);
	if (indexRelationDesc)
		index_close(indexRelationDesc, NoLock);
}

/* ----------------------------------------------------------------
 * 		ExecIndexOnlyMarkPos
 *
 * 注意：我们假设没有调用方会在尚未读取至少一个元组之前尝试设置标记。
 * 否则，ioss_ScanDesc 可能仍为 NULL。
 * ----------------------------------------------------------------
 */
void
ExecIndexOnlyMarkPos(IndexOnlyScanState *node)
{
	EState	   *estate = node->ss.ps.state;
	EPQState   *epqstate = estate->es_epq_active;

	if (epqstate != NULL)
	{
		/*
		 * 我们位于 EvalPlanQual 重检内部。如果该关系存在测试元组，那么我们根本
		 * 不应该访问索引。相反，我们需要保存并随后恢复 relsubs_done 标志的状态，
		 * 以便能够重新获取测试元组。不过，鉴于没有任何调用方会在扫描开始时设置
		 * 标记这一假设，我们只有在 relsubs_done[i] 已设置的情况下才会到达此处，
		 * 因此无需保存任何状态。
		 */
		Index		scanrelid = ((Scan *) node->ss.ps.plan)->scanrelid;

		Assert(scanrelid > 0);
		if (epqstate->relsubs_slot[scanrelid - 1] != NULL ||
			epqstate->relsubs_rowmark[scanrelid - 1] != NULL)
		{
			/* 验证上述断言 */
			if (!epqstate->relsubs_done[scanrelid - 1])
				elog(ERROR, "unexpected ExecIndexOnlyMarkPos call in EPQ recheck");
			return;
		}
	}

	index_markpos(node->ioss_ScanDesc);
}

/* ----------------------------------------------------------------
 * 		ExecIndexOnlyRestrPos
 * ----------------------------------------------------------------
 */
void
ExecIndexOnlyRestrPos(IndexOnlyScanState *node)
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
			/* 验证上述断言 */
			if (!epqstate->relsubs_done[scanrelid - 1])
				elog(ERROR, "unexpected ExecIndexOnlyRestrPos call in EPQ recheck");
			return;
		}
	}

	index_restrpos(node->ioss_ScanDesc);
}

/* ----------------------------------------------------------------
 * 		ExecInitIndexOnlyScan
 *
 * 		初始化索引扫描的状态信息、创建扫描键，并打开基关系和索引关系。
 *
 * 		注意：索引扫描有 2 组状态信息，因为我们必须同时跟踪基关系和索引
 * 		关系。
 * ----------------------------------------------------------------
 */
IndexOnlyScanState *
ExecInitIndexOnlyScan(IndexOnlyScan *node, EState *estate, int eflags)
{
	IndexOnlyScanState *indexstate;
	Relation	currentRelation;
	Relation	indexRelation;
	LOCKMODE	lockmode;
	TupleDesc	tupDesc;
	int			indnkeyatts;
	int			namecount;

	/*
	 * 创建状态结构体
	 */
	indexstate = makeNode(IndexOnlyScanState);
	indexstate->ss.ps.plan = (Plan *) node;
	indexstate->ss.ps.state = estate;
	indexstate->ss.ps.ExecProcNode = ExecIndexOnlyScan;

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
	indexstate->ss.ss_currentScanDesc = NULL;	/* 此处不进行堆扫描 */

	/*
	 * 使用规划器生成的 indextlist 构建扫描元组类型。我们使用它而不是索引的
	 * 物理元组描述符，因为后者包含存储列类型而不是原始 Datum 的类型。
	 * （无论如何，返回合适的数据是 AM 的责任。）
	 */
	tupDesc = ExecTypeFromTL(node->indextlist);
	ExecInitScanTupleSlot(estate, &indexstate->ss, tupDesc,
						  &TTSOpsVirtual,
						  0);

	/*
	 * 我们需要另一个格式适用于表 AM 的槽，以便在需要从表中获取元组以重检
	 * 可见性时使用。
	 */
	indexstate->ioss_TableSlot =
		ExecAllocTableSlot(&estate->es_tupleTable,
						   RelationGetDescr(currentRelation),
						   table_slot_callbacks(currentRelation), 0);

	/*
	 * 初始化结果类型和投影信息。该节点的目标列表将包含 varno = INDEX_VAR
	 * 的 Var，引用扫描元组。
	 */
	ExecInitResultTypeTL(&indexstate->ss.ps);
	ExecAssignScanProjectionInfoWithVarno(&indexstate->ss, INDEX_VAR);

	/*
	 * 初始化子表达式
	 *
	 * 注意：我们不初始化全部 indexorderby 表达式，只初始化与运行时键对应的
	 * 子部分（见下文）。
	 */
	indexstate->ss.ps.qual =
		ExecInitQual(node->scan.plan.qual, (PlanState *) indexstate);
	indexstate->recheckqual =
		ExecInitQual(node->recheckqual, (PlanState *) indexstate);

	/*
	 * 如果我们只是在执行 EXPLAIN（即不打算运行该计划），则在此停止。这允许
	 * 索引建议插件对包含不存在索引引用的计划执行 EXPLAIN。
	 */
	if (eflags & EXEC_FLAG_EXPLAIN_ONLY)
		return indexstate;

	/* 如有请求，设置仅索引扫描的性能统计 */
	if (estate->es_instrument)
		indexstate->ioss_Instrument = palloc0_object(IndexScanInstrumentation);

	/* 打开索引关系。 */
	lockmode = exec_rt_fetch(node->scan.scanrelid, estate)->rellockmode;
	indexRelation = index_open(node->indexid, lockmode);
	indexstate->ioss_RelationDesc = indexRelation;

	/*
	 * 初始化索引专用扫描状态
	 */
	indexstate->ioss_RuntimeKeysReady = false;
	indexstate->ioss_RuntimeKeys = NULL;
	indexstate->ioss_NumRuntimeKeys = 0;

	/*
	 * 根据索引过滤条件构建索引扫描键
	 */
	ExecIndexBuildScanKeys((PlanState *) indexstate,
						   indexRelation,
						   node->indexqual,
						   false,
						   &indexstate->ioss_ScanKeys,
						   &indexstate->ioss_NumScanKeys,
						   &indexstate->ioss_RuntimeKeys,
						   &indexstate->ioss_NumRuntimeKeys,
						   NULL,	/* 没有 ArrayKey */
						   NULL);

	/*
	 * 任何 ORDER BY 表达式都必须以相同方式转换为扫描键
	 */
	ExecIndexBuildScanKeys((PlanState *) indexstate,
						   indexRelation,
						   node->indexorderby,
						   true,
						   &indexstate->ioss_OrderByKeys,
						   &indexstate->ioss_NumOrderByKeys,
						   &indexstate->ioss_RuntimeKeys,
						   &indexstate->ioss_NumRuntimeKeys,
						   NULL,	/* 没有 ArrayKey */
						   NULL);

	/*
	 * 如果有运行时键，我们需要一个 ExprContext 来对它们求值。节点的标准
	 * 上下文不适用，因为我们希望针对每个元组重置该上下文。因此，构建另一个
	 * 与之前完全相同的上下文...
	 * -tgl 7/11/00
	 */
	if (indexstate->ioss_NumRuntimeKeys != 0)
	{
		ExprContext *stdecontext = indexstate->ss.ps.ps_ExprContext;

		ExecAssignExprContext(estate, &indexstate->ss.ps);
		indexstate->ioss_RuntimeContext = indexstate->ss.ps.ps_ExprContext;
		indexstate->ss.ps.ps_ExprContext = stdecontext;
	}
	else
	{
		indexstate->ioss_RuntimeContext = NULL;
	}

	indexstate->ioss_NameCStringAttNums = NULL;
	indnkeyatts = indexRelation->rd_index->indnkeyatts;
	namecount = 0;

	/*
	 * B-树中用于 "name" 类型的 text_ops 会导致在索引键中存储 cstring 而不是
	 * name。此处我们以通用方式检测这种情况，以防其他索引 AM 也想进行相同
	 * 优化。检查 opcintype 为 NAMEOID 且索引元组描述符为 CSTRINGOID 的操作符
	 * 类。如果发现任何此类键，则创建一个数组来标记每个键的索引属性号。
	 * StoreIndexTuple() 负责将 name Datum 复制到 NAMEDATALEN 字节的内存分配中。
	 */

	/* 首先统计此类索引键的数量 */
	for (int attnum = 0; attnum < indnkeyatts; attnum++)
	{
		if (TupleDescAttr(indexRelation->rd_att, attnum)->atttypid == CSTRINGOID &&
			indexRelation->rd_opcintype[attnum] == NAMEOID)
			namecount++;
	}

	if (namecount > 0)
	{
		int			idx = 0;

		/*
		 * 现在创建一个数组，标记需要从 cstring 转换为 name 的键的属性号。
		 */
		indexstate->ioss_NameCStringAttNums = palloc_array(AttrNumber, namecount);

		for (int attnum = 0; attnum < indnkeyatts; attnum++)
		{
			if (TupleDescAttr(indexRelation->rd_att, attnum)->atttypid == CSTRINGOID &&
				indexRelation->rd_opcintype[attnum] == NAMEOID)
				indexstate->ioss_NameCStringAttNums[idx++] = (AttrNumber) attnum;
		}
	}

	indexstate->ioss_NameCStringCount = namecount;

	/*
	 * 全部完成。
	 */
	return indexstate;
}

/* ----------------------------------------------------------------
 * 		并行仅索引扫描支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		ExecIndexOnlyScanEstimate
 *
 * 		计算并行查询 DSM 中所需的空间量，并将需求告知 pcxt->estimator。
 * ----------------------------------------------------------------
 */
void
ExecIndexOnlyScanEstimate(IndexOnlyScanState *node,
						  ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;

	node->ioss_PscanLen = index_parallelscan_estimate(node->ioss_RelationDesc,
													  node->ioss_NumScanKeys,
													  node->ioss_NumOrderByKeys,
													  estate->es_snapshot);
	shm_toc_estimate_chunk(&pcxt->estimator, node->ioss_PscanLen);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/* ----------------------------------------------------------------
 * 		ExecIndexOnlyScanInitializeDSM
 *
 * 		设置并行仅索引扫描描述符。
 * ----------------------------------------------------------------
 */
void
ExecIndexOnlyScanInitializeDSM(IndexOnlyScanState *node,
							   ParallelContext *pcxt)
{
	EState	   *estate = node->ss.ps.state;
	ParallelIndexScanDesc piscan;

	piscan = shm_toc_allocate(pcxt->toc, node->ioss_PscanLen);
	index_parallelscan_initialize(node->ss.ss_currentRelation,
								  node->ioss_RelationDesc,
								  estate->es_snapshot,
								  piscan);
	shm_toc_insert(pcxt->toc, node->ss.ps.plan->plan_node_id, piscan);

	node->ioss_ScanDesc =
		index_beginscan_parallel(node->ss.ss_currentRelation,
								 node->ioss_RelationDesc,
								 node->ioss_Instrument,
								 node->ioss_NumScanKeys,
								 node->ioss_NumOrderByKeys,
								 piscan,
								 ScanRelIsReadOnly(&node->ss) ?
								 SO_HINT_REL_READ_ONLY : SO_NONE);
	node->ioss_ScanDesc->xs_want_itup = true;
	node->ioss_VMBuffer = InvalidBuffer;

	/*
	 * 如果没有要计算的运行时键或运行时键已就绪，则直接将 scankey 传递给
	 * 索引访问方法（AM）。
	 */
	if (node->ioss_NumRuntimeKeys == 0 || node->ioss_RuntimeKeysReady)
		index_rescan(node->ioss_ScanDesc,
					 node->ioss_ScanKeys, node->ioss_NumScanKeys,
					 node->ioss_OrderByKeys, node->ioss_NumOrderByKeys);
}

/* ----------------------------------------------------------------
 * 		ExecIndexOnlyScanReInitializeDSM
 *
 * 		开始全新扫描之前重置共享状态。
 * ----------------------------------------------------------------
 */
void
ExecIndexOnlyScanReInitializeDSM(IndexOnlyScanState *node,
								 ParallelContext *pcxt)
{
	Assert(node->ss.ps.plan->parallel_aware);
	index_parallelrescan(node->ioss_ScanDesc);
}

/* ----------------------------------------------------------------
 * 		ExecIndexOnlyScanInitializeWorker
 *
 * 		从 TOC 复制相关信息到 planstate 中。
 * ----------------------------------------------------------------
 */
void
ExecIndexOnlyScanInitializeWorker(IndexOnlyScanState *node,
								  ParallelWorkerContext *pwcxt)
{
	ParallelIndexScanDesc piscan;

	piscan = shm_toc_lookup(pwcxt->toc, node->ss.ps.plan->plan_node_id, false);

	node->ioss_ScanDesc =
		index_beginscan_parallel(node->ss.ss_currentRelation,
								 node->ioss_RelationDesc,
								 node->ioss_Instrument,
								 node->ioss_NumScanKeys,
								 node->ioss_NumOrderByKeys,
								 piscan,
								 ScanRelIsReadOnly(&node->ss) ?
								 SO_HINT_REL_READ_ONLY : SO_NONE);
	node->ioss_ScanDesc->xs_want_itup = true;

	/*
	 * 如果没有要计算的运行时键或运行时键已就绪，则直接将 scankey 传递给
	 * 索引访问方法（AM）。
	 */
	if (node->ioss_NumRuntimeKeys == 0 || node->ioss_RuntimeKeysReady)
		index_rescan(node->ioss_ScanDesc,
					 node->ioss_ScanKeys, node->ioss_NumScanKeys,
					 node->ioss_OrderByKeys, node->ioss_NumOrderByKeys);
}

/*
 * 计算共享性能统计所需的空间量，并告知 pcxt->estimator。
 */
void
ExecIndexOnlyScanInstrumentEstimate(IndexOnlyScanState *node,
									ParallelContext *pcxt)
{
	Size		size;

	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	/*
	 * 此大小计算足够简单，因此我们不费事将其保存在 IndexOnlyScanState 中。
	 * 我们将在 ExecIndexOnlyScanInstrumentInitDSM() 中重新计算所需大小。
	 */
	size = add_size(offsetof(SharedIndexScanInstrumentation, winstrument),
					mul_size(pcxt->nworkers, sizeof(IndexScanInstrumentation)));
	shm_toc_estimate_chunk(&pcxt->estimator, size);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/*
 * 设置并行仅索引扫描的性能统计。
 */
void
ExecIndexOnlyScanInstrumentInitDSM(IndexOnlyScanState *node,
								   ParallelContext *pcxt)
{
	Size		size;

	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = add_size(offsetof(SharedIndexScanInstrumentation, winstrument),
					mul_size(pcxt->nworkers, sizeof(IndexScanInstrumentation)));
	node->ioss_SharedInfo =
		(SharedIndexScanInstrumentation *) shm_toc_allocate(pcxt->toc, size);

	/* 每个工作进程的区域初始必须为零 */
	memset(node->ioss_SharedInfo, 0, size);
	node->ioss_SharedInfo->num_workers = pcxt->nworkers;
	shm_toc_insert(pcxt->toc,
				   node->ss.ps.plan->plan_node_id +
				   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
				   node->ioss_SharedInfo);
}

/*
 * 查找并保存共享性能统计的位置。
 */
void
ExecIndexOnlyScanInstrumentInitWorker(IndexOnlyScanState *node,
									  ParallelWorkerContext *pwcxt)
{
	if (!node->ss.ps.instrument)
		return;

	node->ioss_SharedInfo = (SharedIndexScanInstrumentation *)
		shm_toc_lookup(pwcxt->toc,
					   node->ss.ps.plan->plan_node_id +
					   PARALLEL_KEY_SCAN_INSTRUMENT_OFFSET,
					   false);
}

/* ----------------------------------------------------------------
 * 		ExecIndexOnlyScanRetrieveInstrumentation
 *
 * 		将仅索引扫描统计信息从 DSM 传输到私有内存。
 * ----------------------------------------------------------------
 */
void
ExecIndexOnlyScanRetrieveInstrumentation(IndexOnlyScanState *node)
{
	SharedIndexScanInstrumentation *SharedInfo = node->ioss_SharedInfo;
	size_t		size;

	if (SharedInfo == NULL)
		return;

	/* 在后端本地内存中创建 SharedInfo 的副本 */
	size = offsetof(SharedIndexScanInstrumentation, winstrument) +
		SharedInfo->num_workers * sizeof(IndexScanInstrumentation);
	node->ioss_SharedInfo = palloc(size);
	memcpy(node->ioss_SharedInfo, SharedInfo, size);
}
