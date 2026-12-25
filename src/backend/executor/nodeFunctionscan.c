/*-------------------------------------------------------------------------
 *
 * nodeFunctionscan.c
 * 	  用于扫描 RangeFunction（范围表中的函数）的支撑例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeFunctionscan.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecFunctionScan		扫描函数。
 * 		ExecFunctionNext		按顺序检索下一个元组。
 * 		ExecInitFunctionScan	创建并初始化 FunctionScan 节点。
 * 		ExecEndFunctionScan		释放已分配的任何存储。
 * 		ExecReScanFunctionScan	重新扫描函数
 */
#include "postgres.h"

#include "catalog/pg_type.h"
#include "executor/nodeFunctionscan.h"
#include "funcapi.h"
#include "nodes/nodeFuncs.h"
#include "utils/memutils.h"
#include "utils/tuplestore.h"


/*
 * 每个被扫描函数的运行期数据。
 */
typedef struct FunctionScanPerFuncState
{
	SetExprState *setexpr;		/* 待求值表达式的状态 */
	TupleDesc	tupdesc;		/* 函数结果类型的描述符 */
	int			colcount;		/* 预期的结果列数 */
	Tuplestorestate *tstore;	/* 保存函数结果集 */
	int64		rowcount;		/* 结果集中的行数，若未知则为 -1 */
	TupleTableSlot *func_slot;	/* 函数结果槽（或 NULL） */
} FunctionScanPerFuncState;

static TupleTableSlot *FunctionNext(FunctionScanState *node);


/* ----------------------------------------------------------------
 * 						扫描支持
 * ----------------------------------------------------------------
 */
/* ----------------------------------------------------------------
 * 		FunctionNext
 *
 * 		这是 ExecFunctionScan 的主力函数
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
FunctionNext(FunctionScanState *node)
{
	EState	   *estate;
	ScanDirection direction;
	TupleTableSlot *scanslot;
	bool		alldone;
	int64		oldpos;
	int			funcno;
	int			att;

	/*
	 * 从 estate 和扫描状态获取信息
	 */
	estate = node->ss.ps.state;
	direction = estate->es_direction;
	scanslot = node->ss.ss_ScanTupleSlot;

	if (node->simple)
	{
		/*
		 * 针对平凡情况的快速路径：函数返回类型与扫描结果类型相同，因此我们直接将函数结果取入扫描结果槽中。也无需更新序数（ordinality）或行数计数。
		 */
		Tuplestorestate *tstore = node->funcstates[0].tstore;

		/*
		 * 如果是首次执行，从函数读取所有元组并放入 tuplestore 中。后续调用只需从 tuplestore 中获取元组。
		 */
		if (tstore == NULL)
		{
			node->funcstates[0].tstore = tstore =
				ExecMakeTableFunctionResult(node->funcstates[0].setexpr,
											node->ss.ps.ps_ExprContext,
											node->argcontext,
											node->funcstates[0].tupdesc,
											node->eflags & EXEC_FLAG_BACKWARD);

			/*
			 * 防御性处理 —— 应对函数（它可能自行构建了 tuplestore）没有将其指针留在起始位置的情况。此调用很快，因此开销不应成为问题。
			 */
			tuplestore_rescan(tstore);
		}

		/*
		 * 从 tuplestore 获取下一个元组。
		 */
		(void) tuplestore_gettupleslot(tstore,
									   ScanDirectionIsForward(direction),
									   false,
									   scanslot);
		return scanslot;
	}

	/*
	 * 在检查数据末尾之前先递增或递减序数计数器，以便我们可以越过结果的任一端恰好 1 个位置（且不超过 1 个）而不丢失正确计数。关于为何可以假定不会在数据末尾状态被重复调用，参见 PortalRunSelect。
	 */
	oldpos = node->ordinal;
	if (ScanDirectionIsForward(direction))
		node->ordinal++;
	else
		node->ordinal--;

	/*
	 * 遍历各函数的主循环。
	 *
	 * 我们将函数结果取入 func_slot（匹配函数返回类型），然后将值复制到 scanslot（匹配扫描结果类型），同时设置序数列（如有）。
	 */
	ExecClearTuple(scanslot);
	att = 0;
	alldone = true;
	for (funcno = 0; funcno < node->nfuncs; funcno++)
	{
		FunctionScanPerFuncState *fs = &node->funcstates[funcno];
		int			i;

		/*
		 * 如果是首次执行，从函数读取所有元组并放入 tuplestore 中。后续调用只需从 tuplestore 中获取元组。
		 */
		if (fs->tstore == NULL)
		{
			fs->tstore =
				ExecMakeTableFunctionResult(fs->setexpr,
											node->ss.ps.ps_ExprContext,
											node->argcontext,
											fs->tupdesc,
											node->eflags & EXEC_FLAG_BACKWARD);

			/*
			 * 防御性处理 —— 应对函数（它可能自行构建了 tuplestore）没有将其指针留在起始位置的情况。此调用很快，因此开销不应成为问题。
			 */
			tuplestore_rescan(fs->tstore);
		}

		/*
		 * 从 tuplestore 获取下一个元组。
		 *
		 * 如果我们知道该函数的行数，并且知道上次读取位置已越界，就不要尝试读取。这使得在各函数行数混合的情况下反向扫描仍能正常工作。
		 */
		if (fs->rowcount != -1 && fs->rowcount < oldpos)
			ExecClearTuple(fs->func_slot);
		else
			(void) tuplestore_gettupleslot(fs->tstore,
										   ScanDirectionIsForward(direction),
										   false,
										   fs->func_slot);

		if (TupIsNull(fs->func_slot))
		{
			/*
			 * 如果在正向扫描时该函数的数据已耗尽，则现在知道了它返回多少行。为了处理反向扫描，我们需要知道这一信息。我们存储的行数实际上是实际行数加 1，因为有时必须将 tuplestore 定位到超出末尾 1 个位置处。
			 */
			if (ScanDirectionIsForward(direction) && fs->rowcount == -1)
				fs->rowcount = node->ordinal;

			/*
			 * 用 null 填充结果列
			 */
			for (i = 0; i < fs->colcount; i++)
			{
				scanslot->tts_values[att] = (Datum) 0;
				scanslot->tts_isnull[att] = true;
				att++;
			}
		}
		else
		{
			/*
			 * 我们已获得结果，直接将其复制到结果列即可。
			 */
			slot_getallattrs(fs->func_slot);

			for (i = 0; i < fs->colcount; i++)
			{
				scanslot->tts_values[att] = fs->func_slot->tts_values[i];
				scanslot->tts_isnull[att] = fs->func_slot->tts_isnull[i];
				att++;
			}

			/*
			 * 在所有函数结果都耗尽之前我们尚未完成；在此之前用 null 填充较短的结果。
			 */
			alldone = false;
		}
	}

	/*
	 * 按规范，序数列始终位于最后。
	 */
	if (node->ordinality)
	{
		scanslot->tts_values[att] = Int64GetDatumFast(node->ordinal);
		scanslot->tts_isnull[att] = false;
	}

	/*
	 * 如果 alldone 为真，直接返回先前已清空的 scanslot。否则，完成虚拟元组的创建。
	 */
	if (!alldone)
		ExecStoreVirtualTuple(scanslot);

	return scanslot;
}

/*
 * FunctionRecheck -- 在 EvalPlanQual 中重新检查元组的访问方法例程
 */
static bool
FunctionRecheck(FunctionScanState *node, TupleTableSlot *slot)
{
	/* 无需检查 */
	return true;
}

/* ----------------------------------------------------------------
 * 		ExecFunctionScan(node)
 *
 * 		顺序扫描函数并返回下一个满足条件的元组。我们调用 ExecScan() 例程，并向其传递合适的访问方法函数。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecFunctionScan(PlanState *pstate)
{
	FunctionScanState *node = castNode(FunctionScanState, pstate);

	return ExecScan(&node->ss,
					(ExecScanAccessMtd) FunctionNext,
					(ExecScanRecheckMtd) FunctionRecheck);
}

/* ----------------------------------------------------------------
 * 		ExecInitFunctionScan
 * ----------------------------------------------------------------
 */
FunctionScanState *
ExecInitFunctionScan(FunctionScan *node, EState *estate, int eflags)
{
	FunctionScanState *scanstate;
	int			nfuncs = list_length(node->functions);
	TupleDesc	scan_tupdesc;
	int			i,
				natts;
	ListCell   *lc;

	/* 检查不支持的标志 */
	Assert(!(eflags & EXEC_FLAG_MARK));

	/*
	 * FunctionScan 不应有任何子节点。
	 */
	Assert(outerPlan(node) == NULL);
	Assert(innerPlan(node) == NULL);

	/*
	 * 为节点创建新的 ScanState
	 */
	scanstate = makeNode(FunctionScanState);
	scanstate->ss.ps.plan = (Plan *) node;
	scanstate->ss.ps.state = estate;
	scanstate->ss.ps.ExecProcNode = ExecFunctionScan;
	scanstate->eflags = eflags;

	/*
	 * 是否正在添加序数列？
	 */
	scanstate->ordinality = node->funcordinality;

	scanstate->nfuncs = nfuncs;
	if (nfuncs == 1 && !node->funcordinality)
		scanstate->simple = true;
	else
		scanstate->simple = false;

	/*
	 * 序数 0 表示 "第一行之前" 的位置。
	 *
	 * 即使不向结果添加序数列，我们也需要跟踪序数位置，以便在存在多个返回行数不同的函数时正确处理反向扫描。（不能将任何单个函数的 tuplestore 定位到超出其末尾 1 个以上的位置，因此在反向扫描时，需要知道何时再次开始将该函数纳入扫描。）
	 */
	scanstate->ordinal = 0;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &scanstate->ss.ps);

	scanstate->funcstates = palloc_array(FunctionScanPerFuncState, nfuncs);

	natts = 0;
	i = 0;
	foreach(lc, node->functions)
	{
		RangeTblFunction *rtfunc = (RangeTblFunction *) lfirst(lc);
		Node	   *funcexpr = rtfunc->funcexpr;
		int			colcount = rtfunc->funccolcount;
		FunctionScanPerFuncState *fs = &scanstate->funcstates[i];
		TupleDesc	tupdesc;

		fs->setexpr =
			ExecInitTableFunctionResult((Expr *) funcexpr,
										scanstate->ss.ps.ps_ExprContext,
										&scanstate->ss.ps);

		/*
		 * 不预先分配 tuplestore；实际调用函数时会分配。NULL 表示我们尚未调用该函数（或在重新扫描后需要再次调用它）。
		 */
		fs->tstore = NULL;
		fs->rowcount = -1;

		/*
		 * 现在构建一个 tupdesc，展示我们期望该函数返回的结果类型。如果存在 coldeflist，则以它为准（注意：如果函数的名义输出类型为 RECORD，解析器会强制要求存在 coldeflist）。否则使用 get_expr_result_type。
		 *
		 * 注意：如果函数返回命名复合类型，该类型现在可能包含比制定计划时更多或不同的列。对于这种情况和 RECORD 情况，我们都需要检查元组兼容性。ExecMakeTableFunctionResult 处理了其中一部分，而 CheckVarSlotCompatibility 提供了兜底保护。
		 */
		if (rtfunc->funccolnames != NIL)
		{
			tupdesc = BuildDescFromLists(rtfunc->funccolnames,
										 rtfunc->funccoltypes,
										 rtfunc->funccoltypmods,
										 rtfunc->funccolcollations);

			/*
			 * 对于 RECORD 结果，确保已分配 typmod。（函数应当自行完成此事，但以防它没有做，我们这里加以兜底。）
			 */
			BlessTupleDesc(tupdesc);
		}
		else
		{
			TypeFuncClass functypclass;
			Oid			funcrettype;

			functypclass = get_expr_result_type(funcexpr,
												&funcrettype,
												&tupdesc);

			if (functypclass == TYPEFUNC_COMPOSITE ||
				functypclass == TYPEFUNC_COMPOSITE_DOMAIN)
			{
				/* 复合数据类型，例如表的行类型 */
				Assert(tupdesc);
				/* 为安全起见，必须从 typcache 中复制出来 */
				tupdesc = CreateTupleDescCopy(tupdesc);
			}
			else if (functypclass == TYPEFUNC_SCALAR)
			{
				/* 基础数据类型，即标量 */
				tupdesc = CreateTemplateTupleDesc(1);
				TupleDescInitEntry(tupdesc,
								   (AttrNumber) 1,
								   NULL,	/* 这里不关心名称 */
								   funcrettype,
								   -1,
								   0);
				TupleDescInitEntryCollation(tupdesc,
											(AttrNumber) 1,
											exprCollation(funcexpr));
				TupleDescFinalize(tupdesc);
			}
			else
			{
				/* 简陋的错误消息，但解析器应该已经捕获了这种情况 */
				elog(ERROR, "function in FROM has unsupported return type");
			}
		}

		fs->tupdesc = tupdesc;
		fs->colcount = colcount;

		/*
		 * 只有在使用序数或多函数时，才需要为函数结果准备单独的槽；否则，我们直接将函数结果取入扫描槽中。
		 */
		if (!scanstate->simple)
		{
			fs->func_slot = ExecInitExtraTupleSlot(estate, fs->tupdesc,
												   &TTSOpsMinimalTuple);
		}
		else
			fs->func_slot = NULL;

		natts += colcount;
		i++;
	}

	/*
	 * 创建合并后的 TupleDesc
	 *
	 * 如果只有一个函数且没有序数，扫描结果的 tupdesc 与函数结果的 tupdesc 相同 —— 只是我们可能会在下方填入新名称，因此丢弃任何行类型标签。
	 */
	if (scanstate->simple)
	{
		scan_tupdesc = CreateTupleDescCopy(scanstate->funcstates[0].tupdesc);
		scan_tupdesc->tdtypeid = RECORDOID;
		scan_tupdesc->tdtypmod = -1;
	}
	else
	{
		AttrNumber	attno = 0;

		if (node->funcordinality)
			natts++;

		scan_tupdesc = CreateTemplateTupleDesc(natts);

		for (i = 0; i < nfuncs; i++)
		{
			TupleDesc	tupdesc = scanstate->funcstates[i].tupdesc;
			int			colcount = scanstate->funcstates[i].colcount;
			int			j;

			for (j = 1; j <= colcount; j++)
				TupleDescCopyEntry(scan_tupdesc, ++attno, tupdesc, j);
		}

		/* 如果使用序数，则在末尾添加一个类型为 "bigint" 的列 */
		if (node->funcordinality)
		{
			TupleDescInitEntry(scan_tupdesc,
							   ++attno,
							   NULL,	/* 这里不关心名称 */
							   INT8OID,
							   -1,
							   0);
		}

		TupleDescFinalize(scan_tupdesc);
		Assert(attno == natts);
	}

	/*
	 * 初始化扫描槽和类型。
	 */
	ExecInitScanTupleSlot(estate, &scanstate->ss, scan_tupdesc,
						  &TTSOpsMinimalTuple, 0);

	/*
	 * 初始化结果槽、类型和投影。
	 */
	ExecInitResultTypeTL(&scanstate->ss.ps);
	ExecAssignScanProjectionInfo(&scanstate->ss);

	/*
	 * 初始化子表达式
	 */
	scanstate->ss.ps.qual =
		ExecInitQual(node->scan.plan.qual, (PlanState *) scanstate);

	/*
	 * 创建一个供 ExecMakeTableFunctionResult 用于求值函数参数的内存上下文。我们不能使用每元组上下文，因为它重置得太频繁；但也不想将求值结果泄漏到查询生命周期上下文中。我们只需一个上下文，因为我们是逐个求值每个函数的。
	 */
	scanstate->argcontext = AllocSetContextCreate(CurrentMemoryContext,
												  "Table function arguments",
												  ALLOCSET_DEFAULT_SIZES);

	return scanstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndFunctionScan
 *
 * 		释放通过 C 例程分配的任何存储。
 * ----------------------------------------------------------------
 */
void
ExecEndFunctionScan(FunctionScanState *node)
{
	int			i;

	/*
	 * 释放槽和 tuplestore 资源
	 */
	for (i = 0; i < node->nfuncs; i++)
	{
		FunctionScanPerFuncState *fs = &node->funcstates[i];

		if (fs->tstore != NULL)
		{
			tuplestore_end(node->funcstates[i].tstore);
			fs->tstore = NULL;
		}
	}
}

/* ----------------------------------------------------------------
 * 		ExecReScanFunctionScan
 *
 * 		重新扫描关系。
 * ----------------------------------------------------------------
 */
void
ExecReScanFunctionScan(FunctionScanState *node)
{
	FunctionScan *scan = (FunctionScan *) node->ss.ps.plan;
	int			i;
	Bitmapset  *chgparam = node->ss.ps.chgParam;

	if (node->ss.ps.ps_ResultTupleSlot)
		ExecClearTuple(node->ss.ps.ps_ResultTupleSlot);
	for (i = 0; i < node->nfuncs; i++)
	{
		FunctionScanPerFuncState *fs = &node->funcstates[i];

		if (fs->func_slot)
			ExecClearTuple(fs->func_slot);
	}

	ExecScanReScan(&node->ss);

	/*
	 * 此处我们可以选择是丢弃 tuplestore（并重新计算函数输出），还是仅重新扫描它们。如果表达式包含已变更的参数，则必须重新计算；否则重新扫描即可。
	 *
	 * XXX 也许如果函数是 volatile 的，我们应该重新计算？但一般来说执行器不会据此决定其行为。
	 */
	if (chgparam)
	{
		ListCell   *lc;

		i = 0;
		foreach(lc, scan->functions)
		{
			RangeTblFunction *rtfunc = (RangeTblFunction *) lfirst(lc);

			if (bms_overlap(chgparam, rtfunc->funcparams))
			{
				if (node->funcstates[i].tstore != NULL)
				{
					tuplestore_end(node->funcstates[i].tstore);
					node->funcstates[i].tstore = NULL;
				}
				node->funcstates[i].rowcount = -1;
			}
			i++;
		}
	}

	/* 重置序数计数器 */
	node->ordinal = 0;

	/* 确保将所有剩余的 tuplestore 倒回起始位置 */
	for (i = 0; i < node->nfuncs; i++)
	{
		if (node->funcstates[i].tstore != NULL)
			tuplestore_rescan(node->funcstates[i].tstore);
	}
}
