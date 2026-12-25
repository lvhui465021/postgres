/*-------------------------------------------------------------------------
 *
 * nodeSamplescan.c
 * 	  用于关系采样扫描（表采样）的支持例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeSamplescan.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/relscan.h"
#include "access/tableam.h"
#include "access/tsmapi.h"
#include "common/pg_prng.h"
#include "executor/executor.h"
#include "executor/nodeSamplescan.h"
#include "utils/fmgrprotos.h"
#include "utils/rel.h"

static TupleTableSlot *SampleNext(SampleScanState *node);
static void tablesample_init(SampleScanState *scanstate);
static TupleTableSlot *tablesample_getnext(SampleScanState *scanstate);

/* ----------------------------------------------------------------
 * 						扫描支持
 * ----------------------------------------------------------------
 */

/* ----------------------------------------------------------------
 * 		SampleNext
 *
 * 		这是 ExecSampleScan 的主力函数
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
SampleNext(SampleScanState *node)
{
	/*
	 * 如果这是扫描中的第一次调用，则进行初始化
	 */
	if (!node->begun)
		tablesample_init(node);

	/*
	 * 获取下一个元组，并将其存入我们的结果槽
	 */
	return tablesample_getnext(node);
}

/*
 * SampleRecheck -- 用于在 EvalPlanQual 中重检元组的访问方法例程
 */
static bool
SampleRecheck(SampleScanState *node, TupleTableSlot *slot)
{
	/*
	 * SampleScan 无需重检，因为与 SeqScan 一样，我们不向 heap_beginscan
	 * 传递任何可检查的键。
	 */
	return true;
}

/* ----------------------------------------------------------------
 * 		ExecSampleScan(node)
 *
 * 		使用采样方法扫描关系并返回下一个满足条件的元组。我们调用 ExecScan()
 * 		例程并向其传递适当的访问方法函数。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecSampleScan(PlanState *pstate)
{
	SampleScanState *node = castNode(SampleScanState, pstate);

	return ExecScan(&node->ss,
					(ExecScanAccessMtd) SampleNext,
					(ExecScanRecheckMtd) SampleRecheck);
}

/* ----------------------------------------------------------------
 * 		ExecInitSampleScan
 * ----------------------------------------------------------------
 */
SampleScanState *
ExecInitSampleScan(SampleScan *node, EState *estate, int eflags)
{
	SampleScanState *scanstate;
	TableSampleClause *tsc = node->tablesample;
	TsmRoutine *tsm;

	Assert(outerPlan(node) == NULL);
	Assert(innerPlan(node) == NULL);

	/*
	 * 创建状态结构体
	 */
	scanstate = makeNode(SampleScanState);
	scanstate->ss.ps.plan = (Plan *) node;
	scanstate->ss.ps.state = estate;
	scanstate->ss.ps.ExecProcNode = ExecSampleScan;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &scanstate->ss.ps);

	/*
	 * 打开扫描关系
	 */
	scanstate->ss.ss_currentRelation =
		ExecOpenScanRelation(estate,
							 node->scan.scanrelid,
							 eflags);

	/* 我们稍后才会设置 HeapScanDesc */
	scanstate->ss.ss_currentScanDesc = NULL;

	/* 并创建具有适当行类型的槽 */
	ExecInitScanTupleSlot(estate, &scanstate->ss,
						  RelationGetDescr(scanstate->ss.ss_currentRelation),
						  table_slot_callbacks(scanstate->ss.ss_currentRelation),
						  TTS_FLAG_OBEYS_NOT_NULL_CONSTRAINTS);

	/*
	 * 初始化结果类型和投影。
	 */
	ExecInitResultTypeTL(&scanstate->ss.ps);
	ExecAssignScanProjectionInfo(&scanstate->ss);

	/*
	 * 初始化子表达式
	 */
	scanstate->ss.ps.qual =
		ExecInitQual(node->scan.plan.qual, (PlanState *) scanstate);

	scanstate->args = ExecInitExprList(tsc->args, (PlanState *) scanstate);
	scanstate->repeatable =
		ExecInitExpr(tsc->repeatable, (PlanState *) scanstate);

	/*
	 * 如果没有 REPEATABLE 子句，则选择一个随机种子。我们希望只做一次，因为
	 * 种子在多次重新扫描间不应改变。
	 */
	if (tsc->repeatable == NULL)
		scanstate->seed = pg_prng_uint32(&pg_global_prng_state);

	/*
	 * 最后，初始化 TABLESAMPLE 方法处理器。
	 */
	tsm = GetTsmRoutine(tsc->tsmhandler);
	scanstate->tsmroutine = tsm;
	scanstate->tsm_state = NULL;

	if (tsm->InitSampleScan)
		tsm->InitSampleScan(scanstate, eflags);

	/* 我们将稍后执行 BeginSampleScan；目前还无法对参数求值 */
	scanstate->begun = false;

	return scanstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndSampleScan
 *
 * 		释放通过 C 例程分配的任何存储。
 * ----------------------------------------------------------------
 */
void
ExecEndSampleScan(SampleScanState *node)
{
	/*
	 * 告知采样函数我们已完成扫描。
	 */
	if (node->tsmroutine->EndSampleScan)
		node->tsmroutine->EndSampleScan(node);

	/*
	 * 关闭堆扫描
	 */
	if (node->ss.ss_currentScanDesc)
		table_endscan(node->ss.ss_currentScanDesc);
}

/* ----------------------------------------------------------------
 * 		ExecReScanSampleScan
 *
 * 		重新扫描关系。
 *
 * ----------------------------------------------------------------
 */
void
ExecReScanSampleScan(SampleScanState *node)
{
	/* 记住我们需要再次执行 BeginSampleScan（如果此前执行过） */
	node->begun = false;
	node->done = false;
	node->haveblock = false;
	node->donetuples = 0;

	ExecScanReScan(&node->ss);
}


/*
 * 初始化 TABLESAMPLE 方法：对参数求值并调用 BeginSampleScan。
 */
static void
tablesample_init(SampleScanState *scanstate)
{
	TsmRoutine *tsm = scanstate->tsmroutine;
	ExprContext *econtext = scanstate->ss.ps.ps_ExprContext;
	Datum	   *params;
	Datum		datum;
	bool		isnull;
	uint32		seed;
	bool		allow_sync;
	int			i;
	ListCell   *arg;

	scanstate->donetuples = 0;
	params = palloc_array(Datum, list_length(scanstate->args));

	i = 0;
	foreach(arg, scanstate->args)
	{
		ExprState  *argstate = (ExprState *) lfirst(arg);

		params[i] = ExecEvalExprSwitchContext(argstate,
											  econtext,
											  &isnull);
		if (isnull)
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_TABLESAMPLE_ARGUMENT),
					 errmsg("TABLESAMPLE parameter cannot be null")));
		i++;
	}

	if (scanstate->repeatable)
	{
		datum = ExecEvalExprSwitchContext(scanstate->repeatable,
										  econtext,
										  &isnull);
		if (isnull)
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_TABLESAMPLE_REPEAT),
					 errmsg("TABLESAMPLE REPEATABLE parameter cannot be null")));

		/*
		 * REPEATABLE 参数已由解析器强制转换为 float8。在 SQL 层面使用 float8
		 * 的原因是，无论对于习惯仅在 REPEATABLE 子句中接受整数的用户，还是对于
		 * 可能期望 REPEATABLE 像 setseed()（范围在 -1 到 1 之间的浮点数）那样
		 * 工作的用户，这都会产生符合预期的结果。
		 *
		 * 我们使用 hashfloat8() 将提供的值转换为合适的种子。出于回归测试目的，
		 * 这具有 REPEATABLE(0) 会给出与机器无关结果的便利属性。
		 */
		seed = DatumGetUInt32(DirectFunctionCall1(hashfloat8, datum));
	}
	else
	{
		/* 使用 ExecInitSampleScan 选择的种子 */
		seed = scanstate->seed;
	}

	/* 为 BeginSampleScan 可调整的参数设置默认值 */
	scanstate->use_bulkread = true;
	scanstate->use_pagemode = true;

	/* 让 tablesample 方法执行其工作 */
	tsm->BeginSampleScan(scanstate,
						 params,
						 list_length(scanstate->args),
						 seed);

	/* 如果没有 NextSampleBlock 函数，我们将使用 syncscan */
	allow_sync = (tsm->NextSampleBlock == NULL);

	/* 现在我们可以创建或重置 HeapScanDesc */
	if (scanstate->ss.ss_currentScanDesc == NULL)
	{
		scanstate->ss.ss_currentScanDesc =
			table_beginscan_sampling(scanstate->ss.ss_currentRelation,
									 scanstate->ss.ps.state->es_snapshot,
									 0, NULL,
									 scanstate->use_bulkread,
									 allow_sync,
									 scanstate->use_pagemode,
									 ScanRelIsReadOnly(&scanstate->ss) ?
									 SO_HINT_REL_READ_ONLY : SO_NONE);
	}
	else
	{
		table_rescan_set_params(scanstate->ss.ss_currentScanDesc, NULL,
								scanstate->use_bulkread,
								allow_sync,
								scanstate->use_pagemode);
	}

	pfree(params);

	/* 至此我们已完成初始化。 */
	scanstate->begun = true;
}

/*
 * 从 TABLESAMPLE 方法获取下一个元组。
 */
static TupleTableSlot *
tablesample_getnext(SampleScanState *scanstate)
{
	TableScanDesc scan = scanstate->ss.ss_currentScanDesc;
	TupleTableSlot *slot = scanstate->ss.ss_ScanTupleSlot;

	ExecClearTuple(slot);

	if (scanstate->done)
		return NULL;

	for (;;)
	{
		if (!scanstate->haveblock)
		{
			if (!table_scan_sample_next_block(scan, scanstate))
			{
				scanstate->haveblock = false;
				scanstate->done = true;

				/* 已耗尽关系 */
				return NULL;
			}

			scanstate->haveblock = true;
		}

		if (!table_scan_sample_next_tuple(scan, scanstate, slot))
		{
			/*
			 * 如果到达此处，说明我们已耗尽此页上的项，该移动到下一页了。
			 */
			scanstate->haveblock = false;
			continue;
		}

		/* 找到可见元组，返回它。 */
		break;
	}

	scanstate->donetuples++;

	return slot;
}
