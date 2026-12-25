/*-------------------------------------------------------------------------
 *
 * execScan.c
 * 	  此代码为通用关系扫描提供支持。ExecScan 接收一个节点和一个函数指针，
 * 	  由该函数 "完成正确的工作" 并从关系中返回一个元组。然后 ExecScan
 * 	  负责处理繁琐的工作——检查过滤条件并适当地投影元组。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/execScan.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "executor/executor.h"
#include "executor/execScan.h"
#include "miscadmin.h"

/* ----------------------------------------------------------------
 * 		ExecScan
 *
 * 		使用指定的 'access method'（访问方法）扫描关系，并返回下一个
 * 		满足条件的元组。访问方法返回下一个元组，ExecScan() 负责根据
 * 		qual 子句检查返回的元组。
 *
 * 		还必须提供一个 'recheck method'（重检方法），它能够根据访问
 * 		方法内部实现的任何过滤条件检查关系的任意元组。
 *
 * 		前提条件：
 * 		  -- 由 AMI 维护的 "游标" 定位在上一次返回的元组上。
 *
 * 		初始状态：
 * 		  -- 指定的关系已被打开用于扫描，使 "游标" 定位在第一个满足
 * 			 条件的元组之前。
 * ----------------------------------------------------------------
 */
TupleTableSlot *
ExecScan(ScanState *node,
		 ExecScanAccessMtd accessMtd,	/* 返回元组的函数 */
		 ExecScanRecheckMtd recheckMtd)
{
	EPQState   *epqstate;
	ExprState  *qual;
	ProjectionInfo *projInfo;

	epqstate = node->ps.state->es_epq_active;
	qual = node->ps.qual;
	projInfo = node->ps.ps_ProjInfo;

	return ExecScanExtended(node,
							accessMtd,
							recheckMtd,
							epqstate,
							qual,
							projInfo);
}

/*
 * ExecAssignScanProjectionInfo
 * 		如有必要，为扫描节点设置投影信息。
 *
 * 如果请求的 tlist 与底层元组类型完全匹配，我们可以避免投影步骤。若如此，
 * 我们只需将 ps_ProjInfo 设为 NULL。注意，这种情况不仅出现在简单的
 * "SELECT * FROM ..." 中，在扫描节点上方有连接或其他处理节点的大多数情况
 * 下也会出现，因为规划器会优先生成匹配的 tlist。
 *
 * 扫描槽的描述符必须已经设置好。
 */
void
ExecAssignScanProjectionInfo(ScanState *node)
{
	Scan	   *scan = (Scan *) node->ps.plan;
	TupleDesc	tupdesc = node->ss_ScanTupleSlot->tts_tupleDescriptor;

	ExecConditionalAssignProjectionInfo(&node->ps, tupdesc, scan->scanrelid);
}

/*
 * ExecAssignScanProjectionInfoWithVarno
 * 		同上，但调用方可以指定 tlist 中 Var 预期的 varno。
 */
void
ExecAssignScanProjectionInfoWithVarno(ScanState *node, int varno)
{
	TupleDesc	tupdesc = node->ss_ScanTupleSlot->tts_tupleDescriptor;

	ExecConditionalAssignProjectionInfo(&node->ps, tupdesc, varno);
}

/*
 * ExecScanReScan
 *
 * 必须在任何使用 ExecScan() 的计划节点类型的 ReScan 函数中调用此函数。
 */
void
ExecScanReScan(ScanState *node)
{
	EState	   *estate = node->ps.state;

	/*
	 * 我们必须清空扫描元组，以便观察者（例如 execCurrent.c）能够判断此计划
	 * 节点当前未定位在任何元组上。
	 */
	ExecClearTuple(node->ss_ScanTupleSlot);

	/*
	 * 如果我们处于 EvalPlanQual 重检内部，则重新扫描 EvalPlanQual 元组。但不要
	 * 丢失被阻塞的目标关系的 "blocked" 状态。
	 */
	if (estate->es_epq_active != NULL)
	{
		EPQState   *epqstate = estate->es_epq_active;
		Index		scanrelid = ((Scan *) node->ps.plan)->scanrelid;

		if (scanrelid > 0)
			epqstate->relsubs_done[scanrelid - 1] =
				epqstate->relsubs_blocked[scanrelid - 1];
		else
		{
			Bitmapset  *relids;
			int			rtindex = -1;

			/*
			 * 如果 FDW 或自定义扫描提供程序已用扫描替换了连接，则存在多个 RTI；为
			 * 所有这些 RTI 重置 relsubs_done 标志。
			 */
			if (IsA(node->ps.plan, ForeignScan))
				relids = ((ForeignScan *) node->ps.plan)->fs_base_relids;
			else if (IsA(node->ps.plan, CustomScan))
				relids = ((CustomScan *) node->ps.plan)->custom_relids;
			else
				elog(ERROR, "unexpected scan node: %d",
					 (int) nodeTag(node->ps.plan));

			while ((rtindex = bms_next_member(relids, rtindex)) >= 0)
			{
				Assert(rtindex > 0);
				epqstate->relsubs_done[rtindex - 1] =
					epqstate->relsubs_blocked[rtindex - 1];
			}
		}
	}
}
