/*-------------------------------------------------------------------------
 *
 * execProcnode.c
 * 	 包含分发函数，用于为给定节点类型调用相应的"初始化"、
 * 	 "获取元组"和"清理"例程。
 * 	 如果该节点包含子节点，那么它通常会对其子节点调用 ExecInitNode、
 * 	 ExecProcNode 或 ExecEndNode，并执行相应的处理。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/execProcnode.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 	 说明
 * 		这部分代码过去分散在三个文件中。现在全部合并到一个文件中，
 * 		以便在新增节点时更容易保持各分发例程同步。
 *
 * 	 示例
 * 		假设我们要查询鞋类部门经理的年龄以及该部门的员工人数。
 * 		于是我们有如下查询：
 *
 * 				select DEPT.no_emps, EMP.age
 * 				from DEPT, EMP
 * 				where EMP.name = DEPT.mgr and
 * 					  DEPT.name = "shoe"
 *
 * 		假设规划器给出如下计划：
 *
 * 						Nest Loop (DEPT.mgr = EMP.name)
 * 						/		\
 * 					   /		 \
 * 				   Seq Scan		Seq Scan
 * 					DEPT		  EMP
 * 				(name = "shoe")
 *
 * 		首先调用 ExecutorStart()。
 * 		它调用 InitPlan()，后者在计划根节点（即嵌套循环节点）上
 * 		调用 ExecInitNode()。
 *
 * 	  * ExecInitNode() 发现它面对的是一个嵌套循环节点，
 * 		如下方代码所示，它会调用 ExecInitNestLoop()。
 * 		最终这会对其左右子计划调用 ExecInitNode()，如此递归直到
 * 		整个计划初始化完成。ExecInitNode() 的结果是一棵与底层计划树
 * 		结构相同的计划状态树（PlanState 树）。
 *
 * 	  * 接着当 ExecutorRun() 被调用时，它会调用 ExecutePlan()，
 * 		后者在计划状态树的顶层节点上反复调用 ExecProcNode()。
 * 		每次调用时，ExecProcNode() 最终都会调用 ExecNestLoop()，
 * 		而后者又会在其子计划上调用 ExecProcNode()。
 * 		这些子计划都是顺序扫描，因此会调用 ExecSeqScan()。
 * 		ExecSeqScan() 返回的槽（slot）中可能包含元组，这些元组带有
 * 		ExecNestLoop() 用于构造其返回元组的属性。
 *
 * 	  * 最终 ExecSeqScan() 停止返回元组，嵌套循环连接结束。
 * 		最后，ExecutorEnd() 调用 ExecEndNode()，后者调用
 * 		ExecEndNestLoop()，而它又会对其子计划调用 ExecEndNode()，
 * 		最终触发 ExecEndSeqScan()。
 *
 * 		以上流程说明了执行器的工作方式：由 ExecInitNode()、
 * 		ExecProcNode() 和 ExecEndNode() 将工作分发给对应的节点
 * 		支持例程，而这些例程又可能会对其子计划递归调用这些分发函数。
 */
#include "postgres.h"

#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeAgg.h"
#include "executor/nodeAppend.h"
#include "executor/nodeBitmapAnd.h"
#include "executor/nodeBitmapHeapscan.h"
#include "executor/nodeBitmapIndexscan.h"
#include "executor/nodeBitmapOr.h"
#include "executor/nodeCtescan.h"
#include "executor/nodeCustom.h"
#include "executor/nodeForeignscan.h"
#include "executor/nodeFunctionscan.h"
#include "executor/nodeGather.h"
#include "executor/nodeGatherMerge.h"
#include "executor/nodeGroup.h"
#include "executor/nodeHash.h"
#include "executor/nodeHashjoin.h"
#include "executor/nodeIncrementalSort.h"
#include "executor/nodeIndexonlyscan.h"
#include "executor/nodeIndexscan.h"
#include "executor/nodeLimit.h"
#include "executor/nodeLockRows.h"
#include "executor/nodeMaterial.h"
#include "executor/nodeMemoize.h"
#include "executor/nodeMergeAppend.h"
#include "executor/nodeMergejoin.h"
#include "executor/nodeModifyTable.h"
#include "executor/nodeNamedtuplestorescan.h"
#include "executor/nodeNestloop.h"
#include "executor/nodeProjectSet.h"
#include "executor/nodeRecursiveunion.h"
#include "executor/nodeResult.h"
#include "executor/nodeSamplescan.h"
#include "executor/nodeSeqscan.h"
#include "executor/nodeSetOp.h"
#include "executor/nodeSort.h"
#include "executor/nodeSubplan.h"
#include "executor/nodeSubqueryscan.h"
#include "executor/nodeTableFuncscan.h"
#include "executor/nodeTidrangescan.h"
#include "executor/nodeTidscan.h"
#include "executor/nodeUnique.h"
#include "executor/nodeValuesscan.h"
#include "executor/nodeWindowAgg.h"
#include "executor/nodeWorktablescan.h"
#include "miscadmin.h"
#include "nodes/nodeFuncs.h"

static TupleTableSlot *ExecProcNodeFirst(PlanState *node);
static bool ExecShutdownNode_walker(PlanState *node, void *context);


/* ------------------------------------------------------------------------
 * 		ExecInitNode
 *
 * 		递归初始化以 'node' 为根的计划树中的所有节点。
 *
 * 		输入：
 * 		  'node' 是查询规划器生成的计划中的当前节点
 * 		  'estate' 是该计划树共享的执行状态
 * 		  'eflags' 是 executor.h 中描述的标志位按位或
 *
 * 		返回与给定 Plan 节点对应的 PlanState 节点。
 * ------------------------------------------------------------------------
 */
PlanState *
ExecInitNode(Plan *node, EState *estate, int eflags)
{
	PlanState  *result;
	List	   *subps;
	ListCell   *l;

	/*
	 * 到达树中叶子节点的末尾时不做任何操作。
	 */
	if (node == NULL)
		return NULL;

	/*
	 * 确保有足够的可用栈空间。除了在 ExecProcNode() 中（经由
	 * ExecProcNodeFirst()）检查外，此处也必须检查，以确保在初始化
	 * 节点树时不会发生栈溢出。
	 */
	check_stack_depth();

	switch (nodeTag(node))
	{
			/*
			 * 控制节点
			 */
		case T_Result:
			result = (PlanState *) ExecInitResult((Result *) node,
												  estate, eflags);
			break;

		case T_ProjectSet:
			result = (PlanState *) ExecInitProjectSet((ProjectSet *) node,
													  estate, eflags);
			break;

		case T_ModifyTable:
			result = (PlanState *) ExecInitModifyTable((ModifyTable *) node,
													   estate, eflags);
			break;

		case T_Append:
			result = (PlanState *) ExecInitAppend((Append *) node,
												  estate, eflags);
			break;

		case T_MergeAppend:
			result = (PlanState *) ExecInitMergeAppend((MergeAppend *) node,
													   estate, eflags);
			break;

		case T_RecursiveUnion:
			result = (PlanState *) ExecInitRecursiveUnion((RecursiveUnion *) node,
														  estate, eflags);
			break;

		case T_BitmapAnd:
			result = (PlanState *) ExecInitBitmapAnd((BitmapAnd *) node,
													 estate, eflags);
			break;

		case T_BitmapOr:
			result = (PlanState *) ExecInitBitmapOr((BitmapOr *) node,
													estate, eflags);
			break;

			/*
			 * 扫描节点
			 */
		case T_SeqScan:
			result = (PlanState *) ExecInitSeqScan((SeqScan *) node,
												   estate, eflags);
			break;

		case T_SampleScan:
			result = (PlanState *) ExecInitSampleScan((SampleScan *) node,
													  estate, eflags);
			break;

		case T_IndexScan:
			result = (PlanState *) ExecInitIndexScan((IndexScan *) node,
													 estate, eflags);
			break;

		case T_IndexOnlyScan:
			result = (PlanState *) ExecInitIndexOnlyScan((IndexOnlyScan *) node,
														 estate, eflags);
			break;

		case T_BitmapIndexScan:
			result = (PlanState *) ExecInitBitmapIndexScan((BitmapIndexScan *) node,
														   estate, eflags);
			break;

		case T_BitmapHeapScan:
			result = (PlanState *) ExecInitBitmapHeapScan((BitmapHeapScan *) node,
														  estate, eflags);
			break;

		case T_TidScan:
			result = (PlanState *) ExecInitTidScan((TidScan *) node,
												   estate, eflags);
			break;

		case T_TidRangeScan:
			result = (PlanState *) ExecInitTidRangeScan((TidRangeScan *) node,
														estate, eflags);
			break;

		case T_SubqueryScan:
			result = (PlanState *) ExecInitSubqueryScan((SubqueryScan *) node,
														estate, eflags);
			break;

		case T_FunctionScan:
			result = (PlanState *) ExecInitFunctionScan((FunctionScan *) node,
														estate, eflags);
			break;

		case T_TableFuncScan:
			result = (PlanState *) ExecInitTableFuncScan((TableFuncScan *) node,
														 estate, eflags);
			break;

		case T_ValuesScan:
			result = (PlanState *) ExecInitValuesScan((ValuesScan *) node,
													  estate, eflags);
			break;

		case T_CteScan:
			result = (PlanState *) ExecInitCteScan((CteScan *) node,
												   estate, eflags);
			break;

		case T_NamedTuplestoreScan:
			result = (PlanState *) ExecInitNamedTuplestoreScan((NamedTuplestoreScan *) node,
															   estate, eflags);
			break;

		case T_WorkTableScan:
			result = (PlanState *) ExecInitWorkTableScan((WorkTableScan *) node,
														 estate, eflags);
			break;

		case T_ForeignScan:
			result = (PlanState *) ExecInitForeignScan((ForeignScan *) node,
													   estate, eflags);
			break;

		case T_CustomScan:
			result = (PlanState *) ExecInitCustomScan((CustomScan *) node,
													  estate, eflags);
			break;

			/*
			 * 连接节点
			 */
		case T_NestLoop:
			result = (PlanState *) ExecInitNestLoop((NestLoop *) node,
													estate, eflags);
			break;

		case T_MergeJoin:
			result = (PlanState *) ExecInitMergeJoin((MergeJoin *) node,
													 estate, eflags);
			break;

		case T_HashJoin:
			result = (PlanState *) ExecInitHashJoin((HashJoin *) node,
													estate, eflags);
			break;

			/*
			 * 物化节点
			 */
		case T_Material:
			result = (PlanState *) ExecInitMaterial((Material *) node,
													estate, eflags);
			break;

		case T_Sort:
			result = (PlanState *) ExecInitSort((Sort *) node,
												estate, eflags);
			break;

		case T_IncrementalSort:
			result = (PlanState *) ExecInitIncrementalSort((IncrementalSort *) node,
														   estate, eflags);
			break;

		case T_Memoize:
			result = (PlanState *) ExecInitMemoize((Memoize *) node, estate,
												   eflags);
			break;

		case T_Group:
			result = (PlanState *) ExecInitGroup((Group *) node,
												 estate, eflags);
			break;

		case T_Agg:
			result = (PlanState *) ExecInitAgg((Agg *) node,
											   estate, eflags);
			break;

		case T_WindowAgg:
			result = (PlanState *) ExecInitWindowAgg((WindowAgg *) node,
													 estate, eflags);
			break;

		case T_Unique:
			result = (PlanState *) ExecInitUnique((Unique *) node,
												  estate, eflags);
			break;

		case T_Gather:
			result = (PlanState *) ExecInitGather((Gather *) node,
												  estate, eflags);
			break;

		case T_GatherMerge:
			result = (PlanState *) ExecInitGatherMerge((GatherMerge *) node,
													   estate, eflags);
			break;

		case T_Hash:
			result = (PlanState *) ExecInitHash((Hash *) node,
												estate, eflags);
			break;

		case T_SetOp:
			result = (PlanState *) ExecInitSetOp((SetOp *) node,
												 estate, eflags);
			break;

		case T_LockRows:
			result = (PlanState *) ExecInitLockRows((LockRows *) node,
													estate, eflags);
			break;

		case T_Limit:
			result = (PlanState *) ExecInitLimit((Limit *) node,
												 estate, eflags);
			break;

		default:
			elog(ERROR, "unrecognized node type: %d", (int) nodeTag(node));
			result = NULL;		/* 避免编译器产生警告 */
			break;
	}

	ExecSetExecProcNode(result, result->ExecProcNode);

	/*
	 * 初始化此节点中存在的任何 initPlan。规划器已经将它们放入了一个
	 * 单独的列表中供我们使用。
	 *
	 * initPlan 的典型特征是没有参数，因此我们不需要对它们求值
	 * （这与 ExecInitSubPlanExpr() 不同）。
	 */
	subps = NIL;
	foreach(l, node->initPlan)
	{
		SubPlan    *subplan = (SubPlan *) lfirst(l);
		SubPlanState *sstate;

		Assert(IsA(subplan, SubPlan));
		Assert(subplan->args == NIL);
		sstate = ExecInitSubPlan(subplan, result);
		subps = lappend(subps, sstate);
	}
	result->initPlan = subps;

	/* 如果请求了插桩统计（instrumentation），则为此节点设置它 */
	if (estate->es_instrument)
		result->instrument = InstrAllocNode(estate->es_instrument,
											result->async_capable);

	return result;
}


/*
 * 如果某个节点希望在 ExecInitNode() 完成后更改其 ExecProcNode 函数，
 * 应当使用此函数。这样可以重新安装任何包装函数，而无需该节点了解
 * 其内部实现机制。
 */
void
ExecSetExecProcNode(PlanState *node, ExecProcNodeMtd function)
{
	/*
	 * 在 ExecProcNode 回调外添加一个包装器，用于在首次执行时检查栈深度，
	 * 并视情况添加插桩统计包装器。如果在执行已经开始后再更改回调，
	 * 这会导致多余地执行一次 ExecProcNodeFirst，但似乎没有问题。
	 */
	node->ExecProcNodeReal = function;
	node->ExecProcNode = ExecProcNodeFirst;
}


/*
 * ExecProcNode 包装器：在调用相应的节点方法（可能经由插桩统计包装器）
 * 之前执行一些一次性检查。
 */
static TupleTableSlot *
ExecProcNodeFirst(PlanState *node)
{
	/*
	 * 在节点首次执行时执行栈深度检查。我们只在第一次这样做，因为事实
	 * 证明在一些常见架构（如 x86）上该检查开销并不小。这依赖于如下
	 * 假设：对给定计划节点的 ExecProcNode 调用总是发生在大致相同的栈深度。
	 */
	check_stack_depth();

	/*
	 * 如果需要插桩统计，则将包装器替换为仅执行插桩统计的版本。否则
	 * 我们可以省去所有包装器，让 ExecProcNode() 从此以后直接调用相关函数。
	 */
	if (node->instrument)
		node->ExecProcNode = ExecProcNodeInstr;
	else
		node->ExecProcNode = node->ExecProcNodeReal;

	return node->ExecProcNode(node);
}



/* ----------------------------------------------------------------
 * 		MultiExecProcNode
 *
 * 		执行不返回单个元组的节点（它可能返回哈希表、位图等）。
 * 		调用者应当检查是否拿到了预期类型的 Node。
 *
 * 这与 ExecProcNode 的职责基本相同，但不调用 InstrStartNode/InstrStopNode
 * （主要因为无法得知要统计多少个返回元组）。每个节点各自的函数必须
 * 自行提供插桩统计支持。
 * ----------------------------------------------------------------
 */
Node *
MultiExecProcNode(PlanState *node)
{
	Node	   *result;

	check_stack_depth();

	CHECK_FOR_INTERRUPTS();

	if (node->chgParam != NULL) /* 某些参数发生了变化 */
		ExecReScan(node);		/* 交给 ReScan 处理 */

	switch (nodeTag(node))
	{
			/*
			 * 这里只列出实际支持 multiexec 的节点类型
			 */

		case T_HashState:
			result = MultiExecHash((HashState *) node);
			break;

		case T_BitmapIndexScanState:
			result = MultiExecBitmapIndexScan((BitmapIndexScanState *) node);
			break;

		case T_BitmapAndState:
			result = MultiExecBitmapAnd((BitmapAndState *) node);
			break;

		case T_BitmapOrState:
			result = MultiExecBitmapOr((BitmapOrState *) node);
			break;

		default:
			elog(ERROR, "unrecognized node type: %d", (int) nodeTag(node));
			result = NULL;
			break;
	}

	return result;
}


/* ----------------------------------------------------------------
 * 		ExecEndNode
 *
 * 		递归清理以 'node' 为根的计划树中的所有节点。
 *
 * 		此操作完成后，查询计划将无法再继续处理。仅应在查询计划
 * 		完全执行完毕后调用此函数。
 * ----------------------------------------------------------------
 */
void
ExecEndNode(PlanState *node)
{
	/*
	 * 到达树中叶子节点的末尾时不做任何操作。
	 */
	if (node == NULL)
		return;

	/*
	 * 确保有足够的可用栈空间。除了在 ExecProcNode() 中（经由
	 * ExecProcNodeFirst()）检查外，此处也必须检查，因为并不保证所有
	 * 节点都会执行到 ExecProcNode()。
	 */
	check_stack_depth();

	if (node->chgParam != NULL)
	{
		bms_free(node->chgParam);
		node->chgParam = NULL;
	}

	switch (nodeTag(node))
	{
			/*
			 * 控制节点
			 */
		case T_ResultState:
			ExecEndResult((ResultState *) node);
			break;

		case T_ProjectSetState:
			ExecEndProjectSet((ProjectSetState *) node);
			break;

		case T_ModifyTableState:
			ExecEndModifyTable((ModifyTableState *) node);
			break;

		case T_AppendState:
			ExecEndAppend((AppendState *) node);
			break;

		case T_MergeAppendState:
			ExecEndMergeAppend((MergeAppendState *) node);
			break;

		case T_RecursiveUnionState:
			ExecEndRecursiveUnion((RecursiveUnionState *) node);
			break;

		case T_BitmapAndState:
			ExecEndBitmapAnd((BitmapAndState *) node);
			break;

		case T_BitmapOrState:
			ExecEndBitmapOr((BitmapOrState *) node);
			break;

			/*
			 * 扫描节点
			 */
		case T_SeqScanState:
			ExecEndSeqScan((SeqScanState *) node);
			break;

		case T_SampleScanState:
			ExecEndSampleScan((SampleScanState *) node);
			break;

		case T_GatherState:
			ExecEndGather((GatherState *) node);
			break;

		case T_GatherMergeState:
			ExecEndGatherMerge((GatherMergeState *) node);
			break;

		case T_IndexScanState:
			ExecEndIndexScan((IndexScanState *) node);
			break;

		case T_IndexOnlyScanState:
			ExecEndIndexOnlyScan((IndexOnlyScanState *) node);
			break;

		case T_BitmapIndexScanState:
			ExecEndBitmapIndexScan((BitmapIndexScanState *) node);
			break;

		case T_BitmapHeapScanState:
			ExecEndBitmapHeapScan((BitmapHeapScanState *) node);
			break;

		case T_TidScanState:
			ExecEndTidScan((TidScanState *) node);
			break;

		case T_TidRangeScanState:
			ExecEndTidRangeScan((TidRangeScanState *) node);
			break;

		case T_SubqueryScanState:
			ExecEndSubqueryScan((SubqueryScanState *) node);
			break;

		case T_FunctionScanState:
			ExecEndFunctionScan((FunctionScanState *) node);
			break;

		case T_TableFuncScanState:
			ExecEndTableFuncScan((TableFuncScanState *) node);
			break;

		case T_CteScanState:
			ExecEndCteScan((CteScanState *) node);
			break;

		case T_ForeignScanState:
			ExecEndForeignScan((ForeignScanState *) node);
			break;

		case T_CustomScanState:
			ExecEndCustomScan((CustomScanState *) node);
			break;

			/*
			 * 连接节点
			 */
		case T_NestLoopState:
			ExecEndNestLoop((NestLoopState *) node);
			break;

		case T_MergeJoinState:
			ExecEndMergeJoin((MergeJoinState *) node);
			break;

		case T_HashJoinState:
			ExecEndHashJoin((HashJoinState *) node);
			break;

			/*
			 * 物化节点
			 */
		case T_MaterialState:
			ExecEndMaterial((MaterialState *) node);
			break;

		case T_SortState:
			ExecEndSort((SortState *) node);
			break;

		case T_IncrementalSortState:
			ExecEndIncrementalSort((IncrementalSortState *) node);
			break;

		case T_MemoizeState:
			ExecEndMemoize((MemoizeState *) node);
			break;

		case T_GroupState:
			ExecEndGroup((GroupState *) node);
			break;

		case T_AggState:
			ExecEndAgg((AggState *) node);
			break;

		case T_WindowAggState:
			ExecEndWindowAgg((WindowAggState *) node);
			break;

		case T_UniqueState:
			ExecEndUnique((UniqueState *) node);
			break;

		case T_HashState:
			ExecEndHash((HashState *) node);
			break;

		case T_SetOpState:
			ExecEndSetOp((SetOpState *) node);
			break;

		case T_LockRowsState:
			ExecEndLockRows((LockRowsState *) node);
			break;

		case T_LimitState:
			ExecEndLimit((LimitState *) node);
			break;

			/* 这些节点无需清理操作。 */
		case T_ValuesScanState:
		case T_NamedTuplestoreScanState:
		case T_WorkTableScanState:
			break;

		default:
			elog(ERROR, "unrecognized node type: %d", (int) nodeTag(node));
			break;
	}
}

/*
 * ExecShutdownNode
 *
 * 给执行节点一个机会来停止异步资源消耗，并释放仍持有的任何资源。
 */
void
ExecShutdownNode(PlanState *node)
{
	(void) ExecShutdownNode_walker(node, NULL);
}

static bool
ExecShutdownNode_walker(PlanState *node, void *context)
{
	if (node == NULL)
		return false;

	check_stack_depth();

	/*
	 * 在关闭节点时将其视为正在运行，但仅当它至少已经运行过一次时才这样做。
	 * 我们不预期节点关闭期间会有太多 CPU 消耗，但在 Gather 或 Gather Merge
	 * 的情况下，我们可能在此阶段关闭工作进程。如果是这样，它们的缓冲区使用
	 * 情况会在此刻传播到 pgBufferUsage 中，我们希望确保将其归入 Gather 节点。
	 * 如果该节点从未执行过，则跳过此操作，以避免错误地让它看起来好像执行过。
	 */
	if (node->instrument && node->instrument->running)
		InstrStartNode(node->instrument);

	planstate_tree_walker(node, ExecShutdownNode_walker, context);

	switch (nodeTag(node))
	{
		case T_GatherState:
			ExecShutdownGather((GatherState *) node);
			break;
		case T_ForeignScanState:
			ExecShutdownForeignScan((ForeignScanState *) node);
			break;
		case T_CustomScanState:
			ExecShutdownCustomScan((CustomScanState *) node);
			break;
		case T_GatherMergeState:
			ExecShutdownGatherMerge((GatherMergeState *) node);
			break;
		case T_HashState:
			ExecShutdownHash((HashState *) node);
			break;
		case T_HashJoinState:
			ExecShutdownHashJoin((HashJoinState *) node);
			break;
		default:
			break;
	}

	/* 如果上面启动了该节点，则在此停止它，并报告 0 个元组。 */
	if (node->instrument && node->instrument->running)
		InstrStopNode(node->instrument, 0);

	return false;
}

/*
 * ExecSetTupleBound
 *
 * 为 PlanState 节点设置元组数量上限。这使子计划节点能够基于如下信息
 * 进行优化：其父节点最多只会请求这么多个元组。节点的元组上限只能在
 * 两次扫描之间更改（即在节点初始化之后，或在调用 ExecReScan 之前）。
 *
 * 任何负的 tuples_needed 值都表示"无限制"，当某个节点完全没有调用
 * 此函数时，这也应作为默认假设。
 *
 * 注意：如果在计划树上重复调用此函数，每次都必须使用新的上限更新
 * 完全相同的一组节点；请小心确保此处只测试不会变化的条件。
 */
void
ExecSetTupleBound(int64 tuples_needed, PlanState *child_node)
{
	/*
	 * 由于此函数会递归，原则上应当在这里检查栈深度。但在实践中这可能
	 * 没有必要，因为更早的节点初始化树遍历肯定已经消耗了更多的栈空间。
	 */

	if (IsA(child_node, SortState))
	{
		/*
		 * 如果是 Sort 节点，通知它可以使用有界排序。
		 *
		 * 注意：nodeSort.c 有责任对这些参数的变化做出正确响应。如果将来
		 * 重构此处代码，最好能将此通知机制与参数变更机制整合起来。
		 */
		SortState  *sortState = (SortState *) child_node;

		if (tuples_needed < 0)
		{
			/* 确保在重新扫描时根据需要重置该标志 */
			sortState->bounded = false;
		}
		else
		{
			sortState->bounded = true;
			sortState->bound = tuples_needed;
		}
	}
	else if (IsA(child_node, IncrementalSortState))
	{
		/*
		 * 如果是 IncrementalSort 节点，通知它可以使用有界排序。
		 *
		 * 注意：nodeIncrementalSort.c 有责任对这些参数的变化做出正确响应。
		 * 如果将来重构此处代码，最好能将此通知机制与参数变更机制整合起来。
		 */
		IncrementalSortState *sortState = (IncrementalSortState *) child_node;

		if (tuples_needed < 0)
		{
			/* 确保在重新扫描时根据需要重置该标志 */
			sortState->bounded = false;
		}
		else
		{
			sortState->bounded = true;
			sortState->bound = tuples_needed;
		}
	}
	else if (IsA(child_node, AppendState))
	{
		/*
		 * 如果是 Append，我们可以将该上限应用到 Append 的任何子节点上，
		 * 因为 Append 从任何一个输入中肯定不需要读取超过该数量的元组。
		 */
		AppendState *aState = (AppendState *) child_node;
		int			i;

		for (i = 0; i < aState->as_nplans; i++)
			ExecSetTupleBound(tuples_needed, aState->appendplans[i]);
	}
	else if (IsA(child_node, MergeAppendState))
	{
		/*
		 * 如果是 MergeAppend，我们可以将该上限应用到 MergeAppend 的任何子节点上，
		 * 因为 MergeAppend 从任何一个输入中肯定不需要读取超过该数量的元组。
		 */
		MergeAppendState *maState = (MergeAppendState *) child_node;
		int			i;

		for (i = 0; i < maState->ms_nplans; i++)
			ExecSetTupleBound(tuples_needed, maState->mergeplans[i]);
	}
	else if (IsA(child_node, ResultState))
	{
		/*
		 * 类似地，对于做投影的 Result，我们可以将该上限应用到其子节点上。
		 *
		 * 如果 Result 支持过滤条件（qual）检查，那么看到 qual 时我们就必须放弃。
		 * 注意，存在 resconstantqual 并非障碍：如果该条件为真，则没有任何影响；
		 * 而如果该条件为假，本来也不会向 Result 的子节点请求任何行。
		 */
		if (outerPlanState(child_node))
			ExecSetTupleBound(tuples_needed, outerPlanState(child_node));
	}
	else if (IsA(child_node, SubqueryScanState))
	{
		/*
		 * 我们也可以穿过 SubqueryScan 向下传递，但仅当它没有过滤条件（qual）时
		 * （否则它可能会丢弃行）。
		 */
		SubqueryScanState *subqueryState = (SubqueryScanState *) child_node;

		if (subqueryState->ss.ps.qual == NULL)
			ExecSetTupleBound(tuples_needed, subqueryState->subplan);
	}
	else if (IsA(child_node, GatherState))
	{
		/*
		 * Gather 节点可以将该上限传播给其工作进程。与 MergeAppend 一样，
		 * 没有任何一个工作进程可能需要返回比 Gather 自身所需更多的元组。
		 *
		 * 注意：与 Sort 一样，Gather 节点负责对这一参数的变化做出正确响应。
		 */
		GatherState *gstate = (GatherState *) child_node;

		gstate->tuples_needed = tuples_needed;

		/* 同时将上限向下传递给我们自己的子计划副本 */
		ExecSetTupleBound(tuples_needed, outerPlanState(child_node));
	}
	else if (IsA(child_node, GatherMergeState))
	{
		/* 注释与 Gather 相同 */
		GatherMergeState *gstate = (GatherMergeState *) child_node;

		gstate->tuples_needed = tuples_needed;

		ExecSetTupleBound(tuples_needed, outerPlanState(child_node));
	}

	/*
	 * 原则上，我们可以穿过任何确定不会丢弃或合并输入行的计划节点类型向下传递；
	 * 但一旦遇到可能执行此类操作的节点，就不能再继续传播上限。目前尚不清楚
	 * 此处是否还有其他值得检查的情况。
	 */
}
