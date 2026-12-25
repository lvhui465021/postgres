/*-------------------------------------------------------------------------
 *
 * nodeProjectSet.c
 * 	  对包含集合返回函数的目标列表进行求值的支持
 *
 * 说明
 *
 * 		ProjectSet 节点由规划器插入，用于对目标列表中的集合返回函数求值。
 * 		保证所有集合返回函数都直接位于目标列表的顶层，即它们不会出现在
 * 		更复杂的表达式内部。如果否则会出现这种情况，规划器会添加额外的
 * 		ProjectSet 节点。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeProjectSet.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "executor/executor.h"
#include "executor/nodeProjectSet.h"
#include "miscadmin.h"
#include "nodes/nodeFuncs.h"


static TupleTableSlot *ExecProjectSRF(ProjectSetState *node, bool continuing);


/* ----------------------------------------------------------------
 * 		ExecProjectSet(node)
 *
 * 		在对目标列表（其中包含集合返回函数）求值后返回元组。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecProjectSet(PlanState *pstate)
{
	ProjectSetState *node = castNode(ProjectSetState, pstate);
	TupleTableSlot *outerTupleSlot;
	TupleTableSlot *resultSlot;
	PlanState  *outerPlan;
	ExprContext *econtext;

	CHECK_FOR_INTERRUPTS();

	econtext = node->ps.ps_ExprContext;

	/*
	 * 重置每元组上下文，以释放为先前可能已返回的元组分配的表达式求值存储空间。
	 * 请注意，SRF 参数上下文具有不同的生命周期，并在下面重置。
	 */
	ResetExprContext(econtext);

	/*
	 * 检查我们是否仍在从先前的扫描元组投影输出元组（因为投影表达式中存在集合
	 * 返回函数）。如果是，尝试再投影一个。
	 */
	if (node->pending_srf_tuples)
	{
		resultSlot = ExecProjectSRF(node, true);

		if (resultSlot != NULL)
			return resultSlot;
	}

	/*
	 * 获取另一个输入元组并从中投影 SRF。
	 */
	for (;;)
	{
		/*
		 * 重置参数上下文，以释放上一元组周期中分配的所有表达式求值存储空间。
		 * 请注意，这在我们完成从某个扫描元组投影输出元组之前不能发生，因为
		 * ValuePerCall 函数被允许为每个返回的元组引用参数。不过，如果我们在发现
		 * 某个扫描元组未产生任何行后循环回来，就应当重置它，以避免在许多连续扫描
		 * 元组均不产生行时泄漏内存。
		 */
		MemoryContextReset(node->argcontext);

		/*
		 * 从外部计划检索元组，直到没有更多元组。
		 */
		outerPlan = outerPlanState(node);
		outerTupleSlot = ExecProcNode(outerPlan);

		if (TupIsNull(outerTupleSlot))
			return NULL;

		/*
		 * 准备计算投影表达式，它们将预期以 varno OUTER 访问输入元组。
		 */
		econtext->ecxt_outertuple = outerTupleSlot;

		/* 对表达式求值 */
		resultSlot = ExecProjectSRF(node, false);

		/*
		 * 返回该元组，除非投影未产生任何行（由于空集），在这种情况下我们必须循环
		 * 回去查看是否还有更多 outerPlan 元组。
		 */
		if (resultSlot)
			return resultSlot;

		/*
		 * 当我们确实循环回去时，最好再次重置 econtext，以防 SRF 在那里泄漏了一些内存。
		 */
		ResetExprContext(econtext);
	}

	return NULL;
}

/* ----------------------------------------------------------------
 * 		ExecProjectSRF
 *
 * 		投影包含一个或多个集合返回函数的目标列表。
 *
 * 		'continuing' 指示是继续为同一输入元组投影行，还是正在投影新的输入元组。
 *
 * 		如果未产生输出元组，则返回 NULL。
 *
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecProjectSRF(ProjectSetState *node, bool continuing)
{
	TupleTableSlot *resultSlot = node->ps.ps_ResultTupleSlot;
	ExprContext *econtext = node->ps.ps_ExprContext;
	MemoryContext oldcontext;
	bool		hassrf PG_USED_FOR_ASSERTS_ONLY;
	bool		hasresult;
	int			argno;

	ExecClearTuple(resultSlot);

	/* 在每元组上下文中调用 SRF 以及普通表达式 */
	oldcontext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	/*
	 * 假定不会再产生更多元组，除非从集合返回函数遇到 ExprMultipleResult。
	 */
	node->pending_srf_tuples = false;

	hassrf = hasresult = false;
	for (argno = 0; argno < node->nelems; argno++)
	{
		Node	   *elem = node->elems[argno];
		ExprDoneCond *isdone = &node->elemdone[argno];
		Datum	   *result = &resultSlot->tts_values[argno];
		bool	   *isnull = &resultSlot->tts_isnull[argno];

		if (continuing && *isdone == ExprEndResult)
		{
			/*
			 * 如果正在继续从源元组投影输出行，则一旦 SRF 耗尽就返回 NULL。
			 */
			*result = (Datum) 0;
			*isnull = true;
			hassrf = true;
		}
		else if (IsA(elem, SetExprState))
		{
			/*
			 * 对 SRF 求值 - 可能继续先前已开始的输出。
			 */
			*result = ExecMakeFunctionResultSet((SetExprState *) elem,
												econtext, node->argcontext,
												isnull, isdone);

			if (*isdone != ExprEndResult)
				hasresult = true;
			if (*isdone == ExprMultipleResult)
				node->pending_srf_tuples = true;
			hassrf = true;
		}
		else
		{
			/* 非 SRF 的 tlist 表达式，直接正常求值。 */
			*result = ExecEvalExpr((ExprState *) elem, econtext, isnull);
			*isdone = ExprSingleResult;
		}
	}

	MemoryContextSwitchTo(oldcontext);

	/* 如果没有 SRF，则不应使用 ProjectSet */
	Assert(hassrf);

	/*
	 * 如果所有 SRF 都返回 ExprEndResult，我们认为没有产生任何行。
	 */
	if (hasresult)
	{
		ExecStoreVirtualTuple(resultSlot);
		return resultSlot;
	}

	return NULL;
}

/* ----------------------------------------------------------------
 * 		ExecInitProjectSet
 *
 * 		创建由规划器生成的 ProjectSet 节点的运行时状态信息，并初始化外部关系
 * 		（子节点）。
 * ----------------------------------------------------------------
 */
ProjectSetState *
ExecInitProjectSet(ProjectSet *node, EState *estate, int eflags)
{
	ProjectSetState *state;
	ListCell   *lc;
	int			off;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_MARK | EXEC_FLAG_BACKWARD)));

	/*
	 * 创建状态结构体
	 */
	state = makeNode(ProjectSetState);
	state->ps.plan = (Plan *) node;
	state->ps.state = estate;
	state->ps.ExecProcNode = ExecProjectSet;

	state->pending_srf_tuples = false;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &state->ps);

	/*
	 * 初始化子节点
	 */
	outerPlanState(state) = ExecInitNode(outerPlan(node), estate, eflags);

	/*
	 * 我们不使用内部计划
	 */
	Assert(innerPlan(node) == NULL);

	/*
	 * 元组表和结果类型初始化
	 */
	ExecInitResultTupleSlotTL(&state->ps, &TTSOpsVirtual);

	/* 为每个 tlist 条目的表达式状态和 SRF 是否完成状态创建工作区 */
	state->nelems = list_length(node->plan.targetlist);
	state->elems = palloc_array(Node *, state->nelems);
	state->elemdone = palloc_array(ExprDoneCond, state->nelems);

	/*
	 * 构建用于求值目标列表的表达式。这里不能使用 ExecBuildProjectionInfo，
	 * 因为它不处理 SRF。而是分别编译每个表达式，并在适用处使用
	 * ExecInitFunctionResultSet。
	 */
	off = 0;
	foreach(lc, node->plan.targetlist)
	{
		TargetEntry *te = (TargetEntry *) lfirst(lc);
		Expr	   *expr = te->expr;

		if ((IsA(expr, FuncExpr) && ((FuncExpr *) expr)->funcretset) ||
			(IsA(expr, OpExpr) && ((OpExpr *) expr)->opretset))
		{
			state->elems[off] = (Node *)
				ExecInitFunctionResultSet(expr, state->ps.ps_ExprContext,
										  &state->ps);
		}
		else
		{
			Assert(!expression_returns_set((Node *) expr));
			state->elems[off] = (Node *) ExecInitExpr(expr, &state->ps);
		}

		off++;
	}

	/* 我们不支持 ProjectSet 节点上的任何限定条件（qual） */
	Assert(node->plan.qual == NIL);

	/*
	 * 创建一个供 ExecMakeFunctionResultSet 用于求值函数参数的内存上下文。
	 * 我们不能使用每元组上下文，因为它重置得太频繁；但我们也不想将求值结果
	 * 泄漏到查询生命周期上下文中。我们为所有 tSRF 的参数使用同一个上下文，
	 * 因为它们的生命周期大致相同。
	 */
	state->argcontext = AllocSetContextCreate(CurrentMemoryContext,
											  "tSRF function arguments",
											  ALLOCSET_DEFAULT_SIZES);

	return state;
}

/* ----------------------------------------------------------------
 * 		ExecEndProjectSet
 *
 * 		释放通过 C 例程分配的存储空间
 * ----------------------------------------------------------------
 */
void
ExecEndProjectSet(ProjectSetState *node)
{
	/*
	 * 关闭子计划
	 */
	ExecEndNode(outerPlanState(node));
}

void
ExecReScanProjectSet(ProjectSetState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	/* 忘记任何未完全求值的 SRF */
	node->pending_srf_tuples = false;

	/*
	 * 如果子节点的 chgParam 不为 NULL，那么计划将在首次 ExecProcNode 时被重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}
