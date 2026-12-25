/*-------------------------------------------------------------------------
 *
 * nodeNestloop.c
 * 	  支持嵌套循环连接的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeNestloop.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 	 接口例程
 * 		ExecNestLoop	 - 处理两个计划的嵌套循环连接
 * 		ExecInitNestLoop - 初始化连接
 * 		ExecEndNestLoop  - 关闭连接
 */

#include "postgres.h"

#include "executor/execdebug.h"
#include "executor/instrument.h"
#include "executor/nodeNestloop.h"
#include "miscadmin.h"


/* ----------------------------------------------------------------
 * 		ExecNestLoop(node)
 *
 * 旧注释
 * 		返回由 inner 和 outer 元组连接而成且满足过滤条件子句的元组。
 *
 * 		它扫描 inner 关系以与当前 outer 元组进行连接。
 *
 * 		如果未找到匹配项，则从 outer 关系获取下一个元组，并再次从头扫描
 * 		inner 关系以与该 outer 元组连接。
 *
 * 		如果尝试了全部剩余 outer 元组且全都无法与 inner 元组连接，则返回
 * 		NULL。
 *
 * 		如果 inner 关系中没有任何元组，同样返回 NULL。
 *
 * 		前提条件：
 * 		  -- outerTuple 包含来自 outer 关系的当前元组，而右子关系
 * 			 （inner 关系）将 "游标" 保持在上一次返回的元组处。
 * 				这通过在 outer 关系上维护扫描位置来实现。
 *
 * 		初始状态：
 * 		  -- outer 子节点和 inner 子节点都已准备好返回第一个元组。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *
ExecNestLoop(PlanState *pstate)
{
	NestLoopState *node = castNode(NestLoopState, pstate);
	NestLoop   *nl;
	PlanState  *innerPlan;
	PlanState  *outerPlan;
	TupleTableSlot *outerTupleSlot;
	TupleTableSlot *innerTupleSlot;
	ExprState  *joinqual;
	ExprState  *otherqual;
	ExprContext *econtext;
	ListCell   *lc;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 从节点获取信息
	 */
	ENL1_printf("getting info from node");

	nl = (NestLoop *) node->js.ps.plan;
	joinqual = node->js.joinqual;
	otherqual = node->js.ps.qual;
	outerPlan = outerPlanState(node);
	innerPlan = innerPlanState(node);
	econtext = node->js.ps.ps_ExprContext;

	/*
	 * 重置每元组内存上下文，以释放上一个元组周期中分配的任何表达式求值存储。
	 */
	ResetExprContext(econtext);

	/*
	 * 好了，连接所需的一切都已就绪，现在循环直到返回一个满足条件的连接元组。
	 */
	ENL1_printf("entering main loop");

	for (;;)
	{
		/*
		 * 如果我们没有 outer 元组，获取下一个并重置 inner 扫描。
		 */
		if (node->nl_NeedNewOuter)
		{
			ENL1_printf("getting new outer tuple");
			outerTupleSlot = ExecProcNode(outerPlan);

			/*
			 * 如果没有更多 outer 元组，则连接完成。
			 */
			if (TupIsNull(outerTupleSlot))
			{
				ENL1_printf("no outer tuple, ending join");
				return NULL;
			}

			ENL1_printf("saving new outer tuple information");
			econtext->ecxt_outertuple = outerTupleSlot;
			node->nl_NeedNewOuter = false;
			node->nl_MatchedOuter = false;

			/*
			 * 获取必须传递给 inner 扫描的任何 outer Var 的值，并将它们存入相应的
			 * PARAM_EXEC 槽中。
			 */
			foreach(lc, nl->nestParams)
			{
				NestLoopParam *nlp = (NestLoopParam *) lfirst(lc);
				int			paramno = nlp->paramno;
				ParamExecData *prm;

				prm = &(econtext->ecxt_param_exec_vals[paramno]);
				/* Param 值应为 OUTER_VAR 类型的 Var */
				Assert(IsA(nlp->paramval, Var));
				Assert(nlp->paramval->varno == OUTER_VAR);
				Assert(nlp->paramval->varattno > 0);
				prm->value = slot_getattr(outerTupleSlot,
										  nlp->paramval->varattno,
										  &(prm->isnull));
				/* 将参数值标记为已更改 */
				innerPlan->chgParam = bms_add_member(innerPlan->chgParam,
													 paramno);
			}

			/*
			 * 现在重新扫描 inner 计划
			 */
			ENL1_printf("rescanning inner plan");
			ExecReScan(innerPlan);
		}

		/*
		 * 我们已有一个 outerTuple，尝试获取下一个 inner 元组。
		 */
		ENL1_printf("getting new inner tuple");

		innerTupleSlot = ExecProcNode(innerPlan);
		econtext->ecxt_innertuple = innerTupleSlot;

		if (TupIsNull(innerTupleSlot))
		{
			ENL1_printf("no inner tuple, need new outer tuple");

			node->nl_NeedNewOuter = true;

			if (!node->nl_MatchedOuter &&
				(node->js.jointype == JOIN_LEFT ||
				 node->js.jointype == JOIN_ANTI))
			{
				/*
				 * 我们正在执行外连接，而此 outer 元组没有连接匹配项。生成一个 inner
				 * 元组为 NULL 的假连接元组，如果它通过了非连接过滤条件则返回它。
				 */
				econtext->ecxt_innertuple = node->nl_NullInnerTupleSlot;

				ENL1_printf("testing qualification for outer-join tuple");

				if (otherqual == NULL || ExecQual(otherqual, econtext))
				{
					/*
					 * 过滤条件已满足，因此使用 ExecProject() 投影并返回包含结果元组的槽。
					 */
					ENL1_printf("qualification succeeded, projecting tuple");

					return ExecProject(node->js.ps.ps_ProjInfo);
				}
				else
					InstrCountFiltered2(node, 1);
			}

			/*
			 * 否则直接返回循环顶部以获取新的 outer 元组。
			 */
			continue;
		}

		/*
		 * 此时我们有一对新的 inner 和 outer 元组，因此测试它们是否满足节点的
		 * 过滤条件。
		 *
		 * 只有 joinquals 决定 MatchedOuter 状态，但所有过滤条件都必须通过才能
		 * 实际返回该元组。
		 */
		ENL1_printf("testing qualification");

		if (ExecQual(joinqual, econtext))
		{
			node->nl_MatchedOuter = true;

			/* 在反连接中，我们从不返回已匹配的元组 */
			if (node->js.jointype == JOIN_ANTI)
			{
				node->nl_NeedNewOuter = true;
				continue;		/* 返回循环顶部 */
			}

			/*
			 * 如果我们只需要连接到第一个匹配的 inner 元组，则考虑返回这一个，但之后
			 * 继续处理下一个 outer 元组。
			 */
			if (node->js.single_match)
				node->nl_NeedNewOuter = true;

			if (otherqual == NULL || ExecQual(otherqual, econtext))
			{
				/*
				 * 过滤条件已满足，因此使用 ExecProject() 投影并返回包含结果元组的槽。
				 */
				ENL1_printf("qualification succeeded, projecting tuple");

				return ExecProject(node->js.ps.ps_ProjInfo);
			}
			else
				InstrCountFiltered2(node, 1);
		}
		else
			InstrCountFiltered1(node, 1);

		/*
		 * 元组未通过过滤条件，因此释放每元组内存并重试。
		 */
		ResetExprContext(econtext);

		ENL1_printf("qualification failed, looping");
	}
}

/* ----------------------------------------------------------------
 * 		ExecInitNestLoop
 * ----------------------------------------------------------------
 */
NestLoopState *
ExecInitNestLoop(NestLoop *node, EState *estate, int eflags)
{
	NestLoopState *nlstate;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	NL1_printf("ExecInitNestLoop: %s\n",
			   "initializing node");

	/*
	 * 创建状态结构体
	 */
	nlstate = makeNode(NestLoopState);
	nlstate->js.ps.plan = (Plan *) node;
	nlstate->js.ps.state = estate;
	nlstate->js.ps.ExecProcNode = ExecNestLoop;

	/*
	 * 杂项初始化
	 *
	 * 为节点创建表达式上下文
	 */
	ExecAssignExprContext(estate, &nlstate->js.ps);

	/*
	 * 初始化子节点
	 *
	 * 如果我们没有需要从 outer 传递到 inner 关系的参数，则告知 inner 子节点
	 * 低开销的重新扫描会很有用。如果我们确实有此类参数，那么 inner 子节点根本
	 * 没必要支持 REWIND，因为它总是会使用新的参数值重新扫描。
	 */
	outerPlanState(nlstate) = ExecInitNode(outerPlan(node), estate, eflags);
	if (node->nestParams == NIL)
		eflags |= EXEC_FLAG_REWIND;
	else
		eflags &= ~EXEC_FLAG_REWIND;
	innerPlanState(nlstate) = ExecInitNode(innerPlan(node), estate, eflags);

	/*
	 * 初始化结果槽、类型和投影。
	 */
	ExecInitResultTupleSlotTL(&nlstate->js.ps, &TTSOpsVirtual);
	ExecAssignProjectionInfo(&nlstate->js.ps, NULL);

	/*
	 * 初始化子表达式
	 */
	nlstate->js.ps.qual =
		ExecInitQual(node->join.plan.qual, (PlanState *) nlstate);
	nlstate->js.jointype = node->join.jointype;
	nlstate->js.joinqual =
		ExecInitQual(node->join.joinqual, (PlanState *) nlstate);

	/*
	 * 检测我们是否只需考虑第一个匹配的 inner 元组
	 */
	nlstate->js.single_match = (node->join.inner_unique ||
								node->join.jointype == JOIN_SEMI);

	/* 如有需要，为外连接设置空元组 */
	switch (node->join.jointype)
	{
		case JOIN_INNER:
		case JOIN_SEMI:
			break;
		case JOIN_LEFT:
		case JOIN_ANTI:
			nlstate->nl_NullInnerTupleSlot =
				ExecInitNullTupleSlot(estate,
									  ExecGetResultType(innerPlanState(nlstate)),
									  &TTSOpsVirtual);
			break;
		default:
			elog(ERROR, "unrecognized join type: %d",
				 (int) node->join.jointype);
	}

	/*
	 * 最后，清空当前 outer 元组。
	 */
	nlstate->nl_NeedNewOuter = true;
	nlstate->nl_MatchedOuter = false;

	NL1_printf("ExecInitNestLoop: %s\n",
			   "node initialized");

	return nlstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndNestLoop
 *
 * 		关闭扫描并释放已分配的存储
 * ----------------------------------------------------------------
 */
void
ExecEndNestLoop(NestLoopState *node)
{
	NL1_printf("ExecEndNestLoop: %s\n",
			   "ending node processing");

	/*
	 * 关闭子计划
	 */
	ExecEndNode(outerPlanState(node));
	ExecEndNode(innerPlanState(node));

	NL1_printf("ExecEndNestLoop: %s\n",
			   "node processing ended");
}

/* ----------------------------------------------------------------
 * 		ExecReScanNestLoop
 * ----------------------------------------------------------------
 */
void
ExecReScanNestLoop(NestLoopState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	/*
	 * 如果 outerPlan->chgParam 不为 NULL，则计划将由第一次 ExecProcNode 自动
	 * 重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);

	/*
	 * innerPlan 会针对每个新的 outer 元组重新扫描，绝不能在此处重新扫描，
	 * 否则当 outer Var 用作运行时键时，inner 索引扫描会出问题...
	 */

	node->nl_NeedNewOuter = true;
	node->nl_MatchedOuter = false;
}
