/*-------------------------------------------------------------------------
 *
 * nodeLimit.c
 * 	  在适当情况下处理查询结果限制的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeLimit.c
 *
 *-------------------------------------------------------------------------
 */
/*
 * 接口例程
 * 		ExecLimit		- 提取有限范围内的元组
 * 		ExecInitLimit	- 初始化节点和子节点
 * 		ExecEndLimit	- 关闭节点和子节点
 */

#include "postgres.h"

#include "executor/executor.h"
#include "executor/nodeLimit.h"
#include "miscadmin.h"

static void recompute_limits(LimitState *node);
static int64 compute_tuples_needed(LimitState *node);


/* ----------------------------------------------------------------
 * 		ExecLimit
 *
 * 		这是一个非常简单的节点，仅对子计划返回的元组流执行 LIMIT/OFFSET
 * 		过滤。
 * ----------------------------------------------------------------
 */
static TupleTableSlot *			/* 返回：一个元组或 NULL */
ExecLimit(PlanState *pstate)
{
	LimitState *node = castNode(LimitState, pstate);
	ExprContext *econtext = node->ps.ps_ExprContext;
	ScanDirection direction;
	TupleTableSlot *slot;
	PlanState  *outerPlan;

	CHECK_FOR_INTERRUPTS();

	/*
	 * 从节点获取信息
	 */
	direction = node->ps.state->es_direction;
	outerPlan = outerPlanState(node);

	/*
	 * 主逻辑是一个简单的状态机。
	 */
	switch (node->lstate)
	{
		case LIMIT_INITIAL:

			/*
			 * 首次调用此节点，因此计算 limit/offset。（我们不能再早做了，因为来自
			 * 上层节点的参数在 ExecInitLimit 期间尚未设置。）这也会将 position
			 * 设为 0，并将状态改为 LIMIT_RESCAN。
			 */
			recompute_limits(node);

			pg_fallthrough;

		case LIMIT_RESCAN:

			/*
			 * 如果是反向扫描，直接返回 NULL 而不改变状态。
			 */
			if (!ScanDirectionIsForward(direction))
				return NULL;

			/*
			 * 检查是否为空窗口；如果是，则像空子计划一样处理。
			 */
			if (node->count <= 0 && !node->noCount)
			{
				node->lstate = LIMIT_EMPTY;
				return NULL;
			}

			/*
			 * 从子计划获取行，直到 position > offset。
			 */
			for (;;)
			{
				slot = ExecProcNode(outerPlan);
				if (TupIsNull(slot))
				{
					/*
					 * 子计划返回的元组过少，我们无法产生任何输出。
					 */
					node->lstate = LIMIT_EMPTY;
					return NULL;
				}

				/*
				 * 需要处于 limit 处的元组，以便在后续执行中进行比较以检测并列行（ties）。
				 */
				if (node->limitOption == LIMIT_OPTION_WITH_TIES &&
					node->position - node->offset == node->count - 1)
				{
					ExecCopySlot(node->last_slot, slot);
				}
				node->subSlot = slot;
				if (++node->position > node->offset)
					break;
			}

			/*
			 * 好了，我们拿到了窗口的第一个元组。
			 */
			node->lstate = LIMIT_INWINDOW;
			break;

		case LIMIT_EMPTY:

			/*
			 * 已知子计划不返回任何元组（或者一般来说，不超过 OFFSET 个元组）。因此
			 * 我们不返回任何元组。
			 */
			return NULL;

		case LIMIT_INWINDOW:
			if (ScanDirectionIsForward(direction))
			{
				/*
				 * 前向扫描，因此检查是否走出窗口末尾。在窗口末尾，行为取决于是否指定了
				 * WITH TIES：如果指定了，我们需要将状态机改为 WINDOWEND_TIES，并穿透到
				 * 该情况的代码。如果没有（未指定任何选项或指定了 ONLY），则在不推进
				 * 子计划或 position 变量的情况下返回 NULL，但改变状态机以记录已这样做。
				 *
				 * 一旦到达末尾，理想情况下我们会关闭并行资源；但那样会销毁重新扫描可能
				 * 需要的并行上下文。要做到这一点，我们需要找到一种方法向下传递有关是否
				 * 可能重新扫描的更多信息。
				 */
				if (!node->noCount &&
					node->position - node->offset >= node->count)
				{
					if (node->limitOption == LIMIT_OPTION_COUNT)
					{
						node->lstate = LIMIT_WINDOWEND;
						return NULL;
					}
					else
					{
						node->lstate = LIMIT_WINDOWEND_TIES;
						/* we'll fall through to the next case */
					}
				}
				else
				{
					/*
					 * 从子计划获取下一个元组（如有）。
					 */
					slot = ExecProcNode(outerPlan);
					if (TupIsNull(slot))
					{
						node->lstate = LIMIT_SUBPLANEOF;
						return NULL;
					}

					/*
					 * 如果启用了 WITH TIES 且这是窗口内的最后一个元组，则保存它以供后续
					 * WINDOWEND_TIES 处理使用。
					 */
					if (node->limitOption == LIMIT_OPTION_WITH_TIES &&
						node->position - node->offset == node->count - 1)
					{
						ExecCopySlot(node->last_slot, slot);
					}
					node->subSlot = slot;
					node->position++;
					break;
				}
			}
			else
			{
				/*
				 * 反向扫描，因此检查是否走出窗口开头。同上，仅在这种情况下改变状态机
				 * 状态。
				 */
				if (node->position <= node->offset + 1)
				{
					node->lstate = LIMIT_WINDOWSTART;
					return NULL;
				}

				/*
				 * 从子计划获取上一个元组；应该存在一个！
				 */
				slot = ExecProcNode(outerPlan);
				if (TupIsNull(slot))
					elog(ERROR, "LIMIT subplan failed to run backwards");
				node->subSlot = slot;
				node->position--;
				break;
			}

			Assert(node->lstate == LIMIT_WINDOWEND_TIES);
			pg_fallthrough;

		case LIMIT_WINDOWEND_TIES:
			if (ScanDirectionIsForward(direction))
			{
				/*
				 * 推进子计划，直到找到第一行 ORDER BY 路径键不同的行。
				 */
				slot = ExecProcNode(outerPlan);
				if (TupIsNull(slot))
				{
					node->lstate = LIMIT_SUBPLANEOF;
					return NULL;
				}

				/*
				 * 测试新元组与最后一个元组是否匹配。如果匹配则返回该元组。
				 */
				econtext->ecxt_innertuple = slot;
				econtext->ecxt_outertuple = node->last_slot;
				if (ExecQualAndReset(node->eqfunction, econtext))
				{
					node->subSlot = slot;
					node->position++;
				}
				else
				{
					node->lstate = LIMIT_WINDOWEND;
					return NULL;
				}
			}
			else
			{
				/*
				 * 反向扫描，因此检查是否走出窗口开头。仅改变状态机状态。
				 */
				if (node->position <= node->offset + 1)
				{
					node->lstate = LIMIT_WINDOWSTART;
					return NULL;
				}

				/*
				 * 从子计划获取上一个元组；应该存在一个！并改变状态机状态。
				 */
				slot = ExecProcNode(outerPlan);
				if (TupIsNull(slot))
					elog(ERROR, "LIMIT subplan failed to run backwards");
				node->subSlot = slot;
				node->position--;
				node->lstate = LIMIT_INWINDOW;
			}
			break;

		case LIMIT_SUBPLANEOF:
			if (ScanDirectionIsForward(direction))
				return NULL;

			/*
			 * 从子计划 EOF 回退，因此重新获取上一个元组；应该存在一个！注意上一个
			 * 元组必须位于窗口内。
			 */
			slot = ExecProcNode(outerPlan);
			if (TupIsNull(slot))
				elog(ERROR, "LIMIT subplan failed to run backwards");
			node->subSlot = slot;
			node->lstate = LIMIT_INWINDOW;
			/* position 不变，因为之前没有推进它 */
			break;

		case LIMIT_WINDOWEND:
			if (ScanDirectionIsForward(direction))
				return NULL;

			/*
			 * 我们已经多越过一个位置来检测并列行（ties），因此重新获取上一个元组；
			 * 应该存在一个！注意上一个元组必须位于窗口内。
			 */
			if (node->limitOption == LIMIT_OPTION_WITH_TIES)
			{
				slot = ExecProcNode(outerPlan);
				if (TupIsNull(slot))
					elog(ERROR, "LIMIT subplan failed to run backwards");
				node->subSlot = slot;
				node->lstate = LIMIT_INWINDOW;
			}
			else
			{
				/*
				 * 从窗口末尾回退：直接重新返回上一次从子计划获取的元组。
				 */
				slot = node->subSlot;
				node->lstate = LIMIT_INWINDOW;
				/* position 不变，因为之前没有推进它 */
			}
			break;

		case LIMIT_WINDOWSTART:
			if (!ScanDirectionIsForward(direction))
				return NULL;

			/*
			 * 回退离开窗口开头后再前进：直接重新返回上一次从子计划获取的元组。
			 */
			slot = node->subSlot;
			node->lstate = LIMIT_INWINDOW;
			/* position 不变，因为之前没有改变它 */
			break;

		default:
			elog(ERROR, "impossible LIMIT state: %d",
				 (int) node->lstate);
			slot = NULL;		/* 让编译器保持安静 */
			break;
	}

	/* 返回当前元组 */
	Assert(!TupIsNull(slot));

	return slot;
}

/*
 * 对 limit/offset 表达式求值 —— 在启动或重新扫描时完成。
 *
 * 这也是重置当前位置状态信息的便利位置。
 */
static void
recompute_limits(LimitState *node)
{
	ExprContext *econtext = node->ps.ps_ExprContext;
	Datum		val;
	bool		isNull;

	if (node->limitOffset)
	{
		val = ExecEvalExprSwitchContext(node->limitOffset,
										econtext,
										&isNull);
		/* 将 NULL offset 解释为无偏移 */
		if (isNull)
			node->offset = 0;
		else
		{
			node->offset = DatumGetInt64(val);
			if (node->offset < 0)
				ereport(ERROR,
						(errcode(ERRCODE_INVALID_ROW_COUNT_IN_RESULT_OFFSET_CLAUSE),
						 errmsg("OFFSET must not be negative")));
		}
	}
	else
	{
		/* 未提供 OFFSET */
		node->offset = 0;
	}

	if (node->limitCount)
	{
		val = ExecEvalExprSwitchContext(node->limitCount,
										econtext,
										&isNull);
		/* 将 NULL count 解释为无限制（LIMIT ALL） */
		if (isNull)
		{
			node->count = 0;
			node->noCount = true;
		}
		else
		{
			node->count = DatumGetInt64(val);
			if (node->count < 0)
				ereport(ERROR,
						(errcode(ERRCODE_INVALID_ROW_COUNT_IN_LIMIT_CLAUSE),
						 errmsg("LIMIT must not be negative")));
			node->noCount = false;
		}
	}
	else
	{
		/* 未提供 COUNT */
		node->count = 0;
		node->noCount = true;
	}

	/* 将位置重置为扫描起点 */
	node->position = 0;
	node->subSlot = NULL;

	/* 设置状态机状态 */
	node->lstate = LIMIT_RESCAN;

	/*
	 * 将限制通知子节点。注意：不要试图通过 "在 compute_tuples_needed 返回
	 * < 0 时跳过 ExecSetTupleBound" 来进行 "优化"。无论如何我们都必须更新
	 * 子节点，以防这是重新扫描且上次得到了不同的结果。
	 */
	ExecSetTupleBound(compute_tuples_needed(node), outerPlanState(node));
}

/*
 * 计算满足此 Limit 节点所需的最大元组数。如果没有可确定的限制，则返回
 * 负值。
 */
static int64
compute_tuples_needed(LimitState *node)
{
	if ((node->noCount) || (node->limitOption == LIMIT_OPTION_WITH_TIES))
		return -1;
	/* 注意：如果此处溢出，我们将返回一个负值，这是可以接受的 */
	return node->count + node->offset;
}

/* ----------------------------------------------------------------
 * 		ExecInitLimit
 *
 * 		初始化 Limit 节点状态结构和该节点的子计划。
 * ----------------------------------------------------------------
 */
LimitState *
ExecInitLimit(Limit *node, EState *estate, int eflags)
{
	LimitState *limitstate;
	Plan	   *outerPlan;

	/* 检查不支持的标志 */
	Assert(!(eflags & EXEC_FLAG_MARK));

	/*
	 * 创建状态结构体
	 */
	limitstate = makeNode(LimitState);
	limitstate->ps.plan = (Plan *) node;
	limitstate->ps.state = estate;
	limitstate->ps.ExecProcNode = ExecLimit;

	limitstate->lstate = LIMIT_INITIAL;

	/*
	 * 杂项初始化
	 *
	 * Limit 节点从不调用 ExecQual 或 ExecProject，但它们无论如何都需要一个
	 * ExprContext 来对 limit/offset 参数求值。
	 */
	ExecAssignExprContext(estate, &limitstate->ps);

	/*
	 * 初始化 outer 计划
	 */
	outerPlan = outerPlan(node);
	outerPlanState(limitstate) = ExecInitNode(outerPlan, estate, eflags);

	/*
	 * 初始化子表达式
	 */
	limitstate->limitOffset = ExecInitExpr((Expr *) node->limitOffset,
										   (PlanState *) limitstate);
	limitstate->limitCount = ExecInitExpr((Expr *) node->limitCount,
										  (PlanState *) limitstate);
	limitstate->limitOption = node->limitOption;

	/*
	 * 初始化结果类型。
	 */
	ExecInitResultTypeTL(&limitstate->ps);

	limitstate->ps.resultopsset = true;
	limitstate->ps.resultops = ExecGetResultSlotOps(outerPlanState(limitstate),
													&limitstate->ps.resultopsfixed);

	/*
	 * Limit 节点不执行投影，因此相应地初始化此节点的投影信息
	 */
	limitstate->ps.ps_ProjInfo = NULL;

	/*
	 * 初始化等值求值，以检测并列行（ties）。
	 */
	if (node->limitOption == LIMIT_OPTION_WITH_TIES)
	{
		TupleDesc	desc;
		const TupleTableSlotOps *ops;

		desc = ExecGetResultType(outerPlanState(limitstate));
		ops = ExecGetResultSlotOps(outerPlanState(limitstate), NULL);

		limitstate->last_slot = ExecInitExtraTupleSlot(estate, desc, ops);
		limitstate->eqfunction = execTuplesMatchPrepare(desc,
														node->uniqNumCols,
														node->uniqColIdx,
														node->uniqOperators,
														node->uniqCollations,
														&limitstate->ps);
	}

	return limitstate;
}

/* ----------------------------------------------------------------
 * 		ExecEndLimit
 *
 * 		关闭子计划并释放分配给此节点的资源。
 * ----------------------------------------------------------------
 */
void
ExecEndLimit(LimitState *node)
{
	ExecEndNode(outerPlanState(node));
}


void
ExecReScanLimit(LimitState *node)
{
	PlanState  *outerPlan = outerPlanState(node);

	/*
	 * 重新计算 limit/offset 以防参数发生变化，并重置状态机。我们必须在重新
	 * 扫描子节点之前执行此操作，以防子节点是我们正在向其下传参数的 Sort。
	 */
	recompute_limits(node);

	/*
	 * 如果子节点的 chgParam 不为 NULL，则计划将由第一次 ExecProcNode 重新扫描。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}
