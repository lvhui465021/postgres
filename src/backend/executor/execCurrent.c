/*-------------------------------------------------------------------------
 *
 * execCurrent.c
 * 	  WHERE CURRENT OF 游标的执行器支持
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *	src/backend/executor/execCurrent.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/genam.h"
#include "access/relscan.h"
#include "access/sysattr.h"
#include "catalog/pg_type.h"
#include "executor/executor.h"
#include "utils/builtins.h"
#include "utils/lsyscache.h"
#include "utils/portal.h"
#include "utils/rel.h"


static char *fetch_cursor_param_value(ExprContext *econtext, int paramId);
static ScanState *search_plan_tree(PlanState *node, Oid table_oid,
								   bool *pending_rescan);


/*
 * execCurrentOf
 *
 * 给定一个 CURRENT OF 表达式以及某张表的 OID，确定该表中当前正由
 * CURRENT OF 所指名游标扫描的行，并将该行的 TID 返回到 *current_tid 中。
 *
 * 如果成功确定了行，则返回 true。如果游标对该表有效但当前并未扫描该表的
 * 某一行（这在继承场景下是合法情况），则返回 false。如果游标不是指定表的
 * 有效可更新扫描，则报错。
 */
bool
execCurrentOf(CurrentOfExpr *cexpr,
			  ExprContext *econtext,
			  Oid table_oid,
			  ItemPointer current_tid)
{
	char	   *cursor_name;
	char	   *table_name;
	Portal		portal;
	QueryDesc  *queryDesc;

	/* 获取游标名 --- 可能需要查找参数引用 */
	if (cexpr->cursor_name)
		cursor_name = cexpr->cursor_name;
	else
		cursor_name = fetch_cursor_param_value(econtext, cexpr->cursor_param);

	/* 获取表名，以便可能在错误消息中使用 */
	table_name = get_rel_name(table_oid);
	if (table_name == NULL)
		elog(ERROR, "cache lookup failed for relation %u", table_oid);

	/* 查找游标对应的 portal */
	portal = GetPortalByName(cursor_name);
	if (!PortalIsValid(portal))
		ereport(ERROR,
				(errcode(ERRCODE_UNDEFINED_CURSOR),
				 errmsg("cursor \"%s\" does not exist", cursor_name)));

	/*
	 * 我们必须留意非 SELECT 查询以及已保持（held）的游标，
	 * 这两者的 queryDesc 都可能为空。
	 */
	if (portal->strategy != PORTAL_ONE_SELECT)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_CURSOR_STATE),
				 errmsg("cursor \"%s\" is not a SELECT query",
						cursor_name)));
	queryDesc = portal->queryDesc;
	if (queryDesc == NULL || queryDesc->estate == NULL)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_CURSOR_STATE),
				 errmsg("cursor \"%s\" is held from a previous transaction",
						cursor_name)));

	/*
	 * 根据游标是否使用 FOR UPDATE/SHARE，我们有两种不同的策略。
	 * 同时支持这两种策略的原因是：FOR UPDATE 代码能够在许多另一套代码无法
	 * 处理的场景下识别目标表，而非 FOR UPDATE 情况则允许在非敏感游标上
	 * 使用 WHERE CURRENT OF。
	 */
	if (queryDesc->estate->es_rowmarks)
	{
		ExecRowMark *erm;
		Index		i;

		/*
		 * 这里，查询必须恰好包含一个指向目标表的 FOR UPDATE/SHARE 引用，
		 * 我们从中提取 ctid 信息。
		 */
		erm = NULL;
		for (i = 0; i < queryDesc->estate->es_range_table_size; i++)
		{
			ExecRowMark *thiserm = queryDesc->estate->es_rowmarks[i];

			if (thiserm == NULL ||
				!RowMarkRequiresRowShareLock(thiserm->markType))
				continue;		/* 忽略非 FOR UPDATE/SHARE 项 */

			if (thiserm->relid == table_oid)
			{
				if (erm)
					ereport(ERROR,
							(errcode(ERRCODE_INVALID_CURSOR_STATE),
							 errmsg("cursor \"%s\" has multiple FOR UPDATE/SHARE references to table \"%s\"",
									cursor_name, table_name)));
				erm = thiserm;
			}
		}

		if (erm == NULL)
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_CURSOR_STATE),
					 errmsg("cursor \"%s\" does not have a FOR UPDATE/SHARE reference to table \"%s\"",
							cursor_name, table_name)));

		/*
		 * 游标必须有当前结果行：按照 SQL 规范，否则应报错。
		 */
		if (portal->atStart || portal->atEnd)
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_CURSOR_STATE),
					 errmsg("cursor \"%s\" is not positioned on a row",
							cursor_name)));

		/* 如果存在当前正在扫描的 TID，则返回它 */
		if (ItemPointerIsValid(&(erm->curCtid)))
		{
			*current_tid = erm->curCtid;
			return true;
		}

		/*
		 * 该表并未产生游标的当前行；同一父表的某个其他继承子表必定产生了该行。
		 * 通知调用方在此表上不做任何操作。
		 */
		return false;
	}
	else
	{
		/*
		 * 没有 FOR UPDATE 时，我们遍历游标的计划树以查找扫描节点。
		 * 如果不存在该节点，或者它被埋在聚合之下，则失败报错。
		 */
		ScanState  *scanstate;
		bool		pending_rescan = false;

		scanstate = search_plan_tree(queryDesc->planstate, table_oid,
									 &pending_rescan);
		if (!scanstate)
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_CURSOR_STATE),
					 errmsg("cursor \"%s\" is not a simply updatable scan of table \"%s\"",
							cursor_name, table_name)));

		/*
		 * 游标必须有当前结果行：按照 SQL 规范，否则应报错。我们在顶层而不是
		 * 扫描节点层检查这一点，因为在继承场景下，任何一个表扫描都很可能并未
		 * 停留在某一行上。如果传入的表 OID 对应某个非活跃扫描，我们希望返回
		 * false，而不是报错。
		 */
		if (portal->atStart || portal->atEnd)
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_CURSOR_STATE),
					 errmsg("cursor \"%s\" is not positioned on a row",
							cursor_name)));

		/*
		 * 现在如果找到的是非活跃扫描，可以返回 false。如果它未停留在某一行上，
		 * 或者存在挂起的重新扫描，则该扫描是非活跃的。
		 */
		if (TupIsNull(scanstate->ss_ScanTupleSlot) || pending_rescan)
			return false;

		/*
		 * 提取该扫描当前行的 TID。原则上其机制取决于扫描类型，但对于大多数
		 * 扫描类型，我们可以直接从物理扫描元组中提取 TID。
		 */
		if (IsA(scanstate, IndexOnlyScanState))
		{
			/*
			 * 对于 IndexOnlyScan，存储在 ss_ScanTupleSlot 中的元组可能是
			 * 不包含 ctid 列的虚拟元组，因此我们必须从 xs_heaptid 获取 TID。
			 */
			IndexScanDesc scan = ((IndexOnlyScanState *) scanstate)->ioss_ScanDesc;

			*current_tid = scan->xs_heaptid;
		}
		else
		{
			/*
			 * 默认情况：尝试从扫描节点的当前元组中获取 TID。作为额外的交叉检查，
			 * 验证当前元组中的 tableoid。如果扫描未能提供物理元组，则必须失败报错。
			 */
			Datum		ldatum;
			bool		lisnull;
			ItemPointer tuple_tid;

#ifdef USE_ASSERT_CHECKING
			ldatum = slot_getsysattr(scanstate->ss_ScanTupleSlot,
									 TableOidAttributeNumber,
									 &lisnull);
			if (lisnull)
				ereport(ERROR,
						(errcode(ERRCODE_INVALID_CURSOR_STATE),
						 errmsg("cursor \"%s\" is not a simply updatable scan of table \"%s\"",
								cursor_name, table_name)));
			Assert(DatumGetObjectId(ldatum) == table_oid);
#endif

			ldatum = slot_getsysattr(scanstate->ss_ScanTupleSlot,
									 SelfItemPointerAttributeNumber,
									 &lisnull);
			if (lisnull)
				ereport(ERROR,
						(errcode(ERRCODE_INVALID_CURSOR_STATE),
						 errmsg("cursor \"%s\" is not a simply updatable scan of table \"%s\"",
								cursor_name, table_name)));
			tuple_tid = (ItemPointer) DatumGetPointer(ldatum);

			*current_tid = *tuple_tid;
		}

		Assert(ItemPointerIsValid(current_tid));

		return true;
	}
}

/*
 * fetch_cursor_param_value
 *
 * 获取参数的字符串值，并验证其类型为 REFCURSOR。
 */
static char *
fetch_cursor_param_value(ExprContext *econtext, int paramId)
{
	ParamListInfo paramInfo = econtext->ecxt_param_list_info;

	if (paramInfo &&
		paramId > 0 && paramId <= paramInfo->numParams)
	{
		ParamExternData *prm;
		ParamExternData prmdata;

		/* 在参数为动态参数的情况下，给钩子函数一次机会 */
		if (paramInfo->paramFetch != NULL)
			prm = paramInfo->paramFetch(paramInfo, paramId, false, &prmdata);
		else
			prm = &paramInfo->params[paramId - 1];

		if (OidIsValid(prm->ptype) && !prm->isnull)
		{
			/* 安全检查，以防钩子函数做了意外操作 */
			if (prm->ptype != REFCURSOROID)
				ereport(ERROR,
						(errcode(ERRCODE_DATATYPE_MISMATCH),
						 errmsg("type of parameter %d (%s) does not match that when preparing the plan (%s)",
								paramId,
								format_type_be(prm->ptype),
								format_type_be(REFCURSOROID))));

			/* 我们知道 refcursor 使用 text 的 I/O 例程 */
			return TextDatumGetCString(prm->value);
		}
	}

	ereport(ERROR,
			(errcode(ERRCODE_UNDEFINED_OBJECT),
			 errmsg("no value found for parameter %d", paramId)));
	return NULL;
}

/*
 * search_plan_tree
 *
 * 在 PlanState 树中搜索针对指定表的扫描节点。如果未找到或存在多个候选，
 * 则返回 NULL。
 *
 * 注意：本函数的职责不仅仅是找到某个候选扫描，还要确保该扫描返回了
 * 计划树当前的输出行。这就是我们必须拒绝多重匹配情况的原因。
 *
 * 如果找到了候选节点，并且该候选节点或其上方的任何节点存在挂起的重新扫描
 * 操作（即 chgParam != NULL），则将 *pending_rescan 设为 true。这表明即使
 * 节点自身的状态显示它停留在有效元组上，我们也不应认为它处于有效位置。
 * （调用方必须将 *pending_rescan 初始化为 false，且如果找到多个候选，
 * 则不应信任其状态。）
 */
static ScanState *
search_plan_tree(PlanState *node, Oid table_oid,
				 bool *pending_rescan)
{
	ScanState  *result = NULL;

	if (node == NULL)
		return NULL;
	switch (nodeTag(node))
	{
			/*
			 * 关系扫描节点都可以统一处理：检查它们是否正在扫描指定表。
			 *
			 * ForeignScan 和 CustomScan 可能没有 currentRelation，此时我们直接忽略
			 * 它们。（我们不敢向下遍历它们可能拥有的任何子计划节点，因为我们不知道
			 * 此类节点的当前输出元组与其子节点当前输出之间的关系。）
			 */
		case T_SeqScanState:
		case T_SampleScanState:
		case T_IndexScanState:
		case T_IndexOnlyScanState:
		case T_BitmapHeapScanState:
		case T_TidScanState:
		case T_TidRangeScanState:
		case T_ForeignScanState:
		case T_CustomScanState:
			{
				ScanState  *sstate = (ScanState *) node;

				if (sstate->ss_currentRelation &&
					RelationGetRelid(sstate->ss_currentRelation) == table_oid)
					result = sstate;
				break;
			}

			/*
			 * 对于 Append，我们可以检查每个输入节点。向下遍历各输入节点是安全的，
			 * 因为只有产生了 Append 当前输出行的那个输入节点可能停留在元组上；
			 * 其他输入节点要么已到达 EOF，要么尚未启动。因此，如果目标表是由某个
			 * 当前非活跃的输入节点扫描的，我们虽然会找到该节点，但调用方随后会意识到
			 * 它并没有发出我们关心的元组。
			 *
			 * 我们确实需要留意多重匹配（如果 Append 来自 UNION ALL 而不是继承树，
			 * 就可能出现这种情况）。
			 *
			 * 注意：我们不能以类似方式向下遍历 MergeAppend，因为它的各输入节点
			 * 很可能都处于活跃状态，而我们不知道是哪一个返回了当前输出元组。
			 * （如果让这段代码更多地了解 MergeAppend 的内部状态，也许可以解决这个
			 * 问题，但这似乎不值得。用户不应指望 ORDER BY 查询的计划被视为简单
			 * 可更新的，因为如果排序由 Sort 节点实现，它本来就不是简单可更新的。）
			 */
		case T_AppendState:
			{
				AppendState *astate = (AppendState *) node;
				int			i;

				for (i = 0; i < astate->as_nplans; i++)
				{
					ScanState  *elem = search_plan_tree(astate->appendplans[i],
														table_oid,
														pending_rescan);

					if (!elem)
						continue;
					if (result)
						return NULL;	/* 多重匹配 */
					result = elem;
				}
				break;
			}

			/*
			 * 可以向下遍历 Result 和 Limit（这是安全的，因为它们总是返回其输入的
			 * 当前行）
			 */
		case T_ResultState:
		case T_LimitState:
			result = search_plan_tree(outerPlanState(node),
									  table_oid,
									  pending_rescan);
			break;

			/*
			 * SubqueryScan 也可以，只是它把子节点保存在不同的位置
			 */
		case T_SubqueryScanState:
			result = search_plan_tree(((SubqueryScanState *) node)->subplan,
									  table_oid,
									  pending_rescan);
			break;

		default:
			/* 否则，假定我们无法向下遍历它 */
			break;
	}

	/*
	 * 如果我们在该节点或其下方找到了候选节点，那么该节点的 chgParam 表明
	 * 存在一个会影响该候选节点的挂起重新扫描。
	 */
	if (result && node->chgParam != NULL)
		*pending_rescan = true;

	return result;
}
