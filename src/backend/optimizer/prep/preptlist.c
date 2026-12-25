/*-------------------------------------------------------------------------
 *
 * preptlist.c
 * 	  预处理语法解析树目标列表的例程
 *
 * 对于 INSERT，目标列表必须按正确顺序包含目标关系每个属性的项。
 *
 * 对于 UPDATE，目标列表只包含新列值的表达式。
 *
 * 对于 UPDATE 和 DELETE 查询，目标列表还必须包含 "junk" 目标列表项，
 * 以便执行器识别要更新或删除的行；例如堆行的 ctid。（规划器会添加这些项；
 * 从解析器/重写器接收的内容中并不包含它们。）
 *
 * 对于所有查询类型，还可能存在额外的 junk 目标列表项，例如排序键、
 * RETURNING 列表所需的 Var，以及 SELECT FOR UPDATE 加锁和/或 EvalPlanQual
 * 检查所需的行 ID 信息。
 *
 * 查询重写阶段也会对目标列表进行预处理（参见 rewriteTargetListIU）。这里与
 * 彼处的分工部分源于历史原因，但并非完全随意。此处完成的工作与表的物理访问
 * 密切相关，而重写器的工作更多地关注 SQL 语义。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/prep/preptlist.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/sysattr.h"
#include "access/table.h"
#include "catalog/pg_type_d.h"
#include "nodes/makefuncs.h"
#include "optimizer/appendinfo.h"
#include "optimizer/optimizer.h"
#include "optimizer/prep.h"
#include "optimizer/tlist.h"
#include "parser/parse_coerce.h"
#include "parser/parsetree.h"
#include "utils/lsyscache.h"
#include "utils/rel.h"

static List *expand_insert_targetlist(PlannerInfo *root, List *tlist,
									  Relation rel);


/*
 * preprocess_targetlist
 * 	  预处理语法解析树目标列表的驱动函数。
 *
 * 预处理后的目标列表通过 root->processed_tlist 返回。此外，如果这是 UPDATE，
 * 我们还会通过 root->update_colnos 返回目标列号列表。（processed_tlist 中的
 * resno 将是连续的，因此不要通过查看它来确定哪些列是目标列！）
 */
void
preprocess_targetlist(PlannerInfo *root)
{
	Query	   *parse = root->parse;
	int			result_relation = parse->resultRelation;
	List	   *range_table = parse->rtable;
	CmdType		command_type = parse->commandType;
	RangeTblEntry *target_rte = NULL;
	Relation	target_relation = NULL;
	List	   *tlist;
	ListCell   *lc;

	/*
	 * 如果存在结果关系，则打开它，以便查找缺失的列等。我们假设前面的代码已经
	 * 在该关系上获取了至少 AccessShareLock，因此这里不需要加锁。
	 */
	if (result_relation)
	{
		target_rte = rt_fetch(result_relation, range_table);

		/*
		 * 合理性检查：它应该是一个真实的关系，而不是比如子查询。否则说明解析器或
		 * 重写器出错了。
		 */
		if (target_rte->rtekind != RTE_RELATION)
			elog(ERROR, "result relation must be a regular relation");

		target_relation = table_open(target_rte->relid, NoLock);
	}
	else
		Assert(command_type == CMD_SELECT);

	/*
	 * 在 INSERT 中，执行器要求目标列表与目标表属性的确切顺序一致，包括源查询
	 * 中未提及的属性项。
	 *
	 * 在 UPDATE 中，我们不重排 tlist 顺序，但需要按 tlist 顺序另建一个目标
	 * 属性号列表，然后将 processed_tlist 中的项重新编号为连续序列。
	 */
	tlist = parse->targetList;
	if (command_type == CMD_INSERT)
		tlist = expand_insert_targetlist(root, tlist, target_relation);
	else if (command_type == CMD_UPDATE)
		root->update_colnos = extract_update_targetlist_colnos(tlist);

	/*
	 * 对于非继承的 UPDATE/DELETE/MERGE，注册执行器识别待更新或待删除行所需的
	 * 任何 junk 列。在继承情况下，我们现在不做任何处理，留待
	 * expand_inherited_rtentry() 创建叶子目标关系时处理。（但也可能没有任何
	 * 叶子目标关系，这种情况下我们必须在 distribute_row_identity_vars() 中
	 * 完成此事。）
	 */
	if ((command_type == CMD_UPDATE || command_type == CMD_DELETE ||
		 command_type == CMD_MERGE) &&
		!target_rte->inh)
	{
		/* 行标识逻辑期望将内容添加到 processed_tlist */
		root->processed_tlist = tlist;
		add_row_identity_columns(root, result_relation,
								 target_rte, target_relation);
		tlist = root->processed_tlist;
	}

	/*
	 * 对于 MERGE，我们还需要单独处理每个 INSERT 和 UPDATE 动作的目标列表。
	 * 此外，我们检查每个动作的过滤条件（qual），并将其中的任何 Var（目标关系
	 * 的 Var 除外）添加到子计划目标列表中。
	 */
	if (command_type == CMD_MERGE)
	{
		ListCell   *l;
		List	   *vars;

		/*
		 * 对于 MERGE，单独处理每个 MergeAction 的目标列表。对
		 * MergeAction->targetList 执行与常规 INSERT 相同的处理。对于 UPDATE，收集
		 * 正在被修改的列号。
		 */
		foreach(l, parse->mergeActionList)
		{
			MergeAction *action = (MergeAction *) lfirst(l);
			ListCell   *l2;

			if (action->commandType == CMD_INSERT)
				action->targetList = expand_insert_targetlist(root,
															  action->targetList,
															  target_relation);
			else if (action->commandType == CMD_UPDATE)
				action->updateColnos =
					extract_update_targetlist_colnos(action->targetList);

			/*
			 * 为每个动作的目标列表和 WHEN 条件中使用的、属于目标关系以外关系的任何
			 * Var 和 PlaceHolderVar 添加 resjunk 项。我们预期这里不会出现任何聚合或
			 * 窗口函数。
			 */
			vars = pull_var_clause((Node *)
								   list_concat_copy((List *) action->qual,
													action->targetList),
								   PVC_INCLUDE_PLACEHOLDERS);
			foreach(l2, vars)
			{
				Var		   *var = (Var *) lfirst(l2);
				TargetEntry *tle;

				if (IsA(var, Var) && var->varno == result_relation)
					continue;	/* 不需要 */

				if (tlist_member((Expr *) var, tlist))
					continue;	/* 已经有了 */

				tle = makeTargetEntry((Expr *) var,
									  list_length(tlist) + 1,
									  NULL, true);
				tlist = lappend(tlist, tle);
			}
			list_free(vars);
		}

		/*
		 * 为连接条件中使用的、属于目标关系以外关系的任何 Var 和 PlaceHolderVar
		 * 添加 resjunk 项。我们预期这里不会出现任何聚合或窗口函数。
		 */
		vars = pull_var_clause(parse->mergeJoinCondition,
							   PVC_INCLUDE_PLACEHOLDERS);
		foreach(l, vars)
		{
			Var		   *var = (Var *) lfirst(l);
			TargetEntry *tle;

			if (IsA(var, Var) && var->varno == result_relation)
				continue;		/* 不需要 */

			if (tlist_member((Expr *) var, tlist))
				continue;		/* 已经有了 */

			tle = makeTargetEntry((Expr *) var,
								  list_length(tlist) + 1,
								  NULL, true);
			tlist = lappend(tlist, tle);
		}
	}

	/*
	 * 为带有行标记的关系添加必要的 junk 列。这些值用于对以 FOR UPDATE/SHARE
	 * 选出的关系加锁，以及执行 EvalPlanQual 重新检查。参见 plannodes.h 中关于
	 * PlanRowMark 的注释。如果修改这一段代码，请同时查看
	 * expand_inherited_rtentry()，它必须能够添加与此等价的 junk 列。
	 *
	 * （将来某天也许可以把这些 resjunk 列并入 UPDATE/DELETE 使用的行标识列管理
	 * 中。但现在还不是时候。一个显著问题是，此处创建的整行 Var 似乎必须使用
	 * 真实的表行类型而非 RECORD，以便发生与子关系行类型之间的转换。此外，由于
	 * 这些项不会随着子关系增多而不断膨胀，确实不太需要列共享。）
	 */
	foreach(lc, root->rowMarks)
	{
		PlanRowMark *rc = (PlanRowMark *) lfirst(lc);
		Var		   *var;
		char		resname[32];
		TargetEntry *tle;

		/* 子关系使用与其父关系相同的 junk 属性 */
		if (rc->rti != rc->prti)
			continue;

		if (rc->allMarkTypes & ~(1 << ROW_MARK_COPY))
		{
			/* 需要获取 TID */
			var = makeVar(rc->rti,
						  SelfItemPointerAttributeNumber,
						  TIDOID,
						  -1,
						  InvalidOid,
						  0);
			snprintf(resname, sizeof(resname), "ctid%u", rc->rowmarkId);
			tle = makeTargetEntry((Expr *) var,
								  list_length(tlist) + 1,
								  pstrdup(resname),
								  true);
			tlist = lappend(tlist, tle);
		}
		if (rc->allMarkTypes & (1 << ROW_MARK_COPY))
		{
			/* 需要整行作为 junk var */
			var = makeWholeRowVar(rt_fetch(rc->rti, range_table),
								  rc->rti,
								  0,
								  false);
			snprintf(resname, sizeof(resname), "wholerow%u", rc->rowmarkId);
			tle = makeTargetEntry((Expr *) var,
								  list_length(tlist) + 1,
								  pstrdup(resname),
								  true);
			tlist = lappend(tlist, tle);
		}

		/* 如果是继承树的父节点，始终也要获取 tableoid。 */
		if (rc->isParent)
		{
			var = makeVar(rc->rti,
						  TableOidAttributeNumber,
						  OIDOID,
						  -1,
						  InvalidOid,
						  0);
			snprintf(resname, sizeof(resname), "tableoid%u", rc->rowmarkId);
			tle = makeTargetEntry((Expr *) var,
								  list_length(tlist) + 1,
								  pstrdup(resname),
								  true);
			tlist = lappend(tlist, tle);
		}
	}

	/*
	 * 如果查询具有 RETURNING 列表，则为 RETURNING 中使用的、属于其他关系的任何
	 * Var 添加 resjunk 项。我们需要这样做以使这些 Var 可用于 RETURNING 计算。
	 * 属于结果关系的 Var 无需添加，因为它们会被设置为引用实际的堆元组。
	 */
	if (parse->returningList && list_length(parse->rtable) > 1)
	{
		List	   *vars;
		ListCell   *l;

		vars = pull_var_clause((Node *) parse->returningList,
							   PVC_RECURSE_AGGREGATES |
							   PVC_RECURSE_WINDOWFUNCS |
							   PVC_INCLUDE_PLACEHOLDERS);
		foreach(l, vars)
		{
			Var		   *var = (Var *) lfirst(l);
			TargetEntry *tle;

			if (IsA(var, Var) &&
				var->varno == result_relation)
				continue;		/* 不需要 */

			if (tlist_member((Expr *) var, tlist))
				continue;		/* 已经有了 */

			tle = makeTargetEntry((Expr *) var,
								  list_length(tlist) + 1,
								  NULL,
								  true);

			tlist = lappend(tlist, tle);
		}
		list_free(vars);
	}

	root->processed_tlist = tlist;

	if (target_relation)
		table_close(target_relation, NoLock);
}

/*
 * extract_update_targetlist_colnos
 * 		提取 UPDATE 的目标列表所要赋值的目标表列号列表，然后重新编号。
 *
 * 解析器和重写器的约定是：UPDATE 的非 resjunk TLE 项中的 resno 是要赋值的
 * 目标列号。这里我们把该信息提取到一个单独的列表中，然后将 tlist 转换为
 * 所有其他查询类型所使用的顺序编号约定。
 *
 * 这也适用于与 INSERT ... ON CONFLICT ... UPDATE 关联的 tlist，不过要到
 * 规划阶段很晚的时候才会调用。
 */
List *
extract_update_targetlist_colnos(List *tlist)
{
	List	   *update_colnos = NIL;
	AttrNumber	nextresno = 1;
	ListCell   *lc;

	foreach(lc, tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(lc);

		if (!tle->resjunk)
			update_colnos = lappend_int(update_colnos, tle->resno);
		tle->resno = nextresno++;
	}
	return update_colnos;
}


/*****************************************************************************
 *
 * 		目标列表展开
 *****************************************************************************/

/*
 * expand_insert_targetlist
 * 	  给定解析器生成的目标列表和结果关系，为任何缺失的属性添加目标列表项，
 * 	  并确保非 junk 属性按正确的字段顺序出现。
 *
 * 很久以前我们对 UPDATE 目标列表也大致做过同样的事情，但现在此代码仅应用
 * 于 INSERT 目标列表。
 */
static List *
expand_insert_targetlist(PlannerInfo *root, List *tlist, Relation rel)
{
	List	   *new_tlist = NIL;
	ListCell   *tlist_item;
	int			attrno,
				numattrs;

	tlist_item = list_head(tlist);

	/*
	 * 重写器应该已经确保了 TLE 处于正确顺序；但我们必须为任何缺失的属性插入
	 * TLE。
	 *
	 * 扫描关系 relcache 项中的元组描述符，确保所有用户属性都按正确顺序排列。
	 */
	numattrs = RelationGetNumberOfAttributes(rel);

	for (attrno = 1; attrno <= numattrs; attrno++)
	{
		Form_pg_attribute att_tup = TupleDescAttr(rel->rd_att, attrno - 1);
		TargetEntry *new_tle = NULL;

		if (tlist_item != NULL)
		{
			TargetEntry *old_tle = (TargetEntry *) lfirst(tlist_item);

			if (!old_tle->resjunk && old_tle->resno == attrno)
			{
				new_tle = old_tle;
				tlist_item = lnext(tlist, tlist_item);
			}
		}

		if (new_tle == NULL)
		{
			/*
			 * 未找到匹配的目标列表项，因此创建一个。
			 *
			 * 在这种情况下 INSERT 应插入 NULL。（我们假设重写器已经插入了任何可用的
			 * 非 NULL 默认值。）此外，通常我们必须应用可能存在的任何域约束——这是为了
			 * 捕获域的 NOT NULL 约束。
			 *
			 * 为已删除列生成 NULL 常量时，我们将其标记为 INT4（任何其他保证存在的数据
			 * 类型也都可以）。我们不能用已删除列的数据类型标记它，因为该类型可能已经
			 * 不存在了。声称它是什么类型实际上并不重要，因为 NULL 就是 NULL——它的
			 * 表示与数据类型无关。不过，这可能会混淆将最终计划与目标关系进行比较的
			 * 代码。
			 *
			 * 另一个例外是：如果该列是生成列，我们在此处生成的值将被忽略，而且我们
			 * 不想冒抛出错误的风险。因此在那种情况下我们 *不* 想应用域约束，必须生成
			 * 基础类型的 NULL。同样，将最终计划与目标关系进行比较的代码必须考虑到
			 * 这一点。
			 */
			Node	   *new_expr;

			if (att_tup->attisdropped)
			{
				/* 为已删除列插入 NULL */
				new_expr = (Node *) makeConst(INT4OID,
											  -1,
											  InvalidOid,
											  sizeof(int32),
											  (Datum) 0,
											  true, /* isnull */
											  true /* byval */ );
			}
			else if (att_tup->attgenerated)
			{
				/* 生成列，插入基础类型的 NULL */
				Oid			baseTypeId = att_tup->atttypid;
				int32		baseTypeMod = att_tup->atttypmod;

				baseTypeId = getBaseTypeAndTypmod(baseTypeId, &baseTypeMod);
				new_expr = (Node *) makeConst(baseTypeId,
											  baseTypeMod,
											  att_tup->attcollation,
											  att_tup->attlen,
											  (Datum) 0,
											  true, /* isnull */
											  att_tup->attbyval);
			}
			else
			{
				/* 普通列，插入该列数据类型的 NULL */
				new_expr = coerce_null_to_domain(att_tup->atttypid,
												 att_tup->atttypmod,
												 att_tup->attcollation,
												 att_tup->attlen,
												 att_tup->attbyval);
				/* 必须对任何非常量节点运行表达式预处理 */
				if (!IsA(new_expr, Const))
					new_expr = eval_const_expressions(root, new_expr);
			}

			new_tle = makeTargetEntry((Expr *) new_expr,
									  attrno,
									  pstrdup(NameStr(att_tup->attname)),
									  false);
		}

		new_tlist = lappend(new_tlist, new_tle);
	}

	/*
	 * 剩余的 tlist 项应为 resjunk；将它们全部追加到新 tlist 的末尾，并确保
	 * 它们的 resno 大于最后一个真实属性。（注意：尽管重写器已经执行了此类
	 * 重新编号，但以防我们在上面添加了 NULL 项，这里必须再次执行。）
	 */
	while (tlist_item)
	{
		TargetEntry *old_tle = (TargetEntry *) lfirst(tlist_item);

		if (!old_tle->resjunk)
			elog(ERROR, "targetlist is not sorted correctly");
		/* 确保 resno 正确，但不要进行不必要的拷贝 */
		if (old_tle->resno != attrno)
		{
			old_tle = flatCopyTargetEntry(old_tle);
			old_tle->resno = attrno;
		}
		new_tlist = lappend(new_tlist, old_tle);
		attrno++;
		tlist_item = lnext(tlist, tlist_item);
	}

	return new_tlist;
}


/*
 * 定位给定 RT 索引对应的 PlanRowMark，若无则返回 NULL
 *
 * 此函数或许应该放在别处，但没有非常合适的位置
 */
PlanRowMark *
get_plan_rowmark(List *rowmarks, Index rtindex)
{
	ListCell   *l;

	foreach(l, rowmarks)
	{
		PlanRowMark *rc = (PlanRowMark *) lfirst(l);

		if (rc->rti == rtindex)
			return rc;
	}
	return NULL;
}
