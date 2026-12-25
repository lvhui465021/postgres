/*-------------------------------------------------------------------------
 *
 * paramassign.c
 * 		用于在规划期间分配 PARAM_EXEC 槽的函数。
 *
 * 本模块负责管理三个规划器数据结构：
 *
 * root->glob->paramExecTypes：记录 PARAM_EXEC 槽的实际分配情况。
 * 第 i 个列表元素保存第 i 个参数槽的数据类型 OID。（如果元素表示
 * 仅用于 chgParam 信号传递、在运行时绝不保存值的槽，则可以为
 * InvalidOid。）由于执行器只有一个 PARAM_EXEC 数组，此列表对整个计划
 * 是全局的。分配对计划是永久的：条目一旦添加就绝不移除。
 *
 * root->plan_params：PlannerParamItem 节点列表，记录 root 的查询层级
 * 需要提供给下层子查询的 Var 和 PlaceHolderVar，以及每个此类值要使用的
 * PARAM_EXEC 编号。在规划子查询期间向此列表添加元素，并在每个子查询
 * 规划完成后将该列表重置为空。
 *
 * root->curOuterParams：NestLoopParam 节点列表，记录某个外层嵌套循环
 * 需要向下传递给其右侧下层计划节点的 Var 和 PlaceHolderVar。
 * 在 createplan.c 创建需要此类 Param 的下层 Plan 节点时向此列表添加
 * 元素，并在创建将提供这些值的 NestLoop Plan 节点时将其移除。
 *
 * 后两个数据结构用于防止当同一个上层 SubPlan 或 NestLoop 提供某个值、
 * 且该值在其子计划节点中被多处引用时，创建多个 PARAM_EXEC 槽（每个槽
 * 都需要额外工作来填充）。不过，当同一个 Var 必须由不同的 SubPlan 或
 * NestLoop 父节点提供给不同的子计划树时，我们不识别任何共性；
 * 会创建一个新的 plan_params 或 curOuterParams 条目（因为旧条目在完成
 * 先前 SubPlan 或 NestLoop 的处理时已被移除），并分配一个新的
 * PARAM_EXEC 编号。过去我们曾尝试避免在此类情况下分配重复的 PARAM_EXEC
 * 编号，但避免因 Param 生命周期重叠而引发缺陷比看起来要难，因此不再冒
 * 这个风险。无论如何，减少 PARAM_EXEC 槽的数量实际上也省不了多少执行器工作。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/paramassign.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "nodes/nodeFuncs.h"
#include "nodes/plannodes.h"
#include "optimizer/paramassign.h"
#include "optimizer/placeholder.h"
#include "rewrite/rewriteManip.h"


/*
 * 选择一个 PARAM_EXEC 编号，以将给定 Var 标识为当前子查询的参数。
 * （它可能已经有一个编号。）
 * 在合适的上层 root->plan_params 中记录对该 Var 的需求。
 */
static int
assign_param_for_var(PlannerInfo *root, Var *var)
{
	ListCell   *ppl;
	PlannerParamItem *pitem;
	Index		levelsup;

	/* 查找该 Var 所属的查询层级 */
	for (levelsup = var->varlevelsup; levelsup > 0; levelsup--)
		root = root->parent_root;

	/* 如果那里已存在匹配的 PlannerParamItem，直接使用它 */
	foreach(ppl, root->plan_params)
	{
		pitem = (PlannerParamItem *) lfirst(ppl);
		if (IsA(pitem->item, Var))
		{
			Var		   *pvar = (Var *) pitem->item;

			/*
			 * 此比较必须与 _equalVar() 匹配，只是忽略 varlevelsup。
			 * 注意 _equalVar() 会忽略 varnosyn、varattnosyn 和 location，
			 * 因此此处也忽略它们。
			 */
			if (pvar->varno == var->varno &&
				pvar->varattno == var->varattno &&
				pvar->vartype == var->vartype &&
				pvar->vartypmod == var->vartypmod &&
				pvar->varcollid == var->varcollid &&
				pvar->varreturningtype == var->varreturningtype &&
				bms_equal(pvar->varnullingrels, var->varnullingrels))
				return pitem->paramId;
		}
	}

	/* 不存在，因此新建一个 */
	var = copyObject(var);
	var->varlevelsup = 0;

	pitem = makeNode(PlannerParamItem);
	pitem->item = (Node *) var;
	pitem->paramId = list_length(root->glob->paramExecTypes);
	root->glob->paramExecTypes = lappend_oid(root->glob->paramExecTypes,
											 var->vartype);

	root->plan_params = lappend(root->plan_params, pitem);

	return pitem->paramId;
}

/*
 * 生成一个 Param 节点以替换给定的 Var，预期该 Var 的 varlevelsup > 0
 * （即它不是局部的）。
 * 在合适的上层 root->plan_params 中记录对该 Var 的需求。
 */
Param *
replace_outer_var(PlannerInfo *root, Var *var)
{
	Param	   *retval;
	int			i;

	Assert(var->varlevelsup > 0 && var->varlevelsup < root->query_level);

	/* 在合适的 plan_params 中查找该 Var，若不存在则添加 */
	i = assign_param_for_var(root, var);

	retval = makeNode(Param);
	retval->paramkind = PARAM_EXEC;
	retval->paramid = i;
	retval->paramtype = var->vartype;
	retval->paramtypmod = var->vartypmod;
	retval->paramcollid = var->varcollid;
	retval->location = var->location;

	return retval;
}

/*
 * 选择一个 PARAM_EXEC 编号，以将给定 PlaceHolderVar 标识为当前子查询
 * 的参数。（它可能已经有一个编号。）
 * 在合适的上层 root->plan_params 中记录对该 PHV 的需求。
 *
 * 这与 assign_param_for_var 类似，只是针对 PlaceHolderVar。
 */
static int
assign_param_for_placeholdervar(PlannerInfo *root, PlaceHolderVar *phv)
{
	ListCell   *ppl;
	PlannerParamItem *pitem;
	Index		levelsup;

	/* 查找该 PHV 所属的查询层级 */
	for (levelsup = phv->phlevelsup; levelsup > 0; levelsup--)
		root = root->parent_root;

	/* 如果那里已存在匹配的 PlannerParamItem，直接使用它 */
	foreach(ppl, root->plan_params)
	{
		pitem = (PlannerParamItem *) lfirst(ppl);
		if (IsA(pitem->item, PlaceHolderVar))
		{
			PlaceHolderVar *pphv = (PlaceHolderVar *) pitem->item;

			/* 假定比较 PHID 就足够了 */
			if (pphv->phid == phv->phid)
				return pitem->paramId;
		}
	}

	/* 不存在，因此新建一个 */
	phv = copyObject(phv);
	IncrementVarSublevelsUp((Node *) phv, -((int) phv->phlevelsup), 0);
	Assert(phv->phlevelsup == 0);

	pitem = makeNode(PlannerParamItem);
	pitem->item = (Node *) phv;
	pitem->paramId = list_length(root->glob->paramExecTypes);
	root->glob->paramExecTypes = lappend_oid(root->glob->paramExecTypes,
											 exprType((Node *) phv->phexpr));

	root->plan_params = lappend(root->plan_params, pitem);

	return pitem->paramId;
}

/*
 * 生成一个 Param 节点以替换给定的 PlaceHolderVar，预期该 PHV 的
 * phlevelsup > 0（即它不是局部的）。
 * 在合适的上层 root->plan_params 中记录对该 PHV 的需求。
 *
 * 这与 replace_outer_var 类似，只是针对 PlaceHolderVar。
 */
Param *
replace_outer_placeholdervar(PlannerInfo *root, PlaceHolderVar *phv)
{
	Param	   *retval;
	int			i;

	Assert(phv->phlevelsup > 0 && phv->phlevelsup < root->query_level);

	/* 在合适的 plan_params 中查找该 PHV，若不存在则添加 */
	i = assign_param_for_placeholdervar(root, phv);

	retval = makeNode(Param);
	retval->paramkind = PARAM_EXEC;
	retval->paramid = i;
	retval->paramtype = exprType((Node *) phv->phexpr);
	retval->paramtypmod = exprTypmod((Node *) phv->phexpr);
	retval->paramcollid = exprCollation((Node *) phv->phexpr);
	retval->location = -1;

	return retval;
}

/*
 * 生成一个 Param 节点以替换给定的 Aggref，预期该 Aggref 的
 * agglevelsup > 0（即它不是局部的）。
 * 在合适的上层 root->plan_params 中记录对该 Aggref 的需求。
 */
Param *
replace_outer_agg(PlannerInfo *root, Aggref *agg)
{
	Param	   *retval;
	PlannerParamItem *pitem;
	Index		levelsup;

	Assert(agg->agglevelsup > 0 && agg->agglevelsup < root->query_level);

	/* 查找该 Aggref 所属的查询层级 */
	for (levelsup = agg->agglevelsup; levelsup > 0; levelsup--)
		root = root->parent_root;

	/*
	 * 似乎不值得尝试对外部聚合的引用进行去重。每次直接分配一个新槽。
	 */
	agg = copyObject(agg);
	IncrementVarSublevelsUp((Node *) agg, -((int) agg->agglevelsup), 0);
	Assert(agg->agglevelsup == 0);

	pitem = makeNode(PlannerParamItem);
	pitem->item = (Node *) agg;
	pitem->paramId = list_length(root->glob->paramExecTypes);
	root->glob->paramExecTypes = lappend_oid(root->glob->paramExecTypes,
											 agg->aggtype);

	root->plan_params = lappend(root->plan_params, pitem);

	retval = makeNode(Param);
	retval->paramkind = PARAM_EXEC;
	retval->paramid = pitem->paramId;
	retval->paramtype = agg->aggtype;
	retval->paramtypmod = -1;
	retval->paramcollid = agg->aggcollid;
	retval->location = agg->location;

	return retval;
}

/*
 * 生成一个 Param 节点以替换给定的 GroupingFunc 表达式，预期其
 * agglevelsup > 0（即它不是局部的）。
 * 在合适的上层 root->plan_params 中记录对该 GroupingFunc 的需求。
 */
Param *
replace_outer_grouping(PlannerInfo *root, GroupingFunc *grp)
{
	Param	   *retval;
	PlannerParamItem *pitem;
	Index		levelsup;
	Oid			ptype = exprType((Node *) grp);

	Assert(grp->agglevelsup > 0 && grp->agglevelsup < root->query_level);

	/* 查找该 GroupingFunc 所属的查询层级 */
	for (levelsup = grp->agglevelsup; levelsup > 0; levelsup--)
		root = root->parent_root;

	/*
	 * 似乎不值得尝试对外部聚合的引用进行去重。每次直接分配一个新槽。
	 */
	grp = copyObject(grp);
	IncrementVarSublevelsUp((Node *) grp, -((int) grp->agglevelsup), 0);
	Assert(grp->agglevelsup == 0);

	pitem = makeNode(PlannerParamItem);
	pitem->item = (Node *) grp;
	pitem->paramId = list_length(root->glob->paramExecTypes);
	root->glob->paramExecTypes = lappend_oid(root->glob->paramExecTypes,
											 ptype);

	root->plan_params = lappend(root->plan_params, pitem);

	retval = makeNode(Param);
	retval->paramkind = PARAM_EXEC;
	retval->paramid = pitem->paramId;
	retval->paramtype = ptype;
	retval->paramtypmod = -1;
	retval->paramcollid = InvalidOid;
	retval->location = grp->location;

	return retval;
}

/*
 * 生成一个 Param 节点以替换给定的 MergeSupportFunc 表达式，
 * 预期它位于上层 MERGE 查询的 RETURNING 列表中。
 * 在合适的上层 root->plan_params 中记录对该 MergeSupportFunc 的需求。
 */
Param *
replace_outer_merge_support(PlannerInfo *root, MergeSupportFunc *msf)
{
	Param	   *retval;
	PlannerParamItem *pitem;
	Oid			ptype = exprType((Node *) msf);

	Assert(root->parse->commandType != CMD_MERGE);

	/*
	 * 解析器应已确保 MergeSupportFunc 位于上层 MERGE 查询的 RETURNING
	 * 列表中，因此找到该查询。
	 */
	do
	{
		root = root->parent_root;
		if (root == NULL)
			elog(ERROR, "MergeSupportFunc found outside MERGE");
	} while (root->parse->commandType != CMD_MERGE);

	/*
	 * 似乎不值得尝试对外部 MergeSupportFunc 表达式的引用进行去重。
	 * 每次直接分配一个新槽。
	 */
	msf = copyObject(msf);

	pitem = makeNode(PlannerParamItem);
	pitem->item = (Node *) msf;
	pitem->paramId = list_length(root->glob->paramExecTypes);
	root->glob->paramExecTypes = lappend_oid(root->glob->paramExecTypes,
											 ptype);

	root->plan_params = lappend(root->plan_params, pitem);

	retval = makeNode(Param);
	retval->paramkind = PARAM_EXEC;
	retval->paramid = pitem->paramId;
	retval->paramtype = ptype;
	retval->paramtypmod = -1;
	retval->paramcollid = InvalidOid;
	retval->location = msf->location;

	return retval;
}

/*
 * 生成一个 Param 节点以替换给定的 ReturningExpr 表达式，预期其
 * retlevelsup > 0（即它不是局部的）。
 * 在合适的上层 root->plan_params 中记录对该 ReturningExpr 的需求。
 */
Param *
replace_outer_returning(PlannerInfo *root, ReturningExpr *rexpr)
{
	Param	   *retval;
	PlannerParamItem *pitem;
	Index		levelsup;
	Oid			ptype = exprType((Node *) rexpr->retexpr);

	Assert(rexpr->retlevelsup > 0 && rexpr->retlevelsup < root->query_level);

	/* 查找该 ReturningExpr 所属的查询层级 */
	for (levelsup = rexpr->retlevelsup; levelsup > 0; levelsup--)
		root = root->parent_root;

	/*
	 * 似乎不值得尝试对外部 ReturningExpr 的引用进行去重。每次直接分配一个新槽。
	 */
	rexpr = copyObject(rexpr);
	IncrementVarSublevelsUp((Node *) rexpr, -((int) rexpr->retlevelsup), 0);
	Assert(rexpr->retlevelsup == 0);

	pitem = makeNode(PlannerParamItem);
	pitem->item = (Node *) rexpr;
	pitem->paramId = list_length(root->glob->paramExecTypes);
	root->glob->paramExecTypes = lappend_oid(root->glob->paramExecTypes,
											 ptype);

	root->plan_params = lappend(root->plan_params, pitem);

	retval = makeNode(Param);
	retval->paramkind = PARAM_EXEC;
	retval->paramid = pitem->paramId;
	retval->paramtype = ptype;
	retval->paramtypmod = exprTypmod((Node *) rexpr->retexpr);
	retval->paramcollid = exprCollation((Node *) rexpr->retexpr);
	retval->location = exprLocation((Node *) rexpr->retexpr);

	return retval;
}

/*
 * 生成一个 Param 节点以替换给定的 Var，预期它来自某个上层 NestLoop
 * 计划节点。
 * 在 root->curOuterParams 中记录对该 Var 的需求。
 */
Param *
replace_nestloop_param_var(PlannerInfo *root, Var *var)
{
	Param	   *param;
	NestLoopParam *nlp;
	ListCell   *lc;

	/* 此 Var 是否已列在 root->curOuterParams 中？ */
	foreach(lc, root->curOuterParams)
	{
		nlp = (NestLoopParam *) lfirst(lc);
		if (equal(var, nlp->paramval))
		{
			/* 是的，因此直接创建一个引用此 NLP 槽的 Param */
			param = makeNode(Param);
			param->paramkind = PARAM_EXEC;
			param->paramid = nlp->paramno;
			param->paramtype = var->vartype;
			param->paramtypmod = var->vartypmod;
			param->paramcollid = var->varcollid;
			param->location = var->location;
			return param;
		}
	}

	/* 否，因此为新的 NLP 分配一个 PARAM_EXEC 槽 */
	param = generate_new_exec_param(root,
									var->vartype,
									var->vartypmod,
									var->varcollid);
	param->location = var->location;

	/* 将其添加到必需的 NLP 列表中 */
	nlp = makeNode(NestLoopParam);
	nlp->paramno = param->paramid;
	nlp->paramval = copyObject(var);
	root->curOuterParams = lappend(root->curOuterParams, nlp);

	/* 并返回替换 Param */
	return param;
}

/*
 * 生成一个 Param 节点以替换给定的 PlaceHolderVar，预期它来自某个上层
 * NestLoop 计划节点。
 * 在 root->curOuterParams 中记录对该 PHV 的需求。
 *
 * 这与 replace_nestloop_param_var 类似，只是针对 PlaceHolderVar。
 */
Param *
replace_nestloop_param_placeholdervar(PlannerInfo *root, PlaceHolderVar *phv)
{
	Param	   *param;
	NestLoopParam *nlp;
	ListCell   *lc;

	/* 此 PHV 是否已列在 root->curOuterParams 中？ */
	foreach(lc, root->curOuterParams)
	{
		nlp = (NestLoopParam *) lfirst(lc);
		if (equal(phv, nlp->paramval))
		{
			/* 是的，因此直接创建一个引用此 NLP 槽的 Param */
			param = makeNode(Param);
			param->paramkind = PARAM_EXEC;
			param->paramid = nlp->paramno;
			param->paramtype = exprType((Node *) phv->phexpr);
			param->paramtypmod = exprTypmod((Node *) phv->phexpr);
			param->paramcollid = exprCollation((Node *) phv->phexpr);
			param->location = -1;
			return param;
		}
	}

	/* 否，因此为新的 NLP 分配一个 PARAM_EXEC 槽 */
	param = generate_new_exec_param(root,
									exprType((Node *) phv->phexpr),
									exprTypmod((Node *) phv->phexpr),
									exprCollation((Node *) phv->phexpr));

	/* 将其添加到必需的 NLP 列表中 */
	nlp = makeNode(NestLoopParam);
	nlp->paramno = param->paramid;
	nlp->paramval = (Var *) copyObject(phv);
	root->curOuterParams = lappend(root->curOuterParams, nlp);

	/* 并返回替换 Param */
	return param;
}

/*
 * process_subquery_nestloop_params
 * 	  处理参数化子查询中需要由外层嵌套循环提供的参数。
 *
 * 目前，这包括 FROM 中子查询向当前查询层级请求的所有参数，
 * 因为它们必须是 LATERAL 引用。
 *
 * subplan_params 是打算传递给 FROM 中子查询的 PlannerParamItem 列表。
 * （它是在规划该子查询期间在 root->plan_params 中构建的，但在调用
 * 本函数时已不再位于那里。）
 *
 * 子计划对外层变量的引用已表示为 PARAM_EXEC Param，因为该转换已由
 * 上述例程在规划子查询期间完成。因此此处无需修改子计划或
 * PlannerParamItem。需要做的是向 root->curOuterParams 添加条目，
 * 以通知父嵌套循环计划节点必须提供这些值。这与 replace_nestloop_param_var
 * 的不同之处在于，要使用的 PARAM_EXEC 槽已经确定。
 *
 * 注意，我们还将 root->curOuterRels 用作合理性检查的隐式参数。
 */
void
process_subquery_nestloop_params(PlannerInfo *root, List *subplan_params)
{
	ListCell   *lc;

	foreach(lc, subplan_params)
	{
		PlannerParamItem *pitem = lfirst_node(PlannerParamItem, lc);

		if (IsA(pitem->item, Var))
		{
			Var		   *var = (Var *) pitem->item;
			NestLoopParam *nlp;
			ListCell   *lc2;

			/* 如果不来自嵌套循环的外关系，则报错 */
			if (!bms_is_member(var->varno, root->curOuterRels))
				elog(ERROR, "non-LATERAL parameter required by subquery");

			/* 此参数是否已列在 root->curOuterParams 中？ */
			foreach(lc2, root->curOuterParams)
			{
				nlp = (NestLoopParam *) lfirst(lc2);
				if (nlp->paramno == pitem->paramId)
				{
					Assert(equal(var, nlp->paramval));
					/* 已存在，因此无需操作 */
					break;
				}
			}
			if (lc2 == NULL)
			{
				/* 不存在，因此添加它 */
				nlp = makeNode(NestLoopParam);
				nlp->paramno = pitem->paramId;
				nlp->paramval = copyObject(var);
				root->curOuterParams = lappend(root->curOuterParams, nlp);
			}
		}
		else if (IsA(pitem->item, PlaceHolderVar))
		{
			PlaceHolderVar *phv = (PlaceHolderVar *) pitem->item;
			NestLoopParam *nlp;
			ListCell   *lc2;

			/* 如果不来自嵌套循环的外关系，则报错 */
			if (!bms_is_subset(find_placeholder_info(root, phv)->ph_eval_at,
							   root->curOuterRels))
				elog(ERROR, "non-LATERAL parameter required by subquery");

			/* 此参数是否已列在 root->curOuterParams 中？ */
			foreach(lc2, root->curOuterParams)
			{
				nlp = (NestLoopParam *) lfirst(lc2);
				if (nlp->paramno == pitem->paramId)
				{
					Assert(equal(phv, nlp->paramval));
					/* 已存在，因此无需操作 */
					break;
				}
			}
			if (lc2 == NULL)
			{
				/* 不存在，因此添加它 */
				nlp = makeNode(NestLoopParam);
				nlp->paramno = pitem->paramId;
				nlp->paramval = (Var *) copyObject(phv);
				root->curOuterParams = lappend(root->curOuterParams, nlp);
			}
		}
		else
			elog(ERROR, "unexpected type of subquery parameter");
	}
}

/*
 * 识别应由具有指定左侧关系和 required-outer 关系的 NestLoop 计划节点
 * 提供的所有 NestLoopParam。将它们从活动的 root->curOuterParams 列表中
 * 移除，并作为结果列表返回。
 *
 * 结果列表中出现的 Var 和 PHV 必须具有可合法出现在左侧关系输出中的
 * nullingrel 集合。通常情况本已如此，但如果应用了外连接恒等式 3，
 * curOuterParams 中节点上的 nullingrel 位可能比名义上的 leftrelids
 * 更多或更少。我们通过强制它们的 nullingrel 集合精确包含出现在
 * leftrelids 中且能置空相应 Var 或 PHV 的外连接 relid 来处理这一问题。
 * 这种修复略显权宜且在理论上不够令人满意，因为它实质上提前断定我们已经
 * 正确放置了嵌套循环参数的求值位置，从而削弱了后续 setrefs.c 中
 * nullingrel 交叉检查的本意。但替代方案似乎是为每个 LATERAL 参数化子查询
 * 生成多个版本，这代价过高。
 */
List *
identify_current_nestloop_params(PlannerInfo *root,
								 Relids leftrelids,
								 Relids outerrelids)
{
	List	   *result;
	Relids		allleftrelids;
	ListCell   *cell;

	/*
	 * 如果 PHV 使用左侧关系加上任何可用的 required-outer 关系，我们将能够
	 * 在左侧路径中求值该 PHV。但如果它仅使用 required-outer 关系，则不要
	 * 这样做；此时它应在树的更高处求值。对于 Var 则无需如此吹毛求疵，
	 * 因为它们仅依赖一个 relid。
	 */
	if (outerrelids)
		allleftrelids = bms_union(leftrelids, outerrelids);
	else
		allleftrelids = leftrelids;

	result = NIL;
	foreach(cell, root->curOuterParams)
	{
		NestLoopParam *nlp = (NestLoopParam *) lfirst(cell);

		/*
		 * 我们正在寻找可由左侧关系提供的 Var 和 PHV。找到后，可以就地修改它，
		 * 因为上述所有例程都会创建一个新副本放入 curOuterParams。
		 */
		if (IsA(nlp->paramval, Var) &&
			bms_is_member(nlp->paramval->varno, leftrelids))
		{
			Var		   *var = (Var *) nlp->paramval;
			RelOptInfo *rel = root->simple_rel_array[var->varno];

			root->curOuterParams = foreach_delete_current(root->curOuterParams,
														  cell);
			var->varnullingrels = bms_intersect(rel->nulling_relids,
												leftrelids);
			result = lappend(result, nlp);
		}
		else if (IsA(nlp->paramval, PlaceHolderVar))
		{
			PlaceHolderVar *phv = (PlaceHolderVar *) nlp->paramval;
			PlaceHolderInfo *phinfo = find_placeholder_info(root, phv);
			Relids		eval_at = phinfo->ph_eval_at;

			if (bms_is_subset(eval_at, allleftrelids) &&
				bms_overlap(eval_at, leftrelids))
			{
				root->curOuterParams = foreach_delete_current(root->curOuterParams,
															  cell);

				/*
				 * 处理一个边角情形：如果该 PHV 是从子查询中上拉出来的，且它包含一个
				 * 原本从当前查询层级下推下去的子查询，那么我们从子查询获得的 PHV 副本
				 * 拥有自己的 SubPlan，不同于当前查询层级的 placeholder_list 中的那个。
				 * 我们更希望使用 placeholder_list 版本的 PHV，以免最终求值重复的 SubPlan。
				 *
				 * 注意，子查询的副本不可能包含任何 SubLink：在规划子查询之前，
				 * subquery_planner 已经预处理过子查询内本查询层级的 PHV。
				 */
				Assert(!checkExprHasSubLink((Node *) phv));
				if (root->parse->hasSubLinks)
				{
					phv = copyObject(phinfo->ph_var);

					/*
					 * ph_var 的 nullingrels 为空，但这无关紧要，因为我们马上就要覆盖
					 * phv->phnullingrels。其他字段应当已经正确。
					 */
					nlp->paramval = (Var *) phv;
				}

				phv->phnullingrels =
					bms_intersect(get_placeholder_nulling_relids(root, phinfo),
								  leftrelids);

				result = lappend(result, nlp);
			}
		}
	}
	return result;
}

/*
 * 生成一个不与任何其他 Param 冲突的新 Param 节点。
 *
 * 这用于创建表示子计划输出或 NestLoop 参数的 Param。
 *
 * 不需要为这样的 Param 构建 PlannerParamItem，但必须确保在
 * paramExecTypes 中记录其类型（否则不会为它分配槽）。
 */
Param *
generate_new_exec_param(PlannerInfo *root, Oid paramtype, int32 paramtypmod,
						Oid paramcollation)
{
	Param	   *retval;

	retval = makeNode(Param);
	retval->paramkind = PARAM_EXEC;
	retval->paramid = list_length(root->glob->paramExecTypes);
	root->glob->paramExecTypes = lappend_oid(root->glob->paramExecTypes,
											 paramtype);
	retval->paramtype = paramtype;
	retval->paramtypmod = paramtypmod;
	retval->paramcollid = paramcollation;
	retval->location = -1;

	return retval;
}

/*
 * 分配一个（非负的）PARAM_EXEC ID 用于特殊参数（即在运行时实际不用于
 * 携带值的参数）。此类参数用于特殊的运行时信号传递目的，例如将递归并集
 * 节点与其工作表扫描节点连接起来，或在 EvalPlanQual 机制内强制重新求值
 * 计划。不过，并不存在使用该 ID 的实际 Param 节点。
 */
int
assign_special_exec_param(PlannerInfo *root)
{
	int			paramId = list_length(root->glob->paramExecTypes);

	root->glob->paramExecTypes = lappend_oid(root->glob->paramExecTypes,
											 InvalidOid);
	return paramId;
}
