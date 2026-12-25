/*-------------------------------------------------------------------------
 *
 * appendinfo.c
 * 	  用于在 append 父关系与子关系之间进行映射的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/appendinfo.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/htup_details.h"
#include "access/sysattr.h"
#include "access/table.h"
#include "foreign/fdwapi.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/appendinfo.h"
#include "optimizer/pathnode.h"
#include "optimizer/planmain.h"
#include "parser/parsetree.h"
#include "utils/lsyscache.h"
#include "utils/rel.h"
#include "utils/syscache.h"


typedef struct
{
	PlannerInfo *root;
	int			nappinfos;
	AppendRelInfo **appinfos;
} adjust_appendrel_attrs_context;

static void make_inh_translation_list(Relation oldrelation,
									  Relation newrelation,
									  Index newvarno,
									  AppendRelInfo *appinfo);
static Node *adjust_appendrel_attrs_mutator(Node *node,
											adjust_appendrel_attrs_context *context);


/*
 * make_append_rel_info
 * 	  为父子关系对构建 AppendRelInfo
 */
AppendRelInfo *
make_append_rel_info(Relation parentrel, Relation childrel,
					 Index parentRTindex, Index childRTindex)
{
	AppendRelInfo *appinfo = makeNode(AppendRelInfo);

	appinfo->parent_relid = parentRTindex;
	appinfo->child_relid = childRTindex;
	appinfo->parent_reltype = parentrel->rd_rel->reltype;
	appinfo->child_reltype = childrel->rd_rel->reltype;
	make_inh_translation_list(parentrel, childrel, childRTindex, appinfo);
	appinfo->parent_reloid = RelationGetRelid(parentrel);

	return appinfo;
}

/*
 * make_inh_translation_list
 * 	  为继承子表构建从父 Var 到子 Var 的映射列表以及反向映射数组。
 *
 * 反向映射数组为子关系的每一列包含一个条目，该条目要么是对应父列的
 * 基于 1 的索引，要么在无匹配时为 0（对于已删除的子列，以及传统继承中
 * 允许但在分区中不允许的超出父表范围的子列，会出现这种情况）。
 *
 * 为了格外保险，我们除属性名外还匹配类型和排序规则。
 */
static void
make_inh_translation_list(Relation oldrelation, Relation newrelation,
						  Index newvarno,
						  AppendRelInfo *appinfo)
{
	List	   *vars = NIL;
	AttrNumber *pcolnos;
	TupleDesc	old_tupdesc = RelationGetDescr(oldrelation);
	TupleDesc	new_tupdesc = RelationGetDescr(newrelation);
	Oid			new_relid = RelationGetRelid(newrelation);
	int			oldnatts = old_tupdesc->natts;
	int			newnatts = new_tupdesc->natts;
	int			old_attno;
	int			new_attno = 0;

	/* 将反向映射数组的所有条目初始化为零 */
	appinfo->num_child_cols = newnatts;
	appinfo->parent_colnos = pcolnos =
		(AttrNumber *) palloc0(newnatts * sizeof(AttrNumber));

	for (old_attno = 0; old_attno < oldnatts; old_attno++)
	{
		Form_pg_attribute att;
		char	   *attname;
		Oid			atttypid;
		int32		atttypmod;
		Oid			attcollation;

		att = TupleDescAttr(old_tupdesc, old_attno);
		if (att->attisdropped)
		{
			/* 只需在此列表条目中放入 NULL */
			vars = lappend(vars, NULL);
			continue;
		}
		attname = NameStr(att->attname);
		atttypid = att->atttypid;
		atttypmod = att->atttypmod;
		attcollation = att->attcollation;

		/*
		 * 当为继承集合的父表生成"映射列表"时，无需搜索匹配项。
		 */
		if (oldrelation == newrelation)
		{
			vars = lappend(vars, makeVar(newvarno,
										 (AttrNumber) (old_attno + 1),
										 atttypid,
										 atttypmod,
										 attcollation,
										 0));
			pcolnos[old_attno] = old_attno + 1;
			continue;
		}

		/*
		 * 否则，我们必须按名称搜索匹配列。由于存在 ALTER TABLE ADD COLUMN 和
		 * 多重继承等情况，无法保证它具有相同的列位置。不过在简单情况下，两张
		 * 关系中列的相对顺序大多相同，因此先尝试 newrelation 中紧跟在刚找到的
		 * 列之后的那一列；如果失败，再交给 syscache 处理。
		 */
		if (new_attno >= newnatts ||
			(att = TupleDescAttr(new_tupdesc, new_attno))->attisdropped ||
			strcmp(attname, NameStr(att->attname)) != 0)
		{
			HeapTuple	newtup;

			newtup = SearchSysCacheAttName(new_relid, attname);
			if (!HeapTupleIsValid(newtup))
				elog(ERROR, "could not find inherited attribute \"%s\" of relation \"%s\"",
					 attname, RelationGetRelationName(newrelation));
			new_attno = ((Form_pg_attribute) GETSTRUCT(newtup))->attnum - 1;
			Assert(new_attno >= 0 && new_attno < newnatts);
			ReleaseSysCache(newtup);

			att = TupleDescAttr(new_tupdesc, new_attno);
		}

		/* 找到了，检查类型和排序规则是否匹配 */
		if (atttypid != att->atttypid || atttypmod != att->atttypmod)
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_COLUMN_DEFINITION),
					 errmsg("attribute \"%s\" of relation \"%s\" does not match parent's type",
							attname, RelationGetRelationName(newrelation))));
		if (attcollation != att->attcollation)
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_COLUMN_DEFINITION),
					 errmsg("attribute \"%s\" of relation \"%s\" does not match parent's collation",
							attname, RelationGetRelationName(newrelation))));

		vars = lappend(vars, makeVar(newvarno,
									 (AttrNumber) (new_attno + 1),
									 atttypid,
									 atttypmod,
									 attcollation,
									 0));
		pcolnos[new_attno] = old_attno + 1;
		new_attno++;
	}

	appinfo->translated_vars = vars;
}

/*
 * adjust_appendrel_attrs
 * 	  拷贝指定的查询或表达式，并将引用父关系的 Var 转换为引用对应的
 * 	  子关系。我们还会更新出现在 Var 之外的 rtindex，例如 resultRelation
 * 	  和 jointree relids。
 *
 * 注意：这仅在将 sublink 转换为 subplan 之后应用，因此无需处理递归进入
 * 子查询的情况。
 *
 * 注意：这与 pullup_replace_vars() 的作用相差不大；也许我们应该尝试将
 * 这两个例程合并在一起。
 */
Node *
adjust_appendrel_attrs(PlannerInfo *root, Node *node, int nappinfos,
					   AppendRelInfo **appinfos)
{
	adjust_appendrel_attrs_context context;

	context.root = root;
	context.nappinfos = nappinfos;
	context.appinfos = appinfos;

	/* 如果没有要调整的内容，就不要调用此函数。 */
	Assert(nappinfos >= 1 && appinfos != NULL);

	/* 永远不应在此转换 Query 树。 */
	Assert(node == NULL || !IsA(node, Query));

	return adjust_appendrel_attrs_mutator(node, &context);
}

static Node *
adjust_appendrel_attrs_mutator(Node *node,
							   adjust_appendrel_attrs_context *context)
{
	AppendRelInfo **appinfos = context->appinfos;
	int			nappinfos = context->nappinfos;
	int			cnt;

	if (node == NULL)
		return NULL;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) copyObject(node);
		AppendRelInfo *appinfo = NULL;

		if (var->varlevelsup != 0)
			return (Node *) var;	/* 无需更改 */

		/*
		 * 你可能会认为需要调整 var->varnullingrels，但那应当不需要任何更改。
		 * 它将包含外连接 relid，而我们正在做的转换仅影响基关系。下面我们只是
		 * 将 var->varnullingrels 合并到转换后的 Var 中。（我们必须合并而不能
		 * 只是拷贝：子 Var 可能已经设置了某些 nullingrel 位，绝不能丢弃它们。）
		 *
		 * 如果 var->varnullingrels 非空，且转换结果不是 Var，我们必须失败。
		 * 可以设想将转换后的表达式包装在 PlaceHolderVar 中，但那行不通，因为
		 * 这通常在冻结占位符之后使用。幸运的是，目前似乎无法到达这种情况。
		 * 我们在这里确实可能看到非空的 var->varnullingrels，但仅在涉及分区
		 * 智能连接（partitionwise joining）的情况下，而此时转换结果始终是 Var。
		 * （非 Var 转换仅出现在通过展平 UNION ALL 子查询构建的 appendrel 中。）
		 * 如果将来需要使其工作，一种可能的修复方法是强制 prepjointree.c 为
		 * 此类子查询的所有非 Var 输出创建 PHV，然后我们就可以在此查找已存在的
		 * PHV。或者干脆一开始就这样包装转换结果？
		 *
		 * 如果 var->varreturningtype 不是 VAR_RETURNING_DEFAULT，那么也需要将其
		 * 拷贝到转换后的 Var。如果转换结果不是 Var，那同样会失败，但这种情况
		 * 永远不应发生，因为非默认的 var->varreturningtype 仅用于引用结果关系
		 * 的 Var，而结果关系永远不应是展平后的 UNION ALL 子查询。
		 */

		for (cnt = 0; cnt < nappinfos; cnt++)
		{
			if (var->varno == appinfos[cnt]->parent_relid)
			{
				appinfo = appinfos[cnt];
				break;
			}
		}

		if (appinfo)
		{
			var->varno = appinfo->child_relid;
			/* 现在它是一个生成的 Var，因此丢弃任何语法标记 */
			var->varnosyn = 0;
			var->varattnosyn = 0;
			if (var->varattno > 0)
			{
				Node	   *newnode;

				if (var->varattno > list_length(appinfo->translated_vars))
					elog(ERROR, "attribute %d of relation \"%s\" does not exist",
						 var->varattno, get_rel_name(appinfo->parent_reloid));
				newnode = copyObject(list_nth(appinfo->translated_vars,
											  var->varattno - 1));
				if (newnode == NULL)
					elog(ERROR, "attribute %d of relation \"%s\" does not exist",
						 var->varattno, get_rel_name(appinfo->parent_reloid));
				if (IsA(newnode, Var))
				{
					Var		   *newvar = (Var *) newnode;

					newvar->varreturningtype = var->varreturningtype;
					newvar->varnullingrels = bms_add_members(newvar->varnullingrels,
															 var->varnullingrels);
				}
				else
				{
					if (var->varreturningtype != VAR_RETURNING_DEFAULT)
						elog(ERROR, "failed to apply returningtype to a non-Var");
					if (var->varnullingrels != NULL)
						elog(ERROR, "failed to apply nullingrels to a non-Var");
				}
				return newnode;
			}
			else if (var->varattno == 0)
			{
				/*
				 * 整行 Var：如果处理的是命名行类型，可以对子表使用整行 Var，再加上一个
				 * 类型转换步骤将元组布局转换为父表的行类型。否则必须生成 RowExpr。
				 */
				if (OidIsValid(appinfo->child_reltype))
				{
					Assert(var->vartype == appinfo->parent_reltype);
					if (appinfo->parent_reltype != appinfo->child_reltype)
					{
						ConvertRowtypeExpr *r = makeNode(ConvertRowtypeExpr);

						r->arg = (Expr *) var;
						r->resulttype = appinfo->parent_reltype;
						r->convertformat = COERCE_IMPLICIT_CAST;
						r->location = -1;
						/* 确保 Var 节点也具有正确的类型 ID */
						var->vartype = appinfo->child_reltype;
						return (Node *) r;
					}
				}
				else
				{
					/*
					 * 构建包含已转换变量的 RowExpr。
					 *
					 * 实践中 var->vartype 在这里始终是 RECORDOID，因此需要想出一些合适的
					 * 列名。我们使用父 RTE 的列名。
					 *
					 * 注意：继承情况下不会到达这里，因此无需担心 translated_vars 可能包含
					 * 某些占位的 NULL。
					 */
					RowExpr    *rowexpr;
					List	   *fields;
					RangeTblEntry *rte;

					rte = rt_fetch(appinfo->parent_relid,
								   context->root->parse->rtable);
					fields = copyObject(appinfo->translated_vars);
					rowexpr = makeNode(RowExpr);
					rowexpr->args = fields;
					rowexpr->row_typeid = var->vartype;
					rowexpr->row_format = COERCE_IMPLICIT_CAST;
					rowexpr->colnames = copyObject(rte->eref->colnames);
					rowexpr->location = -1;

					if (var->varreturningtype != VAR_RETURNING_DEFAULT)
						elog(ERROR, "failed to apply returningtype to a non-Var");
					if (var->varnullingrels != NULL)
						elog(ERROR, "failed to apply nullingrels to a non-Var");

					return (Node *) rowexpr;
				}
			}
			/* 系统属性不需要任何其他转换 */
		}
		else if (var->varno == ROWID_VAR)
		{
			/*
			 * 如果是 ROWID_VAR 占位符，检查是否已到达叶子目标关系，若是则可以将
			 * 该 Var 转换为具体的实例化形式。我们永远不应被要求转换为包含多个
			 * 叶子目标关系的 relid 集合，因此答案将是唯一的。如果仍在考虑非叶子
			 * 继承层级，则按原样返回 ROWID_VAR Var。
			 */
			Relids		leaf_result_relids = context->root->leaf_result_relids;
			Index		leaf_relid = 0;

			for (cnt = 0; cnt < nappinfos; cnt++)
			{
				if (bms_is_member(appinfos[cnt]->child_relid,
								  leaf_result_relids))
				{
					if (leaf_relid)
						elog(ERROR, "cannot translate to multiple leaf relids");
					leaf_relid = appinfos[cnt]->child_relid;
				}
			}

			if (leaf_relid)
			{
				RowIdentityVarInfo *ridinfo = (RowIdentityVarInfo *)
					list_nth(context->root->row_identity_vars, var->varattno - 1);

				if (bms_is_member(leaf_relid, ridinfo->rowidrels))
				{
					/* 替换 RowIdentityVarInfo 中给出的 Var */
					var = copyObject(ridinfo->rowidvar);
					/* ... 但使用正确的 relid */
					var->varno = leaf_relid;
					/* 行标识 Var 不应具有 nulling rels */
					Assert(var->varnullingrels == NULL);
					/* RowIdentityVarInfo 中的 varnosyn 可能是错的 */
					var->varnosyn = 0;
					var->varattnosyn = 0;
				}
				else
				{
					/*
					 * 此叶子关系无法返回所需值，因此用正确类型的 NULL 替换。
					 */
					return (Node *) makeNullConst(var->vartype,
												  var->vartypmod,
												  var->varcollid);
				}
			}
		}
		return (Node *) var;
	}
	if (IsA(node, CurrentOfExpr))
	{
		CurrentOfExpr *cexpr = (CurrentOfExpr *) copyObject(node);

		for (cnt = 0; cnt < nappinfos; cnt++)
		{
			AppendRelInfo *appinfo = appinfos[cnt];

			if (cexpr->cvarno == appinfo->parent_relid)
			{
				cexpr->cvarno = appinfo->child_relid;
				break;
			}
		}
		return (Node *) cexpr;
	}
	if (IsA(node, PlaceHolderVar))
	{
		/* 拷贝 PlaceHolderVar 节点并正确变换其子节点 */
		PlaceHolderVar *phv;

		phv = (PlaceHolderVar *) expression_tree_mutator(node,
														 adjust_appendrel_attrs_mutator,
														 context);
		/* 现在修正 PlaceHolderVar 的 relid 集合 */
		if (phv->phlevelsup == 0)
		{
			phv->phrels = adjust_child_relids(phv->phrels,
											  nappinfos, appinfos);
			/* 如上所述，我们无需修改 phnullingrels */
		}
		return (Node *) phv;
	}
	/* 此处不应需要处理规划器辅助节点 */
	Assert(!IsA(node, SpecialJoinInfo));
	Assert(!IsA(node, AppendRelInfo));
	Assert(!IsA(node, PlaceHolderInfo));
	Assert(!IsA(node, MinMaxAggInfo));

	/*
	 * 我们必须对 RestrictInfo 节点作特殊处理。（注意：虽然
	 * set_append_rel_pathlist 会向我们隐藏父关系 baserestrictinfo 列表中的
	 * RestrictInfo，但它不会隐藏 joininfo 中的那些。）
	 */
	if (IsA(node, RestrictInfo))
	{
		RestrictInfo *oldinfo = (RestrictInfo *) node;
		RestrictInfo *newinfo = makeNode(RestrictInfo);

		/* 拷贝所有可平铺拷贝的字段，特别是包含 rinfo_serial */
		memcpy(newinfo, oldinfo, sizeof(RestrictInfo));

		/* 递归修正子句本身 */
		newinfo->clause = (Expr *)
			adjust_appendrel_attrs_mutator((Node *) oldinfo->clause, context);

		/* 以及修改后的版本（如果是 OR 子句） */
		newinfo->orclause = (Expr *)
			adjust_appendrel_attrs_mutator((Node *) oldinfo->orclause, context);

		/* 同时也调整 relid 集合 */
		newinfo->clause_relids = adjust_child_relids(oldinfo->clause_relids,
													 context->nappinfos,
													 context->appinfos);
		newinfo->required_relids = adjust_child_relids(oldinfo->required_relids,
													   context->nappinfos,
													   context->appinfos);
		newinfo->outer_relids = adjust_child_relids(oldinfo->outer_relids,
													context->nappinfos,
													context->appinfos);
		newinfo->left_relids = adjust_child_relids(oldinfo->left_relids,
												   context->nappinfos,
												   context->appinfos);
		newinfo->right_relids = adjust_child_relids(oldinfo->right_relids,
													context->nappinfos,
													context->appinfos);

		/*
		 * 重置缓存的衍生字段，因为考虑子关系时它们可能需要取不同值。注意我们
		 * 不重置 left_ec/right_ec：每个子变量都隐式等价于其父变量，因此如果
		 * 存在所属 EC，它仍然是同一 EC 的成员。
		 */
		newinfo->eval_cost.startup = -1;
		newinfo->norm_selec = -1;
		newinfo->outer_selec = -1;
		newinfo->left_em = NULL;
		newinfo->right_em = NULL;
		newinfo->scansel_cache = NIL;
		newinfo->left_bucketsize = -1;
		newinfo->right_bucketsize = -1;
		newinfo->left_mcvfreq = -1;
		newinfo->right_mcvfreq = -1;

		return (Node *) newinfo;
	}

	/*
	 * 我们必须对 RelAggInfo 节点作特殊处理。
	 */
	if (IsA(node, RelAggInfo))
	{
		RelAggInfo *oldinfo = (RelAggInfo *) node;
		RelAggInfo *newinfo = makeNode(RelAggInfo);

		newinfo->target = (PathTarget *)
			adjust_appendrel_attrs_mutator((Node *) oldinfo->target,
										   context);

		newinfo->agg_input = (PathTarget *)
			adjust_appendrel_attrs_mutator((Node *) oldinfo->agg_input,
										   context);

		newinfo->group_clauses = oldinfo->group_clauses;

		newinfo->group_exprs = (List *)
			adjust_appendrel_attrs_mutator((Node *) oldinfo->group_exprs,
										   context);

		return (Node *) newinfo;
	}

	/*
	 * 我们必须对 PathTarget 节点作特殊处理。
	 */
	if (IsA(node, PathTarget))
	{
		PathTarget *oldtarget = (PathTarget *) node;
		PathTarget *newtarget = makeNode(PathTarget);

		/* 拷贝所有可平铺拷贝的字段 */
		memcpy(newtarget, oldtarget, sizeof(PathTarget));

		newtarget->exprs = (List *)
			adjust_appendrel_attrs_mutator((Node *) oldtarget->exprs,
										   context);

		if (oldtarget->sortgrouprefs)
		{
			Size		nbytes = list_length(oldtarget->exprs) * sizeof(Index);

			newtarget->sortgrouprefs = (Index *) palloc(nbytes);
			memcpy(newtarget->sortgrouprefs, oldtarget->sortgrouprefs, nbytes);
		}

		return (Node *) newtarget;
	}

	/*
	 * 注意：我们无需递归进入 sublink，因为在看到它们之前它们应该已经被
	 * 转换为 subplan 了。
	 */
	Assert(!IsA(node, SubLink));
	Assert(!IsA(node, Query));
	/* 我们也不应看到这些 Query 子结构体。 */
	Assert(!IsA(node, RangeTblRef));
	Assert(!IsA(node, JoinExpr));

	return expression_tree_mutator(node, adjust_appendrel_attrs_mutator, context);
}

/*
 * adjust_appendrel_attrs_multilevel
 * 	  将 Var 转换从 appendrel 父关系向下应用到子关系。
 *
 * 将 "node" 表达式中引用 "parentrel" 的 Var 替换为 "childrel" 对应的
 * Var。childrel 与 parentrel 之间可能相隔多层继承。
 */
Node *
adjust_appendrel_attrs_multilevel(PlannerInfo *root, Node *node,
								  RelOptInfo *childrel,
								  RelOptInfo *parentrel)
{
	AppendRelInfo **appinfos;
	int			nappinfos;

	/* 如果直接父关系不是顶层父关系，则递归。 */
	if (childrel->parent != parentrel)
	{
		if (childrel->parent)
			node = adjust_appendrel_attrs_multilevel(root, node,
													 childrel->parent,
													 parentrel);
		else
			elog(ERROR, "childrel is not a child of parentrel");
	}

	/* 现在为此子关系执行转换。 */
	appinfos = find_appinfos_by_relids(root, childrel->relids, &nappinfos);

	node = adjust_appendrel_attrs(root, node, nappinfos, appinfos);

	pfree(appinfos);

	return node;
}

/*
 * 在 Relid 集合中将父 relid 替换为子 relid。appinfos 数组指定了要执行的
 * 替换。
 */
Relids
adjust_child_relids(Relids relids, int nappinfos, AppendRelInfo **appinfos)
{
	Bitmapset  *result = NULL;
	int			cnt;

	for (cnt = 0; cnt < nappinfos; cnt++)
	{
		AppendRelInfo *appinfo = appinfos[cnt];

		/* 移除父 relid，添加子 relid */
		if (bms_is_member(appinfo->parent_relid, relids))
		{
			/* 如果要修改集合，则先制作一份拷贝。 */
			if (!result)
				result = bms_copy(relids);

			result = bms_del_member(result, appinfo->parent_relid);
			result = bms_add_member(result, appinfo->child_relid);
		}
	}

	/* 如果进行了任何修改，则返回修改后的拷贝。 */
	if (result)
		return result;

	/* 否则，原样返回原始集合而不作修改。 */
	return relids;
}

/*
 * 在 Relid 集合中将父关系的 relid 替换为子关系的 relid。
 * childrel 可以位于 parent 多层继承之下。
 */
Relids
adjust_child_relids_multilevel(PlannerInfo *root, Relids relids,
							   RelOptInfo *childrel,
							   RelOptInfo *parentrel)
{
	AppendRelInfo **appinfos;
	int			nappinfos;

	/*
	 * 如果给定的 relids 集合不包含任何父 relid，则它将保持不变。
	 */
	if (!bms_overlap(relids, parentrel->relids))
		return relids;

	/* 如果直接父关系不是顶层父关系，则递归。 */
	if (childrel->parent != parentrel)
	{
		if (childrel->parent)
			relids = adjust_child_relids_multilevel(root, relids,
													childrel->parent,
													parentrel);
		else
			elog(ERROR, "childrel is not a child of parentrel");
	}

	/* 现在为此子关系执行转换。 */
	appinfos = find_appinfos_by_relids(root, childrel->relids, &nappinfos);

	relids = adjust_child_relids(relids, nappinfos, appinfos);

	pfree(appinfos);

	return relids;
}

/*
 * adjust_inherited_attnums
 * 	  将属性编号的整数列表从父关系转换为子关系。
 */
List *
adjust_inherited_attnums(List *attnums, AppendRelInfo *context)
{
	List	   *result = NIL;
	ListCell   *lc;

	/* 这只应发生在继承情况下，而非 UNION ALL */
	Assert(OidIsValid(context->parent_reloid));

	/* 在 AppendRelInfo 的 translated_vars 列表中查找每个属性 */
	foreach(lc, attnums)
	{
		AttrNumber	parentattno = lfirst_int(lc);
		Var		   *childvar;

		/* 查找此列的转换结果：它必须是 Var */
		if (parentattno <= 0 ||
			parentattno > list_length(context->translated_vars))
			elog(ERROR, "attribute %d of relation \"%s\" does not exist",
				 parentattno, get_rel_name(context->parent_reloid));
		childvar = (Var *) list_nth(context->translated_vars, parentattno - 1);
		if (childvar == NULL || !IsA(childvar, Var))
			elog(ERROR, "attribute %d of relation \"%s\" does not exist",
				 parentattno, get_rel_name(context->parent_reloid));

		result = lappend_int(result, childvar->varattno);
	}
	return result;
}

/*
 * adjust_inherited_attnums_multilevel
 * 	  同上，但根据需要遍历多层继承。
 */
List *
adjust_inherited_attnums_multilevel(PlannerInfo *root, List *attnums,
									Index child_relid, Index top_parent_relid)
{
	AppendRelInfo *appinfo = root->append_rel_array[child_relid];

	if (!appinfo)
		elog(ERROR, "child rel %d not found in append_rel_array", child_relid);

	/* 如果直接父关系不是顶层父关系，则递归。 */
	if (appinfo->parent_relid != top_parent_relid)
		attnums = adjust_inherited_attnums_multilevel(root, attnums,
													  appinfo->parent_relid,
													  top_parent_relid);

	/* 现在为此子关系执行转换 */
	return adjust_inherited_attnums(attnums, appinfo);
}

/*
 * get_translated_update_targetlist
 * 	  获取 UPDATE 查询的 processed_tlist，并根据需要转换以匹配子目标
 * 	  关系。
 *
 * 也可以选择同时返回转换到该目标关系的目标列编号列表。（为此目的
 * *绝不能*依赖 processed_tlist 中的 resno。）
 */
void
get_translated_update_targetlist(PlannerInfo *root, Index relid,
								 List **processed_tlist, List **update_colnos)
{
	/* 对于 UPDATE 之外的命令，这毫无意义。 */
	Assert(root->parse->commandType == CMD_UPDATE);
	if (relid == root->parse->resultRelation)
	{
		/*
		 * 非继承情况，所以很简单。不过调用方可能期望得到一棵可以任意涂写的树，
		 * 因此进行拷贝。
		 */
		*processed_tlist = copyObject(root->processed_tlist);
		if (update_colnos)
			*update_colnos = copyObject(root->update_colnos);
	}
	else
	{
		Assert(bms_is_member(relid, root->all_result_relids));
		*processed_tlist = (List *)
			adjust_appendrel_attrs_multilevel(root,
											  (Node *) root->processed_tlist,
											  find_base_rel(root, relid),
											  find_base_rel(root, root->parse->resultRelation));
		if (update_colnos)
			*update_colnos =
				adjust_inherited_attnums_multilevel(root, root->update_colnos,
													relid,
													root->parse->resultRelation);
	}
}

/*
 * find_appinfos_by_relids
 * 		查找 relids 中列出的基关系的 AppendRelInfo 结构体。
 *
 * relids 参数通常是连接关系的 relids，除基关系外还可能包含外连接 RT
 * 索引。我们会静默忽略外连接。
 *
 * AppendRelInfo 以数组形式返回，调用方可以 pfree 该数组。*nappinfos
 * 设置为数组中的条目数。
 */
AppendRelInfo **
find_appinfos_by_relids(PlannerInfo *root, Relids relids, int *nappinfos)
{
	AppendRelInfo **appinfos;
	int			cnt = 0;
	int			i;

	/* 分配一个肯定足够大的数组 */
	appinfos = palloc_array(AppendRelInfo *, bms_num_members(relids));

	i = -1;
	while ((i = bms_next_member(relids, i)) >= 0)
	{
		AppendRelInfo *appinfo = root->append_rel_array[i];

		if (!appinfo)
		{
			/* i 可能是 OJ 索引，但还是检查一下 */
			if (find_base_rel_ignore_join(root, i) == NULL)
				continue;
			/* 它是基关系，但缺少 append_rel_array 条目 */
			elog(ERROR, "child rel %d not found in append_rel_array", i);
		}

		appinfos[cnt++] = appinfo;
	}
	*nappinfos = cnt;
	return appinfos;
}


/*****************************************************************************
 *
 * 		行标识（ROW-IDENTITY）变量管理
 *
 * 这段代码或许缺少一个合适的归宿。我们选择将其保留在此处，因为
 * adjust_appendrel_attrs_mutator() 是它的主要同谋。该函数完成了将
 * ROWID_VAR Var 展开为正确内容所需的大部分工作。
 *****************************************************************************/

/*
 * add_row_identity_var
 * 	  注册要在 UPDATE/DELETE/MERGE 中使用的行标识列。
 *
 * 除了 varno 之外，该 Var 必须与具有相同 rowid_name 的任何其他行标识列
 * equal()。因此，例如 "wholerow" 行标识最好使用 vartype == RECORDOID。
 *
 * rtindex 目前与 rowid_var->varno 冗余，但我们将其作为独立参数指定，
 * 以防将来泛化以支持非 Var 表达式。（我们完全可以处理基于指定 rtindex
 * 的 Var 的表达式，但目前看来没有必要。）
 */
void
add_row_identity_var(PlannerInfo *root, Var *orig_var,
					 Index rtindex, const char *rowid_name)
{
	TargetEntry *tle;
	Var		   *rowid_var;
	RowIdentityVarInfo *ridinfo;
	ListCell   *lc;

	/* 目前，参数必须只是给定 rtindex 的 Var */
	Assert(IsA(orig_var, Var));
	Assert(orig_var->varno == rtindex);
	Assert(orig_var->varlevelsup == 0);
	Assert(orig_var->varnullingrels == NULL);

	/*
	 * 如果正在执行非继承的 UPDATE/DELETE/MERGE，几乎不需要搞 ROWID_VAR
	 * 那套把戏。直接把传入的 Var 塞进 processed_tlist 就行了。
	 */
	if (rtindex == root->parse->resultRelation)
	{
		tle = makeTargetEntry((Expr *) orig_var,
							  list_length(root->processed_tlist) + 1,
							  pstrdup(rowid_name),
							  true);
		root->processed_tlist = lappend(root->processed_tlist, tle);
		return;
	}

	/*
	 * 否则，rtindex 应引用在 expand_inherited_rtentry() 期间正被添加到查询
	 * 中的叶子目标关系。
	 */
	Assert(bms_is_member(rtindex, root->leaf_result_relids));
	Assert(root->append_rel_array[rtindex] != NULL);

	/*
	 * 我们必须找到一个匹配的 RowIdentityVarInfo，如果没有就创建一个。为了
	 * 允许使用 equal() 匹配这些 Var，将 varno 改为 ROWID_VAR，其余全部保持
	 * 不变。
	 */
	rowid_var = copyObject(orig_var);
	/* 这最终可能会变成 ChangeVarNodes() */
	rowid_var->varno = ROWID_VAR;

	/* 查找同名的现有行标识列 */
	foreach(lc, root->row_identity_vars)
	{
		ridinfo = (RowIdentityVarInfo *) lfirst(lc);
		if (strcmp(rowid_name, ridinfo->rowidname) != 0)
			continue;
		if (equal(rowid_var, ridinfo->rowidvar))
		{
			/* 找到了匹配项；我们只需记录 rtindex 也需要它 */
			ridinfo->rowidrels = bms_add_member(ridinfo->rowidrels, rtindex);
			return;
		}
		else
		{
			/* 糟糕，无法处理这种情况 */
			elog(ERROR, "conflicting uses of row-identity name \"%s\"",
				 rowid_name);
		}
	}

	/* 尚无请求，因此添加一个新的 RowIdentityVarInfo */
	ridinfo = makeNode(RowIdentityVarInfo);
	ridinfo->rowidvar = copyObject(rowid_var);
	/* 目前仅使用数据类型信息估算宽度 */
	ridinfo->rowidwidth = get_typavgwidth(exprType((Node *) rowid_var),
										  exprTypmod((Node *) rowid_var));
	ridinfo->rowidname = pstrdup(rowid_name);
	ridinfo->rowidrels = bms_make_singleton(rtindex);

	root->row_identity_vars = lappend(root->row_identity_vars, ridinfo);

	/* 将 rowid_var 改为指向此 row_identity_vars 条目的引用 */
	rowid_var->varattno = list_length(root->row_identity_vars);

	/* 将 ROWID_VAR 引用变量推入 processed_tlist */
	tle = makeTargetEntry((Expr *) rowid_var,
						  list_length(root->processed_tlist) + 1,
						  pstrdup(rowid_name),
						  true);
	root->processed_tlist = lappend(root->processed_tlist, tle);
}

/*
 * add_row_identity_columns
 *
 * 此函数添加核心代码所需的行标识列。FDW 可能会自行调用
 * add_row_identity_var() 以添加非标准列。（重复请求是可以的。）
 */
void
add_row_identity_columns(PlannerInfo *root, Index rtindex,
						 RangeTblEntry *target_rte,
						 Relation target_relation)
{
	CmdType		commandType = root->parse->commandType;
	char		relkind = target_relation->rd_rel->relkind;
	Var		   *var;

	Assert(commandType == CMD_UPDATE || commandType == CMD_DELETE || commandType == CMD_MERGE);

	if (relkind == RELKIND_RELATION ||
		relkind == RELKIND_MATVIEW ||
		relkind == RELKIND_PARTITIONED_TABLE)
	{
		/*
		 * 发出 CTID，以便执行器可以找到要合并、更新或删除的行。
		 */
		var = makeVar(rtindex,
					  SelfItemPointerAttributeNumber,
					  TIDOID,
					  -1,
					  InvalidOid,
					  0);
		add_row_identity_var(root, var, rtindex, "ctid");
	}
	else if (relkind == RELKIND_FOREIGN_TABLE)
	{
		/*
		 * 让外部表的 FDW 添加任何它想要的垃圾 TLE（junk TLE）。
		 */
		FdwRoutine *fdwroutine;

		fdwroutine = GetFdwRoutineForRelation(target_relation, false);

		if (fdwroutine->AddForeignUpdateTargets != NULL)
			fdwroutine->AddForeignUpdateTargets(root, rtindex,
												target_rte, target_relation);

		/*
		 * 对于 UPDATE，我们需要通过要求 FDW 获取整行 Var 来使其获取未修改的列。
		 * 这是因为顶层目标列表仅包含已修改列的条目，但 ExecUpdate 将需要构建
		 * 完整的新元组。（实际上，我们只真正需要在未下推到远端的 UPDATE 中这样
		 * 做，但在调用此函数时很难判断情况是否如此。）
		 *
		 * 如果存在任何行级触发器，我们也需要整行，以便执行器有 "old" 行可传给
		 * 触发器。遗憾的是，这会漏掉系统列。
		 */
		if (commandType == CMD_UPDATE ||
			(target_relation->trigdesc &&
			 (target_relation->trigdesc->trig_delete_after_row ||
			  target_relation->trigdesc->trig_delete_before_row)))
		{
			var = makeVar(rtindex,
						  InvalidAttrNumber,
						  RECORDOID,
						  -1,
						  InvalidOid,
						  0);
			add_row_identity_var(root, var, rtindex, "wholerow");
		}
	}
}

/*
 * distribute_row_identity_vars
 *
 * 在我们完成识别继承 UPDATE/DELETE/MERGE 查询所需的全部行标识列后，
 * 确保所有目标关系都将生成这些列。
 *
 * 这或多或少类似于 build_base_rel_tlists() 的做法，只是后者不知道如何
 * 处理 ROWID_VAR Var。由于该函数在继承关系展开之前运行，因此无论如何
 * 都不会看到此类 Var。
 */
void
distribute_row_identity_vars(PlannerInfo *root)
{
	Query	   *parse = root->parse;
	int			result_relation = parse->resultRelation;
	RangeTblEntry *target_rte;
	RelOptInfo *target_rel;
	ListCell   *lc;

	/*
	 * 如果这不是继承的 UPDATE/DELETE/MERGE，就无需做任何操作。
	 */
	if (parse->commandType != CMD_UPDATE && parse->commandType != CMD_DELETE &&
		parse->commandType != CMD_MERGE)
	{
		Assert(root->row_identity_vars == NIL);
		return;
	}
	target_rte = rt_fetch(result_relation, parse->rtable);
	if (!target_rte->inh)
	{
		Assert(root->row_identity_vars == NIL);
		return;
	}

	/*
	 * 通常，我们预期叶子结果关系会向查询添加一些 ROWID_VAR Var。然而，
	 * 约束排除有可能抑制了每一个叶子关系。如果计划完全没有行标识列，
	 * 执行器就会不满，即使它肯定不会处理任何行。处理此边缘情况的方法是：
	 * 重新打开顶层结果关系并添加它原本会使用的行标识列，就像在它未被标记
	 * 为 "inh" 时 preprocess_targetlist() 会做的那样。然后重新运行
	 * build_base_rel_tlists()，以确保添加的列被传播到该关系的 reltarget。
	 * （这有点丑陋，但似乎最好将这种丑陋和额外开销限制在这个罕见的边缘
	 * 情况内。）
	 */
	if (root->row_identity_vars == NIL)
	{
		Relation	target_relation;

		target_relation = table_open(target_rte->relid, NoLock);
		add_row_identity_columns(root, result_relation,
								 target_rte, target_relation);
		table_close(target_relation, NoLock);
		build_base_rel_tlists(root, root->processed_tlist);
		/* 这种情况下没有 ROWID_VAR Var，至此完成。 */
		return;
	}

	/*
	 * 挖掘 processed_tlist 以找到 ROWID_VAR 引用 Var，并将它们强行拷贝到
	 * 最顶层目标关系的 reltarget 列表中。这已经足够了，因为它们稍后会在
	 * appendrel 展开期间被拷贝到各个叶子目标关系（并伴随适当的转换）---
	 * 参见 set_append_rel_size()。
	 */
	target_rel = find_base_rel(root, result_relation);

	foreach(lc, root->processed_tlist)
	{
		TargetEntry *tle = lfirst(lc);
		Var		   *var = (Var *) tle->expr;

		if (var && IsA(var, Var) && var->varno == ROWID_VAR)
		{
			target_rel->reltarget->exprs =
				lappend(target_rel->reltarget->exprs, copyObject(var));
			/* reltarget 代价和宽度将在稍后计算 */
		}
	}
}
