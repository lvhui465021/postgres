/*-------------------------------------------------------------------------
 *
 * inherit.c
 * 	  用于处理继承树中子关系的例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/inherit.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include <limits.h>

#include "access/sysattr.h"
#include "access/table.h"
#include "catalog/partition.h"
#include "catalog/pg_inherits.h"
#include "catalog/pg_type.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "optimizer/appendinfo.h"
#include "optimizer/inherit.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/plancat.h"
#include "optimizer/planmain.h"
#include "optimizer/planner.h"
#include "optimizer/prep.h"
#include "optimizer/restrictinfo.h"
#include "parser/parsetree.h"
#include "parser/parse_relation.h"
#include "partitioning/partdesc.h"
#include "partitioning/partprune.h"
#include "utils/rel.h"


static void expand_partitioned_rtentry(PlannerInfo *root, RelOptInfo *relinfo,
									   RangeTblEntry *parentrte,
									   Index parentRTindex, Relation parentrel,
									   Bitmapset *parent_updatedCols,
									   PlanRowMark *top_parentrc, LOCKMODE lockmode);
static void expand_single_inheritance_child(PlannerInfo *root,
											RangeTblEntry *parentrte,
											Index parentRTindex, Relation parentrel,
											PlanRowMark *top_parentrc, Relation childrel,
											RangeTblEntry **childrte_p,
											Index *childRTindex_p);
static Bitmapset *translate_col_privs(const Bitmapset *parent_privs,
									  List *translated_vars);
static Bitmapset *translate_col_privs_multilevel(PlannerInfo *root,
												 RelOptInfo *rel,
												 RelOptInfo *parent_rel,
												 Bitmapset *parent_cols);
static void expand_appendrel_subquery(PlannerInfo *root, RelOptInfo *rel,
									  RangeTblEntry *rte, Index rti);


/*
 * expand_inherited_rtentry
 * 		展开设置了 "inh" 位的范围表项。
 *
 * "inh" 仅在两种情形下允许：RELATION 和 SUBQUERY RTE。
 *
 * 普通 RELATION RTE 上的 "inh" 表示它是分区表或传统继承集合的父表。
 * 在这种情况下，我们必须将所有相关子表的表项添加到查询的范围表中，并为它们
 * 构建额外的规划器数据结构，包括 RelOptInfo、AppendRelInfo 以及可能的
 * PlanRowMark。
 *
 * 注意，原始 RTE 被视为代表整个继承集合。在传统继承情况下，生成的第一个
 * RTE 是针对同一张表的 RTE，但其 inh = false，以代表父表作为继承集合简单
 * 成员的角色。对于分区，我们不需要第二个 RTE，因为分区表本身没有数据，
 * 无需扫描。
 *
 * SUBQUERY RTE 上的 "inh" 表示它是 UNION ALL 分组的父节点，它与继承情形
 * 类似，被视为一个追加关系（appendrel）；不过我们之前已经为子查询创建了
 * RTE 和 AppendRelInfo。我们只需为它们构建 RelOptInfo，这由
 * expand_appendrel_subquery 完成。
 */
void
expand_inherited_rtentry(PlannerInfo *root, RelOptInfo *rel,
						 RangeTblEntry *rte, Index rti)
{
	Oid			parentOID;
	Relation	oldrelation;
	LOCKMODE	lockmode;
	PlanRowMark *oldrc;
	bool		old_isParent = false;
	int			old_allMarkTypes = 0;

	Assert(rte->inh);			/* 否则为调用者错误 */

	if (rte->rtekind == RTE_SUBQUERY)
	{
		expand_appendrel_subquery(root, rel, rte, rti);
		return;
	}

	Assert(rte->rtekind == RTE_RELATION);

	parentOID = rte->relid;

	/*
	 * 我们过去在这里检查 has_subclass()，但现在已没有必要，因为 subquery_planner
	 * 已经检查过了。
	 */

	/*
	 * 重写器应该已经对查询中提及的每个关系获取了适当的锁，因此我们可以不加锁地
	 * 打开父关系。但是，对于我们添加到查询中的每个子关系，我们必须获取适当的锁，
	 * 因为这将是在解析/重写/规划流水线中首次使用这些关系。子关系应使用与其父关系
	 * 相同的锁模式。
	 */
	oldrelation = table_open(parentOID, NoLock);
	lockmode = rte->rellockmode;

	/*
	 * 如果父关系被 FOR UPDATE/SHARE 选中，我们需要将其 PlanRowMark 标记为
	 * isParent = true，并为每个子关系生成一个新的 PlanRowMark。
	 */
	oldrc = get_plan_rowmark(root->rowMarks, rti);
	if (oldrc)
	{
		old_isParent = oldrc->isParent;
		oldrc->isParent = true;
		/* 在子关系添加前保存 allMarkTypes 的初始值 */
		old_allMarkTypes = oldrc->allMarkTypes;
	}

	/* 扫描继承集合并展开它 */
	if (oldrelation->rd_rel->relkind == RELKIND_PARTITIONED_TABLE)
	{
		RTEPermissionInfo *perminfo;

		perminfo = getRTEPermissionInfo(root->parse->rteperminfos, rte);

		/*
		 * 分区表，因此按分区方式进行设置。
		 */
		Assert(rte->relkind == RELKIND_PARTITIONED_TABLE);

		/*
		 * 递归展开并锁定分区。同时，一并提取所有分区表的分区键列。
		 */
		expand_partitioned_rtentry(root, rel, rte, rti,
								   oldrelation,
								   perminfo->updatedCols,
								   oldrc, lockmode);
	}
	else
	{
		/*
		 * 普通表，因此处理传统继承的子表。（注意，分区表不允许拥有继承子表，
		 * 因此不可能两种情况同时适用。）
		 */
		List	   *inhOIDs;
		ListCell   *l;

		/* 扫描继承集合的所有成员，获取所需锁 */
		inhOIDs = find_all_inheritors(parentOID, lockmode, NULL);

		/*
		 * 我们过去对表不再有任何子表的情形做特殊处理，即清除 rte->inh 并退出。
		 * 这不再可行，因为此函数直到依赖 rte->inh 的决策完成之后才会运行。
		 * 我们必须将此类情况作为普通继承来处理。不过，表本身应该始终能找到。
		 */
		Assert(inhOIDs != NIL);
		Assert(linitial_oid(inhOIDs) == parentOID);

		/* 扩展 simple_rel_array 及相关数组以容纳子对象。 */
		expand_planner_arrays(root, list_length(inhOIDs));

		/*
		 * 按 find_all_inheritors 返回 OID 的顺序展开继承子表。
		 */
		foreach(l, inhOIDs)
		{
			Oid			childOID = lfirst_oid(l);
			Relation	newrelation;
			RangeTblEntry *childrte;
			Index		childRTindex;

			/* 如有需要则打开关系；我们已持有必需的锁 */
			if (childOID != parentOID)
				newrelation = table_open(childOID, NoLock);
			else
				newrelation = oldrelation;

			/*
			 * 父表可能拥有属于其他后端临时表的子表。我们无法安全地访问此类表
			 * （由于缓冲区问题），最好的做法似乎是静默忽略它们。
			 */
			if (childOID != parentOID && RELATION_IS_OTHER_TEMP(newrelation))
			{
				table_close(newrelation, lockmode);
				continue;
			}

			/* 创建 RTE 和 AppendRelInfo，并在需要时创建 PlanRowMark。 */
			expand_single_inheritance_child(root, rte, rti, oldrelation,
											oldrc, newrelation,
											&childrte, &childRTindex);

			/* 同时创建 otherrel 的 RelOptInfo。 */
			(void) build_simple_rel(root, childRTindex, rel);

			/* 关闭子关系，但保持锁 */
			if (childOID != parentOID)
				table_close(newrelation, NoLock);
		}
	}

	/*
	 * 部分子表可能需要不同的标记类型，这应该已经报告到 oldrc 中。若是如此，
	 * 向顶层目标列表添加相关项，并更新父关系的 reltarget。这应当与最初请求
	 * 这些标记类型时 preprocess_targetlist() 所添加的内容相匹配。
	 *
	 * （有朝一日，将这些 resjunk 列折叠到用于 UPDATE/DELETE 的行标识列管理中
	 * 可能会有用。不过不是今天。）
	 */
	if (oldrc)
	{
		int			new_allMarkTypes = oldrc->allMarkTypes;
		Var		   *var;
		TargetEntry *tle;
		char		resname[32];
		List	   *newvars = NIL;

		/* 如有需要则添加 TID junk Var，除非我们已拥有它 */
		if (new_allMarkTypes & ~(1 << ROW_MARK_COPY) &&
			!(old_allMarkTypes & ~(1 << ROW_MARK_COPY)))
		{
			/* 需要获取 TID */
			var = makeVar(oldrc->rti,
						  SelfItemPointerAttributeNumber,
						  TIDOID,
						  -1,
						  InvalidOid,
						  0);
			snprintf(resname, sizeof(resname), "ctid%u", oldrc->rowmarkId);
			tle = makeTargetEntry((Expr *) var,
								  list_length(root->processed_tlist) + 1,
								  pstrdup(resname),
								  true);
			root->processed_tlist = lappend(root->processed_tlist, tle);
			newvars = lappend(newvars, var);
		}

		/* 如有需要则添加整行 junk Var，除非我们已拥有它 */
		if ((new_allMarkTypes & (1 << ROW_MARK_COPY)) &&
			!(old_allMarkTypes & (1 << ROW_MARK_COPY)))
		{
			var = makeWholeRowVar(planner_rt_fetch(oldrc->rti, root),
								  oldrc->rti,
								  0,
								  false);
			snprintf(resname, sizeof(resname), "wholerow%u", oldrc->rowmarkId);
			tle = makeTargetEntry((Expr *) var,
								  list_length(root->processed_tlist) + 1,
								  pstrdup(resname),
								  true);
			root->processed_tlist = lappend(root->processed_tlist, tle);
			newvars = lappend(newvars, var);
		}

		/* 添加 tableoid junk Var，除非我们已拥有它 */
		if (!old_isParent)
		{
			var = makeVar(oldrc->rti,
						  TableOidAttributeNumber,
						  OIDOID,
						  -1,
						  InvalidOid,
						  0);
			snprintf(resname, sizeof(resname), "tableoid%u", oldrc->rowmarkId);
			tle = makeTargetEntry((Expr *) var,
								  list_length(root->processed_tlist) + 1,
								  pstrdup(resname),
								  true);
			root->processed_tlist = lappend(root->processed_tlist, tle);
			newvars = lappend(newvars, var);
		}

		/*
		 * 将新添加的 Var 加入父关系的 reltarget。我们不必担心子关系的 reltarget，
		 * 它们稍后会生成。
		 */
		add_vars_to_targetlist(root, newvars, bms_make_singleton(0));
	}

	table_close(oldrelation, NoLock);
}

/*
 * expand_partitioned_rtentry
 * 		递归展开分区表的 RTE。
 */
static void
expand_partitioned_rtentry(PlannerInfo *root, RelOptInfo *relinfo,
						   RangeTblEntry *parentrte,
						   Index parentRTindex, Relation parentrel,
						   Bitmapset *parent_updatedCols,
						   PlanRowMark *top_parentrc, LOCKMODE lockmode)
{
	PartitionDesc partdesc;
	int			num_live_parts;
	int			i;

	check_stack_depth();

	Assert(parentrte->inh);

	partdesc = PartitionDirectoryLookup(root->glob->partition_directory,
										parentrel);

	/* 分区表应当始终有分区描述符。 */
	Assert(partdesc);

	/* 如果没有分区，则此处无需进一步操作。 */
	if (partdesc->nparts == 0)
		return;

	/*
	 * 使用分配给父关系的约束子句执行分区剪枝。live_parts 将包含通过剪枝留存
	 * 分区的 PartitionDesc 下标。下面，我们将为留存分区初始化子对象。
	 */
	relinfo->live_parts = prune_append_rel_partitions(relinfo);

	/* 扩展 simple_rel_array 及相关数组以容纳子对象。 */
	num_live_parts = bms_num_members(relinfo->live_parts);
	if (num_live_parts > 0)
		expand_planner_arrays(root, num_live_parts);

	/*
	 * 我们还在父关系中存储分区 RelOptInfo 指针。由于我们使用 palloc0 分配，
	 * 被剪枝分区对应的槽将包含 NULL。
	 */
	Assert(relinfo->part_rels == NULL);
	relinfo->part_rels = (RelOptInfo **)
		palloc0(relinfo->nparts * sizeof(RelOptInfo *));

	/*
	 * 为每个存活分区创建一个子 RTE。注意与传统继承不同，我们不需要为分区表
	 * 自身创建子 RTE，因为它不会被扫描。
	 */
	i = -1;
	while ((i = bms_next_member(relinfo->live_parts, i)) >= 0)
	{
		Oid			childOID = partdesc->oids[i];
		Relation	childrel;
		RangeTblEntry *childrte;
		Index		childRTindex;
		RelOptInfo *childrelinfo;

		/*
		 * 打开关系并获取所需锁。如果某个分区最近被解绑并随后被删除，打开它就会失败。
		 * 在这种情况下，表现得如同该分区已被剪枝一样。
		 */
		childrel = try_table_open(childOID, lockmode);
		if (childrel == NULL)
		{
			relinfo->live_parts = bms_del_member(relinfo->live_parts, i);
			continue;
		}

		/*
		 * 属于其他会话的临时分区应该已在定义时被禁止，但谨慎起见还是再检查一次。
		 */
		if (RELATION_IS_OTHER_TEMP(childrel))
			elog(ERROR, "temporary relation from another session found as partition");

		/* 创建 RTE 和 AppendRelInfo，并在需要时创建 PlanRowMark。 */
		expand_single_inheritance_child(root, parentrte, parentRTindex,
										parentrel, top_parentrc, childrel,
										&childrte, &childRTindex);

		/* 同时创建 otherrel 的 RelOptInfo。 */
		childrelinfo = build_simple_rel(root, childRTindex, relinfo);
		relinfo->part_rels[i] = childrelinfo;
		relinfo->all_partrels = bms_add_members(relinfo->all_partrels,
												childrelinfo->relids);

		/* 如果此子分区本身也是分区表，则递归 */
		if (childrel->rd_rel->relkind == RELKIND_PARTITIONED_TABLE)
		{
			AppendRelInfo *appinfo = root->append_rel_array[childRTindex];
			Bitmapset  *child_updatedCols;

			child_updatedCols = translate_col_privs(parent_updatedCols,
													appinfo->translated_vars);

			expand_partitioned_rtentry(root, childrelinfo,
									   childrte, childRTindex,
									   childrel,
									   child_updatedCols,
									   top_parentrc, lockmode);
		}

		/* 关闭子关系，但保持锁 */
		table_close(childrel, NoLock);
	}
}

/*
 * expand_single_inheritance_child
 * 		构建 RangeTblEntry 和 AppendRelInfo，并可能构建 PlanRowMark。
 *
 * 我们现在逐层展开分区层次结构，创建相应的 AppendRelInfo 和 RelOptInfo
 * 层次结构，其中每个分区后代都充当其直接分区的父节点。（这与旧版本
 * PostgreSQL 的做法以及非分区表的传统继承不同；后者在 RTE 展开期间会
 * 扁平化整个层次结构。）
 *
 * PlanRowMark 仍然携带顶层父节点的 RTI，顶层父节点的 allMarkTypes 字段
 * 也仍然累积来自所有后代的值。
 *
 * "parentrte" 和 "parentRTindex" 是直接父节点的 RTE 和 RTI。
 * "top_parentrc" 是顶层父节点的 PlanRowMark。
 *
 * 子 RangeTblEntry 及其 RTI 分别返回在 "childrte_p" 和 "childRTindex_p" 中。
 */
static void
expand_single_inheritance_child(PlannerInfo *root, RangeTblEntry *parentrte,
								Index parentRTindex, Relation parentrel,
								PlanRowMark *top_parentrc, Relation childrel,
								RangeTblEntry **childrte_p,
								Index *childRTindex_p)
{
	Query	   *parse = root->parse;
	Oid			parentOID = RelationGetRelid(parentrel);
	Oid			childOID = RelationGetRelid(childrel);
	RangeTblEntry *childrte;
	Index		childRTindex;
	AppendRelInfo *appinfo;
	TupleDesc	child_tupdesc;
	List	   *parent_colnames;
	List	   *child_colnames;

	/*
	 * 为子表构建 RTE 并添加到查询的范围表列表中。我们拷贝父 RTE 的大多数标量
	 * 字段，但将关系 OID、relkind 和 inh 替换为子表的值。将子表的 securityQuals
	 * 设为空，因为无论各个子表自身具有何种行级安全（RLS）属性，我们只想应用
	 * 父表的 RLS 条件。（这是一个有意的选择，使继承的 RLS 像常规权限检查一样
	 * 工作。）父表的 securityQuals 将与其他基约束子句一起传播到子表，因此此处
	 * 无需处理。父 RTE 的其他基础设施必须转换为匹配子表的列顺序，这在下面完成，
	 * 因此先做一个"扁平"拷贝就足够了。
	 */
	childrte = makeNode(RangeTblEntry);
	memcpy(childrte, parentrte, sizeof(RangeTblEntry));
	Assert(parentrte->rtekind == RTE_RELATION); /* 否则此处值得怀疑 */
	childrte->relid = childOID;
	childrte->relkind = childrel->rd_rel->relkind;
	/* 作为分区表的子表需要进一步展开。 */
	if (childrte->relkind == RELKIND_PARTITIONED_TABLE)
	{
		Assert(childOID != parentOID);
		childrte->inh = true;
	}
	else
		childrte->inh = false;
	childrte->securityQuals = NIL;

	/* 不对子 RTE 进行权限检查。 */
	childrte->perminfoindex = 0;

	/* 将尚未完全填好的子 RTE 链接到数据结构中 */
	parse->rtable = lappend(parse->rtable, childrte);
	childRTindex = list_length(parse->rtable);
	*childrte_p = childrte;
	*childRTindex_p = childRTindex;

	/*
	 * 如果子关系的关系 OID 与父关系不同，则检索子关系的列非空约束信息。
	 */
	if (childOID != parentOID)
		get_relation_notnullatts(root, childrel);

	/*
	 * 为每对父子关系构建一个 AppendRelInfo 结构体。
	 */
	appinfo = make_append_rel_info(parentrel, childrel,
								   parentRTindex, childRTindex);
	root->append_rel_list = lappend(root->append_rel_list, appinfo);

	/* tablesample 大概为空，但还是拷贝它 */
	childrte->tablesample = copyObject(parentrte->tablesample);

	/*
	 * 为子表构造一个 alias 子句，我们也可以将其用作 eref。这很重要，这样
	 * EXPLAIN 才会为子表列打印正确的列别名。（由于 ruleutils.c 没有简单的方法
	 * 重新关联父列和子列，我们必须从一开始就把子列别名设对。注意，设置
	 * childrte->alias 会强制 ruleutils.c 使用这些列名，否则它不会这么做。）
	 */
	child_tupdesc = RelationGetDescr(childrel);
	parent_colnames = parentrte->eref->colnames;
	child_colnames = NIL;
	for (int cattno = 0; cattno < child_tupdesc->natts; cattno++)
	{
		Form_pg_attribute att = TupleDescAttr(child_tupdesc, cattno);
		const char *attname;

		if (att->attisdropped)
		{
			/* 对于已删除列始终插入空字符串 */
			attname = "";
		}
		else if (appinfo->parent_colnos[cattno] > 0 &&
				 appinfo->parent_colnos[cattno] <= list_length(parent_colnames))
		{
			/* 复制查询为父列分配的名称 */
			attname = strVal(list_nth(parent_colnames,
									  appinfo->parent_colnos[cattno] - 1));
		}
		else
		{
			/* 新增列，直接使用其真实名称 */
			attname = NameStr(att->attname);
		}
		child_colnames = lappend(child_colnames, makeString(pstrdup(attname)));
	}

	/*
	 * 我们只是为每个子表复制父表的表别名。如果计划被打印出来，ruleutils.c
	 * 必须整理出要使用的唯一表别名，它能处理这一点。
	 */
	childrte->alias = childrte->eref = makeAlias(parentrte->eref->aliasname,
												 child_colnames);

	/*
	 * 将 RTE 和 appinfo 存入各自的 PlannerInfo 数组中；调用者必须已经为此
	 * 分配了空间。
	 */
	Assert(childRTindex < root->simple_rel_array_size);
	Assert(root->simple_rte_array[childRTindex] == NULL);
	root->simple_rte_array[childRTindex] = childrte;
	Assert(root->append_rel_array[childRTindex] == NULL);
	root->append_rel_array[childRTindex] = appinfo;

	/*
	 * 如果父表标记为 FOR UPDATE/SHARE，则构建一个 PlanRowMark。
	 */
	if (top_parentrc)
	{
		PlanRowMark *childrc = makeNode(PlanRowMark);

		childrc->rti = childRTindex;
		childrc->prti = top_parentrc->rti;
		childrc->rowmarkId = top_parentrc->rowmarkId;
		/* 重新选择 rowmark 类型，因为 relkind 可能与父表不匹配 */
		childrc->markType = select_rowmark_type(childrte,
												top_parentrc->strength);
		childrc->allMarkTypes = (1 << childrc->markType);
		childrc->strength = top_parentrc->strength;
		childrc->waitPolicy = top_parentrc->waitPolicy;

		/*
		 * 我们将分区子表的 RowMark 标记为父 RowMark，以便执行器忽略它们（除了
		 * 它们的存在意味着子表将使用适当的模式加锁）。
		 */
		childrc->isParent = (childrte->relkind == RELKIND_PARTITIONED_TABLE);

		/* 将子表的 rowmark 类型纳入顶层父表的 allMarkTypes */
		top_parentrc->allMarkTypes |= childrc->allMarkTypes;

		root->rowMarks = lappend(root->rowMarks, childrc);
	}

	/*
	 * 如果正在创建查询目标关系的子关系（仅在 UPDATE/DELETE/MERGE 中可能），
	 * 将其添加到 all_result_relids，并在合适时添加到 leaf_result_relids，
	 * 同时确保生成所需的行标识数据。
	 */
	if (bms_is_member(parentRTindex, root->all_result_relids))
	{
		/* 好的，也将该子关系记录为结果关系。 */
		root->all_result_relids = bms_add_member(root->all_result_relids,
												 childRTindex);

		/* 非叶子分区不需要任何行标识信息。 */
		if (childrte->relkind != RELKIND_PARTITIONED_TABLE)
		{
			Var		   *rrvar;

			root->leaf_result_relids = bms_add_member(root->leaf_result_relids,
													  childRTindex);

			/*
			 * 如果存在任何子目标关系，假设它们全都需要生成一个 junk "tableoid" 列。
			 * （如果剪枝后只剩一个子关系，其实不需要它，但为了避免而折腾不值得。）
			 */
			rrvar = makeVar(childRTindex,
							TableOidAttributeNumber,
							OIDOID,
							-1,
							InvalidOid,
							0);
			add_row_identity_var(root, rrvar, childRTindex, "tableoid");

			/* 注册此子关系所需的任何行标识列。 */
			add_row_identity_columns(root, childRTindex,
									 childrte, childrel);
		}
	}
}

/*
 * get_rel_all_updated_cols
 * 		返回给定"简单"关系中由此查询更新的列集合。
 */
Bitmapset *
get_rel_all_updated_cols(PlannerInfo *root, RelOptInfo *rel)
{
	Index		relid;
	RangeTblEntry *rte;
	RTEPermissionInfo *perminfo;
	Bitmapset  *updatedCols,
			   *extraUpdatedCols;

	Assert(root->parse->commandType == CMD_UPDATE);
	Assert(IS_SIMPLE_REL(rel));

	/*
	 * 我们获取查询结果关系的 updatedCols。然后如有必要，将其映射到请求它
	 * 的那个关系的列号。
	 */
	relid = root->parse->resultRelation;
	rte = planner_rt_fetch(relid, root);
	perminfo = getRTEPermissionInfo(root->parse->rteperminfos, rte);

	updatedCols = perminfo->updatedCols;

	if (rel->relid != relid)
	{
		RelOptInfo *top_parent_rel = find_base_rel(root, relid);

		Assert(IS_OTHER_REL(rel));

		updatedCols = translate_col_privs_multilevel(root, rel, top_parent_rel,
													 updatedCols);
	}

	/*
	 * 现在我们必须检查是否存在依赖 updatedCols 的任何生成列，并将它们添加到
	 * 结果中。
	 */
	extraUpdatedCols = get_dependent_generated_columns(root, rel->relid,
													   updatedCols);

	return bms_union(updatedCols, extraUpdatedCols);
}

/*
 * translate_col_privs
 * 	  将表示逐列权限的位图集从父关系的属性编号转换为子关系的属性编号。
 *
 * 这里唯一令人意外的地方是，我们不会将父整行引用转换为子整行引用。那将意味着
 * 要求拥有所有子列的权限，这过于严格了，因为查询实际上只会引用继承的列。
 * 相反，我们为所有继承的列设置逐列位。
 */
static Bitmapset *
translate_col_privs(const Bitmapset *parent_privs,
					List *translated_vars)
{
	Bitmapset  *child_privs = NULL;
	bool		whole_row;
	int			attno;
	ListCell   *lc;

	/* 系统属性在所有表中具有相同编号 */
	for (attno = FirstLowInvalidHeapAttributeNumber + 1; attno < 0; attno++)
	{
		if (bms_is_member(attno - FirstLowInvalidHeapAttributeNumber,
						  parent_privs))
			child_privs = bms_add_member(child_privs,
										 attno - FirstLowInvalidHeapAttributeNumber);
	}

	/* 检查父关系是否具有整行引用 */
	whole_row = bms_is_member(InvalidAttrNumber - FirstLowInvalidHeapAttributeNumber,
							  parent_privs);

	/* 现在使用 vars 列表转换常规用户属性 */
	attno = InvalidAttrNumber;
	foreach(lc, translated_vars)
	{
		Var		   *var = lfirst_node(Var, lc);

		attno++;
		if (var == NULL)		/* 忽略已删除列 */
			continue;
		if (whole_row ||
			bms_is_member(attno - FirstLowInvalidHeapAttributeNumber,
						  parent_privs))
			child_privs = bms_add_member(child_privs,
										 var->varattno - FirstLowInvalidHeapAttributeNumber);
	}

	return child_privs;
}

/*
 * translate_col_privs_multilevel
 * 		递归地将 "parent_cols" 中包含的列号转换为由 "rel" 给定的后代关系的列号
 *
 * 注意由于此函数基于 translate_col_privs，它会将整行引用展开为所有继承的列。
 * 这对当前用法不是问题，但需留心。
 */
static Bitmapset *
translate_col_privs_multilevel(PlannerInfo *root, RelOptInfo *rel,
							   RelOptInfo *parent_rel,
							   Bitmapset *parent_cols)
{
	AppendRelInfo *appinfo;

	/* 简单情形的快速路径。 */
	if (parent_cols == NULL)
		return NULL;

	/* 如果直接父节点不是顶层父节点，则递归。 */
	if (rel->parent != parent_rel)
	{
		if (rel->parent)
			parent_cols = translate_col_privs_multilevel(root, rel->parent,
														 parent_rel,
														 parent_cols);
		else
			elog(ERROR, "rel with relid %u is not a child rel", rel->relid);
	}

	/* 现在为此子关系执行转换。 */
	Assert(root->append_rel_array != NULL);
	appinfo = root->append_rel_array[rel->relid];
	Assert(appinfo != NULL);

	return translate_col_privs(parent_cols, appinfo->translated_vars);
}

/*
 * expand_appendrel_subquery
 * 		为追加关系（appendrel）基关系的子关系添加 "other rel" RelOptInfo
 *
 * "rel" 是一个设置了 rte->inh 标志的子查询关系，意味着它是已被扁平化为
 * 追加关系的 UNION ALL 子查询，其子子查询列在 root->append_rel_list 中。
 * 我们需要为每个子关系构建一个 RelOptInfo，以便我们可以对它们规划扫描。
 */
static void
expand_appendrel_subquery(PlannerInfo *root, RelOptInfo *rel,
						  RangeTblEntry *rte, Index rti)
{
	ListCell   *l;

	foreach(l, root->append_rel_list)
	{
		AppendRelInfo *appinfo = (AppendRelInfo *) lfirst(l);
		Index		childRTindex = appinfo->child_relid;
		RangeTblEntry *childrte;
		RelOptInfo *childrel;

		/* append_rel_list 包含所有追加关系；忽略其他的 */
		if (appinfo->parent_relid != rti)
			continue;

		/* 查找子 RTE，它应该已经存在 */
		Assert(childRTindex < root->simple_rel_array_size);
		childrte = root->simple_rte_array[childRTindex];
		Assert(childrte != NULL);

		/* 构建子关系的 RelOptInfo。 */
		childrel = build_simple_rel(root, childRTindex, rel);

		/* 子关系本身也可能是继承关系（表或子查询）。 */
		if (childrte->inh)
			expand_inherited_rtentry(root, childrel, childrte, childRTindex);
	}
}


/*
 * apply_child_basequals
 * 		从父关系的过滤条件填充 childrel 的基约束过滤条件，并使用 appinfo
 * 		对其进行转换。
 *
 * 如果生成的任何子句求值为常量 false 或 NULL，则返回 false 且不应用任何
 * 过滤条件。这种情况下调用者应将该关系标记为哑元关系（dummy rel），因为它
 * 无需扫描。常量 true 的过滤条件会被忽略。
 */
bool
apply_child_basequals(PlannerInfo *root, RelOptInfo *parentrel,
					  RelOptInfo *childrel, RangeTblEntry *childRTE,
					  AppendRelInfo *appinfo)
{
	List	   *childquals;
	Index		cq_min_security;
	ListCell   *lc;

	/*
	 * 子关系的目标列表可能包含非 Var 表达式，这意味着将其代换进过滤条件可能产生
	 * 常量简化的机会，甚至可能产生伪常量过滤条件。因此，分别转换每个 RestrictInfo，
	 * 以查看它是否化简为常量或伪常量。（我们必须分开处理它们，以跟踪每条过滤条件
	 * 的安全级别。）
	 */
	childquals = NIL;
	cq_min_security = UINT_MAX;
	foreach(lc, parentrel->baserestrictinfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);
		Node	   *childqual;
		ListCell   *lc2;

		Assert(IsA(rinfo, RestrictInfo));
		childqual = adjust_appendrel_attrs(root,
										   (Node *) rinfo->clause,
										   1, &appinfo);
		childqual = eval_const_expressions(root, childqual);
		/* 检查是否为直接常量 */
		if (childqual && IsA(childqual, Const))
		{
			if (((Const *) childqual)->constisnull ||
				!DatumGetBool(((Const *) childqual)->constvalue))
			{
				/* 约束化简为常量 FALSE 或 NULL */
				return false;
			}
			/* 约束化简为常量 TRUE，因此丢弃它 */
			continue;
		}
		/* 可能得到了一个 AND 子句，若是如此则将其扁平化 */
		foreach(lc2, make_ands_implicit((Expr *) childqual))
		{
			Node	   *onecq = (Node *) lfirst(lc2);
			bool		pseudoconstant;
			RestrictInfo *childrinfo;

			/* 检查是否为伪常量（无 Var 或易失函数） */
			pseudoconstant =
				!contain_vars_of_level(onecq, 0) &&
				!contain_volatile_functions(onecq);
			if (pseudoconstant)
			{
				/* 通知 createplan.c 检查门控过滤条件（gating quals） */
				root->hasPseudoConstantQuals = true;
			}
			/* 使用适当属性重建 RestrictInfo */
			childrinfo = make_restrictinfo(root,
										   (Expr *) onecq,
										   rinfo->is_pushed_down,
										   rinfo->has_clone,
										   rinfo->is_clone,
										   pseudoconstant,
										   rinfo->security_level,
										   NULL, NULL, NULL);

			childquals = lappend(childquals, childrinfo);
			/* 跟踪子过滤条件中的最低安全级别 */
			cq_min_security = Min(cq_min_security, childrinfo->security_level);
		}
	}

	/*
	 * 除了从父关系继承的过滤条件外，我们可能还有与此特定子节点关联的
	 * securityQuals。（目前这只可能发生在源于 UNION ALL 的追加关系中；继承
	 * 子表没有自己的 securityQuals，参见 expand_single_inheritance_child()。）
	 * 将所有此类 securityQuals 上拉到该子关系的 baserestrictinfo 中。这类似于
	 * 父关系的 process_security_barrier_quals()，只是我们不能从此类过滤条件
	 * 做出任何一般性推论，因为它们不对整个追加关系成立。
	 */
	if (childRTE->securityQuals)
	{
		Index		security_level = 0;

		foreach(lc, childRTE->securityQuals)
		{
			List	   *qualset = (List *) lfirst(lc);
			ListCell   *lc2;

			foreach(lc2, qualset)
			{
				Expr	   *qual = (Expr *) lfirst(lc2);

				/* 这里不太可能出现常量，因此不作检查 */
				childquals = lappend(childquals,
									 make_restrictinfo(root, qual,
													   true,
													   false, false,
													   false,
													   security_level,
													   NULL, NULL, NULL));
				cq_min_security = Min(cq_min_security, security_level);
			}
			security_level++;
		}
		Assert(security_level <= root->qual_security_level);
	}

	/*
	 * 好的，我们已经获得了此子关系的所有 baserestrictinfo 过滤条件。
	 */
	childrel->baserestrictinfo = childquals;
	childrel->baserestrict_min_security = cq_min_security;

	return true;
}
