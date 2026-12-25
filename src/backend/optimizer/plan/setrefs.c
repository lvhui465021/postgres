/*-------------------------------------------------------------------------
 *
 * setrefs.c
 * 	  已完成计划树的后处理：修正对子计划 Var 的引用、
 * 	  计算操作符的 regproc 值等
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/plan/setrefs.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/transam.h"
#include "catalog/pg_type.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/planmain.h"
#include "optimizer/planner.h"
#include "optimizer/subselect.h"
#include "optimizer/tlist.h"
#include "parser/parse_relation.h"
#include "rewrite/rewriteManip.h"
#include "tcop/utility.h"
#include "utils/syscache.h"


typedef enum
{
	NRM_EQUAL,					/* 要求 nullingrels 精确匹配 */
	NRM_SUBSET,					/* 实际 Var 可能包含输入的子集 */
	NRM_SUPERSET,				/* 实际 Var 可能包含输入的超集 */
} NullingRelsMatch;

typedef struct
{
	int			varno;			/* Var 的 RT 索引 */
	AttrNumber	varattno;		/* Var 的属性号 */
	AttrNumber	resno;			/* Var 的 TLE 位置 */
	Bitmapset  *varnullingrels; /* Var 的 varnullingrels */
} tlist_vinfo;

typedef struct
{
	List	   *tlist;			/* 底层目标列表 */
	int			num_vars;		/* 普通 Var 目标列表项的数量 */
	bool		has_ph_vars;	/* 是否存在 PlaceHolderVar 项？ */
	bool		has_non_vars;	/* 是否存在其他项？ */
	tlist_vinfo vars[FLEXIBLE_ARRAY_MEMBER];	/* 包含 num_vars 个项 */
} indexed_tlist;

typedef struct
{
	PlannerInfo *root;
	int			rtoffset;
	double		num_exec;
} fix_scan_expr_context;

typedef struct
{
	PlannerInfo *root;
	indexed_tlist *outer_itlist;
	indexed_tlist *inner_itlist;
	Index		acceptable_rel;
	int			rtoffset;
	NullingRelsMatch nrm_match;
	double		num_exec;
} fix_join_expr_context;

typedef struct
{
	PlannerInfo *root;
	indexed_tlist *subplan_itlist;
	int			newvarno;
	int			rtoffset;
	NullingRelsMatch nrm_match;
	double		num_exec;
} fix_upper_expr_context;

typedef struct
{
	PlannerInfo *root;
	indexed_tlist *subplan_itlist;
	int			newvarno;
} fix_windowagg_cond_context;

/* flatten_rtes_walker() 的上下文信息 */
typedef struct
{
	PlannerGlobal *glob;
	Query	   *query;
} flatten_rtes_walker_context;

/*
 * 在 AlternativeSubPlan 表达式中选择最佳备选方案需要估算该表达式将被
 * 求值的次数。对于计划节点目标列表中的表达式，显然应使用该计划的估算
 * 输出行数；但对于过滤条件（qual）中的表达式，情况则远不明确。由于
 * AlternativeSubPlan 并不常用，我们不想花费太多开销进行此类估算。这里
 * 采用的做法是使用输出行数的两倍。这并非毫无根据：我们知道对于任何
 * SubPlan，clause_selectivity() 都会回退到默认选择率估算值 0.5，因此如果
 * 包含该 SubPlan 的过滤条件是最后才应用的（得益于 order_qual_clauses()，
 * 情况很可能如此），这与用繁琐得多的方式所能得到的估算结果相吻合。显然
 * 还存在许多其他场景，但不值得大费周章去改进该估算，尤其是在我们对
 * SubPlan 过滤条件本身的选择率也没有更好估算的情况下。
 */
#define NUM_EXEC_TLIST(parentplan)  ((parentplan)->plan_rows)
#define NUM_EXEC_QUAL(parentplan)   ((parentplan)->plan_rows * 2.0)

/*
 * 检查 Const 节点是否为 regclass 值。我们也接受普通 OID，因为如果 regclass
 * Const 作为 oideq 或类似操作符的参数，它会被折叠为该类型。（这可能会在
 * 计划的关系依赖列表中引入一些多余的值，但最坏的结果也只是偶尔产生
 * 无谓的重规划。）
 */
#define ISREGCLASSCONST(con) \
	(((con)->consttype == REGCLASSOID || (con)->consttype == OIDOID) && \
	 !(con)->constisnull)

#define fix_scan_list(root, lst, rtoffset, num_exec) \
	((List *) fix_scan_expr(root, (Node *) (lst), rtoffset, num_exec))

static void add_rtes_to_flat_rtable(PlannerInfo *root, bool recursing);
static void flatten_unplanned_rtes(PlannerGlobal *glob, RangeTblEntry *rte);
static bool flatten_rtes_walker(Node *node, flatten_rtes_walker_context *cxt);
static void add_rte_to_flat_rtable(PlannerGlobal *glob, List *rteperminfos,
								   RangeTblEntry *rte);
static Plan *set_plan_refs(PlannerInfo *root, Plan *plan, int rtoffset);
static Plan *set_indexonlyscan_references(PlannerInfo *root,
										  IndexOnlyScan *plan,
										  int rtoffset);
static Plan *set_subqueryscan_references(PlannerInfo *root,
										 SubqueryScan *plan,
										 int rtoffset);
static Plan *clean_up_removed_plan_level(Plan *parent, Plan *child);
static void set_foreignscan_references(PlannerInfo *root,
									   ForeignScan *fscan,
									   int rtoffset);
static void set_customscan_references(PlannerInfo *root,
									  CustomScan *cscan,
									  int rtoffset);
static Plan *set_append_references(PlannerInfo *root,
								   Append *aplan,
								   int rtoffset);
static Plan *set_mergeappend_references(PlannerInfo *root,
										MergeAppend *mplan,
										int rtoffset);
static void set_hash_references(PlannerInfo *root, Plan *plan, int rtoffset);
static Relids offset_relid_set(Relids relids, int rtoffset);
static Node *fix_scan_expr(PlannerInfo *root, Node *node,
						   int rtoffset, double num_exec);
static Node *fix_scan_expr_mutator(Node *node, fix_scan_expr_context *context);
static bool fix_scan_expr_walker(Node *node, fix_scan_expr_context *context);
static void set_join_references(PlannerInfo *root, Join *join, int rtoffset);
static void set_upper_references(PlannerInfo *root, Plan *plan, int rtoffset);
static void set_param_references(PlannerInfo *root, Plan *plan);
static Node *convert_combining_aggrefs(Node *node, void *context);
static void set_dummy_tlist_references(Plan *plan, int rtoffset);
static indexed_tlist *build_tlist_index(List *tlist);
static Var *search_indexed_tlist_for_var(Var *var,
										 indexed_tlist *itlist,
										 int newvarno,
										 int rtoffset,
										 NullingRelsMatch nrm_match);
static Var *search_indexed_tlist_for_phv(PlaceHolderVar *phv,
										 indexed_tlist *itlist,
										 int newvarno,
										 NullingRelsMatch nrm_match);
static Var *search_indexed_tlist_for_non_var(Expr *node,
											 indexed_tlist *itlist,
											 int newvarno);
static Var *search_indexed_tlist_for_sortgroupref(Expr *node,
												  Index sortgroupref,
												  indexed_tlist *itlist,
												  int newvarno);
static List *fix_join_expr(PlannerInfo *root,
						   List *clauses,
						   indexed_tlist *outer_itlist,
						   indexed_tlist *inner_itlist,
						   Index acceptable_rel,
						   int rtoffset,
						   NullingRelsMatch nrm_match,
						   double num_exec);
static Node *fix_join_expr_mutator(Node *node,
								   fix_join_expr_context *context);
static Node *fix_upper_expr(PlannerInfo *root,
							Node *node,
							indexed_tlist *subplan_itlist,
							int newvarno,
							int rtoffset,
							NullingRelsMatch nrm_match,
							double num_exec);
static Node *fix_upper_expr_mutator(Node *node,
									fix_upper_expr_context *context);
static List *set_returning_clause_references(PlannerInfo *root,
											 List *rlist,
											 Plan *topplan,
											 Index resultRelation,
											 int rtoffset);
static List *set_windowagg_runcondition_references(PlannerInfo *root,
												   List *runcondition,
												   Plan *plan);

static void record_elided_node(PlannerGlobal *glob, int plan_node_id,
							   NodeTag elided_type, Bitmapset *relids);


/*****************************************************************************
 *
 * 		子计划引用
 *****************************************************************************/

/*
 * set_plan_references
 *
 * 这是规划器的最终处理阶段。计划树已经构建完成；我们只需为了执行器的
 * 便利而调整一些表示细节：
 *
 * 1. 将各个子查询的范围表展平为单个列表，并清零对执行器无用的
 * RangeTblEntry 字段。
 *
 * 2. 调整扫描节点中的 Var，使其与展平后的范围表保持一致。
 *
 * 3. 调整上层计划节点中的 Var，使其引用各自子计划的输出。
 *
 * 4. 在某些涉及部分聚合或 minmax 聚合优化的情况下，需要调整 Agg 计划
 * 节点中的 Aggref。
 *
 * 5. 既然所有 MULTIEXPR 子计划都已完成规划，将 PARAM_MULTIEXPR 类型的
 * Param 替换为常规的 PARAM_EXEC 参数。
 *
 * 6. 根据预计执行次数，将 AlternativeSubPlan 表达式替换为其中一个
 * 备选方案。
 *
 * 7. 计算操作符的 regproc OID（即查找实现每个操作符的函数）。
 *
 * 8. 创建计划所依赖的具体对象列表。plancache.c 将使用该列表驱动缓存
 * 计划的失效。关系依赖用 OID 表示，其他所有依赖用 PlanInvalItem 表示
 * （此区分源于 shared-inval API）。目前，关系、用户自定义函数和域是唯一
 * 以此方式显式跟踪的对象类型。
 *
 * 9. 为树中的每个计划节点分配唯一 ID。
 *
 * 我们还会执行最后一步优化，即删除未发挥实际作用的 SubqueryScan、
 * Append 和 MergeAppend 计划节点。将其放在最后的原因是，它很难在
 * set_plan_references 之前完成，因为那会破坏 set_upper_references：子计划
 * 顶层目标列表中的 Var 将无法与外层计划树中的 Var 匹配。SubqueryScan 在
 * 外层查询与子查询的变量编号之间起到了必要的缓冲作用……但在展平范围表
 * 之后这不再是问题，因为此时只有一个 rtindex 命名空间。同样，Append 和
 * MergeAppend 在 appendrel 的父子 Var 之间起缓冲作用，但在完成
 * set_plan_references 后就无需再担心这一点了。
 *
 * set_plan_references 会递归遍历整棵计划树。
 *
 * 返回值通常与传入的 Plan 节点相同，但当我们决定不需要传入的 Plan 节点
 * 时，返回值可能不同。
 *
 * 展平后的范围表项会追加到 root->glob->finalrtable。此外，rowmarks 项
 * 会追加到 root->glob->finalrowmarks，ModifyTable 结果关系的 RT 索引会追加
 * 到 root->glob->resultRelations，展平后的 AppendRelInfo 会追加到
 * root->glob->appendRelations。计划依赖项会追加到 root->glob->relationOids
 * （用于关系）和 root->glob->invalItems（用于其他所有对象）。
 *
 * 注意：我们原地修改 Plan 节点，但使用 expression_tree_mutator 来处理
 * 目标列表和过滤条件表达式。我们可以假设 Plan 节点是刚由规划器构建且
 * 未被多重引用的，但对表达式树节点不能如此放心地做出该假设。
 */
Plan *
set_plan_references(PlannerInfo *root, Plan *plan)
{
	Plan	   *result;
	PlannerGlobal *glob = root->glob;
	int			rtoffset = list_length(glob->finalrtable);
	ListCell   *lc;

	/*
	 * 将该查询的全部 RTE 添加到展平后的范围表中。活跃 RTE 的范围表索引会
	 * 增加 rtoffset。（未被 Plan 树引用的其他 RTE 可能会追加在它们之后。）
	 */
	add_rtes_to_flat_rtable(root, false);

	/*
	 * 调整 PlanRowMark 的 RT 索引并添加到最终 rowmarks 列表
	 */
	foreach(lc, root->rowMarks)
	{
		PlanRowMark *rc = lfirst_node(PlanRowMark, lc);
		PlanRowMark *newrc;

		/* 对现有行标记进行合理性检查 */
		Assert(root->simple_rel_array[rc->rti] != NULL &&
			   root->simple_rte_array[rc->rti] != NULL);

		/* 由于所有字段都是标量，浅拷贝即可 */
		newrc = palloc_object(PlanRowMark);
		memcpy(newrc, rc, sizeof(PlanRowMark));

		/* 调整索引……但 *不* 调整 rowmarkId */
		newrc->rti += rtoffset;
		newrc->prti += rtoffset;

		glob->finalrowmarks = lappend(glob->finalrowmarks, newrc);
	}

	/*
	 * 调整 AppendRelInfo 的 RT 索引并添加到最终 appendrels 列表。我们假设
	 * AppendRelInfo 是在规划期间构建的，无需拷贝。
	 */
	foreach(lc, root->append_rel_list)
	{
		AppendRelInfo *appinfo = lfirst_node(AppendRelInfo, lc);

		/* 调整 RT 索引 */
		appinfo->parent_relid += rtoffset;
		appinfo->child_relid += rtoffset;

		/*
		 * 与其调整 translated_vars 项，不如直接丢弃它们。目前执行器和 EXPLAIN
		 * 都不需要这些数据。
		 */
		appinfo->translated_vars = NIL;

		glob->appendRelations = lappend(glob->appendRelations, appinfo);
	}

	/* 如有需要，为处理 AlternativeSubPlan 创建工作区 */
	if (root->hasAlternativeSubPlans)
	{
		root->isAltSubplan = (bool *)
			palloc0(list_length(glob->subplans) * sizeof(bool));
		root->isUsedSubplan = (bool *)
			palloc0(list_length(glob->subplans) * sizeof(bool));
	}

	/* 现在修正 Plan 树 */
	result = set_plan_refs(root, plan, rtoffset);

	/*
	 * 如果存在 AlternativeSubPlan，glob->subplans 中很可能现在有一些未被
	 * 引用的子计划。为了避免后续在这些子计划上浪费开销，将对应的列表项
	 * 设为 NULL 以移除它们。（注意：我们不能在处理某个 AlternativeSubPlan 时
	 * 立即这样做，因为该 AlternativeSubPlan 可能存在多个副本，且它们可能被
	 * 解析为不同的备选方案。）
	 */
	if (root->hasAlternativeSubPlans)
	{
		foreach(lc, glob->subplans)
		{
			int			ndx = foreach_current_index(lc);

			/*
			 * 如果某子计划曾被当前查询层的某个 AlternativeSubPlan 使用，但未被任何
			 * AlternativeSubPlan 选为最佳方案，则我们不需要它。不要触碰不属于
			 * AlternativeSubPlan 的子计划。
			 */
			if (root->isAltSubplan[ndx] && !root->isUsedSubplan[ndx])
				lfirst(lc) = NULL;
		}
	}

	return result;
}

/*
 * 从计划的范围表中提取 RangeTblEntry，并添加到展平后的 rtable 中
 *
 * 此函数可能递归进入子查询计划；若如此，则 "recursing" 为 true。
 *
 * 这里似乎也是将该查询的 RTEPermissionInfo 添加到展平后的 rteperminfos
 * 的合适位置。
 */
static void
add_rtes_to_flat_rtable(PlannerInfo *root, bool recursing)
{
	PlannerGlobal *glob = root->glob;
	Index		rti;
	ListCell   *lc;

	/*
	 * 记录足够的信息，以便查看最终范围表的代码理解其构建方式。（如果
	 * finalrtable 仍为 NIL，则这是最顶层的 PlannerInfo，它始终具有
	 * plan_name == NULL 和 rtoffset == 0；我们省略这个退化的列表项。）
	 */
	if (root->glob->finalrtable != NIL)
	{
		SubPlanRTInfo *rtinfo = makeNode(SubPlanRTInfo);

		rtinfo->plan_name = root->plan_name;
		rtinfo->rtoffset = list_length(root->glob->finalrtable);

		/* 当 recursing = true 时，这是一个未规划或哑（dummy）子查询。 */
		rtinfo->dummy = recursing;

		root->glob->subrtinfos = lappend(root->glob->subrtinfos, rtinfo);
	}

	/*
	 * 将该查询自身的 RTE 添加到展平后的范围表中。
	 *
	 * 在顶层，我们必须添加所有 RTE，使它们在展平后范围表中的索引与原始索引
	 * 相匹配。递归时，我们只关心提取关系 RTE（以及曾经是关系 RTE 的子查询
	 * RTE）。
	 */
	foreach(lc, root->parse->rtable)
	{
		RangeTblEntry *rte = (RangeTblEntry *) lfirst(lc);

		if (!recursing || rte->rtekind == RTE_RELATION ||
			(rte->rtekind == RTE_SUBQUERY && OidIsValid(rte->relid)))
			add_rte_to_flat_rtable(glob, root->parse->rteperminfos, rte);
	}

	/*
	 * 如果存在任何死子查询，它们不会在 Plan 树中被引用，因此我们必须单独将
	 * 其中包含的 RTE 添加到展平后的 rtable 中。（如果不这样做，执行器就不会
	 * 对这类子查询中提及的表执行预期的权限检查。）
	 *
	 * 注意：对范围表的这一遍遍历不能与上一遍合并，因为那样会打乱展平后范围表
	 * 中活跃 RTE 的编号。
	 */
	rti = 1;
	foreach(lc, root->parse->rtable)
	{
		RangeTblEntry *rte = (RangeTblEntry *) lfirst(lc);

		/*
		 * 我们应忽略继承父表 RTE：它们的内容已经被上拉到我们的范围表中。同时
		 * 忽略任何没有匹配 RelOptInfo 的子查询 RTE，因为它们同样已经被上拉。
		 */
		if (rte->rtekind == RTE_SUBQUERY && !rte->inh &&
			rti < root->simple_rel_array_size)
		{
			RelOptInfo *rel = root->simple_rel_array[rti];

			if (rel != NULL)
			{
				Assert(rel->relid == rti);	/* 对数组进行合理性检查 */

				/*
				 * 如果子查询在当前查询层因自相矛盾的约束而被排除，它可能根本从未被规划
				 * 过。这种情况下调用 flatten_unplanned_rtes。
				 *
				 * 如果它已被规划但结果关系是哑（dummy）关系，我们假设它已从计划树中省略
				 * （见 set_subquery_pathlist），并递归以将其 RTE 上拉。
				 *
				 * 否则，它应该由计划树中某处的 SubqueryScan 节点表示，我们会在处理该
				 * 计划节点时上拉其 RTE。
				 *
				 * 然而，如果当前正在递归，那么无论该子查询是否为哑子查询，我们都应该
				 * 上拉其 RTE，因为我们已经发现某个上层查询层将其视为哑查询，因此我们
				 * 根本不会扫描当前层的计划树。
				 */
				if (rel->subroot == NULL)
					flatten_unplanned_rtes(glob, rte);
				else if (recursing ||
						 IS_DUMMY_REL(fetch_upper_rel(rel->subroot,
													  UPPERREL_FINAL, NULL)))
					add_rtes_to_flat_rtable(rel->subroot, true);
			}
		}
		rti++;
	}
}

/*
 * 从根本未被规划过的子查询中提取 RangeTblEntry
 */

static void
flatten_unplanned_rtes(PlannerGlobal *glob, RangeTblEntry *rte)
{
	flatten_rtes_walker_context cxt = {glob, rte->subquery};

	/* 使用 query_tree_walker 查找语法解析树中的所有 RTE */
	(void) query_tree_walker(rte->subquery,
							 flatten_rtes_walker,
							 &cxt,
							 QTW_EXAMINE_RTES_BEFORE);
}

static bool
flatten_rtes_walker(Node *node, flatten_rtes_walker_context *cxt)
{
	if (node == NULL)
		return false;
	if (IsA(node, RangeTblEntry))
	{
		RangeTblEntry *rte = (RangeTblEntry *) node;

		/* 同上，我们只需保存关系 RTE 和曾经是关系的 RTE */
		if (rte->rtekind == RTE_RELATION ||
			(rte->rtekind == RTE_SUBQUERY && OidIsValid(rte->relid)))
			add_rte_to_flat_rtable(cxt->glob, cxt->query->rteperminfos, rte);
		return false;
	}
	if (IsA(node, Query))
	{
		/*
		 * 递归进入子查询。必须将 cxt->query 更新为该查询，使 rtable 和
		 * rteperminfos 彼此对应。
		 */
		Query	   *save_query = cxt->query;
		bool		result;

		cxt->query = (Query *) node;
		result = query_tree_walker((Query *) node,
								   flatten_rtes_walker,
								   cxt,
								   QTW_EXAMINE_RTES_BEFORE);
		cxt->query = save_query;
		return result;
	}
	return expression_tree_walker(node, flatten_rtes_walker, cxt);
}

/*
 * 将给定 RTE（的副本）添加到最终范围表中，并将相应的 RTEPermissionInfo
 * （如有）添加到最终 rteperminfos 中。
 *
 * 在展平后的范围表中，我们清零执行器不需要的子结构指针；这可以减少缓存
 * 计划的存储空间和拷贝代价。我们仅保留 EXPLAIN 所需的 ctename、alias、
 * eref Alias 字段，以及执行器获取该 RTE 的 RTEPermissionInfo 所需的
 * perminfoindex。
 */
static void
add_rte_to_flat_rtable(PlannerGlobal *glob, List *rteperminfos,
					   RangeTblEntry *rte)
{
	RangeTblEntry *newrte;

	/* 浅拷贝以复制所有标量字段 */
	newrte = palloc_object(RangeTblEntry);
	memcpy(newrte, rte, sizeof(RangeTblEntry));

	/* 清零不需要的子结构 */
	newrte->tablesample = NULL;
	newrte->subquery = NULL;
	newrte->joinaliasvars = NIL;
	newrte->joinleftcols = NIL;
	newrte->joinrightcols = NIL;
	newrte->join_using_alias = NULL;
	newrte->functions = NIL;
	newrte->tablefunc = NULL;
	newrte->values_lists = NIL;
	newrte->coltypes = NIL;
	newrte->coltypmods = NIL;
	newrte->colcollations = NIL;
	newrte->groupexprs = NIL;
	newrte->securityQuals = NIL;

	glob->finalrtable = lappend(glob->finalrtable, newrte);

	/*
	 * 如果这是一个普通关系 RTE（或曾经是视图引用的子查询），则将该关系的
	 * OID 添加到 relationOids。同时将其新的 RT 索引添加到执行期间可能被访问
	 * 的关系集合中。
	 *
	 * 即使该 RTE 在计划树中未被引用，我们也会这样做；这对应于诸如被展开的
	 * 视图、被约束排除消除的子表等情况。此类关系上的模式失效仍必须强制重新
	 * 构建计划。
	 *
	 * 注意我们不刻意避免产生重复的列表项。虽然可以去重，但开销可能高于收益。
	 */
	if (newrte->rtekind == RTE_RELATION ||
		(newrte->rtekind == RTE_SUBQUERY && OidIsValid(newrte->relid)))
	{
		glob->relationOids = lappend_oid(glob->relationOids, newrte->relid);
		glob->allRelids = bms_add_member(glob->allRelids,
										 list_length(glob->finalrtable));
	}

	/*
	 * 将与此 RTE 对应的 RTEPermissionInfo（如有）的副本添加到展平后的全局
	 * 列表中。
	 */
	if (rte->perminfoindex > 0)
	{
		RTEPermissionInfo *perminfo;
		RTEPermissionInfo *newperminfo;

		/* 从当前查询的 rteperminfos 中获取现有项。 */
		perminfo = getRTEPermissionInfo(rteperminfos, newrte);

		/*
		 * 在 finalrteperminfos 中添加新项，并将现有项的内容拷贝进去。注意
		 * addRTEPermissionInfo() 还会更新 newrte->perminfoindex，使其指向
		 * finalrteperminfos 中的 newperminfo。
		 */
		newrte->perminfoindex = 0;	/* addRTEPermissionInfo() 要求置零 */
		newperminfo = addRTEPermissionInfo(&glob->finalrteperminfos, newrte);
		memcpy(newperminfo, perminfo, sizeof(RTEPermissionInfo));
	}
}

/*
 * set_plan_refs：递归遍历单个子查询层的 Plan 节点
 */
static Plan *
set_plan_refs(PlannerInfo *root, Plan *plan, int rtoffset)
{
	ListCell   *l;

	if (plan == NULL)
		return NULL;

	/* 为该节点分配唯一 ID。 */
	plan->plan_node_id = root->glob->lastPlanNodeId++;

	/*
	 * 针对特定计划类型的修正
	 */
	switch (nodeTag(plan))
	{
		case T_SeqScan:
			{
				SeqScan    *splan = (SeqScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
			}
			break;
		case T_SampleScan:
			{
				SampleScan *splan = (SampleScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
				splan->tablesample = (TableSampleClause *)
					fix_scan_expr(root, (Node *) splan->tablesample,
								  rtoffset, 1);
			}
			break;
		case T_IndexScan:
			{
				IndexScan  *splan = (IndexScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
				splan->indexqual =
					fix_scan_list(root, splan->indexqual,
								  rtoffset, 1);
				splan->indexqualorig =
					fix_scan_list(root, splan->indexqualorig,
								  rtoffset, NUM_EXEC_QUAL(plan));
				splan->indexorderby =
					fix_scan_list(root, splan->indexorderby,
								  rtoffset, 1);
				splan->indexorderbyorig =
					fix_scan_list(root, splan->indexorderbyorig,
								  rtoffset, NUM_EXEC_QUAL(plan));
			}
			break;
		case T_IndexOnlyScan:
			{
				IndexOnlyScan *splan = (IndexOnlyScan *) plan;

				return set_indexonlyscan_references(root, splan, rtoffset);
			}
			break;
		case T_BitmapIndexScan:
			{
				BitmapIndexScan *splan = (BitmapIndexScan *) plan;

				splan->scan.scanrelid += rtoffset;
				/* 无需修正 targetlist 和 qual */
				Assert(splan->scan.plan.targetlist == NIL);
				Assert(splan->scan.plan.qual == NIL);
				splan->indexqual =
					fix_scan_list(root, splan->indexqual, rtoffset, 1);
				splan->indexqualorig =
					fix_scan_list(root, splan->indexqualorig,
								  rtoffset, NUM_EXEC_QUAL(plan));
			}
			break;
		case T_BitmapHeapScan:
			{
				BitmapHeapScan *splan = (BitmapHeapScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
				splan->bitmapqualorig =
					fix_scan_list(root, splan->bitmapqualorig,
								  rtoffset, NUM_EXEC_QUAL(plan));
			}
			break;
		case T_TidScan:
			{
				TidScan    *splan = (TidScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
				splan->tidquals =
					fix_scan_list(root, splan->tidquals,
								  rtoffset, 1);
			}
			break;
		case T_TidRangeScan:
			{
				TidRangeScan *splan = (TidRangeScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
				splan->tidrangequals =
					fix_scan_list(root, splan->tidrangequals,
								  rtoffset, 1);
			}
			break;
		case T_SubqueryScan:
			/* 需要特殊处理，参见下文注释 */
			return set_subqueryscan_references(root,
											   (SubqueryScan *) plan,
											   rtoffset);
		case T_FunctionScan:
			{
				FunctionScan *splan = (FunctionScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
				splan->functions =
					fix_scan_list(root, splan->functions, rtoffset, 1);
			}
			break;
		case T_TableFuncScan:
			{
				TableFuncScan *splan = (TableFuncScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
				splan->tablefunc = (TableFunc *)
					fix_scan_expr(root, (Node *) splan->tablefunc,
								  rtoffset, 1);
			}
			break;
		case T_ValuesScan:
			{
				ValuesScan *splan = (ValuesScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
				splan->values_lists =
					fix_scan_list(root, splan->values_lists,
								  rtoffset, 1);
			}
			break;
		case T_CteScan:
			{
				CteScan    *splan = (CteScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
			}
			break;
		case T_NamedTuplestoreScan:
			{
				NamedTuplestoreScan *splan = (NamedTuplestoreScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
			}
			break;
		case T_WorkTableScan:
			{
				WorkTableScan *splan = (WorkTableScan *) plan;

				splan->scan.scanrelid += rtoffset;
				splan->scan.plan.targetlist =
					fix_scan_list(root, splan->scan.plan.targetlist,
								  rtoffset, NUM_EXEC_TLIST(plan));
				splan->scan.plan.qual =
					fix_scan_list(root, splan->scan.plan.qual,
								  rtoffset, NUM_EXEC_QUAL(plan));
			}
			break;
		case T_ForeignScan:
			set_foreignscan_references(root, (ForeignScan *) plan, rtoffset);
			break;
		case T_CustomScan:
			set_customscan_references(root, (CustomScan *) plan, rtoffset);
			break;

		case T_NestLoop:
		case T_MergeJoin:
		case T_HashJoin:
			set_join_references(root, (Join *) plan, rtoffset);
			break;

		case T_Gather:
		case T_GatherMerge:
			{
				set_upper_references(root, plan, rtoffset);
				set_param_references(root, plan);
			}
			break;

		case T_Hash:
			set_hash_references(root, plan, rtoffset);
			break;

		case T_Memoize:
			{
				Memoize    *mplan = (Memoize *) plan;

				/*
				 * Memoize 不对目标列表求值。它直接使用其外层子节点的同一目标列表。
				 */
				set_dummy_tlist_references(plan, rtoffset);

				mplan->param_exprs = fix_scan_list(root, mplan->param_exprs,
												   rtoffset,
												   NUM_EXEC_TLIST(plan));
				break;
			}

		case T_Material:
		case T_Sort:
		case T_IncrementalSort:
		case T_Unique:
		case T_SetOp:

			/*
			 * 这些计划类型实际上不会对其目标列表求值，因为它们直接返回未修改的输入
			 * 元组。尽管执行器不会使用该目标列表，我们仍将其修正以供 EXPLAIN 可能
			 * 使用（更不用说便于调试——错误的 varno 非常令人困惑）。
			 */
			set_dummy_tlist_references(plan, rtoffset);

			/*
			 * 由于这些计划类型也不检查过滤条件（qual），因此它们上面不应附带任何
			 * qual 表达式。
			 */
			Assert(plan->qual == NIL);
			break;
		case T_LockRows:
			{
				LockRows   *splan = (LockRows *) plan;

				/*
				 * 与上述计划类型一样，LockRows 不对 tlist 或 qual 求值。但我们必须修正其
				 * rowmarks 中的 RT 索引。
				 */
				set_dummy_tlist_references(plan, rtoffset);
				Assert(splan->plan.qual == NIL);

				foreach(l, splan->rowMarks)
				{
					PlanRowMark *rc = (PlanRowMark *) lfirst(l);

					rc->rti += rtoffset;
					rc->prti += rtoffset;
				}
			}
			break;
		case T_Limit:
			{
				Limit	   *splan = (Limit *) plan;

				/*
				 * 与上述计划类型一样，Limit 不对 tlist 或 qual 求值。但它确实有用于
				 * limit/offset 的有效表达式；而且这些表达式不能包含子计划变量引用，因此
				 * fix_scan_expr 适用于它们。
				 */
				set_dummy_tlist_references(plan, rtoffset);
				Assert(splan->plan.qual == NIL);

				splan->limitOffset =
					fix_scan_expr(root, splan->limitOffset, rtoffset, 1);
				splan->limitCount =
					fix_scan_expr(root, splan->limitCount, rtoffset, 1);
			}
			break;
		case T_Agg:
			{
				Agg		   *agg = (Agg *) plan;

				/*
				 * 如果该节点正在合并部分聚合结果，我们必须转换其 Aggref，使其引用将从
				 * 子计划节点获取的部分聚合子表达式。
				 */
				if (DO_AGGSPLIT_COMBINE(agg->aggsplit))
				{
					plan->targetlist = (List *)
						convert_combining_aggrefs((Node *) plan->targetlist,
												  NULL);
					plan->qual = (List *)
						convert_combining_aggrefs((Node *) plan->qual,
												  NULL);
				}

				set_upper_references(root, plan, rtoffset);
			}
			break;
		case T_Group:
			set_upper_references(root, plan, rtoffset);
			break;
		case T_WindowAgg:
			{
				WindowAgg  *wplan = (WindowAgg *) plan;

				/*
				 * 调整 WindowAgg 的运行条件，将 WindowFunc 引用替换为对扫描槽中 Var 的
				 * 引用，这样执行器在求值 runCondition 时，会从刚刚存入结果的槽中获取
				 * WindowFunc 的值，而不是重新计算一遍 WindowFunc。
				 */
				wplan->runCondition = set_windowagg_runcondition_references(root,
																			wplan->runCondition,
																			(Plan *) wplan);

				set_upper_references(root, plan, rtoffset);

				/*
				 * 与 Limit 节点的 limit/offset 表达式一样，WindowAgg 拥有帧偏移表达式，
				 * 这些表达式不能包含子计划变量引用，因此 fix_scan_expr 适用于它们。
				 */
				wplan->startOffset =
					fix_scan_expr(root, wplan->startOffset, rtoffset, 1);
				wplan->endOffset =
					fix_scan_expr(root, wplan->endOffset, rtoffset, 1);
				wplan->runCondition = fix_scan_list(root,
													wplan->runCondition,
													rtoffset,
													NUM_EXEC_TLIST(plan));
				wplan->runConditionOrig = fix_scan_list(root,
														wplan->runConditionOrig,
														rtoffset,
														NUM_EXEC_TLIST(plan));
			}
			break;
		case T_Result:
			{
				Result	   *splan = (Result *) plan;

				/*
				 * Result 可能有也可能没有子计划；如果没有，它更像扫描节点而不是上层节点。
				 */
				if (splan->plan.lefttree != NULL)
					set_upper_references(root, plan, rtoffset);
				else
				{
					/*
					 * 无子节点 Result 的 tlist 可能包含未解析的 ROWID_VAR Var，以防它代表一个
					 * 因约束排除而完全为空的目标关系。将此类 Var 替换为空常量，就像在不支持
					 * 它们的叶子扫描节点上已解析过一样。我们本可以让 fix_scan_expr 来做这件
					 * 事，但由于预期该情况仅会在此处出现，在此处做特殊处理并保留
					 * fix_scan_expr 不应见到 ROWID_VAR 的断言似乎更为安全。
					 *
					 * 我们还必须处理集合操作被短路而产生哑（dummy）Result 节点的情况。
					 * prepunion.c 对集合操作目标列表使用 varno==0。参见
					 * generate_setop_tlist() 和 generate_setop_tlist()。此处我们将其重写为
					 * varno==1，即第一个集合操作子节点的 varno。否则，EXPLAIN 在显示哑集合
					 * 操作的目标列表时将遇到困难。
					 */
					foreach(l, splan->plan.targetlist)
					{
						TargetEntry *tle = (TargetEntry *) lfirst(l);
						Var		   *var = (Var *) tle->expr;

						if (var && IsA(var, Var))
						{
							if (var->varno == ROWID_VAR)
								tle->expr = (Expr *) makeNullConst(var->vartype,
																   var->vartypmod,
																   var->varcollid);
							else if (var->varno == 0)
								tle->expr = (Expr *) makeVar(1,
															 var->varattno,
															 var->vartype,
															 var->vartypmod,
															 var->varcollid,
															 var->varlevelsup);
						}
					}

					splan->plan.targetlist =
						fix_scan_list(root, splan->plan.targetlist,
									  rtoffset, NUM_EXEC_TLIST(plan));
					splan->plan.qual =
						fix_scan_list(root, splan->plan.qual,
									  rtoffset, NUM_EXEC_QUAL(plan));
				}
				/* resconstantqual 不能包含任何子计划变量引用 */
				splan->resconstantqual =
					fix_scan_expr(root, splan->resconstantqual, rtoffset, 1);
				/* 调整 relids 集合 */
				splan->relids = offset_relid_set(splan->relids, rtoffset);
			}
			break;
		case T_ProjectSet:
			set_upper_references(root, plan, rtoffset);
			break;
		case T_ModifyTable:
			{
				ModifyTable *splan = (ModifyTable *) plan;
				Plan	   *subplan = outerPlan(splan);

				Assert(splan->plan.targetlist == NIL);
				Assert(splan->plan.qual == NIL);

				splan->withCheckOptionLists =
					fix_scan_list(root, splan->withCheckOptionLists,
								  rtoffset, 1);

				if (splan->returningLists)
				{
					List	   *newRL = NIL;
					ListCell   *lcrl,
							   *lcrr;

					/*
					 * 将每个结果关系对应的 returningList 传递给
					 * set_returning_clause_references()。
					 */
					Assert(list_length(splan->returningLists) == list_length(splan->resultRelations));
					forboth(lcrl, splan->returningLists,
							lcrr, splan->resultRelations)
					{
						List	   *rlist = (List *) lfirst(lcrl);
						Index		resultrel = lfirst_int(lcrr);

						rlist = set_returning_clause_references(root,
																rlist,
																subplan,
																resultrel,
																rtoffset);
						newRL = lappend(newRL, rlist);
					}
					splan->returningLists = newRL;

					/*
					 * 将可见的计划目标列表设置为与第一个 RETURNING 列表相同。这主要是供
					 * EXPLAIN 使用；执行器不会执行该目标列表，尽管确实会用它来准备节点的结果
					 * 元组槽。我们将此步骤推迟到这里，以免对相同的目标列表调用两次
					 * set_returning_clause_references()。
					 */
					splan->plan.targetlist = copyObject(linitial(newRL));
				}

				/*
				 * 我们将带 ON CONFLICT 的 ModifyTable 视为一种 "伪连接"，其中内侧是
				 * EXCLUDED 元组。因此使用 fix_join_expr 将相关变量设置为 INNER_VAR。我们
				 * 明确不创建任何 OUTER_VAR，因为 RETURNING 已经使用了它们，避免冲突似乎
				 * 更好。
				 */
				if (splan->onConflictAction == ONCONFLICT_UPDATE ||
					splan->onConflictAction == ONCONFLICT_SELECT)
				{
					indexed_tlist *itlist;

					itlist = build_tlist_index(splan->exclRelTlist);

					splan->onConflictSet =
						fix_join_expr(root, splan->onConflictSet,
									  NULL, itlist,
									  linitial_int(splan->resultRelations),
									  rtoffset, NRM_EQUAL, NUM_EXEC_QUAL(plan));

					splan->onConflictWhere = (Node *)
						fix_join_expr(root, (List *) splan->onConflictWhere,
									  NULL, itlist,
									  linitial_int(splan->resultRelations),
									  rtoffset, NRM_EQUAL, NUM_EXEC_QUAL(plan));

					pfree(itlist);

					splan->exclRelTlist =
						fix_scan_list(root, splan->exclRelTlist, rtoffset, 1);
				}

				/*
				 * MERGE 语句通过在目标关系和源关系（可能是普通关系或子查询）之间执行
				 * 右连接来生成目标行。MERGE 语句的 INSERT 和 UPDATE 动作需要访问源关系
				 * 的列。我们安排将源关系属性作为 INNER_VAR 提供，将目标关系属性从扫描
				 * 元组提供。
				 */
				if (splan->mergeActionLists != NIL)
				{
					List	   *newMJC = NIL;
					ListCell   *lca,
							   *lcj,
							   *lcr;

					/*
					 * 修正各个动作节点的 targetList，使所谓的 "源关系" Var 作为 INNER_VAR
					 * 引用。注意，为使此机制在执行期间正常工作，必须将 ecxt_innertuple 设置为
					 * 执行子计划所获得的元组，该元组构成了 "源关系"。
					 *
					 * 我们保持来自结果关系（即目标关系）的 Var 不变，也就是说这些 Var 将从
					 * 扫描槽中提取。因此在执行期间，我们必须确保 ecxt_scantuple 已被正确
					 * 设置，以指向来自目标关系的元组。
					 */
					indexed_tlist *itlist;

					itlist = build_tlist_index(subplan->targetlist);

					forthree(lca, splan->mergeActionLists,
							 lcj, splan->mergeJoinConditions,
							 lcr, splan->resultRelations)
					{
						List	   *mergeActionList = lfirst(lca);
						Node	   *mergeJoinCondition = lfirst(lcj);
						Index		resultrel = lfirst_int(lcr);

						foreach(l, mergeActionList)
						{
							MergeAction *action = (MergeAction *) lfirst(l);

							/* 修正每个动作的 targetList。 */
							action->targetList = fix_join_expr(root,
															   action->targetList,
															   NULL, itlist,
															   resultrel,
															   rtoffset,
															   NRM_EQUAL,
															   NUM_EXEC_TLIST(plan));

							/* 同时修正过滤条件（qual）。 */
							action->qual = (Node *) fix_join_expr(root,
																  (List *) action->qual,
																  NULL, itlist,
																  resultrel,
																  rtoffset,
																  NRM_EQUAL,
																  NUM_EXEC_QUAL(plan));
						}

						/* 同时修正连接条件。 */
						mergeJoinCondition = (Node *)
							fix_join_expr(root,
										  (List *) mergeJoinCondition,
										  NULL, itlist,
										  resultrel,
										  rtoffset,
										  NRM_EQUAL,
										  NUM_EXEC_QUAL(plan));
						newMJC = lappend(newMJC, mergeJoinCondition);
					}
					splan->mergeJoinConditions = newMJC;
				}

				splan->nominalRelation += rtoffset;
				if (splan->rootRelation)
					splan->rootRelation += rtoffset;
				splan->exclRelRTI += rtoffset;

				foreach(l, splan->resultRelations)
				{
					lfirst_int(l) += rtoffset;
				}
				foreach(l, splan->rowMarks)
				{
					PlanRowMark *rc = (PlanRowMark *) lfirst(l);

					rc->rti += rtoffset;
					rc->prti += rtoffset;
				}

				/*
				 * 将该 ModifyTable 节点的最终结果关系 RT 索引追加到计划的全局列表中。
				 */
				root->glob->resultRelations =
					list_concat(root->glob->resultRelations,
								splan->resultRelations);
				if (splan->rootRelation)
				{
					root->glob->resultRelations =
						lappend_int(root->glob->resultRelations,
									splan->rootRelation);
				}
			}
			break;
		case T_Append:
			/* 需要特殊处理，参见下文注释 */
			return set_append_references(root,
										 (Append *) plan,
										 rtoffset);
		case T_MergeAppend:
			/* 需要特殊处理，参见下文注释 */
			return set_mergeappend_references(root,
											  (MergeAppend *) plan,
											  rtoffset);
		case T_RecursiveUnion:
			/* 该节点也不对目标列表求值或检查过滤条件（qual） */
			set_dummy_tlist_references(plan, rtoffset);
			Assert(plan->qual == NIL);
			break;
		case T_BitmapAnd:
			{
				BitmapAnd  *splan = (BitmapAnd *) plan;

				/* BitmapAnd 的工作方式与 Append 类似，但没有 tlist */
				Assert(splan->plan.targetlist == NIL);
				Assert(splan->plan.qual == NIL);
				foreach(l, splan->bitmapplans)
				{
					lfirst(l) = set_plan_refs(root,
											  (Plan *) lfirst(l),
											  rtoffset);
				}
			}
			break;
		case T_BitmapOr:
			{
				BitmapOr   *splan = (BitmapOr *) plan;

				/* BitmapOr 的工作方式与 Append 类似，但没有 tlist */
				Assert(splan->plan.targetlist == NIL);
				Assert(splan->plan.qual == NIL);
				foreach(l, splan->bitmapplans)
				{
					lfirst(l) = set_plan_refs(root,
											  (Plan *) lfirst(l),
											  rtoffset);
				}
			}
			break;
		default:
			elog(ERROR, "unrecognized node type: %d",
				 (int) nodeTag(plan));
			break;
	}

	/*
	 * 现在递归进入子计划（如有）
	 *
	 * 注意：必须在设置完当前计划 tlist 和 qual 中的子计划引用之后，再递归
	 * 进入子计划。如果自底向上地调整引用，那么我们就无法将当前计划的 Var
	 * 节点与子节点中已被修改的节点进行匹配。
	 */
	plan->lefttree = set_plan_refs(root, plan->lefttree, rtoffset);
	plan->righttree = set_plan_refs(root, plan->righttree, rtoffset);

	return plan;
}

/*
 * set_indexonlyscan_references
 * 		对 IndexOnlyScan 执行 set_plan_references 处理
 *
 * 这与普通 IndexScan 的处理不同，因为我们必须将引用堆的 Var 转换为引用
 * 索引的 Var。我们可以借助描述索引列的目标列表，复用 fix_upper_expr 机制
 * 来实现这一点。
 */
static Plan *
set_indexonlyscan_references(PlannerInfo *root,
							 IndexOnlyScan *plan,
							 int rtoffset)
{
	indexed_tlist *index_itlist;
	List	   *stripped_indextlist;
	ListCell   *lc;

	/*
	 * 计划节点的 targetlist、qual 和 recheckqual 中的 Var 只能引用索引访问方法
	 * （AM）实际能够返回的列。为此，从索引化 tlist 中移除不可返回的列（这些
	 * 列被标记为 resjunk）。我们可以直接丢弃它们，因为 indexed_tlist 机制关注
	 * 的是 TLE 的 resno，而不是物理列表位置。
	 */
	stripped_indextlist = NIL;
	foreach(lc, plan->indextlist)
	{
		TargetEntry *indextle = (TargetEntry *) lfirst(lc);

		if (!indextle->resjunk)
			stripped_indextlist = lappend(stripped_indextlist, indextle);
	}

	index_itlist = build_tlist_index(stripped_indextlist);

	plan->scan.scanrelid += rtoffset;
	plan->scan.plan.targetlist = (List *)
		fix_upper_expr(root,
					   (Node *) plan->scan.plan.targetlist,
					   index_itlist,
					   INDEX_VAR,
					   rtoffset,
					   NRM_EQUAL,
					   NUM_EXEC_TLIST((Plan *) plan));
	plan->scan.plan.qual = (List *)
		fix_upper_expr(root,
					   (Node *) plan->scan.plan.qual,
					   index_itlist,
					   INDEX_VAR,
					   rtoffset,
					   NRM_EQUAL,
					   NUM_EXEC_QUAL((Plan *) plan));
	plan->recheckqual = (List *)
		fix_upper_expr(root,
					   (Node *) plan->recheckqual,
					   index_itlist,
					   INDEX_VAR,
					   rtoffset,
					   NRM_EQUAL,
					   NUM_EXEC_QUAL((Plan *) plan));
	/* indexqual 已被转换为引用索引列 */
	plan->indexqual = fix_scan_list(root, plan->indexqual,
									rtoffset, 1);
	/* indexorderby 已被转换为引用索引列 */
	plan->indexorderby = fix_scan_list(root, plan->indexorderby,
									   rtoffset, 1);
	/* indextlist 不得被转换为引用索引列 */
	plan->indextlist = fix_scan_list(root, plan->indextlist,
									 rtoffset, NUM_EXEC_TLIST((Plan *) plan));

	pfree(index_itlist);

	return (Plan *) plan;
}

/*
 * set_subqueryscan_references
 * 		对 SubqueryScan 执行 set_plan_references 处理
 *
 * 我们尝试完全去除 SubqueryScan；如果不能，则必须对其执行常规处理。
 */
static Plan *
set_subqueryscan_references(PlannerInfo *root,
							SubqueryScan *plan,
							int rtoffset)
{
	RelOptInfo *rel;
	Plan	   *result;

	/* 需要查找子查询的 RelOptInfo，因为我们需要其 subroot */
	rel = find_base_rel(root, plan->scan.scanrelid);

	/* 递归处理子计划 */
	plan->subplan = set_plan_references(rel->subroot, plan->subplan);

	if (trivial_subqueryscan(plan))
	{
		Index		scanrelid;

		/*
		 * 我们可以省略 SubqueryScan 节点，直接上拉其子计划。
		 */
		result = clean_up_removed_plan_level((Plan *) plan, plan->subplan);

		/* 记录我们移除了一个 SubqueryScan */
		scanrelid = plan->scan.scanrelid + rtoffset;
		record_elided_node(root->glob, plan->subplan->plan_node_id,
						   T_SubqueryScan, bms_make_singleton(scanrelid));
	}
	else
	{
		/*
		 * 保留 SubqueryScan 节点。我们必须执行 set_plan_references 原本会对其执行
		 * 的处理。注意这里不调用 set_upper_references()，因为 SubqueryScan 在创建
		 * 之初就始终带有对其子计划输出的正确引用。
		 */
		plan->scan.scanrelid += rtoffset;
		plan->scan.plan.targetlist =
			fix_scan_list(root, plan->scan.plan.targetlist,
						  rtoffset, NUM_EXEC_TLIST((Plan *) plan));
		plan->scan.plan.qual =
			fix_scan_list(root, plan->scan.plan.qual,
						  rtoffset, NUM_EXEC_QUAL((Plan *) plan));

		result = (Plan *) plan;
	}

	return result;
}

/*
 * trivial_subqueryscan
 * 		检测 SubqueryScan 是否可以从计划树中删除。
 *
 * 如果它没有需要检查的过滤条件（qual），且目标列表只是原样输出子计划的
 * 结果，我们就可以将其删除。
 *
 * 此函数可以在 set_subqueryscan_references() 之前由 create_append_plan()
 * 的辅助函数 mark_async_capable_plan() 调用，以判断作为 Append 节点子节点的
 * SubqueryScan 是否是平凡的。因此我们将结果缓存在 SubqueryScan 节点中，
 * 以避免重复计算。
 *
 * 注意：从 mark_async_capable_plan() 调用时，我们在对 SubqueryScan 节点
 * 运行 finalize_plan()（如有需要）以及对子计划树运行 set_plan_references()
 * 之前就判定结果，但这是安全的，因为：
 * 1) finalize_plan() 不会修改 SubqueryScan 节点（或子计划树中任何计划节点）
 * 	  的 tlist 或 qual，
 * 2) set_plan_references() 会修改子计划树中每个计划节点的 tlist，但会让
 * 	  const/resjunk 列保持为 const/resjunk 列，并保留 tlist 的长度和顺序，
 * 3) set_plan_references() 可能会从子计划树中删除诸如 Append 或 MergeAppend
 * 	  之类的最顶层计划节点并上拉子计划节点，但在那种情况下，子计划节点的
 * 	  tlist 与父节点完全匹配。
 */
bool
trivial_subqueryscan(SubqueryScan *plan)
{
	int			attrno;
	ListCell   *lp,
			   *lc;

	/* 我们可能已经检测过这一点；若是如此则复用结果 */
	if (plan->scanstatus == SUBQUERY_SCAN_TRIVIAL)
		return true;
	if (plan->scanstatus == SUBQUERY_SCAN_NONTRIVIAL)
		return false;
	Assert(plan->scanstatus == SUBQUERY_SCAN_UNKNOWN);
	/* 最初将 SubqueryScan 标记为不可从计划树中删除 */
	plan->scanstatus = SUBQUERY_SCAN_NONTRIVIAL;

	if (plan->scan.plan.qual != NIL)
		return false;

	if (list_length(plan->scan.plan.targetlist) !=
		list_length(plan->subplan->targetlist))
		return false;			/* tlist 长度不一致 */

	attrno = 1;
	forboth(lp, plan->scan.plan.targetlist, lc, plan->subplan->targetlist)
	{
		TargetEntry *ptle = (TargetEntry *) lfirst(lp);
		TargetEntry *ctle = (TargetEntry *) lfirst(lc);

		if (ptle->resjunk != ctle->resjunk)
			return false;		/* tlist 的 junk 状态不匹配 */

		/*
		 * 我们既接受引用子计划 tlist 对应元素的 Var，也接受等于该子计划元素的
		 * Const。原因参见 generate_setop_tlist()。
		 */
		if (ptle->expr && IsA(ptle->expr, Var))
		{
			Var		   *var = (Var *) ptle->expr;

			Assert(var->varno == plan->scan.scanrelid);
			Assert(var->varlevelsup == 0);
			if (var->varattno != attrno)
				return false;	/* 顺序不一致 */
		}
		else if (ptle->expr && IsA(ptle->expr, Const))
		{
			if (!equal(ptle->expr, ctle->expr))
				return false;
		}
		else
			return false;

		attrno++;
	}

	/* 重新将 SubqueryScan 标记为可从计划树中删除 */
	plan->scanstatus = SUBQUERY_SCAN_TRIVIAL;

	return true;
}

/*
 * clean_up_removed_plan_level
 * 		当我们去除 SubqueryScan、Append 等节点时执行必要的清理
 *
 * 我们正在丢弃 "parent" 计划，改为仅返回其 "child"。需要进行几处小调整。
 */
static Plan *
clean_up_removed_plan_level(Plan *parent, Plan *child)
{
	/*
	 * 我们必须确保不会丢失任何 initplan，因此将附着在父计划上的所有 initplan
	 * 移到子节点。如果有任何 initplan 是并行不安全的，则子节点也不再是并行
	 * 安全的。出于显示整齐的考虑，还将这些 initplan 的运行代价累加到子节点
	 * 的代价中。
	 */
	if (parent->initPlan)
	{
		Cost		initplan_cost;
		bool		unsafe_initplans;

		SS_compute_initplan_cost(parent->initPlan,
								 &initplan_cost, &unsafe_initplans);
		child->startup_cost += initplan_cost;
		child->total_cost += initplan_cost;
		if (unsafe_initplans)
			child->parallel_safe = false;

		/*
		 * 以这种方式挂接计划，使父节点的 initplan 在子节点任何原有 initplan 之前
		 * 得到处理。这大概没什么关系，但还是保留该顺序以防万一。
		 */
		child->initPlan = list_concat(parent->initPlan,
									  child->initPlan);
	}

	/*
	 * 我们还需要将父节点的列标签信息传递给子节点，否则如果这是最顶层计划，
	 * 发送给客户端的列将会带有错误的标签。resjunk 等属性也可能很重要。
	 */
	apply_tlist_labeling(child->targetlist, parent->targetlist);

	return child;
}

/*
 * set_foreignscan_references
 * 	   对 ForeignScan 执行 set_plan_references 处理
 */
static void
set_foreignscan_references(PlannerInfo *root,
						   ForeignScan *fscan,
						   int rtoffset)
{
	/* 如果 scanrelid 有效则调整之 */
	if (fscan->scan.scanrelid > 0)
		fscan->scan.scanrelid += rtoffset;

	if (fscan->fdw_scan_tlist != NIL || fscan->scan.scanrelid == 0)
	{
		/*
		 * 调整 tlist、qual、fdw_exprs、fdw_recheck_quals，使其引用外部扫描元组
		 */
		indexed_tlist *itlist = build_tlist_index(fscan->fdw_scan_tlist);

		fscan->scan.plan.targetlist = (List *)
			fix_upper_expr(root,
						   (Node *) fscan->scan.plan.targetlist,
						   itlist,
						   INDEX_VAR,
						   rtoffset,
						   NRM_EQUAL,
						   NUM_EXEC_TLIST((Plan *) fscan));
		fscan->scan.plan.qual = (List *)
			fix_upper_expr(root,
						   (Node *) fscan->scan.plan.qual,
						   itlist,
						   INDEX_VAR,
						   rtoffset,
						   NRM_EQUAL,
						   NUM_EXEC_QUAL((Plan *) fscan));
		fscan->fdw_exprs = (List *)
			fix_upper_expr(root,
						   (Node *) fscan->fdw_exprs,
						   itlist,
						   INDEX_VAR,
						   rtoffset,
						   NRM_EQUAL,
						   NUM_EXEC_QUAL((Plan *) fscan));
		fscan->fdw_recheck_quals = (List *)
			fix_upper_expr(root,
						   (Node *) fscan->fdw_recheck_quals,
						   itlist,
						   INDEX_VAR,
						   rtoffset,
						   NRM_EQUAL,
						   NUM_EXEC_QUAL((Plan *) fscan));
		pfree(itlist);
		/* fdw_scan_tlist 本身只需进行 fix_scan_list() 调整 */
		fscan->fdw_scan_tlist =
			fix_scan_list(root, fscan->fdw_scan_tlist,
						  rtoffset, NUM_EXEC_TLIST((Plan *) fscan));
	}
	else
	{
		/*
		 * 按标准方式调整 tlist、qual、fdw_exprs、fdw_recheck_quals
		 */
		fscan->scan.plan.targetlist =
			fix_scan_list(root, fscan->scan.plan.targetlist,
						  rtoffset, NUM_EXEC_TLIST((Plan *) fscan));
		fscan->scan.plan.qual =
			fix_scan_list(root, fscan->scan.plan.qual,
						  rtoffset, NUM_EXEC_QUAL((Plan *) fscan));
		fscan->fdw_exprs =
			fix_scan_list(root, fscan->fdw_exprs,
						  rtoffset, NUM_EXEC_QUAL((Plan *) fscan));
		fscan->fdw_recheck_quals =
			fix_scan_list(root, fscan->fdw_recheck_quals,
						  rtoffset, NUM_EXEC_QUAL((Plan *) fscan));
	}

	fscan->fs_relids = offset_relid_set(fscan->fs_relids, rtoffset);
	fscan->fs_base_relids = offset_relid_set(fscan->fs_base_relids, rtoffset);

	/* 如果 resultRelation 有效则调整之 */
	if (fscan->resultRelation > 0)
		fscan->resultRelation += rtoffset;
}

/*
 * set_customscan_references
 * 	   对 CustomScan 执行 set_plan_references 处理
 */
static void
set_customscan_references(PlannerInfo *root,
						  CustomScan *cscan,
						  int rtoffset)
{
	ListCell   *lc;

	/* 如果 scanrelid 有效则调整之 */
	if (cscan->scan.scanrelid > 0)
		cscan->scan.scanrelid += rtoffset;

	if (cscan->custom_scan_tlist != NIL || cscan->scan.scanrelid == 0)
	{
		/* 调整 tlist、qual、custom_exprs，使其引用自定义扫描元组 */
		indexed_tlist *itlist = build_tlist_index(cscan->custom_scan_tlist);

		cscan->scan.plan.targetlist = (List *)
			fix_upper_expr(root,
						   (Node *) cscan->scan.plan.targetlist,
						   itlist,
						   INDEX_VAR,
						   rtoffset,
						   NRM_EQUAL,
						   NUM_EXEC_TLIST((Plan *) cscan));
		cscan->scan.plan.qual = (List *)
			fix_upper_expr(root,
						   (Node *) cscan->scan.plan.qual,
						   itlist,
						   INDEX_VAR,
						   rtoffset,
						   NRM_EQUAL,
						   NUM_EXEC_QUAL((Plan *) cscan));
		cscan->custom_exprs = (List *)
			fix_upper_expr(root,
						   (Node *) cscan->custom_exprs,
						   itlist,
						   INDEX_VAR,
						   rtoffset,
						   NRM_EQUAL,
						   NUM_EXEC_QUAL((Plan *) cscan));
		pfree(itlist);
		/* custom_scan_tlist 本身只需进行 fix_scan_list() 调整 */
		cscan->custom_scan_tlist =
			fix_scan_list(root, cscan->custom_scan_tlist,
						  rtoffset, NUM_EXEC_TLIST((Plan *) cscan));
	}
	else
	{
		/* 按标准方式调整 tlist、qual、custom_exprs */
		cscan->scan.plan.targetlist =
			fix_scan_list(root, cscan->scan.plan.targetlist,
						  rtoffset, NUM_EXEC_TLIST((Plan *) cscan));
		cscan->scan.plan.qual =
			fix_scan_list(root, cscan->scan.plan.qual,
						  rtoffset, NUM_EXEC_QUAL((Plan *) cscan));
		cscan->custom_exprs =
			fix_scan_list(root, cscan->custom_exprs,
						  rtoffset, NUM_EXEC_QUAL((Plan *) cscan));
	}

	/* 如有需要，递归调整子计划节点 */
	foreach(lc, cscan->custom_plans)
	{
		lfirst(lc) = set_plan_refs(root, (Plan *) lfirst(lc), rtoffset);
	}

	cscan->custom_relids = offset_relid_set(cscan->custom_relids, rtoffset);
}

/*
 * register_partpruneinfo
 * 		set_append_references 和 set_mergeappend_references 的子例程
 *
 * 将 root->partPruneInfos 中给定索引处的 PartitionPruneInfo 添加到
 * PlannerGlobal->partPruneInfos，并返回其在新列表中的索引。
 *
 * 同时更新 PartitionedRelPruneInfo 中的 RT 索引以加上偏移量。
 *
 * 最后，如果存在初始剪枝步骤，则将叶子分区的 RT 索引添加到可在执行启动
 * 时剪枝的关系集合中。
 */
static int
register_partpruneinfo(PlannerInfo *root, int part_prune_index, int rtoffset)
{
	PlannerGlobal *glob = root->glob;
	PartitionPruneInfo *pinfo;
	ListCell   *l;

	Assert(part_prune_index >= 0 &&
		   part_prune_index < list_length(root->partPruneInfos));
	pinfo = list_nth_node(PartitionPruneInfo, root->partPruneInfos,
						  part_prune_index);

	pinfo->relids = offset_relid_set(pinfo->relids, rtoffset);
	foreach(l, pinfo->prune_infos)
	{
		List	   *prune_infos = lfirst(l);
		ListCell   *l2;

		foreach(l2, prune_infos)
		{
			PartitionedRelPruneInfo *prelinfo = lfirst(l2);
			int			i;

			prelinfo->rtindex += rtoffset;
			prelinfo->initial_pruning_steps =
				fix_scan_list(root, prelinfo->initial_pruning_steps,
							  rtoffset, 1);
			prelinfo->exec_pruning_steps =
				fix_scan_list(root, prelinfo->exec_pruning_steps,
							  rtoffset, 1);

			for (i = 0; i < prelinfo->nparts; i++)
			{
				/*
				 * 正如 make_partitionedrel_pruneinfo() 中所述，非叶子分区以及没有子计划的
				 * 分区不包含在该映射中。
				 */
				if (prelinfo->leafpart_rti_map[i])
				{
					prelinfo->leafpart_rti_map[i] += rtoffset;
					if (prelinfo->initial_pruning_steps)
						glob->prunableRelids = bms_add_member(glob->prunableRelids,
															  prelinfo->leafpart_rti_map[i]);
				}
			}
		}
	}

	glob->partPruneInfos = lappend(glob->partPruneInfos, pinfo);

	return list_length(glob->partPruneInfos) - 1;
}

/*
 * set_append_references
 * 		对 Append 执行 set_plan_references 处理
 *
 * 我们尝试完全去除 Append；如果不能，则必须对其执行常规处理。
 */
static Plan *
set_append_references(PlannerInfo *root,
					  Append *aplan,
					  int rtoffset)
{
	ListCell   *l;

	/*
	 * Append 与 Sort 等节点一样，实际上不对目标列表求值或检查过滤条件
	 * （qual）。如果它恰好只有一个子计划，那么它根本没有做任何有用的工作，
	 * 我们可以将其去除。
	 */
	Assert(aplan->plan.qual == NIL);

	/* 首先，必须递归处理子节点 */
	foreach(l, aplan->appendplans)
	{
		lfirst(l) = set_plan_refs(root, (Plan *) lfirst(l), rtoffset);
	}

	/*
	 * 查看是否可以安全地完全去除该 Append。要确保安全，必须只有一个子计划，
	 * 且该子计划的并行感知属性必须与 Append 一致。后者的原因在于：如果
	 * Append 是并行感知的而子节点不是，那么调用方计划可能会多次执行该非并行
	 * 感知的子节点。（如果修改这些规则，请同步更新 create_append_path。）
	 */
	if (list_length(aplan->appendplans) == 1)
	{
		Plan	   *p = (Plan *) linitial(aplan->appendplans);

		if (p->parallel_aware == aplan->plan.parallel_aware)
		{
			Plan	   *result;

			result = clean_up_removed_plan_level((Plan *) aplan, p);

			/* 记录我们移除了一个 Append */
			record_elided_node(root->glob, p->plan_node_id, T_Append,
							   offset_relid_set(aplan->apprelids, rtoffset));

			return result;
		}
	}

	/*
	 * 否则，按需清理该 Append。在递归处理子节点之后执行此操作是可以的，因为
	 * set_dummy_tlist_references 不查看子节点。
	 */
	set_dummy_tlist_references((Plan *) aplan, rtoffset);

	aplan->apprelids = offset_relid_set(aplan->apprelids, rtoffset);

	/*
	 * 如有 PartitionPruneInfo，将其添加到 PlannerGlobal 并更新索引。同时更新
	 * 其中存在的 RT 索引以加上偏移量。
	 */
	if (aplan->part_prune_index >= 0)
		aplan->part_prune_index =
			register_partpruneinfo(root, aplan->part_prune_index, rtoffset);

	/* 无需递归进入 lefttree 或 righttree…… */
	Assert(aplan->plan.lefttree == NULL);
	Assert(aplan->plan.righttree == NULL);

	return (Plan *) aplan;
}

/*
 * set_mergeappend_references
 * 		对 MergeAppend 执行 set_plan_references 处理
 *
 * 我们尝试完全去除 MergeAppend；如果不能，则必须对其执行常规处理。
 */
static Plan *
set_mergeappend_references(PlannerInfo *root,
						   MergeAppend *mplan,
						   int rtoffset)
{
	ListCell   *l;

	/*
	 * MergeAppend 与 Sort 等节点一样，实际上不对目标列表求值或检查过滤条件
	 * （qual）。如果它恰好只有一个子计划，那么它根本没有做任何有用的工作，
	 * 我们可以将其去除。
	 */
	Assert(mplan->plan.qual == NIL);

	/* 首先，必须递归处理子节点 */
	foreach(l, mplan->mergeplans)
	{
		lfirst(l) = set_plan_refs(root, (Plan *) lfirst(l), rtoffset);
	}

	/*
	 * 查看是否可以安全地完全去除该 MergeAppend。要确保安全，必须只有一个子计划，
	 * 且该子计划的并行感知属性必须与 MergeAppend 一致。后者的原因在于：如果
	 * MergeAppend 是并行感知的而子节点不是，那么调用方计划可能会多次执行该
	 * 非并行感知的子节点。（如果修改这些规则，请同步更新
	 * create_merge_append_path。）
	 */
	if (list_length(mplan->mergeplans) == 1)
	{
		Plan	   *p = (Plan *) linitial(mplan->mergeplans);

		if (p->parallel_aware == mplan->plan.parallel_aware)
		{
			Plan	   *result;

			result = clean_up_removed_plan_level((Plan *) mplan, p);

			/* 记录我们移除了一个 MergeAppend */
			record_elided_node(root->glob, p->plan_node_id, T_MergeAppend,
							   offset_relid_set(mplan->apprelids, rtoffset));

			return result;
		}
	}

	/*
	 * 否则，按需清理该 MergeAppend。在递归处理子节点之后执行此操作是可以的，
	 * 因为 set_dummy_tlist_references 不查看子节点。
	 */
	set_dummy_tlist_references((Plan *) mplan, rtoffset);

	mplan->apprelids = offset_relid_set(mplan->apprelids, rtoffset);

	/*
	 * 如有 PartitionPruneInfo，将其添加到 PlannerGlobal 并更新索引。同时更新
	 * 其中存在的 RT 索引以加上偏移量。
	 */
	if (mplan->part_prune_index >= 0)
		mplan->part_prune_index =
			register_partpruneinfo(root, mplan->part_prune_index, rtoffset);

	/* 无需递归进入 lefttree 或 righttree…… */
	Assert(mplan->plan.lefttree == NULL);
	Assert(mplan->plan.righttree == NULL);

	return (Plan *) mplan;
}

/*
 * set_hash_references
 * 	   对 Hash 节点执行 set_plan_references 处理
 */
static void
set_hash_references(PlannerInfo *root, Plan *plan, int rtoffset)
{
	Hash	   *hplan = (Hash *) plan;
	Plan	   *outer_plan = plan->lefttree;
	indexed_tlist *outer_itlist;

	/*
	 * Hash 的 hashkeys 在将元组送入哈希表时使用，因此让它们引用 Hash 的外层
	 * 计划（即 HashJoin 的内层计划）。
	 */
	outer_itlist = build_tlist_index(outer_plan->targetlist);
	hplan->hashkeys = (List *)
		fix_upper_expr(root,
					   (Node *) hplan->hashkeys,
					   outer_itlist,
					   OUTER_VAR,
					   rtoffset,
					   NRM_EQUAL,
					   NUM_EXEC_QUAL(plan));

	/* Hash 不执行投影 */
	set_dummy_tlist_references(plan, rtoffset);

	/* Hash 节点没有自己的过滤条件（qual） */
	Assert(plan->qual == NIL);
}

/*
 * offset_relid_set
 * 		将 rtoffset 应用于 Relids 集合的成员。
 */
static Relids
offset_relid_set(Relids relids, int rtoffset)
{
	Relids		result = NULL;
	int			rtindex;

	/* 如果没有需要应用的偏移量，则无需重新计算该值 */
	if (rtoffset == 0)
		return relids;
	rtindex = -1;
	while ((rtindex = bms_next_member(relids, rtindex)) >= 0)
		result = bms_add_member(result, rtindex + rtoffset);
	return result;
}

/*
 * copyVar
 * 		拷贝一个 Var 节点。
 *
 * fix_scan_expr 及其相关函数会非常频繁地执行此操作，因此值得提供一个专用
 * 例程，而不是使用通用的 copyObject() 函数。
 */
static inline Var *
copyVar(Var *var)
{
	Var		   *newvar = palloc_object(Var);

	*newvar = *var;
	return newvar;
}

/*
 * fix_expr_common
 * 		对表达式节点执行通用的 set_plan_references 处理
 *
 * 这是所有表达式修正变体共用的代码。我们必须为 OpExpr 及相关节点查找
 * 操作符 opcode 信息，将 regclass Const 节点中的 OID 添加到
 * root->glob->relationOids，并将用户自定义函数的 PlanInvalItem 添加到
 * root->glob->invalItems。我们还会填充 GROUPING() 表达式的列索引列表。
 *
 * 我们假设可以原地更新 opcode 信息。因此这可能会修改规划器的输入数据
 * 结构，但这是可以接受的。
 */
static void
fix_expr_common(PlannerInfo *root, Node *node)
{
	/* 假设调用方不会传入 NULL 指针 */
	if (IsA(node, Aggref))
	{
		record_plan_function_dependency(root,
										((Aggref *) node)->aggfnoid);
	}
	else if (IsA(node, WindowFunc))
	{
		record_plan_function_dependency(root,
										((WindowFunc *) node)->winfnoid);
	}
	else if (IsA(node, FuncExpr))
	{
		record_plan_function_dependency(root,
										((FuncExpr *) node)->funcid);
	}
	else if (IsA(node, OpExpr))
	{
		set_opfuncid((OpExpr *) node);
		record_plan_function_dependency(root,
										((OpExpr *) node)->opfuncid);
	}
	else if (IsA(node, DistinctExpr))
	{
		set_opfuncid((OpExpr *) node);	/* 依赖结构体等价性 */
		record_plan_function_dependency(root,
										((DistinctExpr *) node)->opfuncid);
	}
	else if (IsA(node, NullIfExpr))
	{
		set_opfuncid((OpExpr *) node);	/* 依赖结构体等价性 */
		record_plan_function_dependency(root,
										((NullIfExpr *) node)->opfuncid);
	}
	else if (IsA(node, ScalarArrayOpExpr))
	{
		ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) node;

		set_sa_opfuncid(saop);
		record_plan_function_dependency(root, saop->opfuncid);

		if (OidIsValid(saop->hashfuncid))
			record_plan_function_dependency(root, saop->hashfuncid);

		if (OidIsValid(saop->negfuncid))
			record_plan_function_dependency(root, saop->negfuncid);
	}
	else if (IsA(node, Const))
	{
		Const	   *con = (Const *) node;

		/* 检查 regclass 引用 */
		if (ISREGCLASSCONST(con))
			root->glob->relationOids =
				lappend_oid(root->glob->relationOids,
							DatumGetObjectId(con->constvalue));
	}
	else if (IsA(node, GroupingFunc))
	{
		GroupingFunc *g = (GroupingFunc *) node;
		AttrNumber *grouping_map = root->grouping_map;

		/* 如果没有分组集，则不需要这个。 */

		Assert(grouping_map || g->cols == NIL);

		if (grouping_map)
		{
			ListCell   *lc;
			List	   *cols = NIL;

			foreach(lc, g->refs)
			{
				cols = lappend_int(cols, grouping_map[lfirst_int(lc)]);
			}

			Assert(!g->cols || equal(cols, g->cols));

			if (!g->cols)
				g->cols = cols;
		}
	}
}

/*
 * fix_param_node
 * 		对 Param 执行 set_plan_references 处理
 *
 * 如果它是 PARAM_MULTIEXPR，则将其替换为 root->multiexpr_params 中对应的
 * Param；否则无需更改。出于稳妥起见，无论哪种情况我们都会拷贝该节点。
 */
static Node *
fix_param_node(PlannerInfo *root, Param *p)
{
	if (p->paramkind == PARAM_MULTIEXPR)
	{
		int			subqueryid = p->paramid >> 16;
		int			colno = p->paramid & 0xFFFF;
		List	   *params;

		if (subqueryid <= 0 ||
			subqueryid > list_length(root->multiexpr_params))
			elog(ERROR, "unexpected PARAM_MULTIEXPR ID: %d", p->paramid);
		params = (List *) list_nth(root->multiexpr_params, subqueryid - 1);
		if (colno <= 0 || colno > list_length(params))
			elog(ERROR, "unexpected PARAM_MULTIEXPR ID: %d", p->paramid);
		return copyObject(list_nth(params, colno - 1));
	}
	return (Node *) copyObject(p);
}

/*
 * fix_alternative_subplan
 * 		对 AlternativeSubPlan 执行 set_plan_references 处理
 *
 * 选择其中一个备选实现并仅返回该实现，丢弃 AlternativeSubPlan 结构的其余
 * 部分。注意：调用方仍必须递归处理返回结果！
 *
 * 我们不尝试修正父计划节点或更高层节点中的代价估算。
 */
static Node *
fix_alternative_subplan(PlannerInfo *root, AlternativeSubPlan *asplan,
						double num_exec)
{
	SubPlan    *bestplan = NULL;
	Cost		bestcost = 0;
	ListCell   *lc;

	/*
	 * 假设执行 num_exec 次，计算每个子计划的估算代价，并保留代价最低的一个。
	 * 如果一个子计划比另一个拥有更多被禁用的节点，则无论代价如何都选择禁用
	 * 节点更少的那一个；这与 compare_path_costs 类似。如果估算值完全相等，
	 * 我们倾向于选择靠后的计划；这多少有些随意，但在当前用法中，它会倾向于
	 * 在平局时避开快速启动子计划。
	 */
	Assert(asplan->subplans != NIL);

	foreach(lc, asplan->subplans)
	{
		SubPlan    *curplan = (SubPlan *) lfirst(lc);
		Cost		curcost;

		curcost = curplan->startup_cost + num_exec * curplan->per_call_cost;
		if (bestplan == NULL ||
			curplan->disabled_nodes < bestplan->disabled_nodes ||
			(curplan->disabled_nodes == bestplan->disabled_nodes &&
			 curcost <= bestcost))
		{
			bestplan = curplan;
			bestcost = curcost;
		}

		/* 同时标记所有位于 AlternativeSubPlan 中的子计划 */
		root->isAltSubplan[curplan->plan_id - 1] = true;
	}

	/* 标记我们选中的子计划 */
	root->isUsedSubplan[bestplan->plan_id - 1] = true;

	return (Node *) bestplan;
}

/*
 * fix_scan_expr
 * 		对扫描级表达式执行 set_plan_references 处理
 *
 * 这包括：将所有 Var 的 varno 增加 rtoffset、替换 PARAM_MULTIEXPR 参数、
 * 展开 PlaceHolderVar、将应替换的 Aggref 节点替换为 initplan 输出 Param、
 * 为 AlternativeSubPlan 选择最佳实现、为 OpExpr 及相关节点查找操作符
 * opcode 信息，以及将 regclass Const 节点中的 OID 添加到
 * root->glob->relationOids。
 *
 * "node"：待修改的表达式
 * "rtoffset"：varno 的增量
 * "num_exec"：表达式的估算执行次数
 *
 * 表达式树要么被拷贝并修改，要么在看似安全时直接原地修改。
 */
static Node *
fix_scan_expr(PlannerInfo *root, Node *node, int rtoffset, double num_exec)
{
	fix_scan_expr_context context;

	context.root = root;
	context.rtoffset = rtoffset;
	context.num_exec = num_exec;

	if (rtoffset != 0 ||
		root->multiexpr_params != NIL ||
		root->glob->lastPHId != 0 ||
		root->minmax_aggs != NIL ||
		root->hasAlternativeSubPlans)
	{
		return fix_scan_expr_mutator(node, &context);
	}
	else
	{
		/*
		 * 如果 rtoffset == 0，则无需更改任何 Var；如果没有 MULTIEXPR 子查询，
		 * 则无需替换 PARAM_MULTIEXPR 参数；如果任何地方都没有占位符，则无需移除
		 * 它们；如果没有 minmax Aggref，则无需替换它们；如果没有 AlternativeSubPlan，
		 * 则无需移除它们。这时可以直接原地修改输入节点树而无需拷贝（因为唯一的
		 * 更改是填充任何未设置的 opfuncid 字段，这是无害的）。这在简单查询上节省
		 * 的开销刚好足够明显。
		 */
		(void) fix_scan_expr_walker(node, &context);
		return node;
	}
}

static Node *
fix_scan_expr_mutator(Node *node, fix_scan_expr_context *context)
{
	if (node == NULL)
		return NULL;
	if (IsA(node, Var))
	{
		Var		   *var = copyVar((Var *) node);

		Assert(var->varlevelsup == 0);

		/*
		 * 我们不应看到标记为 INNER_VAR、OUTER_VAR 或 ROWID_VAR 的 Var。
		 * 但 indexqual 表达式可能包含 INDEX_VAR Var。
		 */
		Assert(var->varno != INNER_VAR);
		Assert(var->varno != OUTER_VAR);
		Assert(var->varno != ROWID_VAR);
		if (!IS_SPECIAL_VARNO(var->varno))
			var->varno += context->rtoffset;
		if (var->varnosyn > 0)
			var->varnosyn += context->rtoffset;
		return (Node *) var;
	}
	if (IsA(node, Param))
		return fix_param_node(context->root, (Param *) node);
	if (IsA(node, Aggref))
	{
		Aggref	   *aggref = (Aggref *) node;
		Param	   *aggparam;

		/* 检查该 Aggref 是否应被替换为 Param */
		aggparam = find_minmax_agg_replacement_param(context->root, aggref);
		if (aggparam != NULL)
		{
			/* 出于稳妥起见，拷贝一份 Param */
			return (Node *) copyObject(aggparam);
		}
		/* If no match, just fall through to process it normally */
	}
	if (IsA(node, CurrentOfExpr))
	{
		CurrentOfExpr *cexpr = (CurrentOfExpr *) copyObject(node);

		Assert(!IS_SPECIAL_VARNO(cexpr->cvarno));
		cexpr->cvarno += context->rtoffset;
		return (Node *) cexpr;
	}
	if (IsA(node, PlaceHolderVar))
	{
		/* 在扫描层，我们始终应该直接对所包含的表达式求值 */
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		/* XXX 我们能否对 phnullingrels 断言点什么？ */
		return fix_scan_expr_mutator((Node *) phv->phexpr, context);
	}
	if (IsA(node, AlternativeSubPlan))
		return fix_scan_expr_mutator(fix_alternative_subplan(context->root,
															 (AlternativeSubPlan *) node,
															 context->num_exec),
									 context);
	fix_expr_common(context->root, node);
	return expression_tree_mutator(node, fix_scan_expr_mutator, context);
}

static bool
fix_scan_expr_walker(Node *node, fix_scan_expr_context *context)
{
	if (node == NULL)
		return false;
	Assert(!(IsA(node, Var) && ((Var *) node)->varno == ROWID_VAR));
	Assert(!IsA(node, PlaceHolderVar));
	Assert(!IsA(node, AlternativeSubPlan));
	fix_expr_common(context->root, node);
	return expression_tree_walker(node, fix_scan_expr_walker, context);
}

/*
 * set_join_references
 * 	  修改连接节点的目标列表和过滤条件（qual），使其引用各自的子计划：
 * 	  将 varno 设置为 OUTER_VAR 或 INNER_VAR，并将 attno 值设置为对应的
 * 	  外侧或内侧连接元组项的结果域号。同时对这些表达式执行 opcode 查找，
 * 	  并将 regclass OID 添加到 root->glob->relationOids。
 */
static void
set_join_references(PlannerInfo *root, Join *join, int rtoffset)
{
	Plan	   *outer_plan = join->plan.lefttree;
	Plan	   *inner_plan = join->plan.righttree;
	indexed_tlist *outer_itlist;
	indexed_tlist *inner_itlist;

	outer_itlist = build_tlist_index(outer_plan->targetlist);
	inner_itlist = build_tlist_index(inner_plan->targetlist);

	/*
	 * 首先处理连接过滤条件（joinqual，包括归并子句或哈希子句）。这些条件在逻辑
	 * 上位于连接之下，因此它们始终可以使用输入 tlist 中提供的所有值。现在一并
	 * 处理 NestLoopParam 也是可以的，因为它们不可能引用可空的子表达式。
	 */
	join->joinqual = fix_join_expr(root,
								   join->joinqual,
								   outer_itlist,
								   inner_itlist,
								   (Index) 0,
								   rtoffset,
								   NRM_EQUAL,
								   NUM_EXEC_QUAL((Plan *) join));

	/* 现在执行针对特定连接类型的处理 */
	if (IsA(join, NestLoop))
	{
		NestLoop   *nl = (NestLoop *) join;
		ListCell   *lc;

		foreach(lc, nl->nestParams)
		{
			NestLoopParam *nlp = (NestLoopParam *) lfirst(lc);

			/*
			 * 由于我们不对参数化路径重新参数化以匹配其使用处的外连接层级，因此
			 * NestLoopParam 表达式中出现的 Var 所带有的 nullingrels 可能只是外侧实际
			 * 可用 Var 中 nullingrels 的一个子集。（LATERAL 引用也可能导致此情况，
			 * 正如 identify_current_nestloop_params 的注释所解释的那样。）不进行精确
			 * 检查多少有些粗糙，但要使两者完全匹配所需的工作似乎远超其价值。
			 */
			nlp->paramval = (Var *) fix_upper_expr(root,
												   (Node *) nlp->paramval,
												   outer_itlist,
												   OUTER_VAR,
												   rtoffset,
												   NRM_SUBSET,
												   NUM_EXEC_TLIST(outer_plan));
			/* 检查我们是否已将任何 PlaceHolderVar 替换为简单 Var */
			if (!(IsA(nlp->paramval, Var) &&
				  nlp->paramval->varno == OUTER_VAR))
				elog(ERROR, "NestLoopParam was not reduced to a simple Var");
		}
	}
	else if (IsA(join, MergeJoin))
	{
		MergeJoin  *mj = (MergeJoin *) join;

		mj->mergeclauses = fix_join_expr(root,
										 mj->mergeclauses,
										 outer_itlist,
										 inner_itlist,
										 (Index) 0,
										 rtoffset,
										 NRM_EQUAL,
										 NUM_EXEC_QUAL((Plan *) join));
	}
	else if (IsA(join, HashJoin))
	{
		HashJoin   *hj = (HashJoin *) join;

		hj->hashclauses = fix_join_expr(root,
										hj->hashclauses,
										outer_itlist,
										inner_itlist,
										(Index) 0,
										rtoffset,
										NRM_EQUAL,
										NUM_EXEC_QUAL((Plan *) join));

		/*
		 * HashJoin 的 hashkeys 用于在哈希表中查找来自其外层计划（而非 Hash 节点！）
		 * 的匹配元组。
		 */
		hj->hashkeys = (List *) fix_upper_expr(root,
											   (Node *) hj->hashkeys,
											   outer_itlist,
											   OUTER_VAR,
											   rtoffset,
											   NRM_EQUAL,
											   NUM_EXEC_QUAL((Plan *) join));
	}

	/*
	 * 现在我们需要修正逻辑上位于连接之上的目标列表和 qpqual。这意味着，如果
	 * 它不是内连接，此处出现的任何 Var 和 PHV 都应具有包含该外连接影响的
	 * nullingrels，即它们的 nullingrels 等于输入 Var 的 nullingrels 加上该
	 * 外连接添加的位。我们目前在此处没有足够的信息来确定该位应该是什么，因此
	 * 只通知 fix_join_expr 接受 nullingrels 的超集匹配而非精确匹配。
	 */
	join->plan.targetlist = fix_join_expr(root,
										  join->plan.targetlist,
										  outer_itlist,
										  inner_itlist,
										  (Index) 0,
										  rtoffset,
										  (join->jointype == JOIN_INNER ? NRM_EQUAL : NRM_SUPERSET),
										  NUM_EXEC_TLIST((Plan *) join));
	join->plan.qual = fix_join_expr(root,
									join->plan.qual,
									outer_itlist,
									inner_itlist,
									(Index) 0,
									rtoffset,
									(join->jointype == JOIN_INNER ? NRM_EQUAL : NRM_SUPERSET),
									NUM_EXEC_QUAL((Plan *) join));

	pfree(outer_itlist);
	pfree(inner_itlist);
}

/*
 * set_upper_references
 * 	  更新上层计划节点的目标列表和过滤条件（qual），使其引用其 lefttree
 * 	  子计划返回的元组。同时对这些表达式执行 opcode 查找，并将 regclass
 * 	  OID 添加到 root->glob->relationOids。
 *
 * 这用于单输入计划类型，如 Agg、Group、Result。
 *
 * 在大多数情况下，我们必须将 tlist 和 qual 表达式中的各个 Var 与子计划
 * tlist 中的元素匹配起来（子计划 tlist 是通过展平这些相同表达式生成的，
 * 因此它应包含所有必需的变量）。不过有一个重要例外：根据在计划树中所处
 * 位置的不同，排序/分组列可能未展平就被下推到了子计划 tlist 中。如果输出
 * 中也需要这些值，我们希望引用该子计划 tlist 元素，而不是重新计算该
 * 表达式。
 */
static void
set_upper_references(PlannerInfo *root, Plan *plan, int rtoffset)
{
	Plan	   *subplan = plan->lefttree;
	indexed_tlist *subplan_itlist;
	List	   *output_targetlist;
	ListCell   *l;

	subplan_itlist = build_tlist_index(subplan->targetlist);

	/*
	 * 如果它是带有分组集的分组节点，则目标列表和过滤条件中出现的任何 Var 和
	 * PHV 都应具有包含分组步骤影响的 nullingrels，即它们的 nullingrels 等于
	 * 输入 Var/PHV 的 nullingrels 加上该分组步骤的 RT 索引。为了执行精确的
	 * nullingrels 匹配，我们先移除该分组步骤的 RT 索引。
	 */
	if (IsA(plan, Agg) &&
		root->group_rtindex > 0 &&
		((Agg *) plan)->groupingSets)
	{
		plan->targetlist = (List *)
			remove_nulling_relids((Node *) plan->targetlist,
								  bms_make_singleton(root->group_rtindex),
								  NULL);
		plan->qual = (List *)
			remove_nulling_relids((Node *) plan->qual,
								  bms_make_singleton(root->group_rtindex),
								  NULL);
	}

	output_targetlist = NIL;
	foreach(l, plan->targetlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);
		Node	   *newexpr;

		/* 如果它是排序/分组项，先尝试按 sortref 匹配 */
		if (tle->ressortgroupref != 0)
		{
			newexpr = (Node *)
				search_indexed_tlist_for_sortgroupref(tle->expr,
													  tle->ressortgroupref,
													  subplan_itlist,
													  OUTER_VAR);
			if (!newexpr)
				newexpr = fix_upper_expr(root,
										 (Node *) tle->expr,
										 subplan_itlist,
										 OUTER_VAR,
										 rtoffset,
										 NRM_EQUAL,
										 NUM_EXEC_TLIST(plan));
		}
		else
			newexpr = fix_upper_expr(root,
									 (Node *) tle->expr,
									 subplan_itlist,
									 OUTER_VAR,
									 rtoffset,
									 NRM_EQUAL,
									 NUM_EXEC_TLIST(plan));
		tle = flatCopyTargetEntry(tle);
		tle->expr = (Expr *) newexpr;
		output_targetlist = lappend(output_targetlist, tle);
	}
	plan->targetlist = output_targetlist;

	plan->qual = (List *)
		fix_upper_expr(root,
					   (Node *) plan->qual,
					   subplan_itlist,
					   OUTER_VAR,
					   rtoffset,
					   NRM_EQUAL,
					   NUM_EXEC_QUAL(plan));

	pfree(subplan_itlist);
}

/*
 * set_param_references
 * 	  初始化 Gather 或 GatherMerge 节点中的 initParam 列表，使其包含在该
 * 	  节点执行之前需要求值的所有参数的引用。其中包含正在传递给其下方计划
 * 	  节点的 initplan 参数。
 */
static void
set_param_references(PlannerInfo *root, Plan *plan)
{
	Assert(IsA(plan, Gather) || IsA(plan, GatherMerge));

	if (plan->lefttree->extParam)
	{
		PlannerInfo *proot;
		Bitmapset  *initSetParam = NULL;
		ListCell   *l;

		for (proot = root; proot != NULL; proot = proot->parent_root)
		{
			foreach(l, proot->init_plans)
			{
				SubPlan    *initsubplan = (SubPlan *) lfirst(l);
				ListCell   *l2;

				foreach(l2, initsubplan->setParam)
				{
					initSetParam = bms_add_member(initSetParam, lfirst_int(l2));
				}
			}
		}

		/*
		 * 记录 Gather 或 GatherMerge 节点的子节点所使用的所有外部 initplan 参数
		 * 列表。
		 */
		if (IsA(plan, Gather))
			((Gather *) plan)->initParam =
				bms_intersect(plan->lefttree->extParam, initSetParam);
		else
			((GatherMerge *) plan)->initParam =
				bms_intersect(plan->lefttree->extParam, initSetParam);
	}
}

/*
 * 递归扫描表达式树，将 Aggref 转换为适合合并聚合的中间形式。这意味着：
 * (1) 将每个 Aggref 的参数列表替换为单个参数，该参数是修改为表示部分聚合
 * 的原 Aggref；(2) 将上层 Aggref 修改为表示合并聚合。
 *
 * 在此步骤之后，set_upper_references 会将部分 Aggref 替换为引用下层 Agg
 * 计划节点输出的 Var，使执行器最终看到的形式是以 Var 作为输入的合并
 * Aggref。
 *
 * 将此步骤推迟到 setrefs.c 中有些杂乱；理想情况下它应在 createplan.c 中
 * 完成。难点在于，一旦修改了 Aggref 表达式，它们就不再与原始形式
 * equal()，从而导致跨计划节点层级的匹配失败。因此必须在 Agg 上方的计划
 * 节点解析完其子计划引用之后再执行此操作。
 */
static Node *
convert_combining_aggrefs(Node *node, void *context)
{
	if (node == NULL)
		return NULL;
	if (IsA(node, Aggref))
	{
		Aggref	   *orig_agg = (Aggref *) node;
		Aggref	   *child_agg;
		Aggref	   *parent_agg;

		/* 断言我们没有选择对任何不支持的情况执行部分聚合 */
		Assert(orig_agg->aggorder == NIL);
		Assert(orig_agg->aggdistinct == NIL);

		/*
		 * 由于聚合调用不能嵌套，我们无需递归进入参数。但为安全起见，对 Aggref
		 * 节点本身执行浅拷贝，而不是原地修改。
		 */
		child_agg = makeNode(Aggref);
		memcpy(child_agg, orig_agg, sizeof(Aggref));

		/*
		 * 对于父 Aggref，我们希望拷贝原始聚合的所有字段，*除了* 将在下面替换的
		 * args 列表以及仅应由子节点而非父节点应用的 aggfilter 表达式。与其在此处
		 * 显式了解所有其他字段，不如暂时修改 child_agg，使其成为 copyObject 的
		 * 合适来源。
		 */
		child_agg->args = NIL;
		child_agg->aggfilter = NULL;
		parent_agg = copyObject(child_agg);
		child_agg->args = orig_agg->args;
		child_agg->aggfilter = orig_agg->aggfilter;

		/*
		 * 现在，将 child_agg 设置为表示部分聚合的第一阶段。目前假定需要序列化。
		 */
		mark_partial_aggref(child_agg, AGGSPLIT_INITIAL_SERIAL);

		/*
		 * 然后将 parent_agg 设置为表示第二阶段。
		 */
		parent_agg->args = list_make1(makeTargetEntry((Expr *) child_agg,
													  1, NULL, false));
		mark_partial_aggref(parent_agg, AGGSPLIT_FINAL_DESERIAL);

		return (Node *) parent_agg;
	}
	return expression_tree_mutator(node, convert_combining_aggrefs, context);
}

/*
 * set_dummy_tlist_references
 * 	  将上层计划节点的目标列表替换为指向其子节点的简单 OUTER_VAR 引用
 * 	  列表。
 *
 * 这用于 Sort 和 Append 等不对其目标列表求值的计划类型。尽管执行器完全
 * 不关心 tlist 里有什么，但 EXPLAIN 需要它保持真实合理。
 *
 * 注意：这里我们几乎可以使用 set_upper_references()，但它因 Append 缺少
 * lefttree 子计划而失败。不管怎样，专用代码速度更快。
 */
static void
set_dummy_tlist_references(Plan *plan, int rtoffset)
{
	List	   *output_targetlist;
	ListCell   *l;

	output_targetlist = NIL;
	foreach(l, plan->targetlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);
		Var		   *oldvar = (Var *) tle->expr;
		Var		   *newvar;

		/*
		 * 与 search_indexed_tlist_for_non_var() 一样，我们倾向于将 Const 保留为
		 * Const，而不是引用 Const 的 Var。这里虽没有速度优势，但这能让 EXPLAIN
		 * 输出更整洁，并且同样避免了混淆执行器。
		 */
		if (IsA(oldvar, Const))
		{
			/* 直接复用现有的 TLE 节点 */
			output_targetlist = lappend(output_targetlist, tle);
			continue;
		}

		newvar = makeVar(OUTER_VAR,
						 tle->resno,
						 exprType((Node *) oldvar),
						 exprTypmod((Node *) oldvar),
						 exprCollation((Node *) oldvar),
						 0);
		if (IsA(oldvar, Var) &&
			oldvar->varnosyn > 0)
		{
			newvar->varnosyn = oldvar->varnosyn + rtoffset;
			newvar->varattnosyn = oldvar->varattnosyn;
		}
		else
		{
			newvar->varnosyn = 0;	/* 原本就不是普通 Var */
			newvar->varattnosyn = 0;
		}

		tle = flatCopyTargetEntry(tle);
		tle->expr = (Expr *) newvar;
		output_targetlist = lappend(output_targetlist, tle);
	}
	plan->targetlist = output_targetlist;

	/* 这里不修改 plan->qual */
}


/*
 * build_tlist_index --- 为子目标列表构建索引数据结构
 *
 * 在大多数情况下，子计划 tlist 都是仅包含 Var 的 "扁平" tlist，因此我们
 * 尝试通过预先提取 Var 的信息来优化这种情况。将父 tlist 与子 tlist 匹配
 * 仍然是 O(N^2) 操作，但至少常数因子比简单的 tlist_member() 查找小得多。
 *
 * 本函数返回一个 indexed_tlist 结构体，供传递给
 * search_indexed_tlist_for_var() 及其相关函数。使用完毕后，可用一次
 * pfree() 释放该 indexed_tlist。
 */
static indexed_tlist *
build_tlist_index(List *tlist)
{
	indexed_tlist *itlist;
	tlist_vinfo *vinfo;
	ListCell   *l;

	/* 创建足以容纳所有 tlist 项的数据结构 */
	itlist = (indexed_tlist *)
		palloc(offsetof(indexed_tlist, vars) +
			   list_length(tlist) * sizeof(tlist_vinfo));

	itlist->tlist = tlist;
	itlist->has_ph_vars = false;
	itlist->has_non_vars = false;

	/* 查找 Var 并填充索引数组 */
	vinfo = itlist->vars;
	foreach(l, tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);

		if (tle->expr && IsA(tle->expr, Var))
		{
			Var		   *var = (Var *) tle->expr;

			vinfo->varno = var->varno;
			vinfo->varattno = var->varattno;
			vinfo->resno = tle->resno;
			vinfo->varnullingrels = var->varnullingrels;
			vinfo++;
		}
		else if (tle->expr && IsA(tle->expr, PlaceHolderVar))
			itlist->has_ph_vars = true;
		else
			itlist->has_non_vars = true;
	}

	itlist->num_vars = (vinfo - itlist->vars);

	return itlist;
}

/*
 * build_tlist_index_other_vars --- 构建受限的 tlist 索引
 *
 * 与 build_tlist_index 类似，但我们只索引属于指定关系以外某个关系的 Var
 * tlist 项。我们会设置 has_ph_vars（允许匹配 PlaceHolderVar），但不设置
 * has_non_vars（因此除 Var 和 PlaceHolderVar 之外无法匹配任何内容）。
 */
static indexed_tlist *
build_tlist_index_other_vars(List *tlist, int ignore_rel)
{
	indexed_tlist *itlist;
	tlist_vinfo *vinfo;
	ListCell   *l;

	/* 创建足以容纳所有 tlist 项的数据结构 */
	itlist = (indexed_tlist *)
		palloc(offsetof(indexed_tlist, vars) +
			   list_length(tlist) * sizeof(tlist_vinfo));

	itlist->tlist = tlist;
	itlist->has_ph_vars = false;
	itlist->has_non_vars = false;

	/* 查找目标 Var 并填充索引数组 */
	vinfo = itlist->vars;
	foreach(l, tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);

		if (tle->expr && IsA(tle->expr, Var))
		{
			Var		   *var = (Var *) tle->expr;

			if (var->varno != ignore_rel)
			{
				vinfo->varno = var->varno;
				vinfo->varattno = var->varattno;
				vinfo->resno = tle->resno;
				vinfo->varnullingrels = var->varnullingrels;
				vinfo++;
			}
		}
		else if (tle->expr && IsA(tle->expr, PlaceHolderVar))
			itlist->has_ph_vars = true;
	}

	itlist->num_vars = (vinfo - itlist->vars);

	return itlist;
}

/*
 * search_indexed_tlist_for_var --- 在索引化 tlist 中查找 Var
 *
 * 如果找到匹配项，则返回给定 Var 的副本，并适当修改 varno/varattno（即
 * newvarno 和该 TLE 项的 resno）。同时确保 varnosyn 增加 rtoffset。如果未
 * 找到匹配项，则返回 NULL。
 *
 * 我们根据 nrm_match 交叉检查子计划输出 Var 的 varnullingrels。大多数调用
 * 点应传入 NRM_EQUAL，表示我们期望精确匹配。然而，有些地方我们尚未彻底
 * 清理干净，只能退而允许子集或超集匹配。
 */
static Var *
search_indexed_tlist_for_var(Var *var, indexed_tlist *itlist,
							 int newvarno, int rtoffset,
							 NullingRelsMatch nrm_match)
{
	int			varno = var->varno;
	AttrNumber	varattno = var->varattno;
	tlist_vinfo *vinfo;
	int			i;

	vinfo = itlist->vars;
	i = itlist->num_vars;
	while (i-- > 0)
	{
		if (vinfo->varno == varno && vinfo->varattno == varattno)
		{
			/* 找到匹配项 */
			Var		   *newvar = copyVar(var);

			/*
			 * 验证我们是否妥善维护了所有 nullingrels 处理逻辑。
			 *
			 * XXX 我们跳过对系统列和整行 Var 的检查。这是因为这类 Var 可能是行标识
			 * Var，而它们在生成时不带任何 varnullingrels。否则很难处理，因为它们通常
			 * 在规划非常早期生成，那时我们尚未检查连接树，也不知道哪些连接可能会将
			 * 此类 Var 置空。为了使它们完全有效而付出代价似乎并不值得。（虽然因此
			 * 失去对此类列的用户显式引用的检查有点令人恼火，但 nullingrels 逻辑中的
			 * 缺陷似乎不太可能只影响系统列。）
			 */
			if (!(varattno <= 0 ||
				  (nrm_match == NRM_SUBSET ?
				   bms_is_subset(var->varnullingrels, vinfo->varnullingrels) :
				   nrm_match == NRM_SUPERSET ?
				   bms_is_subset(vinfo->varnullingrels, var->varnullingrels) :
				   bms_equal(vinfo->varnullingrels, var->varnullingrels))))
				elog(ERROR, "wrong varnullingrels %s (expected %s) for Var %d/%d",
					 bmsToString(var->varnullingrels),
					 bmsToString(vinfo->varnullingrels),
					 varno, varattno);

			newvar->varno = newvarno;
			newvar->varattno = vinfo->resno;
			if (newvar->varnosyn > 0)
				newvar->varnosyn += rtoffset;
			return newvar;
		}
		vinfo++;
	}
	return NULL;				/* 无匹配 */
}

/*
 * search_indexed_tlist_for_phv --- 在索引化 tlist 中查找 PlaceHolderVar
 *
 * 如果找到匹配项，则返回构造用于引用该 tlist 项的 Var。如果未找到匹配
 * 项，则返回 NULL。
 *
 * 与 search_indexed_tlist_for_var 一样交叉检查 phnullingrels。
 *
 * 注意：除非 itlist->has_ph_vars 为 true，否则调用此函数是在浪费时间。
 */
static Var *
search_indexed_tlist_for_phv(PlaceHolderVar *phv,
							 indexed_tlist *itlist, int newvarno,
							 NullingRelsMatch nrm_match)
{
	ListCell   *lc;

	foreach(lc, itlist->tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(lc);

		if (tle->expr && IsA(tle->expr, PlaceHolderVar))
		{
			PlaceHolderVar *subphv = (PlaceHolderVar *) tle->expr;
			Var		   *newvar;

			/*
			 * 类似于 search_indexed_tlist_for_var，我们只按 phid 匹配。我们不使用
			 * equal()，部分是为了速度，主要是因为 phnullingrels 可能不完全相等。
			 */
			if (phv->phid != subphv->phid)
				continue;

			/* 验证我们是否妥善维护了所有 nullingrels 处理逻辑 */
			if (!(nrm_match == NRM_SUBSET ?
				  bms_is_subset(phv->phnullingrels, subphv->phnullingrels) :
				  nrm_match == NRM_SUPERSET ?
				  bms_is_subset(subphv->phnullingrels, phv->phnullingrels) :
				  bms_equal(subphv->phnullingrels, phv->phnullingrels)))
				elog(ERROR, "wrong phnullingrels %s (expected %s) for PlaceHolderVar %d",
					 bmsToString(phv->phnullingrels),
					 bmsToString(subphv->phnullingrels),
					 phv->phid);

			/* 找到匹配的子计划输出表达式 */
			newvar = makeVarFromTargetEntry(newvarno, tle);
			newvar->varnosyn = 0;	/* 原本就不是普通 Var */
			newvar->varattnosyn = 0;
			return newvar;
		}
	}
	return NULL;				/* 无匹配 */
}

/*
 * search_indexed_tlist_for_non_var --- 在索引化 tlist 中查找非 Var/PHV
 *
 * 如果找到匹配项，则返回构造用于引用该 tlist 项的 Var。如果未找到匹配
 * 项，则返回 NULL。
 *
 * 注意：除非 itlist->has_non_vars 为 true，否则调用此函数是在浪费时间。
 */
static Var *
search_indexed_tlist_for_non_var(Expr *node,
								 indexed_tlist *itlist, int newvarno)
{
	TargetEntry *tle;

	/*
	 * 如果它是简单的 Const，将其替换为 Var 是不明智的，即使下方恰好有一个
	 * 相同的 Const；执行 Var 比执行 Const 更昂贵。此外，替换它可能会让执行器
	 * 中某些期望看到简单 Const（例如针对已删除列）的地方感到困惑。
	 */
	if (IsA(node, Const))
		return NULL;

	tle = tlist_member(node, itlist->tlist);
	if (tle)
	{
		/* 找到匹配的子计划输出表达式 */
		Var		   *newvar;

		newvar = makeVarFromTargetEntry(newvarno, tle);
		newvar->varnosyn = 0;	/* 原本就不是普通 Var */
		newvar->varattnosyn = 0;
		return newvar;
	}
	return NULL;				/* 无匹配 */
}

/*
 * search_indexed_tlist_for_sortgroupref --- 在索引化 tlist 中查找排序/分组表达式
 *
 * 如果找到匹配项，则返回构造用于引用该 tlist 项的 Var。如果未找到匹配
 * 项，则返回 NULL。
 *
 * 当存在多个文本上 equal() 但易变（volatile）的排序表达式时，需要这样做
 * 以确保选择正确的子计划 TLE。而且它也比 search_indexed_tlist_for_non_var
 * 更快。
 */
static Var *
search_indexed_tlist_for_sortgroupref(Expr *node,
									  Index sortgroupref,
									  indexed_tlist *itlist,
									  int newvarno)
{
	ListCell   *lc;

	foreach(lc, itlist->tlist)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(lc);

		/*
		 * 通常 equal() 检查是多余的，但在集合操作计划中可能不是，因为 prepunion.c
		 * 会将 ressortgroupref 赋值为等于列 resno，而不顾及这是否与最顶层的
		 * sortgrouprefs 匹配，也不顾及集合操作树中是否添加了隐式转换。我们也许
		 * 某天需要清理这一点；但目前只需忽略任何错误匹配即可。
		 */
		if (tle->ressortgroupref == sortgroupref &&
			equal(node, tle->expr))
		{
			/* 找到匹配的子计划输出表达式 */
			Var		   *newvar;

			newvar = makeVarFromTargetEntry(newvarno, tle);
			newvar->varnosyn = 0;	/* 原本就不是普通 Var */
			newvar->varattnosyn = 0;
			return newvar;
		}
	}
	return NULL;				/* 无匹配 */
}

/*
 * fix_join_expr
 * 	   通过将子句中变量的 varno/varattno 值修改为引用外侧和内侧连接关系
 * 	   目标列表中的目标列表值，创建一组新的目标列表项或连接过滤条件子句。
 * 	   同时执行 opcode 查找，并将 regclass OID 添加到
 * 	   root->glob->relationOids。
 *
 * 这用于四种不同的场景：
 * 1) 普通连接子句，其中子句中的所有 Var 都 *必须* 被替换为 OUTER_VAR 或
 * 	  INNER_VAR 引用。这种情况下 acceptable_rel 应为零，以便任何 Var 匹配
 * 	  失败都会被报告为错误。
 * 2) RETURNING 子句，可能同时包含目标关系的 Var 和其他关系的 Var。这种
 * 	  情况下我们希望将其他关系的 Var 替换为 OUTER_VAR 引用，同时保持目标
 * 	  Var 不变。因此应传入 inner_itlist = NULL 且 acceptable_rel = 目标关系
 * 	  的 ID。
 * 3) ON CONFLICT SET 和 WHERE 子句。这里对 EXCLUDED 的引用要替换为
 * 	  INNER_VAR 引用，同时保持目标 Var（待更新关系）不变。相应地，
 * 	  inner_itlist 为 EXCLUDED 元素，outer_itlist = NULL，acceptable_rel
 * 	  为目标关系。
 * 4) MERGE。这种情况下，对源关系的引用要替换为 INNER_VAR 引用，保持目标
 *    关系（待修改关系）的 Var 不变。因此 inner_itlist 为源关系元素，
 *    outer_itlist = NULL，acceptable_rel 为目标关系。
 *
 * "clauses" 是目标列表或连接子句列表
 * "outer_itlist" 是外侧连接关系的索引化目标列表，或为 NULL
 * "inner_itlist" 是内侧连接关系的索引化目标列表，或为 NULL
 * "acceptable_rel" 为零，或为某个关系的范围表索引，该关系的 Var 可出现在
 * 		子句中而不触发错误
 * "rtoffset"：varno 的增量
 * "nrm_match"：与 search_indexed_tlist_for_var() 相同
 * "num_exec"：表达式的估算执行次数
 *
 * 返回新的表达式树。原始子句结构不会被修改。
 */
static List *
fix_join_expr(PlannerInfo *root,
			  List *clauses,
			  indexed_tlist *outer_itlist,
			  indexed_tlist *inner_itlist,
			  Index acceptable_rel,
			  int rtoffset,
			  NullingRelsMatch nrm_match,
			  double num_exec)
{
	fix_join_expr_context context;

	context.root = root;
	context.outer_itlist = outer_itlist;
	context.inner_itlist = inner_itlist;
	context.acceptable_rel = acceptable_rel;
	context.rtoffset = rtoffset;
	context.nrm_match = nrm_match;
	context.num_exec = num_exec;
	return (List *) fix_join_expr_mutator((Node *) clauses, &context);
}

static Node *
fix_join_expr_mutator(Node *node, fix_join_expr_context *context)
{
	Var		   *newvar;

	if (node == NULL)
		return NULL;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		/*
		 * 验证具有非默认 varreturningtype 的 Var 仅出现在 RETURNING 列表中，且
		 * 引用目标关系。
		 */
		if (var->varreturningtype != VAR_RETURNING_DEFAULT)
		{
			if (context->inner_itlist != NULL ||
				context->outer_itlist == NULL ||
				context->acceptable_rel == 0)
				elog(ERROR, "variable returning old/new found outside RETURNING list");
			if (var->varno != context->acceptable_rel)
				elog(ERROR, "wrong varno %d (expected %d) for variable returning old/new",
					 var->varno, context->acceptable_rel);
		}

		/* 在输入 tlist 中查找该 Var，先查外侧 */
		if (context->outer_itlist)
		{
			newvar = search_indexed_tlist_for_var(var,
												  context->outer_itlist,
												  OUTER_VAR,
												  context->rtoffset,
												  context->nrm_match);
			if (newvar)
				return (Node *) newvar;
		}

		/* 再查内侧。 */
		if (context->inner_itlist)
		{
			newvar = search_indexed_tlist_for_var(var,
												  context->inner_itlist,
												  INNER_VAR,
												  context->rtoffset,
												  context->nrm_match);
			if (newvar)
				return (Node *) newvar;
		}

		/* 如果它属于 acceptable_rel，则调整并返回 */
		if (var->varno == context->acceptable_rel)
		{
			var = copyVar(var);
			var->varno += context->rtoffset;
			if (var->varnosyn > 0)
				var->varnosyn += context->rtoffset;
			return (Node *) var;
		}

		/* 未找到 Var 的引用目标 */
		elog(ERROR, "variable not found in subplan target lists");
	}
	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		/* 查看该 PlaceHolderVar 是否已从下层计划节点上浮 */
		if (context->outer_itlist && context->outer_itlist->has_ph_vars)
		{
			newvar = search_indexed_tlist_for_phv(phv,
												  context->outer_itlist,
												  OUTER_VAR,
												  context->nrm_match);
			if (newvar)
				return (Node *) newvar;
		}
		if (context->inner_itlist && context->inner_itlist->has_ph_vars)
		{
			newvar = search_indexed_tlist_for_phv(phv,
												  context->inner_itlist,
												  INNER_VAR,
												  context->nrm_match);
			if (newvar)
				return (Node *) newvar;
		}

		/* 如果输入计划未提供，则对所包含的表达式求值 */
		/* XXX 我们能否对 phnullingrels 断言点什么？ */
		return fix_join_expr_mutator((Node *) phv->phexpr, context);
	}
	/* 如果 tlist 中有更复杂的表达式，也尝试匹配它们 */
	if (context->outer_itlist && context->outer_itlist->has_non_vars)
	{
		newvar = search_indexed_tlist_for_non_var((Expr *) node,
												  context->outer_itlist,
												  OUTER_VAR);
		if (newvar)
			return (Node *) newvar;
	}
	if (context->inner_itlist && context->inner_itlist->has_non_vars)
	{
		newvar = search_indexed_tlist_for_non_var((Expr *) node,
												  context->inner_itlist,
												  INNER_VAR);
		if (newvar)
			return (Node *) newvar;
	}
	/* 特殊情况（仅在匹配下层 tlist 失败后应用） */
	if (IsA(node, Param))
		return fix_param_node(context->root, (Param *) node);
	if (IsA(node, AlternativeSubPlan))
		return fix_join_expr_mutator(fix_alternative_subplan(context->root,
															 (AlternativeSubPlan *) node,
															 context->num_exec),
									 context);
	fix_expr_common(context->root, node);
	return expression_tree_mutator(node, fix_join_expr_mutator, context);
}

/*
 * fix_upper_expr
 * 		修改表达式树，使所有 Var 节点都引用子计划的输出。同时查找应被替换为
 * 		initplan 输出 Param 的 Aggref 节点。还执行 opcode 查找，并将
 * 		regclass OID 添加到 root->glob->relationOids。
 *
 * 这用于修正非连接上层计划节点以及仅索引扫描节点的目标列表和过滤条件
 * 表达式。
 *
 * 如果在子计划 tlist 中找不到匹配的 Var，则会报错——因此本例程仅应应用于
 * 那些其子计划目标列表是通过展平父节点所用表达式而生成的节点。
 *
 * 如果 itlist->has_non_vars 为 true，我们会尝试将整个子表达式与子计划
 * tlist 中的元素进行匹配，以避免重新计算子计划已经计算过的表达式。
 * （这相对昂贵，因此在子计划 tlist 只是展平的 Var 列表这种常见情况下，
 * 我们不想尝试这样做。）
 *
 * "node"：待修正的树（目标项或过滤条件）
 * "subplan_itlist"：子计划（或索引）的索引化目标列表
 * "newvarno"：用于引用 tlist 元素的 Var 的 varno
 * "rtoffset"：varno 的增量
 * "nrm_match"：与 search_indexed_tlist_for_var() 相同
 * "num_exec"：表达式的估算执行次数
 *
 * 结果树是原始树的副本，其中所有 Var 节点的 varno = newvarno，
 * varattno = 对应目标列表项的 resno。原始树不会被修改。
 */
static Node *
fix_upper_expr(PlannerInfo *root,
			   Node *node,
			   indexed_tlist *subplan_itlist,
			   int newvarno,
			   int rtoffset,
			   NullingRelsMatch nrm_match,
			   double num_exec)
{
	fix_upper_expr_context context;

	context.root = root;
	context.subplan_itlist = subplan_itlist;
	context.newvarno = newvarno;
	context.rtoffset = rtoffset;
	context.nrm_match = nrm_match;
	context.num_exec = num_exec;
	return fix_upper_expr_mutator(node, &context);
}

static Node *
fix_upper_expr_mutator(Node *node, fix_upper_expr_context *context)
{
	Var		   *newvar;

	if (node == NULL)
		return NULL;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		newvar = search_indexed_tlist_for_var(var,
											  context->subplan_itlist,
											  context->newvarno,
											  context->rtoffset,
											  context->nrm_match);
		if (!newvar)
			elog(ERROR, "variable not found in subplan target list");
		return (Node *) newvar;
	}
	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		/* 查看该 PlaceHolderVar 是否已从下层计划节点上浮 */
		if (context->subplan_itlist->has_ph_vars)
		{
			newvar = search_indexed_tlist_for_phv(phv,
												  context->subplan_itlist,
												  context->newvarno,
												  context->nrm_match);
			if (newvar)
				return (Node *) newvar;
		}
		/* 如果输入计划未提供，则对所包含的表达式求值 */
		/* XXX 我们能否对 phnullingrels 断言点什么？ */
		return fix_upper_expr_mutator((Node *) phv->phexpr, context);
	}
	/* 如果 tlist 中有更复杂的表达式，也尝试匹配它们 */
	if (context->subplan_itlist->has_non_vars)
	{
		newvar = search_indexed_tlist_for_non_var((Expr *) node,
												  context->subplan_itlist,
												  context->newvarno);
		if (newvar)
			return (Node *) newvar;
	}
	/* 特殊情况（仅在匹配下层 tlist 失败后应用） */
	if (IsA(node, Param))
		return fix_param_node(context->root, (Param *) node);
	if (IsA(node, Aggref))
	{
		Aggref	   *aggref = (Aggref *) node;
		Param	   *aggparam;

		/* 检查该 Aggref 是否应被替换为 Param */
		aggparam = find_minmax_agg_replacement_param(context->root, aggref);
		if (aggparam != NULL)
		{
			/* 出于稳妥起见，拷贝一份 Param */
			return (Node *) copyObject(aggparam);
		}
		/* If no match, just fall through to process it normally */
	}
	if (IsA(node, AlternativeSubPlan))
		return fix_upper_expr_mutator(fix_alternative_subplan(context->root,
															  (AlternativeSubPlan *) node,
															  context->num_exec),
									  context);
	fix_expr_common(context->root, node);
	return expression_tree_mutator(node, fix_upper_expr_mutator, context);
}

/*
 * set_returning_clause_references
 * 		在 RETURNING 目标列表上执行 setrefs.c 的工作
 *
 * 如果查询涉及结果表以外的表，我们必须调整所有引用其他表的 Var，使其引用
 * 顶层子计划目标列表中的 junk tlist 项。但引用结果表的 Var 应保持不变
 * （执行器会在触发器触发后（如有）使用实际的堆元组对其求值）。在调整后
 * 的 RETURNING 列表中，结果表的 Var 将保留其原始 varno（加上 rtoffset），
 * 而其他关系的 Var 将具有 varno OUTER_VAR。
 *
 * 我们还必须执行 opcode 查找，并将 regclass OID 添加到
 * root->glob->relationOids。
 *
 * "rlist"：待修正的 RETURNING 目标列表
 * "topplan"：将紧接在 ModifyTable 节点下方的顶层子计划节点（注意它尚未经过
 * 		set_plan_refs 处理）
 * "resultRelation"：关联结果关系的 RT 索引
 * "rtoffset"：varno 的增量
 *
 * 注意：给定的 "root" 属于父查询层，而非 "topplan"。目前这无关紧要，因为
 * 我们只访问 root->glob 中的依赖项列表，但如果希望 root 与子计划实际匹配，
 * 则需要做一些调整。
 *
 * 注意：resultRelation 尚未按 rtoffset 调整。
 */
static List *
set_returning_clause_references(PlannerInfo *root,
								List *rlist,
								Plan *topplan,
								Index resultRelation,
								int rtoffset)
{
	indexed_tlist *itlist;

	/*
	 * 我们可以通过复用以前用于处理内侧索引扫描修正的 fix_join_expr 机制来
	 * 执行所需的 Var 修正。我们在顶层计划的目标列表中查找非结果关系的 Var，
	 * 并使用 fix_join_expr 将 RETURNING Var 转换为对这些 tlist 项的引用，同时
	 * 保持结果关系的 Var 原样不动。
	 *
	 * 还会在目标列表中查找 PlaceHolderVar，但不查找更复杂的表达式。注意
	 * PlaceHolderVar 不可能引用结果关系，因为结果关系绝不会位于外连接之下。
	 * 如果该情况可能发生，我们就必须准备好拆开 PlaceHolderVar 并改为对其包含
	 * 的表达式求值。
	 */
	itlist = build_tlist_index_other_vars(topplan->targetlist, resultRelation);

	rlist = fix_join_expr(root,
						  rlist,
						  itlist,
						  NULL,
						  resultRelation,
						  rtoffset,
						  NRM_EQUAL,
						  NUM_EXEC_TLIST(topplan));

	pfree(itlist);

	return rlist;
}

/*
 * fix_windowagg_condition_expr_mutator
 * 		用于将 WindowFunc 替换为目标列表中引用该 WindowFunc 的对应 Var 的
 * 		mutator 函数。
 */
static Node *
fix_windowagg_condition_expr_mutator(Node *node,
									 fix_windowagg_cond_context *context)
{
	if (node == NULL)
		return NULL;

	if (IsA(node, WindowFunc))
	{
		Var		   *newvar;

		newvar = search_indexed_tlist_for_non_var((Expr *) node,
												  context->subplan_itlist,
												  context->newvarno);
		if (newvar)
			return (Node *) newvar;
		elog(ERROR, "WindowFunc not found in subplan target lists");
	}

	return expression_tree_mutator(node,
								   fix_windowagg_condition_expr_mutator,
								   context);
}

/*
 * fix_windowagg_condition_expr
 * 		转换 "runcondition" 中的引用，使任何 WindowFunc 引用都被替换为引用
 * 		"subplan_itlist" 中匹配 WindowFunc 的 Var。
 */
static List *
fix_windowagg_condition_expr(PlannerInfo *root,
							 List *runcondition,
							 indexed_tlist *subplan_itlist)
{
	fix_windowagg_cond_context context;

	context.root = root;
	context.subplan_itlist = subplan_itlist;
	context.newvarno = 0;

	return (List *) fix_windowagg_condition_expr_mutator((Node *) runcondition,
														 &context);
}

/*
 * set_windowagg_runcondition_references
 * 		转换 "runcondition" 中的引用，使任何 WindowFunc 引用都被替换为引用
 * 		"plan" 目标列表中匹配 WindowFunc 的 Var。
 */
static List *
set_windowagg_runcondition_references(PlannerInfo *root,
									  List *runcondition,
									  Plan *plan)
{
	List	   *newlist;
	indexed_tlist *itlist;

	itlist = build_tlist_index(plan->targetlist);

	newlist = fix_windowagg_condition_expr(root, runcondition, itlist);

	pfree(itlist);

	return newlist;
}

/*
 * find_minmax_agg_replacement_param
 * 		如果给定的 Aggref 是我们正在优化为子查询的那个（参见 planagg.c），
 * 		则返回应替换它的 Param。否则返回 NULL。
 *
 * 导出此函数以便 SS_finalize_plan 在 setrefs.c 运行之前使用。注意在从
 * MinMaxAggPath 构建 Plan 之前，它不会找到任何东西，因为否则
 * root->minmax_aggs 绝不会被填充。
 */
Param *
find_minmax_agg_replacement_param(PlannerInfo *root, Aggref *aggref)
{
	if (root->minmax_aggs != NIL &&
		list_length(aggref->args) == 1)
	{
		TargetEntry *curTarget = (TargetEntry *) linitial(aggref->args);
		ListCell   *lc;

		foreach(lc, root->minmax_aggs)
		{
			MinMaxAggInfo *mminfo = (MinMaxAggInfo *) lfirst(lc);

			if (mminfo->aggfnoid == aggref->aggfnoid &&
				equal(mminfo->target, curTarget->expr))
				return mminfo->param;
		}
	}
	return NULL;
}


/*****************************************************************************
 * 					查询依赖管理
 *****************************************************************************/

/*
 * record_plan_function_dependency
 * 		将当前计划标记为依赖于某个特定函数。
 *
 * 导出此函数以便函数内联代码能够记录对它已从计划树中移除的函数的依赖。
 */
void
record_plan_function_dependency(PlannerInfo *root, Oid funcid)
{
	/*
	 * 出于性能原因，我们不跟踪内置函数；我们假设它们绝不会变更（或者至少不会
	 * 以使依赖它们的计划失效的方式变更）。为此，我们可以将内置函数视为 OID
	 * 小于 FirstUnpinnedObjectId 的函数。注意 OID 生成器保证在启动之后绝不会
	 * 生成这样的 OID，即使发生 OID 回卷也是如此。
	 */
	if (funcid >= (Oid) FirstUnpinnedObjectId)
	{
		PlanInvalItem *inval_item = makeNode(PlanInvalItem);

		/*
		 * 使用 pg_proc 上的任意 syscache 都可以，但最简单的是 PROCOID，因为我们
		 * 手头已经有该函数的 OID。注意 plancache.c 知道我们使用的是 PROCOID。
		 */
		inval_item->cacheId = PROCOID;
		inval_item->hashValue = GetSysCacheHashValue1(PROCOID,
													  ObjectIdGetDatum(funcid));

		root->glob->invalItems = lappend(root->glob->invalItems, inval_item);
	}
}

/*
 * record_plan_type_dependency
 * 		将当前计划标记为依赖于某个特定类型。
 *
 * 导出此函数以便 eval_const_expressions 能够记录对它已移除对应
 * CoerceToDomain 节点的域的依赖。
 *
 * 目前我们不需要记录对计划中含有对应 CoerceToDomain 节点的域的依赖，尽管
 * 未来可能会改变。因此本模块实际上并未调用此函数，不过将来某天
 * fix_expr_common 可能会调用它。
 */
void
record_plan_type_dependency(PlannerInfo *root, Oid typid)
{
	/*
	 * 与 record_plan_function_dependency 一样，忽略有人修改内置域的可能性。
	 */
	if (typid >= (Oid) FirstUnpinnedObjectId)
	{
		PlanInvalItem *inval_item = makeNode(PlanInvalItem);

		/*
		 * 使用 pg_type 上的任意 syscache 都可以，但最简单的是 TYPEOID，因为我们
		 * 手头已经有该类型的 OID。注意 plancache.c 知道我们使用的是 TYPEOID。
		 */
		inval_item->cacheId = TYPEOID;
		inval_item->hashValue = GetSysCacheHashValue1(TYPEOID,
													  ObjectIdGetDatum(typid));

		root->glob->invalItems = lappend(root->glob->invalItems, inval_item);
	}
}

/*
 * extract_query_dependencies
 * 		给定已重写但尚未规划的一个或多个查询（即 Query 节点或 Query 节点
 * 		列表），像 set_plan_references 那样提取依赖项。同时检测是否有任何
 * 		重写步骤受到 RLS 的影响。
 *
 * plancache.c 需要此函数来处理已缓存未规划查询的失效。
 *
 * 注意：此函数不经过 eval_const_expressions，因此不会反映其向 invalItems
 * 列表中添加的内联函数和被消除的 CoerceToDomain 节点。对于函数这显然没有
 * 关系，因为我们无论如何都会在原始查询树中看到它们。对于域也没有关系，因为
 * 除非域被消除，否则我们不关心它们。也就是说，计划可能具有查询树所没有的域
 * 依赖项。
 */
void
extract_query_dependencies(Node *query,
						   List **relationOids,
						   List **invalItems,
						   bool *hasRowSecurity)
{
	PlannerGlobal glob;
	PlannerInfo root;

	/* 构造哑规划器状态，以便复用本模块的机制 */
	MemSet(&glob, 0, sizeof(glob));
	glob.type = T_PlannerGlobal;
	glob.relationOids = NIL;
	glob.invalItems = NIL;
	/* 权宜之计：使用 glob.dependsOnRole 来收集 hasRowSecurity 标志 */
	glob.dependsOnRole = false;

	MemSet(&root, 0, sizeof(root));
	root.type = T_PlannerInfo;
	root.glob = &glob;

	(void) extract_query_dependencies_walker(query, &root);

	*relationOids = glob.relationOids;
	*invalItems = glob.invalItems;
	*hasRowSecurity = glob.dependsOnRole;
}

/*
 * extract_query_dependencies 的树遍历器。
 *
 * 导出此函数以便 expression_planner_with_deps 在简单表达式上调用它（在该
 * 情形下是规划之后而非规划之前）。那种用法中 glob.dependsOnRole 没有
 * 意义，但 relationOids 和 invalItems 列表会按需添加。
 */
bool
extract_query_dependencies_walker(Node *node, PlannerInfo *context)
{
	if (node == NULL)
		return false;
	Assert(!IsA(node, PlaceHolderVar));
	if (IsA(node, Query))
	{
		Query	   *query = (Query *) node;
		ListCell   *lc;

		if (query->commandType == CMD_UTILITY)
		{
			/*
			 * 此逻辑必须处理任何语法分析非平凡的实用命令（参见
			 * stmt_requires_parse_analysis）。
			 *
			 * 值得注意的是，CALL 需要独立处理。
			 */
			if (IsA(query->utilityStmt, CallStmt))
			{
				CallStmt   *callstmt = (CallStmt *) query->utilityStmt;

				/* 无需检查 funccall，只需检查转换后的表达式 */
				(void) extract_query_dependencies_walker((Node *) callstmt->funcexpr,
														 context);
				(void) extract_query_dependencies_walker((Node *) callstmt->outargs,
														 context);
				return false;
			}

			/*
			 * 忽略其他实用语句，除了包含已解析但未规划查询的语句（如 EXPLAIN）。对于
			 * 这类语句，我们只需将注意力转移到所包含的查询上。
			 */
			query = UtilityContainsQuery(query->utilityStmt);
			if (query == NULL)
				return false;
		}

		/* 记录是否有任何 Query 被重写器应用了 RLS 过滤条件（qual） */
		if (query->hasRowSecurity)
			context->glob->dependsOnRole = true;

		/* 收集该 Query 的 rtable 中的关系 OID */
		foreach(lc, query->rtable)
		{
			RangeTblEntry *rte = (RangeTblEntry *) lfirst(lc);

			if (rte->rtekind == RTE_RELATION ||
				(rte->rtekind == RTE_SUBQUERY && OidIsValid(rte->relid)) ||
				(rte->rtekind == RTE_NAMEDTUPLESTORE && OidIsValid(rte->relid)))
				context->glob->relationOids =
					lappend_oid(context->glob->relationOids, rte->relid);
		}

		/* 并递归进入该查询的子表达式 */
		return query_tree_walker(query, extract_query_dependencies_walker,
								 context, 0);
	}
	/* 提取函数依赖并检查 regclass Const */
	fix_expr_common(context, node);
	return expression_tree_walker(node, extract_query_dependencies_walker,
								  context);
}

/*
 * 记录 setrefs 处理期间从计划中移除的节点的某些细节，以便供试图通过检查
 * 最终计划树来重建规划器决策的代码使用。
 */
static void
record_elided_node(PlannerGlobal *glob, int plan_node_id,
				   NodeTag elided_type, Bitmapset *relids)
{
	ElidedNode *n = makeNode(ElidedNode);

	n->plan_node_id = plan_node_id;
	n->elided_type = elided_type;
	n->relids = relids;

	glob->elidedNodes = lappend(glob->elidedNodes, n);
}
