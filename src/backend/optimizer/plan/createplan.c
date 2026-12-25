/*-------------------------------------------------------------------------
 *
 * createplan.c
 * 	  用于为处理查询创建所需计划的例程。
 * 	  规划已完成，只需将选定的 Path 转换为 Plan。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/plan/createplan.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/sysattr.h"
#include "access/transam.h"
#include "catalog/pg_class.h"
#include "foreign/fdwapi.h"
#include "miscadmin.h"
#include "nodes/extensible.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/clauses.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/paramassign.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/placeholder.h"
#include "optimizer/plancat.h"
#include "optimizer/planmain.h"
#include "optimizer/prep.h"
#include "optimizer/restrictinfo.h"
#include "optimizer/subselect.h"
#include "optimizer/tlist.h"
#include "parser/parse_clause.h"
#include "parser/parsetree.h"
#include "partitioning/partprune.h"
#include "tcop/tcopprot.h"
#include "utils/lsyscache.h"


/*
 * 可出现在 create_plan_recurse() 的 flags 参数中的标志位。
 * 这些标志可以通过按位或组合使用。
 *
 * CP_EXACT_TLIST 指定生成的计划节点必须严格返回由路径的 pathtarget 指定的
 * tlist（如果同时设置了 CP_SMALL_TLIST 和 CP_LABEL_TLIST，此标志会覆盖
 * 它们）。否则，允许计划节点仅返回计算 pathtarget 所需的 Vars 和
 * PlaceHolderVars。
 *
 * CP_SMALL_TLIST 指定优先使用更窄的 tlist。此标志由 Sort 和 Hash 等父节点
 * 向下传递，因为它们必须存储返回的元组。
 *
 * CP_LABEL_TLIST 指定计划节点必须返回与其 pathtarget 中指定的任何
 * sortgrouprefs 相匹配的列，并带有相应的 ressortgroupref 标签。此标志由
 * Sort 和 Group 等父节点向下传递，因为它们需要在输入中获取这些值。
 *
 * CP_IGNORE_TLIST 指定调用方计划替换目标列表，因此无论生成什么样的目标列表
 * 都无关紧要。
 */
#define CP_EXACT_TLIST		0x0001	/* Plan 必须返回指定的 tlist */
#define CP_SMALL_TLIST		0x0002	/* 优先使用更窄的 tlist */
#define CP_LABEL_TLIST		0x0004	/* tlist 必须包含 sortgrouprefs */
#define CP_IGNORE_TLIST		0x0008	/* 调用方将替换 tlist */


static Plan *create_plan_recurse(PlannerInfo *root, Path *best_path,
								 int flags);
static Plan *create_scan_plan(PlannerInfo *root, Path *best_path,
							  int flags);
static List *build_path_tlist(PlannerInfo *root, Path *path);
static bool use_physical_tlist(PlannerInfo *root, Path *path, int flags);
static List *get_gating_quals(PlannerInfo *root, List *quals);
static Plan *create_gating_plan(PlannerInfo *root, Path *path, Plan *plan,
								List *gating_quals);
static Plan *create_join_plan(PlannerInfo *root, JoinPath *best_path);
static bool mark_async_capable_plan(Plan *plan, Path *path);
static Plan *create_append_plan(PlannerInfo *root, AppendPath *best_path,
								int flags);
static Plan *create_merge_append_plan(PlannerInfo *root, MergeAppendPath *best_path,
									  int flags);
static Result *create_group_result_plan(PlannerInfo *root,
										GroupResultPath *best_path);
static ProjectSet *create_project_set_plan(PlannerInfo *root, ProjectSetPath *best_path);
static Material *create_material_plan(PlannerInfo *root, MaterialPath *best_path,
									  int flags);
static Memoize *create_memoize_plan(PlannerInfo *root, MemoizePath *best_path,
									int flags);
static Gather *create_gather_plan(PlannerInfo *root, GatherPath *best_path);
static Plan *create_projection_plan(PlannerInfo *root,
									ProjectionPath *best_path,
									int flags);
static Plan *inject_projection_plan(Plan *subplan, List *tlist,
									bool parallel_safe);
static Sort *create_sort_plan(PlannerInfo *root, SortPath *best_path, int flags);
static IncrementalSort *create_incrementalsort_plan(PlannerInfo *root,
													IncrementalSortPath *best_path, int flags);
static Group *create_group_plan(PlannerInfo *root, GroupPath *best_path);
static Unique *create_unique_plan(PlannerInfo *root, UniquePath *best_path, int flags);
static Agg *create_agg_plan(PlannerInfo *root, AggPath *best_path);
static Plan *create_groupingsets_plan(PlannerInfo *root, GroupingSetsPath *best_path);
static Result *create_minmaxagg_plan(PlannerInfo *root, MinMaxAggPath *best_path);
static WindowAgg *create_windowagg_plan(PlannerInfo *root, WindowAggPath *best_path);
static SetOp *create_setop_plan(PlannerInfo *root, SetOpPath *best_path,
								int flags);
static RecursiveUnion *create_recursiveunion_plan(PlannerInfo *root, RecursiveUnionPath *best_path);
static LockRows *create_lockrows_plan(PlannerInfo *root, LockRowsPath *best_path,
									  int flags);
static ModifyTable *create_modifytable_plan(PlannerInfo *root, ModifyTablePath *best_path);
static Limit *create_limit_plan(PlannerInfo *root, LimitPath *best_path,
								int flags);
static SeqScan *create_seqscan_plan(PlannerInfo *root, Path *best_path,
									List *tlist, List *scan_clauses);
static SampleScan *create_samplescan_plan(PlannerInfo *root, Path *best_path,
										  List *tlist, List *scan_clauses);
static Scan *create_indexscan_plan(PlannerInfo *root, IndexPath *best_path,
								   List *tlist, List *scan_clauses, bool indexonly);
static BitmapHeapScan *create_bitmap_scan_plan(PlannerInfo *root,
											   BitmapHeapPath *best_path,
											   List *tlist, List *scan_clauses);
static Plan *create_bitmap_subplan(PlannerInfo *root, Path *bitmapqual,
								   List **qual, List **indexqual, List **indexECs);
static void bitmap_subplan_mark_shared(Plan *plan);
static TidScan *create_tidscan_plan(PlannerInfo *root, TidPath *best_path,
									List *tlist, List *scan_clauses);
static TidRangeScan *create_tidrangescan_plan(PlannerInfo *root,
											  TidRangePath *best_path,
											  List *tlist,
											  List *scan_clauses);
static SubqueryScan *create_subqueryscan_plan(PlannerInfo *root,
											  SubqueryScanPath *best_path,
											  List *tlist, List *scan_clauses);
static FunctionScan *create_functionscan_plan(PlannerInfo *root, Path *best_path,
											  List *tlist, List *scan_clauses);
static ValuesScan *create_valuesscan_plan(PlannerInfo *root, Path *best_path,
										  List *tlist, List *scan_clauses);
static TableFuncScan *create_tablefuncscan_plan(PlannerInfo *root, Path *best_path,
												List *tlist, List *scan_clauses);
static CteScan *create_ctescan_plan(PlannerInfo *root, Path *best_path,
									List *tlist, List *scan_clauses);
static NamedTuplestoreScan *create_namedtuplestorescan_plan(PlannerInfo *root,
															Path *best_path, List *tlist, List *scan_clauses);
static Result *create_resultscan_plan(PlannerInfo *root, Path *best_path,
									  List *tlist, List *scan_clauses);
static WorkTableScan *create_worktablescan_plan(PlannerInfo *root, Path *best_path,
												List *tlist, List *scan_clauses);
static ForeignScan *create_foreignscan_plan(PlannerInfo *root, ForeignPath *best_path,
											List *tlist, List *scan_clauses);
static CustomScan *create_customscan_plan(PlannerInfo *root,
										  CustomPath *best_path,
										  List *tlist, List *scan_clauses);
static NestLoop *create_nestloop_plan(PlannerInfo *root, NestPath *best_path);
static MergeJoin *create_mergejoin_plan(PlannerInfo *root, MergePath *best_path);
static HashJoin *create_hashjoin_plan(PlannerInfo *root, HashPath *best_path);
static Node *replace_nestloop_params(PlannerInfo *root, Node *expr);
static Node *replace_nestloop_params_mutator(Node *node, PlannerInfo *root);
static void fix_indexqual_references(PlannerInfo *root, IndexPath *index_path,
									 List **stripped_indexquals_p,
									 List **fixed_indexquals_p);
static List *fix_indexorderby_references(PlannerInfo *root, IndexPath *index_path);
static Node *fix_indexqual_clause(PlannerInfo *root,
								  IndexOptInfo *index, int indexcol,
								  Node *clause, List *indexcolnos);
static Node *fix_indexqual_operand(Node *node, IndexOptInfo *index, int indexcol);
static List *get_switched_clauses(List *clauses, Relids outerrelids);
static List *order_qual_clauses(PlannerInfo *root, List *clauses);
static void copy_generic_path_info(Plan *dest, Path *src);
static void copy_plan_costsize(Plan *dest, Plan *src);
static void label_sort_with_costsize(PlannerInfo *root, Sort *plan,
									 double limit_tuples);
static void label_incrementalsort_with_costsize(PlannerInfo *root, IncrementalSort *plan,
												List *pathkeys, double limit_tuples);
static SeqScan *make_seqscan(List *qptlist, List *qpqual, Index scanrelid);
static SampleScan *make_samplescan(List *qptlist, List *qpqual, Index scanrelid,
								   TableSampleClause *tsc);
static IndexScan *make_indexscan(List *qptlist, List *qpqual, Index scanrelid,
								 Oid indexid, List *indexqual, List *indexqualorig,
								 List *indexorderby, List *indexorderbyorig,
								 List *indexorderbyops,
								 ScanDirection indexscandir);
static IndexOnlyScan *make_indexonlyscan(List *qptlist, List *qpqual,
										 Index scanrelid, Oid indexid,
										 List *indexqual, List *recheckqual,
										 List *indexorderby,
										 List *indextlist,
										 ScanDirection indexscandir);
static BitmapIndexScan *make_bitmap_indexscan(Index scanrelid, Oid indexid,
											  List *indexqual,
											  List *indexqualorig);
static BitmapHeapScan *make_bitmap_heapscan(List *qptlist,
											List *qpqual,
											Plan *lefttree,
											List *bitmapqualorig,
											Index scanrelid);
static TidScan *make_tidscan(List *qptlist, List *qpqual, Index scanrelid,
							 List *tidquals);
static TidRangeScan *make_tidrangescan(List *qptlist, List *qpqual,
									   Index scanrelid, List *tidrangequals);
static SubqueryScan *make_subqueryscan(List *qptlist,
									   List *qpqual,
									   Index scanrelid,
									   Plan *subplan);
static FunctionScan *make_functionscan(List *qptlist, List *qpqual,
									   Index scanrelid, List *functions, bool funcordinality);
static ValuesScan *make_valuesscan(List *qptlist, List *qpqual,
								   Index scanrelid, List *values_lists);
static TableFuncScan *make_tablefuncscan(List *qptlist, List *qpqual,
										 Index scanrelid, TableFunc *tablefunc);
static CteScan *make_ctescan(List *qptlist, List *qpqual,
							 Index scanrelid, int ctePlanId, int cteParam);
static NamedTuplestoreScan *make_namedtuplestorescan(List *qptlist, List *qpqual,
													 Index scanrelid, char *enrname);
static WorkTableScan *make_worktablescan(List *qptlist, List *qpqual,
										 Index scanrelid, int wtParam);
static RecursiveUnion *make_recursive_union(List *tlist,
											Plan *lefttree,
											Plan *righttree,
											int wtParam,
											List *distinctList,
											Cardinality numGroups);
static BitmapAnd *make_bitmap_and(List *bitmapplans);
static BitmapOr *make_bitmap_or(List *bitmapplans);
static NestLoop *make_nestloop(List *tlist,
							   List *joinclauses, List *otherclauses, List *nestParams,
							   Plan *lefttree, Plan *righttree,
							   JoinType jointype, bool inner_unique);
static HashJoin *make_hashjoin(List *tlist,
							   List *joinclauses, List *otherclauses,
							   List *hashclauses,
							   List *hashoperators, List *hashcollations,
							   List *hashkeys,
							   Plan *lefttree, Plan *righttree,
							   JoinType jointype, bool inner_unique);
static Hash *make_hash(Plan *lefttree,
					   List *hashkeys,
					   Oid skewTable,
					   AttrNumber skewColumn,
					   bool skewInherit);
static MergeJoin *make_mergejoin(List *tlist,
								 List *joinclauses, List *otherclauses,
								 List *mergeclauses,
								 Oid *mergefamilies,
								 Oid *mergecollations,
								 bool *mergereversals,
								 bool *mergenullsfirst,
								 Plan *lefttree, Plan *righttree,
								 JoinType jointype, bool inner_unique,
								 bool skip_mark_restore);
static Sort *make_sort(Plan *lefttree, int numCols,
					   AttrNumber *sortColIdx, Oid *sortOperators,
					   Oid *collations, bool *nullsFirst);
static IncrementalSort *make_incrementalsort(Plan *lefttree,
											 int numCols, int nPresortedCols,
											 AttrNumber *sortColIdx, Oid *sortOperators,
											 Oid *collations, bool *nullsFirst);
static Plan *prepare_sort_from_pathkeys(Plan *lefttree, List *pathkeys,
										Relids relids,
										const AttrNumber *reqColIdx,
										bool adjust_tlist_in_place,
										int *p_numsortkeys,
										AttrNumber **p_sortColIdx,
										Oid **p_sortOperators,
										Oid **p_collations,
										bool **p_nullsFirst);
static Sort *make_sort_from_pathkeys(Plan *lefttree, List *pathkeys,
									 Relids relids);
static IncrementalSort *make_incrementalsort_from_pathkeys(Plan *lefttree,
														   List *pathkeys, Relids relids, int nPresortedCols);
static Sort *make_sort_from_groupcols(List *groupcls,
									  AttrNumber *grpColIdx,
									  Plan *lefttree);
static Material *make_material(Plan *lefttree);
static Memoize *make_memoize(Plan *lefttree, Oid *hashoperators,
							 Oid *collations, List *param_exprs,
							 bool singlerow, bool binary_mode,
							 uint32 est_entries, Bitmapset *keyparamids,
							 Cardinality est_calls,
							 Cardinality est_unique_keys,
							 double est_hit_ratio);
static WindowAgg *make_windowagg(List *tlist, WindowClause *wc,
								 int partNumCols, AttrNumber *partColIdx, Oid *partOperators, Oid *partCollations,
								 int ordNumCols, AttrNumber *ordColIdx, Oid *ordOperators, Oid *ordCollations,
								 List *runCondition, List *qual, bool topWindow,
								 Plan *lefttree);
static Group *make_group(List *tlist, List *qual, int numGroupCols,
						 AttrNumber *grpColIdx, Oid *grpOperators, Oid *grpCollations,
						 Plan *lefttree);
static Unique *make_unique_from_pathkeys(Plan *lefttree,
										 List *pathkeys, int numCols,
										 Relids relids);
static Gather *make_gather(List *qptlist, List *qpqual,
						   int nworkers, int rescan_param, bool single_copy, Plan *subplan);
static SetOp *make_setop(SetOpCmd cmd, SetOpStrategy strategy,
						 List *tlist, Plan *lefttree, Plan *righttree,
						 List *groupList, Cardinality numGroups);
static LockRows *make_lockrows(Plan *lefttree, List *rowMarks, int epqParam);
static Result *make_gating_result(List *tlist, Node *resconstantqual,
								  Plan *subplan);
static Result *make_one_row_result(List *tlist, Node *resconstantqual,
								   RelOptInfo *rel);
static ProjectSet *make_project_set(List *tlist, Plan *subplan);
static ModifyTable *make_modifytable(PlannerInfo *root, Plan *subplan,
									 CmdType operation, bool canSetTag,
									 Index nominalRelation, Index rootRelation,
									 List *resultRelations,
									 List *updateColnosLists,
									 List *withCheckOptionLists, List *returningLists,
									 List *rowMarks, OnConflictExpr *onconflict,
									 List *mergeActionLists, List *mergeJoinConditions,
									 int epqParam);
static GatherMerge *create_gather_merge_plan(PlannerInfo *root,
											 GatherMergePath *best_path);


/*
 * create_plan
 * 	  从节点 'best_path' 开始递归处理所需的路径节点树，为查询创建
 * 	  访问计划。对于找到的每个路径节点，创建包含适当 ID、目标列表和
 * 	  限定条件信息的对应计划节点。
 *
 * 	  计划树中的 tlist 和 qual 仍处于规划器格式，即 Var 仍对应解析器的
 * 	  编号。稍后将由 setrefs.c 修正。
 *
 * 	  best_path 是最优访问路径
 *
 * 	  返回一棵 Plan 树。
 */
Plan *
create_plan(PlannerInfo *root, Path *best_path)
{
	Plan	   *plan;

	/* plan_params 不应在当前查询层级中使用 */
	Assert(root->plan_params == NIL);

	/* 在 PlannerInfo 中初始化本模块的工作区 */
	root->curOuterRels = NULL;
	root->curOuterParams = NIL;

	/* 递归处理路径树，要求返回正确的 tlist 结果 */
	plan = create_plan_recurse(root, best_path, CP_EXACT_TLIST);

	/*
	 * 确保最顶层计划节点的目标列表暴露原始列名和其他装饰性信息。规划器内部
	 * 生成的目标列表不关心这些内容，但在执行时看到的顶层 tlist 上必须保留
	 * 它们。不过，ModifyTable 计划节点的目标列表不与查询树目标列表匹配。
	 */
	if (!IsA(plan, ModifyTable))
		apply_tlist_labeling(plan->targetlist, root->processed_tlist);

	/*
	 * 将当前查询层级创建的任何 InitPlan 附加到最顶层计划节点。（原则上
	 * InitPlan 可以放在引用它的位置或其之上的任何计划节点上，但似乎没有理由
	 * 将它们放在低于当前查询层级最顶层节点的位置。此外，在尝试修改此处之前，
	 * 请参阅 SS_finalize_plan 的注释。）
	 */
	SS_attach_initplans(root, plan);

	/* 检查是否已成功将所有 NestLoopParams 分配给计划节点 */
	if (root->curOuterParams != NIL)
		elog(ERROR, "failed to assign all NestLoopParams to plan nodes");

	/*
	 * 重置 plan_params，以确保用于 nestloop 参数的参数 ID 不会被后续重用
	 */
	root->plan_params = NIL;

	return plan;
}

/*
 * create_plan_recurse
 * 	  create_plan() 的递归核心实现。
 */
static Plan *
create_plan_recurse(PlannerInfo *root, Path *best_path, int flags)
{
	Plan	   *plan;

	/* 防止因计划过于复杂而导致栈溢出 */
	check_stack_depth();

	switch (best_path->pathtype)
	{
		case T_SeqScan:
		case T_SampleScan:
		case T_IndexScan:
		case T_IndexOnlyScan:
		case T_BitmapHeapScan:
		case T_TidScan:
		case T_TidRangeScan:
		case T_SubqueryScan:
		case T_FunctionScan:
		case T_TableFuncScan:
		case T_ValuesScan:
		case T_CteScan:
		case T_WorkTableScan:
		case T_NamedTuplestoreScan:
		case T_ForeignScan:
		case T_CustomScan:
			plan = create_scan_plan(root, best_path, flags);
			break;
		case T_HashJoin:
		case T_MergeJoin:
		case T_NestLoop:
			plan = create_join_plan(root,
									(JoinPath *) best_path);
			break;
		case T_Append:
			plan = create_append_plan(root,
									  (AppendPath *) best_path,
									  flags);
			break;
		case T_MergeAppend:
			plan = create_merge_append_plan(root,
											(MergeAppendPath *) best_path,
											flags);
			break;
		case T_Result:
			if (IsA(best_path, ProjectionPath))
			{
				plan = create_projection_plan(root,
											  (ProjectionPath *) best_path,
											  flags);
			}
			else if (IsA(best_path, MinMaxAggPath))
			{
				plan = (Plan *) create_minmaxagg_plan(root,
													  (MinMaxAggPath *) best_path);
			}
			else if (IsA(best_path, GroupResultPath))
			{
				plan = (Plan *) create_group_result_plan(root,
														 (GroupResultPath *) best_path);
			}
			else
			{
				/* 简单的 RTE_RESULT 基关系 */
				Assert(IsA(best_path, Path));
				plan = create_scan_plan(root, best_path, flags);
			}
			break;
		case T_ProjectSet:
			plan = (Plan *) create_project_set_plan(root,
													(ProjectSetPath *) best_path);
			break;
		case T_Material:
			plan = (Plan *) create_material_plan(root,
												 (MaterialPath *) best_path,
												 flags);
			break;
		case T_Memoize:
			plan = (Plan *) create_memoize_plan(root,
												(MemoizePath *) best_path,
												flags);
			break;
		case T_Unique:
			plan = (Plan *) create_unique_plan(root,
											   (UniquePath *) best_path,
											   flags);
			break;
		case T_Gather:
			plan = (Plan *) create_gather_plan(root,
											   (GatherPath *) best_path);
			break;
		case T_Sort:
			plan = (Plan *) create_sort_plan(root,
											 (SortPath *) best_path,
											 flags);
			break;
		case T_IncrementalSort:
			plan = (Plan *) create_incrementalsort_plan(root,
														(IncrementalSortPath *) best_path,
														flags);
			break;
		case T_Group:
			plan = (Plan *) create_group_plan(root,
											  (GroupPath *) best_path);
			break;
		case T_Agg:
			if (IsA(best_path, GroupingSetsPath))
				plan = create_groupingsets_plan(root,
												(GroupingSetsPath *) best_path);
			else
			{
				Assert(IsA(best_path, AggPath));
				plan = (Plan *) create_agg_plan(root,
												(AggPath *) best_path);
			}
			break;
		case T_WindowAgg:
			plan = (Plan *) create_windowagg_plan(root,
												  (WindowAggPath *) best_path);
			break;
		case T_SetOp:
			plan = (Plan *) create_setop_plan(root,
											  (SetOpPath *) best_path,
											  flags);
			break;
		case T_RecursiveUnion:
			plan = (Plan *) create_recursiveunion_plan(root,
													   (RecursiveUnionPath *) best_path);
			break;
		case T_LockRows:
			plan = (Plan *) create_lockrows_plan(root,
												 (LockRowsPath *) best_path,
												 flags);
			break;
		case T_ModifyTable:
			plan = (Plan *) create_modifytable_plan(root,
													(ModifyTablePath *) best_path);
			break;
		case T_Limit:
			plan = (Plan *) create_limit_plan(root,
											  (LimitPath *) best_path,
											  flags);
			break;
		case T_GatherMerge:
			plan = (Plan *) create_gather_merge_plan(root,
													 (GatherMergePath *) best_path);
			break;
		default:
			elog(ERROR, "unrecognized node type: %d",
				 (int) best_path->pathtype);
			plan = NULL;		/* 避免编译器告警 */
			break;
	}

	return plan;
}

/*
 * create_scan_plan
 * 	 为 'best_path' 的父关系创建扫描计划。
 */
static Plan *
create_scan_plan(PlannerInfo *root, Path *best_path, int flags)
{
	RelOptInfo *rel = best_path->parent;
	List	   *scan_clauses;
	List	   *gating_clauses;
	List	   *tlist;
	Plan	   *plan;

	/*
	 * 从父关系中提取相关的约束子句。执行器必须在扫描期间应用所有这些约束，
	 * 伪常量除外，伪常量将在下文处理。
	 *
	 * 如果这是普通索引扫描或仅索引扫描，无需考虑由索引谓词蕴含的约束子句，
	 * 因此使用 indrestrictinfo 而非 baserestrictinfo。注意，位图索引扫描无法
	 * 这样做，因为所涉及的索引不一定只有一个；但这无关紧要，因为
	 * create_bitmap_scan_plan() 无论如何都可以通过谓词证明消除此类子句。
	 */
	switch (best_path->pathtype)
	{
		case T_IndexScan:
		case T_IndexOnlyScan:
			scan_clauses = castNode(IndexPath, best_path)->indexinfo->indrestrictinfo;
			break;
		default:
			scan_clauses = rel->baserestrictinfo;
			break;
	}

	/*
	 * 如果这是参数化扫描，还需要强制执行来自外层关系的所有可用连接子句。
	 *
	 * 为谨慎起见，不要修改已存储的 baserestrictinfo 列表。
	 */
	if (best_path->param_info)
		scan_clauses = list_concat_copy(scan_clauses,
										best_path->param_info->ppi_clauses);

	/*
	 * 检测是否存在需要处理的伪常量 qual。然后，如果需要门控 Result 节点，
	 * 它将能够执行投影，因此对子节点的 tlist 没有任何要求。
	 *
	 * 如果此节点用于替换连接，则它必须是外部扫描或自定义扫描，并且 FDW 或
	 * 自定义扫描提供程序会在最优路径中存储要应用于连接的 RestrictInfo 节点
	 * 列表；在这种情况下请检查该列表。
	 */
	if (IS_JOIN_REL(rel))
	{
		List	   *join_clauses;

		Assert(best_path->pathtype == T_ForeignScan ||
			   best_path->pathtype == T_CustomScan);
		if (best_path->pathtype == T_ForeignScan)
			join_clauses = ((ForeignPath *) best_path)->fdw_restrictinfo;
		else
			join_clauses = ((CustomPath *) best_path)->custom_restrictinfo;

		gating_clauses = get_gating_quals(root, join_clauses);
	}
	else
		gating_clauses = get_gating_quals(root, scan_clauses);
	if (gating_clauses)
		flags = 0;

	/*
	 * 对于表扫描，我们倾向于生成按顺序包含所有 Var 的 tlist，而不是使用
	 * 关系目标列表（它仅包含查询实际所需的 Var）。如果可能，这允许执行器
	 * 优化掉对表元组的投影操作。
	 *
	 * 但如果调用方无论如何都会忽略我们的 tlist，就没有必要生成 tlist 了。
	 * 此处使用精确相等测试，以便仅在 CP_IGNORE_TLIST 是唯一设置的标志时才适用。
	 */
	if (flags == CP_IGNORE_TLIST)
	{
		tlist = NULL;
	}
	else if (use_physical_tlist(root, best_path, flags))
	{
		if (best_path->pathtype == T_IndexOnlyScan)
		{
			/* 对于仅索引扫描，首选的 tlist 是索引的 tlist */
			tlist = copyObject(((IndexPath *) best_path)->indexinfo->indextlist);

			/*
			 * 如果请求，则将 sortgroupref 数据传递到替换后的 tlist（use_physical_tlist
			 * 已检查此操作可行）。
			 */
			if (flags & CP_LABEL_TLIST)
				apply_pathtarget_labeling_to_tlist(tlist, best_path->pathtarget);
		}
		else
		{
			tlist = build_physical_tlist(root, rel);
			if (tlist == NIL)
			{
				/* 因存在已删除列而失败，改用常规方法 */
				tlist = build_path_tlist(root, best_path);
			}
			else
			{
				/* 如上所述，将 sortgroupref 数据传递到替换后的 tlist */
				if (flags & CP_LABEL_TLIST)
					apply_pathtarget_labeling_to_tlist(tlist, best_path->pathtarget);
			}
		}
	}
	else
	{
		tlist = build_path_tlist(root, best_path);
	}

	switch (best_path->pathtype)
	{
		case T_SeqScan:
			plan = (Plan *) create_seqscan_plan(root,
												best_path,
												tlist,
												scan_clauses);
			break;

		case T_SampleScan:
			plan = (Plan *) create_samplescan_plan(root,
												   best_path,
												   tlist,
												   scan_clauses);
			break;

		case T_IndexScan:
			plan = (Plan *) create_indexscan_plan(root,
												  (IndexPath *) best_path,
												  tlist,
												  scan_clauses,
												  false);
			break;

		case T_IndexOnlyScan:
			plan = (Plan *) create_indexscan_plan(root,
												  (IndexPath *) best_path,
												  tlist,
												  scan_clauses,
												  true);
			break;

		case T_BitmapHeapScan:
			plan = (Plan *) create_bitmap_scan_plan(root,
													(BitmapHeapPath *) best_path,
													tlist,
													scan_clauses);
			break;

		case T_TidScan:
			plan = (Plan *) create_tidscan_plan(root,
												(TidPath *) best_path,
												tlist,
												scan_clauses);
			break;

		case T_TidRangeScan:
			plan = (Plan *) create_tidrangescan_plan(root,
													 (TidRangePath *) best_path,
													 tlist,
													 scan_clauses);
			break;

		case T_SubqueryScan:
			plan = (Plan *) create_subqueryscan_plan(root,
													 (SubqueryScanPath *) best_path,
													 tlist,
													 scan_clauses);
			break;

		case T_FunctionScan:
			plan = (Plan *) create_functionscan_plan(root,
													 best_path,
													 tlist,
													 scan_clauses);
			break;

		case T_TableFuncScan:
			plan = (Plan *) create_tablefuncscan_plan(root,
													  best_path,
													  tlist,
													  scan_clauses);
			break;

		case T_ValuesScan:
			plan = (Plan *) create_valuesscan_plan(root,
												   best_path,
												   tlist,
												   scan_clauses);
			break;

		case T_CteScan:
			plan = (Plan *) create_ctescan_plan(root,
												best_path,
												tlist,
												scan_clauses);
			break;

		case T_NamedTuplestoreScan:
			plan = (Plan *) create_namedtuplestorescan_plan(root,
															best_path,
															tlist,
															scan_clauses);
			break;

		case T_Result:
			plan = (Plan *) create_resultscan_plan(root,
												   best_path,
												   tlist,
												   scan_clauses);
			break;

		case T_WorkTableScan:
			plan = (Plan *) create_worktablescan_plan(root,
													  best_path,
													  tlist,
													  scan_clauses);
			break;

		case T_ForeignScan:
			plan = (Plan *) create_foreignscan_plan(root,
													(ForeignPath *) best_path,
													tlist,
													scan_clauses);
			break;

		case T_CustomScan:
			plan = (Plan *) create_customscan_plan(root,
												   (CustomPath *) best_path,
												   tlist,
												   scan_clauses);
			break;

		default:
			elog(ERROR, "unrecognized node type: %d",
				 (int) best_path->pathtype);
			plan = NULL;		/* 避免编译器告警 */
			break;
	}

	/*
	 * 如果此节点上附加了任何伪常量子句，则插入一个门控 Result 节点，将这些
	 * 伪常量作为一次性 qual 进行求值。
	 */
	if (gating_clauses)
		plan = create_gating_plan(root, best_path, plan, gating_clauses);

	return plan;
}

/*
 * 为 Path 的输出构建目标列表（即 TargetEntry 列表）。
 *
 * 这几乎就是 make_tlist_from_pathtarget()，但还需要处理 nestloop 参数的
 * 替换。
 */
static List *
build_path_tlist(PlannerInfo *root, Path *path)
{
	List	   *tlist = NIL;
	Index	   *sortgrouprefs = path->pathtarget->sortgrouprefs;
	int			resno = 1;
	ListCell   *v;

	foreach(v, path->pathtarget->exprs)
	{
		Node	   *node = (Node *) lfirst(v);
		TargetEntry *tle;

		/*
		 * 如果这是参数化路径，tlist 中可能存在需要替换为 Param 的横向引用。
		 * 无需重建 TargetEntry 节点，因此分别对每个列表项应用该替换。
		 */
		if (path->param_info)
			node = replace_nestloop_params(root, node);

		tle = makeTargetEntry((Expr *) node,
							  resno,
							  NULL,
							  false);
		if (sortgrouprefs)
			tle->ressortgroupref = sortgrouprefs[resno - 1];

		tlist = lappend(tlist, tle);
		resno++;
	}
	return tlist;
}

/*
 * use_physical_tlist
 * 		决定是否使用与关系结构匹配的 tlist，而不是仅包含实际
 * 		引用的 Var。
 */
static bool
use_physical_tlist(PlannerInfo *root, Path *path, int flags)
{
	RelOptInfo *rel = path->parent;
	int			i;
	ListCell   *lc;

	/*
	 * 如果要求精确 tlist 或窄 tlist，则放弃此优化。
	 */
	if (flags & (CP_EXACT_TLIST | CP_SMALL_TLIST))
		return false;

	/*
	 * 可以对真实关系扫描、子查询扫描、函数扫描、tablefunc 扫描、值扫描和
	 * CTE 扫描执行此操作（但不能用于连接等）。
	 */
	if (rel->rtekind != RTE_RELATION &&
		rel->rtekind != RTE_SUBQUERY &&
		rel->rtekind != RTE_FUNCTION &&
		rel->rtekind != RTE_TABLEFUNC &&
		rel->rtekind != RTE_VALUES &&
		rel->rtekind != RTE_CTE)
		return false;

	/*
	 * 继承情况下也不能这样做（主要因为 Append 不执行投影；现在
	 * create_append_plan 会要求其子节点返回精确 tlist，因此此检查可能不再必要）。
	 */
	if (rel->reloptkind != RELOPT_BASEREL)
		return false;

	/*
	 * 此外，不要对 CustomPath 执行此操作；从简单物理元组提取列的前提对它们
	 * 不太可能成立。（当确实合理时，自定义路径创建者可以按这种方式设置路径的
	 * pathtarget。）
	 */
	if (IsA(path, CustomPath))
		return false;

	/*
	 * 如果位图扫描的 tlist 为空，则保持原样。这可能允许执行器跳过堆页获取，
	 * 而且无论如何，改用物理 tlist 的收益都微乎其微。
	 */
	if (IsA(path, BitmapHeapPath) &&
		path->pathtarget->exprs == NIL)
		return false;

	/*
	 * 如果请求了任何系统列或整行 Var，则无法执行此操作。（我想这也许可以修复，
	 * 但需要在 setrefs.c 中做一些脆弱的假设。）
	 */
	for (i = rel->min_attr; i <= 0; i++)
	{
		if (!bms_is_empty(rel->attr_needed[i - rel->min_attr]))
			return false;
	}

	/*
	 * 如果要求关系输出任何占位符表达式，也无法执行此操作。
	 */
	foreach(lc, root->placeholder_list)
	{
		PlaceHolderInfo *phinfo = (PlaceHolderInfo *) lfirst(lc);

		if (bms_nonempty_difference(phinfo->ph_needed, rel->relids) &&
			bms_is_subset(phinfo->ph_eval_at, rel->relids))
			return false;
	}

	/*
	 * 对于仅索引扫描，"物理 tlist" 就是索引的 indextlist。只有当索引的所有列
	 * 都是可返回列时，才能在不做投影的情况下返回它。
	 */
	if (path->pathtype == T_IndexOnlyScan)
	{
		IndexOptInfo *indexinfo = ((IndexPath *) path)->indexinfo;

		for (i = 0; i < indexinfo->ncolumns; i++)
		{
			if (!indexinfo->canreturn[i])
				return false;
		}
	}

	/*
	 * 此外，如果指定了 CP_LABEL_TLIST 且要求路径输出任何不是简单 Var 的
	 * 排序/分组列，也无法执行此操作。（如果它们是简单 Var，它们应出现在
	 * 物理 tlist 中，apply_pathtarget_labeling_to_tlist 会负责重新为它们
	 * 打上标签。）还必须检查不存在两个排序/分组列是同一个 Var 的情况，否则
	 * 物理 tlist 的该元素就需要冲突的 ressortgroupref 标签。
	 */
	if ((flags & CP_LABEL_TLIST) && path->pathtarget->sortgrouprefs)
	{
		Bitmapset  *sortgroupatts = NULL;

		i = 0;
		foreach(lc, path->pathtarget->exprs)
		{
			Expr	   *expr = (Expr *) lfirst(lc);

			if (path->pathtarget->sortgrouprefs[i])
			{
				if (expr && IsA(expr, Var))
				{
					int			attno = ((Var *) expr)->varattno;

					attno -= FirstLowInvalidHeapAttributeNumber;
					if (bms_is_member(attno, sortgroupatts))
						return false;
					sortgroupatts = bms_add_member(sortgroupatts, attno);
				}
				else
					return false;
			}
			i++;
		}
	}

	return true;
}

/*
 * get_gating_quals
 * 	  查看节点的 qual 列表中是否存在伪常量 qual
 *
 * 如果节点的 qual 列表包含任何伪常量 qual，则仅返回这些 qual。
 */
static List *
get_gating_quals(PlannerInfo *root, List *quals)
{
	/* 如果已知没有伪常量，则无需查找 */
	if (!root->hasPseudoConstantQuals)
		return NIL;

	/* 在仍处于 RestrictInfo 形式时按理想执行顺序排序 */
	quals = order_qual_clauses(root, quals);

	/* 从 RestrictInfo 列表中提取所有伪常量 qual */
	return extract_actual_clauses(quals, true);
}

/*
 * create_gating_plan
 * 	  处理伪常量 qual 子句
 *
 * 在已构建的计划顶部添加一个门控 Result 节点。
 */
static Plan *
create_gating_plan(PlannerInfo *root, Path *path, Plan *plan,
				   List *gating_quals)
{
	Result	   *gplan;

	Assert(gating_quals);

	/*
	 * 既然无论如何都需要 Result 节点，就始终返回路径所请求的 tlist；即使
	 * 父节点未要求 CP_EXACT_TLIST，这也绝不会是错误的选择。
	 */
	gplan = make_gating_result(build_path_tlist(root, path),
							   (Node *) gating_quals, plan);

	/*
	 * 查看是否可以将堆叠的 Result 节点缩减为单个节点。这仅在嵌套的 Result
	 * 没有子计划且没有门控 qual 时才可行。如果确实移除了嵌套的 Result，
	 * 我们会保留用于 EXPLAIN 的 relids 和 result_type。
	 */
	if (IsA(plan, Result))
	{
		Result	   *rplan = (Result *) plan;

		if (rplan->plan.lefttree == NULL &&
			rplan->resconstantqual == NULL)
		{
			gplan->plan.lefttree = NULL;
			gplan->relids = rplan->relids;
			gplan->result_type = rplan->result_type;
		}
	}

	/*
	 * 注意，在进行门控时我们不修改代价或大小估算。qual 求值的代价已经包含在
	 * 子计划的代价中。保持大小不变相当于假设门控 qual 会成功，这对规划上层
	 * 查询而言是保守的估算。我们当然不想假设输出大小为零（除非门控 qual
	 * 实际上是常量 FALSE，那种情况在 clausesel.c 中处理）。在两种情况之间
	 * 插值是愚蠢的，因为这无法反映运行时的实际情况，而且在大多数情况下，
	 * 我们对门控 qual 为真的概率几乎一无所知。
	 */
	copy_plan_costsize(&gplan->plan, plan);

	/* 门控 qual 可能不是并行安全的，因此最好使用 Path 的安全标志 */
	gplan->plan.parallel_safe = path->parallel_safe;

	return &gplan->plan;
}

/*
 * create_join_plan
 * 	  为 'best_path' 创建连接计划，并（递归地）为其内侧和外侧路径创建计划。
 */
static Plan *
create_join_plan(PlannerInfo *root, JoinPath *best_path)
{
	Plan	   *plan;
	List	   *gating_clauses;

	switch (best_path->path.pathtype)
	{
		case T_MergeJoin:
			plan = (Plan *) create_mergejoin_plan(root,
												  (MergePath *) best_path);
			break;
		case T_HashJoin:
			plan = (Plan *) create_hashjoin_plan(root,
												 (HashPath *) best_path);
			break;
		case T_NestLoop:
			plan = (Plan *) create_nestloop_plan(root,
												 (NestPath *) best_path);
			break;
		default:
			elog(ERROR, "unrecognized node type: %d",
				 (int) best_path->path.pathtype);
			plan = NULL;		/* 避免编译器告警 */
			break;
	}

	/*
	 * 如果此节点上附加了任何伪常量子句，则插入一个门控 Result 节点，将这些
	 * 伪常量作为一次性 qual 进行求值。
	 */
	gating_clauses = get_gating_quals(root, best_path->joinrestrictinfo);
	if (gating_clauses)
		plan = create_gating_plan(root, (Path *) best_path, plan,
								  gating_clauses);

#ifdef NOT_USED

	/*
	 * * 代价高昂的函数上拉可能已将局部谓词 * 拉入此路径节点。请将它们放入
	 * 计划节点的 qpqual 中。 * JMH, 6/15/92
	 */
	if (get_loc_restrictinfo(best_path) != NIL)
		set_qpqual((Plan) plan,
				   list_concat(get_qpqual((Plan) plan),
							   get_actual_clauses(get_loc_restrictinfo(best_path))));
#endif

	return plan;
}

/*
 * mark_async_capable_plan
 * 		检查由 Path 节点创建的 Plan 节点是否支持异步执行，如果支持，
 * 		则将 Plan 节点标记为支持异步并返回 true，否则返回 false。
 */
static bool
mark_async_capable_plan(Plan *plan, Path *path)
{
	switch (nodeTag(path))
	{
		case T_SubqueryScanPath:
			{
				SubqueryScan *scan_plan = (SubqueryScan *) plan;

				/*
				 * 如果生成的计划节点包含门控 Result 节点，则无法异步执行它。
				 */
				if (IsA(plan, Result))
					return false;

				/*
				 * 如果位于支持异步的计划节点之上的 SubqueryScan 节点可删除，则将其视为
				 * 支持异步。
				 */
				if (trivial_subqueryscan(scan_plan) &&
					mark_async_capable_plan(scan_plan->subplan,
											((SubqueryScanPath *) path)->subpath))
					break;
				return false;
			}
		case T_ForeignPath:
			{
				FdwRoutine *fdwroutine = path->parent->fdwroutine;

				/*
				 * 如果生成的计划节点包含门控 Result 节点，则无法异步执行它。
				 */
				if (IsA(plan, Result))
					return false;

				Assert(fdwroutine != NULL);
				if (fdwroutine->IsForeignPathAsyncCapable != NULL &&
					fdwroutine->IsForeignPathAsyncCapable((ForeignPath *) path))
					break;
				return false;
			}
		case T_ProjectionPath:

			/*
			 * 如果生成的计划节点包含用于投影的 Result 节点，则无法异步执行它。
			 */
			if (IsA(plan, Result))
				return false;

			/*
			 * create_projection_plan() 可能已上拉子计划，因此使用子路径检查该能力。
			 */
			if (mark_async_capable_plan(plan,
										((ProjectionPath *) path)->subpath))
				return true;
			return false;
		default:
			return false;
	}

	plan->async_capable = true;

	return true;
}

/*
 * create_append_plan
 * 	  为 'best_path' 创建 Append 计划，并（递归地）为其子路径创建计划。
 *
 * 	  返回一个 Plan 节点。
 */
static Plan *
create_append_plan(PlannerInfo *root, AppendPath *best_path, int flags)
{
	Append	   *plan;
	List	   *tlist = build_path_tlist(root, &best_path->path);
	int			orig_tlist_length = list_length(tlist);
	bool		tlist_was_changed = false;
	List	   *pathkeys = best_path->path.pathkeys;
	List	   *subplans = NIL;
	ListCell   *subpaths;
	int			nasyncplans = 0;
	RelOptInfo *rel = best_path->path.parent;
	int			nodenumsortkeys = 0;
	AttrNumber *nodeSortColIdx = NULL;
	Oid		   *nodeSortOperators = NULL;
	Oid		   *nodeCollations = NULL;
	bool	   *nodeNullsFirst = NULL;
	bool		consider_async = false;

	/*
	 * 如果每个子节点都经约束排除证明为空，则 subpaths 列表可能为空。在那种
	 * 情况下，生成一个不返回任何行的哑计划。
	 *
	 * 注意，在某些根本没有追加构造、但已知关系为空的情况下，也会生成没有成员
	 * 的 AppendPath（见 set_dummy_rel_pathlist 和 mark_dummy_rel）。
	 */
	if (best_path->subpaths == NIL)
	{
		/* 生成一个带有常量 FALSE 门控 qual 的 Result 计划 */
		Plan	   *plan;

		plan = (Plan *) make_one_row_result(tlist,
											(Node *) list_make1(makeBoolConst(false,
																			  false)),
											best_path->path.parent);

		copy_generic_path_info(plan, (Path *) best_path);

		return plan;
	}

	/*
	 * 否则构建 Append 计划。注意，如果只有一个子节点，Append 就相当无用；
	 * 但我们会等到 setrefs.c 再移除它。在这里移除行不通，因为子扫描计划的
	 * varno 与要求它输出的父关系 Var 不匹配。
	 *
	 * 我们没有将 Append 节点的实际创建拆分到单独的 make_xxx 函数中。这是因为
	 * 我们希望先对其运行 prepare_sort_from_pathkeys，再对各个子计划运行，
	 * 以便交叉检查排序信息。
	 */
	plan = makeNode(Append);
	plan->plan.targetlist = tlist;
	plan->plan.qual = NIL;
	plan->plan.lefttree = NULL;
	plan->plan.righttree = NULL;
	plan->apprelids = rel->relids;
	plan->child_append_relid_sets = best_path->child_append_relid_sets;

	if (pathkeys != NIL)
	{
		/*
		 * 计算排序列信息，并根据需要调整 Append 的 tlist。因为传入了
		 * adjust_tlist_in_place = true，可以忽略函数返回值；它必定是同一个
		 * 计划节点。不过，随后需要检测是否添加了任何 tlist 项。
		 */
		(void) prepare_sort_from_pathkeys((Plan *) plan, pathkeys,
										  best_path->path.parent->relids,
										  NULL,
										  true,
										  &nodenumsortkeys,
										  &nodeSortColIdx,
										  &nodeSortOperators,
										  &nodeCollations,
										  &nodeNullsFirst);
		tlist_was_changed = (orig_tlist_length != list_length(plan->plan.targetlist));
	}

	/* 如果合适，则考虑异步追加 */
	consider_async = (enable_async_append && pathkeys == NIL &&
					  !best_path->path.parallel_safe &&
					  list_length(best_path->subpaths) > 1);

	/* 为每个子节点构建计划 */
	foreach(subpaths, best_path->subpaths)
	{
		Path	   *subpath = (Path *) lfirst(subpaths);
		Plan	   *subplan;

		/* 必须要求所有子节点返回相同的 tlist */
		subplan = create_plan_recurse(root, subpath, CP_EXACT_TLIST);

		/*
		 * 对于有序 Append，如果子计划的有序性不足，则必须插入 Sort 节点。
		 */
		if (pathkeys != NIL)
		{
			int			numsortkeys;
			AttrNumber *sortColIdx;
			Oid		   *sortOperators;
			Oid		   *collations;
			bool	   *nullsFirst;
			int			presorted_keys;

			/*
			 * 计算排序列信息，并根据需要调整子计划的 tlist。即使对于不需要显式排序
			 * 的子计划，也必须应用 prepare_sort_from_pathkeys，以确保它们返回
			 * Append 所期望的相同排序键列。
			 */
			subplan = prepare_sort_from_pathkeys(subplan, pathkeys,
												 subpath->parent->relids,
												 nodeSortColIdx,
												 false,
												 &numsortkeys,
												 &sortColIdx,
												 &sortOperators,
												 &collations,
												 &nullsFirst);

			/*
			 * 检查是否获得了相同的排序键信息。我们仅对 sortops 匹配进行 Assert，
			 * 因为它们只依赖于 pathkeys；但显式检查排序列号似乎是个好主意，以确保
			 * tlist 相互匹配。
			 */
			Assert(numsortkeys == nodenumsortkeys);
			if (memcmp(sortColIdx, nodeSortColIdx,
					   numsortkeys * sizeof(AttrNumber)) != 0)
				elog(ERROR, "Append child's targetlist doesn't match Append");
			Assert(memcmp(sortOperators, nodeSortOperators,
						  numsortkeys * sizeof(Oid)) == 0);
			Assert(memcmp(collations, nodeCollations,
						  numsortkeys * sizeof(Oid)) == 0);
			Assert(memcmp(nullsFirst, nodeNullsFirst,
						  numsortkeys * sizeof(bool)) == 0);

			/* 现在，如果子计划的有序性不足，则插入 Sort 节点 */
			if (!pathkeys_count_contained_in(pathkeys, subpath->pathkeys,
											 &presorted_keys))
			{
				Plan	   *sort_plan;

				/*
				 * 如果启用了增量排序且存在预排序键，则选择使用增量排序；否则使用完整排序。
				 */
				if (enable_incremental_sort && presorted_keys > 0)
				{
					sort_plan = (Plan *)
						make_incrementalsort(subplan, numsortkeys, presorted_keys,
											 sortColIdx, sortOperators,
											 collations, nullsFirst);

					label_incrementalsort_with_costsize(root,
														(IncrementalSort *) sort_plan,
														pathkeys,
														best_path->limit_tuples);
				}
				else
				{
					sort_plan = (Plan *) make_sort(subplan, numsortkeys,
												   sortColIdx, sortOperators,
												   collations, nullsFirst);

					label_sort_with_costsize(root, (Sort *) sort_plan,
											 best_path->limit_tuples);
				}

				subplan = sort_plan;
			}
		}

		/* 如果需要，检查子计划是否可以异步执行 */
		if (consider_async && mark_async_capable_plan(subplan, subpath))
		{
			Assert(subplan->async_capable);
			++nasyncplans;
		}

		subplans = lappend(subplans, subplan);
	}

	/* 如果找到可用于运行时剪枝的 qual，则在下方设置 */
	plan->part_prune_index = -1;

	/*
	 * 如果存在任何 qual，它们可能有助于在执行期间执行进一步的分区剪枝。
	 * 收集执行器执行分区剪枝所需的信息。
	 */
	if (enable_partition_pruning)
	{
		List	   *prunequal;

		prunequal = extract_actual_clauses(rel->baserestrictinfo, false);

		if (best_path->path.param_info)
		{
			List	   *prmquals = best_path->path.param_info->ppi_clauses;

			prmquals = extract_actual_clauses(prmquals, false);
			prmquals = (List *) replace_nestloop_params(root,
														(Node *) prmquals);

			prunequal = list_concat(prunequal, prmquals);
		}

		if (prunequal != NIL)
			plan->part_prune_index = make_partition_pruneinfo(root, rel,
															  best_path->subpaths,
															  prunequal);
	}

	plan->appendplans = subplans;
	plan->nasyncplans = nasyncplans;
	plan->first_partial_plan = best_path->first_partial_path;

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	/*
	 * 如果 prepare_sort_from_pathkeys 添加了排序列，但调用方要求生成精确
	 * tlist 或窄 tlist，则应再次移除这些排序列。为此必须注入一个投影节点。
	 */
	if (tlist_was_changed && (flags & (CP_EXACT_TLIST | CP_SMALL_TLIST)))
	{
		tlist = list_copy_head(plan->plan.targetlist, orig_tlist_length);
		return inject_projection_plan((Plan *) plan, tlist,
									  plan->plan.parallel_safe);
	}
	else
		return (Plan *) plan;
}

/*
 * create_merge_append_plan
 * 	  为 'best_path' 创建 MergeAppend 计划，并（递归地）为其子路径创建计划。
 *
 * 	  返回一个 Plan 节点。
 */
static Plan *
create_merge_append_plan(PlannerInfo *root, MergeAppendPath *best_path,
						 int flags)
{
	MergeAppend *node = makeNode(MergeAppend);
	Plan	   *plan = &node->plan;
	List	   *tlist = build_path_tlist(root, &best_path->path);
	int			orig_tlist_length = list_length(tlist);
	bool		tlist_was_changed;
	List	   *pathkeys = best_path->path.pathkeys;
	List	   *subplans = NIL;
	ListCell   *subpaths;
	RelOptInfo *rel = best_path->path.parent;

	/*
	 * 我们没有将 MergeAppend 节点的实际创建拆分到单独的 make_xxx 函数中。
	 * 这是因为我们希望先对其运行 prepare_sort_from_pathkeys，再对各个子计划
	 * 运行，以便交叉检查排序信息。
	 */
	copy_generic_path_info(plan, (Path *) best_path);
	plan->targetlist = tlist;
	plan->qual = NIL;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->apprelids = rel->relids;
	node->child_append_relid_sets = best_path->child_append_relid_sets;

	/*
	 * 计算排序列信息，并根据需要调整 MergeAppend 的 tlist。因为传入了
	 * adjust_tlist_in_place = true，可以忽略函数返回值；它必定是同一个
	 * 计划节点。不过，随后需要检测是否添加了任何 tlist 项。
	 */
	(void) prepare_sort_from_pathkeys(plan, pathkeys,
									  best_path->path.parent->relids,
									  NULL,
									  true,
									  &node->numCols,
									  &node->sortColIdx,
									  &node->sortOperators,
									  &node->collations,
									  &node->nullsFirst);
	tlist_was_changed = (orig_tlist_length != list_length(plan->targetlist));

	/*
	 * 现在准备子计划。即使对于不需要显式排序的子计划，也必须应用
	 * prepare_sort_from_pathkeys，以确保它们返回 MergeAppend 所期望的相同
	 * 排序键列。
	 */
	foreach(subpaths, best_path->subpaths)
	{
		Path	   *subpath = (Path *) lfirst(subpaths);
		Plan	   *subplan;
		int			numsortkeys;
		AttrNumber *sortColIdx;
		Oid		   *sortOperators;
		Oid		   *collations;
		bool	   *nullsFirst;
		int			presorted_keys;

		/* 构建子计划 */
		/* 必须要求所有子节点返回相同的 tlist */
		subplan = create_plan_recurse(root, subpath, CP_EXACT_TLIST);

		/* 计算排序列信息，并根据需要调整子计划的 tlist */
		subplan = prepare_sort_from_pathkeys(subplan, pathkeys,
											 subpath->parent->relids,
											 node->sortColIdx,
											 false,
											 &numsortkeys,
											 &sortColIdx,
											 &sortOperators,
											 &collations,
											 &nullsFirst);

		/*
		 * 检查是否获得了相同的排序键信息。我们仅对 sortops 匹配进行 Assert，
		 * 因为它们只依赖于 pathkeys；但显式检查排序列号似乎是个好主意，以确保
		 * tlist 确实相互匹配。
		 */
		Assert(numsortkeys == node->numCols);
		if (memcmp(sortColIdx, node->sortColIdx,
				   numsortkeys * sizeof(AttrNumber)) != 0)
			elog(ERROR, "MergeAppend child's targetlist doesn't match MergeAppend");
		Assert(memcmp(sortOperators, node->sortOperators,
					  numsortkeys * sizeof(Oid)) == 0);
		Assert(memcmp(collations, node->collations,
					  numsortkeys * sizeof(Oid)) == 0);
		Assert(memcmp(nullsFirst, node->nullsFirst,
					  numsortkeys * sizeof(bool)) == 0);

		/* 现在，如果子计划的有序性不足，则插入 Sort 节点 */
		if (!pathkeys_count_contained_in(pathkeys, subpath->pathkeys,
										 &presorted_keys))
		{
			Plan	   *sort_plan;

			/*
			 * 如果启用了增量排序且存在预排序键，则选择使用增量排序；否则使用完整排序。
			 */
			if (enable_incremental_sort && presorted_keys > 0)
			{
				sort_plan = (Plan *)
					make_incrementalsort(subplan, numsortkeys, presorted_keys,
										 sortColIdx, sortOperators,
										 collations, nullsFirst);

				label_incrementalsort_with_costsize(root,
													(IncrementalSort *) sort_plan,
													pathkeys,
													best_path->limit_tuples);
			}
			else
			{
				sort_plan = (Plan *) make_sort(subplan, numsortkeys,
											   sortColIdx, sortOperators,
											   collations, nullsFirst);

				label_sort_with_costsize(root, (Sort *) sort_plan,
										 best_path->limit_tuples);
			}

			subplan = sort_plan;
		}

		subplans = lappend(subplans, subplan);
	}

	/* 如果找到可用于运行时剪枝的 qual，则在下方设置 */
	node->part_prune_index = -1;

	/*
	 * 如果存在任何 qual，它们可能有助于在执行期间执行进一步的分区剪枝。
	 * 收集执行器执行分区剪枝所需的信息。
	 */
	if (enable_partition_pruning)
	{
		List	   *prunequal;

		prunequal = extract_actual_clauses(rel->baserestrictinfo, false);

		/* 当前不生成任何参数化 MergeAppend 路径 */
		Assert(best_path->path.param_info == NULL);

		if (prunequal != NIL)
			node->part_prune_index = make_partition_pruneinfo(root, rel,
															  best_path->subpaths,
															  prunequal);
	}

	node->mergeplans = subplans;

	/*
	 * 如果 prepare_sort_from_pathkeys 添加了排序列，但调用方要求生成精确
	 * tlist 或窄 tlist，则应再次移除这些排序列。为此必须注入一个投影节点。
	 */
	if (tlist_was_changed && (flags & (CP_EXACT_TLIST | CP_SMALL_TLIST)))
	{
		tlist = list_copy_head(plan->targetlist, orig_tlist_length);
		return inject_projection_plan(plan, tlist, plan->parallel_safe);
	}
	else
		return plan;
}

/*
 * create_group_result_plan
 * 	  为 'best_path' 创建 Result 计划。
 * 	  仅用于退化的分组情况。
 *
 * 	  返回一个 Plan 节点。
 */
static Result *
create_group_result_plan(PlannerInfo *root, GroupResultPath *best_path)
{
	Result	   *plan;
	List	   *tlist;
	List	   *quals;

	tlist = build_path_tlist(root, &best_path->path);

	/* best_path->quals 只是裸子句 */
	quals = order_qual_clauses(root, best_path->quals);

	plan = make_one_row_result(tlist, (Node *) quals, best_path->path.parent);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_project_set_plan
 * 	  为 'best_path' 创建 ProjectSet 计划。
 *
 * 	  返回一个 Plan 节点。
 */
static ProjectSet *
create_project_set_plan(PlannerInfo *root, ProjectSetPath *best_path)
{
	ProjectSet *plan;
	Plan	   *subplan;
	List	   *tlist;

	/* 既然打算执行投影，就无需限制子节点的 tlist */
	subplan = create_plan_recurse(root, best_path->subpath, 0);

	tlist = build_path_tlist(root, &best_path->path);

	plan = make_project_set(tlist, subplan);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_material_plan
 * 	  为 'best_path' 创建 Material 计划，并（递归地）为其子路径创建计划。
 *
 * 	  返回一个 Plan 节点。
 */
static Material *
create_material_plan(PlannerInfo *root, MaterialPath *best_path, int flags)
{
	Material   *plan;
	Plan	   *subplan;

	/*
	 * 不希望物化元组中存在多余列，因此请求更小的 tlist。否则，由于 Material
	 * 不执行投影，tlist 要求会向下透传。
	 */
	subplan = create_plan_recurse(root, best_path->subpath,
								  flags | CP_SMALL_TLIST);

	plan = make_material(subplan);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_memoize_plan
 * 	  为 'best_path' 创建 Memoize 计划，并（递归地）为其子路径创建计划。
 *
 * 	  返回一个 Plan 节点。
 */
static Memoize *
create_memoize_plan(PlannerInfo *root, MemoizePath *best_path, int flags)
{
	Memoize    *plan;
	Bitmapset  *keyparamids;
	Plan	   *subplan;
	Oid		   *operators;
	Oid		   *collations;
	List	   *param_exprs = NIL;
	ListCell   *lc;
	ListCell   *lc2;
	int			nkeys;
	int			i;

	subplan = create_plan_recurse(root, best_path->subpath,
								  flags | CP_SMALL_TLIST);

	param_exprs = (List *) replace_nestloop_params(root, (Node *)
												   best_path->param_exprs);

	nkeys = list_length(param_exprs);
	Assert(nkeys > 0);
	operators = palloc(nkeys * sizeof(Oid));
	collations = palloc(nkeys * sizeof(Oid));

	i = 0;
	forboth(lc, param_exprs, lc2, best_path->hash_operators)
	{
		Expr	   *param_expr = (Expr *) lfirst(lc);
		Oid			opno = lfirst_oid(lc2);

		operators[i] = opno;
		collations[i] = exprCollation((Node *) param_expr);
		i++;
	}

	keyparamids = pull_paramids((Expr *) param_exprs);

	plan = make_memoize(subplan, operators, collations, param_exprs,
						best_path->singlerow, best_path->binary_mode,
						best_path->est_entries, keyparamids, best_path->est_calls,
						best_path->est_unique_keys, best_path->est_hit_ratio);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_gather_plan
 *
 * 	  为 'best_path' 创建 Gather 计划，并（递归地）为其子路径创建计划。
 */
static Gather *
create_gather_plan(PlannerInfo *root, GatherPath *best_path)
{
	Gather	   *gather_plan;
	Plan	   *subplan;
	List	   *tlist;

	/*
	 * 将投影下推到子节点。这样投影工作可以并行化，且结果中不可能包含系统列
	 * （系统列无法通过元组队列传输，因为队列使用 MinimalTuple 表示）。
	 */
	subplan = create_plan_recurse(root, best_path->subpath, CP_EXACT_TLIST);

	tlist = build_path_tlist(root, &best_path->path);

	gather_plan = make_gather(tlist,
							  NIL,
							  best_path->num_workers,
							  assign_special_exec_param(root),
							  best_path->single_copy,
							  subplan);

	copy_generic_path_info(&gather_plan->plan, &best_path->path);

	/* 对并行计划使用并行模式。 */
	root->glob->parallelModeNeeded = true;

	return gather_plan;
}

/*
 * create_gather_merge_plan
 *
 * 	  为 'best_path' 创建 GatherMerge 计划，并（递归地）为其子路径创建计划。
 */
static GatherMerge *
create_gather_merge_plan(PlannerInfo *root, GatherMergePath *best_path)
{
	GatherMerge *gm_plan;
	Plan	   *subplan;
	List	   *pathkeys = best_path->path.pathkeys;
	List	   *tlist = build_path_tlist(root, &best_path->path);

	/* 与 Gather 一样，在工作进程中投影掉多余列。 */
	subplan = create_plan_recurse(root, best_path->subpath, CP_EXACT_TLIST);

	/* 创建一个 GatherMerge 计划外壳。 */
	gm_plan = makeNode(GatherMerge);
	gm_plan->plan.targetlist = tlist;
	gm_plan->num_workers = best_path->num_workers;
	copy_generic_path_info(&gm_plan->plan, &best_path->path);

	/* 分配重新扫描 Param。 */
	gm_plan->rescan_param = assign_special_exec_param(root);

	/* 没有 pathkeys 时 GatherMerge 毫无意义；请改用 Gather。 */
	Assert(pathkeys != NIL);

	/* 计算排序列信息，并根据需要调整子计划的 tlist */
	subplan = prepare_sort_from_pathkeys(subplan, pathkeys,
										 best_path->subpath->parent->relids,
										 gm_plan->sortColIdx,
										 false,
										 &gm_plan->numCols,
										 &gm_plan->sortColIdx,
										 &gm_plan->sortOperators,
										 &gm_plan->collations,
										 &gm_plan->nullsFirst);

	/*
	 * 所有归并汇总路径都应当已经保证了必要的排序顺序。见 create_gather_merge_path。
	 */
	Assert(pathkeys_contained_in(pathkeys, best_path->subpath->pathkeys));

	/* 现在将子计划插入 GatherMerge 下方。 */
	gm_plan->plan.lefttree = subplan;

	/* 对并行计划使用并行模式。 */
	root->glob->parallelModeNeeded = true;

	return gm_plan;
}

/*
 * create_projection_plan
 *
 * 	  创建一棵计划树以执行投影步骤，并（递归地）为其子路径创建计划。
 * 	  投影可能需要一个 Result 节点，但有时可以直接由子计划完成该工作。
 */
static Plan *
create_projection_plan(PlannerInfo *root, ProjectionPath *best_path, int flags)
{
	Plan	   *plan;
	Plan	   *subplan;
	List	   *tlist;
	bool		needs_result_node = false;

	/*
	 * 将子路径转换为 Plan，并判断是否需要 Result 节点。
	 *
	 * 在大多数不需要投影的情况下，create_projection_path 会设置 dummypp，但
	 * 并非总是如此。首先，某些 createplan.c 例程会更改其节点的 tlist（例如
	 * create_merge_append_plan 可能会向 MergeAppend 添加 resjunk 排序列）。
	 * 其次，create_projection_path 无法知道投影路径之上会放置什么路径节点，
	 * 因此无法预测它是否会要求精确 tlist。由于这两个原因，必须在此处重新检查。
	 */
	if (use_physical_tlist(root, &best_path->path, flags))
	{
		/*
		 * 调用方并不真正关心我们返回什么 tlist，因此实际上不需要投影。不过，如果
		 * 调用方关心 sortgroupref 标签，仍可能需要确保这些标签正确。
		 */
		subplan = create_plan_recurse(root, best_path->subpath, 0);
		tlist = subplan->targetlist;
		if (flags & CP_LABEL_TLIST)
			apply_pathtarget_labeling_to_tlist(tlist,
											   best_path->path.pathtarget);
	}
	else if (is_projection_capable_path(best_path->subpath))
	{
		/*
		 * 调用方要求返回精确 tlist，但无需单独的 Result 节点，因为子路径支持投影。
		 * 告知 create_plan_recurse 我们将忽略它生成的 tlist。
		 */
		subplan = create_plan_recurse(root, best_path->subpath,
									  CP_IGNORE_TLIST);
		Assert(is_projection_capable_plan(subplan));
		tlist = build_path_tlist(root, &best_path->path);
	}
	else
	{
		/*
		 * 看来需要一个 Result 节点，除非凑巧所请求的 tlist 正好就是子节点想要
		 * 生成的那个。
		 */
		subplan = create_plan_recurse(root, best_path->subpath, 0);
		tlist = build_path_tlist(root, &best_path->path);
		needs_result_node = !tlist_same_exprs(tlist, subplan->targetlist);
	}

	/*
	 * 如果关于是否包含 Result 节点的决定与 create_projection_path 不同，
	 * 代价估算会略微不准；但仍应将计划标记为实际使用过的代价估算，而不是
	 * "修正后"的估算。（XXX 如果将更多排序列设置逻辑移至 Path 创建阶段，
	 * 可以清理这一点，但那会增加创建最终可能未使用的 Path 的开销。）
	 */
	if (!needs_result_node)
	{
		/* 不需要单独的 Result，直接将 tlist 赋给子计划 */
		plan = subplan;
		plan->targetlist = tlist;

		/* 使用实际采用的估算代价标记计划 */
		plan->startup_cost = best_path->path.startup_cost;
		plan->total_cost = best_path->path.total_cost;
		plan->plan_rows = best_path->path.rows;
		plan->plan_width = best_path->path.pathtarget->width;
		plan->parallel_safe = best_path->path.parallel_safe;
		/* ... 但不修改子计划的 parallel_aware 标志 */
	}
	else
	{
		plan = (Plan *) make_gating_result(tlist, NULL, subplan);

		copy_generic_path_info(plan, (Path *) best_path);
	}

	return plan;
}

/*
 * inject_projection_plan
 * 	  插入一个 Result 节点以执行投影步骤。
 *
 * 在少数地方，我们会临时决定需要一个投影步骤作为为某个 Path 节点生成的树
 * 的一部分，此时会使用此函数。我们应尝试消除这种做法，改为更规范的方式。
 *
 * 这种方式丑陋的原因之一是，必须由调用方告知正确的 parallel_safe 标记
 * （因为即使子计划是并行安全的，tlist 也可能是不安全的）。
 */
static Plan *
inject_projection_plan(Plan *subplan, List *tlist, bool parallel_safe)
{
	Plan	   *plan;

	plan = (Plan *) make_gating_result(tlist, NULL, subplan);

	/*
	 * 原则上，应为 Result 节点计入 tlist 求值代价加上每行 cpu_per_tuple。
	 * 但前者很可能已经计入，而后者在 Path 构建期间并未计算，因此形式上正确
	 * 反而可能让 EXPLAIN 输出显得更不一致。故直接复制子计划的代价。
	 */
	copy_plan_costsize(plan, subplan);
	plan->parallel_safe = parallel_safe;

	return plan;
}

/*
 * change_plan_targetlist
 * 	  inject_projection_plan 的对外可用包装函数。
 *
 * 此函数供 FDW 计划生成函数使用，它们可能需要调整某个子计划树计算出的
 * tlist。通常需要一个 Result 节点来计算新的 tlist，但某些情况可以优化。
 *
 * 在大多数情况下，tlist_parallel_safe 可以直接传入 FDW 自身 Path 节点的
 * parallel_safe 标志。
 */
Plan *
change_plan_targetlist(Plan *subplan, List *tlist, bool tlist_parallel_safe)
{
	/*
	 * 如果顶层计划节点无法执行投影，且其现有目标列表还不是所需内容，则需要
	 * 添加一个 Result 节点来协助完成投影。
	 */
	if (!is_projection_capable_plan(subplan) &&
		!tlist_same_exprs(tlist, subplan->targetlist))
		subplan = inject_projection_plan(subplan, tlist,
										 subplan->parallel_safe &&
										 tlist_parallel_safe);
	else
	{
		/* 否则可以直接替换计划节点的 tlist */
		subplan->targetlist = tlist;
		subplan->parallel_safe &= tlist_parallel_safe;
	}
	return subplan;
}

/*
 * create_sort_plan
 *
 * 	  为 'best_path' 创建 Sort 计划，并（递归地）为其子路径创建计划。
 */
static Sort *
create_sort_plan(PlannerInfo *root, SortPath *best_path, int flags)
{
	Sort	   *plan;
	Plan	   *subplan;

	/*
	 * 不希望排序元组中存在多余列，因此请求更小的 tlist。否则，由于 Sort
	 * 不执行投影，tlist 要求会向下透传。
	 */
	subplan = create_plan_recurse(root, best_path->subpath,
								  flags | CP_SMALL_TLIST);

	/*
	 * make_sort_from_pathkeys 会间接调用 find_ec_member_matching_expr，后者
	 * 会忽略不属于给定 relids 的任何子 EC 成员。因此，如果此排序路径基于子关系，
	 * 则必须传入其 relids。
	 */
	plan = make_sort_from_pathkeys(subplan, best_path->path.pathkeys,
								   IS_OTHER_REL(best_path->subpath->parent) ?
								   best_path->path.parent->relids : NULL);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_incrementalsort_plan
 *
 * 	  与 create_sort_plan 相同，但创建的是 IncrementalSort 计划。
 */
static IncrementalSort *
create_incrementalsort_plan(PlannerInfo *root, IncrementalSortPath *best_path,
							int flags)
{
	IncrementalSort *plan;
	Plan	   *subplan;

	/* 见上方 create_sort_plan() 中的注释 */
	subplan = create_plan_recurse(root, best_path->spath.subpath,
								  flags | CP_SMALL_TLIST);
	plan = make_incrementalsort_from_pathkeys(subplan,
											  best_path->spath.path.pathkeys,
											  IS_OTHER_REL(best_path->spath.subpath->parent) ?
											  best_path->spath.path.parent->relids : NULL,
											  best_path->nPresortedCols);

	copy_generic_path_info(&plan->sort.plan, (Path *) best_path);

	return plan;
}

/*
 * create_group_plan
 *
 * 	  为 'best_path' 创建 Group 计划，并（递归地）为其子路径创建计划。
 */
static Group *
create_group_plan(PlannerInfo *root, GroupPath *best_path)
{
	Group	   *plan;
	Plan	   *subplan;
	List	   *tlist;
	List	   *quals;

	/*
	 * Group 可以执行投影，因此无需对子节点 tlist 过于挑剔，但确实需要分组列可用
	 */
	subplan = create_plan_recurse(root, best_path->subpath, CP_LABEL_TLIST);

	tlist = build_path_tlist(root, &best_path->path);

	quals = order_qual_clauses(root, best_path->qual);

	plan = make_group(tlist,
					  quals,
					  list_length(best_path->groupClause),
					  extract_grouping_cols(best_path->groupClause,
											subplan->targetlist),
					  extract_grouping_ops(best_path->groupClause),
					  extract_grouping_collations(best_path->groupClause,
												  subplan->targetlist),
					  subplan);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_unique_plan
 *
 * 	  为 'best_path' 创建 Unique 计划，并（递归地）为其子路径创建计划。
 */
static Unique *
create_unique_plan(PlannerInfo *root, UniquePath *best_path, int flags)
{
	Unique	   *plan;
	Plan	   *subplan;

	/*
	 * Unique 不执行投影，因此 tlist 要求会向下透传；此外还需要分组列带有标签。
	 */
	subplan = create_plan_recurse(root, best_path->subpath,
								  flags | CP_LABEL_TLIST);

	/*
	 * make_unique_from_pathkeys 会调用 find_ec_member_matching_expr，后者会忽略
	 * 不属于给定 relids 的任何子 EC 成员。因此，如果此去重路径基于子关系，则
	 * 必须传入其 relids。
	 */
	plan = make_unique_from_pathkeys(subplan,
									 best_path->path.pathkeys,
									 best_path->numkeys,
									 IS_OTHER_REL(best_path->path.parent) ?
									 best_path->path.parent->relids : NULL);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_agg_plan
 *
 * 	  为 'best_path' 创建 Agg 计划，并（递归地）为其子路径创建计划。
 */
static Agg *
create_agg_plan(PlannerInfo *root, AggPath *best_path)
{
	Agg		   *plan;
	Plan	   *subplan;
	List	   *tlist;
	List	   *quals;

	/*
	 * Agg 可以执行投影，因此无需对子节点 tlist 过于挑剔，但确实需要分组列可用
	 */
	subplan = create_plan_recurse(root, best_path->subpath, CP_LABEL_TLIST);

	tlist = build_path_tlist(root, &best_path->path);

	quals = order_qual_clauses(root, best_path->qual);

	plan = make_agg(tlist, quals,
					best_path->aggstrategy,
					best_path->aggsplit,
					list_length(best_path->groupClause),
					extract_grouping_cols(best_path->groupClause,
										  subplan->targetlist),
					extract_grouping_ops(best_path->groupClause),
					extract_grouping_collations(best_path->groupClause,
												subplan->targetlist),
					NIL,
					NIL,
					best_path->numGroups,
					best_path->transitionSpace,
					subplan);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * 给定一组分组集的 groupclause，生成对应的 groupColIdx。
 *
 * root->grouping_map 将 tleSortGroupRef 映射到输入元组中的实际列位置。因此，
 * 我们从 groupclause 的条目中获取引用并在该映射中查找。
 */
static AttrNumber *
remap_groupColIdx(PlannerInfo *root, List *groupClause)
{
	AttrNumber *grouping_map = root->grouping_map;
	AttrNumber *new_grpColIdx;
	ListCell   *lc;
	int			i;

	Assert(grouping_map);

	new_grpColIdx = palloc0_array(AttrNumber, list_length(groupClause));

	i = 0;
	foreach(lc, groupClause)
	{
		SortGroupClause *clause = lfirst(lc);

		new_grpColIdx[i++] = grouping_map[clause->tleSortGroupRef];
	}

	return new_grpColIdx;
}

/*
 * create_groupingsets_plan
 * 	  为 'best_path' 创建计划，并（递归地）为其子路径创建计划。
 *
 * 	  输出的是一个 Agg 计划，其旁边挂有一些附属的 Agg 和 Sort 节点。顶层
 * 	  Agg 实现 GroupingSetsPath 中指定的最后一个分组集，而任何额外的分组集
 * 	  都会在顶层 Agg 的 "chain" 列表中各自生成一个辅助 Agg 和 Sort 节点。
 * 	  这些节点不直接参与计划执行，但它们是表示额外步骤所需数据的便捷方式。
 *
 * 	  返回一个 Plan 节点。
 */
static Plan *
create_groupingsets_plan(PlannerInfo *root, GroupingSetsPath *best_path)
{
	Agg		   *plan;
	Plan	   *subplan;
	List	   *rollups = best_path->rollups;
	AttrNumber *grouping_map;
	int			maxref;
	List	   *chain;
	ListCell   *lc;

	/* 没有分组集时不应进入此处 */
	Assert(root->parse->groupingSets);
	Assert(rollups != NIL);

	/*
	 * Agg 可以执行投影，因此无需对子节点 tlist 过于挑剔，但确实需要分组列可用
	 */
	subplan = create_plan_recurse(root, best_path->subpath, CP_LABEL_TLIST);

	/*
	 * 计算从 tleSortGroupRef 到子节点 tlist 中列索引的映射。首先，确定
	 * groupClause 中的最大 SortGroupRef，以确定数组大小。
	 */
	maxref = 0;
	foreach(lc, root->processed_groupClause)
	{
		SortGroupClause *gc = (SortGroupClause *) lfirst(lc);

		if (gc->tleSortGroupRef > maxref)
			maxref = gc->tleSortGroupRef;
	}

	grouping_map = (AttrNumber *) palloc0((maxref + 1) * sizeof(AttrNumber));

	/* 现在在子节点的 tlist 中查找列号 */
	foreach(lc, root->processed_groupClause)
	{
		SortGroupClause *gc = (SortGroupClause *) lfirst(lc);
		TargetEntry *tle = get_sortgroupclause_tle(gc, subplan->targetlist);

		grouping_map[gc->tleSortGroupRef] = tle->resno;
	}

	/*
	 * 在 setrefs.c 期间，将需要 grouping_map 来修正 GroupingFunc 节点中的 cols
	 * 列表。保存它以供 setrefs.c 使用。
	 */
	Assert(root->grouping_map == NULL);
	root->grouping_map = grouping_map;

	/*
	 * 生成描述除顶层操作之外的其他排序和分组操作的辅助节点。注意，我们不担心
	 * 在辅助节点中放入精确的代价估算；EXPLAIN 只会显示最顶层 Agg 节点的代价。
	 */
	chain = NIL;
	if (list_length(rollups) > 1)
	{
		bool		is_first_sort = ((RollupData *) linitial(rollups))->is_hashed;

		for_each_from(lc, rollups, 1)
		{
			RollupData *rollup = lfirst(lc);
			AttrNumber *new_grpColIdx;
			Plan	   *sort_plan = NULL;
			Plan	   *agg_plan;
			AggStrategy strat;

			new_grpColIdx = remap_groupColIdx(root, rollup->groupClause);

			if (!rollup->is_hashed && !is_first_sort)
			{
				sort_plan = (Plan *)
					make_sort_from_groupcols(rollup->groupClause,
											 new_grpColIdx,
											 subplan);
			}

			if (!rollup->is_hashed)
				is_first_sort = false;

			if (rollup->is_hashed)
				strat = AGG_HASHED;
			else if (linitial(rollup->gsets) == NIL)
				strat = AGG_PLAIN;
			else
				strat = AGG_SORTED;

			agg_plan = (Plan *) make_agg(NIL,
										 NIL,
										 strat,
										 AGGSPLIT_SIMPLE,
										 list_length((List *) linitial(rollup->gsets)),
										 new_grpColIdx,
										 extract_grouping_ops(rollup->groupClause),
										 extract_grouping_collations(rollup->groupClause, subplan->targetlist),
										 rollup->gsets,
										 NIL,
										 rollup->numGroups,
										 best_path->transitionSpace,
										 sort_plan);

			/*
			 * 移除不需要的内容，以避免使调试输出膨胀。
			 */
			if (sort_plan)
			{
				sort_plan->targetlist = NIL;
				sort_plan->lefttree = NULL;
			}

			chain = lappend(chain, agg_plan);
		}
	}

	/*
	 * 现在构建真正的 Agg 节点
	 */
	{
		RollupData *rollup = linitial(rollups);
		AttrNumber *top_grpColIdx;
		int			numGroupCols;

		top_grpColIdx = remap_groupColIdx(root, rollup->groupClause);

		numGroupCols = list_length((List *) linitial(rollup->gsets));

		plan = make_agg(build_path_tlist(root, &best_path->path),
						best_path->qual,
						best_path->aggstrategy,
						AGGSPLIT_SIMPLE,
						numGroupCols,
						top_grpColIdx,
						extract_grouping_ops(rollup->groupClause),
						extract_grouping_collations(rollup->groupClause, subplan->targetlist),
						rollup->gsets,
						chain,
						rollup->numGroups,
						best_path->transitionSpace,
						subplan);

		/* 从 Path 复制代价数据到 Plan */
		copy_generic_path_info(&plan->plan, &best_path->path);
	}

	return (Plan *) plan;
}

/*
 * create_minmaxagg_plan
 *
 * 	  为 'best_path' 创建 Result 计划，并（递归地）为其子路径创建计划。
 */
static Result *
create_minmaxagg_plan(PlannerInfo *root, MinMaxAggPath *best_path)
{
	Result	   *plan;
	List	   *tlist;
	ListCell   *lc;

	/* 为每个聚合函数的子查询准备一个 InitPlan。 */
	foreach(lc, best_path->mmaggregates)
	{
		MinMaxAggInfo *mminfo = (MinMaxAggInfo *) lfirst(lc);
		PlannerInfo *subroot = mminfo->subroot;
		Query	   *subparse = subroot->parse;
		Plan	   *plan;

		/*
		 * 为子查询生成计划。我们已经有了一个 Path，但需要将其转换为 Plan 并在其上方
		 * 附加一个 LIMIT 节点。由于正在进入不同的规划器上下文（subroot），因此递归
		 * 调用 create_plan 而不是 create_plan_recurse。
		 */
		plan = create_plan(subroot, mminfo->path);

		plan = (Plan *) make_limit(plan,
								   subparse->limitOffset,
								   subparse->limitCount,
								   subparse->limitOption,
								   0, NULL, NULL, NULL);

		/* 必须对 Limit 节点应用正确的代价/宽度数据 */
		plan->disabled_nodes = mminfo->path->disabled_nodes;
		plan->startup_cost = mminfo->path->startup_cost;
		plan->total_cost = mminfo->pathcost;
		plan->plan_rows = 1;
		plan->plan_width = mminfo->path->pathtarget->width;
		plan->parallel_aware = false;
		plan->parallel_safe = mminfo->path->parallel_safe;

		/* 将计划转换为外层查询中的 InitPlan。 */
		SS_make_initplan_from_plan(root, subroot, plan, mminfo->param);
	}

	/* 生成输出计划 --- 基本上只是一个 Result */
	tlist = build_path_tlist(root, &best_path->path);

	plan = make_one_row_result(tlist, (Node *) best_path->quals,
							   best_path->path.parent);
	plan->result_type = RESULT_TYPE_MINMAX;

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	/*
	 * 在 setrefs.c 期间，需要将对 Agg 节点的引用替换为 InitPlan 输出参数。
	 * （我们无法只在 MinMaxAgg 节点内部局部完成此事，因为此节点上方的路径节点
	 * 也可能包含 Agg 引用。）保存 mmaggregates 列表以指示 setrefs.c 执行该替换。
	 */
	Assert(root->minmax_aggs == NIL);
	root->minmax_aggs = best_path->mmaggregates;

	return plan;
}

/*
 * create_windowagg_plan
 *
 * 	  为 'best_path' 创建 WindowAgg 计划，并（递归地）为其子路径创建计划。
 */
static WindowAgg *
create_windowagg_plan(PlannerInfo *root, WindowAggPath *best_path)
{
	WindowAgg  *plan;
	WindowClause *wc = best_path->winclause;
	int			numPart = list_length(wc->partitionClause);
	int			numOrder = list_length(wc->orderClause);
	Plan	   *subplan;
	List	   *tlist;
	int			partNumCols;
	AttrNumber *partColIdx;
	Oid		   *partOperators;
	Oid		   *partCollations;
	int			ordNumCols;
	AttrNumber *ordColIdx;
	Oid		   *ordOperators;
	Oid		   *ordCollations;
	ListCell   *lc;

	/*
	 * 此处 tlist 的选择源于以下事实：WindowAgg 会将窗口帧的输入行存储在
	 * tuplestore 中；因此理应请求更小的 tlist 以避免浪费空间。当然，我们确实
	 * 需要分组列可用。
	 */
	subplan = create_plan_recurse(root, best_path->subpath,
								  CP_LABEL_TLIST | CP_SMALL_TLIST);

	tlist = build_path_tlist(root, &best_path->path);

	/*
	 * 按执行器的要求，将 SortGroupClause 列表转换为属性索引数组和相等操作符数组。
	 */
	partColIdx = palloc_array(AttrNumber, numPart);
	partOperators = palloc_array(Oid, numPart);
	partCollations = palloc_array(Oid, numPart);

	partNumCols = 0;
	foreach(lc, wc->partitionClause)
	{
		SortGroupClause *sgc = (SortGroupClause *) lfirst(lc);
		TargetEntry *tle = get_sortgroupclause_tle(sgc, subplan->targetlist);

		Assert(OidIsValid(sgc->eqop));
		partColIdx[partNumCols] = tle->resno;
		partOperators[partNumCols] = sgc->eqop;
		partCollations[partNumCols] = exprCollation((Node *) tle->expr);
		partNumCols++;
	}

	ordColIdx = palloc_array(AttrNumber, numOrder);
	ordOperators = palloc_array(Oid, numOrder);
	ordCollations = palloc_array(Oid, numOrder);

	ordNumCols = 0;
	foreach(lc, wc->orderClause)
	{
		SortGroupClause *sgc = (SortGroupClause *) lfirst(lc);
		TargetEntry *tle = get_sortgroupclause_tle(sgc, subplan->targetlist);

		Assert(OidIsValid(sgc->eqop));
		ordColIdx[ordNumCols] = tle->resno;
		ordOperators[ordNumCols] = sgc->eqop;
		ordCollations[ordNumCols] = exprCollation((Node *) tle->expr);
		ordNumCols++;
	}

	/* 最后构建 WindowAgg 节点 */
	plan = make_windowagg(tlist,
						  wc,
						  partNumCols,
						  partColIdx,
						  partOperators,
						  partCollations,
						  ordNumCols,
						  ordColIdx,
						  ordOperators,
						  ordCollations,
						  best_path->runCondition,
						  best_path->qual,
						  best_path->topwindow,
						  subplan);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_setop_plan
 *
 * 	  为 'best_path' 创建 SetOp 计划，并（递归地）为其子路径创建计划。
 */
static SetOp *
create_setop_plan(PlannerInfo *root, SetOpPath *best_path, int flags)
{
	SetOp	   *plan;
	List	   *tlist = build_path_tlist(root, &best_path->path);
	Plan	   *leftplan;
	Plan	   *rightplan;

	/*
	 * SetOp 不执行投影，因此 tlist 要求会向下透传；此外还需要分组列带有标签。
	 */
	leftplan = create_plan_recurse(root, best_path->leftpath,
								   flags | CP_LABEL_TLIST);
	rightplan = create_plan_recurse(root, best_path->rightpath,
									flags | CP_LABEL_TLIST);

	plan = make_setop(best_path->cmd,
					  best_path->strategy,
					  tlist,
					  leftplan,
					  rightplan,
					  best_path->groupList,
					  best_path->numGroups);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_recursiveunion_plan
 *
 * 	  为 'best_path' 创建 RecursiveUnion 计划，并（递归地）为其子路径创建计划。
 */
static RecursiveUnion *
create_recursiveunion_plan(PlannerInfo *root, RecursiveUnionPath *best_path)
{
	RecursiveUnion *plan;
	Plan	   *leftplan;
	Plan	   *rightplan;
	List	   *tlist;

	/* 需要两个子节点生成相同的 tlist，因此强制要求 */
	leftplan = create_plan_recurse(root, best_path->leftpath, CP_EXACT_TLIST);
	rightplan = create_plan_recurse(root, best_path->rightpath, CP_EXACT_TLIST);

	tlist = build_path_tlist(root, &best_path->path);

	plan = make_recursive_union(tlist,
								leftplan,
								rightplan,
								best_path->wtParam,
								best_path->distinctList,
								best_path->numGroups);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_lockrows_plan
 *
 * 	  为 'best_path' 创建 LockRows 计划，并（递归地）为其子路径创建计划。
 */
static LockRows *
create_lockrows_plan(PlannerInfo *root, LockRowsPath *best_path,
					 int flags)
{
	LockRows   *plan;
	Plan	   *subplan;

	/* LockRows 不执行投影，因此 tlist 要求会向下透传 */
	subplan = create_plan_recurse(root, best_path->subpath, flags);

	plan = make_lockrows(subplan, best_path->rowMarks, best_path->epqParam);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}

/*
 * create_modifytable_plan
 * 	  为 'best_path' 创建 ModifyTable 计划。
 *
 * 	  返回一个 Plan 节点。
 */
static ModifyTable *
create_modifytable_plan(PlannerInfo *root, ModifyTablePath *best_path)
{
	ModifyTable *plan;
	Path	   *subpath = best_path->subpath;
	Plan	   *subplan;

	/* 子计划必须生成严格指定的 tlist */
	subplan = create_plan_recurse(root, subpath, CP_EXACT_TLIST);

	/* 同时传递 resname/resjunk 标签，以满足执行器要求 */
	apply_tlist_labeling(subplan->targetlist, root->processed_tlist);

	plan = make_modifytable(root,
							subplan,
							best_path->operation,
							best_path->canSetTag,
							best_path->nominalRelation,
							best_path->rootRelation,
							best_path->resultRelations,
							best_path->updateColnosLists,
							best_path->withCheckOptionLists,
							best_path->returningLists,
							best_path->rowMarks,
							best_path->onconflict,
							best_path->mergeActionLists,
							best_path->mergeJoinConditions,
							best_path->epqParam);

	copy_generic_path_info(&plan->plan, &best_path->path);

	return plan;
}

/*
 * create_limit_plan
 *
 * 	  为 'best_path' 创建 Limit 计划，并（递归地）为其子路径创建计划。
 */
static Limit *
create_limit_plan(PlannerInfo *root, LimitPath *best_path, int flags)
{
	Limit	   *plan;
	Plan	   *subplan;
	int			numUniqkeys = 0;
	AttrNumber *uniqColIdx = NULL;
	Oid		   *uniqOperators = NULL;
	Oid		   *uniqCollations = NULL;

	/* Limit 不执行投影，因此 tlist 要求会向下透传 */
	subplan = create_plan_recurse(root, best_path->subpath, flags);

	/* 提取用于 WITH TIES 行比较所需的信息。 */
	if (best_path->limitOption == LIMIT_OPTION_WITH_TIES)
	{
		Query	   *parse = root->parse;
		ListCell   *l;

		numUniqkeys = list_length(parse->sortClause);
		uniqColIdx = (AttrNumber *) palloc(numUniqkeys * sizeof(AttrNumber));
		uniqOperators = (Oid *) palloc(numUniqkeys * sizeof(Oid));
		uniqCollations = (Oid *) palloc(numUniqkeys * sizeof(Oid));

		numUniqkeys = 0;
		foreach(l, parse->sortClause)
		{
			SortGroupClause *sortcl = (SortGroupClause *) lfirst(l);
			TargetEntry *tle = get_sortgroupclause_tle(sortcl, parse->targetList);

			uniqColIdx[numUniqkeys] = tle->resno;
			uniqOperators[numUniqkeys] = sortcl->eqop;
			uniqCollations[numUniqkeys] = exprCollation((Node *) tle->expr);
			numUniqkeys++;
		}
	}

	plan = make_limit(subplan,
					  best_path->limitOffset,
					  best_path->limitCount,
					  best_path->limitOption,
					  numUniqkeys, uniqColIdx, uniqOperators, uniqCollations);

	copy_generic_path_info(&plan->plan, (Path *) best_path);

	return plan;
}


/*****************************************************************************
 *
 * 	基关系扫描方法
 *****************************************************************************/


/*
 * create_seqscan_plan
 * 	 为 'best_path' 所扫描的基关系返回顺序扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static SeqScan *
create_seqscan_plan(PlannerInfo *root, Path *best_path,
					List *tlist, List *scan_clauses)
{
	SeqScan    *scan_plan;
	Index		scan_relid = best_path->parent->relid;

	/* 应为基关系... */
	Assert(scan_relid > 0);
	Assert(best_path->parent->rtekind == RTE_RELATION);

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->param_info)
	{
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
	}

	scan_plan = make_seqscan(tlist,
							 scan_clauses,
							 scan_relid);

	copy_generic_path_info(&scan_plan->scan.plan, best_path);

	return scan_plan;
}

/*
 * create_samplescan_plan
 * 	 为 'best_path' 所扫描的基关系返回采样扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static SampleScan *
create_samplescan_plan(PlannerInfo *root, Path *best_path,
					   List *tlist, List *scan_clauses)
{
	SampleScan *scan_plan;
	Index		scan_relid = best_path->parent->relid;
	RangeTblEntry *rte;
	TableSampleClause *tsc;

	/* 应为带有 tablesample 子句的基关系... */
	Assert(scan_relid > 0);
	rte = planner_rt_fetch(scan_relid, root);
	Assert(rte->rtekind == RTE_RELATION);
	tsc = rte->tablesample;
	Assert(tsc != NULL);

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->param_info)
	{
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
		tsc = (TableSampleClause *)
			replace_nestloop_params(root, (Node *) tsc);
	}

	scan_plan = make_samplescan(tlist,
								scan_clauses,
								scan_relid,
								tsc);

	copy_generic_path_info(&scan_plan->scan.plan, best_path);

	return scan_plan;
}

/*
 * create_indexscan_plan
 * 	  为 'best_path' 所扫描的基关系返回索引扫描计划，带有约束子句
 * 	  'scan_clauses' 和目标列表 'tlist'。
 *
 * 普通 IndexScan 和 IndexOnlyScan 都使用此函数，因为两者的 qual 预处理工作
 * 相同。注意，由调用方告知要构建哪一种 --- 我们不查看
 * best_path->path.pathtype，因为 create_bitmap_subplan 需要能够覆盖先前的
 * 决策。
 */
static Scan *
create_indexscan_plan(PlannerInfo *root,
					  IndexPath *best_path,
					  List *tlist,
					  List *scan_clauses,
					  bool indexonly)
{
	Scan	   *scan_plan;
	List	   *indexclauses = best_path->indexclauses;
	List	   *indexorderbys = best_path->indexorderbys;
	Index		baserelid = best_path->path.parent->relid;
	IndexOptInfo *indexinfo = best_path->indexinfo;
	Oid			indexoid = indexinfo->indexoid;
	List	   *qpqual;
	List	   *stripped_indexquals;
	List	   *fixed_indexquals;
	List	   *fixed_indexorderbys;
	List	   *indexorderbyops = NIL;
	ListCell   *l;

	/* 应为基关系... */
	Assert(baserelid > 0);
	Assert(best_path->path.parent->rtekind == RTE_RELATION);
	/* 检查扫描方向是否有效 */
	Assert(best_path->indexscandir == ForwardScanDirection ||
		   best_path->indexscandir == BackwardScanDirection);

	/*
	 * 从 IndexClauses 列表中提取索引 qual 表达式（剥离 RestrictInfo），并准备
	 * 一份将表 Var 替换为索引 Var 的副本。（此步骤还会对 fixed_indexquals 执行
	 * replace_nestloop_params。）
	 */
	fix_indexqual_references(root, best_path,
							 &stripped_indexquals,
							 &fixed_indexquals);

	/*
	 * 同样修正 ORDER BY 表达式中的索引属性引用。
	 */
	fixed_indexorderbys = fix_indexorderby_references(root, best_path);

	/*
	 * qpqual 列表必须包含索引未自动处理的所有约束，但伪常量子句除外（它们将由
	 * 单独的门控计划节点处理）。indexquals 中的所有谓词都会受到检查（由索引自身
	 * 或由 nodeIndexscan.c 检查），但如果涉及任何"特殊"操作符，则必须将它们
	 * 包含在 qpqual 中。结果就是，qpqual 必须包含 scan_clauses 减去 indexquals
	 * 中出现的所有内容。
	 *
	 * is_redundant_with_indexclauses() 用于检测扫描子句出现在 indexclauses 列表中
	 * 或由与某个 indexclause 相同的 EquivalenceClass 生成、因而在逻辑上冗余（尽管
	 * 不相等）的情况。（后者发生在 indxpath.c 选用了与
	 * generate_join_implied_equalities 为参数化扫描的 ppi_clauses 所挑选的不同的
	 * 派生等式时。）注意，它不会匹配有损索引子句，这一点至关重要，因为在那类
	 * 情况下必须将原始子句保留在 qpqual 中。
	 *
	 * 在某些情况下（尤其是带 OR 的索引条件），scan_clauses 中可能存在与索引
	 * qual 不相等、但在逻辑上由其蕴含的子句；因此我们还会尝试
	 * predicate_implied_by() 检查，看能否以此丢弃这些 qual。（predicate_implied_by
	 * 假设其第一个输入仅包含不可变函数，因此必须检查这一点。）
	 *
	 * 注意：如果修改了这段代码，还应查看 costsize.c 中的
	 * extract_nonindex_conditions()。
	 */
	qpqual = NIL;
	foreach(l, scan_clauses)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);

		if (rinfo->pseudoconstant)
			continue;			/* 此处可能会丢弃伪常量 */
		if (is_redundant_with_indexclauses(rinfo, indexclauses))
			continue;			/* 重复或由同一 EquivalenceClass 派生 */
		if (!contain_mutable_functions((Node *) rinfo->clause) &&
			predicate_implied_by(list_make1(rinfo->clause), stripped_indexquals,
								 false))
			continue;			/* 可证明由 indexquals 蕴含 */
		qpqual = lappend(qpqual, rinfo);
	}

	/* 按最优执行顺序排序子句 */
	qpqual = order_qual_clauses(root, qpqual);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	qpqual = extract_actual_clauses(qpqual, false);

	/*
	 * 必须在 indexqualorig、qpqual 和 indexorderbyorig 表达式中用 nestloop 参数
	 * 替换任何外层关系变量。必须与 fix_indexqual_references 中的处理分开做这一步
	 * 有点令人烦恼 --- 在泛化内侧索引扫描支持时应重新考虑这一点。但注意，我们
	 * 实际上无法更早执行此操作，因为这会破坏上方与谓词的比较...（真的会吗？
	 * 那些谓词不应有外层引用）
	 */
	if (best_path->path.param_info)
	{
		stripped_indexquals = (List *)
			replace_nestloop_params(root, (Node *) stripped_indexquals);
		qpqual = (List *)
			replace_nestloop_params(root, (Node *) qpqual);
		indexorderbys = (List *)
			replace_nestloop_params(root, (Node *) indexorderbys);
	}

	/*
	 * 如果存在 ORDER BY 表达式，则为它们的结果数据类型查找排序操作符。
	 */
	if (indexorderbys)
	{
		ListCell   *pathkeyCell,
				   *exprCell;

		/*
		 * PathKey 包含我们按其排序的 btree 操作符族 OID，但这还不够，因为需要表达式
		 * 的数据类型来在操作符族中查找排序操作符。
		 */
		Assert(list_length(best_path->path.pathkeys) == list_length(indexorderbys));
		forboth(pathkeyCell, best_path->path.pathkeys, exprCell, indexorderbys)
		{
			PathKey    *pathkey = (PathKey *) lfirst(pathkeyCell);
			Node	   *expr = (Node *) lfirst(exprCell);
			Oid			exprtype = exprType(expr);
			Oid			sortop;

			/* 从操作符族获取排序操作符 */
			sortop = get_opfamily_member_for_cmptype(pathkey->pk_opfamily,
													 exprtype,
													 exprtype,
													 pathkey->pk_cmptype);
			if (!OidIsValid(sortop))
				elog(ERROR, "missing operator %d(%u,%u) in opfamily %u",
					 pathkey->pk_cmptype, exprtype, exprtype, pathkey->pk_opfamily);
			indexorderbyops = lappend_oid(indexorderbyops, sortop);
		}
	}

	/*
	 * 对于仅索引扫描，如果 indextlist 项是索引访问方法无法返回的列，则必须将其
	 * 标记为 resjunk；这会提示 setrefs.c 不要生成对这些列的引用。
	 */
	if (indexonly)
	{
		int			i = 0;

		foreach(l, indexinfo->indextlist)
		{
			TargetEntry *indextle = (TargetEntry *) lfirst(l);

			indextle->resjunk = !indexinfo->canreturn[i];
			i++;
		}
	}

	/* 终于可以构建计划节点 */
	if (indexonly)
		scan_plan = (Scan *) make_indexonlyscan(tlist,
												qpqual,
												baserelid,
												indexoid,
												fixed_indexquals,
												stripped_indexquals,
												fixed_indexorderbys,
												indexinfo->indextlist,
												best_path->indexscandir);
	else
		scan_plan = (Scan *) make_indexscan(tlist,
											qpqual,
											baserelid,
											indexoid,
											fixed_indexquals,
											stripped_indexquals,
											fixed_indexorderbys,
											indexorderbys,
											indexorderbyops,
											best_path->indexscandir);

	copy_generic_path_info(&scan_plan->plan, &best_path->path);

	return scan_plan;
}

/*
 * create_bitmap_scan_plan
 * 	  为 'best_path' 所扫描的基关系返回位图扫描计划，带有约束子句
 * 	  'scan_clauses' 和目标列表 'tlist'。
 */
static BitmapHeapScan *
create_bitmap_scan_plan(PlannerInfo *root,
						BitmapHeapPath *best_path,
						List *tlist,
						List *scan_clauses)
{
	Index		baserelid = best_path->path.parent->relid;
	Plan	   *bitmapqualplan;
	List	   *bitmapqualorig;
	List	   *indexquals;
	List	   *indexECs;
	List	   *qpqual;
	ListCell   *l;
	BitmapHeapScan *scan_plan;

	/* 应为基关系... */
	Assert(baserelid > 0);
	Assert(best_path->path.parent->rtekind == RTE_RELATION);

	/* 将 bitmapqual 树处理为 Plan 树和 qual 列表 */
	bitmapqualplan = create_bitmap_subplan(root, best_path->bitmapqual,
										   &bitmapqualorig, &indexquals,
										   &indexECs);

	if (best_path->path.parallel_aware)
		bitmap_subplan_mark_shared(bitmapqualplan);

	/*
	 * qpqual 列表必须包含索引未自动处理的所有约束，但伪常量子句除外（它们将由
	 * 单独的门控计划节点处理）。indexquals 中的所有谓词都会受到检查（由索引自身
	 * 或由 nodeBitmapHeapscan.c 检查），但如果涉及任何"特殊"操作符，则必须将
	 * 它们添加到 qpqual 中。结果就是，qpqual 必须包含 scan_clauses 减去
	 * indexquals 中出现的所有内容。
	 *
	 * 此循环与 create_indexscan_plan() 中的类似代码相近，但存在一些差异，因为
	 * 它必须将扫描子句与已剥离（无 RestrictInfo）的 indexquals 进行比较。详情
	 * 请参见该处的注释。
	 *
	 * 在正常情况下，简单的 equal() 检查足以识别重复子句，因此我们先尝试它。
	 * 接着查看扫描子句是否因为与某个顶层 indexqual 由同一 EC 生成而与其冗余。
	 * 此后，再尝试 predicate_implied_by()。
	 *
	 * 与 create_indexscan_plan() 不同，此处的 predicate_implied_by() 测试有助于
	 * 剔除由索引谓词蕴含的 qpqual，因为谓词条件已包含在
	 * create_bitmap_subplan() 返回的 "indexquals" 中。位图扫描必须这样做，
	 * 因为如果扫描变为有损，就需要重新检查谓词条件，因此必须将它们包含在
	 * bitmapqualorig 中。
	 */
	qpqual = NIL;
	foreach(l, scan_clauses)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);
		Node	   *clause = (Node *) rinfo->clause;

		if (rinfo->pseudoconstant)
			continue;			/* 此处可能会丢弃伪常量 */
		if (list_member(indexquals, clause))
			continue;			/* 简单重复 */
		if (rinfo->parent_ec && list_member_ptr(indexECs, rinfo->parent_ec))
			continue;			/* 由同一 EquivalenceClass 派生 */
		if (!contain_mutable_functions(clause) &&
			predicate_implied_by(list_make1(clause), indexquals, false))
			continue;			/* 可证明由 indexquals 蕴含 */
		qpqual = lappend(qpqual, rinfo);
	}

	/* 按最优执行顺序排序子句 */
	qpqual = order_qual_clauses(root, qpqual);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	qpqual = extract_actual_clauses(qpqual, false);

	/*
	 * 在处理特殊操作符时，此时 qpqual 和 bitmapqualorig 中会有重复子句。我们
	 * 不妨从 bitmapqualorig 中丢弃它们，因为没有必要检查两次。
	 */
	bitmapqualorig = list_difference_ptr(bitmapqualorig, qpqual);

	/*
	 * 必须在 qpqual 和 bitmapqualorig 表达式中用 nestloop 参数替换任何外层
	 * 关系变量。（对于附加在 bitmapqualplan 树中计划节点上的表达式，这一步
	 * 已经完成。）
	 */
	if (best_path->path.param_info)
	{
		qpqual = (List *)
			replace_nestloop_params(root, (Node *) qpqual);
		bitmapqualorig = (List *)
			replace_nestloop_params(root, (Node *) bitmapqualorig);
	}

	/* 终于可以构建计划节点 */
	scan_plan = make_bitmap_heapscan(tlist,
									 qpqual,
									 bitmapqualplan,
									 bitmapqualorig,
									 baserelid);

	copy_generic_path_info(&scan_plan->scan.plan, &best_path->path);

	return scan_plan;
}

/*
 * 给定一棵 bitmapqual 树，生成实现它的 Plan 树
 *
 * 作为副产物，我们还在 *qual 和 *indexqual 中返回（隐式 AND 形式、不含
 * RestrictInfo 的）qual 列表，分别描述原始索引条件和生成的 indexqual
 * 条件。（在简单情况下它们相同，但当涉及特殊索引操作符时，前者包含特殊
 * 条件，而后者包含从中派生的实际可索引条件。）两个列表都包含部分索引谓词，
 * 因为如果位图扫描变为有损，我们不仅需要重新检查索引条件，还需要重新检查
 * 谓词。
 *
 * 此外，我们还返回所有可能由 EC 冗余派生的顶层 indexqual 对应的
 * EquivalenceClass 指针列表。这允许移除与此类 qual 冗余的 scan_clauses。
 * （我们不尝试检测 OR 子树内部 qual 的此类冗余。如果以 RestrictInfo 形式
 * 返回 indexquals，可以用不那么取巧的方式实现，但那样会更慢而且仍然相当
 * 繁琐，因为在许多情况下我们必须构建新的 RestrictInfo。）
 */
static Plan *
create_bitmap_subplan(PlannerInfo *root, Path *bitmapqual,
					  List **qual, List **indexqual, List **indexECs)
{
	Plan	   *plan;

	if (IsA(bitmapqual, BitmapAndPath))
	{
		BitmapAndPath *apath = (BitmapAndPath *) bitmapqual;
		List	   *subplans = NIL;
		List	   *subquals = NIL;
		List	   *subindexquals = NIL;
		List	   *subindexECs = NIL;
		ListCell   *l;

		/*
		 * 子计划之间很可能存在冗余 qual，因为一个顶层 WHERE qual 可能已用于生成
		 * 多个不同的索引 qual。我们不会费很大力气去消除冗余，但会通过使用
		 * list_concat_unique 消除明显的重复项。
		 */
		foreach(l, apath->bitmapquals)
		{
			Plan	   *subplan;
			List	   *subqual;
			List	   *subindexqual;
			List	   *subindexEC;

			subplan = create_bitmap_subplan(root, (Path *) lfirst(l),
											&subqual, &subindexqual,
											&subindexEC);
			subplans = lappend(subplans, subplan);
			subquals = list_concat_unique(subquals, subqual);
			subindexquals = list_concat_unique(subindexquals, subindexqual);
			/* indexECs 中的重复项不值得费力去除 */
			subindexECs = list_concat(subindexECs, subindexEC);
		}
		plan = (Plan *) make_bitmap_and(subplans);
		plan->startup_cost = apath->path.startup_cost;
		plan->total_cost = apath->path.total_cost;
		plan->plan_rows =
			clamp_row_est(apath->bitmapselectivity * apath->path.parent->tuples);
		plan->plan_width = 0;	/* meaningless */
		plan->parallel_aware = false;
		plan->parallel_safe = apath->path.parallel_safe;
		*qual = subquals;
		*indexqual = subindexquals;
		*indexECs = subindexECs;
	}
	else if (IsA(bitmapqual, BitmapOrPath))
	{
		BitmapOrPath *opath = (BitmapOrPath *) bitmapqual;
		List	   *subplans = NIL;
		List	   *subquals = NIL;
		List	   *subindexquals = NIL;
		bool		const_true_subqual = false;
		bool		const_true_subindexqual = false;
		ListCell   *l;

		/*
		 * 此处仅检测不含 qual 的子计划。不含 qual 的子计划会导致生成
		 * "... OR true ..."，我们不妨将其化简为 "true"。我们不尝试消除冗余子句，
		 * 因为 (a) 它不像 AND 情况那样常见，且 (b) 我们可能正在处理数百甚至数千个
		 * OR 条件，比如来自很长的 IN 列表。list_append_unique 的性能将不可接受。
		 */
		foreach(l, opath->bitmapquals)
		{
			Plan	   *subplan;
			List	   *subqual;
			List	   *subindexqual;
			List	   *subindexEC;

			subplan = create_bitmap_subplan(root, (Path *) lfirst(l),
											&subqual, &subindexqual,
											&subindexEC);
			subplans = lappend(subplans, subplan);
			if (subqual == NIL)
				const_true_subqual = true;
			else if (!const_true_subqual)
				subquals = lappend(subquals,
								   make_ands_explicit(subqual));
			if (subindexqual == NIL)
				const_true_subindexqual = true;
			else if (!const_true_subindexqual)
				subindexquals = lappend(subindexquals,
										make_ands_explicit(subindexqual));
		}

		/*
		 * 在存在 ScalarArrayOpExpr qual 的情况下，可能已构建了仅有一个子路径的
		 * BitmapOrPath；不要添加 OR 步骤。
		 */
		if (list_length(subplans) == 1)
		{
			plan = (Plan *) linitial(subplans);
		}
		else
		{
			plan = (Plan *) make_bitmap_or(subplans);
			plan->startup_cost = opath->path.startup_cost;
			plan->total_cost = opath->path.total_cost;
			plan->plan_rows =
				clamp_row_est(opath->bitmapselectivity * opath->path.parent->tuples);
			plan->plan_width = 0;	/* meaningless */
			plan->parallel_aware = false;
			plan->parallel_safe = opath->path.parallel_safe;
		}

		/*
		 * 如果存在常量 TRUE 子 qual，则 OR 化简为常量 TRUE。此外，避免生成单元素
		 * OR，这可能由于冗余消除或 ScalarArrayOpExpr qual 而发生。
		 */
		if (const_true_subqual)
			*qual = NIL;
		else if (list_length(subquals) <= 1)
			*qual = subquals;
		else
			*qual = list_make1(make_orclause(subquals));
		if (const_true_subindexqual)
			*indexqual = NIL;
		else if (list_length(subindexquals) <= 1)
			*indexqual = subindexquals;
		else
			*indexqual = list_make1(make_orclause(subindexquals));
		*indexECs = NIL;
	}
	else if (IsA(bitmapqual, IndexPath))
	{
		IndexPath  *ipath = (IndexPath *) bitmapqual;
		IndexScan  *iscan;
		List	   *subquals;
		List	   *subindexquals;
		List	   *subindexECs;
		ListCell   *l;

		/* 使用常规的索引扫描计划构建机制... */
		iscan = castNode(IndexScan,
						 create_indexscan_plan(root, ipath,
											   NIL, NIL, false));
		/* 然后转换为位图索引扫描 */
		plan = (Plan *) make_bitmap_indexscan(iscan->scan.scanrelid,
											  iscan->indexid,
											  iscan->indexqual,
											  iscan->indexqualorig);
		/* 并适当设置其代价/宽度字段 */
		plan->startup_cost = 0.0;
		plan->total_cost = ipath->indextotalcost;
		plan->plan_rows =
			clamp_row_est(ipath->indexselectivity * ipath->path.parent->tuples);
		plan->plan_width = 0;	/* meaningless */
		plan->parallel_aware = false;
		plan->parallel_safe = ipath->path.parallel_safe;
		/* 提取原始索引子句、实际索引 qual 和相关 EC */
		subquals = NIL;
		subindexquals = NIL;
		subindexECs = NIL;
		foreach(l, ipath->indexclauses)
		{
			IndexClause *iclause = (IndexClause *) lfirst(l);
			RestrictInfo *rinfo = iclause->rinfo;

			Assert(!rinfo->pseudoconstant);
			subquals = lappend(subquals, rinfo->clause);
			subindexquals = list_concat(subindexquals,
										get_actual_clauses(iclause->indexquals));
			if (rinfo->parent_ec)
				subindexECs = lappend(subindexECs, rinfo->parent_ec);
		}
		/* 也可以添加任何索引谓词条件 */
		foreach(l, ipath->indexinfo->indpred)
		{
			Expr	   *pred = (Expr *) lfirst(l);

			/*
			 * 我们知道索引谓词必定由整个查询条件所蕴含，但它可能由也可能不由下推到
			 * bitmapqual 中的条件所蕴含。避免生成冗余条件。
			 */
			if (!predicate_implied_by(list_make1(pred), subquals, false))
			{
				subquals = lappend(subquals, pred);
				subindexquals = lappend(subindexquals, pred);
			}
		}
		*qual = subquals;
		*indexqual = subindexquals;
		*indexECs = subindexECs;
	}
	else
	{
		elog(ERROR, "unrecognized node type: %d", nodeTag(bitmapqual));
		plan = NULL;			/* 避免编译器告警 */
	}

	return plan;
}

/*
 * create_tidscan_plan
 * 	 为 'best_path' 所扫描的基关系返回 TID 扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static TidScan *
create_tidscan_plan(PlannerInfo *root, TidPath *best_path,
					List *tlist, List *scan_clauses)
{
	TidScan    *scan_plan;
	Index		scan_relid = best_path->path.parent->relid;
	List	   *tidquals = best_path->tidquals;

	/* 应为基关系... */
	Assert(scan_relid > 0);
	Assert(best_path->path.parent->rtekind == RTE_RELATION);

	/*
	 * qpqual 列表必须包含 tidquals 列表未强制执行的所有约束。由于 tidquals
	 * 具有 OR 语义，在将其与 scan_clauses 匹配时必须小心。将单个 tidqual
	 * 的情况与多个 tidqual 的情况分开处理比较方便。在单个 tidqual 的情况下，
	 * 我们在 scan_clauses 仍处于 RestrictInfo 形式时遍历它，并丢弃任何与该
	 * tidqual 冗余的子句。
	 *
	 * 在正常情况下，简单的指针相等检查足以发现重复的 RestrictInfo，因此我们
	 * 先尝试它。
	 *
	 * 另一种常见情况是，某个 scan_clauses 条目与某个 tidqual 由同一
	 * EquivalenceClass 生成，因此尽管不相等，但与其冗余。
	 *
	 * 与索引路径不同，我们不费心调用 predicate_implied_by()；它能发挥作用的
	 * 情况相当少。
	 */
	if (list_length(tidquals) == 1)
	{
		List	   *qpqual = NIL;
		ListCell   *l;

		foreach(l, scan_clauses)
		{
			RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);

			if (rinfo->pseudoconstant)
				continue;		/* 此处可能会丢弃伪常量 */
			if (list_member_ptr(tidquals, rinfo))
				continue;		/* 简单重复 */
			if (is_redundant_derived_clause(rinfo, tidquals))
				continue;		/* 由同一 EquivalenceClass 派生 */
			qpqual = lappend(qpqual, rinfo);
		}
		scan_clauses = qpqual;
	}

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	tidquals = extract_actual_clauses(tidquals, false);
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/*
	 * 如果有多个 tidqual，在剥离 RestrictInfo 后移除重复的 scan_clauses 更
	 * 方便。在这种情况下，由于 tidquals 表示 OR 子句，它们不可能来自
	 * EquivalenceClass，因此无需担心匹配不完全相同的子句。另一方面，因为
	 * tidpath.c 会从某个 OR 子句中提取这些子句并构建自己的列表，所以我们肯定
	 * 不会有与任何扫描子句指针相等的情况。因此，将 tidquals 列表转换为显式 OR
	 * 子句，看看能否通过 equal() 与任何扫描子句匹配。
	 */
	if (list_length(tidquals) > 1)
		scan_clauses = list_difference(scan_clauses,
									   list_make1(make_orclause(tidquals)));

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->path.param_info)
	{
		tidquals = (List *)
			replace_nestloop_params(root, (Node *) tidquals);
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
	}

	scan_plan = make_tidscan(tlist,
							 scan_clauses,
							 scan_relid,
							 tidquals);

	copy_generic_path_info(&scan_plan->scan.plan, &best_path->path);

	return scan_plan;
}

/*
 * create_tidrangescan_plan
 * 	 为 'best_path' 所扫描的基关系返回 TID 范围扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static TidRangeScan *
create_tidrangescan_plan(PlannerInfo *root, TidRangePath *best_path,
						 List *tlist, List *scan_clauses)
{
	TidRangeScan *scan_plan;
	Index		scan_relid = best_path->path.parent->relid;
	List	   *tidrangequals = best_path->tidrangequals;

	/* 应为基关系... */
	Assert(scan_relid > 0);
	Assert(best_path->path.parent->rtekind == RTE_RELATION);

	/*
	 * qpqual 列表必须包含 tidrangequals 列表未强制执行的所有约束。
	 * tidrangequals 具有 AND 语义，因此只需移除出现在其中的任何 qual 即可。
	 */
	{
		List	   *qpqual = NIL;
		ListCell   *l;

		foreach(l, scan_clauses)
		{
			RestrictInfo *rinfo = lfirst_node(RestrictInfo, l);

			if (rinfo->pseudoconstant)
				continue;		/* 此处可能会丢弃伪常量 */
			if (list_member_ptr(tidrangequals, rinfo))
				continue;		/* 简单重复 */
			qpqual = lappend(qpqual, rinfo);
		}
		scan_clauses = qpqual;
	}

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	tidrangequals = extract_actual_clauses(tidrangequals, false);
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->path.param_info)
	{
		tidrangequals = (List *)
			replace_nestloop_params(root, (Node *) tidrangequals);
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
	}

	scan_plan = make_tidrangescan(tlist,
								  scan_clauses,
								  scan_relid,
								  tidrangequals);

	copy_generic_path_info(&scan_plan->scan.plan, &best_path->path);

	return scan_plan;
}

/*
 * create_subqueryscan_plan
 * 	 为 'best_path' 所扫描的基关系返回子查询扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static SubqueryScan *
create_subqueryscan_plan(PlannerInfo *root, SubqueryScanPath *best_path,
						 List *tlist, List *scan_clauses)
{
	SubqueryScan *scan_plan;
	RelOptInfo *rel = best_path->path.parent;
	Index		scan_relid = rel->relid;
	Plan	   *subplan;

	/* 应为子查询基关系... */
	Assert(scan_relid > 0);
	Assert(rel->rtekind == RTE_SUBQUERY);

	/*
	 * 递归地从子查询的 Path 创建 Plan。由于正在进入不同的规划器上下文
	 * （subroot），因此递归调用 create_plan 而不是 create_plan_recurse。
	 */
	subplan = create_plan(rel->subroot, best_path->subpath);

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/*
	 * 用 nestloop 参数替换任何外层关系变量。
	 *
	 * 我们必须同时为子查询的横向引用以及 scan_clauses 中的外层 Var 提供
	 * nestloop 参数。最好先分配前者，因为该代码路径需要特定的参数 ID，而
	 * replace_nestloop_params 可以适应 process_subquery_nestloop_params
	 * 分配的 ID。当同一个 Var 因两个原因都需要时，这可避免可能重复分配
	 * nestloop 参数。
	 */
	if (best_path->path.param_info)
	{
		process_subquery_nestloop_params(root,
										 rel->subplan_params);
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
	}

	scan_plan = make_subqueryscan(tlist,
								  scan_clauses,
								  scan_relid,
								  subplan);

	copy_generic_path_info(&scan_plan->scan.plan, &best_path->path);

	return scan_plan;
}

/*
 * create_functionscan_plan
 * 	 为 'best_path' 所扫描的基关系返回函数扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static FunctionScan *
create_functionscan_plan(PlannerInfo *root, Path *best_path,
						 List *tlist, List *scan_clauses)
{
	FunctionScan *scan_plan;
	Index		scan_relid = best_path->parent->relid;
	RangeTblEntry *rte;
	List	   *functions;

	/* 应为函数基关系... */
	Assert(scan_relid > 0);
	rte = planner_rt_fetch(scan_relid, root);
	Assert(rte->rtekind == RTE_FUNCTION);
	functions = rte->functions;

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->param_info)
	{
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
		/* 函数表达式也可能包含 nestloop 参数 */
		functions = (List *) replace_nestloop_params(root, (Node *) functions);
	}

	scan_plan = make_functionscan(tlist, scan_clauses, scan_relid,
								  functions, rte->funcordinality);

	copy_generic_path_info(&scan_plan->scan.plan, best_path);

	return scan_plan;
}

/*
 * create_tablefuncscan_plan
 * 	 为 'best_path' 所扫描的基关系返回 tablefunc 扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static TableFuncScan *
create_tablefuncscan_plan(PlannerInfo *root, Path *best_path,
						  List *tlist, List *scan_clauses)
{
	TableFuncScan *scan_plan;
	Index		scan_relid = best_path->parent->relid;
	RangeTblEntry *rte;
	TableFunc  *tablefunc;

	/* 应为函数基关系... */
	Assert(scan_relid > 0);
	rte = planner_rt_fetch(scan_relid, root);
	Assert(rte->rtekind == RTE_TABLEFUNC);
	tablefunc = rte->tablefunc;

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->param_info)
	{
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
		/* 函数表达式也可能包含 nestloop 参数 */
		tablefunc = (TableFunc *) replace_nestloop_params(root, (Node *) tablefunc);
	}

	scan_plan = make_tablefuncscan(tlist, scan_clauses, scan_relid,
								   tablefunc);

	copy_generic_path_info(&scan_plan->scan.plan, best_path);

	return scan_plan;
}

/*
 * create_valuesscan_plan
 * 	 为 'best_path' 所扫描的基关系返回值扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static ValuesScan *
create_valuesscan_plan(PlannerInfo *root, Path *best_path,
					   List *tlist, List *scan_clauses)
{
	ValuesScan *scan_plan;
	Index		scan_relid = best_path->parent->relid;
	RangeTblEntry *rte;
	List	   *values_lists;

	/* 应为值基关系... */
	Assert(scan_relid > 0);
	rte = planner_rt_fetch(scan_relid, root);
	Assert(rte->rtekind == RTE_VALUES);
	values_lists = rte->values_lists;

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->param_info)
	{
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
		/* values 列表也可能包含 nestloop 参数 */
		values_lists = (List *)
			replace_nestloop_params(root, (Node *) values_lists);
	}

	scan_plan = make_valuesscan(tlist, scan_clauses, scan_relid,
								values_lists);

	copy_generic_path_info(&scan_plan->scan.plan, best_path);

	return scan_plan;
}

/*
 * create_ctescan_plan
 * 	 为 'best_path' 所扫描的基关系返回 CTE 扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static CteScan *
create_ctescan_plan(PlannerInfo *root, Path *best_path,
					List *tlist, List *scan_clauses)
{
	CteScan    *scan_plan;
	Index		scan_relid = best_path->parent->relid;
	RangeTblEntry *rte;
	SubPlan    *ctesplan = NULL;
	int			plan_id;
	int			cte_param_id;
	PlannerInfo *cteroot;
	Index		levelsup;
	int			ndx;
	ListCell   *lc;

	Assert(scan_relid > 0);
	rte = planner_rt_fetch(scan_relid, root);
	Assert(rte->rtekind == RTE_CTE);
	Assert(!rte->self_reference);

	/*
	 * 查找被引用的 CTE，并定位之前为它创建的 SubPlan。
	 */
	levelsup = rte->ctelevelsup;
	cteroot = root;
	while (levelsup-- > 0)
	{
		cteroot = cteroot->parent_root;
		if (!cteroot)			/* 不应发生 */
			elog(ERROR, "bad levelsup for CTE \"%s\"", rte->ctename);
	}

	/*
	 * 注意：如果仍在规划这些 CTE（即这是来自另一个 CTE 的横向引用），
	 * cte_plan_ids 的长度可能短于 cteList。因此此处不得使用 forboth。
	 */
	ndx = 0;
	foreach(lc, cteroot->parse->cteList)
	{
		CommonTableExpr *cte = (CommonTableExpr *) lfirst(lc);

		if (strcmp(cte->ctename, rte->ctename) == 0)
			break;
		ndx++;
	}
	if (lc == NULL)				/* 不应发生 */
		elog(ERROR, "could not find CTE \"%s\"", rte->ctename);
	if (ndx >= list_length(cteroot->cte_plan_ids))
		elog(ERROR, "could not find plan for CTE \"%s\"", rte->ctename);
	plan_id = list_nth_int(cteroot->cte_plan_ids, ndx);
	if (plan_id <= 0)
		elog(ERROR, "no plan was made for CTE \"%s\"", rte->ctename);
	foreach(lc, cteroot->init_plans)
	{
		ctesplan = (SubPlan *) lfirst(lc);
		if (ctesplan->plan_id == plan_id)
			break;
	}
	if (lc == NULL)				/* 不应发生 */
		elog(ERROR, "could not find plan for CTE \"%s\"", rte->ctename);

	/*
	 * 需要 CTE 参数 ID，它是 SubPlan 的 setParam 列表中的唯一成员。
	 */
	cte_param_id = linitial_int(ctesplan->setParam);

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->param_info)
	{
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
	}

	scan_plan = make_ctescan(tlist, scan_clauses, scan_relid,
							 plan_id, cte_param_id);

	copy_generic_path_info(&scan_plan->scan.plan, best_path);

	return scan_plan;
}

/*
 * create_namedtuplestorescan_plan
 * 	 为 'best_path' 所扫描的基关系返回 tuplestore 扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static NamedTuplestoreScan *
create_namedtuplestorescan_plan(PlannerInfo *root, Path *best_path,
								List *tlist, List *scan_clauses)
{
	NamedTuplestoreScan *scan_plan;
	Index		scan_relid = best_path->parent->relid;
	RangeTblEntry *rte;

	Assert(scan_relid > 0);
	rte = planner_rt_fetch(scan_relid, root);
	Assert(rte->rtekind == RTE_NAMEDTUPLESTORE);

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->param_info)
	{
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
	}

	scan_plan = make_namedtuplestorescan(tlist, scan_clauses, scan_relid,
										 rte->enrname);

	copy_generic_path_info(&scan_plan->scan.plan, best_path);

	return scan_plan;
}

/*
 * create_resultscan_plan
 * 	 为 'best_path' 所扫描的 RTE_RESULT 基关系返回 Result 计划，带有约束
 * 	 子句 'scan_clauses' 和目标列表 'tlist'。
 */
static Result *
create_resultscan_plan(PlannerInfo *root, Path *best_path,
					   List *tlist, List *scan_clauses)
{
	Result	   *scan_plan;
	Index		scan_relid = best_path->parent->relid;
	RangeTblEntry *rte PG_USED_FOR_ASSERTS_ONLY;

	Assert(scan_relid > 0);
	rte = planner_rt_fetch(scan_relid, root);
	Assert(rte->rtekind == RTE_RESULT);

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->param_info)
	{
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
	}

	scan_plan = make_one_row_result(tlist, (Node *) scan_clauses,
									best_path->parent);

	copy_generic_path_info(&scan_plan->plan, best_path);

	return scan_plan;
}

/*
 * create_worktablescan_plan
 * 	 为 'best_path' 所扫描的基关系返回 worktable 扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static WorkTableScan *
create_worktablescan_plan(PlannerInfo *root, Path *best_path,
						  List *tlist, List *scan_clauses)
{
	WorkTableScan *scan_plan;
	Index		scan_relid = best_path->parent->relid;
	RangeTblEntry *rte;
	Index		levelsup;
	PlannerInfo *cteroot;

	Assert(scan_relid > 0);
	rte = planner_rt_fetch(scan_relid, root);
	Assert(rte->rtekind == RTE_CTE);
	Assert(rte->self_reference);

	/*
	 * 需要找到 worktable 参数 ID，它位于正在处理递归 UNION 的计划层级中，
	 * 该层级比 CTE 来源所在的层级低 *一级*。
	 */
	levelsup = rte->ctelevelsup;
	if (levelsup == 0)			/* 不应发生 */
		elog(ERROR, "bad levelsup for CTE \"%s\"", rte->ctename);
	levelsup--;
	cteroot = root;
	while (levelsup-- > 0)
	{
		cteroot = cteroot->parent_root;
		if (!cteroot)			/* 不应发生 */
			elog(ERROR, "bad levelsup for CTE \"%s\"", rte->ctename);
	}
	if (cteroot->wt_param_id < 0)	/* 不应发生 */
		elog(ERROR, "could not find param ID for CTE \"%s\"", rte->ctename);

	/* 按最优执行顺序排序子句 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/* 将 RestrictInfo 列表简化为裸表达式；忽略伪常量 */
	scan_clauses = extract_actual_clauses(scan_clauses, false);

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->param_info)
	{
		scan_clauses = (List *)
			replace_nestloop_params(root, (Node *) scan_clauses);
	}

	scan_plan = make_worktablescan(tlist, scan_clauses, scan_relid,
								   cteroot->wt_param_id);

	copy_generic_path_info(&scan_plan->scan.plan, best_path);

	return scan_plan;
}

/*
 * create_foreignscan_plan
 * 	 为 'best_path' 所扫描的关系返回外部扫描计划，带有约束子句
 * 	 'scan_clauses' 和目标列表 'tlist'。
 */
static ForeignScan *
create_foreignscan_plan(PlannerInfo *root, ForeignPath *best_path,
						List *tlist, List *scan_clauses)
{
	ForeignScan *scan_plan;
	RelOptInfo *rel = best_path->path.parent;
	Index		scan_relid = rel->relid;
	Oid			rel_oid = InvalidOid;
	Plan	   *outer_plan = NULL;

	Assert(rel->fdwroutine != NULL);

	/* 转换子路径（如果有） */
	if (best_path->fdw_outerpath)
		outer_plan = create_plan_recurse(root, best_path->fdw_outerpath,
										 CP_EXACT_TLIST);

	/*
	 * 如果正在扫描基关系，则获取其 OID。（如果扫描的是连接关系，则无关紧要。）
	 */
	if (scan_relid > 0)
	{
		RangeTblEntry *rte;

		Assert(rel->rtekind == RTE_RELATION);
		rte = planner_rt_fetch(scan_relid, root);
		Assert(rte->rtekind == RTE_RELATION);
		rel_oid = rte->relid;
	}

	/*
	 * 按最优执行顺序排序子句。我们先执行此操作，因为 FDW 可能比我们拥有更多
	 * 信息，并希望调整顺序。
	 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/*
	 * 让 FDW 对约束子句执行处理并生成计划节点。注意，FDW 可能会移除它打算
	 * 远程执行的约束子句，甚至可能添加更多子句（如果它选择将某些连接子句用于
	 * 远程执行，但也希望在本地重新检查它们）。
	 */
	scan_plan = rel->fdwroutine->GetForeignPlan(root, rel, rel_oid,
												best_path,
												tlist, scan_clauses,
												outer_plan);

	/* 从 Path 复制代价数据到 Plan；无需让 FDW 执行此操作 */
	copy_generic_path_info(&scan_plan->scan.plan, &best_path->path);

	/* 复制访问时使用的用户 OID；同样无需让 FDW 执行此操作 */
	scan_plan->checkAsUser = rel->userid;

	/* 复制外部服务器 OID；同样无需让 FDW 执行此操作 */
	scan_plan->fs_server = rel->serverid;

	/*
	 * 同样，复制此外部扫描所代表的 relids。上层关系未设置 relids，但它覆盖
	 * 参与底层扫描/连接的所有关系，因此使用 root->all_query_rels。
	 */
	if (rel->reloptkind == RELOPT_UPPER_REL)
		scan_plan->fs_relids = root->all_query_rels;
	else
		scan_plan->fs_relids = best_path->path.parent->relids;

	/*
	 * 连接 relid 集合包含相关的外连接，但 FDW 可能需要知道包含哪些基关系。
	 * 在无法访问规划期数据结构的情况下获取该信息有些繁琐，因此在此处计算。
	 */
	scan_plan->fs_base_relids = bms_difference(scan_plan->fs_relids,
											   root->outer_join_rels);

	/*
	 * 如果这是外部连接，且为了使下推合法我们必须假设当前用户与查询中显式命名
	 * 的某个用户相同，则将完成的计划标记为依赖于当前用户。
	 */
	if (rel->useridiscurrent)
		root->glob->dependsOnRole = true;

	/*
	 * 在 qual、fdw_exprs 和 fdw_recheck_quals 表达式中用 nestloop 参数替换
	 * 任何外层关系变量。我们最后执行此操作，以免 FDW 需要介入。（注意，
	 * fdw_exprs 或 fdw_recheck_quals 的部分内容可能来自连接子句，因此提前在
	 * scan_clauses 上执行此操作行不通。）假设 fdw_scan_tlist 不包含此类变量。
	 */
	if (best_path->path.param_info)
	{
		scan_plan->scan.plan.qual = (List *)
			replace_nestloop_params(root, (Node *) scan_plan->scan.plan.qual);
		scan_plan->fdw_exprs = (List *)
			replace_nestloop_params(root, (Node *) scan_plan->fdw_exprs);
		scan_plan->fdw_recheck_quals = (List *)
			replace_nestloop_params(root,
									(Node *) scan_plan->fdw_recheck_quals);
	}

	/*
	 * 如果 rel 是基关系，则检测是否从该 rel 请求了任何系统列。（如果 rel 是
	 * 连接关系，rel->relid 将为 0，但在该 rel 的目标列表或约束子句中不可能
	 * 存在 relid 为 0 的 Var，因此在这种情况下跳过此检查。注意，假设已连接的
	 * 基关系中的任何此类列都包含在 fdw_scan_tlist 中。）这有点像权宜之计，
	 * 将来可能会移除，因此我们有意将其排除在向 FDW 提供的 API 之外。
	 */
	scan_plan->fsSystemCol = false;
	if (scan_relid > 0)
	{
		Bitmapset  *attrs_used = NULL;
		ListCell   *lc;
		int			i;

		/*
		 * 首先，检查连接或最终输出所需的所有属性。注意：必须查看 rel 的目标列表
		 * 而非 attr_needed 数据，因为不会为继承子关系计算 attr_needed。
		 */
		pull_varattnos((Node *) rel->reltarget->exprs, scan_relid, &attrs_used);

		/* 添加约束子句使用的所有属性。 */
		foreach(lc, rel->baserestrictinfo)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

			pull_varattnos((Node *) rinfo->clause, scan_relid, &attrs_used);
		}

		/* 现在，是否从 rel 请求了任何系统列？ */
		for (i = FirstLowInvalidHeapAttributeNumber + 1; i < 0; i++)
		{
			if (bms_is_member(i - FirstLowInvalidHeapAttributeNumber, attrs_used))
			{
				scan_plan->fsSystemCol = true;
				break;
			}
		}

		bms_free(attrs_used);
	}

	return scan_plan;
}

/*
 * create_customscan_plan
 *
 * 将 CustomPath 转换为 Plan。
 */
static CustomScan *
create_customscan_plan(PlannerInfo *root, CustomPath *best_path,
					   List *tlist, List *scan_clauses)
{
	CustomScan *cplan;
	RelOptInfo *rel = best_path->path.parent;
	List	   *custom_plans = NIL;
	ListCell   *lc;

	/* 递归转换子路径。 */
	foreach(lc, best_path->custom_paths)
	{
		Plan	   *plan = create_plan_recurse(root, (Path *) lfirst(lc),
											   CP_EXACT_TLIST);

		custom_plans = lappend(custom_plans, plan);
	}

	/*
	 * 按最优执行顺序排序子句，尽管自定义扫描提供程序可能会再次重排它们。
	 */
	scan_clauses = order_qual_clauses(root, scan_clauses);

	/*
	 * 调用自定义计划提供程序来创建由 CustomPath 表示的 Plan 节点。
	 */
	cplan = castNode(CustomScan,
					 best_path->methods->PlanCustomPath(root,
														rel,
														best_path,
														tlist,
														scan_clauses,
														custom_plans));

	/*
	 * 从 Path 复制代价数据到 Plan；无需让自定义计划提供程序执行此操作
	 */
	copy_generic_path_info(&cplan->scan.plan, &best_path->path);

	/* 同样，复制此自定义扫描所代表的 relids */
	cplan->custom_relids = best_path->path.parent->relids;

	/*
	 * 在 qual 和 custom_exprs 表达式中用 nestloop 参数替换任何外层关系变量。
	 * 我们最后执行此操作，以免自定义计划提供程序需要介入。（注意，
	 * custom_exprs 的部分内容可能来自连接子句，因此提前在 scan_clauses 上执行
	 * 此操作行不通。）假设 custom_scan_tlist 不包含此类变量。
	 */
	if (best_path->path.param_info)
	{
		cplan->scan.plan.qual = (List *)
			replace_nestloop_params(root, (Node *) cplan->scan.plan.qual);
		cplan->custom_exprs = (List *)
			replace_nestloop_params(root, (Node *) cplan->custom_exprs);
	}

	return cplan;
}


/*****************************************************************************
 *
 * 	连接方法
 *****************************************************************************/

static NestLoop *
create_nestloop_plan(PlannerInfo *root,
					 NestPath *best_path)
{
	NestLoop   *join_plan;
	Plan	   *outer_plan;
	Plan	   *inner_plan;
	Relids		outerrelids;
	Relids		req_outer;
	List	   *tlist = build_path_tlist(root, &best_path->jpath.path);
	List	   *joinrestrictclauses = best_path->jpath.joinrestrictinfo;
	List	   *joinclauses;
	List	   *otherclauses;
	List	   *nestParams;
	List	   *outer_tlist;
	bool		outer_parallel_safe;
	Relids		saveOuterRels = root->curOuterRels;
	ListCell   *lc;

	/*
	 * 如果内侧路径由外侧关系的最顶层父关系而非外侧关系本身参数化，则修正该
	 * 参数化。（如果未以此方式参数化，此处不会发生任何操作。）
	 */
	best_path->jpath.innerjoinpath =
		reparameterize_path_by_child(root,
									 best_path->jpath.innerjoinpath,
									 best_path->jpath.outerjoinpath->parent);

	/*
	 * 此处失败可能意味着 reparameterize_path_by_child() 与
	 * path_is_reparameterizable_by_child() 不一致。
	 */
	Assert(best_path->jpath.innerjoinpath != NULL);

	/* NestLoop 可以执行投影，因此无需对子节点 tlist 过于挑剔 */
	outer_plan = create_plan_recurse(root, best_path->jpath.outerjoinpath, 0);

	/*
	 * 构建内侧时，将外侧 relids 包含在 curOuterRels 中。如果外侧关系是子关系，
	 * 也包含其顶层父关系的 relids。两种形式都需要，因为内侧中的 Var 引用子关系，
	 * 而 PlaceHolderInfo.ph_eval_at 是用顶层父关系表示的。
	 */
	outerrelids = best_path->jpath.outerjoinpath->parent->relids;
	if (best_path->jpath.outerjoinpath->parent->top_parent_relids)
		outerrelids = bms_union(outerrelids,
								best_path->jpath.outerjoinpath->parent->top_parent_relids);
	root->curOuterRels = bms_union(root->curOuterRels, outerrelids);

	inner_plan = create_plan_recurse(root, best_path->jpath.innerjoinpath, 0);

	/* 恢复 curOuterRels */
	bms_free(root->curOuterRels);
	root->curOuterRels = saveOuterRels;

	/* 按最优执行顺序排序连接 qual 子句 */
	joinrestrictclauses = order_qual_clauses(root, joinrestrictclauses);

	/* 获取连接 qual 子句（普通表达式形式） */
	/* 此处忽略任何伪常量子句 */
	if (IS_OUTER_JOIN(best_path->jpath.jointype))
	{
		extract_actual_join_clauses(joinrestrictclauses,
									best_path->jpath.path.parent->relids,
									&joinclauses, &otherclauses);
	}
	else
	{
		/* 对于内连接，可以一视同仁地处理所有子句 */
		joinclauses = extract_actual_clauses(joinrestrictclauses, false);
		otherclauses = NIL;
	}

	/* 用 nestloop 参数替换任何外层关系变量 */
	if (best_path->jpath.path.param_info)
	{
		joinclauses = (List *)
			replace_nestloop_params(root, (Node *) joinclauses);
		otherclauses = (List *)
			replace_nestloop_params(root, (Node *) otherclauses);
	}

	/*
	 * 如果此路径已由上层子连接重新参数化，则 required-outer 集合可能包含
	 * 子关系。也包含它们的顶层父关系的 relids，以便同时匹配引用子关系的 Var
	 * 和 PlaceHolderInfo.ph_eval_at 以顶层父关系表示的 PlaceHolderVar。
	 */
	req_outer = PATH_REQ_OUTER((Path *) best_path);
	if (req_outer)
	{
		int			rti = -1;

		while ((rti = bms_next_member(req_outer, rti)) >= 0)
		{
			RelOptInfo *rel = find_base_rel_ignore_join(root, rti);

			if (rel && rel->top_parent_relids)
				req_outer = bms_union(req_outer, rel->top_parent_relids);
		}
	}

	/*
	 * 识别应由此连接节点提供的任何 nestloop 参数，并将它们从
	 * root->curOuterParams 中移除。
	 */
	nestParams = identify_current_nestloop_params(root, outerrelids, req_outer);

	/*
	 * 虽然作为 Var 的 nestloop 参数最好已经能从 outer_plan 获取，但在某些边缘
	 * 情况下，作为 PHV 的 nestloop 参数可能不可用。在这些情况下，必须将它们
	 * 添加到 outer_plan 的 tlist 中，因为执行器的 NestLoopParam 机制要求参数
	 * 是对该 tlist 的简单外层 Var 引用。（这稍微有点作弊，因为外侧路径的
	 * required-outer relids 可能不足以允许对这样的 PHV 求值。但实际上，如果
	 * 我们能在嵌套循环节点上对该 PHV 求值，那么在外侧计划中也能这样做。）
	 */
	outer_tlist = outer_plan->targetlist;
	outer_parallel_safe = outer_plan->parallel_safe;
	foreach(lc, nestParams)
	{
		NestLoopParam *nlp = (NestLoopParam *) lfirst(lc);
		PlaceHolderVar *phv;
		TargetEntry *tle;

		if (IsA(nlp->paramval, Var))
			continue;			/* 对于简单 Var 无需执行任何操作 */
		/* 否则它必定是 PHV */
		phv = castNode(PlaceHolderVar, nlp->paramval);

		if (tlist_member((Expr *) phv, outer_tlist))
			continue;			/* 已经可用 */

		/*
		 * 选定在此处求值的 nestloop 参数 PHV 可能包含对剩余 root->curOuterParams
		 * 项的引用（即它们引用将由某个更高层嵌套循环提供的值）。这些引用现在需要
		 * 转换为 Param。注意：在 tlist_member() 检查之后执行此操作是安全的，因为
		 * equal() 不会关注 phv->phexpr。
		 */
		phv->phexpr = (Expr *) replace_nestloop_params(root,
													   (Node *) phv->phexpr);

		/* 如果尚未创建，则为 outer_tlist 创建一个浅副本 */
		if (outer_tlist == outer_plan->targetlist)
			outer_tlist = list_copy(outer_tlist);
		/* ... 并添加所需的表达式 */
		tle = makeTargetEntry((Expr *) copyObject(phv),
							  list_length(outer_tlist) + 1,
							  NULL,
							  true);
		outer_tlist = lappend(outer_tlist, tle);
		/* ... 并跟踪 tlist 是否（仍然）是并行安全的 */
		if (outer_parallel_safe)
			outer_parallel_safe = is_parallel_safe(root, (Node *) phv);
	}
	if (outer_tlist != outer_plan->targetlist)
		outer_plan = change_plan_targetlist(outer_plan, outer_tlist,
											outer_parallel_safe);

	/* 最后，可以构建连接计划节点 */
	join_plan = make_nestloop(tlist,
							  joinclauses,
							  otherclauses,
							  nestParams,
							  outer_plan,
							  inner_plan,
							  best_path->jpath.jointype,
							  best_path->jpath.inner_unique);

	copy_generic_path_info(&join_plan->join.plan, &best_path->jpath.path);

	return join_plan;
}

static MergeJoin *
create_mergejoin_plan(PlannerInfo *root,
					  MergePath *best_path)
{
	MergeJoin  *join_plan;
	Plan	   *outer_plan;
	Plan	   *inner_plan;
	List	   *tlist = build_path_tlist(root, &best_path->jpath.path);
	List	   *joinclauses;
	List	   *otherclauses;
	List	   *mergeclauses;
	List	   *outerpathkeys;
	List	   *innerpathkeys;
	int			nClauses;
	Oid		   *mergefamilies;
	Oid		   *mergecollations;
	bool	   *mergereversals;
	bool	   *mergenullsfirst;
	PathKey    *opathkey;
	EquivalenceClass *opeclass;
	int			i;
	ListCell   *lc;
	ListCell   *lop;
	ListCell   *lip;
	Path	   *outer_path = best_path->jpath.outerjoinpath;
	Path	   *inner_path = best_path->jpath.innerjoinpath;

	/*
	 * MergeJoin 可以执行投影，因此无需向输入要求精确 tlist。不过，如果打算
	 * 对某个输入的结果进行排序，最好请求窄 tlist，以免排序不必要的数据。
	 */
	outer_plan = create_plan_recurse(root, best_path->jpath.outerjoinpath,
									 (best_path->outersortkeys != NIL) ? CP_SMALL_TLIST : 0);

	inner_plan = create_plan_recurse(root, best_path->jpath.innerjoinpath,
									 (best_path->innersortkeys != NIL) ? CP_SMALL_TLIST : 0);

	/* 按最优执行顺序排序连接 qual 子句 */
	/* 注意：不要重排 mergeclauses */
	joinclauses = order_qual_clauses(root, best_path->jpath.joinrestrictinfo);

	/* 获取连接 qual 子句（普通表达式形式） */
	/* 此处忽略任何伪常量子句 */
	if (IS_OUTER_JOIN(best_path->jpath.jointype))
	{
		extract_actual_join_clauses(joinclauses,
									best_path->jpath.path.parent->relids,
									&joinclauses, &otherclauses);
	}
	else
	{
		/* 对于内连接，可以一视同仁地处理所有子句 */
		joinclauses = extract_actual_clauses(joinclauses, false);
		otherclauses = NIL;
	}

	/*
	 * 从连接 qual 子句列表中移除 mergeclauses，留下必须作为 qpqual 检查的
	 * qual 列表。
	 */
	mergeclauses = get_actual_clauses(best_path->path_mergeclauses);
	joinclauses = list_difference(joinclauses, mergeclauses);

	/*
	 * 用 nestloop 参数替换任何外层关系变量。mergeclauses 中不应存在任何此类
	 * 变量。
	 */
	if (best_path->jpath.path.param_info)
	{
		joinclauses = (List *)
			replace_nestloop_params(root, (Node *) joinclauses);
		otherclauses = (List *)
			replace_nestloop_params(root, (Node *) otherclauses);
	}

	/*
	 * 如有需要，重排 mergeclauses，使外侧变量始终位于左侧；用正确的
	 * outer_is_left 状态标记 mergeclause 的 RestrictInfo。
	 */
	mergeclauses = get_switched_clauses(best_path->path_mergeclauses,
										best_path->jpath.outerjoinpath->parent->relids);

	/*
	 * 如有必要，为外侧和内侧路径创建显式排序节点。
	 */
	if (best_path->outersortkeys)
	{
		Relids		outer_relids = outer_path->parent->relids;
		Plan	   *sort_plan;

		/*
		 * 可以断言外侧路径尚未按归并连接的要求适当排序；否则 outersortkeys
		 * 会被设为 NIL。
		 */
		Assert(!pathkeys_contained_in(best_path->outersortkeys,
									  outer_path->pathkeys));

		/*
		 * 如果启用了增量排序且存在预排序键，则选择使用增量排序；否则使用完整排序。
		 */
		if (enable_incremental_sort && best_path->outer_presorted_keys > 0)
		{
			sort_plan = (Plan *)
				make_incrementalsort_from_pathkeys(outer_plan,
												   best_path->outersortkeys,
												   outer_relids,
												   best_path->outer_presorted_keys);

			label_incrementalsort_with_costsize(root,
												(IncrementalSort *) sort_plan,
												best_path->outersortkeys,
												-1.0);
		}
		else
		{
			sort_plan = (Plan *)
				make_sort_from_pathkeys(outer_plan,
										best_path->outersortkeys,
										outer_relids);

			label_sort_with_costsize(root, (Sort *) sort_plan, -1.0);
		}

		outer_plan = sort_plan;
		outerpathkeys = best_path->outersortkeys;
	}
	else
		outerpathkeys = best_path->jpath.outerjoinpath->pathkeys;

	if (best_path->innersortkeys)
	{
		/*
		 * 不对内侧路径考虑增量排序，因为增量排序不支持 mark/restore。
		 */

		Relids		inner_relids = inner_path->parent->relids;
		Sort	   *sort;

		/*
		 * 可以断言内侧路径尚未按归并连接的要求适当排序；否则 innersortkeys
		 * 会被设为 NIL。
		 */
		Assert(!pathkeys_contained_in(best_path->innersortkeys,
									  inner_path->pathkeys));

		sort = make_sort_from_pathkeys(inner_plan,
									   best_path->innersortkeys,
									   inner_relids);

		label_sort_with_costsize(root, sort, -1.0);
		inner_plan = (Plan *) sort;
		innerpathkeys = best_path->innersortkeys;
	}
	else
		innerpathkeys = best_path->jpath.innerjoinpath->pathkeys;

	/*
	 * 如果指定，则添加一个物化节点，使内侧计划无需自行处理 mark/restore。
	 */
	if (best_path->materialize_inner)
	{
		Plan	   *matplan = (Plan *) make_material(inner_plan);

		/*
		 * 假设物化不会溢写到磁盘，因此每个元组仅计入 cpu_operator_cost。（保持此
		 * 估算与 final_cost_mergejoin 同步。）
		 */
		copy_plan_costsize(matplan, inner_plan);
		matplan->total_cost += cpu_operator_cost * matplan->plan_rows;

		inner_plan = matplan;
	}

	/*
	 * 计算执行器所需的 opfamily/collation/strategy/nullsfirst 数组。该信息位于
	 * 两个输入的 pathkeys 中，但需要注意多个 mergeclause 共享一个 pathkey 的
	 * 可能性，以及内侧 pathkeys 的顺序与 mergeclauses 不匹配的可能性。
	 */
	nClauses = list_length(mergeclauses);
	Assert(nClauses == list_length(best_path->path_mergeclauses));
	mergefamilies = (Oid *) palloc(nClauses * sizeof(Oid));
	mergecollations = (Oid *) palloc(nClauses * sizeof(Oid));
	mergereversals = (bool *) palloc(nClauses * sizeof(bool));
	mergenullsfirst = (bool *) palloc(nClauses * sizeof(bool));

	opathkey = NULL;
	opeclass = NULL;
	lop = list_head(outerpathkeys);
	lip = list_head(innerpathkeys);
	i = 0;
	foreach(lc, best_path->path_mergeclauses)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, lc);
		EquivalenceClass *oeclass;
		EquivalenceClass *ieclass;
		PathKey    *ipathkey = NULL;
		EquivalenceClass *ipeclass = NULL;
		bool		first_inner_match = false;

		/* 从 mergeclause 获取外侧/内侧等价类 */
		if (rinfo->outer_is_left)
		{
			oeclass = rinfo->left_ec;
			ieclass = rinfo->right_ec;
		}
		else
		{
			oeclass = rinfo->right_ec;
			ieclass = rinfo->left_ec;
		}
		Assert(oeclass != NULL);
		Assert(ieclass != NULL);

		/*
		 * 必须通过匹配等价类来识别与此子句关联的 pathkey 元素（由于 pathkey 列表
		 * 应为规范形式，这应给出唯一匹配）。在典型情况下，mergeclause 与 pathkey
		 * 是一一对应的，但处理部分冗余的查询条件时情况会更复杂。
		 *
		 * lop 和 lip 指向第一个尚未匹配的 pathkey 元素。如果它们为 NULL，则所有
		 * pathkey 元素都已匹配。
		 *
		 * 按构造方式，外侧 pathkeys 的顺序应与 mergeclauses 匹配（见
		 * find_mergeclauses_for_outer_pathkeys()）。同一个外侧 pathkey 可能对应
		 * 多个 mergeclause，但不得完全跳过任何 pathkey。
		 */
		if (oeclass != opeclass)	/* 多个匹配项不予关注 */
		{
			/* 与当前 opathkey 不匹配，因此必须匹配下一个 */
			if (lop == NULL)
				elog(ERROR, "outer pathkeys do not match mergeclauses");
			opathkey = (PathKey *) lfirst(lop);
			opeclass = opathkey->pk_eclass;
			lop = lnext(outerpathkeys, lop);
			if (oeclass != opeclass)
				elog(ERROR, "outer pathkeys do not match mergeclauses");
		}

		/*
		 * 内侧 pathkeys 同样不应有被跳过的键，但如果存在冗余 pathkey，某个
		 * mergeclause 可能引用更早的某个内侧 pathkey。例如，可能存在类似
		 * "o.a = i.x AND o.b = i.y AND o.c = i.x" 的 mergeclause。此时蕴含的内侧
		 * 顺序为 "ORDER BY x, y, x"，但 pathkey 机制会将第二次按 x 排序作为冗余项
		 * 丢弃，而本代码必须能够应对这种情况。
		 *
		 * 蕴含的内侧关系顺序也可能是类似 "ORDER BY x, y, x DESC" 的形式。我们仍会
		 * 将第二次出现的 x 作为冗余项丢弃；但这意味着不应将冗余内侧 pathkey 的排序
		 * 顺序视为有效。因此必须检测这是否是匹配某个内侧 pathkey 的第一个子句。
		 */
		if (lip)
		{
			ipathkey = (PathKey *) lfirst(lip);
			ipeclass = ipathkey->pk_eclass;
			if (ieclass == ipeclass)
			{
				/* 成功首次匹配到此内侧 pathkey */
				lip = lnext(innerpathkeys, lip);
				first_inner_match = true;
			}
		}
		if (!first_inner_match)
		{
			/* 冗余子句... 必须匹配 lip 之前的某个项 */
			ListCell   *l2;

			foreach(l2, innerpathkeys)
			{
				if (l2 == lip)
					break;
				ipathkey = (PathKey *) lfirst(l2);
				ipeclass = ipathkey->pk_eclass;
				if (ieclass == ipeclass)
					break;
			}
			if (ieclass != ipeclass)
				elog(ERROR, "inner pathkeys do not match mergeclauses");
		}

		/*
		 * 在 opfamily 和排序规则（影响相等性）方面，pathkey 应始终相互匹配；但
		 * 如果考虑的是冗余内侧 pathkey，其排序顺序可能不匹配。在这种情况下，可以
		 * 忽略内侧 pathkey 的排序顺序而采用外侧的。（实际上，我们在内侧列的排序
		 * 方向上向执行器撒了谎，但这无关紧要，因为运行时的行比较只有在包含相同
		 * 等价类的更早列相等时才会到达该列。对于在更早列具有给定值的那一组内侧
		 * 行，该列中只会有一个值，因此无论我们认为该列按哪种方向排序都无所谓。）
		 * 但非冗余的内侧 pathkey 最好也与外侧的顺序匹配。
		 */
		if (opathkey->pk_opfamily != ipathkey->pk_opfamily ||
			opathkey->pk_eclass->ec_collation != ipathkey->pk_eclass->ec_collation)
			elog(ERROR, "left and right pathkeys do not match in mergejoin");
		if (first_inner_match &&
			(opathkey->pk_cmptype != ipathkey->pk_cmptype ||
			 opathkey->pk_nulls_first != ipathkey->pk_nulls_first))
			elog(ERROR, "left and right pathkeys do not match in mergejoin");

		/* 确定，为执行器保存信息 */
		mergefamilies[i] = opathkey->pk_opfamily;
		mergecollations[i] = opathkey->pk_eclass->ec_collation;
		mergereversals[i] = (opathkey->pk_cmptype == COMPARE_GT ? true : false);
		mergenullsfirst[i] = opathkey->pk_nulls_first;
		i++;
	}

	/*
	 * 注意：如果还有额外的 pathkey 元素（即此处 lop 或 lip 不为 NULL），并不
	 * 算错误。输入路径的排序程度可能超过当前归并连接的需要。
	 */

	/*
	 * 现在可以构建归并连接节点。
	 */
	join_plan = make_mergejoin(tlist,
							   joinclauses,
							   otherclauses,
							   mergeclauses,
							   mergefamilies,
							   mergecollations,
							   mergereversals,
							   mergenullsfirst,
							   outer_plan,
							   inner_plan,
							   best_path->jpath.jointype,
							   best_path->jpath.inner_unique,
							   best_path->skip_mark_restore);

	/* 排序和物化步骤的代价已包含在路径代价中 */
	copy_generic_path_info(&join_plan->join.plan, &best_path->jpath.path);

	return join_plan;
}

static HashJoin *
create_hashjoin_plan(PlannerInfo *root,
					 HashPath *best_path)
{
	HashJoin   *join_plan;
	Hash	   *hash_plan;
	Plan	   *outer_plan;
	Plan	   *inner_plan;
	List	   *tlist = build_path_tlist(root, &best_path->jpath.path);
	List	   *joinclauses;
	List	   *otherclauses;
	List	   *hashclauses;
	List	   *hashoperators = NIL;
	List	   *hashcollations = NIL;
	List	   *inner_hashkeys = NIL;
	List	   *outer_hashkeys = NIL;
	Oid			skewTable = InvalidOid;
	AttrNumber	skewColumn = InvalidAttrNumber;
	bool		skewInherit = false;
	ListCell   *lc;

	/*
	 * HashJoin 可以执行投影，因此无需向输入要求精确 tlist。不过，最好从内侧
	 * 请求窄 tlist，以免存储不必要的数据。同样，如果预期会进行分批处理，也从
	 * 外侧请求窄 tlist，以免在外侧批处理文件中放入多余数据。
	 */
	outer_plan = create_plan_recurse(root, best_path->jpath.outerjoinpath,
									 (best_path->num_batches > 1) ? CP_SMALL_TLIST : 0);

	inner_plan = create_plan_recurse(root, best_path->jpath.innerjoinpath,
									 CP_SMALL_TLIST);

	/* 按最优执行顺序排序连接 qual 子句 */
	joinclauses = order_qual_clauses(root, best_path->jpath.joinrestrictinfo);
	/* 对哈希子句排序毫无意义... */

	/* 获取连接 qual 子句（普通表达式形式） */
	/* 此处忽略任何伪常量子句 */
	if (IS_OUTER_JOIN(best_path->jpath.jointype))
	{
		extract_actual_join_clauses(joinclauses,
									best_path->jpath.path.parent->relids,
									&joinclauses, &otherclauses);
	}
	else
	{
		/* 对于内连接，可以一视同仁地处理所有子句 */
		joinclauses = extract_actual_clauses(joinclauses, false);
		otherclauses = NIL;
	}

	/*
	 * 从连接 qual 子句列表中移除 hashclauses，留下必须作为 qpqual 检查的 qual
	 * 列表。
	 */
	hashclauses = get_actual_clauses(best_path->path_hashclauses);
	joinclauses = list_difference(joinclauses, hashclauses);

	/*
	 * 用 nestloop 参数替换任何外层关系变量。hashclauses 中不应存在任何此类
	 * 变量。
	 */
	if (best_path->jpath.path.param_info)
	{
		joinclauses = (List *)
			replace_nestloop_params(root, (Node *) joinclauses);
		otherclauses = (List *)
			replace_nestloop_params(root, (Node *) otherclauses);
	}

	/*
	 * 如有需要，重排 hashclauses，使外侧变量始终位于左侧。
	 */
	hashclauses = get_switched_clauses(best_path->path_hashclauses,
									   best_path->jpath.outerjoinpath->parent->relids);

	/*
	 * 如果只有单个连接子句，且可以将外侧变量识别为简单列引用，则提供其标识
	 * 以供可能的倾斜优化使用。（注意：原则上我们可以用多个连接子句进行倾斜
	 * 优化，但那需要能够确定外侧值最常见的组合，而目前没有足够的统计信息。）
	 */
	if (list_length(hashclauses) == 1)
	{
		OpExpr	   *clause = (OpExpr *) linitial(hashclauses);
		Node	   *node;

		Assert(is_opclause(clause));
		node = (Node *) linitial(clause->args);
		if (IsA(node, RelabelType))
			node = (Node *) ((RelabelType *) node)->arg;
		if (IsA(node, Var))
		{
			Var		   *var = (Var *) node;
			RangeTblEntry *rte;

			rte = root->simple_rte_array[var->varno];
			if (rte->rtekind == RTE_RELATION)
			{
				skewTable = rte->relid;
				skewColumn = var->varattno;
				skewInherit = rte->inh;
			}
		}
	}

	/*
	 * 收集与哈希相关的信息。被哈希的表达式会拆分为外侧/内侧表达式，以便分别
	 * 计算（内侧表达式用于通过 Hash 构建哈希表，外侧表达式用于在哈希表中查找
	 * HashJoin 外侧计划的元组）。同时收集构建哈希表所需的操作符信息。
	 */
	foreach(lc, hashclauses)
	{
		OpExpr	   *hclause = lfirst_node(OpExpr, lc);

		hashoperators = lappend_oid(hashoperators, hclause->opno);
		hashcollations = lappend_oid(hashcollations, hclause->inputcollid);
		outer_hashkeys = lappend(outer_hashkeys, linitial(hclause->args));
		inner_hashkeys = lappend(inner_hashkeys, lsecond(hclause->args));
	}

	/*
	 * 构建 Hash 节点和 HashJoin 节点。
	 */
	hash_plan = make_hash(inner_plan,
						  inner_hashkeys,
						  skewTable,
						  skewColumn,
						  skewInherit);

	/*
	 * 将 Hash 节点的启动代价和总代价设为输入计划的总代价；这仅影响 EXPLAIN
	 * 显示，不影响决策。
	 */
	copy_plan_costsize(&hash_plan->plan, inner_plan);
	hash_plan->plan.startup_cost = hash_plan->plan.total_cost;

	/*
	 * 如果是并行感知的，执行器还需要来自所有参与者的预期总行数估算，以便确定
	 * 共享哈希表的大小。
	 */
	if (best_path->jpath.path.parallel_aware)
	{
		hash_plan->plan.parallel_aware = true;
		hash_plan->rows_total = best_path->inner_rows_total;
	}

	join_plan = make_hashjoin(tlist,
							  joinclauses,
							  otherclauses,
							  hashclauses,
							  hashoperators,
							  hashcollations,
							  outer_hashkeys,
							  outer_plan,
							  (Plan *) hash_plan,
							  best_path->jpath.jointype,
							  best_path->jpath.inner_unique);

	copy_generic_path_info(&join_plan->join.plan, &best_path->jpath.path);

	return join_plan;
}


/*****************************************************************************
 *
 * 	辅助例程
 *****************************************************************************/

/*
 * replace_nestloop_params
 * 	  用 nestloop Param 替换给定表达式中的外层关系 Var 和 PlaceHolderVar
 *
 * 所有属于由 root->curOuterRels 所标识关系的 Var 和 PlaceHolderVar 都会
 * 替换为 Param，如果尚不存在，则会向 root->curOuterParams 添加条目。
 */
static Node *
replace_nestloop_params(PlannerInfo *root, Node *expr)
{
	/* 树遍历无需准备，直接开始 */
	return replace_nestloop_params_mutator(expr, root);
}

static Node *
replace_nestloop_params_mutator(Node *node, PlannerInfo *root)
{
	if (node == NULL)
		return NULL;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		/* 此时上层 Var 应当早已消失 */
		Assert(var->varlevelsup == 0);
		/* 如果不需要替换，可以直接返回未修改的 Var */
		if (IS_SPECIAL_VARNO(var->varno) ||
			!bms_is_member(var->varno, root->curOuterRels))
			return node;
		/* 用 nestloop Param 替换该 Var */
		return (Node *) replace_nestloop_param_var(root, var);
	}
	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		/* 此时上层 PlaceHolderVar 应当早已消失 */
		Assert(phv->phlevelsup == 0);

		/* 检查是否需要替换该 PHV */
		if (!bms_is_subset(find_placeholder_info(root, phv)->ph_eval_at,
						   root->curOuterRels))
		{
			/*
			 * 无法替换整个 PHV，但仍可能需要在其表达式内部替换 Var 或 PHV，以防它最终
			 * 确实在这里求值。（它可能在此计划节点或某个子节点中求值；在后一种情况下
			 * 实际上不需要在此处处理该表达式，但没有足够信息来判断是否是这种情况。）
			 * 对 PHV 节点进行浅拷贝，然后对其表达式递归处理。
			 *
			 * 注意，这样做之后，计划树的不同部分中同一 PHV 的内容可能具有不同表示。
			 * 这是可以接受的，因为 equal() 只会匹配 phid/phlevelsup，因此 setrefs.c
			 * 仍能识别对同一 PHV 下层副本的上层引用。
			 */
			PlaceHolderVar *newphv = makeNode(PlaceHolderVar);

			memcpy(newphv, phv, sizeof(PlaceHolderVar));
			newphv->phexpr = (Expr *)
				replace_nestloop_params_mutator((Node *) phv->phexpr,
												root);
			return (Node *) newphv;
		}
		/* 用 nestloop Param 替换该 PlaceHolderVar */
		return (Node *) replace_nestloop_param_placeholdervar(root, phv);
	}
	return expression_tree_mutator(node, replace_nestloop_params_mutator, root);
}

/*
 * fix_indexqual_references
 * 	  将 indexqual 子句调整为执行器 indexqual 机制所需的形式。
 *
 * 此处有三项任务：
 * 	* 从输入的 IndexClause 列表中选出实际的 qual 子句，并移除 qual 子句
 * 	  中的 RestrictInfo 节点。
 * 	* 用 nestloop Param 替换任何外层关系 Var 或 PHV 节点。
 * 	  （XXX 最终这项职责应当移到别处？）
 * 	* 索引键必须由 Var 节点表示，其 varattno 设为索引的属性号，而非原始
 * 	  关系中的属性号。
 *
 * *stripped_indexquals_p 接收实际 qual 子句列表。
 *
 * *fixed_indexquals_p 接收调整后 qual 的列表。这是一个与原件不共享任何子
 * 结构的副本；当其中存在子计划时需要这样做（我们需要子计划树的两份独立副本，
 * 否则会出问题）。
 */
static void
fix_indexqual_references(PlannerInfo *root, IndexPath *index_path,
						 List **stripped_indexquals_p, List **fixed_indexquals_p)
{
	IndexOptInfo *index = index_path->indexinfo;
	List	   *stripped_indexquals;
	List	   *fixed_indexquals;
	ListCell   *lc;

	stripped_indexquals = fixed_indexquals = NIL;

	foreach(lc, index_path->indexclauses)
	{
		IndexClause *iclause = lfirst_node(IndexClause, lc);
		int			indexcol = iclause->indexcol;
		ListCell   *lc2;

		foreach(lc2, iclause->indexquals)
		{
			RestrictInfo *rinfo = lfirst_node(RestrictInfo, lc2);
			Node	   *clause = (Node *) rinfo->clause;

			stripped_indexquals = lappend(stripped_indexquals, clause);
			clause = fix_indexqual_clause(root, index, indexcol,
										  clause, iclause->indexcols);
			fixed_indexquals = lappend(fixed_indexquals, clause);
		}
	}

	*stripped_indexquals_p = stripped_indexquals;
	*fixed_indexquals_p = fixed_indexquals;
}

/*
 * fix_indexorderby_references
 * 	  将 indexorderby 子句调整为执行器 indexorderby 机制所需的形式。
 *
 * 这是 fix_indexqual_references 的简化版本。输入是裸子句和单独的 indexcol
 * 列表，而不是 IndexClause。
 */
static List *
fix_indexorderby_references(PlannerInfo *root, IndexPath *index_path)
{
	IndexOptInfo *index = index_path->indexinfo;
	List	   *fixed_indexorderbys;
	ListCell   *lcc,
			   *lci;

	fixed_indexorderbys = NIL;

	forboth(lcc, index_path->indexorderbys, lci, index_path->indexorderbycols)
	{
		Node	   *clause = (Node *) lfirst(lcc);
		int			indexcol = lfirst_int(lci);

		clause = fix_indexqual_clause(root, index, indexcol, clause, NIL);
		fixed_indexorderbys = lappend(fixed_indexorderbys, clause);
	}

	return fixed_indexorderbys;
}

/*
 * fix_indexqual_clause
 * 	  将单个 indexqual 子句转换为执行器所需的形式。
 *
 * 在此处替换 nestloop 参数，并将索引键变量或表达式替换为索引 Var 节点。
 */
static Node *
fix_indexqual_clause(PlannerInfo *root, IndexOptInfo *index, int indexcol,
					 Node *clause, List *indexcolnos)
{
	/*
	 * 用 nestloop 参数替换任何外层关系变量。
	 *
	 * 这也会制作子句的一份副本，因此在下面原地修改它是安全的。
	 */
	clause = replace_nestloop_params(root, clause);

	if (IsA(clause, OpExpr))
	{
		OpExpr	   *op = (OpExpr *) clause;

		/* 用索引 Var 替换索引键表达式。 */
		linitial(op->args) = fix_indexqual_operand(linitial(op->args),
												   index,
												   indexcol);
	}
	else if (IsA(clause, RowCompareExpr))
	{
		RowCompareExpr *rc = (RowCompareExpr *) clause;
		ListCell   *lca,
				   *lcai;

		/* 用索引 Var 替换索引键表达式。 */
		Assert(list_length(rc->largs) == list_length(indexcolnos));
		forboth(lca, rc->largs, lcai, indexcolnos)
		{
			lfirst(lca) = fix_indexqual_operand(lfirst(lca),
												index,
												lfirst_int(lcai));
		}
	}
	else if (IsA(clause, ScalarArrayOpExpr))
	{
		ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) clause;

		/* 用索引 Var 替换索引键表达式。 */
		linitial(saop->args) = fix_indexqual_operand(linitial(saop->args),
													 index,
													 indexcol);
	}
	else if (IsA(clause, NullTest))
	{
		NullTest   *nt = (NullTest *) clause;

		/* 用索引 Var 替换索引键表达式。 */
		nt->arg = (Expr *) fix_indexqual_operand((Node *) nt->arg,
												 index,
												 indexcol);
	}
	else
		elog(ERROR, "unsupported indexqual type: %d",
			 (int) nodeTag(clause));

	return clause;
}

/*
 * fix_indexqual_operand
 * 	  将 indexqual 表达式转换为引用索引列的 Var。
 *
 * 使用 varno == INDEX_VAR 且 varattno 等于索引属性号（索引列位置）的 Var
 * 节点来表示索引键。
 *
 * 此处的大部分代码仅用于理智性交叉检查，确认给定表达式确实与其声称对应的
 * 索引列匹配。它应与 match_index_to_operand() 中的逻辑保持一致。
 */
static Node *
fix_indexqual_operand(Node *node, IndexOptInfo *index, int indexcol)
{
	Var		   *result;
	int			pos;
	ListCell   *indexpr_item;

	Assert(indexcol >= 0 && indexcol < index->ncolumns);

	/*
	 * 移除索引键外层的任何 PlaceHolderVar 包装
	 */
	node = strip_noop_phvs(node);

	/*
	 * 移除索引键上任何二进制兼容的重标记（relabeling）
	 */
	while (IsA(node, RelabelType))
		node = (Node *) ((RelabelType *) node)->arg;

	if (index->indexkeys[indexcol] != 0)
	{
		/* 这是一个简单的索引列 */
		if (IsA(node, Var) &&
			((Var *) node)->varno == index->rel->relid &&
			((Var *) node)->varattno == index->indexkeys[indexcol])
		{
			result = (Var *) copyObject(node);
			result->varno = INDEX_VAR;
			result->varattno = indexcol + 1;
			return (Node *) result;
		}
		else
			elog(ERROR, "index key does not match expected index column");
	}

	/* 这是一个索引表达式，因此查找并交叉检查该表达式 */
	indexpr_item = list_head(index->indexprs);
	for (pos = 0; pos < index->ncolumns; pos++)
	{
		if (index->indexkeys[pos] == 0)
		{
			if (indexpr_item == NULL)
				elog(ERROR, "too few entries in indexprs list");
			if (pos == indexcol)
			{
				Node	   *indexkey;

				indexkey = (Node *) lfirst(indexpr_item);
				if (indexkey && IsA(indexkey, RelabelType))
					indexkey = (Node *) ((RelabelType *) indexkey)->arg;
				if (equal(node, indexkey))
				{
					result = makeVar(INDEX_VAR, indexcol + 1,
									 exprType(lfirst(indexpr_item)), -1,
									 exprCollation(lfirst(indexpr_item)),
									 0);
					return (Node *) result;
				}
				else
					elog(ERROR, "index key does not match expected index column");
			}
			indexpr_item = lnext(index->indexprs, indexpr_item);
		}
	}

	/* Oops... */
	elog(ERROR, "index key does not match expected index column");
	return NULL;				/* 避免编译器告警 */
}

/*
 * get_switched_clauses
 * 	  给定一组归并或哈希连接子句（以 RestrictInfo 节点形式），提取裸子句，
 * 	  并在需要时重新排列子句内部的元素，使外侧连接变量位于左侧，内侧位于
 * 	  右侧。不修改原始子句数据结构；返回修改后的列表。不过，我们会设置每个
 * 	  RestrictInfo 中的瞬态字段 outer_is_left 以标明哪一侧是哪一侧。
 */
static List *
get_switched_clauses(List *clauses, Relids outerrelids)
{
	List	   *t_list = NIL;
	ListCell   *l;

	foreach(l, clauses)
	{
		RestrictInfo *restrictinfo = (RestrictInfo *) lfirst(l);
		OpExpr	   *clause = (OpExpr *) restrictinfo->clause;

		Assert(is_opclause(clause));
		if (bms_is_subset(restrictinfo->right_relids, outerrelids))
		{
			/*
			 * 仅复制足以允许在不更改原始列表的情况下对子句执行交换操作的结构。虽然
			 * 可以使用 copyObject，但完整的深拷贝过于昂贵。
			 */
			OpExpr	   *temp = makeNode(OpExpr);

			temp->opno = clause->opno;
			temp->opfuncid = InvalidOid;
			temp->opresulttype = clause->opresulttype;
			temp->opretset = clause->opretset;
			temp->opcollid = clause->opcollid;
			temp->inputcollid = clause->inputcollid;
			temp->args = list_copy(clause->args);
			temp->location = clause->location;
			/* 交换它 --- 注意这会原地修改 temp 节点。 */
			CommuteOpExpr(temp);
			t_list = lappend(t_list, temp);
			restrictinfo->outer_is_left = false;
		}
		else
		{
			Assert(bms_is_subset(restrictinfo->left_relids, outerrelids));
			t_list = lappend(t_list, clause);
			restrictinfo->outer_is_left = true;
		}
	}
	return t_list;
}

/*
 * order_qual_clauses
 * 		给定一组将在同一个计划节点求值的 qual 子句，按我们希望在运行时
 * 		检查这些 qual 的顺序对列表进行排序。
 *
 * 当查询中使用安全屏障 qual 时，列表中可能存在不同安全级别的 qual。
 * 低 security_level 的 qual 必须排在高 security_level 的 qual 之前，但可以
 * 对防泄漏（leakproof）的 qual 破例提前。当安全级别不强制决定顺序时，
 * 我们倾向于按估算执行代价排序，代价最低者优先。
 *
 * 理想情况下，顺序应由执行代价和选择率的组合决定，但目前尚不清楚如何同时
 * 考虑两者，而且鉴于估算的不确定性，决策的可靠性无论如何也存疑。因此我们
 * 仅按安全级别然后按估算每元组代价排序，并注意当估算相同时（通常如此）
 * 不改变原有顺序。
 *
 * 尽管此函数既适用于裸子句也适用于 RestrictInfo，但应用于 RestrictInfo
 * 要快得多，因为它可以重用缓存在 RestrictInfo 中的代价信息。XXX 在裸子句
 * 情况下，我们也无法应用安全考量。目前这没有问题，因为裸子句情况不会出现
 * 在可能存在屏障 qual 的任何地方，但最好消除这种用法。
 *
 * 注意：某些调用方传入的列表包含稍后将被移除的条目；这是让本例程看到
 * RestrictInfo 而非裸子句的最简单方法。这也是试图在排序中考虑选择率可能
 * 会适得其反的另一个原因。
 */
static List *
order_qual_clauses(PlannerInfo *root, List *clauses)
{
	typedef struct
	{
		Node	   *clause;
		Cost		cost;
		Index		security_level;
	} QualItem;
	int			nitems = list_length(clauses);
	QualItem   *items;
	ListCell   *lc;
	int			i;
	List	   *result;

	/* 对 0 或 1 个子句无需费力 */
	if (nitems <= 1)
		return clauses;

	/*
	 * 将条目和代价收集到一个数组中。如果输入不是 RestrictInfo，这可以避免
	 * 重复执行 cost_qual_eval 工作。
	 */
	items = (QualItem *) palloc(nitems * sizeof(QualItem));
	i = 0;
	foreach(lc, clauses)
	{
		Node	   *clause = (Node *) lfirst(lc);
		QualCost	qcost;

		cost_qual_eval_node(&qcost, clause, root);
		items[i].clause = clause;
		items[i].cost = qcost.per_tuple;
		if (IsA(clause, RestrictInfo))
		{
			RestrictInfo *rinfo = (RestrictInfo *) clause;

			/*
			 * 如果子句是防泄漏的，则无需受其名义安全级别的约束。如果它也相当廉价
			 * （此处定义为 10 倍 cpu_operator_cost），则假装它的 security_level
			 * 为 0，从而允许它排在安全级别较低但代价更高的 qual 之前。当然，这也会
			 * 迫使它排在自身安全级别中更廉价的 qual 之前，这不太理想，但我们可以通过
			 * 应用代价上限截断来缓解这种风险。
			 */
			if (rinfo->leakproof && items[i].cost < 10 * cpu_operator_cost)
				items[i].security_level = 0;
			else
				items[i].security_level = rinfo->security_level;
		}
		else
			items[i].security_level = 0;
		i++;
	}

	/*
	 * 排序。不使用 qsort()，因为它不保证对相等键保持稳定。预期条目数量足够
	 * 小，因此简单的插入排序应该足够好。
	 */
	for (i = 1; i < nitems; i++)
	{
		QualItem	newitem = items[i];
		int			j;

		/* 将 newitem 插入已排序的子数组 */
		for (j = i; j > 0; j--)
		{
			QualItem   *olditem = &items[j - 1];

			if (newitem.security_level > olditem->security_level ||
				(newitem.security_level == olditem->security_level &&
				 newitem.cost >= olditem->cost))
				break;
			items[j] = *olditem;
		}
		items[j] = newitem;
	}

	/* 转换回列表 */
	result = NIL;
	for (i = 0; i < nitems; i++)
		result = lappend(result, items[i].clause);

	return result;
}

/*
 * 将代价和大小信息从 Path 节点复制到由它创建的 Plan 节点。执行器通常不会
 * 使用这些信息，但 EXPLAIN 需要它们。同时复制与并行相关的标志，执行器
 * *确实*会使用这些标志。
 */
static void
copy_generic_path_info(Plan *dest, Path *src)
{
	dest->disabled_nodes = src->disabled_nodes;
	dest->startup_cost = src->startup_cost;
	dest->total_cost = src->total_cost;
	dest->plan_rows = src->rows;
	dest->plan_width = src->pathtarget->width;
	dest->parallel_aware = src->parallel_aware;
	dest->parallel_safe = src->parallel_safe;
}

/*
 * 将代价和大小信息从下层计划节点复制到插入的节点。（大多数调用方会在
 * 复制后修改这些信息。）
 */
static void
copy_plan_costsize(Plan *dest, Plan *src)
{
	dest->disabled_nodes = src->disabled_nodes;
	dest->startup_cost = src->startup_cost;
	dest->total_cost = src->total_cost;
	dest->plan_rows = src->plan_rows;
	dest->plan_width = src->plan_width;
	/* 假设插入的节点不是并行感知的。 */
	dest->parallel_aware = false;
	/* 如果子计划是并行安全的，则假设插入的节点也是并行安全的。 */
	dest->parallel_safe = src->parallel_safe;
}

/*
 * 本文件中的某些位置会构建没有直接对应 Path 节点的 Sort 节点。排序的代价
 * 已经或应当已经包含在我们所基于的 Path 节点的代价中，但由于未单独拆分
 * 出来，必须使用 cost_sort() 重新计算。这只是为了给 EXPLAIN 漂亮地标记
 * Sort 节点。
 *
 * limit_tuples 与 cost_sort 中的含义相同（特别是如果没有限制则传入 -1）
 */
static void
label_sort_with_costsize(PlannerInfo *root, Sort *plan, double limit_tuples)
{
	Plan	   *lefttree = plan->plan.lefttree;
	Path		sort_path;		/* 用于接收 cost_sort 结果的哑变量 */

	Assert(IsA(plan, Sort));

	cost_sort(&sort_path, root, NIL,
			  plan->plan.disabled_nodes,
			  lefttree->total_cost,
			  lefttree->plan_rows,
			  lefttree->plan_width,
			  0.0,
			  work_mem,
			  limit_tuples);
	plan->plan.startup_cost = sort_path.startup_cost;
	plan->plan.total_cost = sort_path.total_cost;
	plan->plan.plan_rows = lefttree->plan_rows;
	plan->plan.plan_width = lefttree->plan_width;
	plan->plan.parallel_aware = false;
	plan->plan.parallel_safe = lefttree->parallel_safe;
}

/*
 * 与 label_sort_with_costsize 相同，但改为标记 IncrementalSort 节点。
 */
static void
label_incrementalsort_with_costsize(PlannerInfo *root, IncrementalSort *plan,
									List *pathkeys, double limit_tuples)
{
	Plan	   *lefttree = plan->sort.plan.lefttree;
	Path		sort_path;		/* 用于接收 cost_incremental_sort 结果的哑变量 */

	Assert(IsA(plan, IncrementalSort));

	cost_incremental_sort(&sort_path, root, pathkeys,
						  plan->nPresortedCols,
						  plan->sort.plan.disabled_nodes,
						  lefttree->startup_cost,
						  lefttree->total_cost,
						  lefttree->plan_rows,
						  lefttree->plan_width,
						  0.0,
						  work_mem,
						  limit_tuples);
	plan->sort.plan.startup_cost = sort_path.startup_cost;
	plan->sort.plan.total_cost = sort_path.total_cost;
	plan->sort.plan.plan_rows = lefttree->plan_rows;
	plan->sort.plan.plan_width = lefttree->plan_width;
	plan->sort.plan.parallel_aware = false;
	plan->sort.plan.parallel_safe = lefttree->parallel_safe;
}

/*
 * bitmap_subplan_mark_shared
 * 	 设置位图子计划中的 isshared 标志，使其在共享内存中创建。
 */
static void
bitmap_subplan_mark_shared(Plan *plan)
{
	if (IsA(plan, BitmapAnd))
		bitmap_subplan_mark_shared(linitial(((BitmapAnd *) plan)->bitmapplans));
	else if (IsA(plan, BitmapOr))
	{
		((BitmapOr *) plan)->isshared = true;
		bitmap_subplan_mark_shared(linitial(((BitmapOr *) plan)->bitmapplans));
	}
	else if (IsA(plan, BitmapIndexScan))
		((BitmapIndexScan *) plan)->isshared = true;
	else
		elog(ERROR, "unrecognized node type: %d", nodeTag(plan));
}

/*****************************************************************************
 *
 * 	计划节点构建例程
 *
 * 通常，这些函数不会收到原始 Path，因此由调用方负责从 Path 填充代价/宽度
 * 字段，通常通过调用 copy_generic_path_info() 完成。这种约定有点历史原因，
 * 但它确实支持上方少数几处在没有精确对应 Path 节点时构建计划节点的情况。
 * 在任何情况下，这些函数都不得自行执行代价计算，因为那会与构建 Path 时
 * 完成的计算重复。
 *****************************************************************************/

static SeqScan *
make_seqscan(List *qptlist,
			 List *qpqual,
			 Index scanrelid)
{
	SeqScan    *node = makeNode(SeqScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;

	return node;
}

static SampleScan *
make_samplescan(List *qptlist,
				List *qpqual,
				Index scanrelid,
				TableSampleClause *tsc)
{
	SampleScan *node = makeNode(SampleScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->tablesample = tsc;

	return node;
}

static IndexScan *
make_indexscan(List *qptlist,
			   List *qpqual,
			   Index scanrelid,
			   Oid indexid,
			   List *indexqual,
			   List *indexqualorig,
			   List *indexorderby,
			   List *indexorderbyorig,
			   List *indexorderbyops,
			   ScanDirection indexscandir)
{
	IndexScan  *node = makeNode(IndexScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->indexid = indexid;
	node->indexqual = indexqual;
	node->indexqualorig = indexqualorig;
	node->indexorderby = indexorderby;
	node->indexorderbyorig = indexorderbyorig;
	node->indexorderbyops = indexorderbyops;
	node->indexorderdir = indexscandir;

	return node;
}

static IndexOnlyScan *
make_indexonlyscan(List *qptlist,
				   List *qpqual,
				   Index scanrelid,
				   Oid indexid,
				   List *indexqual,
				   List *recheckqual,
				   List *indexorderby,
				   List *indextlist,
				   ScanDirection indexscandir)
{
	IndexOnlyScan *node = makeNode(IndexOnlyScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->indexid = indexid;
	node->indexqual = indexqual;
	node->recheckqual = recheckqual;
	node->indexorderby = indexorderby;
	node->indextlist = indextlist;
	node->indexorderdir = indexscandir;

	return node;
}

static BitmapIndexScan *
make_bitmap_indexscan(Index scanrelid,
					  Oid indexid,
					  List *indexqual,
					  List *indexqualorig)
{
	BitmapIndexScan *node = makeNode(BitmapIndexScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = NIL;		/* 未使用 */
	plan->qual = NIL;			/* 未使用 */
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->indexid = indexid;
	node->indexqual = indexqual;
	node->indexqualorig = indexqualorig;

	return node;
}

static BitmapHeapScan *
make_bitmap_heapscan(List *qptlist,
					 List *qpqual,
					 Plan *lefttree,
					 List *bitmapqualorig,
					 Index scanrelid)
{
	BitmapHeapScan *node = makeNode(BitmapHeapScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = lefttree;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->bitmapqualorig = bitmapqualorig;

	return node;
}

static TidScan *
make_tidscan(List *qptlist,
			 List *qpqual,
			 Index scanrelid,
			 List *tidquals)
{
	TidScan    *node = makeNode(TidScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->tidquals = tidquals;

	return node;
}

static TidRangeScan *
make_tidrangescan(List *qptlist,
				  List *qpqual,
				  Index scanrelid,
				  List *tidrangequals)
{
	TidRangeScan *node = makeNode(TidRangeScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->tidrangequals = tidrangequals;

	return node;
}

static SubqueryScan *
make_subqueryscan(List *qptlist,
				  List *qpqual,
				  Index scanrelid,
				  Plan *subplan)
{
	SubqueryScan *node = makeNode(SubqueryScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->subplan = subplan;
	node->scanstatus = SUBQUERY_SCAN_UNKNOWN;

	return node;
}

static FunctionScan *
make_functionscan(List *qptlist,
				  List *qpqual,
				  Index scanrelid,
				  List *functions,
				  bool funcordinality)
{
	FunctionScan *node = makeNode(FunctionScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->functions = functions;
	node->funcordinality = funcordinality;

	return node;
}

static TableFuncScan *
make_tablefuncscan(List *qptlist,
				   List *qpqual,
				   Index scanrelid,
				   TableFunc *tablefunc)
{
	TableFuncScan *node = makeNode(TableFuncScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->tablefunc = tablefunc;

	return node;
}

static ValuesScan *
make_valuesscan(List *qptlist,
				List *qpqual,
				Index scanrelid,
				List *values_lists)
{
	ValuesScan *node = makeNode(ValuesScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->values_lists = values_lists;

	return node;
}

static CteScan *
make_ctescan(List *qptlist,
			 List *qpqual,
			 Index scanrelid,
			 int ctePlanId,
			 int cteParam)
{
	CteScan    *node = makeNode(CteScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->ctePlanId = ctePlanId;
	node->cteParam = cteParam;

	return node;
}

static NamedTuplestoreScan *
make_namedtuplestorescan(List *qptlist,
						 List *qpqual,
						 Index scanrelid,
						 char *enrname)
{
	NamedTuplestoreScan *node = makeNode(NamedTuplestoreScan);
	Plan	   *plan = &node->scan.plan;

	/* 代价应由调用方填入 */
	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->enrname = enrname;

	return node;
}

static WorkTableScan *
make_worktablescan(List *qptlist,
				   List *qpqual,
				   Index scanrelid,
				   int wtParam)
{
	WorkTableScan *node = makeNode(WorkTableScan);
	Plan	   *plan = &node->scan.plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;
	node->wtParam = wtParam;

	return node;
}

ForeignScan *
make_foreignscan(List *qptlist,
				 List *qpqual,
				 Index scanrelid,
				 List *fdw_exprs,
				 List *fdw_private,
				 List *fdw_scan_tlist,
				 List *fdw_recheck_quals,
				 Plan *outer_plan)
{
	ForeignScan *node = makeNode(ForeignScan);
	Plan	   *plan = &node->scan.plan;

	/* 代价将由 create_foreignscan_plan 填入 */
	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = outer_plan;
	plan->righttree = NULL;
	node->scan.scanrelid = scanrelid;

	/* 这些字段可能会被 FDW 的 PlanDirectModify 回调覆盖。 */
	node->operation = CMD_SELECT;
	node->resultRelation = 0;

	/* checkAsUser、fs_server 将由 create_foreignscan_plan 填入 */
	node->checkAsUser = InvalidOid;
	node->fs_server = InvalidOid;
	node->fdw_exprs = fdw_exprs;
	node->fdw_private = fdw_private;
	node->fdw_scan_tlist = fdw_scan_tlist;
	node->fdw_recheck_quals = fdw_recheck_quals;
	/* fs_relids、fs_base_relids 将由 create_foreignscan_plan 填入 */
	node->fs_relids = NULL;
	node->fs_base_relids = NULL;
	/* fsSystemCol 将由 create_foreignscan_plan 填入 */
	node->fsSystemCol = false;

	return node;
}

static RecursiveUnion *
make_recursive_union(List *tlist,
					 Plan *lefttree,
					 Plan *righttree,
					 int wtParam,
					 List *distinctList,
					 Cardinality numGroups)
{
	RecursiveUnion *node = makeNode(RecursiveUnion);
	Plan	   *plan = &node->plan;
	int			numCols = list_length(distinctList);

	plan->targetlist = tlist;
	plan->qual = NIL;
	plan->lefttree = lefttree;
	plan->righttree = righttree;
	node->wtParam = wtParam;

	/*
	 * 按执行器的要求，将 SortGroupClause 列表转换为属性索引数组和相等操作符
	 * 数组
	 */
	node->numCols = numCols;
	if (numCols > 0)
	{
		int			keyno = 0;
		AttrNumber *dupColIdx;
		Oid		   *dupOperators;
		Oid		   *dupCollations;
		ListCell   *slitem;

		dupColIdx = palloc_array(AttrNumber, numCols);
		dupOperators = palloc_array(Oid, numCols);
		dupCollations = palloc_array(Oid, numCols);

		foreach(slitem, distinctList)
		{
			SortGroupClause *sortcl = (SortGroupClause *) lfirst(slitem);
			TargetEntry *tle = get_sortgroupclause_tle(sortcl,
													   plan->targetlist);

			dupColIdx[keyno] = tle->resno;
			dupOperators[keyno] = sortcl->eqop;
			dupCollations[keyno] = exprCollation((Node *) tle->expr);
			Assert(OidIsValid(dupOperators[keyno]));
			keyno++;
		}
		node->dupColIdx = dupColIdx;
		node->dupOperators = dupOperators;
		node->dupCollations = dupCollations;
	}
	node->numGroups = numGroups;

	return node;
}

static BitmapAnd *
make_bitmap_and(List *bitmapplans)
{
	BitmapAnd  *node = makeNode(BitmapAnd);
	Plan	   *plan = &node->plan;

	plan->targetlist = NIL;
	plan->qual = NIL;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->bitmapplans = bitmapplans;

	return node;
}

static BitmapOr *
make_bitmap_or(List *bitmapplans)
{
	BitmapOr   *node = makeNode(BitmapOr);
	Plan	   *plan = &node->plan;

	plan->targetlist = NIL;
	plan->qual = NIL;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->bitmapplans = bitmapplans;

	return node;
}

static NestLoop *
make_nestloop(List *tlist,
			  List *joinclauses,
			  List *otherclauses,
			  List *nestParams,
			  Plan *lefttree,
			  Plan *righttree,
			  JoinType jointype,
			  bool inner_unique)
{
	NestLoop   *node = makeNode(NestLoop);
	Plan	   *plan = &node->join.plan;

	plan->targetlist = tlist;
	plan->qual = otherclauses;
	plan->lefttree = lefttree;
	plan->righttree = righttree;
	node->join.jointype = jointype;
	node->join.inner_unique = inner_unique;
	node->join.joinqual = joinclauses;
	node->nestParams = nestParams;

	return node;
}

static HashJoin *
make_hashjoin(List *tlist,
			  List *joinclauses,
			  List *otherclauses,
			  List *hashclauses,
			  List *hashoperators,
			  List *hashcollations,
			  List *hashkeys,
			  Plan *lefttree,
			  Plan *righttree,
			  JoinType jointype,
			  bool inner_unique)
{
	HashJoin   *node = makeNode(HashJoin);
	Plan	   *plan = &node->join.plan;

	plan->targetlist = tlist;
	plan->qual = otherclauses;
	plan->lefttree = lefttree;
	plan->righttree = righttree;
	node->hashclauses = hashclauses;
	node->hashoperators = hashoperators;
	node->hashcollations = hashcollations;
	node->hashkeys = hashkeys;
	node->join.jointype = jointype;
	node->join.inner_unique = inner_unique;
	node->join.joinqual = joinclauses;

	return node;
}

static Hash *
make_hash(Plan *lefttree,
		  List *hashkeys,
		  Oid skewTable,
		  AttrNumber skewColumn,
		  bool skewInherit)
{
	Hash	   *node = makeNode(Hash);
	Plan	   *plan = &node->plan;

	plan->targetlist = lefttree->targetlist;
	plan->qual = NIL;
	plan->lefttree = lefttree;
	plan->righttree = NULL;

	node->hashkeys = hashkeys;
	node->skewTable = skewTable;
	node->skewColumn = skewColumn;
	node->skewInherit = skewInherit;

	return node;
}

static MergeJoin *
make_mergejoin(List *tlist,
			   List *joinclauses,
			   List *otherclauses,
			   List *mergeclauses,
			   Oid *mergefamilies,
			   Oid *mergecollations,
			   bool *mergereversals,
			   bool *mergenullsfirst,
			   Plan *lefttree,
			   Plan *righttree,
			   JoinType jointype,
			   bool inner_unique,
			   bool skip_mark_restore)
{
	MergeJoin  *node = makeNode(MergeJoin);
	Plan	   *plan = &node->join.plan;

	plan->targetlist = tlist;
	plan->qual = otherclauses;
	plan->lefttree = lefttree;
	plan->righttree = righttree;
	node->skip_mark_restore = skip_mark_restore;
	node->mergeclauses = mergeclauses;
	node->mergeFamilies = mergefamilies;
	node->mergeCollations = mergecollations;
	node->mergeReversals = mergereversals;
	node->mergeNullsFirst = mergenullsfirst;
	node->join.jointype = jointype;
	node->join.inner_unique = inner_unique;
	node->join.joinqual = joinclauses;

	return node;
}

/*
 * make_sort --- 构建 Sort 计划节点的基本例程
 *
 * 调用方必须已构建 sortColIdx、sortOperators、collations 和 nullsFirst
 * 数组。
 */
static Sort *
make_sort(Plan *lefttree, int numCols,
		  AttrNumber *sortColIdx, Oid *sortOperators,
		  Oid *collations, bool *nullsFirst)
{
	Sort	   *node;
	Plan	   *plan;

	node = makeNode(Sort);

	plan = &node->plan;
	plan->targetlist = lefttree->targetlist;
	plan->disabled_nodes = lefttree->disabled_nodes + (enable_sort == false);
	plan->qual = NIL;
	plan->lefttree = lefttree;
	plan->righttree = NULL;
	node->numCols = numCols;
	node->sortColIdx = sortColIdx;
	node->sortOperators = sortOperators;
	node->collations = collations;
	node->nullsFirst = nullsFirst;

	return node;
}

/*
 * make_incrementalsort --- 构建 IncrementalSort 计划节点的基本例程
 *
 * 调用方必须已构建 sortColIdx、sortOperators、collations 和 nullsFirst
 * 数组。
 */
static IncrementalSort *
make_incrementalsort(Plan *lefttree, int numCols, int nPresortedCols,
					 AttrNumber *sortColIdx, Oid *sortOperators,
					 Oid *collations, bool *nullsFirst)
{
	IncrementalSort *node;
	Plan	   *plan;

	node = makeNode(IncrementalSort);

	plan = &node->sort.plan;
	plan->targetlist = lefttree->targetlist;
	plan->qual = NIL;
	plan->lefttree = lefttree;
	plan->righttree = NULL;
	node->nPresortedCols = nPresortedCols;
	node->sort.numCols = numCols;
	node->sort.sortColIdx = sortColIdx;
	node->sort.sortOperators = sortOperators;
	node->sort.collations = collations;
	node->sort.nullsFirst = nullsFirst;

	return node;
}

/*
 * prepare_sort_from_pathkeys
 * 	  准备根据给定的 pathkeys 进行排序
 *
 * 此函数用于为 Sort、MergeAppend 和 GatherMerge 节点做准备。它计算执行器
 * 所需的排序键信息表示，并在需要时调整计划目标列表以添加 resjunk 排序列。
 *
 * 输入参数：
 * 	  'lefttree' 是产生输入元组的计划节点
 * 	  'pathkeys' 是结果所要遵循的排序 pathkey 列表
 * 	  'relids' 标识正在排序的子关系（如果有）
 * 	  'reqColIdx' 为 NULL 或所需排序键列号数组
 * 	  'adjust_tlist_in_place' 为 true 表示必须原地修改 lefttree
 *
 * 必须将 pathkey 信息转换为排序键列号、排序操作符 OID、排序规则 OID 和
 * nulls-first 标志的数组，这就是执行器所需的表示形式。这些结果返回到输出
 * 参数 *p_numsortkeys 等中。
 *
 * 在查找 EquivalenceClass 成员的匹配项时，仅当子 EC 成员属于给定 'relids'
 * 时才予考虑。这可防止可能错误匹配到不包含 Var 的子表达式。
 *
 * 如果 reqColIdx 不为 NULL，则它包含我们应匹配的排序键列号。这在为
 * MergeAppend 构建子计划时使用；如果无法匹配这些列，则是错误。
 *
 * 如果 pathkeys 包含不是简单 Var 的表达式，通常需要向输入计划的目标列表
 * 添加 resjunk 项以计算这些表达式，因为 Sort 或 MergeAppend 节点本身不会
 * 执行任何此类计算。如果输入计划类型不支持投影，这意味着需要添加一个
 * Result 节点来专门执行投影。不过，调用方可以传入
 * adjust_tlist_in_place = true，以强制原地修改 lefttree 的 tlist，无论
 * 该节点类型是否支持投影 --- 我们用它来修正 MergeAppend 自身的 tlist。
 *
 * 返回将作为 Sort 输入的节点（lefttree，或堆叠在 lefttree 上的 Result）。
 */
static Plan *
prepare_sort_from_pathkeys(Plan *lefttree, List *pathkeys,
						   Relids relids,
						   const AttrNumber *reqColIdx,
						   bool adjust_tlist_in_place,
						   int *p_numsortkeys,
						   AttrNumber **p_sortColIdx,
						   Oid **p_sortOperators,
						   Oid **p_collations,
						   bool **p_nullsFirst)
{
	List	   *tlist = lefttree->targetlist;
	ListCell   *i;
	int			numsortkeys;
	AttrNumber *sortColIdx;
	Oid		   *sortOperators;
	Oid		   *collations;
	bool	   *nullsFirst;

	/*
	 * 最多需要 list_length(pathkeys) 个排序列；可能更少
	 */
	numsortkeys = list_length(pathkeys);
	sortColIdx = (AttrNumber *) palloc(numsortkeys * sizeof(AttrNumber));
	sortOperators = (Oid *) palloc(numsortkeys * sizeof(Oid));
	collations = (Oid *) palloc(numsortkeys * sizeof(Oid));
	nullsFirst = (bool *) palloc(numsortkeys * sizeof(bool));

	numsortkeys = 0;

	foreach(i, pathkeys)
	{
		PathKey    *pathkey = (PathKey *) lfirst(i);
		EquivalenceClass *ec = pathkey->pk_eclass;
		EquivalenceMember *em;
		TargetEntry *tle = NULL;
		Oid			pk_datatype = InvalidOid;
		Oid			sortop;
		ListCell   *j;

		if (ec->ec_has_volatile)
		{
			/*
			 * 如果 pathkey 的 EquivalenceClass 是易变的，那么它必定来自 ORDER BY
			 * 子句，且必须将其匹配到同一个目标列表项。
			 */
			if (ec->ec_sortref == 0)	/* 不可能发生 */
				elog(ERROR, "volatile EquivalenceClass has no sortref");
			tle = get_sortgroupref_tle(ec->ec_sortref, tlist);
			Assert(tle);
			Assert(list_length(ec->ec_members) == 1);
			pk_datatype = ((EquivalenceMember *) linitial(ec->ec_members))->em_datatype;
		}
		else if (reqColIdx != NULL)
		{
			/*
			 * 如果给定了要匹配的排序列号，则只考虑该位置上的单个 TLE。可能不存在
			 * 这样的 TLE，此时继续向下执行并生成一个 resjunk TargetEntry（假设父计划
			 * 中也发生了同样情况）。如果存在 TLE 但不匹配该 pathkey 的 EC，我们也做
			 * 同样处理；这可能是错误的，但留给调用方去报告不匹配。
			 */
			tle = get_tle_by_resno(tlist, reqColIdx[numsortkeys]);
			if (tle)
			{
				em = find_ec_member_matching_expr(ec, tle->expr, relids);
				if (em)
				{
					/* 在 tlist 的正确位置找到表达式 */
					pk_datatype = em->em_datatype;
				}
				else
					tle = NULL;
			}
		}
		else
		{
			/*
			 * 否则，可以按该 pathkey 的 EquivalenceClass 中列出的任何非常量表达式
			 * 进行排序。目前取在 EC 中找到的第一个 tlist 项。如果没有匹配项，则使用
			 * 输入 Var 中的第一个 EC 成员表达式生成一个 resjunk 项。
			 *
			 * XXX 如果有多个选择，有没有办法判断哪一个执行代价最低？（例如，int4lt
			 * 的执行代价可能比 numericlt 低得多，但两者可能出现在同一个等价类中...）
			 * 不清楚在实践中是否真的会遇到值得关注的选项，因此可能无关紧要。
			 */
			foreach(j, tlist)
			{
				tle = (TargetEntry *) lfirst(j);
				em = find_ec_member_matching_expr(ec, tle->expr, relids);
				if (em)
				{
					/* 在 tlist 中已找到表达式 */
					pk_datatype = em->em_datatype;
					break;
				}
				tle = NULL;
			}
		}

		if (!tle)
		{
			/*
			 * 没有匹配的 tlist 项；查找可计算的表达式。
			 */
			em = find_computable_ec_member(NULL, ec, tlist, relids, false);
			if (!em)
				elog(ERROR, "could not find pathkey item to sort");
			pk_datatype = em->em_datatype;

			/*
			 * 是否需要插入 Result 节点？
			 */
			if (!adjust_tlist_in_place &&
				!is_projection_capable_plan(lefttree))
			{
				/* 需要副本，以免下文修改输入节点的 tlist */
				tlist = copyObject(tlist);
				lefttree = inject_projection_plan(lefttree, tlist,
												  lefttree->parallel_safe);
			}

			/* 无需再次测试 is_projection_capable_plan */
			adjust_tlist_in_place = true;

			/*
			 * 向输入节点的 tlist 添加 resjunk 项
			 */
			tle = makeTargetEntry(copyObject(em->em_expr),
								  list_length(tlist) + 1,
								  NULL,
								  true);
			tlist = lappend(tlist, tle);
			lefttree->targetlist = tlist;	/* 以防之前为 NIL */
		}

		/*
		 * 从 PathKey 略微抽象的表示中查找正确的排序操作符。
		 */
		sortop = get_opfamily_member_for_cmptype(pathkey->pk_opfamily,
												 pk_datatype,
												 pk_datatype,
												 pathkey->pk_cmptype);
		if (!OidIsValid(sortop))	/* 不应发生 */
			elog(ERROR, "missing operator %d(%u,%u) in opfamily %u",
				 pathkey->pk_cmptype, pk_datatype, pk_datatype,
				 pathkey->pk_opfamily);

		/* 将该列添加到排序数组 */
		sortColIdx[numsortkeys] = tle->resno;
		sortOperators[numsortkeys] = sortop;
		collations[numsortkeys] = ec->ec_collation;
		nullsFirst[numsortkeys] = pathkey->pk_nulls_first;
		numsortkeys++;
	}

	/* 返回结果 */
	*p_numsortkeys = numsortkeys;
	*p_sortColIdx = sortColIdx;
	*p_sortOperators = sortOperators;
	*p_collations = collations;
	*p_nullsFirst = nullsFirst;

	return lefttree;
}

/*
 * make_sort_from_pathkeys
 * 	  创建排序计划以按给定 pathkeys 排序
 *
 * 	  'lefttree' 是产生输入元组的节点
 * 	  'pathkeys' 是结果所要遵循的排序 pathkey 列表
 * 	  'relids' 是 prepare_sort_from_pathkeys() 所需的关系集合
 */
static Sort *
make_sort_from_pathkeys(Plan *lefttree, List *pathkeys, Relids relids)
{
	int			numsortkeys;
	AttrNumber *sortColIdx;
	Oid		   *sortOperators;
	Oid		   *collations;
	bool	   *nullsFirst;

	/* 计算排序列信息，并根据需要调整 lefttree */
	lefttree = prepare_sort_from_pathkeys(lefttree, pathkeys,
										  relids,
										  NULL,
										  false,
										  &numsortkeys,
										  &sortColIdx,
										  &sortOperators,
										  &collations,
										  &nullsFirst);

	/* 现在构建 Sort 节点 */
	return make_sort(lefttree, numsortkeys,
					 sortColIdx, sortOperators,
					 collations, nullsFirst);
}

/*
 * make_incrementalsort_from_pathkeys
 * 	  创建排序计划以按给定 pathkeys 排序
 *
 * 	  'lefttree' 是产生输入元组的节点
 * 	  'pathkeys' 是结果所要遵循的排序 pathkey 列表
 * 	  'relids' 是 prepare_sort_from_pathkeys() 所需的关系集合
 * 	  'nPresortedCols' 是输入元组中已预排序的列数
 */
static IncrementalSort *
make_incrementalsort_from_pathkeys(Plan *lefttree, List *pathkeys,
								   Relids relids, int nPresortedCols)
{
	int			numsortkeys;
	AttrNumber *sortColIdx;
	Oid		   *sortOperators;
	Oid		   *collations;
	bool	   *nullsFirst;

	/* 计算排序列信息，并根据需要调整 lefttree */
	lefttree = prepare_sort_from_pathkeys(lefttree, pathkeys,
										  relids,
										  NULL,
										  false,
										  &numsortkeys,
										  &sortColIdx,
										  &sortOperators,
										  &collations,
										  &nullsFirst);

	/* 现在构建 Sort 节点 */
	return make_incrementalsort(lefttree, numsortkeys, nPresortedCols,
								sortColIdx, sortOperators,
								collations, nullsFirst);
}

/*
 * make_sort_from_sortclauses
 * 	  创建排序计划以按给定 sortclauses 排序
 *
 * 	  'sortcls' 是 SortGroupClause 列表
 * 	  'lefttree' 是产生输入元组的节点
 */
Sort *
make_sort_from_sortclauses(List *sortcls, Plan *lefttree)
{
	List	   *sub_tlist = lefttree->targetlist;
	ListCell   *l;
	int			numsortkeys;
	AttrNumber *sortColIdx;
	Oid		   *sortOperators;
	Oid		   *collations;
	bool	   *nullsFirst;

	/* 将列表形式的表示转换为执行器所需的数组 */
	numsortkeys = list_length(sortcls);
	sortColIdx = (AttrNumber *) palloc(numsortkeys * sizeof(AttrNumber));
	sortOperators = (Oid *) palloc(numsortkeys * sizeof(Oid));
	collations = (Oid *) palloc(numsortkeys * sizeof(Oid));
	nullsFirst = (bool *) palloc(numsortkeys * sizeof(bool));

	numsortkeys = 0;
	foreach(l, sortcls)
	{
		SortGroupClause *sortcl = (SortGroupClause *) lfirst(l);
		TargetEntry *tle = get_sortgroupclause_tle(sortcl, sub_tlist);

		sortColIdx[numsortkeys] = tle->resno;
		sortOperators[numsortkeys] = sortcl->sortop;
		collations[numsortkeys] = exprCollation((Node *) tle->expr);
		nullsFirst[numsortkeys] = sortcl->nulls_first;
		numsortkeys++;
	}

	return make_sort(lefttree, numsortkeys,
					 sortColIdx, sortOperators,
					 collations, nullsFirst);
}

/*
 * make_sort_from_groupcols
 * 	  创建排序计划以按分组列排序
 *
 * 'groupcls' 是 SortGroupClause 列表
 * 'grpColIdx' 给出要使用的列号
 *
 * 这看起来似乎可以与 make_sort_from_sortclauses 合并，但目前我们*必须*使用
 * grpColIdx[] 数组来定位排序列，因为子计划的 tlist 并未标记适用于分组节点
 * 的 ressortgroupref 信息。因此，仅从 SortGroupClause 条目中使用排序顺序
 * 信息。
 */
static Sort *
make_sort_from_groupcols(List *groupcls,
						 AttrNumber *grpColIdx,
						 Plan *lefttree)
{
	List	   *sub_tlist = lefttree->targetlist;
	ListCell   *l;
	int			numsortkeys;
	AttrNumber *sortColIdx;
	Oid		   *sortOperators;
	Oid		   *collations;
	bool	   *nullsFirst;

	/* 将列表形式的表示转换为执行器所需的数组 */
	numsortkeys = list_length(groupcls);
	sortColIdx = (AttrNumber *) palloc(numsortkeys * sizeof(AttrNumber));
	sortOperators = (Oid *) palloc(numsortkeys * sizeof(Oid));
	collations = (Oid *) palloc(numsortkeys * sizeof(Oid));
	nullsFirst = (bool *) palloc(numsortkeys * sizeof(bool));

	numsortkeys = 0;
	foreach(l, groupcls)
	{
		SortGroupClause *grpcl = (SortGroupClause *) lfirst(l);
		TargetEntry *tle = get_tle_by_resno(sub_tlist, grpColIdx[numsortkeys]);

		if (!tle)
			elog(ERROR, "could not retrieve tle for sort-from-groupcols");

		sortColIdx[numsortkeys] = tle->resno;
		sortOperators[numsortkeys] = grpcl->sortop;
		collations[numsortkeys] = exprCollation((Node *) tle->expr);
		nullsFirst[numsortkeys] = grpcl->nulls_first;
		numsortkeys++;
	}

	return make_sort(lefttree, numsortkeys,
					 sortColIdx, sortOperators,
					 collations, nullsFirst);
}

static Material *
make_material(Plan *lefttree)
{
	Material   *node = makeNode(Material);
	Plan	   *plan = &node->plan;

	plan->targetlist = lefttree->targetlist;
	plan->qual = NIL;
	plan->lefttree = lefttree;
	plan->righttree = NULL;

	return node;
}

/*
 * materialize_finished_plan：在已完成的计划顶部粘贴一个 Material 节点
 *
 * 有几处地方我们想在 create_plan() 完成后附加一个 Material 节点，而没有
 * 对应的 MaterialPath 路径。那些地方也许某天应重构为在 Path 表示上执行此
 * 操作，但目前还不值得费这个劲。
 */
Plan *
materialize_finished_plan(Plan *subplan)
{
	Plan	   *matplan;
	Path		matpath;		/* 用于 cost_material 的哑变量 */
	Cost		initplan_cost;
	bool		unsafe_initplans;

	matplan = (Plan *) make_material(subplan);

	/*
	 * XXX 糟糕的权宜之计：如果子计划上附加了任何 InitPlan，则将它们上移到
	 * Material 节点，因为该节点现在实际上是其查询层级的顶层计划节点。这可防止
	 * 在 SS_finalize_plan() 中失败，原因见该函数的注释。
	 */
	matplan->initPlan = subplan->initPlan;
	subplan->initPlan = NIL;

	/* 同时移动 InitPlan 的代价增量 */
	SS_compute_initplan_cost(matplan->initPlan,
							 &initplan_cost, &unsafe_initplans);
	subplan->startup_cost -= initplan_cost;
	subplan->total_cost -= initplan_cost;

	/* 设置代价数据 */
	cost_material(&matpath,
				  enable_material,
				  subplan->disabled_nodes,
				  subplan->startup_cost,
				  subplan->total_cost,
				  subplan->plan_rows,
				  subplan->plan_width);
	matplan->disabled_nodes = subplan->disabled_nodes;
	matplan->startup_cost = matpath.startup_cost + initplan_cost;
	matplan->total_cost = matpath.total_cost + initplan_cost;
	matplan->plan_rows = subplan->plan_rows;
	matplan->plan_width = subplan->plan_width;
	matplan->parallel_aware = false;
	matplan->parallel_safe = subplan->parallel_safe;

	return matplan;
}

static Memoize *
make_memoize(Plan *lefttree, Oid *hashoperators, Oid *collations,
			 List *param_exprs, bool singlerow, bool binary_mode,
			 uint32 est_entries, Bitmapset *keyparamids,
			 Cardinality est_calls, Cardinality est_unique_keys,
			 double est_hit_ratio)
{
	Memoize    *node = makeNode(Memoize);
	Plan	   *plan = &node->plan;

	plan->targetlist = lefttree->targetlist;
	plan->qual = NIL;
	plan->lefttree = lefttree;
	plan->righttree = NULL;

	node->numKeys = list_length(param_exprs);
	node->hashOperators = hashoperators;
	node->collations = collations;
	node->param_exprs = param_exprs;
	node->singlerow = singlerow;
	node->binary_mode = binary_mode;
	node->est_entries = est_entries;
	node->keyparamids = keyparamids;
	node->est_calls = est_calls;
	node->est_unique_keys = est_unique_keys;
	node->est_hit_ratio = est_hit_ratio;

	return node;
}

Agg *
make_agg(List *tlist, List *qual,
		 AggStrategy aggstrategy, AggSplit aggsplit,
		 int numGroupCols, AttrNumber *grpColIdx, Oid *grpOperators, Oid *grpCollations,
		 List *groupingSets, List *chain, Cardinality numGroups,
		 Size transitionSpace, Plan *lefttree)
{
	Agg		   *node = makeNode(Agg);
	Plan	   *plan = &node->plan;

	node->aggstrategy = aggstrategy;
	node->aggsplit = aggsplit;
	node->numCols = numGroupCols;
	node->grpColIdx = grpColIdx;
	node->grpOperators = grpOperators;
	node->grpCollations = grpCollations;
	node->numGroups = numGroups;
	node->transitionSpace = transitionSpace;
	node->aggParams = NULL;		/* SS_finalize_plan() 将填充此字段 */
	node->groupingSets = groupingSets;
	node->chain = chain;

	plan->qual = qual;
	plan->targetlist = tlist;
	plan->lefttree = lefttree;
	plan->righttree = NULL;

	return node;
}

static WindowAgg *
make_windowagg(List *tlist, WindowClause *wc,
			   int partNumCols, AttrNumber *partColIdx, Oid *partOperators, Oid *partCollations,
			   int ordNumCols, AttrNumber *ordColIdx, Oid *ordOperators, Oid *ordCollations,
			   List *runCondition, List *qual, bool topWindow, Plan *lefttree)
{
	WindowAgg  *node = makeNode(WindowAgg);
	Plan	   *plan = &node->plan;

	node->winname = wc->name;
	node->winref = wc->winref;
	node->partNumCols = partNumCols;
	node->partColIdx = partColIdx;
	node->partOperators = partOperators;
	node->partCollations = partCollations;
	node->ordNumCols = ordNumCols;
	node->ordColIdx = ordColIdx;
	node->ordOperators = ordOperators;
	node->ordCollations = ordCollations;
	node->frameOptions = wc->frameOptions;
	node->startOffset = wc->startOffset;
	node->endOffset = wc->endOffset;
	node->runCondition = runCondition;
	/* 上述字段用于 EXPLAIN 的副本 */
	node->runConditionOrig = runCondition;
	node->startInRangeFunc = wc->startInRangeFunc;
	node->endInRangeFunc = wc->endInRangeFunc;
	node->inRangeColl = wc->inRangeColl;
	node->inRangeAsc = wc->inRangeAsc;
	node->inRangeNullsFirst = wc->inRangeNullsFirst;
	node->topWindow = topWindow;

	plan->targetlist = tlist;
	plan->lefttree = lefttree;
	plan->righttree = NULL;
	plan->qual = qual;

	return node;
}

static Group *
make_group(List *tlist,
		   List *qual,
		   int numGroupCols,
		   AttrNumber *grpColIdx,
		   Oid *grpOperators,
		   Oid *grpCollations,
		   Plan *lefttree)
{
	Group	   *node = makeNode(Group);
	Plan	   *plan = &node->plan;

	node->numCols = numGroupCols;
	node->grpColIdx = grpColIdx;
	node->grpOperators = grpOperators;
	node->grpCollations = grpCollations;

	plan->qual = qual;
	plan->targetlist = tlist;
	plan->lefttree = lefttree;
	plan->righttree = NULL;

	return node;
}

/*
 * pathkeys 是 PathKey 列表，标识排序列和语义。输入计划必须已据此排序。
 *
 * relids 标识正在去重的子关系（如果有）。
 */
static Unique *
make_unique_from_pathkeys(Plan *lefttree, List *pathkeys, int numCols,
						  Relids relids)
{
	Unique	   *node = makeNode(Unique);
	Plan	   *plan = &node->plan;
	int			keyno = 0;
	AttrNumber *uniqColIdx;
	Oid		   *uniqOperators;
	Oid		   *uniqCollations;
	ListCell   *lc;

	plan->targetlist = lefttree->targetlist;
	plan->qual = NIL;
	plan->lefttree = lefttree;
	plan->righttree = NULL;

	/*
	 * 按执行器的要求，将 pathkeys 列表转换为属性索引数组和相等操作符数组。这与
	 * prepare_sort_from_pathkeys 有很多共同之处... 也许某天可以统一？
	 */
	Assert(numCols >= 0 && numCols <= list_length(pathkeys));
	uniqColIdx = palloc_array(AttrNumber, numCols);
	uniqOperators = palloc_array(Oid, numCols);
	uniqCollations = palloc_array(Oid, numCols);

	foreach(lc, pathkeys)
	{
		PathKey    *pathkey = (PathKey *) lfirst(lc);
		EquivalenceClass *ec = pathkey->pk_eclass;
		EquivalenceMember *em;
		TargetEntry *tle = NULL;
		Oid			pk_datatype = InvalidOid;
		Oid			eqop;
		ListCell   *j;

		/* 忽略超出指定列数的 pathkey */
		if (keyno >= numCols)
			break;

		if (ec->ec_has_volatile)
		{
			/*
			 * 如果 pathkey 的 EquivalenceClass 是易变的，那么它必定来自 ORDER BY
			 * 子句，且必须将其匹配到同一个目标列表项。
			 */
			if (ec->ec_sortref == 0)	/* 不可能发生 */
				elog(ERROR, "volatile EquivalenceClass has no sortref");
			tle = get_sortgroupref_tle(ec->ec_sortref, plan->targetlist);
			Assert(tle);
			Assert(list_length(ec->ec_members) == 1);
			pk_datatype = ((EquivalenceMember *) linitial(ec->ec_members))->em_datatype;
		}
		else
		{
			/*
			 * 否则，可以使用该 pathkey 的 EquivalenceClass 中列出的任何非常量表达式。
			 * 目前取在 EC 中找到的第一个 tlist 项。
			 */
			foreach(j, plan->targetlist)
			{
				tle = (TargetEntry *) lfirst(j);
				em = find_ec_member_matching_expr(ec, tle->expr, relids);
				if (em)
				{
					/* 在 tlist 中已找到表达式 */
					pk_datatype = em->em_datatype;
					break;
				}
				tle = NULL;
			}
		}

		if (!tle)
			elog(ERROR, "could not find pathkey item to sort");

		/*
		 * 从 PathKey 略微抽象的表示中查找正确的相等操作符。
		 */
		eqop = get_opfamily_member_for_cmptype(pathkey->pk_opfamily,
											   pk_datatype,
											   pk_datatype,
											   COMPARE_EQ);
		if (!OidIsValid(eqop))	/* 不应发生 */
			elog(ERROR, "missing operator %d(%u,%u) in opfamily %u",
				 COMPARE_EQ, pk_datatype, pk_datatype,
				 pathkey->pk_opfamily);

		uniqColIdx[keyno] = tle->resno;
		uniqOperators[keyno] = eqop;
		uniqCollations[keyno] = ec->ec_collation;

		keyno++;
	}

	node->numCols = numCols;
	node->uniqColIdx = uniqColIdx;
	node->uniqOperators = uniqOperators;
	node->uniqCollations = uniqCollations;

	return node;
}

static Gather *
make_gather(List *qptlist,
			List *qpqual,
			int nworkers,
			int rescan_param,
			bool single_copy,
			Plan *subplan)
{
	Gather	   *node = makeNode(Gather);
	Plan	   *plan = &node->plan;

	plan->targetlist = qptlist;
	plan->qual = qpqual;
	plan->lefttree = subplan;
	plan->righttree = NULL;
	node->num_workers = nworkers;
	node->rescan_param = rescan_param;
	node->single_copy = single_copy;
	node->invisible = false;
	node->initParam = NULL;

	return node;
}

/*
 * groupList 是 SortGroupClause 列表，标识应由 SetOp 过滤器考虑的目标列表
 * 项。如果使用 SETOP_SORTED 模式，输入计划必须已据此排序。
 */
static SetOp *
make_setop(SetOpCmd cmd, SetOpStrategy strategy,
		   List *tlist, Plan *lefttree, Plan *righttree,
		   List *groupList, Cardinality numGroups)
{
	SetOp	   *node = makeNode(SetOp);
	Plan	   *plan = &node->plan;
	int			numCols = list_length(groupList);
	int			keyno = 0;
	AttrNumber *cmpColIdx;
	Oid		   *cmpOperators;
	Oid		   *cmpCollations;
	bool	   *cmpNullsFirst;
	ListCell   *slitem;

	plan->targetlist = tlist;
	plan->qual = NIL;
	plan->lefttree = lefttree;
	plan->righttree = righttree;

	/*
	 * 按执行器的要求，将 SortGroupClause 列表转换为属性索引数组和比较操作符
	 * 数组
	 */
	cmpColIdx = palloc_array(AttrNumber, numCols);
	cmpOperators = palloc_array(Oid, numCols);
	cmpCollations = palloc_array(Oid, numCols);
	cmpNullsFirst = palloc_array(bool, numCols);

	foreach(slitem, groupList)
	{
		SortGroupClause *sortcl = (SortGroupClause *) lfirst(slitem);
		TargetEntry *tle = get_sortgroupclause_tle(sortcl, plan->targetlist);

		cmpColIdx[keyno] = tle->resno;
		if (strategy == SETOP_HASHED)
			cmpOperators[keyno] = sortcl->eqop;
		else
			cmpOperators[keyno] = sortcl->sortop;
		Assert(OidIsValid(cmpOperators[keyno]));
		cmpCollations[keyno] = exprCollation((Node *) tle->expr);
		cmpNullsFirst[keyno] = sortcl->nulls_first;
		keyno++;
	}

	node->cmd = cmd;
	node->strategy = strategy;
	node->numCols = numCols;
	node->cmpColIdx = cmpColIdx;
	node->cmpOperators = cmpOperators;
	node->cmpCollations = cmpCollations;
	node->cmpNullsFirst = cmpNullsFirst;
	node->numGroups = numGroups;

	return node;
}

/*
 * make_lockrows
 * 	  构建 LockRows 计划节点
 */
static LockRows *
make_lockrows(Plan *lefttree, List *rowMarks, int epqParam)
{
	LockRows   *node = makeNode(LockRows);
	Plan	   *plan = &node->plan;

	plan->targetlist = lefttree->targetlist;
	plan->qual = NIL;
	plan->lefttree = lefttree;
	plan->righttree = NULL;

	node->rowMarks = rowMarks;
	node->epqParam = epqParam;

	return node;
}

/*
 * make_limit
 * 	  构建 Limit 计划节点
 */
Limit *
make_limit(Plan *lefttree, Node *limitOffset, Node *limitCount,
		   LimitOption limitOption, int uniqNumCols, AttrNumber *uniqColIdx,
		   Oid *uniqOperators, Oid *uniqCollations)
{
	Limit	   *node = makeNode(Limit);
	Plan	   *plan = &node->plan;

	plan->targetlist = lefttree->targetlist;
	plan->qual = NIL;
	plan->lefttree = lefttree;
	plan->righttree = NULL;

	node->limitOffset = limitOffset;
	node->limitCount = limitCount;
	node->limitOption = limitOption;
	node->uniqNumCols = uniqNumCols;
	node->uniqColIdx = uniqColIdx;
	node->uniqOperators = uniqOperators;
	node->uniqCollations = uniqCollations;

	return node;
}

/*
 * make_gating_result
 * 	  构建一个 Result 计划节点，用于执行子计划的投影和/或应用一次性过滤
 * 	  条件（resconstantqual）
 */
static Result *
make_gating_result(List *tlist,
				   Node *resconstantqual,
				   Plan *subplan)
{
	Result	   *node = makeNode(Result);
	Plan	   *plan = &node->plan;

	Assert(subplan != NULL);

	plan->targetlist = tlist;
	plan->qual = NIL;
	plan->lefttree = subplan;
	plan->righttree = NULL;
	node->result_type = RESULT_TYPE_GATING;
	node->resconstantqual = resconstantqual;
	node->relids = NULL;

	return node;
}

/*
 * make_one_row_result
 * 	  构建一个 Result 计划节点，用于返回单行（或者如果由 resconstantqual
 * 	  定义的一次性过滤条件返回 false，则可能不返回任何行）
 *
 * 'rel' 应为此路径的 RelOptInfo。本质上，我们是说这个 Result 节点生成该
 * RelOptInfo 的所有元组。注意，在 make_gating_result() 中绝不会出现同样的
 * 考量，因为在那种情况下，元组总是来自某个下级节点。
 */
static Result *
make_one_row_result(List *tlist,
					Node *resconstantqual,
					RelOptInfo *rel)
{
	Result	   *node = makeNode(Result);
	Plan	   *plan = &node->plan;

	plan->targetlist = tlist;
	plan->qual = NIL;
	plan->lefttree = NULL;
	plan->righttree = NULL;
	node->result_type = IS_UPPER_REL(rel) ? RESULT_TYPE_UPPER :
		IS_JOIN_REL(rel) ? RESULT_TYPE_JOIN : RESULT_TYPE_SCAN;
	node->resconstantqual = resconstantqual;
	node->relids = rel->relids;

	return node;
}

/*
 * make_project_set
 * 	  构建 ProjectSet 计划节点
 */
static ProjectSet *
make_project_set(List *tlist,
				 Plan *subplan)
{
	ProjectSet *node = makeNode(ProjectSet);
	Plan	   *plan = &node->plan;

	plan->targetlist = tlist;
	plan->qual = NIL;
	plan->lefttree = subplan;
	plan->righttree = NULL;

	return node;
}

/*
 * make_modifytable
 * 	  构建 ModifyTable 计划节点
 */
static ModifyTable *
make_modifytable(PlannerInfo *root, Plan *subplan,
				 CmdType operation, bool canSetTag,
				 Index nominalRelation, Index rootRelation,
				 List *resultRelations,
				 List *updateColnosLists,
				 List *withCheckOptionLists, List *returningLists,
				 List *rowMarks, OnConflictExpr *onconflict,
				 List *mergeActionLists, List *mergeJoinConditions,
				 int epqParam)
{
	ModifyTable *node = makeNode(ModifyTable);
	bool		returning_old_or_new = false;
	bool		returning_old_or_new_valid = false;
	bool		transition_tables = false;
	bool		transition_tables_valid = false;
	List	   *fdw_private_list;
	Bitmapset  *direct_modify_plans;
	ListCell   *lc;
	int			i;

	Assert(operation == CMD_MERGE ||
		   (operation == CMD_UPDATE ?
			list_length(resultRelations) == list_length(updateColnosLists) :
			updateColnosLists == NIL));
	Assert(withCheckOptionLists == NIL ||
		   list_length(resultRelations) == list_length(withCheckOptionLists));
	Assert(returningLists == NIL ||
		   list_length(resultRelations) == list_length(returningLists));

	node->plan.lefttree = subplan;
	node->plan.righttree = NULL;
	node->plan.qual = NIL;
	/* 如需要，setrefs.c 将填充目标列表 */
	node->plan.targetlist = NIL;

	node->operation = operation;
	node->canSetTag = canSetTag;
	node->nominalRelation = nominalRelation;
	node->rootRelation = rootRelation;
	node->resultRelations = resultRelations;
	if (!onconflict)
	{
		node->onConflictAction = ONCONFLICT_NONE;
		node->onConflictLockStrength = LCS_NONE;
		node->onConflictSet = NIL;
		node->onConflictCols = NIL;
		node->onConflictWhere = NULL;
		node->arbiterIndexes = NIL;
		node->exclRelRTI = 0;
		node->exclRelTlist = NIL;
	}
	else
	{
		node->onConflictAction = onconflict->action;

		/* ON CONFLICT DO SELECT [FOR UPDATE/SHARE] 的锁强度 */
		node->onConflictLockStrength = onconflict->lockStrength;

		/*
		 * 此处将 ON CONFLICT UPDATE 的 tlist（如果有）转换为具有连续 resno 的
		 * 执行器约定。实际的目标列号保存在 node->onConflictCols 中。（这本可以
		 * 更早完成，但似乎没有必要。）
		 */
		node->onConflictSet = onconflict->onConflictSet;
		node->onConflictCols =
			extract_update_targetlist_colnos(node->onConflictSet);
		node->onConflictWhere = onconflict->onConflictWhere;

		/*
		 * 如果提供了一组唯一索引推断元素（INSERT...ON CONFLICT "推断规范"），
		 * 则推断合适的唯一索引（如果没有可用索引则抛出错误）。
		 */
		node->arbiterIndexes = infer_arbiter_indexes(root);

		node->exclRelRTI = onconflict->exclRelIndex;
		node->exclRelTlist = onconflict->exclRelTlist;
	}
	node->updateColnosLists = updateColnosLists;
	node->withCheckOptionLists = withCheckOptionLists;
	node->returningOldAlias = root->parse->returningOldAlias;
	node->returningNewAlias = root->parse->returningNewAlias;
	node->returningLists = returningLists;
	node->rowMarks = rowMarks;
	node->mergeActionLists = mergeActionLists;
	node->mergeJoinConditions = mergeJoinConditions;
	node->epqParam = epqParam;

	/*
	 * 对于每个作为外部表的结果关系，允许 FDW 构建私有计划数据，并将它们全部
	 * 累积到一个列表中。
	 */
	fdw_private_list = NIL;
	direct_modify_plans = NULL;
	i = 0;
	foreach(lc, resultRelations)
	{
		Index		rti = lfirst_int(lc);
		FdwRoutine *fdwroutine;
		List	   *fdw_private;
		bool		direct_modify;

		/*
		 * 如果可能，我们希望从该表的 RelOptInfo 获取 FdwRoutine。但有时没有
		 * RelOptInfo，必须费些周折来获取。（在 INSERT 中，目标关系不会被扫描，
		 * 因此不是基关系；此外对于可更新视图也存在目标关系不是基关系的边缘情况。）
		 */
		if (rti < root->simple_rel_array_size &&
			root->simple_rel_array[rti] != NULL)
		{
			RelOptInfo *resultRel = root->simple_rel_array[rti];

			fdwroutine = resultRel->fdwroutine;
		}
		else
		{
			RangeTblEntry *rte = planner_rt_fetch(rti, root);

			if (rte->rtekind == RTE_RELATION &&
				rte->relkind == RELKIND_FOREIGN_TABLE)
			{
				/* 检查对外部表的访问是否受限 */
				if (unlikely((restrict_nonsystem_relation_kind & RESTRICT_RELKIND_FOREIGN_TABLE) != 0))
				{
					/* 不得存在内置外部表 */
					Assert(rte->relid >= FirstNormalObjectId);
					ereport(ERROR,
							(errcode(ERRCODE_OBJECT_NOT_IN_PREREQUISITE_STATE),
							 errmsg("access to non-system foreign table is restricted")));
				}

				fdwroutine = GetFdwRoutineByRelId(rte->relid);
			}
			else
				fdwroutine = NULL;
		}

		/*
		 * 当前不支持对外部表执行 MERGE。当查询中提及的表本身是外部表时我们已检查
		 * 过这一点；但如果分区表包含外部表作为分区，仍可能到达此处。现在就禁止它，
		 * 以免稍后出现更难看的错误消息。
		 */
		if (operation == CMD_MERGE && fdwroutine != NULL)
		{
			RangeTblEntry *rte = planner_rt_fetch(rti, root);

			ereport(ERROR,
					errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
					errmsg("cannot execute MERGE on relation \"%s\"",
						   get_rel_name(rte->relid)),
					errdetail_relkind_not_supported(rte->relkind));
		}

		/*
		 * 如果满足以下条件，则尝试直接修改外部表：(1) FDW 提供了所需的回调
		 * 函数，且 (2) 不存在需要对每个修改行执行的本地结构：外部表上的行级
		 * 触发器、存储生成列、来自父视图的 WITH CHECK OPTION、RETURNING 列表中
		 * 返回 OLD/NEW 的 Var，或命名关系上的过渡表。
		 */
		direct_modify = false;
		if (fdwroutine != NULL &&
			fdwroutine->PlanDirectModify != NULL &&
			fdwroutine->BeginDirectModify != NULL &&
			fdwroutine->IterateDirectModify != NULL &&
			fdwroutine->EndDirectModify != NULL &&
			withCheckOptionLists == NIL &&
			!has_row_triggers(root, rti, operation) &&
			!has_stored_generated_columns(root, rti))
		{
			/*
			 * 对于所有结果关系，returning_old_or_new 和 transition_tables 分别是
			 * 相同的
			 */
			if (!returning_old_or_new_valid)
			{
				returning_old_or_new =
					contain_vars_returning_old_or_new((Node *)
													  root->parse->returningList);
				returning_old_or_new_valid = true;
			}
			if (!returning_old_or_new)
			{
				if (!transition_tables_valid)
				{
					transition_tables = has_transition_tables(root,
															  nominalRelation,
															  operation);
					transition_tables_valid = true;
				}
				if (!transition_tables)
					direct_modify = fdwroutine->PlanDirectModify(root, node,
																 rti, i);
			}
		}
		if (direct_modify)
			direct_modify_plans = bms_add_member(direct_modify_plans, i);

		if (!direct_modify &&
			fdwroutine != NULL &&
			fdwroutine->PlanForeignModify != NULL)
			fdw_private = fdwroutine->PlanForeignModify(root, node, rti, i);
		else
			fdw_private = NIL;
		fdw_private_list = lappend(fdw_private_list, fdw_private);
		i++;
	}
	node->fdwPrivLists = fdw_private_list;
	node->fdwDirectModifyPlans = direct_modify_plans;

	return node;
}

/*
 * is_projection_capable_path
 * 		检查给定 Path 节点是否能够执行投影。
 */
bool
is_projection_capable_path(Path *path)
{
	/* 大多数计划类型都能执行投影，因此只需列出不能执行的类型 */
	switch (path->pathtype)
	{
		case T_Hash:
		case T_Material:
		case T_Memoize:
		case T_Sort:
		case T_IncrementalSort:
		case T_Unique:
		case T_SetOp:
		case T_LockRows:
		case T_Limit:
		case T_ModifyTable:
		case T_MergeAppend:
		case T_RecursiveUnion:
			return false;
		case T_CustomScan:
			if (castNode(CustomPath, path)->flags & CUSTOMPATH_SUPPORT_PROJECTION)
				return true;
			return false;
		case T_Append:

			/*
			 * Append 不能执行投影，但如果用 AppendPath 表示哑路径，实际生成的将是
			 * 可以执行投影的 Result。
			 */
			return IS_DUMMY_APPEND(path);
		case T_ProjectSet:

			/*
			 * 尽管 ProjectSet 肯定能执行投影，这里仍返回 "no"，因为不希望规划器随意
			 * 将其 tlist 替换为其他内容；SRF 必须留在顶层。此限制以后可能会放宽。
			 */
			return false;
		default:
			break;
	}
	return true;
}

/*
 * is_projection_capable_plan
 * 		检查给定 Plan 节点是否能够执行投影。
 */
bool
is_projection_capable_plan(Plan *plan)
{
	/* 大多数计划类型都能执行投影，因此只需列出不能执行的类型 */
	switch (nodeTag(plan))
	{
		case T_Hash:
		case T_Material:
		case T_Memoize:
		case T_Sort:
		case T_Unique:
		case T_SetOp:
		case T_LockRows:
		case T_Limit:
		case T_ModifyTable:
		case T_Append:
		case T_MergeAppend:
		case T_RecursiveUnion:
			return false;
		case T_CustomScan:
			if (((CustomScan *) plan)->flags & CUSTOMPATH_SUPPORT_PROJECTION)
				return true;
			return false;
		case T_ProjectSet:

			/*
			 * 尽管 ProjectSet 肯定能执行投影，这里仍返回 "no"，因为不希望规划器随意
			 * 将其 tlist 替换为其他内容；SRF 必须留在顶层。此限制以后可能会放宽。
			 */
			return false;
		default:
			break;
	}
	return true;
}
