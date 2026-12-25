/*-------------------------------------------------------------------------
 *
 * prepjointree.c
 * 	  子查询与连接树操作的规划器预处理。
 *
 * 注意：调用这些操作的预期顺序为：
 * 		preprocess_relation_rtes
 * 		replace_empty_jointree
 * 		pull_up_sublinks
 * 		preprocess_function_rtes
 * 		pull_up_subqueries
 * 		flatten_simple_union_all
 * 		执行表达式预处理（包括扁平化 JOIN 别名变量）
 * 		reduce_outer_joins
 * 		remove_useless_result_rtes
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/prep/prepjointree.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/table.h"
#include "catalog/pg_type.h"
#include "funcapi.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/multibitmapset.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/clauses.h"
#include "optimizer/optimizer.h"
#include "optimizer/placeholder.h"
#include "optimizer/plancat.h"
#include "optimizer/prep.h"
#include "optimizer/subselect.h"
#include "optimizer/tlist.h"
#include "parser/parse_relation.h"
#include "parser/parsetree.h"
#include "rewrite/rewriteHandler.h"
#include "rewrite/rewriteManip.h"
#include "utils/rel.h"


typedef struct nullingrel_info
{
	/*
	 * 对于每个叶子 RTE，nullingrels[rti] 是可能使该 RTE 置空的外连接的 relid 集合。
	 */
	Relids	   *nullingrels;
	/* 范围表长度（nullingrels[] 中的最大下标） */
	int			rtlength;		/* 仅用于断言检查 */
} nullingrel_info;

/* 用于为标识目的而包装表达式的选项 */
typedef enum ReplaceWrapOption
{
	REPLACE_WRAP_NONE,			/* 没有表达式需要包装 */
	REPLACE_WRAP_ALL,			/* 所有表达式都需要包装 */
	REPLACE_WRAP_VARFREE,		/* 不含变量的表达式需要被包装 */
} ReplaceWrapOption;

typedef struct pullup_replace_vars_context
{
	PlannerInfo *root;
	List	   *targetlist;		/* 正在被上拉的子查询的目标列表 */
	RangeTblEntry *target_rte;	/* 子查询的 RTE */
	int			result_relation;	/* 结果关系在重写后查询中的下标 */
	Relids		relids;			/* 子查询内的 relid（按上拉后的编号；仅当 target_rte->lateral 为真时设置） */
	nullingrel_info *nullinfo;	/* 每个 RTE 的 nullingrel 信息（仅当 target_rte->lateral 为真时设置） */
	bool	   *outer_hasSubLinks;	/* -> 外层查询的 hasSubLinks */
	int			varno;			/* 子查询的 varno */
	ReplaceWrapOption wrap_option;	/* 是否需要将某些输出包装为 PHV？ */
	Node	  **rv_cache;		/* 带有 PHV 的结果的缓存 */
} pullup_replace_vars_context;

typedef struct reduce_outer_joins_pass1_state
{
	Relids		relids;			/* 此子树内的基关系 relid 集合 */
	bool		contains_outer; /* 子树是否包含外连接？ */
	Relids		nullable_rels;	/* 在此子树内可置空的基关系 relid 集合 */
	List	   *sub_states;		/* 子树各组件的状态列表 */
} reduce_outer_joins_pass1_state;

typedef struct reduce_outer_joins_pass2_state
{
	Relids		inner_reduced;	/* 被化简为普通内连接的外连接（OJ）relid 集合 */
	List	   *partial_reduced;	/* 被部分化简的 FULL 连接列表 */
	Relids		anti_reduced;	/* 被化简为反连接的外连接（OJ）relid 集合 */
} reduce_outer_joins_pass2_state;

typedef struct reduce_outer_joins_partial_state
{
	int			full_join_rti;	/* 曾为 FULL 连接的范围表（RT）下标 */
	Relids		unreduced_side; /* 其仍可置空一侧的 relid 集合 */
} reduce_outer_joins_partial_state;

static Query *expand_virtual_generated_columns(PlannerInfo *root, Query *parse,
											   RangeTblEntry *rte, int rt_index,
											   Relation relation);
static Node *pull_up_sublinks_jointree_recurse(PlannerInfo *root, Node *jtnode,
											   Relids *relids);
static Node *pull_up_sublinks_qual_recurse(PlannerInfo *root, Node *node,
										   Node **jtlink1, Relids available_rels1,
										   Node **jtlink2, Relids available_rels2);
static Node *pull_up_subqueries_recurse(PlannerInfo *root, Node *jtnode,
										JoinExpr *lowest_outer_join,
										AppendRelInfo *containing_appendrel);
static Node *pull_up_simple_subquery(PlannerInfo *root, Node *jtnode,
									 RangeTblEntry *rte,
									 JoinExpr *lowest_outer_join,
									 AppendRelInfo *containing_appendrel);
static Node *pull_up_simple_union_all(PlannerInfo *root, Node *jtnode,
									  RangeTblEntry *rte);
static void pull_up_union_leaf_queries(Node *setOp, PlannerInfo *root,
									   int parentRTindex, Query *setOpQuery,
									   int childRToffset);
static void make_setop_translation_list(Query *query, int newvarno,
										AppendRelInfo *appinfo);
static bool is_simple_subquery(PlannerInfo *root, Query *subquery,
							   RangeTblEntry *rte,
							   JoinExpr *lowest_outer_join);
static Node *pull_up_simple_values(PlannerInfo *root, Node *jtnode,
								   RangeTblEntry *rte);
static bool is_simple_values(PlannerInfo *root, RangeTblEntry *rte);
static Node *pull_up_constant_function(PlannerInfo *root, Node *jtnode,
									   RangeTblEntry *rte,
									   AppendRelInfo *containing_appendrel);
static bool is_simple_union_all(Query *subquery);
static bool is_simple_union_all_recurse(Node *setOp, Query *setOpQuery,
										List *colTypes);
static bool is_safe_append_member(Query *subquery);
static bool jointree_contains_lateral_outer_refs(PlannerInfo *root,
												 Node *jtnode, bool restricted,
												 Relids safe_upper_varnos);
static void perform_pullup_replace_vars(PlannerInfo *root,
										pullup_replace_vars_context *rvcontext,
										AppendRelInfo *containing_appendrel);
static void replace_vars_in_jointree(Node *jtnode,
									 pullup_replace_vars_context *context);
static Node *pullup_replace_vars(Node *expr,
								 pullup_replace_vars_context *context);
static Node *pullup_replace_vars_callback(const Var *var,
										  replace_rte_variables_context *context);
static Query *pullup_replace_vars_subquery(Query *query,
										   pullup_replace_vars_context *context);
static reduce_outer_joins_pass1_state *reduce_outer_joins_pass1(Node *jtnode);
static void reduce_outer_joins_pass2(Node *jtnode,
									 reduce_outer_joins_pass1_state *state1,
									 reduce_outer_joins_pass2_state *state2,
									 PlannerInfo *root,
									 Relids nonnullable_rels,
									 List *forced_null_vars);
static void report_reduced_full_join(reduce_outer_joins_pass2_state *state2,
									 int rtindex, Relids relids);
static void remove_redundant_nullability_quals(Node *jtnode,
											   Relids antijoins);
static Node *strip_redundant_nullability_quals(Node *quals, Relids antijoins);
static bool has_notnull_forced_var(PlannerInfo *root, List *forced_null_vars,
								   reduce_outer_joins_pass1_state *right_state);
static Node *remove_useless_results_recurse(PlannerInfo *root, Node *jtnode,
											Relids baserels,
											Node **parent_quals,
											Relids *dropped_outer_joins);
static int	get_result_relid(PlannerInfo *root, Node *jtnode);
static void remove_result_refs(PlannerInfo *root, int varno, Node *newjtloc);
static bool find_dependent_phvs(PlannerInfo *root, int varno, Relids baserels);
static bool find_dependent_phvs_in_jointree(PlannerInfo *root,
											Node *node, int varno,
											Relids baserels);
static void substitute_phv_relids(Node *node,
								  int varno, Relids subrelids);
static void fix_append_rel_relids(PlannerInfo *root, int varno,
								  Relids subrelids);
static Node *find_jointree_node_for_rel(Node *jtnode, int relid);
static nullingrel_info *get_nullingrels(Query *parse);
static void get_nullingrels_recurse(Node *jtnode, Relids upper_nullingrels,
									nullingrel_info *info);


/*
 * transform_MERGE_to_join
 * 		替换 MERGE 的连接树，以将目标关系也包含进来。
 */
void
transform_MERGE_to_join(Query *parse)
{
	RangeTblEntry *joinrte;
	JoinExpr   *joinexpr;
	bool		have_action[NUM_MERGE_MATCH_KINDS];
	JoinType	jointype;
	int			joinrti;
	List	   *vars;
	RangeTblRef *rtr;
	FromExpr   *target;
	Node	   *source;
	int			sourcerti;

	if (parse->commandType != CMD_MERGE)
		return;

	/* XXX 可能是多余/有误的 */
	vars = NIL;

	/*
	 * 确定需要哪种类型的连接。如果存在任何 WHEN NOT MATCHED BY SOURCE/TARGET
	 * 动作，则需要外连接，以便处理来自源关系和/或目标关系的所有未匹配元组。
	 * 否则，可以使用内连接。
	 */
	have_action[MERGE_WHEN_MATCHED] = false;
	have_action[MERGE_WHEN_NOT_MATCHED_BY_SOURCE] = false;
	have_action[MERGE_WHEN_NOT_MATCHED_BY_TARGET] = false;

	foreach_node(MergeAction, action, parse->mergeActionList)
	{
		if (action->commandType != CMD_NOTHING)
			have_action[action->matchKind] = true;
	}

	if (have_action[MERGE_WHEN_NOT_MATCHED_BY_SOURCE] &&
		have_action[MERGE_WHEN_NOT_MATCHED_BY_TARGET])
		jointype = JOIN_FULL;
	else if (have_action[MERGE_WHEN_NOT_MATCHED_BY_SOURCE])
		jointype = JOIN_LEFT;
	else if (have_action[MERGE_WHEN_NOT_MATCHED_BY_TARGET])
		jointype = JOIN_RIGHT;
	else
		jointype = JOIN_INNER;

	/* 构造一个要使用的连接 RTE。 */
	joinrte = makeNode(RangeTblEntry);
	joinrte->rtekind = RTE_JOIN;
	joinrte->jointype = jointype;
	joinrte->joinmergedcols = 0;
	joinrte->joinaliasvars = vars;
	joinrte->joinleftcols = NIL;	/* MERGE 不允许 JOIN USING */
	joinrte->joinrightcols = NIL;	/* ditto */
	joinrte->join_using_alias = NULL;

	joinrte->alias = NULL;
	joinrte->eref = makeAlias("*MERGE*", NIL);
	joinrte->lateral = false;
	joinrte->inh = false;
	joinrte->inFromCl = true;

	/*
	 * 将构造好的 RTE 添加到 pstate 的范围表列表中，以便获知其下标。
	 */
	parse->rtable = lappend(parse->rtable, joinrte);
	joinrti = list_length(parse->rtable);

	/*
	 * 在目标关系与源关系之间创建 JOIN。
	 *
	 * 这里的目标关系由 parse->mergeTargetRelation 标识。对于普通表，它等于
	 * parse->resultRelation；但对于可触发更新的视图，它是我们需要从中提取
	 * 数据的展开视图子查询。
	 *
	 * 源关系位于 parse->jointree->fromlist 中，但 parse->jointree->quals
	 * 中的任何过滤条件都是针对目标关系的约束（如果目标关系是可自动更新视图）。
	 */
	/* 目标关系，及其过滤条件 */
	rtr = makeNode(RangeTblRef);
	rtr->rtindex = parse->mergeTargetRelation;
	target = makeFromExpr(list_make1(rtr), parse->jointree->quals);

	/* 源关系（预期恰好有一个 -- 参见 transformMergeStmt()） */
	Assert(list_length(parse->jointree->fromlist) == 1);
	source = linitial(parse->jointree->fromlist);

	/*
	 * 源关系的下标（预期为 RangeTblRef 或 JoinExpr -- 参见
	 * transformFromClauseItem()）。
	 */
	if (IsA(source, RangeTblRef))
		sourcerti = ((RangeTblRef *) source)->rtindex;
	else if (IsA(source, JoinExpr))
		sourcerti = ((JoinExpr *) source)->rtindex;
	else
	{
		elog(ERROR, "unrecognized source node type: %d",
			 (int) nodeTag(source));
		sourcerti = 0;			/* 让编译器保持安静 */
	}

	/* 连接源关系和目标关系 */
	joinexpr = makeNode(JoinExpr);
	joinexpr->jointype = jointype;
	joinexpr->isNatural = false;
	joinexpr->larg = (Node *) target;
	joinexpr->rarg = source;
	joinexpr->usingClause = NIL;
	joinexpr->join_using_alias = NULL;
	joinexpr->quals = parse->mergeJoinCondition;
	joinexpr->alias = NULL;
	joinexpr->rtindex = joinrti;

	/* 使新连接成为查询连接树中的唯一项 */
	parse->jointree->fromlist = list_make1(joinexpr);
	parse->jointree->quals = NULL;

	/*
	 * 如有必要，将 parse->targetlist 中引用目标关系的项标记为可被该连接置空。
	 * 通常 MERGE 的 targetlist 为空，但如果目标是可触发更新的视图，它将包含
	 * 一个引用展开视图查询的整行 Var。
	 */
	if (parse->targetList != NIL &&
		(jointype == JOIN_RIGHT || jointype == JOIN_FULL))
		parse->targetList = (List *)
			add_nulling_relids((Node *) parse->targetList,
							   bms_make_singleton(parse->mergeTargetRelation),
							   bms_make_singleton(joinrti));

	/*
	 * 如果源关系位于连接的外侧（可置空侧），则将连接条件、动作和 RETURNING 列表
	 * 中所有引用源关系的 Var 标记为可被该连接置空。preprocess_targetlist()
	 * 会将这些 Var 添加到 targetlist 中，因此在此处正确标记它们非常重要。
	 *
	 * 这似乎对连接条件中的 Var 并不必要，因为它位于连接内部；但在连接之上
	 * （在 ModifyTable 节点中）也需要它来区分 MATCHED 和 NOT MATCHED BY SOURCE
	 * 两种情形 -- 参见 ExecMergeMatched()。注意，这里为连接之上的使用创建了
	 * 连接条件的修改副本，而不修改连接内部的原始连接条件。
	 */
	if (jointype == JOIN_LEFT || jointype == JOIN_FULL)
	{
		parse->mergeJoinCondition =
			add_nulling_relids(parse->mergeJoinCondition,
							   bms_make_singleton(sourcerti),
							   bms_make_singleton(joinrti));

		foreach_node(MergeAction, action, parse->mergeActionList)
		{
			action->qual =
				add_nulling_relids(action->qual,
								   bms_make_singleton(sourcerti),
								   bms_make_singleton(joinrti));

			action->targetList = (List *)
				add_nulling_relids((Node *) action->targetList,
								   bms_make_singleton(sourcerti),
								   bms_make_singleton(joinrti));
		}

		parse->returningList = (List *)
			add_nulling_relids((Node *) parse->returningList,
							   bms_make_singleton(sourcerti),
							   bms_make_singleton(joinrti));
	}

	/*
	 * 如果存在任何 WHEN NOT MATCHED BY SOURCE 动作，执行器将使用连接条件来
	 * 区分 MATCHED 和 NOT MATCHED BY SOURCE 两种情形。否则就不再需要它，
	 * 我们将其设为 NULL，以节省规划和执行期间的开销。
	 *
	 * 不过我们必须小心：执行器使用连接子计划节点的输出对这一条件求值，
	 * 当连接条件不匹配时，该输出会把源关系的输出置空。在使用"非严格"连接条件
	 * （如 "src.col IS NOT DISTINCT FROM tgt.col"）重新检查时，这可能导致
	 * 产生错误结果。为防止这种情况，我们在连接条件中额外添加一个
	 * "src IS NOT NULL" 检查，使其在基于连接子计划输出执行复检时能得到正确结果。
	 */
	if (have_action[MERGE_WHEN_NOT_MATCHED_BY_SOURCE])
	{
		Var		   *var;
		NullTest   *ntest;

		/* 源关系的整行 Var（可被新连接置空） */
		var = makeWholeRowVar(rt_fetch(sourcerti, parse->rtable),
							  sourcerti, 0, false);
		var->varnullingrels = bms_make_singleton(joinrti);

		/* "src IS NOT NULL" 检查 */
		ntest = makeNode(NullTest);
		ntest->arg = (Expr *) var;
		ntest->nulltesttype = IS_NOT_NULL;
		ntest->argisrow = false;
		ntest->location = -1;

		/* 将其与原始连接条件组合 */
		parse->mergeJoinCondition =
			(Node *) make_and_qual((Node *) ntest, parse->mergeJoinCondition);
	}
	else
		parse->mergeJoinCondition = NULL;	/* 不需要连接条件 */
}

/*
 * preprocess_relation_rtes
 * 		对 FROM 子句中的任何关系 RTE 执行预处理工作。
 *
 * 此函数扫描范围表中的关系 RTE，并检索每个关系所需的系统目录信息。
 * 利用这些信息，它会清除任何没有子关系的表的 inh 标志，收集任何带有列非空
 * 约束的关系的非空属性号，并为任何包含虚拟生成列的关系展开这些列。
 *
 * 注意，展开虚拟生成列可能会导致查询树拥有范围表项的新副本。因此，
 * 遍历查询范围表时必须使用 list_nth 而非 foreach。
 *
 * 如果存在任何包含虚拟生成列的关系，则返回查询树的修改副本。
 */
Query *
preprocess_relation_rtes(PlannerInfo *root)
{
	Query	   *parse = root->parse;
	int			rtable_size;
	int			rt_index;

	rtable_size = list_length(parse->rtable);

	for (rt_index = 0; rt_index < rtable_size; rt_index++)
	{
		RangeTblEntry *rte = rt_fetch(rt_index + 1, parse->rtable);
		Relation	relation;

		/* 我们只关心关系 RTE。 */
		if (rte->rtekind != RTE_RELATION)
			continue;

		/*
		 * 我们无需对该关系加锁，因为它已由重写器加锁。
		 */
		relation = table_open(rte->relid, NoLock);

		/*
		 * 检查该关系是否确实有任何子关系；如果没有，则清除 inh 标志，以便将其
		 * 视为普通基关系。
		 *
		 * 注意：如果该关系曾经有子关系但现在没有了，这里可能产生假阳性结果。
		 * 过去我们可以在后来发现这一点时再清除 rte->inh，但现在不行了；
		 * 我们必须将此类情况作为完整的继承关系来处理。
		 */
		if (rte->inh)
			rte->inh = relation->rd_rel->relhassubclass;

		/*
		 * 检查该关系是否具有任何列非空约束；如果有，则检索约束信息并将其存储在
		 * 基于关系 OID 的哈希表中。
		 */
		get_relation_notnullatts(root, relation);

		/*
		 * 检查该关系是否包含任何虚拟生成列；如果有，则将查询中引用这些列的所有
		 * Var 节点替换为对应的生成表达式。
		 */
		parse = expand_virtual_generated_columns(root, parse,
												 rte, rt_index + 1,
												 relation);

		table_close(relation, NoLock);
	}

	return parse;
}

/*
 * expand_virtual_generated_columns
 * 		为指定关系展开虚拟生成列。
 *
 * 此函数检查指定关系是否具有任何虚拟生成列；如果有，则将查询中引用这些列
 * 的所有 Var 节点替换为其生成表达式。
 *
 * 如果该关系包含虚拟生成列，则返回查询树的修改副本。
 */
static Query *
expand_virtual_generated_columns(PlannerInfo *root, Query *parse,
								 RangeTblEntry *rte, int rt_index,
								 Relation relation)
{
	TupleDesc	tupdesc;

	/* 只有普通关系才能拥有虚拟生成列 */
	Assert(rte->rtekind == RTE_RELATION);

	tupdesc = RelationGetDescr(relation);
	if (tupdesc->constr && tupdesc->constr->has_generated_virtual)
	{
		List	   *tlist = NIL;
		pullup_replace_vars_context rvcontext;
		List	   *save_exclRelTlist = NIL;

		for (int i = 0; i < tupdesc->natts; i++)
		{
			Form_pg_attribute attr = TupleDescAttr(tupdesc, i);
			TargetEntry *tle;

			if (attr->attgenerated == ATTRIBUTE_GENERATED_VIRTUAL)
			{
				Node	   *defexpr;

				defexpr = build_generation_expression(relation, i + 1);
				ChangeVarNodes(defexpr, 1, rt_index, 0);

				tle = makeTargetEntry((Expr *) defexpr, i + 1, 0, false);
				tlist = lappend(tlist, tle);
			}
			else
			{
				Var		   *var;

				var = makeVar(rt_index,
							  i + 1,
							  attr->atttypid,
							  attr->atttypmod,
							  attr->attcollation,
							  0);

				tle = makeTargetEntry((Expr *) var, i + 1, 0, false);
				tlist = lappend(tlist, tle);
			}
		}

		Assert(list_length(tlist) > 0);
		Assert(!rte->lateral);

		/*
		 * 该关系的目标列表项现在已处于适合插入查询的形式，只是我们可能需要将它们
		 * 包装在 PlaceHolderVar 中。为 pullup_replace_vars 设置所需的上下文数据。
		 */
		rvcontext.root = root;
		rvcontext.targetlist = tlist;
		rvcontext.target_rte = rte;
		rvcontext.result_relation = parse->resultRelation;
		/* 不需要这些值 */
		rvcontext.relids = NULL;
		rvcontext.nullinfo = NULL;
		/* 为 outer_hasSubLinks 传入 NULL */
		rvcontext.outer_hasSubLinks = NULL;
		rvcontext.varno = rt_index;
		/* 如有需要，此标志将在下面设置 */
		rvcontext.wrap_option = REPLACE_WRAP_NONE;
		/* 初始化下标为 0 .. length(tlist) 的缓存数组 */
		rvcontext.rv_cache = palloc0((list_length(tlist) + 1) *
									 sizeof(Node *));

		/*
		 * 如果查询使用分组集，我们需要为该关系目标列表项的每个表达式创建一个
		 * PlaceHolderVar。（参见 pull_up_simple_subquery() 中的注释。）
		 */
		if (parse->groupingSets)
			rvcontext.wrap_option = REPLACE_WRAP_ALL;

		/*
		 * 在整个查询树中应用上拉变量替换。
		 *
		 * 我们有意不触及 EXCLUDED 伪关系的目标列表。规划器的多处代码都假设它
		 * 仅包含 Var，我们希望保持这一点。更重要的是，我们不希望 setrefs.c 把
		 * 查询其他部分中任何已展开的 EXCLUDED.virtual_column 表达式重新变回
		 * 引用原始虚拟列的 Var；而如果 exclRelTlist 包含匹配表达式，set_plan_refs()
		 * 就会这么做。
		 */
		if (parse->onConflict)
		{
			save_exclRelTlist = parse->onConflict->exclRelTlist;
			parse->onConflict->exclRelTlist = NIL;
		}

		parse = (Query *) pullup_replace_vars((Node *) parse, &rvcontext);

		if (parse->onConflict)
			parse->onConflict->exclRelTlist = save_exclRelTlist;
	}

	return parse;
}

/*
 * replace_empty_jointree
 * 		如果 Query 的连接树为空，则将其替换为哑元 RTE_RESULT 关系。
 *
 * 这样做可以避免以前针对省略了 FROM 子句的 SELECT 所存在的一堆边界情况。
 * 例如，具有空连接树的子查询以前无法上拉，因为那样会产生空的 relid 集合，
 * 使得该子查询在连接或 PlaceHolderVar 处理中无法被唯一标识。
 *
 * 与本文件中的大多数其他函数不同，此函数不递归；我们依赖其他处理流程在
 * 合适时机对子查询调用它。
 */
void
replace_empty_jointree(Query *parse)
{
	RangeTblEntry *rte;
	Index		rti;
	RangeTblRef *rtr;

	/* 如果连接树已经非空，则无需任何操作 */
	if (parse->jointree->fromlist != NIL)
		return;

	/* 我们也不得在集合操作树的顶层修改它 */
	if (parse->setOperations)
		return;

	/* 创建合适的 RTE */
	rte = makeNode(RangeTblEntry);
	rte->rtekind = RTE_RESULT;
	rte->eref = makeAlias("*RESULT*", NIL);

	/* 将其添加到范围表 */
	parse->rtable = lappend(parse->rtable, rte);
	rti = list_length(parse->rtable);

	/* 并将一个引用塞进连接树 */
	rtr = makeNode(RangeTblRef);
	rtr->rtindex = rti;
	parse->jointree->fromlist = list_make1(rtr);
}

/*
 * pull_up_sublinks
 * 		尝试上拉 ANY 和 EXISTS 子链接（SubLink），将其作为半连接或
 * 		反半连接（anti-semijoin）处理。
 *
 * 子句 "foo op ANY (sub-SELECT)" 可以通过将 sub-SELECT 上拉为范围表项，
 * 并将隐含的比较视为半连接的过滤条件来处理。然而，这一优化*仅*在 WHERE
 * 或 JOIN/ON 子句的顶层有效，因为在涉及 NULL 输入的情况下，我们无法区分
 * ANY 应该返回 FALSE 还是 NULL。此外，在外连接的 ON 子句中，只有当子链接
 * 是退化的（即仅引用连接的可置空侧）时，我们才能这样做。这种情况下将半连接
 * 下推到连接的可置空侧是合法的。如果子链接引用了任何非可置空侧的变量，
 * 它就必须作为外连接的一部分进行求值，这会使事情变得过于复杂。
 *
 * 在类似条件下，可以通过上拉 sub-SELECT 并创建半连接或反半连接来处理
 * EXISTS 和 NOT EXISTS 子句。
 *
 * 此例程搜索此类子句，并在找到时执行必要的解析树转换。
 *
 * 此例程必须在 preprocess_expression() 之前运行，因此过滤条件子句尚未化简
 * 为隐式 AND 格式，也不保证已扁平化 AND/OR。这意味着我们需要递归地搜索
 * 显式 AND 子句。一旦遇到非 AND 项就立即停止。
 */
void
pull_up_sublinks(PlannerInfo *root)
{
	Node	   *jtnode;
	Relids		relids;

	/* 开始在连接树中递归 */
	jtnode = pull_up_sublinks_jointree_recurse(root,
											   (Node *) root->parse->jointree,
											   &relids);

	/*
	 * root->parse->jointree 必须始终是 FromExpr，因此如果递归返回了裸露的
	 * RangeTblRef 或 JoinExpr，就插入一个哑元 FromExpr。
	 */
	if (IsA(jtnode, FromExpr))
		root->parse->jointree = (FromExpr *) jtnode;
	else
		root->parse->jointree = makeFromExpr(list_make1(jtnode), NULL);
}

/*
 * 为 pull_up_sublinks() 递归遍历连接树节点
 *
 * 除返回可能已修改的连接树节点外，我们还将所包含关系的 relid 集合返回到
 * *relids 中。
 */
static Node *
pull_up_sublinks_jointree_recurse(PlannerInfo *root, Node *jtnode,
								  Relids *relids)
{
	/* 由于此函数会递归，因此可能会被诱导导致栈溢出。 */
	check_stack_depth();

	if (jtnode == NULL)
	{
		*relids = NULL;
	}
	else if (IsA(jtnode, RangeTblRef))
	{
		int			varno = ((RangeTblRef *) jtnode)->rtindex;

		*relids = bms_make_singleton(varno);
		/* jtnode 原样返回 */
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		List	   *newfromlist = NIL;
		Relids		frelids = NULL;
		FromExpr   *newf;
		Node	   *jtlink;
		ListCell   *l;

		/* 首先递归处理子节点并收集它们的 relid */
		foreach(l, f->fromlist)
		{
			Node	   *newchild;
			Relids		childrelids;

			newchild = pull_up_sublinks_jointree_recurse(root,
														 lfirst(l),
														 &childrelids);
			newfromlist = lappend(newfromlist, newchild);
			frelids = bms_join(frelids, childrelids);
		}
		/* 构建替换用的 FromExpr；暂不含过滤条件 */
		newf = makeFromExpr(newfromlist, NULL);
		/* 设置一个指向重建后连接树的链接 */
		jtlink = (Node *) newf;
		/* 现在处理过滤条件 --- 所有子节点都可用 */
		newf->quals = pull_up_sublinks_qual_recurse(root, f->quals,
													&jtlink, frelids,
													NULL, NULL);

		/*
		 * 注意结果要么是 newf，要么是以 newf 为底的一叠 JoinExpr。我们依赖后续
		 * 优化步骤将其扁平化，并按需重排连接顺序。
		 *
		 * 虽然我们可以把上拉的子查询包含在返回的 relids 中，但没有必要这样做，
		 * 因为上层过滤条件反正无法引用它们的输出。
		 */
		*relids = frelids;
		jtnode = jtlink;
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j;
		Relids		leftrelids;
		Relids		rightrelids;
		Node	   *jtlink;

		/*
		 * 构造连接节点的可修改副本，但暂不拷贝其子节点。
		 */
		j = palloc_object(JoinExpr);
		memcpy(j, jtnode, sizeof(JoinExpr));
		jtlink = (Node *) j;

		/* 递归处理子节点并收集它们的 relid */
		j->larg = pull_up_sublinks_jointree_recurse(root, j->larg,
													&leftrelids);
		j->rarg = pull_up_sublinks_jointree_recurse(root, j->rarg,
													&rightrelids);

		/*
		 * 现在处理过滤条件，将合适的子关系 relid 标记为可用，并将所有上拉的连接树项
		 * 挂载到正确位置。在内连接情况下，我们将新的 JoinExpr 放在现有连接之上
		 * （与 FromExpr 风格的连接类似）。在外连接情况下，新的 JoinExpr 必须进入
		 * 外连接的可置空侧。对 available_rels 进行这些操作的意义在于确保我们只上拉
		 * 可以安全这么做的过滤条件。
		 *
		 * 我们不预期在此处看到任何预先存在的 JOIN_SEMI、JOIN_ANTI、JOIN_RIGHT_SEMI
		 * 或 JOIN_RIGHT_ANTI 连接类型。
		 */
		switch (j->jointype)
		{
			case JOIN_INNER:
				j->quals = pull_up_sublinks_qual_recurse(root, j->quals,
														 &jtlink,
														 bms_union(leftrelids,
																   rightrelids),
														 NULL, NULL);
				break;
			case JOIN_LEFT:
				j->quals = pull_up_sublinks_qual_recurse(root, j->quals,
														 &j->rarg,
														 rightrelids,
														 NULL, NULL);
				break;
			case JOIN_FULL:
				/* 无法对全连接过滤条件做任何处理 */
				break;
			case JOIN_RIGHT:
				j->quals = pull_up_sublinks_qual_recurse(root, j->quals,
														 &j->larg,
														 leftrelids,
														 NULL, NULL);
				break;
			default:
				elog(ERROR, "unrecognized join type: %d",
					 (int) j->jointype);
				break;
		}

		/*
		 * 虽然我们可以把上拉的子查询包含在返回的 relids 中，但没有必要这样做，
		 * 因为上层过滤条件反正无法引用它们的输出。但我们*确实*需要包含该连接自身
		 * 的 rtindex，因为我们尚未折叠连接别名变量，否则上层会误以为自己不能使用
		 * 对该连接的引用。
		 */
		*relids = bms_join(leftrelids, rightrelids);
		if (j->rtindex)
			*relids = bms_add_member(*relids, j->rtindex);
		jtnode = jtlink;
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
	return jtnode;
}

/*
 * 为 pull_up_sublinks() 递归遍历顶层过滤条件节点
 *
 * jtlink1 指向连接树中的链接位置，如果新 JoinExpr 引用 available_rels1
 * （即 available_rels1 表示 jtlink1 下方的关系），则应插入到该处。
 * 可选地，jtlink2 可以指向第二个链接位置，如果新 JoinExpr 引用
 * available_rels2（不使用时为这两个参数传入 NULL），则应插入到该处。
 * 注意，同时引用两组变量的 SubLink 无法优化。如果我们找到多个可上拉的
 * SubLink，它们会按遇到顺序堆叠在 jtlink1 和/或 jtlink2 上。我们依赖后续
 * 优化在合适时重排该栈。
 *
 * 返回替换后的过滤条件节点，如果应移除该过滤条件则返回 NULL。
 */
static Node *
pull_up_sublinks_qual_recurse(PlannerInfo *root, Node *node,
							  Node **jtlink1, Relids available_rels1,
							  Node **jtlink2, Relids available_rels2)
{
	if (node == NULL)
		return NULL;
	if (IsA(node, SubLink))
	{
		SubLink    *sublink = (SubLink *) node;
		JoinExpr   *j;
		Relids		child_rels;

		/* 是否为可转换的 ANY 或 EXISTS 子句？ */
		if (sublink->subLinkType == ANY_SUBLINK)
		{
			ScalarArrayOpExpr *saop;

			if ((saop = convert_VALUES_to_ANY(root,
											  sublink->testexpr,
											  (Query *) sublink->subselect)) != NULL)
			{
				/*
				 * VALUES 序列已被简化。此处无需再做处理。
				 */
				return (Node *) saop;
			}

			if ((j = convert_ANY_sublink_to_join(root, sublink, false,
												 available_rels1)) != NULL)
			{
				/* 是；将新连接节点插入连接树 */
				j->larg = *jtlink1;
				*jtlink1 = (Node *) j;
				/* 递归处理上拉的连接树节点 */
				j->rarg = pull_up_sublinks_jointree_recurse(root,
															j->rarg,
															&child_rels);

				/*
				 * 现在递归处理上拉的过滤条件。任何插入的连接都可以堆叠在 j->larg 或
				 * j->rarg 上，具体取决于它们引用了哪些关系。
				 */
				j->quals = pull_up_sublinks_qual_recurse(root,
														 j->quals,
														 &j->larg,
														 available_rels1,
														 &j->rarg,
														 child_rels);
				/* 返回代表常量 TRUE 的 NULL */
				return NULL;
			}
			if (available_rels2 != NULL &&
				(j = convert_ANY_sublink_to_join(root, sublink, false,
												 available_rels2)) != NULL)
			{
				/* 是；将新连接节点插入连接树 */
				j->larg = *jtlink2;
				*jtlink2 = (Node *) j;
				/* 递归处理上拉的连接树节点 */
				j->rarg = pull_up_sublinks_jointree_recurse(root,
															j->rarg,
															&child_rels);

				/*
				 * 现在递归处理上拉的过滤条件。任何插入的连接都可以堆叠在 j->larg 或
				 * j->rarg 上，具体取决于它们引用了哪些关系。
				 */
				j->quals = pull_up_sublinks_qual_recurse(root,
														 j->quals,
														 &j->larg,
														 available_rels2,
														 &j->rarg,
														 child_rels);
				/* 返回代表常量 TRUE 的 NULL */
				return NULL;
			}
		}
		else if (sublink->subLinkType == EXISTS_SUBLINK)
		{
			if ((j = convert_EXISTS_sublink_to_join(root, sublink, false,
													available_rels1)) != NULL)
			{
				/* 是；将新连接节点插入连接树 */
				j->larg = *jtlink1;
				*jtlink1 = (Node *) j;
				/* 递归处理上拉的连接树节点 */
				j->rarg = pull_up_sublinks_jointree_recurse(root,
															j->rarg,
															&child_rels);

				/*
				 * 现在递归处理上拉的过滤条件。任何插入的连接都可以堆叠在 j->larg 或
				 * j->rarg 上，具体取决于它们引用了哪些关系。
				 */
				j->quals = pull_up_sublinks_qual_recurse(root,
														 j->quals,
														 &j->larg,
														 available_rels1,
														 &j->rarg,
														 child_rels);
				/* 返回代表常量 TRUE 的 NULL */
				return NULL;
			}
			if (available_rels2 != NULL &&
				(j = convert_EXISTS_sublink_to_join(root, sublink, false,
													available_rels2)) != NULL)
			{
				/* 是；将新连接节点插入连接树 */
				j->larg = *jtlink2;
				*jtlink2 = (Node *) j;
				/* 递归处理上拉的连接树节点 */
				j->rarg = pull_up_sublinks_jointree_recurse(root,
															j->rarg,
															&child_rels);

				/*
				 * 现在递归处理上拉的过滤条件。任何插入的连接都可以堆叠在 j->larg 或
				 * j->rarg 上，具体取决于它们引用了哪些关系。
				 */
				j->quals = pull_up_sublinks_qual_recurse(root,
														 j->quals,
														 &j->larg,
														 available_rels2,
														 &j->rarg,
														 child_rels);
				/* 返回代表常量 TRUE 的 NULL */
				return NULL;
			}
		}
		/* 否则原样返回 */
		return node;
	}
	if (is_notclause(node))
	{
		/* 如果 NOT 的直接参数是 ANY 或 EXISTS，尝试转换 */
		SubLink    *sublink = (SubLink *) get_notclausearg((Expr *) node);
		JoinExpr   *j;
		Relids		child_rels;

		if (sublink && IsA(sublink, SubLink))
		{
			if (sublink->subLinkType == ANY_SUBLINK)
			{
				if ((j = convert_ANY_sublink_to_join(root, sublink, true,
													 available_rels1)) != NULL)
				{
					/* 是；将新连接节点插入连接树 */
					j->larg = *jtlink1;
					*jtlink1 = (Node *) j;
					/* 递归处理上拉的连接树节点 */
					j->rarg = pull_up_sublinks_jointree_recurse(root,
																j->rarg,
																&child_rels);

					/*
					 * 现在递归处理上拉的过滤条件。因为我们位于 NOT 之下，所以不能上拉引用左侧
					 * 内容的子链接，但仍可以上拉引用 j->rarg 的子链接。
					 */
					j->quals = pull_up_sublinks_qual_recurse(root,
															 j->quals,
															 &j->rarg,
															 child_rels,
															 NULL, NULL);
					/* 返回代表常量 TRUE 的 NULL */
					return NULL;
				}
				if (available_rels2 != NULL &&
					(j = convert_ANY_sublink_to_join(root, sublink, true,
													 available_rels2)) != NULL)
				{
					/* 是；将新连接节点插入连接树 */
					j->larg = *jtlink2;
					*jtlink2 = (Node *) j;
					/* 递归处理上拉的连接树节点 */
					j->rarg = pull_up_sublinks_jointree_recurse(root,
																j->rarg,
																&child_rels);

					/*
					 * 现在递归处理上拉的过滤条件。因为我们位于 NOT 之下，所以不能上拉引用左侧
					 * 内容的子链接，但仍可以上拉引用 j->rarg 的子链接。
					 */
					j->quals = pull_up_sublinks_qual_recurse(root,
															 j->quals,
															 &j->rarg,
															 child_rels,
															 NULL, NULL);
					/* 返回代表常量 TRUE 的 NULL */
					return NULL;
				}
			}
			else if (sublink->subLinkType == EXISTS_SUBLINK)
			{
				if ((j = convert_EXISTS_sublink_to_join(root, sublink, true,
														available_rels1)) != NULL)
				{
					/* 是；将新连接节点插入连接树 */
					j->larg = *jtlink1;
					*jtlink1 = (Node *) j;
					/* 递归处理上拉的连接树节点 */
					j->rarg = pull_up_sublinks_jointree_recurse(root,
																j->rarg,
																&child_rels);

					/*
					 * 现在递归处理上拉的过滤条件。因为我们位于 NOT 之下，所以不能上拉引用左侧
					 * 内容的子链接，但仍可以上拉引用 j->rarg 的子链接。
					 */
					j->quals = pull_up_sublinks_qual_recurse(root,
															 j->quals,
															 &j->rarg,
															 child_rels,
															 NULL, NULL);
					/* 返回代表常量 TRUE 的 NULL */
					return NULL;
				}
				if (available_rels2 != NULL &&
					(j = convert_EXISTS_sublink_to_join(root, sublink, true,
														available_rels2)) != NULL)
				{
					/* 是；将新连接节点插入连接树 */
					j->larg = *jtlink2;
					*jtlink2 = (Node *) j;
					/* 递归处理上拉的连接树节点 */
					j->rarg = pull_up_sublinks_jointree_recurse(root,
																j->rarg,
																&child_rels);

					/*
					 * 现在递归处理上拉的过滤条件。因为我们位于 NOT 之下，所以不能上拉引用左侧
					 * 内容的子链接，但仍可以上拉引用 j->rarg 的子链接。
					 */
					j->quals = pull_up_sublinks_qual_recurse(root,
															 j->quals,
															 &j->rarg,
															 child_rels,
															 NULL, NULL);
					/* 返回代表常量 TRUE 的 NULL */
					return NULL;
				}
			}
		}
		/* 否则原样返回 */
		return node;
	}
	if (is_andclause(node))
	{
		/* 递归进入 AND 子句 */
		List	   *newclauses = NIL;
		ListCell   *l;

		foreach(l, ((BoolExpr *) node)->args)
		{
			Node	   *oldclause = (Node *) lfirst(l);
			Node	   *newclause;

			newclause = pull_up_sublinks_qual_recurse(root,
													  oldclause,
													  jtlink1,
													  available_rels1,
													  jtlink2,
													  available_rels2);
			if (newclause)
				newclauses = lappend(newclauses, newclause);
		}
		/* 返回的子句数量可能比开始时少 */
		if (newclauses == NIL)
			return NULL;
		else if (list_length(newclauses) == 1)
			return (Node *) linitial(newclauses);
		else
			return (Node *) make_andclause(newclauses);
	}
	/* 如果不是 AND 则停止 */
	return node;
}

/*
 * preprocess_function_rtes
 * 		对 FROM 子句中的任何 FUNCTION RTE 进行常量简化，然后尝试"内联"
 * 		任何可以转换为简单子查询的函数。
 *
 * 如果 RTE_FUNCTION 范围表项调用了一个仅包含简单 SELECT 的返回集合 SQL 函数，
 * 我们可以将该范围表项转换为直接暴露该 SELECT 的 RTE_SUBQUERY 项。如果其他
 * 类型的函数具有可生成替换子 Query 的支持函数，它们也可以内联。如果该子查询
 * 随后还能被"上拉"以进一步优化，这将特别有用；但即使不能，我们也会这样做以
 * 减少执行器开销。
 *
 * 这一步必须在开始对子查询进行任何优化之前完成，否则这些优化步骤将不会应用到
 * 通过内联获得的子查询上。不过，我们把它放在 pull_up_sublinks 之后，以便内联
 * SubLink 子选择中使用的任何函数。
 *
 * 在此阶段应用常量简化的原因是：(a) 无论如何，内联 SRF 都需要这样做；
 * (b) 通过现在就做，我们可以确保 pull_up_constant_function() 在确实存在常量时
 * 能看到常量。这一做法还保证每个 FUNCTION RTE 都经过了常量简化，使 planner.c
 * 的 preprocess_expression() 可以跳过重复执行。
 *
 * 与规划器的大多数部分一样，此函数会随意修改其输入数据结构。
 */
void
preprocess_function_rtes(PlannerInfo *root)
{
	ListCell   *rt;

	foreach(rt, root->parse->rtable)
	{
		RangeTblEntry *rte = (RangeTblEntry *) lfirst(rt);

		if (rte->rtekind == RTE_FUNCTION)
		{
			Query	   *funcquery;

			/* 应用常量简化 */
			rte->functions = (List *)
				eval_const_expressions(root, (Node *) rte->functions);

			/* 检查展开安全性，如果可能则展开 */
			funcquery = inline_function_in_from(root, rte);
			if (funcquery)
			{
				/* 展开成功，将 RTE 转换为子查询 */
				rte->rtekind = RTE_SUBQUERY;
				rte->subquery = funcquery;
				rte->security_barrier = false;

				/*
				 * 清除在子查询 RTE 中不应设置的字段。不过，我们暂时保留 rte->functions
				 * 中的内容，以防 makeWholeRowVar 需要查阅它。我们会在 setrefs.c（参见
				 * add_rte_to_flat_rtable）中将其清除，避免这种对数据结构的临时借用
				 * 逃出规划器。
				 */
				rte->funcordinality = false;
			}
		}
	}
}

/*
 * pull_up_subqueries
 * 		在范围表中查找可上拉到父查询中的子查询。如果子查询没有分组/聚合等
 * 		特殊特性，我们就可以将其合并到父查询的连接树中。此外，属于简单
 * 		UNION ALL 结构的子查询可以转换为"追加关系"（append relation）。
 */
void
pull_up_subqueries(PlannerInfo *root)
{
	/* 连接树顶层必须始终是 FromExpr */
	Assert(IsA(root->parse->jointree, FromExpr));
	/* 递归开始时不带外围连接也不带追加关系 */
	root->parse->jointree = (FromExpr *)
		pull_up_subqueries_recurse(root, (Node *) root->parse->jointree,
								   NULL, NULL);
	/* 我们应该仍然拥有一个 FromExpr */
	Assert(IsA(root->parse->jointree, FromExpr));
}

/*
 * pull_up_subqueries_recurse
 * 		pull_up_subqueries 的递归核心实现。
 *
 * 此函数递归处理连接树并返回修改后的连接树。
 *
 * 如果当前连接树节点位于外连接的任一侧，则 lowest_outer_join 指向最底层的
 * 此类 JoinExpr 节点；否则为 NULL。我们利用这一点来约束 LATERAL 子查询的
 * 影响。
 *
 * 如果当前正在查看追加关系的成员子查询，则 containing_appendrel 描述该关系；
 * 否则为 NULL。这会强制对所有非 Var 目标列表项使用 PlaceHolderVar 机制，
 * 并对可上拉的内容施加一些额外限制。
 *
 * 这段代码的一个棘手之处在于：如果上拉了一个子查询，我们必须替换整个父查询中
 * 引用该子查询输出的 Var，包括挂载在当前正处理节点之上的连接树节点的过滤条件！
 * 我们通过在递归期间小心维护连接树结构的有效性来处理这一点，具体含义是：
 * 每当递归时，树中的所有过滤条件表达式都必须可从顶层到达，以便递归调用在需要时
 * 修改它们。
 *
 * 另请注意，我们不能让 pullup_replace_vars 作用于整个连接树，因为它会返回
 * 树的修改副本；我们必须改为仅在过滤条件上调用它。这种行为使得以指针形式传递
 * lowest_outer_join 变得合理，而无需用更间接的方式标识最底层外连接（OJ）。
 * 同样，我们不替换 append_rel_list 成员本身，而只替换其子结构，因此
 * containing_appendrel 引用可以安全使用。
 */
static Node *
pull_up_subqueries_recurse(PlannerInfo *root, Node *jtnode,
						   JoinExpr *lowest_outer_join,
						   AppendRelInfo *containing_appendrel)
{
	/* 由于此函数会递归，因此可能会被诱导导致栈溢出。 */
	check_stack_depth();
	/* 此外，由于该操作开销较大，我们检查查询是否被取消。 */
	CHECK_FOR_INTERRUPTS();

	Assert(jtnode != NULL);
	if (IsA(jtnode, RangeTblRef))
	{
		int			varno = ((RangeTblRef *) jtnode)->rtindex;
		RangeTblEntry *rte = rt_fetch(varno, root->parse->rtable);

		/*
		 * 这是子查询 RTE 吗？如果是，该子查询是否足够简单以便上拉？
		 *
		 * 如果当前正在查看追加关系成员，除非 is_safe_append_member 允许，否则无法上拉。
		 */
		if (rte->rtekind == RTE_SUBQUERY &&
			is_simple_subquery(root, rte->subquery, rte, lowest_outer_join) &&
			(containing_appendrel == NULL ||
			 is_safe_append_member(rte->subquery)))
			return pull_up_simple_subquery(root, jtnode, rte,
										   lowest_outer_join,
										   containing_appendrel);

		/*
		 * 或者，它是否为简单的 UNION ALL 子查询？如果是，则将其扁平化为"追加关系"。
		 *
		 * 无论当前查询本身是否为 appendrel 成员，这样做都是安全的。（如果你在想我们
		 * 是否应该尝试把两层 appendrel 扁平化到一起，你说得对；但我们在
		 * set_append_rel_pathlist 中处理，而不是在这里。）
		 */
		if (rte->rtekind == RTE_SUBQUERY &&
			is_simple_union_all(rte->subquery))
			return pull_up_simple_union_all(root, jtnode, rte);

		/*
		 * 或者，它也许是一个简单的 VALUES RTE？
		 *
		 * 我们不允许在外连接之下或进入 appendrel 上拉 VALUES（不过目前无论如何也
		 * 不可能出现此类情形）。
		 */
		if (rte->rtekind == RTE_VALUES &&
			lowest_outer_join == NULL &&
			containing_appendrel == NULL &&
			is_simple_values(root, rte))
			return pull_up_simple_values(root, jtnode, rte);

		/*
		 * 或者，它也许是一个可以内联的 FUNCTION RTE？
		 */
		if (rte->rtekind == RTE_FUNCTION)
			return pull_up_constant_function(root, jtnode, rte,
											 containing_appendrel);

		/* 否则，在此节点不执行任何操作。 */
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		Assert(containing_appendrel == NULL);
		/* 递归转换所有子节点 */
		foreach(l, f->fromlist)
		{
			lfirst(l) = pull_up_subqueries_recurse(root, lfirst(l),
												   lowest_outer_join,
												   NULL);
		}
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		Assert(containing_appendrel == NULL);
		/* 递归执行，并小心在进入外连接内部时告知自身 */
		switch (j->jointype)
		{
			case JOIN_INNER:
				j->larg = pull_up_subqueries_recurse(root, j->larg,
													 lowest_outer_join,
													 NULL);
				j->rarg = pull_up_subqueries_recurse(root, j->rarg,
													 lowest_outer_join,
													 NULL);
				break;
			case JOIN_LEFT:
			case JOIN_SEMI:
			case JOIN_ANTI:
				j->larg = pull_up_subqueries_recurse(root, j->larg,
													 j,
													 NULL);
				j->rarg = pull_up_subqueries_recurse(root, j->rarg,
													 j,
													 NULL);
				break;
			case JOIN_FULL:
				j->larg = pull_up_subqueries_recurse(root, j->larg,
													 j,
													 NULL);
				j->rarg = pull_up_subqueries_recurse(root, j->rarg,
													 j,
													 NULL);
				break;
			case JOIN_RIGHT:
				j->larg = pull_up_subqueries_recurse(root, j->larg,
													 j,
													 NULL);
				j->rarg = pull_up_subqueries_recurse(root, j->rarg,
													 j,
													 NULL);
				break;
			default:
				elog(ERROR, "unrecognized join type: %d",
					 (int) j->jointype);
				break;
		}
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
	return jtnode;
}

/*
 * pull_up_simple_subquery
 * 		尝试上拉单个简单子查询。
 *
 * jtnode 是已被 pull_up_subqueries 初步识别为简单子查询的 RangeTblRef。
 * 我们返回替换用的连接树节点；如果最终判定该子查询无法上拉，则返回 jtnode
 * 本身。
 *
 * rte 是 jtnode 引用的 RangeTblEntry。其余参数与 pull_up_subqueries_recurse
 * 相同。
 */
static Node *
pull_up_simple_subquery(PlannerInfo *root, Node *jtnode, RangeTblEntry *rte,
						JoinExpr *lowest_outer_join,
						AppendRelInfo *containing_appendrel)
{
	Query	   *parse = root->parse;
	int			varno = ((RangeTblRef *) jtnode)->rtindex;
	Query	   *subquery;
	PlannerInfo *subroot;
	int			rtoffset;
	pullup_replace_vars_context rvcontext;
	ListCell   *lc;

	/*
	 * 为子查询创建一个可修改副本以供处理，这样万一我们在下面决定无法上拉它时，
	 * 原 RTE 会保持不变。
	 */
	subquery = copyObject(rte->subquery);

	/*
	 * 为此子查询创建 PlannerInfo 数据结构。
	 *
	 * 注意：接下来几个步骤应与 subquery_planner() 中的初始处理相匹配。
	 * 我们是否可以重构以避免代码重复，还是那样只会让事情更难看？
	 */
	subroot = makeNode(PlannerInfo);
	subroot->parse = subquery;
	subroot->glob = root->glob;
	subroot->query_level = root->query_level;
	subroot->plan_name = root->plan_name;
	subroot->alternative_plan_name = root->alternative_plan_name;
	subroot->parent_root = root->parent_root;
	subroot->plan_params = NIL;
	subroot->outer_params = NULL;
	subroot->planner_cxt = CurrentMemoryContext;
	subroot->init_plans = NIL;
	subroot->cte_plan_ids = NIL;
	subroot->multiexpr_params = NIL;
	subroot->join_domains = NIL;
	subroot->eq_classes = NIL;
	subroot->ec_merging_done = false;
	subroot->last_rinfo_serial = 0;
	subroot->all_result_relids = NULL;
	subroot->leaf_result_relids = NULL;
	subroot->append_rel_list = NIL;
	subroot->row_identity_vars = NIL;
	subroot->rowMarks = NIL;
	memset(subroot->upper_rels, 0, sizeof(subroot->upper_rels));
	memset(subroot->upper_targets, 0, sizeof(subroot->upper_targets));
	subroot->processed_groupClause = NIL;
	subroot->processed_distinctClause = NIL;
	subroot->processed_tlist = NIL;
	subroot->update_colnos = NIL;
	subroot->grouping_map = NULL;
	subroot->minmax_aggs = NIL;
	subroot->qual_security_level = 0;
	subroot->placeholdersFrozen = false;
	subroot->hasRecursion = false;
	subroot->assumeReplanning = false;
	subroot->wt_param_id = -1;
	subroot->non_recursive_path = NULL;
	/* 目前不需要为 subroot 创建顶层 JoinDomain */

	/* 没有需要担心的 CTE */
	Assert(subquery->cteList == NIL);

	/*
	 * 扫描范围表中的关系 RTE，并检索每个关系所需的系统目录信息。利用这些信息，
	 * 清除任何没有子关系的关系的 inh 标志，收集任何带有列非空约束的关系的非空
	 * 属性号，并为任何包含虚拟生成列的关系展开这些列。
	 */
	subquery = subroot->parse = preprocess_relation_rtes(subroot);

	/*
	 * 如果 FROM 子句为空，则将其替换为哑元 RTE_RESULT RTE，这样我们就不需要
	 * 这么多特殊情况来处理该情形。
	 */
	replace_empty_jointree(subquery);

	/*
	 * 上拉子查询过滤条件中的任何 SubLink，以免留下未优化的 SubLink。
	 */
	if (subquery->hasSubLinks)
		pull_up_sublinks(subroot);

	/*
	 * 类似地，预处理其函数 RTE，以内联其范围表中的任何返回集合函数。
	 */
	preprocess_function_rtes(subroot);

	/*
	 * 递归上拉子查询的子查询，使 pull_up_subqueries 对其连接树和范围表的处理
	 * 完整完成。
	 *
	 * 注意：即使我们处于上层查询的外连接之内，子查询的递归以 NULL 作为外围连接
	 * 信息开始也是可以的；下层查询的外连接语义是从零开始的。同样，我们无需向下
	 * 传递 appendrel 状态。
	 */
	pull_up_subqueries(subroot);

	/*
	 * 现在我们必须重新检查该子查询是否仍然足够简单以便上拉。如果不是，则放弃处理。
	 *
	 * 我们其实并不需要重新检查涉及的所有条件，但让这个 "if" 看起来与
	 * pull_up_subqueries_recurse 中的那个一致会更容易维护。
	 */
	if (is_simple_subquery(root, subquery, rte, lowest_outer_join) &&
		(containing_appendrel == NULL || is_safe_append_member(subquery)))
	{
		/* 可以继续 */
	}
	else
	{
		/*
		 * 放弃处理，返回未修改的 RangeTblRef。
		 *
		 * 注意：当子查询被单独规划时，我们刚才做的工作会重新执行一遍。也许我们可以
		 * 通过将修改后的子查询存回范围表来避免这一点，但我现在不打算冒这个险。
		 */
		return jtnode;
	}

	/*
	 * 我们必须扁平化子查询目标列表中的所有连接别名 Var，因为上拉子查询的子查询
	 * 可能已将它们的展开形式变为任意表达式，这可能会影响 pullup_replace_vars
	 * 关于目标列表项是否需要 PlaceHolderVar 包装器的决策。（也许更早阶段就在
	 * 整个查询树上执行 flatten_join_alias_vars 会更好，甚至可以在重写器中做；
	 * 不过目前我们先在这里修复这个情况。）
	 */
	subquery->targetList = (List *)
		flatten_join_alias_vars(subroot, subroot->parse,
								(Node *) subquery->targetList);

	/*
	 * 调整子查询中的 level-0 varno，以便我们可以将其范围表追加到上层查询的
	 * 范围表中。我们还必须一并修正子查询的 append_rel_list。
	 */
	rtoffset = list_length(parse->rtable);
	OffsetVarNodes((Node *) subquery, rtoffset, 0);
	OffsetVarNodes((Node *) subroot->append_rel_list, rtoffset, 0);

	/*
	 * 子查询中的上层变量现在比以前距离其父查询近了一层。
	 */
	IncrementVarSublevelsUp((Node *) subquery, -1, 1);
	IncrementVarSublevelsUp((Node *) subroot->append_rel_list, -1, 1);

	/*
	 * 子查询的目标列表项现在已处于适合插入顶层查询的形式，只是我们可能需要将
	 * 它们包装在 PlaceHolderVar 中。为 pullup_replace_vars 设置所需的上下文
	 * 数据。（注意，我们应将子查询的内连接包含在 relids 中，因为它可能包含引用
	 * 这些内连接的连接别名 Var。）
	 */
	rvcontext.root = root;
	rvcontext.targetlist = subquery->targetList;
	rvcontext.target_rte = rte;
	rvcontext.result_relation = 0;
	if (rte->lateral)
	{
		rvcontext.relids = get_relids_in_jointree((Node *) subquery->jointree,
												  true, true);
		rvcontext.nullinfo = get_nullingrels(parse);
	}
	else						/* 不需要这些值 */
	{
		rvcontext.relids = NULL;
		rvcontext.nullinfo = NULL;
	}
	rvcontext.outer_hasSubLinks = &parse->hasSubLinks;
	rvcontext.varno = varno;
	/* 如有需要，此标志将在下面设置 */
	rvcontext.wrap_option = REPLACE_WRAP_NONE;
	/* 初始化下标为 0 .. length(tlist) 的缓存数组 */
	rvcontext.rv_cache = palloc0((list_length(subquery->targetList) + 1) *
								 sizeof(Node *));

	/*
	 * 如果父查询使用分组集，我们需要为子查询目标列表项的每个表达式创建一个
	 * PlaceHolderVar。这确保表达式保持各自的独立标识，从而在合适时能够匹配
	 * 分组集列。（其实只对分组集列中使用的值进行包装，并且仅在 tlist 和
	 * havingQual 的非聚合部分这样做就足够了，但那需要大量 pullup_replace_vars
	 * 目前尚不具备的基础设施。）
	 */
	if (parse->groupingSets)
		rvcontext.wrap_option = REPLACE_WRAP_ALL;

	/*
	 * 用调整后 subtlist 项的副本替换顶层查询中对该子查询输出的所有引用，
	 * 同时注意不要替换连接树的任何结构。
	 */
	perform_pullup_replace_vars(root, &rvcontext,
								containing_appendrel);

	/*
	 * 如果子查询带有 LATERAL 标记，则将该标记传播到其任何现在可能包含横向
	 * 交叉引用的子 RTE。这些子 RTE 可能确实包含横向交叉引用，也可能不包含，
	 * 但我们必须标记上拉的子 RTE，以便后续规划阶段会对此进行检查。
	 */
	if (rte->lateral)
	{
		foreach(lc, subquery->rtable)
		{
			RangeTblEntry *child_rte = (RangeTblEntry *) lfirst(lc);

			switch (child_rte->rtekind)
			{
				case RTE_RELATION:
					if (child_rte->tablesample)
						child_rte->lateral = true;
					break;
				case RTE_SUBQUERY:
				case RTE_FUNCTION:
				case RTE_VALUES:
				case RTE_TABLEFUNC:
					child_rte->lateral = true;
					break;
				case RTE_JOIN:
				case RTE_CTE:
				case RTE_NAMEDTUPLESTORE:
				case RTE_RESULT:
				case RTE_GROUP:
					/* 这些不可能包含任何横向引用 */
					break;
			}
		}
	}

	/*
	 * 现在将调整后的 rtable 项及其 perminfo 追加到上层查询。（我们等到修正完
	 * 上层 rtable 项之后再这么做；没必要对子查询的那些项也运行那段代码。）
	 */
	CombineRangeTables(&parse->rtable, &parse->rteperminfos,
					   subquery->rtable, subquery->rteperminfos);

	/*
	 * 也一并上拉所有 FOR UPDATE/SHARE 标记。（OffsetVarNodes 已经调整了标记的
	 * rtindex，因此直接连接列表即可。）
	 */
	parse->rowMarks = list_concat(parse->rowMarks, subquery->rowMarks);

	/*
	 * 我们还必须修正父查询中所有 PlaceHolderVar 节点的 relid 集合。（这也许
	 * 可以由 pullup_replace_vars() 完成，但分两遍处理似乎更清晰。）特别注意，
	 * 刚刚由 pullup_replace_vars() 创建的所有 PlaceHolderVar 节点都会被调整，
	 * 因此创建时使用子查询的 varno 是正确的。
	 *
	 * 同样，出现在 AppendRelInfo 节点中的 relid 也必须修正。我们已经检查过，
	 * 这不会要求向单槽的 AppendRelInfo 结构体中引入多个 subrelid。
	 */
	if (root->glob->lastPHId != 0 || root->append_rel_list)
	{
		Relids		subrelids;

		subrelids = get_relids_in_jointree((Node *) subquery->jointree,
										   true, false);
		if (root->glob->lastPHId != 0)
			substitute_phv_relids((Node *) parse, varno, subrelids);
		fix_append_rel_relids(root, varno, subrelids);
	}

	/*
	 * 现在将子查询的 AppendRelInfo 添加到我们的列表中。
	 */
	root->append_rel_list = list_concat(root->append_rel_list,
										subroot->append_rel_list);

	/*
	 * 我们不必为外连接信息做等效的账目维护，因为它尚未建立。
	 * placeholder_list 亦然。
	 */
	Assert(root->join_info_list == NIL);
	Assert(subroot->join_info_list == NIL);
	Assert(root->placeholder_list == NIL);
	Assert(subroot->placeholder_list == NIL);

	/*
	 * 我们不再需要 RTE 中保存的子查询树副本。就当前这一层查询而言，释放它
	 * 并没有特别省下什么；但如果这一层查询以后又被上拉到父查询中，我们就会
	 * 浪费时间去拷贝这棵现已无用的查询树。
	 */
	rte->subquery = NULL;

	/*
	 * 杂项清理工作。
	 *
	 * 尽管 replace_rte_variables() 在从子查询目标列表中拷贝出任何 SubLink 时
	 * 都忠实地更新了 parse->hasSubLinks，但我们仍可能通过从子查询向上拷贝的
	 * FUNCTION 和 VALUES RTE 表达式向查询中引入 SubLink。因此无论如何都必须
	 * 拷贝 subquery->hasSubLinks。也许将来可以改进这一点。
	 */
	parse->hasSubLinks |= subquery->hasSubLinks;

	/* 如果子查询有任何行级安全（RLS）条件，现在主查询也有了 */
	parse->hasRowSecurity |= subquery->hasRowSecurity;

	/*
	 * 如果子查询具有 hasAggs、hasWindowFuncs 或 hasTargetSRFs，就不会被上拉，
	 * 因此无需处理这些标志
	 */

	/*
	 * 返回调整后的子查询连接树以替换父查询连接树中的 RangeTblRef 项；
	 * 或者如果 FromExpr 已退化，则直接返回其唯一成员。
	 */
	Assert(IsA(subquery->jointree, FromExpr));
	Assert(subquery->jointree->fromlist != NIL);
	if (subquery->jointree->quals == NULL &&
		list_length(subquery->jointree->fromlist) == 1)
		return (Node *) linitial(subquery->jointree->fromlist);

	return (Node *) subquery->jointree;
}

/*
 * pull_up_simple_union_all
 * 		上拉单个简单 UNION ALL 子查询。
 *
 * jtnode 是已被 pull_up_subqueries 识别为简单 UNION ALL 子查询的
 * RangeTblRef。我们上拉其叶子子查询，并为该并集集合构建一个"追加关系"。
 * 返回值就是 jtnode，因为我们实际上不需要改变查询连接树。
 */
static Node *
pull_up_simple_union_all(PlannerInfo *root, Node *jtnode, RangeTblEntry *rte)
{
	int			varno = ((RangeTblRef *) jtnode)->rtindex;
	Query	   *subquery = rte->subquery;
	int			rtoffset = list_length(root->parse->rtable);
	List	   *rtable;

	/*
	 * 为子查询的 rtable 创建可修改副本，以便调整其中的上层 Var。
	 * setOperations 树本身中没有此类 Var，因此修正 rtable 应该就足够了。
	 */
	rtable = copyObject(subquery->rtable);

	/*
	 * 子查询中的上层变量现在比以前距离其父查询近了一层。不过我们不需要担心
	 * 偏移 varno，因为 UNION 叶子查询无法相互交叉引用。
	 */
	IncrementVarSublevelsUp_rtable(rtable, -1, 1);

	/*
	 * 如果 UNION ALL 子查询带有 LATERAL 标记，则将其传播到所有子项。
	 * 各个子项可能确实包含横向交叉引用，也可能不包含，但我们必须标记上拉的
	 * 子 RTE，以便后续规划阶段会对此进行检查。
	 */
	if (rte->lateral)
	{
		ListCell   *rt;

		foreach(rt, rtable)
		{
			RangeTblEntry *child_rte = (RangeTblEntry *) lfirst(rt);

			Assert(child_rte->rtekind == RTE_SUBQUERY);
			child_rte->lateral = true;
		}
	}

	/*
	 * 将子 RTE（及其 perminfo）追加到父范围表。
	 */
	CombineRangeTables(&root->parse->rtable, &root->parse->rteperminfos,
					   rtable, subquery->rteperminfos);

	/*
	 * 递归扫描子查询的 setOperations 树，并为叶子子查询向父查询的
	 * append_rel_list 添加 AppendRelInfo 节点。同时对叶子子查询应用
	 * pull_up_subqueries。
	 */
	Assert(subquery->setOperations);
	pull_up_union_leaf_queries(subquery->setOperations, root, varno, subquery,
							   rtoffset);

	/*
	 * 将父关系标记为追加关系。
	 */
	rte->inh = true;

	return jtnode;
}

/*
 * pull_up_union_leaf_queries -- pull_up_simple_union_all 的递归核心实现
 *
 * 为集合操作树中的每个叶子查询构建一个 AppendRelInfo，然后对叶子查询应用
 * pull_up_subqueries。
 *
 * 注意 setOpQuery 是包含该 setOp 节点的 Query，其目标列表包含对所有集合操作
 * 输出列的引用。从 pull_up_simple_union_all 调用时，它*不*等于我们要上拉到的
 * 父查询 root->parse。
 *
 * parentRTindex 是追加关系父节点在 root->parse->rtable 中的下标。
 *
 * 子 RTE 已经拷贝到了父查询中。childRToffset 告诉我们它们被拷贝到了父范围表
 * 的什么位置。从 flatten_simple_union_all 调用时，childRToffset 为 0，因为
 * 子 RTE 原本就在 root->parse->rtable 中，不需要调整 RT 下标。
 */
static void
pull_up_union_leaf_queries(Node *setOp, PlannerInfo *root, int parentRTindex,
						   Query *setOpQuery, int childRToffset)
{
	if (IsA(setOp, RangeTblRef))
	{
		RangeTblRef *rtr = (RangeTblRef *) setOp;
		int			childRTindex;
		AppendRelInfo *appinfo;

		/*
		 * 计算在父查询范围表中的下标
		 */
		childRTindex = childRToffset + rtr->rtindex;

		/*
		 * 构建合适的 AppendRelInfo，并挂载到父查询的列表中。
		 */
		appinfo = makeNode(AppendRelInfo);
		appinfo->parent_relid = parentRTindex;
		appinfo->child_relid = childRTindex;
		appinfo->parent_reltype = InvalidOid;
		appinfo->child_reltype = InvalidOid;
		make_setop_translation_list(setOpQuery, childRTindex, appinfo);
		appinfo->parent_reloid = InvalidOid;
		root->append_rel_list = lappend(root->append_rel_list, appinfo);

		/*
		 * 对新子 RTE 递归应用 pull_up_subqueries。（我们必须先构建 AppendRelInfo，
		 * 因为这会修改它；事实上，此时上层查询中唯一可能存在引用 childRTindex 的
		 * Var 的地方就是它。）
		 *
		 * 注意，即使我们实际上位于外连接之下，也可以为外围连接信息传入 NULL，因为
		 * 子项的表达式不会向上传播到该连接。此外，我们忽略
		 * pull_up_subqueries_recurse() 返回与传入节点不同的连接树节点的可能性；
		 * 如果确实如此，重要的是它已经替换了 AppendRelInfo 节点中的子 relid。
		 */
		rtr = makeNode(RangeTblRef);
		rtr->rtindex = childRTindex;
		(void) pull_up_subqueries_recurse(root, (Node *) rtr,
										  NULL, appinfo);
	}
	else if (IsA(setOp, SetOperationStmt))
	{
		SetOperationStmt *op = (SetOperationStmt *) setOp;

		/* 递归到达叶子查询 */
		pull_up_union_leaf_queries(op->larg, root, parentRTindex, setOpQuery,
								   childRToffset);
		pull_up_union_leaf_queries(op->rarg, root, parentRTindex, setOpQuery,
								   childRToffset);
	}
	else
	{
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(setOp));
	}
}

/*
 * make_setop_translation_list
 * 	  为 UNION ALL 成员构建从父 Var 到子 Var 的转换列表。（此时它只是
 * 	  引用 Var 的简单列表，但如果我们成功上拉了该成员子查询，这些 Var
 * 	  就会被上拉的表达式替换。）同时创建相当简单的反向转换数组。
 */
static void
make_setop_translation_list(Query *query, int newvarno,
							AppendRelInfo *appinfo)
{
	List	   *vars = NIL;
	AttrNumber *pcolnos;
	ListCell   *l;

	/* 将反向转换数组初始化为全零 */
	/* （resjunk 列的表项将保持为零） */
	appinfo->num_child_cols = list_length(query->targetList);
	appinfo->parent_colnos = pcolnos =
		(AttrNumber *) palloc0(appinfo->num_child_cols * sizeof(AttrNumber));

	foreach(l, query->targetList)
	{
		TargetEntry *tle = (TargetEntry *) lfirst(l);

		if (tle->resjunk)
			continue;

		vars = lappend(vars, makeVarFromTargetEntry(newvarno, tle));
		pcolnos[tle->resno - 1] = tle->resno;
	}

	appinfo->translated_vars = vars;
}

/*
 * is_simple_subquery
 * 	  检查范围表中的子查询，看它是否足够简单以便上拉到父查询中。
 *
 * rte 是包含该子查询的 RTE_SUBQUERY RangeTblEntry。（注意 subquery 不一定
 * 等于 rte->subquery；它可能是其处理后的副本。）
 * lowest_outer_join 是子查询之上的最底层外连接，或者为 NULL。
 */
static bool
is_simple_subquery(PlannerInfo *root, Query *subquery, RangeTblEntry *rte,
				   JoinExpr *lowest_outer_join)
{
	/*
	 * 先确认它是一个有效的子选择 ...
	 */
	if (!IsA(subquery, Query) ||
		subquery->commandType != CMD_SELECT)
		elog(ERROR, "subquery is bogus");

	/*
	 * 目前无法上拉带有集合操作的查询（除非是简单 UNION ALL，它由另一条代码路径
	 * 处理）。也许在查询树重新设计之后可以...
	 */
	if (subquery->setOperations)
		return false;

	/*
	 * 无法上拉涉及分组、聚合、SRF、排序、限制（limit）或 WITH 的子查询。
	 * （XXX 以后或许可以允许 WITH）
	 *
	 * 我们也不上拉包含显式 FOR UPDATE/SHARE 子句的子查询，因为上拉会导致加锁
	 * 在语义上发生于比应有位置更高的层级。隐式 FOR UPDATE/SHARE 是可以的，
	 * 因为那种情况下加锁本来就是在高层查询中声明的。
	 */
	if (subquery->hasAggs ||
		subquery->hasWindowFuncs ||
		subquery->hasTargetSRFs ||
		subquery->groupClause ||
		subquery->groupingSets ||
		subquery->havingQual ||
		subquery->sortClause ||
		subquery->distinctClause ||
		subquery->limitOffset ||
		subquery->limitCount ||
		subquery->hasForUpdate ||
		subquery->cteList)
		return false;

	/*
	 * 如果 RTE 表示安全屏障视图，则不要上拉；一旦 RTE 的 Var 分散到上层查询中，
	 * 我们就无法阻止信息泄漏。
	 */
	if (rte->security_barrier)
		return false;

	/*
	 * 如果子查询是 LATERAL，检查由此带来的上拉限制。
	 */
	if (rte->lateral)
	{
		bool		restricted;
		Relids		safe_upper_varnos;

		/*
		 * 子查询的 WHERE 和 JOIN/ON 过滤条件不得包含对更高层外连接外部关系的任何
		 * 横向引用（包括外连接位于子查询自身内部的情形）。在这种情况下，上拉会导致
		 * 我们需要把过滤条件从外连接之下推迟到其上方，这很可能完全错误，而且无论
		 * 如何都带来了目前似乎不值得处理的复杂性。
		 */
		if (lowest_outer_join != NULL)
		{
			restricted = true;
			safe_upper_varnos = get_relids_in_jointree((Node *) lowest_outer_join,
													   true, true);
		}
		else
		{
			restricted = false;
			safe_upper_varnos = NULL;	/* 无关紧要 */
		}

		if (jointree_contains_lateral_outer_refs(root,
												 (Node *) subquery->jointree,
												 restricted, safe_upper_varnos))
			return false;

		/*
		 * 如果 LATERAL 子查询之上存在外连接，且子查询的目标列表包含对位于该外连接
		 * 外部关系的任何引用，同样禁止上拉，因为这些引用可能会被拉入子查询之上
		 * （但在外连接之内或之下）的过滤条件中，进而导致与上面检查情形类似的过滤条件
		 * 推迟问题。（如果外层查询的过滤条件中根本不出现此类引用，我们本来不需要阻止
		 * 上拉，但此处没有足够信息来检查。另外，也许如果强制将此类引用包装在
		 * PlaceHolderVar 中——即使它们位于最近外连接之下——就能解除这一限制？但这种
		 * 用法相当勉强，尚不清楚是否值得为此费心。）
		 *
		 * 如果修改此处，另请参见 pullup_replace_vars_callback() 中关于横向引用的
		 * 注释。
		 */
		if (lowest_outer_join != NULL)
		{
			Relids		lvarnos = pull_varnos_of_level(root,
													   (Node *) subquery->targetList,
													   1);

			if (!bms_is_subset(lvarnos, safe_upper_varnos))
				return false;
		}
	}

	/*
	 * 不要上拉目标列表中包含任何易失函数的子查询。否则，如果这些函数被拷贝到
	 * 上层查询的多个位置，我们可能会引入对它们的多次求值，导致令人意外的结果。
	 * （注意：PlaceHolderVar 机制并不能完全保证单次求值；否则我们无论如何都能
	 * 上拉，只需将此类项包装在 PlaceHolderVar 中即可 ...）
	 */
	if (contain_volatile_functions((Node *) subquery->targetList))
		return false;

	return true;
}

/*
 * pull_up_simple_values
 * 		上拉单个简单 VALUES RTE。
 *
 * jtnode 是已被 pull_up_subqueries 识别为简单 VALUES RTE 的 RangeTblRef。
 * 我们总是返回一个表示 RESULT RTE 的 RangeTblRef 来替换它（所有失败情形
 * 都应已由 is_simple_values() 检测到）。实际上，我们返回的就是 jtnode，
 * 因为我们在范围表中用 RESULT RTE 替换了该 VALUES RTE。
 *
 * rte 是 jtnode 引用的 RangeTblEntry。由于 VALUES RTE 的可能用法有限，
 * 我们不需要 pull_up_subqueries_recurse 的其余参数。
 */
static Node *
pull_up_simple_values(PlannerInfo *root, Node *jtnode, RangeTblEntry *rte)
{
	Query	   *parse = root->parse;
	int			varno = ((RangeTblRef *) jtnode)->rtindex;
	List	   *values_list;
	List	   *tlist;
	AttrNumber	attrno;
	pullup_replace_vars_context rvcontext;
	ListCell   *lc;

	Assert(rte->rtekind == RTE_VALUES);
	Assert(list_length(rte->values_lists) == 1);

	/*
	 * 需要 VALUES 列表的可修改副本以供处理，以防它被多处引用。
	 */
	values_list = copyObject(linitial(rte->values_lists));

	/*
	 * VALUES RTE 不可能包含任何零级 Var，更不用说连接别名 Var 了，因此无需
	 * 扁平化连接别名 Var。
	 */
	Assert(!contain_vars_of_level((Node *) values_list, 0));

	/*
	 * 为 pullup_replace_vars 设置所需的上下文数据。特别是，我们必须让 VALUES
	 * 列表看起来像一个子查询目标列表。
	 */
	tlist = NIL;
	attrno = 1;
	foreach(lc, values_list)
	{
		tlist = lappend(tlist,
						makeTargetEntry((Expr *) lfirst(lc),
										attrno,
										NULL,
										false));
		attrno++;
	}
	rvcontext.root = root;
	rvcontext.targetlist = tlist;
	rvcontext.target_rte = rte;
	rvcontext.result_relation = 0;
	rvcontext.relids = NULL;	/* 此处不可能有任何横向引用 */
	rvcontext.nullinfo = NULL;
	rvcontext.outer_hasSubLinks = &parse->hasSubLinks;
	rvcontext.varno = varno;
	rvcontext.wrap_option = REPLACE_WRAP_NONE;
	/* 初始化下标为 0 .. length(tlist) 的缓存数组 */
	rvcontext.rv_cache = palloc0((list_length(tlist) + 1) *
								 sizeof(Node *));

	/*
	 * 用调整后的 VALUES 表达式的副本替换顶层查询中对该 RTE 输出的所有引用，
	 * 同时注意不要替换连接树的任何结构。我们可以假设包裹 VALUES RTE 的哑元
	 * Query 中没有外连接或追加关系。
	 */
	perform_pullup_replace_vars(root, &rvcontext, NULL);

	/*
	 * 不应有需要修正的追加关系，也不应有外连接，从而也不应有 PlaceHolderVar。
	 */
	Assert(root->append_rel_list == NIL);
	Assert(root->join_info_list == NIL);
	Assert(root->placeholder_list == NIL);

	/*
	 * 将 VALUES RTE 替换为 RESULT RTE。该 VALUES RTE 是当前查询层中唯一的
	 * rtable 项，因此这很容易完成。
	 */
	Assert(list_length(parse->rtable) == 1);

	/* 创建合适的 RTE */
	rte = makeNode(RangeTblEntry);
	rte->rtekind = RTE_RESULT;
	rte->eref = makeAlias("*RESULT*", NIL);

	/* 替换范围表 */
	parse->rtable = list_make1(rte);

	/* 我们可以构造一个新的 RangeTblRef，但现有的这个就很好 */
	Assert(varno == 1);

	return jtnode;
}

/*
 * is_simple_values
 * 	  检查范围表中的 VALUES RTE，看它是否足够简单以便上拉到父查询中。
 *
 * rte 是要检查的 RTE_VALUES RangeTblEntry。
 */
static bool
is_simple_values(PlannerInfo *root, RangeTblEntry *rte)
{
	Assert(rte->rtekind == RTE_VALUES);

	/*
	 * 必须恰好只有一个 VALUES 列表，否则将 VALUES RTE 替换为 RESULT RTE 在
	 * 语义上不正确，我们也没有一组唯一的表达式可代换进父查询。
	 */
	if (list_length(rte->values_lists) != 1)
		return false;

	/*
	 * 因为 VALUES 不会出现在外连接之下（至少，如果出现我们也不会尝试上拉它），
	 * 我们无需担心 LATERAL，也无需担心针对 VALUES 输出的 PHV 的有效性。
	 */

	/*
	 * 不要上拉包含任何返回集合函数或易失函数的 VALUES。这里的考量与可上拉子查询
	 * 目标列表的限制基本一致。
	 */
	if (expression_returns_set((Node *) rte->values_lists) ||
		contain_volatile_functions((Node *) rte->values_lists))
		return false;

	/*
	 * 如果 VALUES 不是其父查询中唯一的 RTE，则不要上拉。这实际上是目前解析器
	 * 唯一会生成的情形，而且假设这一点成立大大简化了 pull_up_simple_values()。
	 */
	if (list_length(root->parse->rtable) != 1 ||
		rte != (RangeTblEntry *) linitial(root->parse->rtable))
		return false;

	return true;
}

/*
 * pull_up_constant_function
 * 		上拉已被简化为常量的 RTE_FUNCTION 表达式。
 *
 * jtnode 是已被 pull_up_subqueries 识别为 FUNCTION RTE 的 RangeTblRef。
 * 如果其表达式只是一个 Const，就把该值提升到父查询中，并将 RTE_FUNCTION
 * 替换为 RTE_RESULT。
 *
 * 原则上我们可以上拉任何不可变（immutable）表达式，但我们没有这么做。
 * 那样可能导致表达式被多次求值，如果它不只是 Const，代价可能很高。而且，
 * 这么做的主要价值在于让常量参与进一步的常量折叠，而这对非 Const 显然不会
 * 发生。
 *
 * 如果该 RTE 位于外连接之下或者是 appendrel 的一部分，上拉的值可能需要
 * 包装在 PlaceHolderVar 中；额外参数指明了是否需要这样做。
 */
static Node *
pull_up_constant_function(PlannerInfo *root, Node *jtnode,
						  RangeTblEntry *rte,
						  AppendRelInfo *containing_appendrel)
{
	Query	   *parse = root->parse;
	RangeTblFunction *rtf;
	TypeFuncClass functypclass;
	Oid			funcrettype;
	TupleDesc	tupdesc;
	pullup_replace_vars_context rvcontext;

	/* 如果 RTE 带有 ORDINALITY 则失败返回 --- 我们不在此实现该情形。 */
	if (rte->funcordinality)
		return jtnode;

	/* 如果 RTE 不是单个简单的 Const 表达式，则失败返回 */
	if (list_length(rte->functions) != 1)
		return jtnode;
	rtf = linitial_node(RangeTblFunction, rte->functions);
	if (!IsA(rtf->funcexpr, Const))
		return jtnode;

	/*
	 * 如果函数结果不是标量，我们就放弃。原则上我们可以将复合常量值拆分成每列的
	 * 常量，但目前看来不值得做这项工作。
	 */
	if (rtf->funccolcount != 1)
		return jtnode;			/* 肯定是复合类型 */

	/* 如果它有 coldeflist，则必然返回 RECORD */
	if (rtf->funccolnames != NIL)
		return jtnode;			/* 必须是单列 RECORD 类型 */

	functypclass = get_expr_result_type(rtf->funcexpr,
										&funcrettype,
										&tupdesc);
	if (functypclass != TYPEFUNC_SCALAR)
		return jtnode;			/* 必须是单列复合类型 */

	/* 为应用 pullup_replace_vars 创建上下文 */
	rvcontext.root = root;
	rvcontext.targetlist = list_make1(makeTargetEntry((Expr *) rtf->funcexpr,
													  1,	/* resno */
													  NULL, /* resname */
													  false));	/* resjunk */
	rvcontext.target_rte = rte;
	rvcontext.result_relation = 0;

	/*
	 * 由于此函数已被化简为 Const，即使它被标记为 LATERAL，也不包含任何横向引用。
	 * 这意味着我们不需要填充 relids 或 nullinfo。
	 */
	rvcontext.relids = NULL;
	rvcontext.nullinfo = NULL;

	rvcontext.outer_hasSubLinks = &parse->hasSubLinks;
	rvcontext.varno = ((RangeTblRef *) jtnode)->rtindex;
	/* 如有需要，此标志将在下面设置 */
	rvcontext.wrap_option = REPLACE_WRAP_NONE;
	/* 初始化下标为 0 .. length(tlist) 的缓存数组 */
	rvcontext.rv_cache = palloc0((list_length(rvcontext.targetlist) + 1) *
								 sizeof(Node *));

	/*
	 * 如果父查询使用分组集，我们需要为子查询目标列表项的每个表达式创建一个
	 * PlaceHolderVar。（参见 pull_up_simple_subquery() 中的注释。）
	 */
	if (parse->groupingSets)
		rvcontext.wrap_option = REPLACE_WRAP_ALL;

	/*
	 * 用 funcexpr 的副本替换顶层查询中对该 RTE 输出的所有引用，同时注意不要
	 * 替换连接树的任何结构。
	 */
	perform_pullup_replace_vars(root, &rvcontext,
								containing_appendrel);

	/*
	 * 我们不必费心修改父查询中的 PlaceHolderVar。它们对 RT 下标的引用目前仍然
	 * 有效，以后如果我们能够删除该 RTE_RESULT，它们会被一并移除。
	 */

	/*
	 * 将 RTE 转换为 RTE_RESULT 类型，表示我们不再需要扫描它，并将 RTE_FUNCTION
	 * 专用字段清零。同时确保该 RTE 未标记为 LATERAL，因为其他地方不预期
	 * RTE_RESULT 带有 LATERAL 标记。
	 */
	rte->rtekind = RTE_RESULT;
	rte->functions = NIL;
	rte->lateral = false;

	/*
	 * 我们可以复用该 RangeTblRef 节点。
	 */
	return jtnode;
}

/*
 * is_simple_union_all
 * 	  检查子查询是否为简单的 UNION ALL。
 *
 * 我们要求所有集合操作都是 UNION ALL（不能混杂），并且不能涉及任何数据类型
 * 强制转换，即所有叶子查询必须输出相同的数据类型。
 */
static bool
is_simple_union_all(Query *subquery)
{
	SetOperationStmt *topop;

	/* 先确认它是一个有效的子选择 ... */
	if (!IsA(subquery, Query) ||
		subquery->commandType != CMD_SELECT)
		elog(ERROR, "subquery is bogus");

	/* 它到底是不是集合操作查询？ */
	topop = castNode(SetOperationStmt, subquery->setOperations);
	if (!topop)
		return false;

	/* 无法处理 ORDER BY、LIMIT/OFFSET、加锁或 WITH */
	if (subquery->sortClause ||
		subquery->limitOffset ||
		subquery->limitCount ||
		subquery->rowMarks ||
		subquery->cteList)
		return false;

	/* 递归检查集合操作树 */
	return is_simple_union_all_recurse((Node *) topop, subquery,
									   topop->colTypes);
}

static bool
is_simple_union_all_recurse(Node *setOp, Query *setOpQuery, List *colTypes)
{
	/* 由于此函数会递归，因此可能会被诱导导致栈溢出。 */
	check_stack_depth();

	if (IsA(setOp, RangeTblRef))
	{
		RangeTblRef *rtr = (RangeTblRef *) setOp;
		RangeTblEntry *rte = rt_fetch(rtr->rtindex, setOpQuery->rtable);
		Query	   *subquery = rte->subquery;

		Assert(subquery != NULL);

		/* 如果叶子节点匹配顶层列类型，就没有问题 */
		/* 此处无需比较 typmod 或排序规则 */
		return tlist_same_datatypes(subquery->targetList, colTypes, true);
	}
	else if (IsA(setOp, SetOperationStmt))
	{
		SetOperationStmt *op = (SetOperationStmt *) setOp;

		/* 必须是 UNION ALL */
		if (op->op != SETOP_UNION || !op->all)
			return false;

		/* 递归检查输入 */
		return is_simple_union_all_recurse(op->larg, setOpQuery, colTypes) &&
			is_simple_union_all_recurse(op->rarg, setOpQuery, colTypes);
	}
	else
	{
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(setOp));
		return false;			/* 让编译器保持安静 */
	}
}

/*
 * is_safe_append_member
 * 	  检查作为 UNION ALL 追加关系叶子的子查询，看是否可以安全上拉。
 */
static bool
is_safe_append_member(Query *subquery)
{
	FromExpr   *jtnode;

	/*
	 * 只有当子查询的连接树恰好包含一个 RTE 时，上拉它才是安全的，否则
	 * AppendRelInfo 数据结构会被破坏。不过，这唯一一个基 RTE 可以埋藏在多层
	 * FromExpr 之中。另外，如果子查询的连接树完全为空，我们也可以上拉，因为
	 * pull_up_simple_subquery 会改为插入单个 RTE_RESULT RTE。
	 *
	 * 此外，子查询不能有任何 WHERE 过滤条件，因为在追加关系中没有地方放置它们。
	 * （这有点烦人...）如果不需要检查这一点，我们只需测试
	 * get_relids_in_jointree() 是否产生单元素集合，以与
	 * fix_append_rel_relids() 的编码方式更一致。
	 */
	jtnode = subquery->jointree;
	Assert(IsA(jtnode, FromExpr));
	/* 检查完全为空的情形 */
	if (jtnode->fromlist == NIL && jtnode->quals == NULL)
		return true;
	/* 检查更一般的情形 */
	while (IsA(jtnode, FromExpr))
	{
		if (jtnode->quals != NULL)
			return false;
		if (list_length(jtnode->fromlist) != 1)
			return false;
		jtnode = linitial(jtnode->fromlist);
	}
	if (!IsA(jtnode, RangeTblRef))
		return false;

	return true;
}

/*
 * jointree_contains_lateral_outer_refs
 * 		检查连接树过滤条件中不允许的横向引用
 *
 * 如果 restricted 为 false，则允许所有 level-1 Var（但我们仍必须搜索
 * 连接树，因为它可能包含外连接，而在这些外连接之下将会存在限制）。
 * 如果 restricted 为 true，则当连接树中的任何过滤条件包含来自
 * safe_upper_varnos 所列关系之外的 level-1 Var 时，返回 true。
 */
static bool
jointree_contains_lateral_outer_refs(PlannerInfo *root, Node *jtnode,
									 bool restricted,
									 Relids safe_upper_varnos)
{
	if (jtnode == NULL)
		return false;
	if (IsA(jtnode, RangeTblRef))
		return false;
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		/* 首先，递归检查子连接 */
		foreach(l, f->fromlist)
		{
			if (jointree_contains_lateral_outer_refs(root,
													 lfirst(l),
													 restricted,
													 safe_upper_varnos))
				return true;
		}

		/* 然后检查顶层过滤条件 */
		if (restricted &&
			!bms_is_subset(pull_varnos_of_level(root, f->quals, 1),
						   safe_upper_varnos))
			return true;
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		/*
		 * 如果这是一个外连接，我们不得在它内部或下方允许任何上层横向引用。
		 */
		if (j->jointype != JOIN_INNER)
		{
			restricted = true;
			safe_upper_varnos = NULL;
		}

		/* 检查子连接 */
		if (jointree_contains_lateral_outer_refs(root,
												 j->larg,
												 restricted,
												 safe_upper_varnos))
			return true;
		if (jointree_contains_lateral_outer_refs(root,
												 j->rarg,
												 restricted,
												 safe_upper_varnos))
			return true;

		/* 检查 JOIN 的过滤子句 */
		if (restricted &&
			!bms_is_subset(pull_varnos_of_level(root, j->quals, 1),
						   safe_upper_varnos))
			return true;
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
	return false;
}

/*
 * 在查询树中所有需要的位置执行 pullup_replace_vars。
 *
 * 调用者已经用描述应替换引用目标子查询的 Var 的数据填充了 *rvcontext。
 * 此外，如果有外围追加关系，我们还需要其标识。
 */
static void
perform_pullup_replace_vars(PlannerInfo *root,
							pullup_replace_vars_context *rvcontext,
							AppendRelInfo *containing_appendrel)
{
	Query	   *parse = root->parse;
	ListCell   *lc;

	/*
	 * 如果我们正在考虑一个追加关系子子查询（即我们正在上拉的 UNION ALL 成员
	 * 查询），那么此时上层查询中唯一可能引用该子项的部分是关联 AppendRelInfo
	 * 的 translated_vars 列表。而且，我们不想在 AppendRelInfo 中强制使用
	 * PHV --- 其间没有任何外连接。
	 */
	if (containing_appendrel)
	{
		ReplaceWrapOption save_wrap_option = rvcontext->wrap_option;

		rvcontext->wrap_option = REPLACE_WRAP_NONE;
		containing_appendrel->translated_vars = (List *)
			pullup_replace_vars((Node *) containing_appendrel->translated_vars,
								rvcontext);
		rvcontext->wrap_option = save_wrap_option;
		return;
	}

	/*
	 * 用调整后 subtlist 项的副本替换顶层查询中对该子查询输出的所有引用，同时
	 * 注意不要替换连接树的任何结构。（如果能使用 query_tree_mutator，这会
	 * 清晰得多。）我们必须在 targetList、returningList 和 havingQual 中使用
	 * PHV，因为它们必然位于任何外连接之上。replace_vars_in_jointree 会跟踪
	 * 自身在连接树中的位置，并相应地决定是否使用 PHV。
	 */
	parse->targetList = (List *)
		pullup_replace_vars((Node *) parse->targetList, rvcontext);
	parse->returningList = (List *)
		pullup_replace_vars((Node *) parse->returningList, rvcontext);

	if (parse->onConflict)
	{
		parse->onConflict->onConflictSet = (List *)
			pullup_replace_vars((Node *) parse->onConflict->onConflictSet,
								rvcontext);
		parse->onConflict->onConflictWhere =
			pullup_replace_vars(parse->onConflict->onConflictWhere,
								rvcontext);

		/*
		 * 我们假设 ON CONFLICT 的 arbiterElems、arbiterWhere 和 exclRelTlist
		 * 不可能包含对子查询的任何引用。
		 */
	}
	if (parse->mergeActionList)
	{
		foreach(lc, parse->mergeActionList)
		{
			MergeAction *action = lfirst(lc);

			action->qual = pullup_replace_vars(action->qual, rvcontext);
			action->targetList = (List *)
				pullup_replace_vars((Node *) action->targetList, rvcontext);
		}
	}
	parse->mergeJoinCondition = pullup_replace_vars(parse->mergeJoinCondition,
													rvcontext);
	replace_vars_in_jointree((Node *) parse->jointree, rvcontext);
	Assert(parse->setOperations == NULL);
	parse->havingQual = pullup_replace_vars(parse->havingQual, rvcontext);

	/*
	 * 替换追加关系的 translated_vars 列表中的引用。
	 */
	foreach(lc, root->append_rel_list)
	{
		AppendRelInfo *appinfo = (AppendRelInfo *) lfirst(lc);

		appinfo->translated_vars = (List *)
			pullup_replace_vars((Node *) appinfo->translated_vars, rvcontext);
	}

	/*
	 * 替换连接 RTE 的 joinaliasvars 列表以及分组 RTE 的 groupexprs 列表中的
	 * 引用。
	 */
	foreach(lc, parse->rtable)
	{
		RangeTblEntry *otherrte = (RangeTblEntry *) lfirst(lc);

		if (otherrte->rtekind == RTE_JOIN)
			otherrte->joinaliasvars = (List *)
				pullup_replace_vars((Node *) otherrte->joinaliasvars,
									rvcontext);
		else if (otherrte->rtekind == RTE_GROUP)
			otherrte->groupexprs = (List *)
				pullup_replace_vars((Node *) otherrte->groupexprs,
									rvcontext);
	}
}

/*
 * perform_pullup_replace_vars 的辅助例程：对连接树中的每个表达式执行
 * pullup_replace_vars，而不改变连接树结构本身。虽然难看，但别无他法...
 */
static void
replace_vars_in_jointree(Node *jtnode,
						 pullup_replace_vars_context *context)
{
	if (jtnode == NULL)
		return;
	if (IsA(jtnode, RangeTblRef))
	{
		/*
		 * 如果 RangeTblRef 引用的是一个 LATERAL 子查询（且不是我们正在上拉的
		 * 同一个子查询），它可能包含对目标子查询的引用，我们必须予以替换。
		 * 我们通过扫描连接树而非扫描 rtable 来驱动此操作，以便避免处理不再被引用的
		 * RTE。
		 */
		int			varno = ((RangeTblRef *) jtnode)->rtindex;

		if (varno != context->varno)	/* 忽略目标子查询自身 */
		{
			RangeTblEntry *rte = rt_fetch(varno, context->root->parse->rtable);

			Assert(rte != context->target_rte);
			if (rte->lateral)
			{
				switch (rte->rtekind)
				{
					case RTE_RELATION:
						/* 除非使用 tablesample，否则不应标记为 LATERAL */
						Assert(rte->tablesample);
						rte->tablesample = (TableSampleClause *)
							pullup_replace_vars((Node *) rte->tablesample,
												context);
						break;
					case RTE_SUBQUERY:
						rte->subquery =
							pullup_replace_vars_subquery(rte->subquery,
														 context);
						break;
					case RTE_FUNCTION:
						rte->functions = (List *)
							pullup_replace_vars((Node *) rte->functions,
												context);
						break;
					case RTE_TABLEFUNC:
						rte->tablefunc = (TableFunc *)
							pullup_replace_vars((Node *) rte->tablefunc,
												context);
						break;
					case RTE_VALUES:
						rte->values_lists = (List *)
							pullup_replace_vars((Node *) rte->values_lists,
												context);
						break;
					case RTE_JOIN:
					case RTE_CTE:
					case RTE_NAMEDTUPLESTORE:
					case RTE_RESULT:
					case RTE_GROUP:
						/* 这些不应标记为 LATERAL */
						Assert(false);
						break;
				}
			}
		}
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		foreach(l, f->fromlist)
			replace_vars_in_jointree(lfirst(l), context);
		f->quals = pullup_replace_vars(f->quals, context);
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;
		ReplaceWrapOption save_wrap_option = context->wrap_option;

		replace_vars_in_jointree(j->larg, context);
		replace_vars_in_jointree(j->rarg, context);

		/*
		 * 在全连接的连接过滤条件内，为不含变量的表达式使用 PHV。否则，我们无法
		 * 识别上拉的无变量表达式来自连接的哪一侧，这可能导致根本无法生成计划，
		 * 因为没有哪条过滤条件看起来像是可归并连接或可哈希连接的条件。
		 */
		if (j->jointype == JOIN_FULL)
			context->wrap_option = REPLACE_WRAP_VARFREE;

		j->quals = pullup_replace_vars(j->quals, context);

		context->wrap_option = save_wrap_option;
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
}

/*
 * 在整个表达式树中应用上拉变量替换
 *
 * 返回树的修改副本，因此不能用于需要原地替换的地方。
 */
static Node *
pullup_replace_vars(Node *expr, pullup_replace_vars_context *context)
{
	return replace_rte_variables(expr,
								 context->varno, 0,
								 pullup_replace_vars_callback,
								 context,
								 context->outer_hasSubLinks);
}

static Node *
pullup_replace_vars_callback(const Var *var,
							 replace_rte_variables_context *context)
{
	pullup_replace_vars_context *rcon = (pullup_replace_vars_context *) context->callback_arg;
	int			varattno = var->varattno;
	bool		need_phv;
	Node	   *newnode;

	/* 不替换系统列。 */
	if (varattno < InvalidAttrNumber)
		return (Node *) copyObject(var);

	/*
	 * We need a PlaceHolderVar if the Var-to-be-replaced has nonempty
	 * varnullingrels (unless we find below that the replacement expression is
	 * a Var or PlaceHolderVar that we can just add the nullingrels to).  We
	 * also need one if the caller has instructed us that certain expression
	 * replacements need to be wrapped for identification purposes.
	 */
	need_phv = (var->varnullingrels != NULL) ||
		(rcon->wrap_option != REPLACE_WRAP_NONE);

	/*
	 * 如果需要 PlaceHolderVar，我们将修改后的表达式缓存在 rcon->rv_cache[] 中。
	 * 这样做不是为了在此函数内获得任何实质性速度提升，而是为了避免生成具有不同
	 * ID 的相同 PHV。那样会导致运行时重复求值，并可能阻止依赖将同一子查询输出
	 * 的不同引用识别为 equal() 的优化。因此多花一点精力避免这种情况是值得的。
	 *
	 * 缓存项的 phlevelsup = 0 且 phnullingrels = NULL；我们会在下面拷贝它们，
	 * 并针对当前引用位置调整这些值。
	 */
	if (need_phv &&
		varattno >= InvalidAttrNumber &&
		varattno <= list_length(rcon->targetlist) &&
		rcon->rv_cache[varattno] != NULL)
	{
		/* Just copy the entry and fall through to adjust phlevelsup etc */
		newnode = copyObject(rcon->rv_cache[varattno]);
	}
	else
	{
		/*
		 * 生成替换表达式。这会负责展开整行引用，并处理非默认的 varreturningtype。
		 */
		newnode = ReplaceVarFromTargetList(var,
										   rcon->target_rte,
										   rcon->targetlist,
										   rcon->result_relation,
										   REPLACEVARS_REPORT_ERROR,
										   0);

		/* 如有需要则插入 PlaceHolderVar */
		if (need_phv)
		{
			bool		wrap;

			if (rcon->wrap_option == REPLACE_WRAP_ALL)
			{
				/* 调用者要求我们将所有表达式都包装在 PlaceHolderVar 中 */
				wrap = true;
			}
			else if (varattno == InvalidAttrNumber)
			{
				/*
				 * 为整元组引用插入 PlaceHolderVar。注意我们是用一个 PlaceHolderVar 包裹
				 * 整个 RowExpr，而不是为行的每个元素各包一个。这是因为当它被外连接强制
				 * 置空时，我们需要表达式产生 NULL，而不是 ROW(NULL,NULL,...)。
				 */
				wrap = true;
			}
			else if (newnode && IsA(newnode, Var) &&
					 ((Var *) newnode)->varlevelsup == 0)
			{
				/*
				 * 简单的 Var 总是免于被包装，除非它们是对被上拉子查询外部某项的横向引用，
				 * 且被引用的关系不处于同一个最底层置空外连接之下。
				 */
				wrap = false;
				if (rcon->target_rte->lateral &&
					!bms_is_member(((Var *) newnode)->varno, rcon->relids))
				{
					nullingrel_info *nullinfo = rcon->nullinfo;
					int			lvarno = ((Var *) newnode)->varno;

					Assert(lvarno > 0 && lvarno <= nullinfo->rtlength);
					if (!bms_is_subset(nullinfo->nullingrels[rcon->varno],
									   nullinfo->nullingrels[lvarno]))
						wrap = true;
				}
			}
			else if (newnode && IsA(newnode, PlaceHolderVar) &&
					 ((PlaceHolderVar *) newnode)->phlevelsup == 0)
			{
				/* 同样的规则适用于 PlaceHolderVar */
				wrap = false;
				if (rcon->target_rte->lateral &&
					!bms_is_subset(((PlaceHolderVar *) newnode)->phrels,
								   rcon->relids))
				{
					nullingrel_info *nullinfo = rcon->nullinfo;
					Relids		lvarnos = ((PlaceHolderVar *) newnode)->phrels;
					int			lvarno;

					lvarno = -1;
					while ((lvarno = bms_next_member(lvarnos, lvarno)) >= 0)
					{
						Assert(lvarno > 0 && lvarno <= nullinfo->rtlength);
						if (!bms_is_subset(nullinfo->nullingrels[rcon->varno],
										   nullinfo->nullingrels[lvarno]))
						{
							wrap = true;
							break;
						}
					}
				}
			}
			else
			{
				/*
				 * 如果节点包含来自正在上拉的子查询（或与该子查询处于同一最底层置空外连接
				 * 之下的关系）的 Var 或 PlaceHolderVar，且不包含任何非严格构造，那么
				 * 我们可以向这些 Var/PHV 添加所需的 nullingrels，而不必在顶层添加一个
				 * PHV。（这本质上是上述针对裸 Var 和 PHV 情形的推广。）
				 *
				 * 这项检查开销稍大，但它避免了在 nullingrels 稍后被外连接化简重新移除的
				 * 情况下让计划变差。
				 *
				 * 注意，只要包含横向引用的表达式同时也包含来自该子查询（或与该子查询处于
				 * 同一最底层置空外连接之下的关系）的 Var/PHV，我们就不强制包装它。这没有
				 * 问题，因为存在仅限严格构造的限制：如果这些 Var/PHV 被外连接强制置为
				 * NULL，那么无论横向引用是什么，表达式的最终结果也将是 NULL。因此没有必要
				 * 强制该表达式在外连接之下求值。这可能是一项非常有价值的优化，因为它也许
				 * 能让我们避免使用嵌套循环来向下传递横向引用。
				 *
				 * 这一分析还可以更严格：特别是，隐藏在较低层 PlaceHolderVar 中的非严格
				 * 构造并不是再添加一个 PHV 的理由。但目前看来不值得为更精确而增加代码。
				 * 这也是为何最好在上述分支而非此分支中处理裸 PHV。我们也更倾向于在单独分支
				 * 中处理裸 Var，因为这样更廉价，且与 PHV 的处理相平行。
				 *
				 * 对于 LATERAL 子查询，我们必须检查该节点的实际 Var 成员资格；但如果它是
				 * 非横向的，那么任何零级 Var 都必然属于该子查询。
				 */
				bool		contain_nullable_vars = false;

				if (!rcon->target_rte->lateral)
				{
					if (contain_vars_of_level(newnode, 0))
						contain_nullable_vars = true;
				}
				else
				{
					Relids		all_varnos;

					all_varnos = pull_varnos(rcon->root, newnode);
					if (bms_overlap(all_varnos, rcon->relids))
						contain_nullable_vars = true;
					else
					{
						nullingrel_info *nullinfo = rcon->nullinfo;
						int			varno;

						varno = -1;
						while ((varno = bms_next_member(all_varnos, varno)) >= 0)
						{
							Assert(varno > 0 && varno <= nullinfo->rtlength);
							if (bms_is_subset(nullinfo->nullingrels[rcon->varno],
											  nullinfo->nullingrels[varno]))
							{
								contain_nullable_vars = true;
								break;
							}
						}
					}
				}

				if (contain_nullable_vars &&
					!contain_nonstrict_functions(newnode))
				{
					/* 无需包装 */
					wrap = false;
				}
				else
				{
					/* 否则将其包装在 PlaceHolderVar 中 */
					wrap = true;
				}
			}

			if (wrap)
			{
				newnode = (Node *)
					make_placeholder_expr(rcon->root,
										  (Expr *) newnode,
										  bms_make_singleton(rcon->varno));

				/*
				 * 如有可能则将其缓存（即如果 attno 在范围内，而它大概总是如此）。
				 */
				if (varattno >= InvalidAttrNumber &&
					varattno <= list_length(rcon->targetlist))
					rcon->rv_cache[varattno] = copyObject(newnode);
			}
		}
	}

	/* 将所有 varnullingrels 传播到替换表达式中 */
	if (var->varnullingrels != NULL)
	{
		if (IsA(newnode, Var))
		{
			Var		   *newvar = (Var *) newnode;

			Assert(newvar->varlevelsup == 0);
			newvar->varnullingrels = bms_add_members(newvar->varnullingrels,
													 var->varnullingrels);
		}
		else if (IsA(newnode, PlaceHolderVar))
		{
			PlaceHolderVar *newphv = (PlaceHolderVar *) newnode;

			Assert(newphv->phlevelsup == 0);
			newphv->phnullingrels = bms_add_members(newphv->phnullingrels,
													var->varnullingrels);
		}
		else
		{
			/*
			 * 表达式中应该存在我们可以修改的 Var/PHV。子查询的 Var/PHV 应该加上完整的
			 * var->varnullingrels，但如果表达式中存在横向引用，则只能用可能适用于它们
			 * 的 nullingrels 进行标记。（这对应于这样一个事实：该表达式现在将在我们正在
			 * 替换的 Var 所在的连接层级求值；横向引用向上冒泡经过的外连接数量可能少于
			 * 子查询的 Var。根据上述讨论，我们仍将得到正确答案。）对于不同的横向关系，
			 * 该 relid 集合可能不同，因此我们必须对每一个都执行此工作。
			 *
			 * （目前，is_simple_subquery() 中的限制意味着我们最多只需从横向引用的
			 * nullingrels 中移除最底层外连接的 relid。不过将来我们可能会放宽这些限制，
			 * 所以这里按正确的方式处理。）
			 */
			if (rcon->target_rte->lateral)
			{
				nullingrel_info *nullinfo = rcon->nullinfo;
				Relids		lvarnos;
				int			lvarno;

				/*
				 * 识别 newnode 中使用的横向 varno。我们必须在将 var->varnullingrels 注入
				 * 树中之前完成这一步。
				 */
				lvarnos = pull_varnos(rcon->root, newnode);
				lvarnos = bms_del_members(lvarnos, rcon->relids);
				/* 对每一个，添加相关的 nullingrels（如有） */
				lvarno = -1;
				while ((lvarno = bms_next_member(lvarnos, lvarno)) >= 0)
				{
					Relids		lnullingrels;

					Assert(lvarno > 0 && lvarno <= nullinfo->rtlength);
					lnullingrels = bms_intersect(var->varnullingrels,
												 nullinfo->nullingrels[lvarno]);
					if (!bms_is_empty(lnullingrels))
						newnode = add_nulling_relids(newnode,
													 bms_make_singleton(lvarno),
													 lnullingrels);
				}
			}

			/* 最后，处理子查询自身的 Var/PHV */
			newnode = add_nulling_relids(newnode,
										 rcon->relids,
										 var->varnullingrels);
			/* 断言我们确实已将 varnullingrels 放入表达式中 */
			Assert(bms_is_subset(var->varnullingrels,
								 pull_varnos(rcon->root, newnode)));
		}
	}

	/* 如果被替换的 Var 位于子查询内，必须调整 varlevelsup */
	if (var->varlevelsup > 0)
		IncrementVarSublevelsUp(newnode, var->varlevelsup, 0);

	return newnode;
}

/*
 * 对子查询应用上拉变量替换
 *
 * 此函数需要与 pullup_replace_vars() 区分开来，因为 replace_rte_variables
 * 会认为在进入 Query 之前不应递增 sublevels_up；因此我们需要以
 * sublevels_up == 1 调用它。
 */
static Query *
pullup_replace_vars_subquery(Query *query,
							 pullup_replace_vars_context *context)
{
	Assert(IsA(query, Query));
	return (Query *) replace_rte_variables((Node *) query,
										   context->varno, 1,
										   pullup_replace_vars_callback,
										   context,
										   NULL);
}


/*
 * flatten_simple_union_all
 * 		尝试将顶层 UNION ALL 结构优化为追加关系
 *
 * 如果查询的 setOperations 树完全由简单的 UNION ALL 操作组成，则将其扁平化
 * 为追加关系，我们可以比通用 setops 情形更智能地处理它。否则什么也不做。
 *
 * 在大多数情况下，这只可能对顶层查询成功，因为对于 FROM 中的子查询，
 * 父查询调用 pull_up_subqueries 时应该已经通过 pull_up_simple_union_all
 * 扁平化了该 UNION。但也有少数情形可以在这里支持而不在那条代码路径中支持，
 * 例如子查询还包含 ORDER BY 时。
 */
void
flatten_simple_union_all(PlannerInfo *root)
{
	Query	   *parse = root->parse;
	SetOperationStmt *topop;
	Node	   *leftmostjtnode;
	int			leftmostRTI;
	RangeTblEntry *leftmostRTE;
	int			childRTI;
	RangeTblEntry *childRTE;
	RangeTblRef *rtr;

	/* 除非查询具有 setops，否则不应调用 */
	topop = castNode(SetOperationStmt, parse->setOperations);
	Assert(topop);

	/* 无法优化掉递归 UNION */
	if (root->hasRecursion)
		return;

	/*
	 * 递归检查集合操作树。如果不是全部为列类型相同的 UNION ALL，则放弃。
	 */
	if (!is_simple_union_all_recurse((Node *) topop, parse, topop->colTypes))
		return;

	/*
	 * 定位集合操作树中最左侧的叶子查询。上层查询的所有 Var 都引用此 RTE
	 * （参见 transformSetOperationStmt）。
	 */
	leftmostjtnode = topop->larg;
	while (leftmostjtnode && IsA(leftmostjtnode, SetOperationStmt))
		leftmostjtnode = ((SetOperationStmt *) leftmostjtnode)->larg;
	Assert(leftmostjtnode && IsA(leftmostjtnode, RangeTblRef));
	leftmostRTI = ((RangeTblRef *) leftmostjtnode)->rtindex;
	leftmostRTE = rt_fetch(leftmostRTI, parse->rtable);
	Assert(leftmostRTE->rtekind == RTE_SUBQUERY);

	/*
	 * 创建最左侧 RTE 的副本并将其添加到 rtable 中。该副本将作为追加关系的成员
	 * 代表最左侧的叶子查询；原始 RTE 将代表整个追加关系。（我们必须这样做，
	 * 因为上层查询的 Var 必须被视为引用整个追加关系。）
	 */
	childRTE = copyObject(leftmostRTE);
	parse->rtable = lappend(parse->rtable, childRTE);
	childRTI = list_length(parse->rtable);

	/* 修改集合操作树以引用子副本 */
	((RangeTblRef *) leftmostjtnode)->rtindex = childRTI;

	/* 修改原最左侧 RTE，将其标记为追加关系父节点 */
	leftmostRTE->inh = true;

	/*
	 * 为该追加关系构建一个 RangeTblRef，并将其插入 FROM 中。setops 树的顶层
	 * Query 最初应该具有空的 FromClause。
	 */
	rtr = makeNode(RangeTblRef);
	rtr->rtindex = leftmostRTI;
	Assert(parse->jointree->fromlist == NIL);
	parse->jointree->fromlist = list_make1(rtr);

	/*
	 * 现在假装查询没有 setops。我们必须在尝试执行子查询上拉之前这样做，
	 * 因为 pull_up_simple_subquery 中存在 Assert。
	 */
	parse->setOperations = NULL;

	/*
	 * 构建 AppendRelInfo 信息，并对 UNION ALL 的叶子查询应用 pull_up_subqueries。
	 * （现在必须这样做，因为它们之前未被连接树引用，因此被主调用
	 * pull_up_subqueries 漏掉了。）
	 */
	pull_up_union_leaf_queries((Node *) topop, root, leftmostRTI, parse, 0);
}


/*
 * reduce_outer_joins
 * 		尝试将外连接化简为普通内连接。
 *
 * 这里的思路是，对于类似
 * 		SELECT ... FROM a LEFT JOIN b ON (...) WHERE b.y = 42;
 * 的查询，如果 WHERE 中的 "=" 操作符是严格的（strict），我们就可以将
 * LEFT JOIN 化简为普通 JOIN。对于 LEFT JOIN 为 b 的列填入 NULL 的任何行，
 * 严格操作符都会返回 NULL，导致外层 WHERE 失败。因此，连接从一开始就没有
 * 必要生成空值扩展行 --- 这使其成为普通连接而非外连接。（这种场景在手写
 * 查询中可能不太常见，但在将过滤条件向下推入复杂视图时则相当可能出现。）
 *
 * 更一般地，如果过滤条件树中外连接之上有某条严格过滤条件将连接可置空侧的
 * 某个 Var 约束为非空，那么该外连接的强度就可以降低。（对于 FULL 连接，
 * 这一规则分别适用于每一侧。）
 *
 * 我们在此应用的另一项转换是识别类似
 * 		SELECT ... FROM a LEFT JOIN b ON (a.x = b.y) WHERE b.z IS NULL;
 * 的情形。如果我们能够证明 b.z 对任何匹配行都必然非空——要么因为连接子句
 * 对 b.z 是严格的且 b.z 恰好是连接键 b.y，要么因为表约束将 b.z 定义为
 * NOT NULL 且它不会因较低层外连接而可置空——那么只有空值扩展行才能通过
 * 上层 WHERE，我们便可以断定查询实际指定的是一个反半连接（anti-semijoin）。
 * 我们将连接类型从 JOIN_LEFT 改为 JOIN_ANTI。IS NULL 子句随后变为冗余，
 * 并在此阶段结束时被移除；参见 remove_redundant_nullability_quals。
 *
 * 此外，我们通过翻转 JOIN_RIGHT 使其变为 JOIN_LEFT 来消除 JOIN_RIGHT 情形。
 * 这在此处和一些后续规划器例程中节省了代码；主要好处是减少了可能出现在
 * SpecialJoinInfo 节点中的连接类型数量。注意，通过再次交换输入，我们仍然
 * 可以生成使用 JOIN_RIGHT（或 JOIN_RIGHT_ANTI）的 Path 和 Plan。
 *
 * 为了便于识别严格过滤子句，我们要求此例程在表达式预处理（即过滤条件
 * 规范化和 JOIN 别名 Var 展开）之后运行。
 */
void
reduce_outer_joins(PlannerInfo *root)
{
	reduce_outer_joins_pass1_state *state1;
	reduce_outer_joins_pass2_state state2;
	ListCell   *lc;

	/*
	 * 为避免对超出必要数量的过滤条件执行严格性检查，我们希望一旦当前点下方
	 * 不再有外连接就停止向下遍历连接树。这一考量迫使我们采用两遍处理过程。
	 * 第一遍收集以下信息：每个连接子句每一侧下方出现哪些基关系、每个连接子句
	 * 每一侧下方是否存在外连接、以及哪些基关系来自那些外连接的可置空侧。
	 * 第二遍检查过滤子句，并在向下遍历树的过程中修改连接类型。
	 */
	state1 = reduce_outer_joins_pass1((Node *) root->parse->jointree);

	/* 如果没有外连接，planner.c 本不该调用我 */
	if (state1 == NULL || !state1->contains_outer)
		elog(ERROR, "so where are the outer joins?");

	state2.inner_reduced = NULL;
	state2.partial_reduced = NIL;
	state2.anti_reduced = NULL;

	reduce_outer_joins_pass2((Node *) root->parse->jointree,
							 state1, &state2,
							 root, NULL, NIL);

	/*
	 * 如果我们成功降低了任何外连接的强度，就必须移除将那些连接作为置空关系的
	 * 引用。为了简化起见，也因为我们可以在对解析树的单次遍历中处理所有完全化简
	 * 的连接，这作为额外的一遍处理。
	 */
	if (!bms_is_empty(state2.inner_reduced))
	{
		root->parse = (Query *)
			remove_nulling_relids((Node *) root->parse,
								  state2.inner_reduced,
								  NULL);
		/* append_rel_list 中也可能存在引用 */
		root->append_rel_list = (List *)
			remove_nulling_relids((Node *) root->append_rel_list,
								  state2.inner_reduced,
								  NULL);
	}

	/*
	 * 部分化简的全连接必须逐一处理，因为它们各自需要不同的 except_relids 设置。
	 */
	foreach(lc, state2.partial_reduced)
	{
		reduce_outer_joins_partial_state *statep = lfirst(lc);
		Relids		full_join_relids = bms_make_singleton(statep->full_join_rti);

		root->parse = (Query *)
			remove_nulling_relids((Node *) root->parse,
								  full_join_relids,
								  statep->unreduced_side);
		root->append_rel_list = (List *)
			remove_nulling_relids((Node *) root->append_rel_list,
								  full_join_relids,
								  statep->unreduced_side);
	}

	/*
	 * 最后，移除因将外连接化简为反连接而变得冗余的任何过滤条件。
	 */
	if (!bms_is_empty(state2.anti_reduced))
		remove_redundant_nullability_quals((Node *) root->parse->jointree,
										   state2.anti_reduced);
}

/*
 * remove_redundant_nullability_quals
 * 		移除因将外连接化简为反连接而变得冗余的过滤条件。
 *
 * 对下层反连接可置空侧某个 Var 的 IS NULL 过滤条件必然为真。保留此类过滤
 * 条件不算错误，但它会生成虚假的选择率估算，并可能阻止连接移除后续移除
 * 它所引用的关系。
 */
static void
remove_redundant_nullability_quals(Node *jtnode, Relids antijoins)
{
	if (jtnode == NULL)
		return;
	if (IsA(jtnode, RangeTblRef))
	{
		/* 此处无事可做 */
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		foreach(l, f->fromlist)
			remove_redundant_nullability_quals(lfirst(l), antijoins);
		f->quals = strip_redundant_nullability_quals(f->quals, antijoins);
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		remove_redundant_nullability_quals(j->larg, antijoins);
		remove_redundant_nullability_quals(j->rarg, antijoins);
		j->quals = strip_redundant_nullability_quals(j->quals, antijoins);
	}
	else
		elog(ERROR, "unrecognized jointree node type: %d",
			 (int) nodeTag(jtnode));
}

/*
 * strip_redundant_nullability_quals
 * 		从单个隐式 AND 过滤条件列表中剥离冗余的 IS NULL 过滤条件。
 */
static Node *
strip_redundant_nullability_quals(Node *quals, Relids antijoins)
{
	List	   *newquals = NIL;

	foreach_ptr(Node, clause, castNode(List, quals))
	{
		Var		   *var = find_forced_null_var(clause);

		if (var && bms_overlap(var->varnullingrels, antijoins))
			continue;
		newquals = lappend(newquals, clause);
	}
	return (Node *) newquals;
}

/*
 * reduce_outer_joins_pass1 - 阶段 1 数据收集
 *
 * 返回描述给定连接树节点的状态节点。
 */
static reduce_outer_joins_pass1_state *
reduce_outer_joins_pass1(Node *jtnode)
{
	reduce_outer_joins_pass1_state *result;

	result = palloc_object(reduce_outer_joins_pass1_state);
	result->relids = NULL;
	result->contains_outer = false;
	result->nullable_rels = NULL;
	result->sub_states = NIL;

	if (jtnode == NULL)
		return result;
	if (IsA(jtnode, RangeTblRef))
	{
		int			varno = ((RangeTblRef *) jtnode)->rtindex;

		result->relids = bms_make_singleton(varno);
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		foreach(l, f->fromlist)
		{
			reduce_outer_joins_pass1_state *sub_state;

			sub_state = reduce_outer_joins_pass1(lfirst(l));
			result->relids = bms_add_members(result->relids,
											 sub_state->relids);
			result->contains_outer |= sub_state->contains_outer;
			result->nullable_rels = bms_add_members(result->nullable_rels,
													sub_state->nullable_rels);
			result->sub_states = lappend(result->sub_states, sub_state);
		}
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;
		reduce_outer_joins_pass1_state *left_state;
		reduce_outer_joins_pass1_state *right_state;

		/* 递归处理子节点 */
		left_state = reduce_outer_joins_pass1(j->larg);
		right_state = reduce_outer_joins_pass1(j->rarg);

		/* result->relids 中不需要连接自身的 RT 下标 */
		result->relids = bms_union(left_state->relids, right_state->relids);

		/* 存储子节点状态以供第 2 遍使用 */
		result->sub_states = list_make2(left_state, right_state);

		/* 收集外连接信息 */
		switch (j->jointype)
		{
			case JOIN_INNER:
			case JOIN_SEMI:
				/* 无新的可空性；传播来自子节点的状态 */
				result->contains_outer = left_state->contains_outer ||
					right_state->contains_outer;
				result->nullable_rels = bms_union(left_state->nullable_rels,
												  right_state->nullable_rels);
				break;
			case JOIN_LEFT:
			case JOIN_ANTI:
				/* 右侧（RHS）可置空；左侧（LHS）保持现有状态 */
				result->contains_outer = true;
				result->nullable_rels = bms_union(left_state->nullable_rels,
												  right_state->relids);
				break;
			case JOIN_RIGHT:
				/* 左侧（LHS）可置空；右侧（RHS）保持现有状态 */
				result->contains_outer = true;
				result->nullable_rels = bms_union(left_state->relids,
												  right_state->nullable_rels);
				break;
			case JOIN_FULL:
				/* 两侧都可置空 */
				result->contains_outer = true;
				result->nullable_rels = bms_union(left_state->relids,
												  right_state->relids);
				break;
			default:
				elog(ERROR, "unrecognized join type: %d",
					 (int) j->jointype);
				break;
		}
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
	return result;
}

/*
 * reduce_outer_joins_pass2 - 阶段 2 处理
 *
 * 	jtnode：当前连接树节点
 * 	state1：阶段 1 为此节点收集的状态数据
 * 	state2：用于累积成功化简的连接信息
 * 	root：顶层规划器状态
 * 	nonnullable_rels：被上层过滤条件强制非空的基关系 relid 集合
 * 	forced_null_vars：被上层过滤条件强制置空的 Var 多重位图集
 *
 * 在 state2 中返回有关成功简化的外连接的信息。所有完全化简为内连接的连接
 * 都会添加到 state2->inner_reduced，变为反连接的连接会添加到
 * state2->anti_reduced。如果全连接被化简为左连接，它还需要在
 * state2->partial_reduced 中拥有自己的表项，因为那需要定制处理以仅移除
 * 正确的 nullingrel 标记。
 */
static void
reduce_outer_joins_pass2(Node *jtnode,
						 reduce_outer_joins_pass1_state *state1,
						 reduce_outer_joins_pass2_state *state2,
						 PlannerInfo *root,
						 Relids nonnullable_rels,
						 List *forced_null_vars)
{
	/*
	 * 第 2 遍绝不应下降到空子节点或基关系，因为它只在标记为 contains_outer
	 * 的子树上调用。
	 */
	if (jtnode == NULL)
		elog(ERROR, "reached empty jointree");
	if (IsA(jtnode, RangeTblRef))
		elog(ERROR, "reached base rel");
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;
		ListCell   *s;
		Relids		pass_nonnullable_rels;
		List	   *pass_forced_null_vars;

		/* 扫描过滤条件以查看能否添加任何约束 */
		pass_nonnullable_rels = find_nonnullable_rels(f->quals);
		pass_nonnullable_rels = bms_add_members(pass_nonnullable_rels,
												nonnullable_rels);
		pass_forced_null_vars = find_forced_null_vars(f->quals);
		pass_forced_null_vars = mbms_add_members(pass_forced_null_vars,
												 forced_null_vars);
		/* 继续递归 --- 但仅进入值得关注的子树 */
		Assert(list_length(f->fromlist) == list_length(state1->sub_states));
		forboth(l, f->fromlist, s, state1->sub_states)
		{
			reduce_outer_joins_pass1_state *sub_state = lfirst(s);

			if (sub_state->contains_outer)
				reduce_outer_joins_pass2(lfirst(l), sub_state,
										 state2, root,
										 pass_nonnullable_rels,
										 pass_forced_null_vars);
		}
		bms_free(pass_nonnullable_rels);
		/* 遗憾的是，无法如此轻松地清理 Var 列表 */
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;
		int			rtindex = j->rtindex;
		JoinType	jointype = j->jointype;
		reduce_outer_joins_pass1_state *left_state = linitial(state1->sub_states);
		reduce_outer_joins_pass1_state *right_state = lsecond(state1->sub_states);

		/* 能否简化此连接？ */
		switch (jointype)
		{
			case JOIN_INNER:
				break;
			case JOIN_LEFT:
				if (bms_overlap(nonnullable_rels, right_state->relids))
					jointype = JOIN_INNER;
				break;
			case JOIN_RIGHT:
				if (bms_overlap(nonnullable_rels, left_state->relids))
					jointype = JOIN_INNER;
				break;
			case JOIN_FULL:
				if (bms_overlap(nonnullable_rels, left_state->relids))
				{
					if (bms_overlap(nonnullable_rels, right_state->relids))
						jointype = JOIN_INNER;
					else
					{
						jointype = JOIN_LEFT;
						/* 同时在 state2 中报告部分化简 */
						report_reduced_full_join(state2, rtindex,
												 right_state->relids);
					}
				}
				else
				{
					if (bms_overlap(nonnullable_rels, right_state->relids))
					{
						jointype = JOIN_RIGHT;
						/* 同时在 state2 中报告部分化简 */
						report_reduced_full_join(state2, rtindex,
												 left_state->relids);
					}
				}
				break;
			case JOIN_SEMI:
			case JOIN_ANTI:

				/*
				 * 这些只能由 pull_up_sublinks 引入，因此上层过滤条件不可能引用它们的右侧，
				 * 也没有必要检查。我们目前不预期看到 JOIN_RIGHT_SEMI 或 JOIN_RIGHT_ANTI。
				 */
				break;
			default:
				elog(ERROR, "unrecognized join type: %d",
					 (int) jointype);
				break;
		}

		/*
		 * 将 JOIN_RIGHT 转换为 JOIN_LEFT。注意在我们将 JOIN_FULL 化简为
		 * JOIN_RIGHT 的情形下，这将意味着 JoinExpr 不再匹配为表示合并连接变量而
		 * 构建的任何 CoalesceExpr 的内部顺序。我们目前不关心这一点，但要对此保持
		 * 警惕 ...
		 */
		if (jointype == JOIN_RIGHT)
		{
			Node	   *tmparg;

			tmparg = j->larg;
			j->larg = j->rarg;
			j->rarg = tmparg;
			jointype = JOIN_LEFT;
			right_state = linitial(state1->sub_states);
			left_state = lsecond(state1->sub_states);
		}

		/*
		 * 查看能否将 JOIN_LEFT 化简为 JOIN_ANTI。如果 RHS 的任何 Var 被更高层的
		 * 过滤条件强制置空，但其本身已知不可为空，就属于这种情形。我们通过两种方式
		 * 检测：查看连接自身的过滤条件对该 Var 是否严格，或者检查该 Var 是否被表
		 * 约束定义为 NOT NULL（小心排除因较低层外连接而可置空的 Var）。在任一情形
		 * 下，满足高层过滤子句对 NULL 要求的唯一途径都是连接匹配失败并生成空值扩展
		 * 行。因此，我们可以将其视为反连接。
		 */
		if (jointype == JOIN_LEFT && forced_null_vars != NIL)
		{
			List	   *nonnullable_vars;
			Bitmapset  *overlap;

			/* 查找 j->quals 中在已连接行里必须非空的 Var */
			nonnullable_vars = find_nonnullable_vars(j->quals);

			/*
			 * 仅检查 nonnullable_vars 与 forced_null_vars 是否重叠是不够的：我们需要
			 * 知道重叠部分是否包含任何 RHS 变量。
			 *
			 * 同时检查是否有任何被强制置空的 Var 被表约束定义为 NOT NULL。
			 */
			overlap = mbms_overlap_sets(nonnullable_vars, forced_null_vars);
			if (bms_overlap(overlap, right_state->relids) ||
				has_notnull_forced_var(root, forced_null_vars, right_state))
				jointype = JOIN_ANTI;
		}

		/*
		 * 如有连接类型变更，将其同时应用到连接树节点和 RTE。此外，如果将 RTE 改为
		 * INNER，则将其 RTI 添加到 inner_reduced；如果改为 ANTI，则将其 RTI 添加到
		 * anti_reduced。
		 */
		if (rtindex && jointype != j->jointype)
		{
			RangeTblEntry *rte = rt_fetch(rtindex, root->parse->rtable);

			Assert(rte->rtekind == RTE_JOIN);
			Assert(rte->jointype == j->jointype);
			rte->jointype = jointype;
			if (jointype == JOIN_INNER)
				state2->inner_reduced = bms_add_member(state2->inner_reduced,
													   rtindex);
			else if (jointype == JOIN_ANTI)
				state2->anti_reduced = bms_add_member(state2->anti_reduced,
													  rtindex);
		}
		j->jointype = jointype;

		/* 仅当下方还有更多工作要做时才递归 */
		if (left_state->contains_outer || right_state->contains_outer)
		{
			Relids		local_nonnullable_rels;
			List	   *local_forced_null_vars;
			Relids		pass_nonnullable_rels;
			List	   *pass_forced_null_vars;

			/*
			 * 如果此连接（现在）是内连接，我们可以将其过滤条件提供的所有约束添加到从
			 * 上方获得的约束中。但如果它是外连接，我们只能将局部约束向下传递到可置空侧，
			 * 因为外连接从不会消除来自其非可置空侧的任何行。此外，将上层约束传入可置空侧
			 * 毫无意义，因为如果真有此类约束，我们早就能够化简该连接了。（对于上层强制
			 * 置空约束，我们*不得*将其传入可置空侧 --- 它们要么在此处生效，要么不生效。）
			 * 结果是，对于外连接的子节点，我们只传递局部约束或上层约束之一，绝不同时
			 * 传递两者。
			 *
			 * 注意，SEMI 连接在这里的作用与内连接类似：同时向下传递局部约束和上层约束
			 * 是可以的。（不可能有任何上层约束影响其内侧，但为了避免传递它们而专门写
			 * 一条代码路径不值得。）
			 *
			 * 在 FULL 连接处，我们只是放弃并什么都不向下传递 --- 有可能做得更聪明吗？
			 */
			if (jointype != JOIN_FULL)
			{
				local_nonnullable_rels = find_nonnullable_rels(j->quals);
				local_forced_null_vars = find_forced_null_vars(j->quals);
				if (jointype == JOIN_INNER || jointype == JOIN_SEMI)
				{
					/* 可以合并上层约束与局部约束 */
					local_nonnullable_rels = bms_add_members(local_nonnullable_rels,
															 nonnullable_rels);
					local_forced_null_vars = mbms_add_members(local_forced_null_vars,
															  forced_null_vars);
				}
			}
			else
			{
				/* 计算这些没有用处 */
				local_nonnullable_rels = NULL;
				local_forced_null_vars = NIL;
			}

			if (left_state->contains_outer)
			{
				if (jointype == JOIN_INNER || jointype == JOIN_SEMI)
				{
					/* 传递局部约束与上层约束的并集 */
					pass_nonnullable_rels = local_nonnullable_rels;
					pass_forced_null_vars = local_forced_null_vars;
				}
				else if (jointype != JOIN_FULL) /* 即 LEFT 或 ANTI */
				{
					/* 不能将局部约束传递给非可置空侧 */
					pass_nonnullable_rels = nonnullable_rels;
					pass_forced_null_vars = forced_null_vars;
				}
				else
				{
					/* 没有约束能穿透 JOIN_FULL */
					pass_nonnullable_rels = NULL;
					pass_forced_null_vars = NIL;
				}
				reduce_outer_joins_pass2(j->larg, left_state,
										 state2, root,
										 pass_nonnullable_rels,
										 pass_forced_null_vars);
			}

			if (right_state->contains_outer)
			{
				if (jointype != JOIN_FULL)	/* 即 INNER/LEFT/SEMI/ANTI */
				{
					/* 按上述注释传递适当约束 */
					pass_nonnullable_rels = local_nonnullable_rels;
					pass_forced_null_vars = local_forced_null_vars;
				}
				else
				{
					/* 没有约束能穿透 JOIN_FULL */
					pass_nonnullable_rels = NULL;
					pass_forced_null_vars = NIL;
				}
				reduce_outer_joins_pass2(j->rarg, right_state,
										 state2, root,
										 pass_nonnullable_rels,
										 pass_forced_null_vars);
			}
			bms_free(local_nonnullable_rels);
		}
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
}

/* reduce_outer_joins_pass2 的辅助函数 */
static void
report_reduced_full_join(reduce_outer_joins_pass2_state *state2,
						 int rtindex, Relids relids)
{
	reduce_outer_joins_partial_state *statep;

	statep = palloc_object(reduce_outer_joins_partial_state);
	statep->full_join_rti = rtindex;
	statep->unreduced_side = relids;
	state2->partial_reduced = lappend(state2->partial_reduced, statep);
}

/*
 * has_notnull_forced_var
 * 		检查 "forced_null_vars" 是否包含属于 "right_state" 所指示子树的、
 * 		并且因表约束而已知不可为空的任何 Var。
 *
 * 注意，我们还必须考虑 NOT NULL Var 可能被较低层外连接置空的情形。
 *
 * reduce_outer_joins_pass2 的辅助函数。
 */
static bool
has_notnull_forced_var(PlannerInfo *root, List *forced_null_vars,
					   reduce_outer_joins_pass1_state *right_state)
{
	int			varno = -1;

	foreach_node(Bitmapset, attrs, forced_null_vars)
	{
		RangeTblEntry *rte;
		Bitmapset  *notnullattnums;
		Bitmapset  *forcednullattnums = NULL;
		int			attno;

		varno++;

		/* 跳过空位图 */
		if (bms_is_empty(attrs))
			continue;

		/* 跳过不属于目标关系的 Var */
		if (!bms_is_member(varno, right_state->relids))
			continue;

		/*
		 * 跳过可能被给定子树内较低层外连接置空的 Var。即使模式将其定义为 NOT NULL，
		 * 这些 Var 也可能是 NULL。
		 */
		if (bms_is_member(varno, right_state->nullable_rels))
			continue;

		/*
		 * 遍历各属性，并用 FirstLowInvalidHeapAttributeNumber 调整位图下标以获取
		 * 实际属性号。
		 */
		attno = -1;
		while ((attno = bms_next_member(attrs, attno)) >= 0)
		{
			AttrNumber	real_attno = attno + FirstLowInvalidHeapAttributeNumber;

			/* 系统列不可能为 NULL */
			if (real_attno < 0)
				return true;

			forcednullattnums = bms_add_member(forcednullattnums, real_attno);
		}

		rte = rt_fetch(varno, root->parse->rtable);

		/* 我们只能对普通关系进行推理 */
		if (rte->rtekind != RTE_RELATION)
		{
			bms_free(forcednullattnums);
			continue;
		}

		/*
		 * 我们必须跳过继承父表，因为某些子表可能对某列有 NOT NULL 约束而其他子表
		 * 没有。不过对于分区表不可能发生这种情况。
		 */
		if (rte->inh && rte->relkind != RELKIND_PARTITIONED_TABLE)
		{
			bms_free(forcednullattnums);
			continue;
		}

		/* 获取此关系的列非空约束信息 */
		notnullattnums = find_relation_notnullatts(root, rte->relid);

		/*
		 * 检查是否有任何被强制置空的属性被表约束定义为 NOT NULL。
		 */
		if (bms_overlap(notnullattnums, forcednullattnums))
		{
			bms_free(forcednullattnums);
			return true;
		}

		bms_free(forcednullattnums);
	}

	return false;
}


/*
 * remove_useless_result_rtes
 * 		尝试从连接树中移除 RTE_RESULT RTE。
 * 		另外，在可能时消除单子节点 FromExpr。
 *
 * 利用 RTE_RESULT 恰好返回一行且没有输出列这一知识，我们可以从连接树中移除
 * RTE_RESULT 项。因此，如果某个 RTE_RESULT 与其他任何东西做内连接，我们
 * 就可以将其删除。对某些外连接情形也可以做优化，详见下文。
 *
 * 此遍处理还会在可能时用其子节点替换单子节点 FromExpr。应该在这里而不是
 * 更早执行这一操作，是因为移除 RTE_RESULT 可能会将多子节点 FromExpr 缩减为
 * 只有一个子节点。如果该 FromExpr 的过滤条件为空，或者在语义上允许将过滤
 * 条件合并到父节点中，我们就可以移除该 FromExpr。虽然移除不必要的连接树节点
 * 有一点微小的效率价值，但真正的原因在于消除以下情形：某个外连接节点的可置空侧
 * 是一个只有一个子节点、且该子节点是另一个外连接的 FromExpr。为了正确判断
 * 这两个外连接能否交换，deconstruct_jointree() 必须将此类 FromExpr 的任何
 * 过滤条件视为上层外连接的退化过滤条件。最好的办法是让它们真的*成为*上层
 * 连接的过滤条件：删掉 FromExpr，并将过滤条件提升到上层连接的过滤条件中。
 * （注意，当中间 FromExpr 有多个子节点时不存在风险，因为那时它代表一个
 * 不能与上层外连接交换的内连接。）既然我们必须这样做，不妨在各处都消除此类
 * FromExpr。
 *
 * 其中部分优化依赖于识别 FromExpr 和 JoinExpr 的空（常量为真）过滤条件。
 * 这使得在表达式预处理之后应用这一优化遍很有用，因为预处理已经消除了常量为真
 * 的过滤条件，从而让更多情形能够被识别为可优化。此外，出现 RTE_RESULT 的常见
 * 原因在于我们上拉了子查询或 VALUES 子句，从而很可能将 Var 替换为了常量，
 * 使过滤条件更有可能被化简为常量为真。另外，由于某些优化依赖于外连接类型，
 * 最好先执行 reduce_outer_joins()。
 *
 * 引用某个 RTE_RESULT RTE 的 PlaceHolderVar 会对此过程造成障碍：我们必须
 * 从 PHV 的 phrels 中移除该 RTE_RESULT 的 relid，但不得将 phrels 集合缩减
 * 为空。如果会发生这种情况，且该 RTE_RESULT 是外连接的直接子节点，我们必须
 * 放弃并不移除该 RTE_RESULT：没有别的地方可以求值该 PlaceHolderVar。（也就
 * 是说，在这种情形下该 RTE_RESULT *确实*有输出列。）但如果该 RTE_RESULT 是
 * 内连接的直接子节点，我们通常可以修改 PlaceHolderVar 的 phrels，改为在内连接
 * 处求值它。这是可以的，因为我们真正关心的只是 PHV 是在正确的外连接之上还是
 * 之下求值。不过，我们不能将 PHV 的求值推迟到使用位置之上；因此下面有一些
 * 检查，用于判断输出 PHV 是否在其他连接输入关系中被横向引用。
 *
 * 我们过去尝试将这项工作作为 pull_up_subqueries() 的一部分来完成（潜在可优化
 * 的情形就是在那里引入的）；但单独来做要简单得多，也更有效。
 */
void
remove_useless_result_rtes(PlannerInfo *root)
{
	Relids		baserels = NULL;
	Relids		dropped_outer_joins = NULL;
	ListCell   *cell;

	/*
	 * 我们需要连接树中的基关系集合来执行 find_dependent_phvs() 检查。但如果
	 * 查询中任何地方都没有 PHV，这些检查就是空操作，因此我们可以跳过这项工作。
	 */
	if (root->glob->lastPHId != 0)
		baserels = get_relids_in_jointree((Node *) root->parse->jointree,
										  false, false);

	/* 连接树顶层必须始终是 FromExpr */
	Assert(IsA(root->parse->jointree, FromExpr));
	/* Recurse ... */
	root->parse->jointree = (FromExpr *)
		remove_useless_results_recurse(root,
									   (Node *) root->parse->jointree,
									   baserels,
									   NULL,
									   &dropped_outer_joins);
	/* 我们应该仍然拥有一个 FromExpr */
	Assert(IsA(root->parse->jointree, FromExpr));

	/*
	 * 如果我们从连接树中移除了任何外连接节点，就遍历移除将这些连接作为置空关系的
	 * 引用。（在我们从被 RESULT 关系替换掉的原始子查询中上拉出来的 PHV 里，
	 * 可能存在此类引用。这样做是正当的，因为我们现在知道这样的外连接实际上不会
	 * 置空任何东西。）为了简化起见，也因为我们可以在对解析树的单次遍历中处理
	 * 所有此类连接，我们不在主递归期间执行此操作。
	 */
	if (!bms_is_empty(dropped_outer_joins))
	{
		root->parse = (Query *)
			remove_nulling_relids((Node *) root->parse,
								  dropped_outer_joins,
								  NULL);
		/* append_rel_list 中也可能存在引用 */
		root->append_rel_list = (List *)
			remove_nulling_relids((Node *) root->append_rel_list,
								  dropped_outer_joins,
								  NULL);
	}

	/*
	 * 移除任何引用 RTE_RESULT RTE 的 PlanRowMark。对于刚移除的 RTE_RESULT，
	 * 我们显然必须这样做。但对于未移除的 RTE_RESULT 对应的行标记，无论如何
	 * 也可以丢弃：因为该 RTE 只有一行可能的输出，EPQ 不需要标记并恢复那一行。
	 *
	 * 移除留存 RTE_RESULT RTE 的 PlanRowMark 是必需的而非可选的；否则我们会
	 * 为该 RTE_RESULT 生成一个整行 Var，而执行器对此没有任何支持。
	 */
	foreach(cell, root->rowMarks)
	{
		PlanRowMark *rc = (PlanRowMark *) lfirst(cell);

		if (rt_fetch(rc->rti, root->parse->rtable)->rtekind == RTE_RESULT)
			root->rowMarks = foreach_delete_current(root->rowMarks, cell);
	}
}

/*
 * remove_useless_results_recurse
 * 		remove_useless_result_rtes 的递归核心实现。
 *
 * 此函数递归处理连接树并返回修改后的连接树。此外，所有被移除外连接节点的
 * RT 下标都会添加到 *dropped_outer_joins 中。
 *
 * jtnode 是当前连接树节点。如果将其过滤条件合并到父节点过滤条件中是有效的，
 * 则 parent_quals 应指向父节点的过滤条件列表；否则为 parent_quals 传入
 * NULL。（注意，某些情形下 parent_quals 指向树中上方超过一层的父节点的
 * 过滤条件。）
 *
 * baserels 是整个连接树中的基（非连接）RT 下标集合；如果查询不包含 PHV，
 * 它可以为 NULL。
 */
static Node *
remove_useless_results_recurse(PlannerInfo *root, Node *jtnode,
							   Relids baserels,
							   Node **parent_quals,
							   Relids *dropped_outer_joins)
{
	Assert(jtnode != NULL);
	if (IsA(jtnode, RangeTblRef))
	{
		/* 无法立即对 RangeTblRef 做任何处理 */
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		Relids		result_relids = NULL;
		ListCell   *cell;

		/*
		 * 只要至少还剩一个子节点，我们就可以从 fromlist 中丢弃 RTE_RESULT 关系，
		 * 因为与单行表连接什么都不会改变。（但我们不能丢弃计算某个兄弟节点所需的
		 * PHV 的 RTE_RESULT。下面的清理转换会将这些 PHV 重新分配到连接处计算，
		 * 这对兄弟节点的使用来说太迟了。）将此规则机制化最简单的方法是原地修改列表。
		 */
		foreach(cell, f->fromlist)
		{
			Node	   *child = (Node *) lfirst(cell);
			int			varno;

			/* 递归转换子节点，允许它上推过滤条件 ... */
			child = remove_useless_results_recurse(root, child,
												   baserels,
												   &f->quals,
												   dropped_outer_joins);
			/* ... 并将其放回树中 */
			lfirst(cell) = child;

			/*
			 * 如果它是至少有一个兄弟节点的 RTE_RESULT，且没有兄弟节点引用依赖它的
			 * PHV，我们就可以丢弃它。我们目前还不知道内连接的最终 relid 集合会是什么，
			 * 因此将 PHV 等的清理推迟到此循环之后。
			 */
			if (list_length(f->fromlist) > 1 &&
				(varno = get_result_relid(root, child)) != 0 &&
				!find_dependent_phvs_in_jointree(root, (Node *) f, varno,
												 baserels))
			{
				f->fromlist = foreach_delete_current(f->fromlist, cell);
				result_relids = bms_add_member(result_relids, varno);
			}
		}

		/*
		 * 如果我们丢弃了任何 RTE_RESULT RTE，就进行清理。如果有多于一个，这有点
		 * 低效，但似乎优化支持代码以面向单 relid 情形更好。
		 */
		if (result_relids)
		{
			int			varno = -1;

			while ((varno = bms_next_member(result_relids, varno)) >= 0)
				remove_result_refs(root, varno, (Node *) f);
		}

		/*
		 * 如果 FromExpr 现在只有一个子节点，检查能否将其消除。如果没有过滤条件，
		 * 只要不在连接树顶层（因为 Query.jointree 要求指向 FromExpr），这始终
		 * 有效。否则，如果我们能将过滤条件上推到父节点，就可以消除它。
		 *
		 * 注意：虽然将这一转换推广为把多子节点 FromExpr 合并到父 FromExpr 并不
		 * 十分困难，但这有导致父连接规划代价过高的风险。我们留待后续处理启发式地
		 * 决定这是否是个好主意。不过，上拉单个子节点始终是可以的。
		 */
		if (list_length(f->fromlist) == 1 &&
			f != root->parse->jointree &&
			(f->quals == NULL || parent_quals != NULL))
		{
			/*
			 * 将所有过滤条件合并到父节点。此时它们应该已经是隐式 AND 格式，因此我们
			 * 只需连接列表即可。将子过滤条件放在前面，理由是名义上它们应更早求值。
			 */
			if (f->quals != NULL)
				*parent_quals = (Node *)
					list_concat(castNode(List, f->quals),
								castNode(List, *parent_quals));
			return (Node *) linitial(f->fromlist);
		}
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;
		int			varno;

		/*
		 * 首先递归。如果连接类型是 INNER，我们可以把任一子节点上推的 FromExpr
		 * 过滤条件吸收到当前节点中，因为此时它等价于 FromExpr。当连接类型是 LEFT
		 * 时，我们可以把 RHS 子节点的过滤条件吸收到当前节点，因为它们本质上是
		 * 该外连接的退化过滤条件。而且，如果向下传入了 parent_quals 指针，我们
		 * 可以允许 LHS 子节点的过滤条件被吸收到父节点中。（这对于确保移除紧邻
		 * 可交换左连接之下的单子节点 FromExpr 很重要。）对于其他连接类型，我们
		 * 不能上移子过滤条件，或者至少没有特别理由这么做。
		 */
		j->larg = remove_useless_results_recurse(root, j->larg,
												 baserels,
												 (j->jointype == JOIN_INNER) ?
												 &j->quals :
												 (j->jointype == JOIN_LEFT) ?
												 parent_quals : NULL,
												 dropped_outer_joins);
		j->rarg = remove_useless_results_recurse(root, j->rarg,
												 baserels,
												 (j->jointype == JOIN_INNER ||
												  j->jointype == JOIN_LEFT) ?
												 &j->quals : NULL,
												 dropped_outer_joins);

		/* 应用特定于连接类型的优化规则 */
		switch (j->jointype)
		{
			case JOIN_INNER:

				/*
				 * 内连接等价于 FromExpr，因此如果任一侧被简化为 RTE_RESULT 关系，我们
				 * 可以用仅包含另一侧的 FromExpr 替换该连接。此外，我们可以按与上述相同的
				 * 规则消除该 FromExpr。
				 *
				 * 与 FromExpr 情形一样，如果另一个输入关系引用了任何标记为在 RTE_RESULT
				 * 关系处求值的 PHV，我们就不能简化，因为这种情况下我们无法推迟它们的求值。
				 * 但我们只需在另一输入在语法上允许对 RTE_RESULT 关系存在 LATERAL 引用的
				 * 情况下进行检查。只有内连接和左连接的 RHS 才允许此类引用。
				 */
				if ((varno = get_result_relid(root, j->larg)) != 0 &&
					!find_dependent_phvs_in_jointree(root, j->rarg, varno,
													 baserels))
				{
					remove_result_refs(root, varno, j->rarg);
					if (j->quals != NULL && parent_quals == NULL)
						jtnode = (Node *)
							makeFromExpr(list_make1(j->rarg), j->quals);
					else
					{
						/* 将所有过滤条件合并到父节点 */
						if (j->quals != NULL)
							*parent_quals = (Node *)
								list_concat(castNode(List, j->quals),
											castNode(List, *parent_quals));
						jtnode = j->rarg;
					}
				}
				else if ((varno = get_result_relid(root, j->rarg)) != 0)
				{
					remove_result_refs(root, varno, j->larg);
					if (j->quals != NULL && parent_quals == NULL)
						jtnode = (Node *)
							makeFromExpr(list_make1(j->larg), j->quals);
					else
					{
						/* 将所有过滤条件合并到父节点 */
						if (j->quals != NULL)
							*parent_quals = (Node *)
								list_concat(castNode(List, j->quals),
											castNode(List, *parent_quals));
						jtnode = j->larg;
					}
				}
				break;
			case JOIN_LEFT:

				/*
				 * 如果 RHS 是 RTE_RESULT，我们可以简化这种情形，存在两种可能：
				 *
				 * 如果过滤条件为空（JOIN ON TRUE），那么连接可以降强度为普通内连接，
				 * 因为每条 LHS 行必然恰好有一个连接伙伴。因此我们可以像上面的
				 * JOIN_INNER 情形那样总是丢弃 RHS。（同样，LHS 不可能包含对 RHS 的
				 * 横向引用。）
				 *
				 * 否则，每条 LHS 行仍然只应返回一次，而由于 RHS 不返回任何列（除非存在
				 * 必须在那里求值的 PHV），我们不太关心它是否被空值扩展。因此在这种情况下，
				 * 我们也可以直接忽略过滤条件并丢弃该左连接。
				 */
				if ((varno = get_result_relid(root, j->rarg)) != 0 &&
					(j->quals == NULL ||
					 !find_dependent_phvs(root, varno, baserels)))
				{
					remove_result_refs(root, varno, j->larg);
					*dropped_outer_joins = bms_add_member(*dropped_outer_joins,
														  j->rtindex);
					jtnode = j->larg;
				}
				break;
			case JOIN_SEMI:

				/*
				 * 如果 RHS 是 RTE_RESULT，我们可以简化这种情形；连接过滤条件实际上只变成
				 * LHS 的过滤条件，因为我们要么返回 LHS 行，要么不返回。如果不能将该过滤
				 * 条件上推给父节点，就必须将其放入一个新的 FromExpr 中。
				 *
				 * 对于本应在 RHS 处求值的 PHV 有一个微妙之处。此类 PHV 只可能出现在半连接
				 * 的过滤条件中，因为查询的其余部分无法引用半连接 RHS 的任何输出。因此，
				 * 它们在被检查之前实际上不可能变成 NULL，直接移除 PHV 包装也是可以的。
				 * 我们没有相应的设施，但 remove_result_refs() 会将它们重新标记为在 LHS
				 * 处求值，这样做没有问题。
				 *
				 * 此外，我们无需担心移除该连接 rtindex 的痕迹，因为它根本没有 rtindex。
				 */
				if ((varno = get_result_relid(root, j->rarg)) != 0)
				{
					Assert(j->rtindex == 0);
					remove_result_refs(root, varno, j->larg);
					if (j->quals != NULL && parent_quals == NULL)
						jtnode = (Node *)
							makeFromExpr(list_make1(j->larg), j->quals);
					else
					{
						/* 将所有过滤条件合并到父节点 */
						if (j->quals != NULL)
							*parent_quals = (Node *)
								list_concat(castNode(List, j->quals),
											castNode(List, *parent_quals));
						jtnode = j->larg;
					}
				}
				break;
			case JOIN_FULL:
			case JOIN_ANTI:
				/* 对于这些情形，我们没有特殊优化技巧 */
				break;
			default:
				/* 注意：此时 JOIN_RIGHT 应该已经不存在了 */
				elog(ERROR, "unrecognized join type: %d",
					 (int) j->jointype);
				break;
		}
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
	return jtnode;
}

/*
 * get_result_relid
 * 		如果 jtnode 是指向 RTE_RESULT RTE 的 RangeTblRef，则返回其 relid；
 * 		否则返回 0。
 */
static int
get_result_relid(PlannerInfo *root, Node *jtnode)
{
	int			varno;

	if (!IsA(jtnode, RangeTblRef))
		return 0;
	varno = ((RangeTblRef *) jtnode)->rtindex;
	if (rt_fetch(varno, root->parse->rtable)->rtekind != RTE_RESULT)
		return 0;
	return varno;
}

/*
 * remove_result_refs
 * 		用于丢弃不需要的 RTE_RESULT RTE 的辅助例程。
 *
 * 此函数不会物理上从连接树中移除该 RTE，因为那在 remove_useless_results_recurse
 * 中处理起来更容易。它所做的是在树其余部分执行必要的清理：我们必须调整可能
 * 引用该 RTE 的任何 PHV。请务必在连接树有效（没有断开连接的节点）之时
 * 调用此函数。
 *
 * 注意，我们不需要处理 append_rel_list，因为直接在连接树中引用的 RTE
 * 不会是 appendrel 成员。
 *
 * varno 是 RTE_RESULT 的 relid。
 * newjtloc 是引用该 RTE_RESULT 的任何 PHV 应改为在何处求值的连接树位置。
 */
static void
remove_result_refs(PlannerInfo *root, int varno, Node *newjtloc)
{
	/* 按需修正 PlaceHolderVar */
	/* 如果任何地方都没有 PHV，可以跳过这一步 */
	if (root->glob->lastPHId != 0)
	{
		Relids		subrelids;

		subrelids = get_relids_in_jointree(newjtloc, true, false);
		Assert(!bms_is_empty(subrelids));
		substitute_phv_relids((Node *) root->parse, varno, subrelids);
		fix_append_rel_relids(root, varno, subrelids);
	}

	/*
	 * 我们还需要移除引用该 RTE 的任何 PlanRowMark，但我们把这项工作推迟到
	 * 返回 remove_useless_result_rtes 之后再做。
	 */
}


/*
 * find_dependent_phvs - 检查是否存在基 relid 集合恰好等于给定 varno 的
 * PlaceHolderVar？
 *
 * 我们通过与调用者提供的 "baserels" 集合求交，忽略出现在 PHV 的 phrels 中
 * 的外连接 relid。这在一定程度上是必需的，因为某些 OJ relid 可能已过期，
 * 也就是说我们可能已经在 remove_useless_result_rtes 中决定移除那些连接，
 * 但尚未将它们的 relid 位从上层 PHV 中清除。但一般来说，标识 PHV 可能求值
 * 位置的是基关系集合，我们绝不能让它变为空。（如果查询中根本没有 PHV，
 * 允许调用者将 baserels 传为 NULL，因为那时本来就无事可做。）
 *
 * 当我们想知道 Query 中任意位置是否存在此类 PHV 时，应使用
 * find_dependent_phvs。另一个用例是检查连接树的某棵子树是否包含此类 PHV；
 * 但为此我们不仅要查看连接树节点本身，还要查看所引用的 RTE。这种情况请使用
 * find_dependent_phvs_in_jointree。
 */

typedef struct
{
	Relids		relids;			/* 目标 relid，表示为 relid 集合 */
	Relids		baserels;		/* 查询中的基关系 RT 下标集合，若无 PHV 则为 NULL */
	int			sublevels_up;	/* 当前嵌套层级 */
} find_dependent_phvs_context;

static bool
find_dependent_phvs_walker(Node *node,
						   find_dependent_phvs_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		if (phv->phlevelsup == context->sublevels_up)
		{
			Relids		phbaserels = bms_intersect(phv->phrels,
												   context->baserels);
			bool		match = bms_equal(context->relids, phbaserels);

			bms_free(phbaserels);
			if (match)
				return true;
		}
		/* fall through to examine children */
	}
	if (IsA(node, Query))
	{
		/* 递归进入子选择 */
		bool		result;

		context->sublevels_up++;
		result = query_tree_walker((Query *) node,
								   find_dependent_phvs_walker,
								   context, 0);
		context->sublevels_up--;
		return result;
	}
	/* 此处不应需要处理大多数规划器辅助节点 */
	Assert(!IsA(node, SpecialJoinInfo));
	Assert(!IsA(node, PlaceHolderInfo));
	Assert(!IsA(node, MinMaxAggInfo));

	return expression_tree_walker(node, find_dependent_phvs_walker, context);
}

static bool
find_dependent_phvs(PlannerInfo *root, int varno, Relids baserels)
{
	find_dependent_phvs_context context;

	/* 如果任何地方都没有 PHV，就无需费力 */
	if (root->glob->lastPHId == 0)
		return false;

	context.relids = bms_make_singleton(varno);
	context.baserels = baserels;
	context.sublevels_up = 0;

	if (query_tree_walker(root->parse, find_dependent_phvs_walker, &context, 0))
		return true;
	/* append_rel_list 可能已经填充了，因此也检查它 */
	if (expression_tree_walker((Node *) root->append_rel_list,
							   find_dependent_phvs_walker,
							   &context))
		return true;
	return false;
}

static bool
find_dependent_phvs_in_jointree(PlannerInfo *root, Node *node, int varno,
								Relids baserels)
{
	find_dependent_phvs_context context;
	Relids		subrelids;
	int			relid;

	/* 如果任何地方都没有 PHV，就无需费力 */
	if (root->glob->lastPHId == 0)
		return false;

	context.relids = bms_make_singleton(varno);
	context.baserels = baserels;
	context.sublevels_up = 0;

	/*
	 * 检查连接树片段本身是否包含引用（在连接过滤条件中）
	 */
	if (find_dependent_phvs_walker(node, &context))
		return true;

	/*
	 * 否则，识别被引用的 RTE 集合（我们可以忽略连接，因为它们应该已经扁平化，
	 * 其连接别名列表不再重要），然后逐一仔细检查每个 RTE。不过我们可以忽略
	 * 未标记为 LATERAL 的 RTE，因为它们不可能包含对其他 RTE 的交叉引用。
	 */
	subrelids = get_relids_in_jointree(node, false, false);
	relid = -1;
	while ((relid = bms_next_member(subrelids, relid)) >= 0)
	{
		RangeTblEntry *rte = rt_fetch(relid, root->parse->rtable);

		if (rte->lateral &&
			range_table_entry_walker(rte, find_dependent_phvs_walker, &context, 0))
			return true;
	}

	return false;
}

/*
 * substitute_phv_relids - 在上拉子查询或移除 RTE_RESULT 连接树项之后
 * 调整 PlaceHolderVar 的 relid 集合
 *
 * 查找给定树中引用被上拉 relid 的所有 PlaceHolderVar 节点，并将它们改为
 * 引用替换后的 relid。
 *
 * 注意：尽管它采用 walker 的形式，但我们讨巧地原地修改节点。这应该没问题，
 * 因为该树早先已由 pullup_replace_vars 拷贝过。不过要避免直接涂改位图集的
 * 原始值，因为 expression_tree_mutator 不会拷贝它们。
 */

typedef struct
{
	int			varno;
	int			sublevels_up;
	Relids		subrelids;
} substitute_phv_relids_context;

static bool
substitute_phv_relids_walker(Node *node,
							 substitute_phv_relids_context *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, PlaceHolderVar))
	{
		PlaceHolderVar *phv = (PlaceHolderVar *) node;

		if (phv->phlevelsup == context->sublevels_up &&
			bms_is_member(context->varno, phv->phrels))
		{
			phv->phrels = bms_union(phv->phrels,
									context->subrelids);
			phv->phrels = bms_del_member(phv->phrels,
										 context->varno);
			/* 断言我们没有破坏该 PHV */
			Assert(!bms_is_empty(phv->phrels));
		}
		/* fall through to examine children */
	}
	if (IsA(node, Query))
	{
		/* 递归进入子选择 */
		bool		result;

		context->sublevels_up++;
		result = query_tree_walker((Query *) node,
								   substitute_phv_relids_walker,
								   context, 0);
		context->sublevels_up--;
		return result;
	}
	/* 此处不应需要处理规划器辅助节点 */
	Assert(!IsA(node, SpecialJoinInfo));
	Assert(!IsA(node, AppendRelInfo));
	Assert(!IsA(node, PlaceHolderInfo));
	Assert(!IsA(node, MinMaxAggInfo));

	return expression_tree_walker(node, substitute_phv_relids_walker, context);
}

static void
substitute_phv_relids(Node *node, int varno, Relids subrelids)
{
	substitute_phv_relids_context context;

	context.varno = varno;
	context.sublevels_up = 0;
	context.subrelids = subrelids;

	/*
	 * 必须准备好从 Query 或裸表达式树开始遍历。
	 */
	query_or_expression_tree_walker(node,
									substitute_phv_relids_walker,
									&context,
									0);
}

/*
 * fix_append_rel_relids：更新 AppendRelInfo 节点的 RT 下标字段
 *
 * 当我们上拉子查询时，AppendRelInfo 中对该子查询 RT 下标的任何引用都必须
 * 替换为代换后的 relid（而且最好只有一个）。我们还需要对它们的
 * translated_vars 列表应用 substitute_phv_relids，因为其中可能包含
 * PlaceHolderVar。
 *
 * 我们假设可以原地修改 AppendRelInfo 节点。
 */
static void
fix_append_rel_relids(PlannerInfo *root, int varno, Relids subrelids)
{
	ListCell   *l;
	int			subvarno = -1;

	/*
	 * 我们只想提取一次成员 relid，但如果存在多个成员，不能立即报错；有可能没有
	 * 任何 AppendRelInfo 节点引用它。因此在首次使用时计算。注意，如果集合不是
	 * 单元素集合，bms_singleton_member 会报错。
	 */
	foreach(l, root->append_rel_list)
	{
		AppendRelInfo *appinfo = (AppendRelInfo *) lfirst(l);

		/* parent_relid 绝不应成为上拉目标 */
		Assert(appinfo->parent_relid != varno);

		if (appinfo->child_relid == varno)
		{
			if (subvarno < 0)
				subvarno = bms_singleton_member(subrelids);
			appinfo->child_relid = subvarno;
		}

		/* 同时修正其 translated_vars 中的任何 PHV */
		if (root->glob->lastPHId != 0)
			substitute_phv_relids((Node *) appinfo->translated_vars,
								  varno, subrelids);
	}
}

/*
 * get_relids_in_jointree：获取连接树中存在的 RT 下标集合
 *
 * 结果中始终包含基关系 relid。
 * 如果 include_outer_joins 为 true，则包含外连接 RT 下标。
 * 如果 include_inner_joins 为 true，则包含内连接 RT 下标。
 *
 * 注意，对于规划器中的大多数用途，外连接都包含在标准 relid 集合中。
 * 将 include_inner_joins 设为 true 仅适用于子查询扁平化期间的特殊用途。
 */
Relids
get_relids_in_jointree(Node *jtnode, bool include_outer_joins,
					   bool include_inner_joins)
{
	Relids		result = NULL;

	if (jtnode == NULL)
		return result;
	if (IsA(jtnode, RangeTblRef))
	{
		int			varno = ((RangeTblRef *) jtnode)->rtindex;

		result = bms_make_singleton(varno);
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		foreach(l, f->fromlist)
		{
			result = bms_join(result,
							  get_relids_in_jointree(lfirst(l),
													 include_outer_joins,
													 include_inner_joins));
		}
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		result = get_relids_in_jointree(j->larg,
										include_outer_joins,
										include_inner_joins);
		result = bms_join(result,
						  get_relids_in_jointree(j->rarg,
												 include_outer_joins,
												 include_inner_joins));
		if (j->rtindex)
		{
			if (j->jointype == JOIN_INNER)
			{
				if (include_inner_joins)
					result = bms_add_member(result, j->rtindex);
			}
			else
			{
				if (include_outer_joins)
					result = bms_add_member(result, j->rtindex);
			}
		}
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
	return result;
}

/*
 * get_relids_for_join：获取构成连接的基关系 + 外连接（OJ）RT 下标集合
 */
Relids
get_relids_for_join(Query *query, int joinrelid)
{
	Node	   *jtnode;

	jtnode = find_jointree_node_for_rel((Node *) query->jointree,
										joinrelid);
	if (!jtnode)
		elog(ERROR, "could not find join node %d", joinrelid);
	return get_relids_in_jointree(jtnode, true, false);
}

/*
 * find_jointree_node_for_rel：定位基关系或连接 RT 下标对应的连接树节点
 *
 * 如果未找到则返回 NULL
 */
static Node *
find_jointree_node_for_rel(Node *jtnode, int relid)
{
	if (jtnode == NULL)
		return NULL;
	if (IsA(jtnode, RangeTblRef))
	{
		int			varno = ((RangeTblRef *) jtnode)->rtindex;

		if (relid == varno)
			return jtnode;
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		foreach(l, f->fromlist)
		{
			jtnode = find_jointree_node_for_rel(lfirst(l), relid);
			if (jtnode)
				return jtnode;
		}
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;

		if (relid == j->rtindex)
			return jtnode;
		jtnode = find_jointree_node_for_rel(j->larg, relid);
		if (jtnode)
			return jtnode;
		jtnode = find_jointree_node_for_rel(j->rarg, relid);
		if (jtnode)
			return jtnode;
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
	return NULL;
}

/*
 * get_nullingrels：收集哪些外连接使哪些关系置空的信息
 *
 * 对于查询中使用的每个叶子关系，结果结构体包含可能使该关系置空的外连接的
 * relid 集合。
 */
static nullingrel_info *
get_nullingrels(Query *parse)
{
	nullingrel_info *result = palloc_object(nullingrel_info);

	result->rtlength = list_length(parse->rtable);
	result->nullingrels = palloc0_array(Relids, result->rtlength + 1);
	get_nullingrels_recurse((Node *) parse->jointree, NULL, result);
	return result;
}

/*
 * get_nullingrels() 的递归核心实现。
 *
 * 注意：在任何递归层级，向下传递的 upper_nullingrels 都必须视为常量，
 * 但如果处于叶子层级，则可以直接将其存入 *info 中。上层递归层级不会释放
 * 其修改后的 nullingrels 副本，因为它们很可能正被至少一个叶子关系引用。
 */
static void
get_nullingrels_recurse(Node *jtnode, Relids upper_nullingrels,
						nullingrel_info *info)
{
	if (jtnode == NULL)
		return;
	if (IsA(jtnode, RangeTblRef))
	{
		int			varno = ((RangeTblRef *) jtnode)->rtindex;

		Assert(varno > 0 && varno <= info->rtlength);
		info->nullingrels[varno] = upper_nullingrels;
	}
	else if (IsA(jtnode, FromExpr))
	{
		FromExpr   *f = (FromExpr *) jtnode;
		ListCell   *l;

		foreach(l, f->fromlist)
		{
			get_nullingrels_recurse(lfirst(l), upper_nullingrels, info);
		}
	}
	else if (IsA(jtnode, JoinExpr))
	{
		JoinExpr   *j = (JoinExpr *) jtnode;
		Relids		local_nullingrels;

		switch (j->jointype)
		{
			case JOIN_INNER:
				get_nullingrels_recurse(j->larg, upper_nullingrels, info);
				get_nullingrels_recurse(j->rarg, upper_nullingrels, info);
				break;
			case JOIN_LEFT:
			case JOIN_SEMI:
			case JOIN_ANTI:
				local_nullingrels = bms_add_member(bms_copy(upper_nullingrels),
												   j->rtindex);
				get_nullingrels_recurse(j->larg, upper_nullingrels, info);
				get_nullingrels_recurse(j->rarg, local_nullingrels, info);
				break;
			case JOIN_FULL:
				local_nullingrels = bms_add_member(bms_copy(upper_nullingrels),
												   j->rtindex);
				get_nullingrels_recurse(j->larg, local_nullingrels, info);
				get_nullingrels_recurse(j->rarg, local_nullingrels, info);
				break;
			case JOIN_RIGHT:
				local_nullingrels = bms_add_member(bms_copy(upper_nullingrels),
												   j->rtindex);
				get_nullingrels_recurse(j->larg, local_nullingrels, info);
				get_nullingrels_recurse(j->rarg, upper_nullingrels, info);
				break;
			default:
				elog(ERROR, "unrecognized join type: %d",
					 (int) j->jointype);
				break;
		}
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(jtnode));
}
