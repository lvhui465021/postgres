/*-------------------------------------------------------------------------
 *
 * relnode.c
 * 	  关系节点查找与构建例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/util/relnode.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include <limits.h>

#include "access/nbtree.h"
#include "catalog/pg_constraint.h"
#include "miscadmin.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/appendinfo.h"
#include "optimizer/clauses.h"
#include "optimizer/cost.h"
#include "optimizer/inherit.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/placeholder.h"
#include "optimizer/plancat.h"
#include "optimizer/planner.h"
#include "optimizer/restrictinfo.h"
#include "optimizer/tlist.h"
#include "parser/parse_oper.h"
#include "parser/parse_relation.h"
#include "rewrite/rewriteManip.h"
#include "utils/hsearch.h"
#include "utils/lsyscache.h"
#include "utils/selfuncs.h"
#include "utils/typcache.h"


typedef struct JoinHashEntry
{
	Relids		join_relids;	/* 哈希键 --- 必须位于首位 */
	RelOptInfo *join_rel;
} JoinHashEntry;

/* 供插件在 build_simple_rel() 中获取控制权的钩子 */
build_simple_rel_hook_type build_simple_rel_hook = NULL;

/* 供插件在 joinrel 设置期间获取控制权的钩子 */
joinrel_setup_hook_type joinrel_setup_hook = NULL;

static void build_joinrel_tlist(PlannerInfo *root, RelOptInfo *joinrel,
								RelOptInfo *input_rel,
								SpecialJoinInfo *sjinfo,
								List *pushed_down_joins,
								bool can_null);
static List *build_joinrel_restrictlist(PlannerInfo *root,
										RelOptInfo *joinrel,
										RelOptInfo *outer_rel,
										RelOptInfo *inner_rel,
										SpecialJoinInfo *sjinfo);
static void build_joinrel_joinlist(RelOptInfo *joinrel,
								   RelOptInfo *outer_rel,
								   RelOptInfo *inner_rel);
static List *subbuild_joinrel_restrictlist(PlannerInfo *root,
										   RelOptInfo *joinrel,
										   RelOptInfo *input_rel,
										   Relids both_input_relids,
										   List *new_restrictlist);
static List *subbuild_joinrel_joinlist(RelOptInfo *joinrel,
									   List *joininfo_list,
									   List *new_joininfo);
static void set_foreign_rel_properties(RelOptInfo *joinrel,
									   RelOptInfo *outer_rel, RelOptInfo *inner_rel);
static void add_join_rel(PlannerInfo *root, RelOptInfo *joinrel);
static void build_joinrel_partition_info(PlannerInfo *root,
										 RelOptInfo *joinrel,
										 RelOptInfo *outer_rel, RelOptInfo *inner_rel,
										 SpecialJoinInfo *sjinfo,
										 List *restrictlist);
static bool have_partkey_equi_join(PlannerInfo *root, RelOptInfo *joinrel,
								   RelOptInfo *rel1, RelOptInfo *rel2,
								   JoinType jointype, List *restrictlist);
static int	match_expr_to_partition_keys(Expr *expr, RelOptInfo *rel,
										 bool strict_op);
static void set_joinrel_partition_key_exprs(RelOptInfo *joinrel,
											RelOptInfo *outer_rel, RelOptInfo *inner_rel,
											JoinType jointype);
static void build_child_join_reltarget(PlannerInfo *root,
									   RelOptInfo *parentrel,
									   RelOptInfo *childrel,
									   int nappinfos,
									   AppendRelInfo **appinfos);
static bool eager_aggregation_possible_for_relation(PlannerInfo *root,
													RelOptInfo *rel);
static bool init_grouping_targets(PlannerInfo *root, RelOptInfo *rel,
								  PathTarget *target, PathTarget *agg_input,
								  List **group_clauses, List **group_exprs);
static bool is_var_in_aggref_only(PlannerInfo *root, Var *var);
static bool is_var_needed_by_join(PlannerInfo *root, Var *var, RelOptInfo *rel);
static Index get_expression_sortgroupref(PlannerInfo *root, Expr *expr);


/*
 * setup_simple_rel_arrays
 * 	  准备用于快速访问基本关系和 AppendRelInfo 的数组。
 */
void
setup_simple_rel_arrays(PlannerInfo *root)
{
	int			size;
	Index		rti;
	ListCell   *lc;

	/* 数组使用 RT 索引（1..N）访问 */
	size = list_length(root->parse->rtable) + 1;
	root->simple_rel_array_size = size;

	/*
	 * 由于尚不存在任何 RelOptInfo，simple_rel_array 初始化为全 NULL。
	 * 稍后调用 build_simple_rel() 时会填充它。
	 */
	root->simple_rel_array = (RelOptInfo **)
		palloc0_array(RelOptInfo *, size);

	/* simple_rte_array 是 rtable 列表的数组等价形式 */
	root->simple_rte_array = (RangeTblEntry **)
		palloc0_array(RangeTblEntry *, size);
	rti = 1;
	foreach(lc, root->parse->rtable)
	{
		RangeTblEntry *rte = (RangeTblEntry *) lfirst(lc);

		root->simple_rte_array[rti++] = rte;
	}

	/* 如果没有 AppendRelInfo，则不需要 append_rel_array */
	if (root->append_rel_list == NIL)
	{
		root->append_rel_array = NULL;
		return;
	}

	root->append_rel_array = (AppendRelInfo **)
		palloc0_array(AppendRelInfo *, size);

	/*
	 * append_rel_array 使用所有已存在的 AppendRelInfo 填充，目前这些只能
	 * 来自 UNION ALL 展平。稍后在继承展开期间我们可能会添加更多，但正确
	 * 更新该数组是展开代码的责任。
	 */
	foreach(lc, root->append_rel_list)
	{
		AppendRelInfo *appinfo = lfirst_node(AppendRelInfo, lc);
		int			child_relid = appinfo->child_relid;

		/* 健全性检查 */
		Assert(child_relid < size);

		if (root->append_rel_array[child_relid])
			elog(ERROR, "child relation already exists");

		root->append_rel_array[child_relid] = appinfo;
	}
}

/*
 * expand_planner_arrays
 * 		将 PlannerInfo 的逐 RTE 数组扩展 add_size 个成员，
 * 		并将新增条目初始化为 NULL
 *
 * 注意：这会导致即使 append_rel_array 此前未分配，现在也会被分配。
 * 对于当前用途这是可以的，因为我们仅在添加子关系时才调用此函数，
 * 而子关系始终拥有 AppendRelInfo。
 */
void
expand_planner_arrays(PlannerInfo *root, int add_size)
{
	int			new_size;

	Assert(add_size > 0);

	new_size = root->simple_rel_array_size + add_size;

	root->simple_rel_array =
		repalloc0_array(root->simple_rel_array, RelOptInfo *, root->simple_rel_array_size, new_size);

	root->simple_rte_array =
		repalloc0_array(root->simple_rte_array, RangeTblEntry *, root->simple_rel_array_size, new_size);

	if (root->append_rel_array)
		root->append_rel_array =
			repalloc0_array(root->append_rel_array, AppendRelInfo *, root->simple_rel_array_size, new_size);
	else
		root->append_rel_array =
			palloc0_array(AppendRelInfo *, new_size);

	root->simple_rel_array_size = new_size;
}

/*
 * build_simple_rel
 * 	  为基本关系或 'other' 关系构建新的 RelOptInfo。
 */
RelOptInfo *
build_simple_rel(PlannerInfo *root, int relid, RelOptInfo *parent)
{
	RelOptInfo *rel;
	RangeTblEntry *rte;

	/* 关系不应已存在 */
	Assert(relid > 0 && relid < root->simple_rel_array_size);
	if (root->simple_rel_array[relid] != NULL)
		elog(ERROR, "rel %d already exists", relid);

	/* 获取关系的 RTE */
	rte = root->simple_rte_array[relid];
	Assert(rte != NULL);

	rel = makeNode(RelOptInfo);
	rel->reloptkind = parent ? RELOPT_OTHER_MEMBER_REL : RELOPT_BASEREL;
	rel->relids = bms_make_singleton(relid);
	rel->rows = 0;
	/* 当且仅当并非要获取全部元组时，低启动代价才值得关注 */
	rel->consider_startup = (root->tuple_fraction > 0);
	rel->consider_param_startup = false;	/* 稍后可能会改变 */
	rel->consider_parallel = false; /* 稍后可能会改变 */
	rel->pgs_mask = root->glob->default_pgs_mask;
	rel->reltarget = create_empty_pathtarget();
	rel->pathlist = NIL;
	rel->ppilist = NIL;
	rel->partial_pathlist = NIL;
	rel->cheapest_startup_path = NULL;
	rel->cheapest_total_path = NULL;
	rel->cheapest_parameterized_paths = NIL;
	rel->relid = relid;
	rel->rtekind = rte->rtekind;
	/* min_attr、max_attr、attr_needed、attr_widths 在下方设置 */
	rel->notnullattnums = NULL;
	rel->lateral_vars = NIL;
	rel->indexlist = NIL;
	rel->statlist = NIL;
	rel->pages = 0;
	rel->tuples = 0;
	rel->allvisfrac = 0;
	rel->eclass_indexes = NULL;
	rel->subroot = NULL;
	rel->subplan_params = NIL;
	rel->rel_parallel_workers = -1; /* 在 get_relation_info 中设置 */
	rel->amflags = 0;
	rel->serverid = InvalidOid;
	if (rte->rtekind == RTE_RELATION)
	{
		Assert(parent == NULL ||
			   parent->rtekind == RTE_RELATION ||
			   parent->rtekind == RTE_SUBQUERY);

		/*
		 * 对于任何 RELATION 类型的 RTE，我们都需要一个 userid 来检查访问权限。
		 * 基本关系直接使用其自身的 RTEPermissionInfo 的 checkAsUser。
		 *
		 * 对于 otherrel，通常没有 RTEPermissionInfo，因此我们使用父关系的，
		 * 父关系通常有一个。例外情况是父关系为子查询，此时 otherrel 会拥有
		 * 自己的 RTEPermissionInfo。
		 */
		if (rel->reloptkind == RELOPT_BASEREL ||
			(rel->reloptkind == RELOPT_OTHER_MEMBER_REL &&
			 parent->rtekind == RTE_SUBQUERY))
		{
			RTEPermissionInfo *perminfo;

			perminfo = getRTEPermissionInfo(root->parse->rteperminfos, rte);
			rel->userid = perminfo->checkAsUser;
		}
		else
			rel->userid = parent->userid;
	}
	else
		rel->userid = InvalidOid;
	rel->useridiscurrent = false;
	rel->fdwroutine = NULL;
	rel->fdw_private = NULL;
	rel->unique_for_rels = NIL;
	rel->non_unique_for_rels = NIL;
	rel->unique_rel = NULL;
	rel->unique_pathkeys = NIL;
	rel->unique_groupclause = NIL;
	rel->baserestrictinfo = NIL;
	rel->baserestrictcost.startup = 0;
	rel->baserestrictcost.per_tuple = 0;
	rel->baserestrict_min_security = UINT_MAX;
	rel->joininfo = NIL;
	rel->has_eclass_joins = false;
	rel->consider_partitionwise_join = false;	/* 稍后可能会改变 */
	rel->agg_info = NULL;
	rel->grouped_rel = NULL;
	rel->part_scheme = NULL;
	rel->nparts = -1;
	rel->boundinfo = NULL;
	rel->partbounds_merged = false;
	rel->partition_qual = NIL;
	rel->part_rels = NULL;
	rel->live_parts = NULL;
	rel->all_partrels = NULL;
	rel->partexprs = NULL;
	rel->nullable_partexprs = NULL;

	/*
	 * 沿继承层次结构向下传递各类信息。
	 */
	if (parent)
	{
		/* 我们保留指向直接父关系和最顶层父关系的反向链接。 */
		rel->parent = parent;
		rel->top_parent = parent->top_parent ? parent->top_parent : parent;
		rel->top_parent_relids = rel->top_parent->relids;

		/*
		 * 子关系与父关系处于同一组外连接下方。（我们假定父关系的这一信息
		 * 已经计算完毕。）
		 */
		rel->nulling_relids = parent->nulling_relids;

		/*
		 * 同时将横向引用信息从 appendrel 父关系传播到其子关系。我们有意为每个
		 * 子关系赋予相同的最小参数化，尽管很可能某些子关系并未引用所有横向
		 * 关系。这是因为父关系的任何 Append 路径无论如何都必须让每个子关系拥有
		 * 相同的参数化，强制产生额外的 reparameterize_path() 调用毫无价值。
		 * 类似地，对父关系的横向引用会阻止每个子关系使用原本可移动的连接关系。
		 *
		 * 子关系也可能有自己的子关系，此时最顶层父关系的横向信息会一路向下传播。
		 */
		rel->direct_lateral_relids = parent->direct_lateral_relids;
		rel->lateral_relids = parent->lateral_relids;
		rel->lateral_referencers = parent->lateral_referencers;
	}
	else
	{
		rel->parent = NULL;
		rel->top_parent = NULL;
		rel->top_parent_relids = NULL;
		rel->nulling_relids = NULL;
		rel->direct_lateral_relids = NULL;
		rel->lateral_relids = NULL;
		rel->lateral_referencers = NULL;
	}

	/* 检查 rtable 条目类型 */
	switch (rte->rtekind)
	{
		case RTE_RELATION:
			/* 表 --- 从系统目录获取统计信息 */
			get_relation_info(root, rte->relid, rte->inh, rel);
			break;
		case RTE_SUBQUERY:
		case RTE_FUNCTION:
		case RTE_TABLEFUNC:
		case RTE_VALUES:
		case RTE_CTE:
		case RTE_NAMEDTUPLESTORE:

			/*
			 * 子查询、函数、tablefunc、值列表、CTE 或 ENR --- 设置属性范围和数组
			 *
			 * 注意：范围包含 0 以支持整行 Var
			 */
			rel->min_attr = 0;
			rel->max_attr = list_length(rte->eref->colnames);
			rel->attr_needed = (Relids *)
				palloc0_array(Relids, rel->max_attr - rel->min_attr + 1);
			rel->attr_widths = (int32 *)
				palloc0_array(int32, rel->max_attr - rel->min_attr + 1);
			break;
		case RTE_RESULT:
			/* RTE_RESULT 没有列，也不可能拥有整行 Var */
			rel->min_attr = 0;
			rel->max_attr = -1;
			rel->attr_needed = NULL;
			rel->attr_widths = NULL;
			break;
		default:
			elog(ERROR, "unrecognized RTE kind: %d",
				 (int) rte->rtekind);
			break;
	}

	/*
	 * 允许插件对新的 RelOptInfo 进行修改。这可能包括调整 get_relation_info
	 * 从系统目录获取的信息，例如更改假定的关系大小、移除某个索引，或向
	 * indexlist 添加假设索引。
	 *
	 * 扩展还可以在此处修改 rel->pgs_mask 来控制路径生成。
	 */
	if (build_simple_rel_hook)
		(*build_simple_rel_hook) (root, rel, rte);

	/*
	 * 将父关系的限定条件应用于子关系，并对变量进行适当替换。如果任何结果
	 * 子句被归约为常量 FALSE 或 NULL，apply_child_basequals 会返回 false，
	 * 表示扫描该关系不会产生任何行。在这种情况下，我们立即将该子关系标记为
	 * 虚拟（dummy）关系。（我们必须立即执行此操作，以便在
	 * expand_partitioned_rtentry 递归时剪枝能正常工作。）
	 */
	if (parent)
	{
		AppendRelInfo *appinfo = root->append_rel_array[relid];

		Assert(appinfo != NULL);
		if (!apply_child_basequals(root, parent, rel, rte, appinfo))
		{
			/*
			 * 某个约束子句在替换后被归约为常量 FALSE 或 NULL。将该子关系标记为
			 * 虚拟（dummy）关系，使其无需被扫描。
			 */
			mark_dummy_rel(rel);
		}
	}

	/* 将完成的结构体保存在查询的 simple_rel_array 中 */
	root->simple_rel_array[relid] = rel;

	return rel;
}

/*
 * build_simple_grouped_rel
 * 	  构建一个新的 RelOptInfo，表示输入简单关系的分组版本。
 */
RelOptInfo *
build_simple_grouped_rel(PlannerInfo *root, RelOptInfo *rel)
{
	RelOptInfo *grouped_rel;
	RelAggInfo *agg_info;

	/*
	 * 我们应当拥有可用的聚合表达式和分组表达式，否则不可能执行到这里。
	 */
	Assert(root->agg_clause_list != NIL);
	Assert(root->group_expr_list != NIL);

	/* 对于虚拟（dummy）关系无事可做 */
	if (IS_DUMMY_REL(rel))
		return NULL;

	/*
	 * 准备为此简单关系创建分组路径所需的信息。
	 */
	agg_info = create_rel_agg_info(root, rel, true);
	if (agg_info == NULL)
		return NULL;

	/*
	 * 如果给定简单关系的分组路径被认为无用，则跳过构建分组关系。
	 */
	if (!agg_info->agg_useful)
		return NULL;

	/* 跟踪应用部分聚合的 relid 集合 */
	agg_info->apply_agg_at = bms_copy(rel->relids);

	/* 构建分组关系 */
	grouped_rel = build_grouped_rel(root, rel);
	grouped_rel->reltarget = agg_info->target;
	grouped_rel->rows = agg_info->grouped_rows;
	grouped_rel->agg_info = agg_info;

	rel->grouped_rel = grouped_rel;

	return grouped_rel;
}

/*
 * build_grouped_rel
 * 	  通过浅拷贝输入关系并重置必要字段来构建分组关系。
 */
RelOptInfo *
build_grouped_rel(PlannerInfo *root, RelOptInfo *rel)
{
	RelOptInfo *grouped_rel;

	grouped_rel = makeNode(RelOptInfo);
	memcpy(grouped_rel, rel, sizeof(RelOptInfo));

	/*
	 * 清除路径信息
	 */
	grouped_rel->pathlist = NIL;
	grouped_rel->ppilist = NIL;
	grouped_rel->partial_pathlist = NIL;
	grouped_rel->cheapest_startup_path = NULL;
	grouped_rel->cheapest_total_path = NULL;
	grouped_rel->cheapest_parameterized_paths = NIL;

	/*
	 * 清除分区信息
	 */
	grouped_rel->part_scheme = NULL;
	grouped_rel->nparts = -1;
	grouped_rel->boundinfo = NULL;
	grouped_rel->partbounds_merged = false;
	grouped_rel->partition_qual = NIL;
	grouped_rel->part_rels = NULL;
	grouped_rel->live_parts = NULL;
	grouped_rel->all_partrels = NULL;
	grouped_rel->partexprs = NULL;
	grouped_rel->nullable_partexprs = NULL;
	grouped_rel->consider_partitionwise_join = false;

	/*
	 * 清除大小估算
	 */
	grouped_rel->rows = 0;

	return grouped_rel;
}

/*
 * find_base_rel
 * 	  查找必须已存在的基本关系或 otherrel 关系条目。
 */
RelOptInfo *
find_base_rel(PlannerInfo *root, int relid)
{
	RelOptInfo *rel;

	/* 使用无符号比较以防止访问负数组下标元素 */
	if ((uint32) relid < (uint32) root->simple_rel_array_size)
	{
		rel = root->simple_rel_array[relid];
		if (rel)
			return rel;
	}

	elog(ERROR, "no relation entry for relid %d", relid);

	return NULL;				/* 让编译器保持安静 */
}

/*
 * find_base_rel_noerr
 * 	  查找基本关系或 otherrel 关系条目；若不存在则返回 NULL
 */
RelOptInfo *
find_base_rel_noerr(PlannerInfo *root, int relid)
{
	/* 使用无符号比较以防止访问负数组下标元素 */
	if ((uint32) relid < (uint32) root->simple_rel_array_size)
		return root->simple_rel_array[relid];
	return NULL;
}

/*
 * find_base_rel_ignore_join
 * 	  查找必须已存在的基本关系或 otherrel 关系条目。
 *
 * 与 find_base_rel 不同，如果 relid 引用的是外连接，此函数将返回 NULL
 * 而不是报错。这对于必须处理同时包含基本关系和外连接的 relid 集合的
 * 调用方来说很方便。
 */
RelOptInfo *
find_base_rel_ignore_join(PlannerInfo *root, int relid)
{
	/* 使用无符号比较以防止访问负数组下标元素 */
	if ((uint32) relid < (uint32) root->simple_rel_array_size)
	{
		RelOptInfo *rel;
		RangeTblEntry *rte;

		rel = root->simple_rel_array[relid];
		if (rel)
			return rel;

		/*
		 * 我们本可以直接在此处返回 NULL，但为了调试目的，最好实际验证一下
		 * 该 relid 确实是外连接而非什么奇怪的东西。
		 */
		rte = root->simple_rte_array[relid];
		if (rte && rte->rtekind == RTE_JOIN && rte->jointype != JOIN_INNER)
			return NULL;
	}

	elog(ERROR, "no relation entry for relid %d", relid);

	return NULL;				/* 让编译器保持安静 */
}

/*
 * build_join_rel_hash
 * 	  构建连接关系的辅助哈希表。
 */
static void
build_join_rel_hash(PlannerInfo *root)
{
	HTAB	   *hashtab;
	HASHCTL		hash_ctl;
	ListCell   *l;

	/* 创建哈希表 */
	hash_ctl.keysize = sizeof(Relids);
	hash_ctl.entrysize = sizeof(JoinHashEntry);
	hash_ctl.hash = bitmap_hash;
	hash_ctl.match = bitmap_match;
	hash_ctl.hcxt = CurrentMemoryContext;
	hashtab = hash_create("JoinRelHashTable",
						  256L,
						  &hash_ctl,
						  HASH_ELEM | HASH_FUNCTION | HASH_COMPARE | HASH_CONTEXT);

	/* 插入所有已存在的 joinrel */
	foreach(l, root->join_rel_list)
	{
		RelOptInfo *rel = (RelOptInfo *) lfirst(l);
		JoinHashEntry *hentry;
		bool		found;

		hentry = (JoinHashEntry *) hash_search(hashtab,
											   &(rel->relids),
											   HASH_ENTER,
											   &found);
		Assert(!found);
		hentry->join_rel = rel;
	}

	root->join_rel_hash = hashtab;
}

/*
 * find_join_rel
 * 	  返回与 'relids'（一组 RT 索引）对应的关系条目，若不存在则返回 NULL。
 * 	  此函数用于连接关系。
 */
RelOptInfo *
find_join_rel(PlannerInfo *root, Relids relids)
{
	/*
	 * 当列表变得"过长"时切换为使用哈希查找。该阈值是任意设定的，仅此处知晓。
	 */
	if (!root->join_rel_hash && list_length(root->join_rel_list) > 32)
		build_join_rel_hash(root);

	/*
	 * 视情况使用哈希表查找或线性搜索。
	 *
	 * 注意：看似多余的 hashkey 变量用于避免对 relids 取地址；除非编译器
	 * 极其聪明，否则这样做会迫使 relids 离开寄存器，从而可能拖慢列表搜索
	 * 的情况。
	 */
	if (root->join_rel_hash)
	{
		Relids		hashkey = relids;
		JoinHashEntry *hentry;

		hentry = (JoinHashEntry *) hash_search(root->join_rel_hash,
											   &hashkey,
											   HASH_FIND,
											   NULL);
		if (hentry)
			return hentry->join_rel;
	}
	else
	{
		ListCell   *l;

		foreach(l, root->join_rel_list)
		{
			RelOptInfo *rel = (RelOptInfo *) lfirst(l);

			if (bms_equal(rel->relids, relids))
				return rel;
		}
	}

	return NULL;
}

/*
 * set_foreign_rel_properties
 * 		如果外侧和内侧关系是属于同一服务器、且分配给同一权限检查用户的
 * 		外部表（或外部表连接），则设置外部连接字段。
 *
 * 除 userid 精确匹配外，我们还允许一侧 userid 为零（隐含当前用户），
 * 而另一侧具有恰好等于当前用户的显式 userid；但在这种情况下，连接下推
 * 仅对当前用户有效。useridiscurrent 字段记录了我们是否必须为此连接或
 * 任何子连接做出这样的假设。
 *
 * 否则这些字段保持无效，从而不会为该连接关系调用 GetForeignJoinPaths。
 */
static void
set_foreign_rel_properties(RelOptInfo *joinrel, RelOptInfo *outer_rel,
						   RelOptInfo *inner_rel)
{
	if (OidIsValid(outer_rel->serverid) &&
		inner_rel->serverid == outer_rel->serverid)
	{
		if (inner_rel->userid == outer_rel->userid)
		{
			joinrel->serverid = outer_rel->serverid;
			joinrel->userid = outer_rel->userid;
			joinrel->useridiscurrent = outer_rel->useridiscurrent || inner_rel->useridiscurrent;
			joinrel->fdwroutine = outer_rel->fdwroutine;
		}
		else if (!OidIsValid(inner_rel->userid) &&
				 outer_rel->userid == GetUserId())
		{
			joinrel->serverid = outer_rel->serverid;
			joinrel->userid = outer_rel->userid;
			joinrel->useridiscurrent = true;
			joinrel->fdwroutine = outer_rel->fdwroutine;
		}
		else if (!OidIsValid(outer_rel->userid) &&
				 inner_rel->userid == GetUserId())
		{
			joinrel->serverid = outer_rel->serverid;
			joinrel->userid = inner_rel->userid;
			joinrel->useridiscurrent = true;
			joinrel->fdwroutine = outer_rel->fdwroutine;
		}
	}
}

/*
 * add_join_rel
 * 		将给定连接关系添加到给定 PlannerInfo 中的连接关系列表。
 * 		如果存在辅助哈希表，也将其添加到辅助哈希表中。
 */
static void
add_join_rel(PlannerInfo *root, RelOptInfo *joinrel)
{
	/* GEQO 要求我们将新的 joinrel 追加到列表末尾！ */
	root->join_rel_list = lappend(root->join_rel_list, joinrel);

	/* 如果存在辅助哈希表，则将其存入其中。 */
	if (root->join_rel_hash)
	{
		JoinHashEntry *hentry;
		bool		found;

		hentry = (JoinHashEntry *) hash_search(root->join_rel_hash,
											   &(joinrel->relids),
											   HASH_ENTER,
											   &found);
		Assert(!found);
		hentry->join_rel = joinrel;
	}
}

/*
 * build_join_rel
 * 	  返回与两个给定关系的并集对应的关系条目，如果尚不存在则创建新的
 * 	  关系条目。
 *
 * 'joinrelids' 是唯一标识该连接的 Relids 集合
 * 'outer_rel' 和 'inner_rel' 是待连接关系的关系节点
 * 'sjinfo'：连接上下文信息
 * 'pushed_down_joins'：所有现已完成的被下推外连接
 * 'restrictlist_ptr'：结果变量。如果不为 NULL，*restrictlist_ptr 会接收
 * 		适用于这对可连接关系的 RestrictInfo 节点列表。
 *
 * restrictlist_ptr 使该例程的 API 有点粗糙，但它避免了重复计算
 * restrictlist...
 */
RelOptInfo *
build_join_rel(PlannerInfo *root,
			   Relids joinrelids,
			   RelOptInfo *outer_rel,
			   RelOptInfo *inner_rel,
			   SpecialJoinInfo *sjinfo,
			   List *pushed_down_joins,
			   List **restrictlist_ptr)
{
	RelOptInfo *joinrel;
	List	   *restrictlist;

	/* 此函数应仅用于父关系之间的连接。 */
	Assert(!IS_OTHER_REL(outer_rel) && !IS_OTHER_REL(inner_rel));

	/*
	 * 查看是否已存在针对这组基本关系的 joinrel。
	 */
	joinrel = find_join_rel(root, joinrelids);

	if (joinrel)
	{
		/*
		 * 存在，因此我们只需要为这一对组成关系找出 restrictlist。
		 */
		if (restrictlist_ptr)
			*restrictlist_ptr = build_joinrel_restrictlist(root,
														   joinrel,
														   outer_rel,
														   inner_rel,
														   sjinfo);
		return joinrel;
	}

	/*
	 * 不存在，因此创建一个。
	 */
	joinrel = makeNode(RelOptInfo);
	joinrel->reloptkind = RELOPT_JOINREL;
	joinrel->relids = bms_copy(joinrelids);
	joinrel->rows = 0;
	/* 当且仅当并非要获取全部元组时，低启动代价才值得关注 */
	joinrel->consider_startup = (root->tuple_fraction > 0);
	joinrel->consider_param_startup = false;
	joinrel->consider_parallel = false;
	joinrel->pgs_mask = root->glob->default_pgs_mask;
	joinrel->reltarget = create_empty_pathtarget();
	joinrel->pathlist = NIL;
	joinrel->ppilist = NIL;
	joinrel->partial_pathlist = NIL;
	joinrel->cheapest_startup_path = NULL;
	joinrel->cheapest_total_path = NULL;
	joinrel->cheapest_parameterized_paths = NIL;
	/* 从子节点初始化 direct_lateral_relids；我们将在下方完成其计算 */
	joinrel->direct_lateral_relids =
		bms_union(outer_rel->direct_lateral_relids,
				  inner_rel->direct_lateral_relids);
	joinrel->lateral_relids = min_join_parameterization(root, joinrel->relids,
														outer_rel, inner_rel);
	joinrel->relid = 0;			/* 表明不是基本关系 */
	joinrel->rtekind = RTE_JOIN;
	joinrel->min_attr = 0;
	joinrel->max_attr = 0;
	joinrel->attr_needed = NULL;
	joinrel->attr_widths = NULL;
	joinrel->notnullattnums = NULL;
	joinrel->nulling_relids = NULL;
	joinrel->lateral_vars = NIL;
	joinrel->lateral_referencers = NULL;
	joinrel->indexlist = NIL;
	joinrel->statlist = NIL;
	joinrel->pages = 0;
	joinrel->tuples = 0;
	joinrel->allvisfrac = 0;
	joinrel->eclass_indexes = NULL;
	joinrel->subroot = NULL;
	joinrel->subplan_params = NIL;
	joinrel->rel_parallel_workers = -1;
	joinrel->amflags = 0;
	joinrel->serverid = InvalidOid;
	joinrel->userid = InvalidOid;
	joinrel->useridiscurrent = false;
	joinrel->fdwroutine = NULL;
	joinrel->fdw_private = NULL;
	joinrel->unique_for_rels = NIL;
	joinrel->non_unique_for_rels = NIL;
	joinrel->unique_rel = NULL;
	joinrel->unique_pathkeys = NIL;
	joinrel->unique_groupclause = NIL;
	joinrel->baserestrictinfo = NIL;
	joinrel->baserestrictcost.startup = 0;
	joinrel->baserestrictcost.per_tuple = 0;
	joinrel->baserestrict_min_security = UINT_MAX;
	joinrel->joininfo = NIL;
	joinrel->has_eclass_joins = false;
	joinrel->consider_partitionwise_join = false;	/* 稍后可能会改变 */
	joinrel->agg_info = NULL;
	joinrel->grouped_rel = NULL;
	joinrel->parent = NULL;
	joinrel->top_parent = NULL;
	joinrel->top_parent_relids = NULL;
	joinrel->part_scheme = NULL;
	joinrel->nparts = -1;
	joinrel->boundinfo = NULL;
	joinrel->partbounds_merged = false;
	joinrel->partition_qual = NIL;
	joinrel->part_rels = NULL;
	joinrel->live_parts = NULL;
	joinrel->all_partrels = NULL;
	joinrel->partexprs = NULL;
	joinrel->nullable_partexprs = NULL;

	/* 计算与外部关系相关的信息。 */
	set_foreign_rel_properties(joinrel, outer_rel, inner_rel);

	/*
	 * 仅用需要从此连接输出的 Var 和 PHV（即更高层连接子句或最终输出所需）
	 * 填充 joinrel 的目标列表。
	 *
	 * 注意：连接关系的目标列表顺序将取决于我们最初尝试从哪一对外部关系和
	 * 内部关系构建它。但无论如何，内容应当相同。
	 */
	build_joinrel_tlist(root, joinrel, outer_rel, sjinfo, pushed_down_joins,
						(sjinfo->jointype == JOIN_FULL));
	build_joinrel_tlist(root, joinrel, inner_rel, sjinfo, pushed_down_joins,
						(sjinfo->jointype != JOIN_INNER));
	add_placeholders_to_joinrel(root, joinrel, outer_rel, inner_rel, sjinfo);

	/*
	 * add_placeholders_to_joinrel 还负责将此处计算的任何 PlaceHolderVar 的
	 * ph_lateral 集合添加到 direct_lateral_relids，因此现在我们可以完成
	 * 它的计算。这非常类似于 min_join_parameterization 中传递闭包的
	 * lateral_relids 计算，只不过这里我们 *必须* 考虑添加的 PHV。
	 */
	joinrel->direct_lateral_relids =
		bms_del_members(joinrel->direct_lateral_relids, joinrel->relids);

	/*
	 * 为新的 joinrel 构建约束和连接子句列表。（调用方可能需要也可能不需要
	 * restrictlist，但无论如何我在 set_joinrel_size_estimates() 中需要它。）
	 */
	restrictlist = build_joinrel_restrictlist(root, joinrel,
											  outer_rel, inner_rel,
											  sjinfo);
	if (restrictlist_ptr)
		*restrictlist_ptr = restrictlist;
	build_joinrel_joinlist(joinrel, outer_rel, inner_rel);

	/*
	 * 这里也是检查该 joinrel 是否具有任何待处理 EquivalenceClass 连接的
	 * 合适位置。
	 */
	joinrel->has_eclass_joins = has_relevant_eclass_joinclause(root, joinrel);

	/*
	 * 设置 joinrel 的大小估算。
	 */
	set_joinrel_size_estimates(root, joinrel, outer_rel, inner_rel,
							   sjinfo, restrictlist);

	/*
	 * 如果该 joinrel 有可能在并行工作进程中扫描，则设置 consider_parallel
	 * 标志。如果 inner_rel 或 outer_rel 任一的该标志为 false，则 joinrel
	 * 的该标志也必须为 false。即使两者均为 true，目标列表或限定条件中仍可能
	 * 存在受并行限制的表达式。
	 *
	 * 注意，如果该关系中有两个以上的关系，它们可以按任意方式划分在 inner_rel
	 * 和 outer_rel 之间。我们假设这无关紧要，因为无论走哪条路径，在构建至该
	 * joinrel 的过程中我们都会遇到所有相同的基本关系和连接子句；因此无论如何
	 * 到达这里，我们都会做出相同的决定。
	 */
	if (inner_rel->consider_parallel && outer_rel->consider_parallel &&
		is_parallel_safe(root, (Node *) restrictlist) &&
		is_parallel_safe(root, (Node *) joinrel->reltarget->exprs))
		joinrel->consider_parallel = true;

	/*
	 * 允许插件对新 joinrel 的属性进行修改。操作可能包括更改大小估算、
	 * 清除 consider_parallel 或调整 pgs_mask。
	 */
	if (joinrel_setup_hook)
		(*joinrel_setup_hook) (root, joinrel, outer_rel, inner_rel, sjinfo,
							   restrictlist);

	/* 存储分区信息。 */
	build_joinrel_partition_info(root, joinrel, outer_rel, inner_rel, sjinfo,
								 restrictlist);

	/* 将 joinrel 添加到 PlannerInfo。 */
	add_join_rel(root, joinrel);

	/*
	 * 此外，如果动态规划连接搜索处于活动状态，则将新的 joinrel 添加到相应
	 * 的子列表。注意：你可能会认为关于成员数量的断言应该是相等，但某些层级 1
	 * 的关系可能已经是 joinrel 了，因此我们只能断言 <=。
	 */
	if (root->join_rel_level)
	{
		Assert(root->join_cur_level > 0);
		Assert(root->join_cur_level <= bms_num_members(joinrel->relids));
		root->join_rel_level[root->join_cur_level] =
			lappend(root->join_rel_level[root->join_cur_level], joinrel);
	}

	return joinrel;
}

/*
 * build_child_join_rel
 * 	  构建表示两个给定子关系之间连接的 RelOptInfo。
 *
 * 'outer_rel' 和 'inner_rel' 是正在连接的子关系的 RelOptInfo
 * 'parent_joinrel' 是表示父关系之间连接的 RelOptInfo。新 RelOptInfo
 * 		的部分成员通过转换该 RelOptInfo 的相应成员产生
 * 'restrictlist'：适用于这一对可连接关系的 RestrictInfo 节点列表
 * 'sjinfo'：子连接的连接类型详细信息
 * 'nappinfos' 和 'appinfos'：子 relid 的 AppendRelInfo 数组
 */
RelOptInfo *
build_child_join_rel(PlannerInfo *root, RelOptInfo *outer_rel,
					 RelOptInfo *inner_rel, RelOptInfo *parent_joinrel,
					 List *restrictlist, SpecialJoinInfo *sjinfo,
					 int nappinfos, AppendRelInfo **appinfos)
{
	RelOptInfo *joinrel = makeNode(RelOptInfo);

	/* 只有 "other" 关系之间的连接会到达此处。 */
	Assert(IS_OTHER_REL(outer_rel) && IS_OTHER_REL(inner_rel));

	/* 父 joinrel 应已设置 consider_partitionwise_join。 */
	Assert(parent_joinrel->consider_partitionwise_join);

	joinrel->reloptkind = RELOPT_OTHER_JOINREL;
	joinrel->relids = adjust_child_relids(parent_joinrel->relids,
										  nappinfos, appinfos);
	joinrel->rows = 0;
	/* 当且仅当并非要获取全部元组时，低启动代价才值得关注 */
	joinrel->consider_startup = (root->tuple_fraction > 0);
	joinrel->consider_param_startup = false;
	joinrel->consider_parallel = false;
	joinrel->pgs_mask = root->glob->default_pgs_mask;
	joinrel->reltarget = create_empty_pathtarget();
	joinrel->pathlist = NIL;
	joinrel->ppilist = NIL;
	joinrel->partial_pathlist = NIL;
	joinrel->cheapest_startup_path = NULL;
	joinrel->cheapest_total_path = NULL;
	joinrel->cheapest_parameterized_paths = NIL;
	joinrel->direct_lateral_relids = NULL;
	joinrel->lateral_relids = NULL;
	joinrel->relid = 0;			/* 表明不是基本关系 */
	joinrel->rtekind = RTE_JOIN;
	joinrel->min_attr = 0;
	joinrel->max_attr = 0;
	joinrel->attr_needed = NULL;
	joinrel->attr_widths = NULL;
	joinrel->notnullattnums = NULL;
	joinrel->nulling_relids = NULL;
	joinrel->lateral_vars = NIL;
	joinrel->lateral_referencers = NULL;
	joinrel->indexlist = NIL;
	joinrel->pages = 0;
	joinrel->tuples = 0;
	joinrel->allvisfrac = 0;
	joinrel->eclass_indexes = NULL;
	joinrel->subroot = NULL;
	joinrel->subplan_params = NIL;
	joinrel->amflags = 0;
	joinrel->serverid = InvalidOid;
	joinrel->userid = InvalidOid;
	joinrel->useridiscurrent = false;
	joinrel->fdwroutine = NULL;
	joinrel->fdw_private = NULL;
	joinrel->unique_rel = NULL;
	joinrel->unique_pathkeys = NIL;
	joinrel->unique_groupclause = NIL;
	joinrel->baserestrictinfo = NIL;
	joinrel->baserestrictcost.startup = 0;
	joinrel->baserestrictcost.per_tuple = 0;
	joinrel->joininfo = NIL;
	joinrel->has_eclass_joins = false;
	joinrel->consider_partitionwise_join = false;	/* 稍后可能会改变 */
	joinrel->agg_info = NULL;
	joinrel->grouped_rel = NULL;
	joinrel->parent = parent_joinrel;
	joinrel->top_parent = parent_joinrel->top_parent ? parent_joinrel->top_parent : parent_joinrel;
	joinrel->top_parent_relids = joinrel->top_parent->relids;
	joinrel->part_scheme = NULL;
	joinrel->nparts = -1;
	joinrel->boundinfo = NULL;
	joinrel->partbounds_merged = false;
	joinrel->partition_qual = NIL;
	joinrel->part_rels = NULL;
	joinrel->live_parts = NULL;
	joinrel->all_partrels = NULL;
	joinrel->partexprs = NULL;
	joinrel->nullable_partexprs = NULL;

	/* 计算与外部关系相关的信息。 */
	set_foreign_rel_properties(joinrel, outer_rel, inner_rel);

	/* 设置 reltarget 结构体 */
	build_child_join_reltarget(root, parent_joinrel, joinrel,
							   nappinfos, appinfos);

	/* 构建 joininfo 列表。 */
	joinrel->joininfo = (List *) adjust_appendrel_attrs(root,
														(Node *) parent_joinrel->joininfo,
														nappinfos,
														appinfos);

	/*
	 * 子连接中引用的横向 relid 将与父关系中引用的相同。
	 */
	joinrel->direct_lateral_relids = (Relids) bms_copy(parent_joinrel->direct_lateral_relids);
	joinrel->lateral_relids = (Relids) bms_copy(parent_joinrel->lateral_relids);

	/*
	 * 如果父 joinrel 具有待处理的等价类，子关系也是如此。
	 */
	joinrel->has_eclass_joins = parent_joinrel->has_eclass_joins;

	/* 如果父关系是并行安全的，则子 joinrel 也是并行安全的。 */
	joinrel->consider_parallel = parent_joinrel->consider_parallel;

	/* 设置子 joinrel 的大小估算。 */
	set_joinrel_size_estimates(root, joinrel, outer_rel, inner_rel,
							   sjinfo, restrictlist);

	/*
	 * 允许插件对新 joinrel 的属性进行修改。操作可能包括更改大小估算、
	 * 清除 consider_parallel 或调整 pgs_mask。（不过注意，清除
	 * consider_parallel 最好在父 joinrel 中完成，而不是这里。）
	 */
	if (joinrel_setup_hook)
		(*joinrel_setup_hook) (root, joinrel, outer_rel, inner_rel, sjinfo,
							   restrictlist);

	/* 分区之间的连接本身是否已分区？ */
	build_joinrel_partition_info(root, joinrel, outer_rel, inner_rel, sjinfo,
								 restrictlist);

	/* 我们仅构建一次该连接。 */
	Assert(!find_join_rel(root, joinrel->relids));

	/* 将该关系添加到 PlannerInfo。 */
	add_join_rel(root, joinrel);

	/*
	 * 我们可能需要对应于该子连接的 EquivalenceClass 成员，以便能够为它表示
	 * 排序路径键。与基本关系的子关系一样，除非存在相关的等价类连接（意味着
	 * 可能进行归并连接）或需要据以排序的路径键，否则我们不需要这样做。
	 */
	if (joinrel->has_eclass_joins || has_useful_pathkeys(root, parent_joinrel))
		add_child_join_rel_equivalences(root,
										nappinfos, appinfos,
										parent_joinrel, joinrel);

	return joinrel;
}

/*
 * min_join_parameterization
 *
 * 确定 joinrel 的最小可能参数化，即它所包含的 LATERAL 引用指向的
 * 其他关系集合。我们将该值保存在连接的 RelOptInfo 中。此函数从
 * build_join_rel() 中拆分出来，因为 join_is_legal() 需要该值来检查
 * 预期的连接。
 */
Relids
min_join_parameterization(PlannerInfo *root,
						  Relids joinrelids,
						  RelOptInfo *outer_rel,
						  RelOptInfo *inner_rel)
{
	Relids		result;

	/*
	 * 基本上我们只需要输入关系的 lateral_relids 并集，再减去已经位于该连接
	 * 中的关系。
	 *
	 * 这是一种有效的计算方法并不是显而易见的，因为看起来我们似乎忽略了
	 * 预定在该连接处计算、但不在任一输入中计算的 PlaceHolderVar 可能存在
	 * 的横向引用。然而，由于 create_lateral_join_info() 已经将所有此类
	 * PHV 引用记在连接的每个成员基本关系上，因此它们已经被计入输入关系的
	 * lateral_relids 中。同样，我们无需担心在这里执行传递闭包，因为这在
	 * 最初的基本关系 lateral_relids 中已经考虑过了。
	 */
	result = bms_union(outer_rel->lateral_relids, inner_rel->lateral_relids);
	result = bms_del_members(result, joinrelids);
	return result;
}

/*
 * build_joinrel_tlist
 * 	  根据一个输入关系构建连接关系的目标列表。
 * 	  （调用两次以处理两个输入关系。）
 *
 * 连接的目标列表包含其成员关系中在连接上方仍将被需要的所有 Var。
 * 此子例程将指定输入关系目标列表中所有此类 Var 添加到连接关系的目标
 * 列表。对于输入关系发出的任何 PlaceHolderVar 也是如此。
 *
 * 我们还会利用基本关系层级由 set_rel_width() 缓存的数据，计算连接输出
 * 的预期宽度。
 *
 * 如果该连接是可能将来自此输入关系的 Var 置空的外连接，则传入
 * can_null 为 true。如果是这样，我们（通常）会将该连接的 relid 添加到
 * 从输入向上冒泡的 Var 和 PHV 的置空位图（nulling bitmap）中。
 *
 * 构建外连接的目标列表时，如果该外连接依据外连接恒等式 3（参见
 * optimizer/README）与另一个外连接发生了交换，则需要特殊处理。我们必须
 * 采取措施，确保输出 Var 的置空位图与两个连接按语法顺序执行时相同；
 * 否则它们将无法与查询树更高层出现的 Var 匹配。匹配语法顺序规则的一个
 * 例外是：当一个外连接依据恒等式 3 被下推到另一个外连接的 RHS 中时，
 * 在如今位于上方的外连接也完成之前，我们不能将其 Var 标记为被置空。
 * 因此需要做三件事：
 *
 * 第一，仅当外连接已完全执行、且 Var 或 PHV 确实来自该外连接语法上
 * 可空的一侧（或两侧）时，我们才将该外连接的 relid 添加到置空位图。
 * 这处理了我们可能将
 * 		(A leftjoin B on (Pab)) leftjoin C on (Pbc)
 * 转换为
 * 		A leftjoin (B leftjoin C on (Pbc)) on (Pab)
 * 的情况。这里被下推的 B/C 连接还不能将 C 列标记为被置空，而如今位于
 * 上方的 A/B 连接不得将 C 列标记为被它自己置空。
 *
 * 第二，对 pushed_down_joins 中列出的每个 SpecialJoinInfo 执行同样的
 * 操作（在此例中，当我们处于如今位于上方的 A/B 连接处时，它就是 B/C
 * 连接）。这使得如今位于上方的连接能够完成对现在已具有完全有效值的
 * "C" Var 的标记。
 *
 * 第三，将 sjinfo->commute_above_r 中已成为 joinrel 一部分的任何 relid
 * 添加到可空 Var 和 PHV 的置空位图中。这处理了反向情况，即我们将
 * 		A leftjoin (B leftjoin C on (Pbc)) on (Pab)
 * 实现为
 * 		(A leftjoin B on (Pab)) leftjoin C on (Pbc)
 * B/C 连接发出的 C 列需要显示为同时被 B/C 和 A/B 连接置空，即使它们
 * 并未在物理上穿过 A/B 连接。
 */
static void
build_joinrel_tlist(PlannerInfo *root, RelOptInfo *joinrel,
					RelOptInfo *input_rel,
					SpecialJoinInfo *sjinfo,
					List *pushed_down_joins,
					bool can_null)
{
	Relids		relids = joinrel->relids;
	int64		tuple_width = joinrel->reltarget->width;
	ListCell   *vars;
	ListCell   *lc;

	foreach(vars, input_rel->reltarget->exprs)
	{
		Var		   *var = (Var *) lfirst(vars);

		/*
		 * 对于 PlaceHolderVar，我们必须查找其 PlaceHolderInfo。
		 */
		if (IsA(var, PlaceHolderVar))
		{
			PlaceHolderVar *phv = (PlaceHolderVar *) var;
			PlaceHolderInfo *phinfo = find_placeholder_info(root, phv);

			/* 在该 joinrel 上方是否仍需要它？ */
			if (bms_nonempty_difference(phinfo->ph_needed, relids))
			{
				/*
				 * 是的，将其添加到输出。如果该连接可能会置空此输入，我们必须更新
				 * PHV 的 phnullingrels，这意味着需要制作一份副本。
				 */
				if (can_null)
				{
					phv = copyObject(phv);
					/* 参阅上方注释以理解此逻辑 */
					if (sjinfo->ojrelid != 0 &&
						bms_is_member(sjinfo->ojrelid, relids) &&
						(bms_is_subset(phv->phrels, sjinfo->syn_righthand) ||
						 (sjinfo->jointype == JOIN_FULL &&
						  bms_is_subset(phv->phrels, sjinfo->syn_lefthand))))
						phv->phnullingrels = bms_add_member(phv->phnullingrels,
															sjinfo->ojrelid);
					foreach(lc, pushed_down_joins)
					{
						SpecialJoinInfo *othersj = (SpecialJoinInfo *) lfirst(lc);

						Assert(bms_is_member(othersj->ojrelid, relids));
						if (bms_is_subset(phv->phrels, othersj->syn_righthand))
							phv->phnullingrels = bms_add_member(phv->phnullingrels,
																othersj->ojrelid);
					}
					phv->phnullingrels =
						bms_join(phv->phnullingrels,
								 bms_intersect(sjinfo->commute_above_r,
											   relids));
				}

				joinrel->reltarget->exprs = lappend(joinrel->reltarget->exprs,
													phv);
				/* 将预计算结果向上冒泡的代价为零 */
				tuple_width += phinfo->ph_width;
			}
			continue;
		}

		/*
		 * 否则，基本关系或连接关系目标列表中的任何项都应当是 Var。
		 * （更一般的情况只会出现在 appendrel 子关系中，这里永远不会看到它们。）
		 */
		if (!IsA(var, Var))
			elog(ERROR, "unexpected node type in rel targetlist: %d",
				 (int) nodeTag(var));

		if (var->varno == ROWID_VAR)
		{
			/* UPDATE/DELETE/MERGE 行标识变量始终是必需的 */
			RowIdentityVarInfo *ridinfo = (RowIdentityVarInfo *)
				list_nth(root->row_identity_vars, var->varattno - 1);

			/* 根据 RowIdentityVarInfo 更新 reltarget 宽度估算 */
			tuple_width += ridinfo->rowidwidth;
		}
		else
		{
			RelOptInfo *baserel;
			int			ndx;

			/* 获取 Var 所属的原始基本关系 */
			baserel = find_base_rel(root, var->varno);

			/* 在该 joinrel 上方是否仍需要它？ */
			ndx = var->varattno - baserel->min_attr;
			if (!bms_nonempty_difference(baserel->attr_needed[ndx], relids))
				continue;		/* 不再需要，跳过 */

			/* 根据基本关系的 attr_widths 更新 reltarget 宽度估算 */
			tuple_width += baserel->attr_widths[ndx];
		}

		/*
		 * 将该 Var 添加到输出中。如果此连接可能会置空该输入，我们必须更新 Var
		 * 的 varnullingrels，这意味着需要制作一份副本。但注意我们从不向行标识
		 * Var 添加 nullingrel 位（参见 setrefs.c 中的注释）。
		 */
		if (can_null && var->varno != ROWID_VAR)
		{
			var = copyObject(var);
			/* 参阅上方注释以理解此逻辑 */
			if (sjinfo->ojrelid != 0 &&
				bms_is_member(sjinfo->ojrelid, relids) &&
				(bms_is_member(var->varno, sjinfo->syn_righthand) ||
				 (sjinfo->jointype == JOIN_FULL &&
				  bms_is_member(var->varno, sjinfo->syn_lefthand))))
				var->varnullingrels = bms_add_member(var->varnullingrels,
													 sjinfo->ojrelid);
			foreach(lc, pushed_down_joins)
			{
				SpecialJoinInfo *othersj = (SpecialJoinInfo *) lfirst(lc);

				Assert(bms_is_member(othersj->ojrelid, relids));
				if (bms_is_member(var->varno, othersj->syn_righthand))
					var->varnullingrels = bms_add_member(var->varnullingrels,
														 othersj->ojrelid);
			}
			var->varnullingrels =
				bms_join(var->varnullingrels,
						 bms_intersect(sjinfo->commute_above_r,
									   relids));
		}

		joinrel->reltarget->exprs = lappend(joinrel->reltarget->exprs,
											var);

		/* Var 的代价为零，因此无需调整 reltarget->cost */
	}

	joinrel->reltarget->width = clamp_width_est(tuple_width);
}

/*
 * build_joinrel_restrictlist
 * build_joinrel_joinlist
 * 	  这些例程根据被连接关系的 joininfo 列表，为连接关系构建约束子句
 * 	  和连接子句列表。
 *
 * 	  这些例程之所以分开，是因为约束列表必须为我们考虑的每一对输入
 * 	  子关系重新构建，而连接列表对于任意连接 RelOptInfo 只需计算一次。
 * 	  连接列表完全由构成 joinrel 的关系集合决定，因此从任意候选子关系对
 * 	  都应得到相同的结果（顺序除外）。但约束列表是子关系中未处理的所有
 * 	  子句，因此它取决于所考虑的子关系对。
 *
 * 	  如果来自输入关系的连接子句引用了尚未存在于 joinrel 中的基本关系+
 * 	  外连接关系，那么它对于该 joinrel 仍然是连接子句；我们将其放入
 * 	  joinrel 的 joininfo 列表中。否则，该子句现在是该连接关系的约束
 * 	  子句，我们将其返回给 build_joinrel_restrictlist() 的调用方，以存储
 * 	  在由这对子关系构建的连接路径中。（它将无需在连接树上方继续考虑。）
 *
 * 	  在很多情况下，我们会在两个输入关系的连接列表中发现相同的
 * 	  RestrictInfo，因此务必去除重复项。指针相等性应该足以测试重复项，
 * 	  因为所有不同的连接列表条目最终都指向由 distribute_restrictinfo_to_rels()
 * 	  推入其中的 RestrictInfo。
 *
 * 'joinrel' 是一个连接关系节点
 * 'outer_rel' 和 'inner_rel' 是可连接以形成 joinrel 的一对关系。
 * 'sjinfo'：连接上下文信息
 *
 * build_joinrel_restrictlist() 返回相关 restrictinfo 的列表，而
 * build_joinrel_joinlist() 将其结果存储在 joinrel 的 joininfo 列表中。
 * 这两者之一必须接收每一条给定的子句！
 *
 * 注意：以前，我们对每个输入的 RestrictInfo 都制作深（!）拷贝以传递给
 * 连接关系。我认为这不再有必要，因为 RestrictInfo 节点不再依赖上下文。
 * 相反，只需在为连接关系构建的列表中包含原始节点即可。
 */
static List *
build_joinrel_restrictlist(PlannerInfo *root,
						   RelOptInfo *joinrel,
						   RelOptInfo *outer_rel,
						   RelOptInfo *inner_rel,
						   SpecialJoinInfo *sjinfo)
{
	List	   *result;
	Relids		both_input_relids;

	both_input_relids = bms_union(outer_rel->relids, inner_rel->relids);

	/*
	 * 收集语法上属于此层级的所有子句，并去除所有重复项（这很重要，因为
	 * 我们会看到很多相同的子句同时来自两个输入关系）。
	 */
	result = subbuild_joinrel_restrictlist(root, joinrel, outer_rel,
										   both_input_relids, NIL);
	result = subbuild_joinrel_restrictlist(root, joinrel, inner_rel,
										   both_input_relids, result);

	/*
	 * 加上所有从 EquivalenceClass 派生的子句。这些子句不可能与 joininfo
	 * 列表中的子句冗余，因此无需费心检查。
	 */
	result = list_concat(result,
						 generate_join_implied_equalities(root,
														  joinrel->relids,
														  outer_rel->relids,
														  inner_rel,
														  sjinfo));

	return result;
}

static void
build_joinrel_joinlist(RelOptInfo *joinrel,
					   RelOptInfo *outer_rel,
					   RelOptInfo *inner_rel)
{
	List	   *result;

	/*
	 * 收集语法上属于此层级上方的所有子句，并去除所有重复项（这很重要，
	 * 因为我们会看到很多相同的子句同时来自两个输入关系）。
	 */
	result = subbuild_joinrel_joinlist(joinrel, outer_rel->joininfo, NIL);
	result = subbuild_joinrel_joinlist(joinrel, inner_rel->joininfo, result);

	joinrel->joininfo = result;
}

static List *
subbuild_joinrel_restrictlist(PlannerInfo *root,
							  RelOptInfo *joinrel,
							  RelOptInfo *input_rel,
							  Relids both_input_relids,
							  List *new_restrictlist)
{
	ListCell   *l;

	foreach(l, input_rel->joininfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(l);

		if (bms_is_subset(rinfo->required_relids, joinrel->relids))
		{
			/*
			 * 该子句应当成为 joinrel 的约束子句，因为它不引用任何外部关系。
			 * 然而，如果它是克隆子句，那么此时求值可能为时已晚，因此我们必须检查。
			 * （如果太晚了，就忽略该子句，相信另一个克隆子句已被或将被选中。）
			 * 克隆子句始终应当是外连接子句，因此我们与 both_input_relids 进行比较。
			 */
			if (rinfo->has_clone || rinfo->is_clone)
			{
				Assert(!RINFO_IS_PUSHED_DOWN(rinfo, joinrel->relids));
				if (!bms_is_subset(rinfo->required_relids, both_input_relids))
					continue;
				if (bms_overlap(rinfo->incompatible_relids, both_input_relids))
					continue;
			}
			else
			{
				/*
				 * 对于非克隆子句，我们只需断言它是正确的。这些子句可能是连接子句，
				 * 也可能是过滤子句；如果是连接子句，那么它不应引用当前连接的输出。
				 * （检查 incompatible_relids 没什么意义，因为它将为 NULL。）
				 */
				Assert(RINFO_IS_PUSHED_DOWN(rinfo, joinrel->relids) ||
					   bms_is_subset(rinfo->required_relids,
									 both_input_relids));
			}

			/*
			 * 好的，将其添加到列表中，注意去除重复项。（由于不同连接列表中的
			 * RestrictInfo 节点是多重链接而非复制的，指针相等性应足以作为测试。）
			 */
			new_restrictlist = list_append_unique_ptr(new_restrictlist, rinfo);
		}
		else
		{
			/*
			 * 该子句在此层级仍然是连接子句，因此我们在此例程中忽略它。
			 */
		}
	}

	return new_restrictlist;
}

static List *
subbuild_joinrel_joinlist(RelOptInfo *joinrel,
						  List *joininfo_list,
						  List *new_joininfo)
{
	ListCell   *l;

	/* 预期仅针对父关系之间的连接调用。 */
	Assert(joinrel->reloptkind == RELOPT_JOINREL);

	foreach(l, joininfo_list)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(l);

		if (bms_is_subset(rinfo->required_relids, joinrel->relids))
		{
			/*
			 * 该子句成为 joinrel 的约束子句，因为它不引用任何外部关系。因此我们
			 * 可以在此例程中忽略它。
			 */
		}
		else
		{
			/*
			 * 该子句在此层级仍然是连接子句，因此将其添加到新的 joininfo 列表中，
			 * 注意去除重复项。（由于不同连接列表中的 RestrictInfo 节点是多重链接
			 * 而非复制的，指针相等性应足以作为测试。）
			 */
			new_joininfo = list_append_unique_ptr(new_joininfo, rinfo);
		}
	}

	return new_joininfo;
}


/*
 * fetch_upper_rel
 * 		构建一个描述扫描/连接之后某类查询处理的 RelOptInfo，或者如果
 * 		已经有人构建过它，则返回已有的那个。
 *
 * "upper"（上层）关系由一个 UpperRelationKind 和一个 Relids 集合标识。
 * Relids 集合的含义未在此处指定，并且很可能因关系种类而异。
 *
 * 上层 RelOptInfo 中的大部分字段未被使用，也未在此处设置（不过 makeNode
 * 应确保它们为零）。我们基本上只关心 add_path() 和 set_cheapest() 感兴趣
 * 的字段。
 */
RelOptInfo *
fetch_upper_rel(PlannerInfo *root, UpperRelationKind kind, Relids relids)
{
	RelOptInfo *upperrel;
	ListCell   *lc;

	/*
	 * 目前，我们的索引数据结构仅仅是每种关系类型对应一个 List。如果将来某种
	 * 类型的数量多到这种方式表现不佳，我们可以加以改进。此函数之外的任何代码
	 * 都不应假定如何查找某个特定的 upperrel。
	 */

	/* 如果已经为该查询创建了这个 upperrel，则返回它 */
	foreach(lc, root->upper_rels[kind])
	{
		upperrel = (RelOptInfo *) lfirst(lc);

		if (bms_equal(upperrel->relids, relids))
			return upperrel;
	}

	upperrel = makeNode(RelOptInfo);
	upperrel->reloptkind = RELOPT_UPPER_REL;
	upperrel->relids = bms_copy(relids);
	upperrel->pgs_mask = root->glob->default_pgs_mask;

	/* 当且仅当并非要获取全部元组时，低启动代价才值得关注 */
	upperrel->consider_startup = (root->tuple_fraction > 0);
	upperrel->consider_param_startup = false;
	upperrel->consider_parallel = false;	/* 稍后可能会改变 */
	upperrel->reltarget = create_empty_pathtarget();
	upperrel->pathlist = NIL;
	upperrel->cheapest_startup_path = NULL;
	upperrel->cheapest_total_path = NULL;
	upperrel->cheapest_parameterized_paths = NIL;

	root->upper_rels[kind] = lappend(root->upper_rels[kind], upperrel);

	return upperrel;
}


/*
 * find_childrel_parents
 * 		计算 appendrel 子关系的父 relid 集合。
 *
 * 由于 appendrel 可以嵌套，子关系可能拥有多层 appendrel 祖先。此函数
 * 计算所有父关系 ID 构成的 Relids 集合。
 */
Relids
find_childrel_parents(PlannerInfo *root, RelOptInfo *rel)
{
	Relids		result = NULL;

	Assert(rel->reloptkind == RELOPT_OTHER_MEMBER_REL);
	Assert(rel->relid > 0 && rel->relid < root->simple_rel_array_size);

	do
	{
		AppendRelInfo *appinfo = root->append_rel_array[rel->relid];
		Index		prelid = appinfo->parent_relid;

		result = bms_add_member(result, prelid);

		/* 向上遍历到父关系；如果父关系也是子关系，则继续循环 */
		rel = find_base_rel(root, prelid);
	} while (rel->reloptkind == RELOPT_OTHER_MEMBER_REL);

	Assert(rel->reloptkind == RELOPT_BASEREL);

	return result;
}


/*
 * get_baserel_parampathinfo
 * 		获取基本关系参数化路径的 ParamPathInfo；如果尚不存在，则构建一个。
 *
 * 这将参数化路径的行数估算集中处理。我们需要缓存这些估算值，以确保
 * 对给定关系中具有相同参数化的所有路径使用相同的行数。这里也是确定
 * 参数化路径将负责求值哪些可移动连接子句的方便位置。
 */
ParamPathInfo *
get_baserel_parampathinfo(PlannerInfo *root, RelOptInfo *baserel,
						  Relids required_outer)
{
	ParamPathInfo *ppi;
	Relids		joinrelids;
	List	   *pclauses;
	List	   *eqclauses;
	Bitmapset  *pserials;
	double		rows;
	ListCell   *lc;

	/* 如果关系有 LATERAL 引用，则它的每条路径都应考虑这些引用 */
	Assert(bms_is_subset(baserel->lateral_relids, required_outer));

	/* 非参数化路径没有 ParamPathInfo */
	if (bms_is_empty(required_outer))
		return NULL;

	Assert(!bms_overlap(baserel->relids, required_outer));

	/* 如果该参数化已经有了 PPI，直接返回它 */
	if ((ppi = find_param_path_info(baserel, required_outer)))
		return ppi;

	/*
	 * 找出在给定此参数化下可移动到该基本关系的所有连接子句。
	 */
	joinrelids = bms_union(baserel->relids, required_outer);
	pclauses = NIL;
	pserials = NULL;
	foreach(lc, baserel->joininfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		if (!join_clause_is_movable_into(rinfo,
										 baserel->relids,
										 joinrelids))
			continue;

		/*
		 * 如果是克隆子句，则丢弃与已在求值点下方计算过的某个外连接不兼容的
		 * 变体；其他某个变体才是应当应用的正确变体。
		 *
		 * 在同一种参数化下可能有多个变体通过该测试，但仅当它们在语法解析树上
		 * 完全相同时才会如此，这种情况发生在可交换的外连接未置空该子句实际
		 * 引用的任何 Var 时。（否则，变体多出的 nullingrels 会将该外连接放入
		 * 其 clause_relids 中，因此能够移动到此处意味着该连接属于参数化的一部分，
		 * 而较小的变体会在上方被拒绝。）完全相同的变体在 required_relids 和
		 * incompatible_relids 上仍有差异，并且连接层级的子句选择需要它们全部：
		 * 每一个都是某种连接顺序下唯一合法的选择。不过在此处，这种区分没有意义，
		 * 因为同一个 ParamPathInfo 服务于所有能够使用该路径的连接顺序，而完全
		 * 相同的变体在任何顺序下都是正确的。因此只需强制执行第一个留存的变体，
		 * 通过匹配 rinfo_serial 来识别后续变体；同时强制执行它们既浪费执行开销，
		 * 又会多次应用该子句的选择率。
		 */
		if (rinfo->has_clone || rinfo->is_clone)
		{
			if (bms_overlap(rinfo->incompatible_relids, joinrelids))
				continue;
			if (bms_is_member(rinfo->rinfo_serial, pserials))
				continue;
		}

		pclauses = lappend(pclauses, rinfo);
		pserials = bms_add_member(pserials, rinfo->rinfo_serial);
	}

	/*
	 * 也将由 EquivalenceClass 生成的连接子句加入进来，将其序列号并入
	 * pserials。（这些子句必然满足 join_clause_is_movable_into；但在启用
	 * 断言的构建中，还是验证一下吧。）
	 */
	eqclauses = generate_join_implied_equalities(root,
												 joinrelids,
												 required_outer,
												 baserel,
												 NULL);
	foreach(lc, eqclauses)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		Assert(join_clause_is_movable_into(rinfo,
										   baserel->relids,
										   joinrelids));
		pserials = bms_add_member(pserials, rinfo->rinfo_serial);
	}
	pclauses = list_concat(pclauses, eqclauses);

	/* 估算该参数化扫描返回的行数 */
	rows = get_parameterized_baserel_size(root, baserel, pclauses);

	/* 现在我们可以构建 ParamPathInfo 了 */
	ppi = makeNode(ParamPathInfo);
	ppi->ppi_req_outer = required_outer;
	ppi->ppi_rows = rows;
	ppi->ppi_clauses = pclauses;
	ppi->ppi_serials = pserials;
	baserel->ppilist = lappend(baserel->ppilist, ppi);

	return ppi;
}

/*
 * get_joinrel_parampathinfo
 * 		获取连接关系参数化路径的 ParamPathInfo；如果尚不存在，则构建一个。
 *
 * 这将参数化路径的行数估算集中处理。我们需要缓存这些估算值，以确保
 * 对给定关系中具有相同参数化的所有路径使用相同的行数。这里也是确定
 * 参数化路径将负责求值哪些可移动连接子句的方便位置。
 *
 * outer_path 和 inner_path 是可用于构建连接的一对输入路径，而
 * restrict_clauses 是使用这些输入时必须在连接节点处应用的常规连接子句
 * （包括从 EquivalenceClass 派生的子句）列表。
 *
 * 与基本关系的情况不同，在连接处要强制执行的可移动连接子句集合会随所选
 * 输入路径对而变化，因此即使我们已经有了匹配的 ParamPathInfo，也必须
 * 计算该集合并返回它。我们通过将下移到此连接的所有子句添加到输入/输出
 * 参数 *restrict_clauses 中来处理这一点。（添加方式不会修改传入的 List
 * 结构。）
 *
 * 注意：在考虑嵌套循环连接时，调用方必须已从 restrict_clauses 中移除了
 * 所有本身预定推入右侧路径的可移动子句。由于其他连接类型不需要这样做，
 * 我们不在此处处理。
 */
ParamPathInfo *
get_joinrel_parampathinfo(PlannerInfo *root, RelOptInfo *joinrel,
						  Path *outer_path,
						  Path *inner_path,
						  SpecialJoinInfo *sjinfo,
						  Relids required_outer,
						  List **restrict_clauses)
{
	ParamPathInfo *ppi;
	Relids		join_and_req;
	Relids		outer_and_req;
	Relids		inner_and_req;
	List	   *pclauses;
	Bitmapset  *pserials;
	List	   *eclauses;
	List	   *dropped_ecs;
	double		rows;
	ListCell   *lc;

	/* 如果关系有 LATERAL 引用，则它的每条路径都应考虑这些引用 */
	Assert(bms_is_subset(joinrel->lateral_relids, required_outer));

	/* 非参数化路径没有 ParamPathInfo 或额外的连接子句 */
	if (bms_is_empty(required_outer))
		return NULL;

	Assert(!bms_overlap(joinrel->relids, required_outer));

	/*
	 * 找出在给定此参数化下可移动到该连接关系的所有连接子句。这些子句可以
	 * 移动到此连接，但不能移动到任一输入路径。将非参数化输入路径视为不接受
	 * 参数化子句（按上面的快捷退出逻辑，它确实不会接受），即使连接子句移动
	 * 规则可能允许将同样的子句移动到该关系的参数化路径中。
	 */
	join_and_req = bms_union(joinrel->relids, required_outer);
	if (outer_path->param_info)
		outer_and_req = bms_union(outer_path->parent->relids,
								  PATH_REQ_OUTER(outer_path));
	else
		outer_and_req = NULL;	/* 外侧路径不接受参数 */
	if (inner_path->param_info)
		inner_and_req = bms_union(inner_path->parent->relids,
								  PATH_REQ_OUTER(inner_path));
	else
		inner_and_req = NULL;	/* 内侧路径不接受参数 */

	pclauses = NIL;
	pserials = NULL;
	foreach(lc, joinrel->joininfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		if (!join_clause_is_movable_into(rinfo,
										 joinrel->relids,
										 join_and_req) ||
			join_clause_is_movable_into(rinfo,
										outer_path->parent->relids,
										outer_and_req) ||
			join_clause_is_movable_into(rinfo,
										inner_path->parent->relids,
										inner_and_req))
			continue;

		/* 如上所述，克隆子句仅应用一个变体 */
		if (rinfo->has_clone || rinfo->is_clone)
		{
			if (bms_overlap(rinfo->incompatible_relids, join_and_req))
				continue;
			if (bms_is_member(rinfo->rinfo_serial, pserials))
				continue;
		}

		pclauses = lappend(pclauses, rinfo);
		pserials = bms_add_member(pserials, rinfo->rinfo_serial);
	}

	/* 同样考虑由 EquivalenceClass 生成的连接子句 */
	eclauses = generate_join_implied_equalities(root,
												join_and_req,
												required_outer,
												joinrel,
												NULL);
	/* 我们只需要那些不能移动到更低层级的子句 */
	dropped_ecs = NIL;
	foreach(lc, eclauses)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		Assert(join_clause_is_movable_into(rinfo,
										   joinrel->relids,
										   join_and_req));
		if (join_clause_is_movable_into(rinfo,
										outer_path->parent->relids,
										outer_and_req))
			continue;			/* 如果可移动到 LHS 则丢弃 */
		if (join_clause_is_movable_into(rinfo,
										inner_path->parent->relids,
										inner_and_req))
		{
			/* 如果可移动到 RHS 则丢弃，但记住 EC 以供下方使用 */
			Assert(rinfo->left_ec == rinfo->right_ec);
			dropped_ecs = lappend(dropped_ecs, rinfo->left_ec);
			continue;
		}
		pclauses = lappend(pclauses, rinfo);
	}

	/*
	 * EquivalenceClass 处理起来比我们希望的更麻烦，因为给定的 EC 可以根据
	 * 上下文生成不同的子句。假设我们有一个 EC {X.X, Y.Y, Z.Z}，其中 X 和 Y
	 * 分别是当前连接的 LHS 和 RHS，Z 在 required_outer 中，并进一步假设
	 * inner_path 由 X 和 Z 共同参数化。上面的代码会从该 EC 生成 Z.Z = X.X 或
	 * Z.Z = Y.Y，在后一种情况下会因为它可以移动到 RHS 而将其丢弃。然而，
	 * EC 机制在 inner_path 内部可能生成了 Y.Y = X.X 或 Y.Y = Z.Z 作为 EC
	 * 强制子句；它不会同时生成两者，而我们在这里很难分辨它到底选了哪一个。
	 * 如果不在当前连接添加任何子句，最终对 EC 的强制执行就会不足；Z.Z 或 X.X
	 * 将无法被约束为等于该 EC 的其他成员。（当我们接下来将 Z 连接到此 X/Y
	 * 路径时，我们肯定会丢弃在该连接处生成的任意 EC 子句，因此这个遗漏稍后
	 * 不会得到修复。）
	 *
	 * 为了处理这个问题，对于我们从中丢弃了此类子句的每个 EC，尝试生成一条
	 * 连接 required_outer 关系与连接 LHS 的子句（在上述例子中即 "Z.Z = X.X"）。
	 * 如果成功，并且该子句不能移动到 LHS，则将其添加到当前连接的约束子句中。
	 * （如果 EC 无法生成这样的子句，那么它在这里没有任何需要强制执行的内容；
	 * 而如果该子句可以移动到 LHS，那么它应当已经在该路径内部被强制执行了。）
	 *
	 * 当 EC 需要约束在该连接处新近可计算的 EC 成员时，它可能会发出上面已经
	 * 返回并被我们收入 pclauses 的子句。因此，在接受更多子句之前执行一次最终
	 * 的列表成员检查。（指针比较应当足以检测重复项，因为 EC 会缓存派生子句。）
	 *
	 * 注意，对于子句被认为可移动到 LHS 的 EC，我们不需要类似的处理，因为 LHS
	 * 不能引用 RHS，所以在它内部实际可能强制执行什么方面不存在类似的歧义。
	 */
	if (dropped_ecs)
	{
		Relids		real_outer_and_req;

		real_outer_and_req = bms_union(outer_path->parent->relids,
									   required_outer);
		eclauses =
			generate_join_implied_equalities_for_ecs(root,
													 dropped_ecs,
													 real_outer_and_req,
													 required_outer,
													 outer_path->parent);
		foreach(lc, eclauses)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

			Assert(join_clause_is_movable_into(rinfo,
											   outer_path->parent->relids,
											   real_outer_and_req));
			if (join_clause_is_movable_into(rinfo,
											outer_path->parent->relids,
											outer_and_req))
				continue;		/* 如果可移动到 LHS 则丢弃 */
			if (list_member_ptr(pclauses, rinfo))
				continue;		/* 如果已被接受则丢弃 */
			pclauses = lappend(pclauses, rinfo);
		}
	}

	/*
	 * 现在，将已识别的下移子句附着到调用方的 restrict_clauses 列表。
	 * 按此顺序使用 list_concat，可以保持 restrict_clauses 原有的列表结构
	 * 不被破坏。
	 */
	*restrict_clauses = list_concat(pclauses, *restrict_clauses);

	/* 如果该参数化已经有了 PPI，直接返回它 */
	if ((ppi = find_param_path_info(joinrel, required_outer)))
		return ppi;

	/* 估算该参数化连接返回的行数 */
	rows = get_parameterized_joinrel_size(root, joinrel,
										  outer_path,
										  inner_path,
										  sjinfo,
										  *restrict_clauses);

	/*
	 * 现在我们可以构建 ParamPathInfo 了。不过没有必要保存依赖输入路径对的
	 * 子句列表。
	 *
	 * 注意：在 GEQO 模式下，我们会在临时内存上下文中被调用，但 joinrel
	 * 结构体也在该上下文中，因此没有问题。
	 */
	ppi = makeNode(ParamPathInfo);
	ppi->ppi_req_outer = required_outer;
	ppi->ppi_rows = rows;
	ppi->ppi_clauses = NIL;
	ppi->ppi_serials = NULL;
	joinrel->ppilist = lappend(joinrel->ppilist, ppi);

	return ppi;
}

/*
 * get_appendrel_parampathinfo
 * 		获取追加关系参数化路径的 ParamPathInfo。
 *
 * 对于追加关系，行数估算就是其子关系估算值的总和。然而，我们仍然需要
 * 一个 ParamPathInfo 来标记该路径需要参数。因此这里只需创建一个合适
 * 的结构体，其 ppi_rows 为零（也没有 ppi_clauses，因为 Append 节点
 * 不负责检查限定条件）。
 */
ParamPathInfo *
get_appendrel_parampathinfo(RelOptInfo *appendrel, Relids required_outer)
{
	ParamPathInfo *ppi;

	/* 如果关系有 LATERAL 引用，则它的每条路径都应考虑这些引用 */
	Assert(bms_is_subset(appendrel->lateral_relids, required_outer));

	/* 非参数化路径没有 ParamPathInfo */
	if (bms_is_empty(required_outer))
		return NULL;

	Assert(!bms_overlap(appendrel->relids, required_outer));

	/* 如果该参数化已经有了 PPI，直接返回它 */
	if ((ppi = find_param_path_info(appendrel, required_outer)))
		return ppi;

	/* 否则构建 ParamPathInfo */
	ppi = makeNode(ParamPathInfo);
	ppi->ppi_req_outer = required_outer;
	ppi->ppi_rows = 0;
	ppi->ppi_clauses = NIL;
	ppi->ppi_serials = NULL;
	appendrel->ppilist = lappend(appendrel->ppilist, ppi);

	return ppi;
}

/*
 * 如果给定关系中已存在由 required_outer 指定的参数化对应的
 * ParamPathInfo，则返回它；否则返回 NULL。
 */
ParamPathInfo *
find_param_path_info(RelOptInfo *rel, Relids required_outer)
{
	ListCell   *lc;

	foreach(lc, rel->ppilist)
	{
		ParamPathInfo *ppi = (ParamPathInfo *) lfirst(lc);

		if (bms_equal(ppi->ppi_req_outer, required_outer))
			return ppi;
	}

	return NULL;
}

/*
 * get_param_path_clause_serials
 * 		给定一条参数化 Path，返回在该 Path 内强制执行的已下推子句集合
 * 		（由 rinfo_serial 编号标识）。
 */
Bitmapset *
get_param_path_clause_serials(Path *path)
{
	if (path->param_info == NULL)
		return NULL;			/* 非参数化 */

	/*
	 * 如 generate_orderedappend_paths 的注释所述，我们目前不支持参数化的
	 * MergeAppend 路径。
	 */
	Assert(!IsA(path, MergeAppendPath));

	if (IsA(path, NestPath) ||
		IsA(path, MergePath) ||
		IsA(path, HashPath))
	{
		/*
		 * 对于连接路径，将任一输入路径内强制执行的子句与在该路径中作为
		 * joinrestrictinfo 强制执行的子句合并。注意 joinrestrictinfo 可能包含
		 * 一些未下推的子句，但就当前目的而言，将它们包含在结果中是可以的。
		 * （若要更谨慎些，可以检查 clause_relids 是否与路径参数化重叠，但目前
		 * 不值得花费这些 CPU 周期。）
		 */
		JoinPath   *jpath = (JoinPath *) path;
		Bitmapset  *pserials;
		ListCell   *lc;

		pserials = NULL;
		pserials = bms_add_members(pserials,
								   get_param_path_clause_serials(jpath->outerjoinpath));
		pserials = bms_add_members(pserials,
								   get_param_path_clause_serials(jpath->innerjoinpath));
		foreach(lc, jpath->joinrestrictinfo)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

			pserials = bms_add_member(pserials, rinfo->rinfo_serial);
		}
		return pserials;
	}
	else if (IsA(path, AppendPath))
	{
		/*
		 * 对于 appendrel，取每条输入路径中强制执行的子句集合的交集。
		 */
		AppendPath *apath = (AppendPath *) path;
		Bitmapset  *pserials;
		ListCell   *lc;

		pserials = NULL;
		foreach(lc, apath->subpaths)
		{
			Path	   *subpath = (Path *) lfirst(lc);
			Bitmapset  *subserials;

			subserials = get_param_path_clause_serials(subpath);
			if (lc == list_head(apath->subpaths))
				pserials = bms_copy(subserials);
			else
				pserials = bms_int_members(pserials, subserials);
		}
		return pserials;
	}
	else
	{
		/*
		 * 否则，它是基本关系路径，我们可以使用先前计算的序列号集合。
		 */
		return path->param_info->ppi_serials;
	}
}

/*
 * build_joinrel_partition_info
 * 		检查正在连接的两个关系是否可以使用逐分区连接（partitionwise join），
 * 		如果是，则初始化生成的分区连接关系的分区信息。
 */
static void
build_joinrel_partition_info(PlannerInfo *root,
							 RelOptInfo *joinrel, RelOptInfo *outer_rel,
							 RelOptInfo *inner_rel, SpecialJoinInfo *sjinfo,
							 List *restrictlist)
{
	PartitionScheme part_scheme;

	/* 如果禁用了逐分区连接技术，则无事可做。 */
	if ((joinrel->pgs_mask & PGS_CONSIDER_PARTITIONWISE) == 0)
	{
		Assert(!IS_PARTITIONED_REL(joinrel));
		return;
	}

	/*
	 * 只有满足以下条件时，我们才能将此连接视为进一步的逐分区连接的输入：
	 * (a) 输入关系已分区且 consider_partitionwise_join=true，
	 * (b) 分区方案匹配，且
	 * (c) 我们能够识别分区键之间的等值连接。
	 * 注意，如果 have_partkey_equi_join 有可能根据我们首先尝试的连接顺序
	 * 对同一 joinrel 返回不同的答案，该逻辑就会出错。不过这不应发生，因为
	 * 查询规划器以特定方式推导隐含等式并重排连接。详情请参阅
	 * optimizer/README。
	 */
	if (outer_rel->part_scheme == NULL || inner_rel->part_scheme == NULL ||
		!outer_rel->consider_partitionwise_join ||
		!inner_rel->consider_partitionwise_join ||
		outer_rel->part_scheme != inner_rel->part_scheme ||
		!have_partkey_equi_join(root, joinrel, outer_rel, inner_rel,
								sjinfo->jointype, restrictlist))
	{
		Assert(!IS_PARTITIONED_REL(joinrel));
		return;
	}

	part_scheme = outer_rel->part_scheme;

	/*
	 * 每个 joinrel 只会调用此函数一次，因此它此时尚不应填充任何分区字段。
	 */
	Assert(!joinrel->part_scheme && !joinrel->partexprs &&
		   !joinrel->nullable_partexprs && !joinrel->part_rels &&
		   !joinrel->boundinfo);

	/*
	 * 如果连接关系已分区，则它使用与参与连接的关系相同的分区方案。
	 *
	 * 注意：我们在 try_partitionwise_join() 中计算连接关系的分区边界、
	 * 分区数量和子连接关系。
	 */
	joinrel->part_scheme = part_scheme;
	set_joinrel_partition_key_exprs(joinrel, outer_rel, inner_rel,
									sjinfo->jointype);

	/*
	 * 设置 consider_partitionwise_join 标志。
	 */
	Assert(outer_rel->consider_partitionwise_join);
	Assert(inner_rel->consider_partitionwise_join);
	joinrel->consider_partitionwise_join = true;
}

/*
 * have_partkey_equi_join
 *
 * 如果所有分区键都存在涉及待连接关系匹配分区键对的等值连接条件，
 * 则返回 true。
 */
static bool
have_partkey_equi_join(PlannerInfo *root, RelOptInfo *joinrel,
					   RelOptInfo *rel1, RelOptInfo *rel2,
					   JoinType jointype, List *restrictlist)
{
	PartitionScheme part_scheme = rel1->part_scheme;
	bool		pk_known_equal[PARTITION_MAX_KEYS];
	int			num_equal_pks;
	ListCell   *lc;

	/*
	 * 仅当被连接关系具有相同的分区方案时，才可调用此函数。
	 */
	Assert(rel1->part_scheme == rel2->part_scheme);
	Assert(part_scheme);

	/* 我们使用一个布尔数组来跟踪哪些分区键列已知相等 */
	memset(pk_known_equal, 0, sizeof(pk_known_equal));
	/* ... 以及已知相等的数量计数 */
	num_equal_pks = 0;

	/* 首先，遍历该连接的约束子句 */
	foreach(lc, restrictlist)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, lc);
		OpExpr	   *opexpr;
		Expr	   *expr1;
		Expr	   *expr2;
		bool		strict_op;
		int			ipk1;
		int			ipk2;

		/* 如果正在处理外连接，则仅使用其自身的连接子句。 */
		if (IS_OUTER_JOIN(jointype) &&
			RINFO_IS_PUSHED_DOWN(rinfo, joinrel->relids))
			continue;

		/* 跳过不能用于连接的子句。 */
		if (!rinfo->can_join)
			continue;

		/* 跳过不是相等条件的子句。 */
		if (!rinfo->mergeopfamilies && !OidIsValid(rinfo->hashjoinoperator))
			continue;

		/* 假定它是 OpExpr 应当没问题。 */
		opexpr = castNode(OpExpr, rinfo->clause);

		/* 将操作数与关系进行匹配。 */
		if (bms_is_subset(rinfo->left_relids, rel1->relids) &&
			bms_is_subset(rinfo->right_relids, rel2->relids))
		{
			expr1 = linitial(opexpr->args);
			expr2 = lsecond(opexpr->args);
		}
		else if (bms_is_subset(rinfo->left_relids, rel2->relids) &&
				 bms_is_subset(rinfo->right_relids, rel1->relids))
		{
			expr1 = lsecond(opexpr->args);
			expr2 = linitial(opexpr->args);
		}
		else
			continue;

		/*
		 * 现在我们需要知道连接操作符是否严格（strict）；参见 pathnodes.h 中
		 * 的注释。
		 */
		strict_op = op_strict(opexpr->opno);

		/*
		 * 出现在关系分区键中的 Var 不会有任何 varnullingrels，但如果位于可能
		 * 置空对应关系的外连接上方，expr1 和 expr2 中的 Var 则会有。只要连接
		 * 操作符是严格的，无论如何都可以匹配。
		 */
		if (strict_op)
		{
			if (bms_overlap(rel1->relids, root->outer_join_rels))
				expr1 = (Expr *) remove_nulling_relids((Node *) expr1,
													   root->outer_join_rels,
													   NULL);
			if (bms_overlap(rel2->relids, root->outer_join_rels))
				expr2 = (Expr *) remove_nulling_relids((Node *) expr2,
													   root->outer_join_rels,
													   NULL);
		}

		/*
		 * 只有引用分区键的子句才对逐分区连接有用。
		 */
		ipk1 = match_expr_to_partition_keys(expr1, rel1, strict_op);
		if (ipk1 < 0)
			continue;
		ipk2 = match_expr_to_partition_keys(expr2, rel2, strict_op);
		if (ipk2 < 0)
			continue;

		/*
		 * 如果该子句引用了不同序号位置的键，则不能用于逐分区连接。
		 */
		if (ipk1 != ipk2)
			continue;

		/* 如果我们已经证明这些键相等，则忽略该子句。 */
		if (pk_known_equal[ipk1])
			continue;

		/* 如果分区键排序规则与子句的排序规则不同，则拒绝。 */
		if (rel1->part_scheme->partcollation[ipk1] != opexpr->inputcollid)
			return false;

		/*
		 * 仅当子句使用与分区键指定的操作符族相同的操作符族时，才允许逐分区连接。
		 */
		if (part_scheme->strategy == PARTITION_STRATEGY_HASH)
		{
			if (!OidIsValid(rinfo->hashjoinoperator) ||
				!op_in_opfamily(rinfo->hashjoinoperator,
								part_scheme->partopfamily[ipk1]))
				continue;
		}
		else if (!list_member_oid(rinfo->mergeopfamilies,
								  part_scheme->partopfamily[ipk1]))
			continue;

		/* 将该分区键标记为具有等值连接子句。 */
		pk_known_equal[ipk1] = true;

		/* 一旦证明所有键相等，就可以停止检查子句。 */
		if (++num_equal_pks == part_scheme->partnatts)
			return true;
	}

	/*
	 * 同时检查是否有任何键已被 equivclass.c 判定为相等。在大多数情况下，
	 * 任何知道这一点的 EC 都已经生成了一条连接约束子句，但也可能没有这样的
	 * 子句，或者它恰巧约束的是 EC 中除我们正在查找的成员以外的其他成员。
	 */
	for (int ipk = 0; ipk < part_scheme->partnatts; ipk++)
	{
		Oid			btree_opfamily;

		/* 如果我们已经证明这些键相等，则忽略。 */
		if (pk_known_equal[ipk])
			continue;

		/*
		 * 我们需要一个 btree 操作符族来向 equivclass.c 查询。如果 partopfamily
		 * 是哈希操作符族，则查找其相等操作符，并选择包含该操作符的某个 btree
		 * 操作符族。（任何这样的操作符族都足够好了，因为 equivclass.c 会视需要
		 * 跟踪多个操作符族。）
		 */
		if (part_scheme->strategy == PARTITION_STRATEGY_HASH)
		{
			Oid			eq_op;
			List	   *eq_opfamilies;

			eq_op = get_opfamily_member(part_scheme->partopfamily[ipk],
										part_scheme->partopcintype[ipk],
										part_scheme->partopcintype[ipk],
										HTEqualStrategyNumber);
			if (!OidIsValid(eq_op))
				break;			/* 我们不会成功 */
			eq_opfamilies = get_mergejoin_opfamilies(eq_op);
			if (eq_opfamilies == NIL)
				break;			/* 我们不会成功 */
			btree_opfamily = linitial_oid(eq_opfamilies);
		}
		else
			btree_opfamily = part_scheme->partopfamily[ipk];

		/*
		 * 我们在此处仅考虑非空分区键；可空分区键不会被视为与非空分区键属于
		 * 同一等价类。
		 */
		foreach(lc, rel1->partexprs[ipk])
		{
			Node	   *expr1 = (Node *) lfirst(lc);
			ListCell   *lc2;
			Oid			partcoll1 = rel1->part_scheme->partcollation[ipk];
			Oid			exprcoll1 = exprCollation(expr1);

			foreach(lc2, rel2->partexprs[ipk])
			{
				Node	   *expr2 = (Node *) lfirst(lc2);

				if (exprs_known_equal(root, expr1, expr2, btree_opfamily))
				{
					/*
					 * 确保表达式的排序规则与分区键的排序规则匹配。只检查一组排序规则
					 * （partcoll1 和 exprcoll1）就足够了，因为 partcoll1 与 partcoll2、
					 * 以及 exprcoll1 与 exprcoll2 应当相同。这之所以成立，是因为 rel1 和
					 * rel2 使用相同的 PartitionScheme，且 expr1 和 expr2 相等。
					 */
					if (partcoll1 == exprcoll1)
					{
						Oid			partcoll2 PG_USED_FOR_ASSERTS_ONLY =
							rel2->part_scheme->partcollation[ipk];
						Oid			exprcoll2 PG_USED_FOR_ASSERTS_ONLY =
							exprCollation(expr2);

						Assert(partcoll2 == exprcoll2);
						pk_known_equal[ipk] = true;
						break;
					}
				}
			}
			if (pk_known_equal[ipk])
				break;
		}

		if (pk_known_equal[ipk])
		{
			/* 一旦证明所有键相等，就可以停止检查键。 */
			if (++num_equal_pks == part_scheme->partnatts)
				return true;
		}
		else
			break;				/* 没有成功可能，放弃 */
	}

	return false;
}

/*
 * match_expr_to_partition_keys
 *
 * 尝试将表达式与 "rel" 的可空或非空分区键之一进行匹配。返回匹配键的
 * 序号位置；如果该表达式无法与任何键匹配，则返回 -1。
 *
 * 如果将使用严格操作符把该表达式与分区键进行比较，则 strict_op 必须为
 * true。这使我们能够同时考虑可空和非空分区键。
 */
static int
match_expr_to_partition_keys(Expr *expr, RelOptInfo *rel, bool strict_op)
{
	int			cnt;

	/* 此函数应仅对分区关系调用。 */
	Assert(rel->part_scheme);
	Assert(rel->partexprs);
	Assert(rel->nullable_partexprs);

	/* 移除所有 relabel 修饰。 */
	while (IsA(expr, RelabelType))
		expr = (Expr *) (castNode(RelabelType, expr))->arg;

	for (cnt = 0; cnt < rel->part_scheme->partnatts; cnt++)
	{
		ListCell   *lc;

		/* 我们始终可以与非空分区键进行匹配。 */
		foreach(lc, rel->partexprs[cnt])
		{
			if (equal(lfirst(lc), expr))
				return cnt;
		}

		if (!strict_op)
			continue;

		/*
		 * 如果是严格连接操作符，则一侧的 NULL 分区键不会与另一侧的任何分区键
		 * 连接，特别是这样的行不会连接到另一侧不同分区的行。因此，也可以搜索
		 * 可空分区键。
		 */
		foreach(lc, rel->nullable_partexprs[cnt])
		{
			if (equal(lfirst(lc), expr))
				return cnt;
		}
	}

	return -1;
}

/*
 * set_joinrel_partition_key_exprs
 * 		为分区 joinrel 初始化分区键表达式。
 */
static void
set_joinrel_partition_key_exprs(RelOptInfo *joinrel,
								RelOptInfo *outer_rel, RelOptInfo *inner_rel,
								JoinType jointype)
{
	PartitionScheme part_scheme = joinrel->part_scheme;
	int			partnatts = part_scheme->partnatts;

	joinrel->partexprs = palloc0_array(List *, partnatts);
	joinrel->nullable_partexprs = palloc0_array(List *, partnatts);

	/*
	 * joinrel 的分区表达式与输入关系的相同，但我们必须正确地将它们分类为
	 * 在 joinrel 输出中可空或不可空。（此外，如果是 FULL JOIN，我们还会
	 * 添加一些额外的分区表达式。）
	 */
	for (int cnt = 0; cnt < partnatts; cnt++)
	{
		/* 将这些标记为 const，以强制我们正确地复制它们 */
		const List *outer_expr = outer_rel->partexprs[cnt];
		const List *outer_null_expr = outer_rel->nullable_partexprs[cnt];
		const List *inner_expr = inner_rel->partexprs[cnt];
		const List *inner_null_expr = inner_rel->nullable_partexprs[cnt];
		List	   *partexpr = NIL;
		List	   *nullable_partexpr = NIL;
		ListCell   *lc;

		switch (jointype)
		{
				/*
				 * 由 INNER 连接产生的连接关系可以被视为按内侧或外侧关系的任一键分区。
				 * 例如，A INNER JOIN B ON A.a = B.b 可以被视为按 A.a 或 B.b 分区。
				 * 因此我们将两个键都添加到 joinrel 的 partexpr 列表中。然而，原本已
				 * 可空的任何键仍然必须视为可空。
				 */
			case JOIN_INNER:
				partexpr = list_concat_copy(outer_expr, inner_expr);
				nullable_partexpr = list_concat_copy(outer_null_expr,
													 inner_null_expr);
				break;

				/*
				 * 由 SEMI 或 ANTI 连接产生的连接关系可以被视为按外侧关系的键分区。
				 * 内侧关系的键不再值得关注；由于它们在连接输出中不可见，没有任何东西
				 * 能与它们连接。
				 */
			case JOIN_SEMI:
			case JOIN_ANTI:
				partexpr = list_copy(outer_expr);
				nullable_partexpr = list_copy(outer_null_expr);
				break;

				/*
				 * 由 LEFT OUTER JOIN 产生的连接关系同样可以被视为按（不可空的）外侧
				 * 关系的键分区。只要涉及的是严格连接操作符，内侧（可空）关系的键也
				 * 可以作为后续连接的分区键。
				 */
			case JOIN_LEFT:
				partexpr = list_copy(outer_expr);
				nullable_partexpr = list_concat_copy(inner_expr,
													 outer_null_expr);
				nullable_partexpr = list_concat(nullable_partexpr,
												inner_null_expr);
				break;

				/*
				 * 对于 FULL OUTER JOIN，两个关系都是可空的，因此生成的连接关系可以被
				 * 视为按内侧或外侧关系的键分区，但仅限于涉及严格连接操作符的连接。
				 */
			case JOIN_FULL:
				nullable_partexpr = list_concat_copy(outer_expr,
													 inner_expr);
				nullable_partexpr = list_concat(nullable_partexpr,
												outer_null_expr);
				nullable_partexpr = list_concat(nullable_partexpr,
												inner_null_expr);

				/*
				 * 还要添加对应于每个可能的全连接输出变量（即左侧与右侧执行 coalesce）
				 * 的 CoalesceExpr，以便我们能够匹配使用这些变量的等值连接表达式。
				 * 实际上我们仅对由 JOIN USING 合并的列、并且仅对与解析分析为此类变量
				 * 构建的数据结构相对应的输入项对才需要这些。但很难分辨哪些是，因此干脆
				 * 生成所有配对。nullable_partexprs 列表中的额外项不会造成大问题。
				 * （这类项有可能与用户编写的 COALESCE 匹配，但按它们分区仍然应当是
				 * 有效的，因为它们的值要么是分区列要么是 NULL；这与任何外连接的逐分区
				 * 嵌套的论证相同。）我们假设构建 coalesce 表达式时不需要类型转换，因为
				 * 不同类型的列不会被归类为同一个 PartitionScheme。注意，我们有意省略了
				 * 通常出现在这些 CoalesceExpr 内部 Var 上的 varnullingrels 修饰，因为
				 * have_partkey_equi_join 会从它将要与 partexprs 比较的表达式中剥离
				 * varnullingrels。
				 */
				foreach(lc, list_concat_copy(outer_expr, outer_null_expr))
				{
					Node	   *larg = (Node *) lfirst(lc);
					ListCell   *lc2;

					foreach(lc2, list_concat_copy(inner_expr, inner_null_expr))
					{
						Node	   *rarg = (Node *) lfirst(lc2);
						CoalesceExpr *c = makeNode(CoalesceExpr);

						c->coalescetype = exprType(larg);
						c->coalescecollid = exprCollation(larg);
						c->args = list_make2(larg, rarg);
						c->location = -1;
						nullable_partexpr = lappend(nullable_partexpr, c);
					}
				}
				break;

			default:
				elog(ERROR, "unrecognized join type: %d", (int) jointype);
		}

		joinrel->partexprs[cnt] = partexpr;
		joinrel->nullable_partexprs[cnt] = nullable_partexpr;
	}
}

/*
 * build_child_join_reltarget
 * 	  根据父连接关系设置子连接关系的 reltarget。
 */
static void
build_child_join_reltarget(PlannerInfo *root,
						   RelOptInfo *parentrel,
						   RelOptInfo *childrel,
						   int nappinfos,
						   AppendRelInfo **appinfos)
{
	/* 构建目标列表 */
	childrel->reltarget->exprs = (List *)
		adjust_appendrel_attrs(root,
							   (Node *) parentrel->reltarget->exprs,
							   nappinfos, appinfos);

	/* 设置代价和宽度字段 */
	childrel->reltarget->cost.startup = parentrel->reltarget->cost.startup;
	childrel->reltarget->cost.per_tuple = parentrel->reltarget->cost.per_tuple;
	childrel->reltarget->width = parentrel->reltarget->width;
}

/*
 * create_rel_agg_info
 * 	  如果给定关系可以生成分组路径，则为其创建 RelAggInfo 结构体。
 * 	  给定关系是已经构建好 reltarget 的非分组关系。
 *
 * calculate_grouped_rows：如果为 true，则计算该关系的估算分组行数。
 * 如果为 false，则跳过该估算以避免不必要的规划开销。
 */
RelAggInfo *
create_rel_agg_info(PlannerInfo *root, RelOptInfo *rel,
					bool calculate_grouped_rows)
{
	ListCell   *lc;
	RelAggInfo *result;
	PathTarget *agg_input;
	PathTarget *target;
	List	   *group_clauses = NIL;
	List	   *group_exprs = NIL;

	/*
	 * 聚合表达式列表和分组表达式列表应当已经构建好了。
	 */
	Assert(root->agg_clause_list != NIL);
	Assert(root->group_expr_list != NIL);

	/*
	 * 如果这是一个子关系，其父关系的分组关系如果可以创建，必然已经创建。
	 * 因此如果有的话，我们只需使用父关系的 RelAggInfo，并对变量进行适当替换。
	 */
	if (IS_OTHER_REL(rel))
	{
		RelOptInfo *grouped_rel;
		RelAggInfo *agg_info;

		grouped_rel = rel->top_parent->grouped_rel;
		if (grouped_rel == NULL)
			return NULL;

		Assert(IS_GROUPED_REL(grouped_rel));

		/* 必须执行多级转换 */
		agg_info = (RelAggInfo *)
			adjust_appendrel_attrs_multilevel(root,
											  (Node *) grouped_rel->agg_info,
											  rel,
											  rel->top_parent);

		agg_info->apply_agg_at = NULL;	/* 调用方稍后会修改此值 */

		if (calculate_grouped_rows)
		{
			agg_info->grouped_rows =
				estimate_num_groups(root, agg_info->group_exprs,
									rel->rows, NULL, NULL);

			/*
			 * 当且仅当平均分组大小不小于 min_eager_agg_group_size 时，给定关系的
			 * 分组路径才被认为有用。
			 */
			agg_info->agg_useful =
				(rel->rows / agg_info->grouped_rows) >= min_eager_agg_group_size;
		}

		return agg_info;
	}

	/* 检查是否可以为该关系生成分组路径。 */
	if (!eager_aggregation_possible_for_relation(root, rel))
		return NULL;

	/*
	 * 为分组路径以及分组路径的输入路径创建目标。
	 */
	target = create_empty_pathtarget();
	agg_input = create_empty_pathtarget();

	/* ... 并初始化这些目标 */
	if (!init_grouping_targets(root, rel, target, agg_input,
							   &group_clauses, &group_exprs))
		return NULL;

	/*
	 * 如果没有可用的分组表达式，则预先聚合不适用。
	 */
	if (group_clauses == NIL)
		return NULL;

	/* 将聚合添加到分组目标 */
	foreach(lc, root->agg_clause_list)
	{
		AggClauseInfo *ac_info = lfirst_node(AggClauseInfo, lc);
		Aggref	   *aggref;

		Assert(IsA(ac_info->aggref, Aggref));

		aggref = (Aggref *) copyObject(ac_info->aggref);
		mark_partial_aggref(aggref, AGGSPLIT_INITIAL_SERIAL);

		add_column_to_pathtarget(target, (Expr *) aggref, 0);
	}

	/* 设置两个目标的估算求值代价和输出宽度 */
	set_pathtarget_cost_width(root, target);
	set_pathtarget_cost_width(root, agg_input);

	/* 构建 RelAggInfo 结果 */
	result = makeNode(RelAggInfo);
	result->target = target;
	result->agg_input = agg_input;
	result->group_clauses = group_clauses;
	result->group_exprs = group_exprs;
	result->apply_agg_at = NULL;	/* 调用方稍后会修改此值 */

	if (calculate_grouped_rows)
	{
		result->grouped_rows = estimate_num_groups(root, result->group_exprs,
												   rel->rows, NULL, NULL);

		/*
		 * 当且仅当平均分组大小不小于 min_eager_agg_group_size 时，给定关系的
		 * 分组路径才被认为有用。
		 */
		result->agg_useful =
			(rel->rows / result->grouped_rows) >= min_eager_agg_group_size;
	}

	return result;
}

/*
 * eager_aggregation_possible_for_relation
 * 	  检查是否可以为给定关系生成分组路径。
 */
static bool
eager_aggregation_possible_for_relation(PlannerInfo *root, RelOptInfo *rel)
{
	ListCell   *lc;
	int			cur_relid;

	/*
	 * 检查给定关系是否处于外连接的可空侧。在这种情况下，我们不能将部分聚合
	 * 下推到该关系，因为在执行部分聚合时，外连接生成的 NULL 扩展行还不可用，
	 * 而在非预先聚合计划中这些行对顶层聚合是可用的。这样做可能会导致行按
	 * 与预期不同的方式分组，或导致聚合函数产生错误的值。
	 */
	cur_relid = -1;
	while ((cur_relid = bms_next_member(rel->relids, cur_relid)) >= 0)
	{
		RelOptInfo *baserel = find_base_rel_ignore_join(root, cur_relid);

		if (baserel == NULL)
			continue;			/* 忽略 rel->relids 中的外连接 */

		if (!bms_is_subset(baserel->nulling_relids, rel->relids))
			return false;
	}

	/*
	 * 类似地，我们不能将部分聚合下推到位于半连接/反连接内侧（RHS）的关系。
	 * 半连接/反连接不会在连接输出中保留其内侧行，因此在内侧计算的部分聚合
	 * 无法在连接后存留，也就无法由最终聚合合并。
	 *
	 * 注意，由外连接归约而来的反连接会对其内侧进行 NULL 扩展，因此该内侧
	 * 关系已经带有 nulling_relids，由上面的外连接检查处理。这项检查补充的
	 * 是不对其内侧进行 NULL 扩展的半连接/反连接，例如由 EXISTS、IN、
	 * NOT EXISTS 或 NOT IN 子链接形成的半连接/反连接。
	 */
	foreach(lc, root->join_info_list)
	{
		SpecialJoinInfo *sjinfo = lfirst_node(SpecialJoinInfo, lc);

		if (sjinfo->jointype != JOIN_SEMI && sjinfo->jointype != JOIN_ANTI)
			continue;

		/* rel 包含该连接的内侧关系，但不包含其外侧关系 */
		if (bms_overlap(rel->relids, sjinfo->min_righthand) &&
			!bms_is_subset(sjinfo->min_lefthand, rel->relids))
			return false;
	}

	/*
	 * 目前我们不尝试支持 PlaceHolderVar。
	 */
	foreach(lc, rel->reltarget->exprs)
	{
		Expr	   *expr = lfirst(lc);

		if (IsA(expr, PlaceHolderVar))
			return false;
	}

	/* 调用方应仅传入基本关系或连接关系。 */
	Assert(rel->reloptkind == RELOPT_BASEREL ||
		   rel->reloptkind == RELOPT_JOINREL);

	/*
	 * 检查所有聚合表达式是否都能在此关系层级求值。
	 */
	foreach(lc, root->agg_clause_list)
	{
		AggClauseInfo *ac_info = lfirst_node(AggClauseInfo, lc);

		Assert(IsA(ac_info->aggref, Aggref));

		/*
		 * 如果任何聚合需要除当前关系以外的关系，则放弃。如果聚合需要当前关系
		 * 加上额外关系，对当前关系分组可能会使部分输入行对上层聚合不可用，并可能
		 * 减少它接收到的输入行数。如果聚合根本不需要当前关系，就不应将其分组，
		 * 因为我们不支持连接两个分组关系。
		 */
		if (!bms_is_subset(ac_info->agg_eval_at, rel->relids))
			return false;
	}

	return true;
}

/*
 * init_grouping_targets
 * 	  初始化分组路径的目标（target）以及为分组路径生成输入的路径的
 * 	  目标（agg_input）。
 *
 * 我们还为部分聚合构建 SortGroupClause 列表和分组表达式列表，并通过
 * *group_clause 和 *group_exprs 返回它们。
 *
 * 如果目标能够成功初始化则返回 true，否则返回 false。
 */
static bool
init_grouping_targets(PlannerInfo *root, RelOptInfo *rel,
					  PathTarget *target, PathTarget *agg_input,
					  List **group_clauses, List **group_exprs)
{
	ListCell   *lc;
	List	   *possibly_dependent = NIL;
	Index		maxSortGroupRef;

	/* 找出最大的 sortgroupref */
	maxSortGroupRef = 0;
	foreach(lc, root->processed_tlist)
	{
		Index		ref = ((TargetEntry *) lfirst(lc))->ressortgroupref;

		if (ref > maxSortGroupRef)
			maxSortGroupRef = ref;
	}

	/*
	 * 此时，该关系中所有被上层连接需要或最终目标列表所需的 Var 应当已经
	 * 存在于其 reltarget 中。因此，我们可以安全地遍历该关系的
	 * reltarget->exprs，为分组路径构建 PathTarget 和分组子句。
	 */
	foreach(lc, rel->reltarget->exprs)
	{
		Expr	   *expr = (Expr *) lfirst(lc);
		Index		sortgroupref;

		/*
		 * 鉴于 PlaceHolderVar 目前会阻止我们执行预先聚合，源目标不可能包含比
		 * Var 更复杂的表达式。
		 */
		Assert(IsA(expr, Var));

		/*
		 * 如果在原始分组表达式中找到 expr 或可从中推导出 expr，则获取其
		 * sortgroupref。
		 */
		sortgroupref = get_expression_sortgroupref(root, expr);
		if (sortgroupref > 0)
		{
			SortGroupClause *sgc;

			/* 查找匹配的 SortGroupClause */
			sgc = get_sortgroupref_clause(sortgroupref, root->processed_groupClause);
			Assert(sgc->tleSortGroupRef <= maxSortGroupRef);

			/*
			 * 如果该目标表达式要用作分组键，它应当由已下推到此关系层级的分组路径输出。
			 */
			add_column_to_pathtarget(target, expr, sortgroupref);

			/*
			 * ... 并且它也应当由输入路径输出。
			 */
			add_column_to_pathtarget(agg_input, expr, sortgroupref);

			/*
			 * 记录此 SortGroupClause 和分组表达式。注意该 SortGroupClause 可能
			 * 已经被记录过了。
			 */
			if (!list_member(*group_clauses, sgc))
			{
				*group_clauses = lappend(*group_clauses, sgc);
				*group_exprs = lappend(*group_exprs, expr);
			}
		}
		else if (is_var_needed_by_join(root, (Var *) expr, rel))
		{
			/*
			 * 该表达式为上层连接所需，但它既不在 GROUP BY 子句中，也无法通过 EC
			 * 从中推导出来（否则它上面就已经被包含在目标中了）。我们需要为此表达式
			 * 创建一个特殊的 SortGroupClause。
			 *
			 * 将这些表达式包含在分组键中很重要。这能确保来自部分聚合的一条聚合行
			 * 与连接另一侧匹配，当且仅当该部分分组中的每一行都与之匹配。这保证了
			 * 同一部分分组中的所有行共享相同的"命运"（destiny），对于维护正确性
			 * 至关重要。
			 */
			SortGroupClause *sgc;
			TypeCacheEntry *tce;
			Oid			equalimageproc;

			/*
			 * 但首先检查该表达式的相等性是否蕴含字节镜像相等性。如果不蕴含，我们就
			 * 不能将其用作分组键。参见 create_grouping_expr_infos() 中的注释。
			 */
			tce = lookup_type_cache(exprType((Node *) expr),
									TYPECACHE_BTREE_OPFAMILY);
			if (!OidIsValid(tce->btree_opf) ||
				!OidIsValid(tce->btree_opintype))
				return false;

			equalimageproc = get_opfamily_proc(tce->btree_opf,
											   tce->btree_opintype,
											   tce->btree_opintype,
											   BTEQUALIMAGE_PROC);

			/*
			 * 如果不存在 BTEQUALIMAGE_PROC，则假定预先聚合不安全。否则，我们调用
			 * 该过程进行检查。我们必须注意传入表达式的实际排序规则，而不是数据类型
			 * 的默认排序规则，以确保正确处理非确定性排序规则。
			 */
			if (!OidIsValid(equalimageproc) ||
				!DatumGetBool(OidFunctionCall1Coll(equalimageproc,
												   exprCollation((Node *) expr),
												   ObjectIdGetDatum(tce->btree_opintype))))
				return false;

			/* 创建 SortGroupClause。 */
			sgc = makeNode(SortGroupClause);

			/* 初始化 SortGroupClause。 */
			sgc->tleSortGroupRef = ++maxSortGroupRef;
			get_sort_group_operators(exprType((Node *) expr),
									 false, true, false,
									 &sgc->sortop, &sgc->eqop, NULL,
									 &sgc->hashable);

			/* 此表达式应由分组路径输出 */
			add_column_to_pathtarget(target, expr, sgc->tleSortGroupRef);

			/* ... 并且它也应当由输入路径输出。 */
			add_column_to_pathtarget(agg_input, expr, sgc->tleSortGroupRef);

			/* 记录此 SortGroupClause 和分组表达式 */
			*group_clauses = lappend(*group_clauses, sgc);
			*group_exprs = lappend(*group_exprs, expr);
		}
		else if (is_var_in_aggref_only(root, (Var *) expr))
		{
			/*
			 * 该表达式被下推到此关系的聚合函数所引用，且未出现在目标列表或
			 * havingQual 的其他地方。将其添加到 'agg_input' 而不添加到 'target'。
			 */
			add_new_column_to_pathtarget(agg_input, expr);
		}
		else
		{
			/*
			 * 该表达式可能函数依赖于目标中的其他表达式，但在所有目标表达式构建完毕
			 * 之前，我们无法验证这一点。
			 */
			possibly_dependent = lappend(possibly_dependent, expr);
		}
	}

	/*
	 * 现在我们可以验证某个表达式是否函数依赖于其他表达式。
	 */
	foreach(lc, possibly_dependent)
	{
		Var		   *tvar;
		List	   *deps = NIL;
		RangeTblEntry *rte;

		tvar = lfirst_node(Var, lc);
		rte = root->simple_rte_array[tvar->varno];

		if (check_functional_grouping(rte->relid, tvar->varno,
									  tvar->varlevelsup,
									  target->exprs, &deps))
		{
			/*
			 * 该表达式函数依赖于其他目标表达式，因此可以包含在目标中。由于它不会
			 * 用作分组键，因此不需要为它设置 sortgroupref。
			 */
			add_new_column_to_pathtarget(target, (Expr *) tvar);
			add_new_column_to_pathtarget(agg_input, (Expr *) tvar);
		}
		else
		{
			/*
			 * 我们可能会带着一个经 EquivalenceClass 处理证明为冗余的分组表达式
			 * 到达此处，例如下面查询中的 't1.a'。
			 *
			 * select max(t1.c) from t t1, t t2 where t1.a = 1 group by t1.a,
			 * t1.b;
			 *
			 * 目前在这种情况下我们直接放弃。
			 */
			return false;
		}
	}

	return true;
}

/*
 * is_var_in_aggref_only
 * 	  检查给定的 Var 是否仅出现在聚合表达式中，而未出现在目标列表或
 * 	  havingQual 的其他地方。
 */
static bool
is_var_in_aggref_only(PlannerInfo *root, Var *var)
{
	ListCell   *lc;

	/*
	 * 在聚合表达式列表中搜索该 Var。
	 */
	foreach(lc, root->agg_clause_list)
	{
		AggClauseInfo *ac_info = lfirst_node(AggClauseInfo, lc);
		List	   *vars;

		Assert(IsA(ac_info->aggref, Aggref));

		if (!bms_is_member(var->varno, ac_info->agg_eval_at))
			continue;

		vars = pull_var_clause((Node *) ac_info->aggref,
							   PVC_RECURSE_AGGREGATES |
							   PVC_RECURSE_WINDOWFUNCS |
							   PVC_RECURSE_PLACEHOLDERS);

		if (list_member(vars, var))
		{
			list_free(vars);
			break;
		}

		list_free(vars);
	}

	return (lc != NULL && !list_member(root->tlist_vars, var));
}

/*
 * is_var_needed_by_join
 * 	  检查给定的 Var 是否被当前关系上方的连接所需要。
 */
static bool
is_var_needed_by_join(PlannerInfo *root, Var *var, RelOptInfo *rel)
{
	Relids		relids;
	int			attno;
	RelOptInfo *baserel;

	/*
	 * 注意，检查该 Var 是否被上方连接需要时，我们希望排除仅在最终目标列表
	 * 中需要该 Var 的情况。因此在检查中包含 "relation 0"。
	 */
	relids = bms_copy(rel->relids);
	relids = bms_add_member(relids, 0);

	baserel = find_base_rel(root, var->varno);
	attno = var->varattno - baserel->min_attr;

	return bms_nonempty_difference(baserel->attr_needed[attno], relids);
}

/*
 * get_expression_sortgroupref
 * 	  如果在原始分组表达式中找到给定的 "expr"，或者由于等价关系而已知其
 * 	  等于任何原始分组表达式，则返回其 sortgroupref。如果未找到匹配项，
 * 	  则返回 0。
 */
static Index
get_expression_sortgroupref(PlannerInfo *root, Expr *expr)
{
	ListCell   *lc;

	Assert(IsA(expr, Var));

	foreach(lc, root->group_expr_list)
	{
		GroupingExprInfo *ge_info = lfirst_node(GroupingExprInfo, lc);
		ListCell   *lc1;

		Assert(IsA(ge_info->expr, Var));
		Assert(ge_info->sortgroupref > 0);

		if (equal(expr, ge_info->expr))
			return ge_info->sortgroupref;

		if (ge_info->ec == NULL ||
			!bms_is_member(((Var *) expr)->varno, ge_info->ec->ec_relids))
			continue;

		/*
		 * 扫描 EquivalenceClass，查找与给定表达式匹配的项。我们在此处忽略子成员。
		 */
		foreach(lc1, ge_info->ec->ec_members)
		{
			EquivalenceMember *em = (EquivalenceMember *) lfirst(lc1);

			/* 子成员不应存在于 ec_members 中 */
			Assert(!em->em_is_child);

			if (equal(expr, em->em_expr))
				return ge_info->sortgroupref;
		}
	}

	/* 未找到匹配项 */
	return 0;
}
