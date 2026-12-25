/*-------------------------------------------------------------------------
 *
 * indxpath.c
 * 	  用于确定哪些索引可用于扫描给定关系，并据此创建 Path 的例程。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/path/indxpath.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/stratnum.h"
#include "access/sysattr.h"
#include "access/transam.h"
#include "catalog/pg_am.h"
#include "catalog/pg_amop.h"
#include "catalog/pg_operator.h"
#include "catalog/pg_opfamily.h"
#include "catalog/pg_type.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "nodes/supportnodes.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/placeholder.h"
#include "optimizer/prep.h"
#include "optimizer/restrictinfo.h"
#include "utils/lsyscache.h"
#include "utils/selfuncs.h"


/* XXX 参见 PartCollMatchesExprColl */
#define IndexCollMatchesExprColl(idxcollation, exprcollation) \
	((idxcollation) == InvalidOid || (idxcollation) == (exprcollation))

/* 指明要查找普通索引扫描、位图扫描，还是两者皆可 */
typedef enum
{
	ST_INDEXSCAN,				/* 必须支持 amgettuple */
	ST_BITMAPSCAN,				/* 必须支持 amgetbitmap */
	ST_ANYSCAN,					/* 两者皆可 */
} ScanTypeControl;

/* 用于收集匹配某个索引的过滤条件子句的数据结构 */
typedef struct
{
	bool		nonempty;		/* 如果各列表不全为空，则为 true */
	/* IndexClause 节点列表数组，每个索引列对应一个列表 */
	List	   *indexclauses[INDEX_MAX_KEYS];
} IndexClauseSet;

/* choose_bitmap_and() 内部使用的每路径数据 */
typedef struct
{
	Path	   *path;			/* IndexPath、BitmapAndPath 或 BitmapOrPath */
	List	   *quals;			/* 它所使用的 WHERE 子句 */
	List	   *preds;			/* 其部分索引的谓词 */
	Bitmapset  *clauseids;		/* 以位图集合表示的 quals+preds */
	bool		unclassifiable; /* 是否包含过多的 quals+preds 而无法处理？ */
} PathClauseUsage;

/* ec_member_matches_indexcol 的回调参数 */
typedef struct
{
	IndexOptInfo *index;		/* 当前考虑的索引 */
	int			indexcol;		/* 期望匹配的索引列 */
} ec_member_matches_arg;


static void consider_index_join_clauses(PlannerInfo *root, RelOptInfo *rel,
										IndexOptInfo *index,
										IndexClauseSet *rclauseset,
										IndexClauseSet *jclauseset,
										IndexClauseSet *eclauseset,
										List **bitindexpaths);
static void consider_index_join_outer_rels(PlannerInfo *root, RelOptInfo *rel,
										   IndexOptInfo *index,
										   IndexClauseSet *rclauseset,
										   IndexClauseSet *jclauseset,
										   IndexClauseSet *eclauseset,
										   List **bitindexpaths,
										   List *indexjoinclauses,
										   int considered_clauses,
										   List **considered_relids);
static void get_join_index_paths(PlannerInfo *root, RelOptInfo *rel,
								 IndexOptInfo *index,
								 IndexClauseSet *rclauseset,
								 IndexClauseSet *jclauseset,
								 IndexClauseSet *eclauseset,
								 List **bitindexpaths,
								 Relids relids,
								 List **considered_relids);
static bool eclass_already_used(EquivalenceClass *parent_ec, Relids oldrelids,
								List *indexjoinclauses);
static void get_index_paths(PlannerInfo *root, RelOptInfo *rel,
							IndexOptInfo *index, IndexClauseSet *clauses,
							List **bitindexpaths);
static List *build_index_paths(PlannerInfo *root, RelOptInfo *rel,
							   IndexOptInfo *index, IndexClauseSet *clauses,
							   bool useful_predicate,
							   ScanTypeControl scantype,
							   bool *skip_nonnative_saop);
static List *build_paths_for_OR(PlannerInfo *root, RelOptInfo *rel,
								List *clauses, List *other_clauses);
static List *generate_bitmap_or_paths(PlannerInfo *root, RelOptInfo *rel,
									  List *clauses, List *other_clauses);
static Path *choose_bitmap_and(PlannerInfo *root, RelOptInfo *rel,
							   List *paths);
static int	path_usage_comparator(const void *a, const void *b);
static Cost bitmap_scan_cost_est(PlannerInfo *root, RelOptInfo *rel,
								 Path *ipath);
static Cost bitmap_and_cost_est(PlannerInfo *root, RelOptInfo *rel,
								List *paths);
static PathClauseUsage *classify_index_clause_usage(Path *path,
													List **clauselist);
static void find_indexpath_quals(Path *bitmapqual, List **quals, List **preds);
static int	find_list_position(Node *node, List **nodelist);
static bool check_index_only(RelOptInfo *rel, IndexOptInfo *index);
static double get_loop_count(PlannerInfo *root, Index cur_relid, Relids outer_relids);
static double adjust_rowcount_for_semijoins(PlannerInfo *root,
											Index cur_relid,
											Index outer_relid,
											double rowcount);
static double approximate_joinrel_size(PlannerInfo *root, Relids relids);
static void match_restriction_clauses_to_index(PlannerInfo *root,
											   IndexOptInfo *index,
											   IndexClauseSet *clauseset);
static void match_join_clauses_to_index(PlannerInfo *root,
										RelOptInfo *rel, IndexOptInfo *index,
										IndexClauseSet *clauseset,
										List **joinorclauses);
static void match_eclass_clauses_to_index(PlannerInfo *root,
										  IndexOptInfo *index,
										  IndexClauseSet *clauseset);
static void match_clauses_to_index(PlannerInfo *root,
								   List *clauses,
								   IndexOptInfo *index,
								   IndexClauseSet *clauseset);
static void match_clause_to_index(PlannerInfo *root,
								  RestrictInfo *rinfo,
								  IndexOptInfo *index,
								  IndexClauseSet *clauseset);
static IndexClause *match_clause_to_indexcol(PlannerInfo *root,
											 RestrictInfo *rinfo,
											 int indexcol,
											 IndexOptInfo *index);
static bool IsBooleanOpfamily(Oid opfamily);
static IndexClause *match_boolean_index_clause(PlannerInfo *root,
											   RestrictInfo *rinfo,
											   int indexcol, IndexOptInfo *index);
static IndexClause *match_opclause_to_indexcol(PlannerInfo *root,
											   RestrictInfo *rinfo,
											   int indexcol,
											   IndexOptInfo *index);
static IndexClause *match_funcclause_to_indexcol(PlannerInfo *root,
												 RestrictInfo *rinfo,
												 int indexcol,
												 IndexOptInfo *index);
static IndexClause *get_index_clause_from_support(PlannerInfo *root,
												  RestrictInfo *rinfo,
												  Oid funcid,
												  int indexarg,
												  int indexcol,
												  IndexOptInfo *index);
static IndexClause *match_saopclause_to_indexcol(PlannerInfo *root,
												 RestrictInfo *rinfo,
												 int indexcol,
												 IndexOptInfo *index);
static IndexClause *match_rowcompare_to_indexcol(PlannerInfo *root,
												 RestrictInfo *rinfo,
												 int indexcol,
												 IndexOptInfo *index);
static IndexClause *match_orclause_to_indexcol(PlannerInfo *root,
											   RestrictInfo *rinfo,
											   int indexcol,
											   IndexOptInfo *index);
static IndexClause *expand_indexqual_rowcompare(PlannerInfo *root,
												RestrictInfo *rinfo,
												int indexcol,
												IndexOptInfo *index,
												Oid expr_op,
												bool var_on_left);
static void match_pathkeys_to_index(IndexOptInfo *index, List *pathkeys,
									List **orderby_clauses_p,
									List **clause_columns_p);
static Expr *match_clause_to_ordering_op(IndexOptInfo *index,
										 int indexcol, Expr *clause, Oid pk_opfamily);
static bool ec_member_matches_indexcol(PlannerInfo *root, RelOptInfo *rel,
									   EquivalenceClass *ec, EquivalenceMember *em,
									   void *arg);


/*
 * create_index_paths()
 * 	  为给定关系生成所有有价值的索引路径。
 * 	  候选路径会添加到该关系的 pathlist 中（使用 add_path）。
 *
 * 要被纳入索引扫描的考量，索引必须匹配查询过滤条件中的一个或多个
 * 约束子句或连接子句，或者匹配查询的 ORDER BY 条件，或者具有与查询
 * 过滤条件相匹配的谓词。
 *
 * 索引扫描有两种基本类型。"普通"索引扫描在其 indexqual 中仅使用约束子句
 * （也可能完全没有），因此可应用于任何上下文。"参数化"索引扫描在其 indexqual
 * 中使用连接子句（如有可用约束子句也会一并使用）。当将此类扫描与提供其
 * indexqual 中其余变量的关系之一进行连接时，参数化扫描必须作为嵌套循环连接的
 * 内表关系出现；它不能用于外侧，也不能用于归并连接或哈希连接。在该上下文中，
 * 在 indexpath 的任何一次扫描期间，其他关系的属性值都是可用且固定的。
 *
 * 对于本例程认为对当前查询可能有价值的每种普通或参数化索引扫描，都会生成
 * 一个 IndexPath 并提交给 add_path()。
 *
 * 'rel' 是要为其生成索引路径的关系
 *
 * 注意：此前必须已对该关系运行过 check_index_predicates()。
 *
 * 注意：在关系的目标列表涉及 LATERAL 引用的情况下，rel->lateral_relids 可能
 * 非空。目前，我们会将 lateral_relids 纳入为每条路径报告的参数化信息中，但
 * 除此之外不再考虑它。任何此类关系都*必须*作为参数来源可用，这一事实也许应该
 * 影响我们对索引过滤条件的选择……不过目前看来似乎不值得为此费心。特别是，
 * 下文关于"非参数化"路径的注释，应理解为"就 indexquals 而言是非参数化的"。
 */
void
create_index_paths(PlannerInfo *root, RelOptInfo *rel)
{
	List	   *indexpaths;
	List	   *bitindexpaths;
	List	   *bitjoinpaths;
	List	   *joinorclauses;
	IndexClauseSet rclauseset;
	IndexClauseSet jclauseset;
	IndexClauseSet eclauseset;
	ListCell   *lc;

	/* 如果没有索引，直接跳过整个流程 */
	if (rel->indexlist == NIL)
		return;

	/* 先收集位图路径，最后再统一处理 */
	bitindexpaths = bitjoinpaths = joinorclauses = NIL;

	/* 依次检查每个索引 */
	foreach(lc, rel->indexlist)
	{
		IndexOptInfo *index = (IndexOptInfo *) lfirst(lc);

		/* 保护 IndexClauseSets 中大小受限的数组 */
		Assert(index->nkeycolumns <= INDEX_MAX_KEYS);

		/*
		 * 忽略与查询不匹配的部分索引。
		 * （generate_bitmap_or_paths() 或许能利用它们做些什么，
		 * 但这里无需关心。）
		 */
		if (index->indpred != NIL && !index->predOK)
			continue;

		/*
		 * 识别能够匹配该索引的约束子句。
		 */
		MemSet(&rclauseset, 0, sizeof(rclauseset));
		match_restriction_clauses_to_index(root, index, &rclauseset);

		/*
		 * 根据约束子句构建索引路径。这些将是
		 * 非参数化路径。普通路径直接交给 add_path()，
		 * 位图路径则添加到 bitindexpaths 中供下文处理。
		 */
		get_index_paths(root, rel, index, &rclauseset,
						&bitindexpaths);

		/*
		 * 识别能够匹配该索引的连接子句。目前我们将它们与约束子句
		 * 分开保存。注意，此步骤仅查找尚未归并到 EquivalenceClass 中的
		 * "松散"连接子句。此外，还会收集连接 OR 子句留待后用。
		 */
		MemSet(&jclauseset, 0, sizeof(jclauseset));
		match_join_clauses_to_index(root, rel, index,
									&jclauseset, &joinorclauses);

		/*
		 * 查找能够生成匹配该索引的连接子句的 EquivalenceClass。
		 */
		MemSet(&eclauseset, 0, sizeof(eclauseset));
		match_eclass_clauses_to_index(root, index,
									  &eclauseset);

		/*
		 * 如果找到任何普通或等价类连接子句，则使用它们构建
		 * 参数化索引路径。
		 */
		if (jclauseset.nonempty || eclauseset.nonempty)
			consider_index_join_clauses(root, rel, index,
										&rclauseset,
										&jclauseset,
										&eclauseset,
										&bitjoinpaths);
	}

	/*
	 * 为约束列表中出现的任何合适 OR 子句生成 BitmapOrPath。
	 * 将它们添加到 bitindexpaths。
	 */
	indexpaths = generate_bitmap_or_paths(root, rel,
										  rel->baserestrictinfo, NIL);
	bitindexpaths = list_concat(bitindexpaths, indexpaths);

	/*
	 * 同样地，为连接子句列表中出现的任何合适 OR 子句生成
	 * BitmapOrPath。将它们添加到 bitjoinpaths。
	 */
	indexpaths = generate_bitmap_or_paths(root, rel,
										  joinorclauses, rel->baserestrictinfo);
	bitjoinpaths = list_concat(bitjoinpaths, indexpaths);

	/*
	 * 如果找到任何可用的路径，就为最有希望的约束位图索引路径组合
	 * 生成一个 BitmapHeapPath。注意，无论存在多少个索引，这类路径
	 * 只会有一条。由于此类路径基本上只有一个衡量指标（总代价），
	 * 这样做应当足够了。
	 */
	if (bitindexpaths != NIL)
	{
		Path	   *bitmapqual;
		BitmapHeapPath *bpath;

		bitmapqual = choose_bitmap_and(root, rel, bitindexpaths);
		bpath = create_bitmap_heap_path(root, rel, bitmapqual,
										rel->lateral_relids, 1.0, 0);
		add_path(rel, (Path *) bpath);

		/* 创建部分位图堆路径 */
		if (rel->consider_parallel && rel->lateral_relids == NULL)
			create_partial_bitmap_paths(root, rel, bitmapqual);
	}

	/*
	 * 同样地，如果找到任何可用的路径，就为最有希望的连接位图索引路径组合
	 * 生成 BitmapHeapPath。我们的策略是：针对可用位图索引路径中出现的每一种
	 * 不同的参数化方案各生成一条这样的路径。这看起来可能代价很高，但通常
	 * 不同的参数化方案不会太多。（该逻辑与 consider_index_join_clauses 中的
	 * 非常相似，只是我们这里处理的是整条路径而非单个子句。）
	 */
	if (bitjoinpaths != NIL)
	{
		List	   *all_path_outers;

		/* 识别 bitjoinpaths 中出现的每一种不同的参数化方案 */
		all_path_outers = NIL;
		foreach(lc, bitjoinpaths)
		{
			Path	   *path = (Path *) lfirst(lc);
			Relids		required_outer = PATH_REQ_OUTER(path);

			all_path_outers = list_append_unique(all_path_outers,
												 required_outer);
		}

		/* 现在，对于每一种不同的参数化集合... */
		foreach(lc, all_path_outers)
		{
			Relids		max_outers = (Relids) lfirst(lc);
			List	   *this_path_set;
			Path	   *bitmapqual;
			Relids		required_outer;
			double		loop_count;
			BitmapHeapPath *bpath;
			ListCell   *lcp;

			/* 找出所有需求不超过该参数化集合的连接位图路径 */
			this_path_set = NIL;
			foreach(lcp, bitjoinpaths)
			{
				Path	   *path = (Path *) lfirst(lcp);

				if (bms_is_subset(PATH_REQ_OUTER(path), max_outers))
					this_path_set = lappend(this_path_set, path);
			}

			/*
			 * 加入约束位图路径，因为它们可以与任何
			 * 连接路径一起使用。
			 */
			this_path_set = list_concat(this_path_set, bitindexpaths);

			/* 为当前参数化方案选择最佳 AND 组合 */
			bitmapqual = choose_bitmap_and(root, rel, this_path_set);

			/* 并将该路径加入候选集合 */
			required_outer = PATH_REQ_OUTER(bitmapqual);
			loop_count = get_loop_count(root, rel->relid, required_outer);
			bpath = create_bitmap_heap_path(root, rel, bitmapqual,
											required_outer, loop_count, 0);
			add_path(rel, (Path *) bpath);
		}
	}
}

/*
 * consider_index_join_clauses
 * 	  给定某个索引的连接子句集合，决定要构建哪些参数化索引路径。
 *
 * 普通索引路径直接发送给 add_path，而潜在的位图索引路径则添加到
 * *bitindexpaths 中供后续处理。
 *
 * 'rel' 是该索引对应的堆关系
 * 'index' 是要为其生成路径的索引
 * 'rclauseset' 是可索引约束子句的集合
 * 'jclauseset' 是可索引简单连接子句的集合
 * 'eclauseset' 是来自 EquivalenceClass 的可索引子句的集合
 * '*bitindexpaths' 是用于添加位图路径的列表
 */
static void
consider_index_join_clauses(PlannerInfo *root, RelOptInfo *rel,
							IndexOptInfo *index,
							IndexClauseSet *rclauseset,
							IndexClauseSet *jclauseset,
							IndexClauseSet *eclauseset,
							List **bitindexpaths)
{
	int			considered_clauses = 0;
	List	   *considered_relids = NIL;
	int			indexcol;

	/*
	 * 这里的策略是识别每一组可能有用且能提供可索引连接子句的外表关系集合。
	 * 对于每一个这样的集合，选出这些外表关系提供的所有连接子句，加上所有
	 * 可索引的约束子句，然后为该子句集合生成普通和/或位图索引路径。这基于
	 * 如下假设：将子句作为 indexqual 应用总是优于作为过滤器（qpqual）应用；
	 * 如果将其排除在 indexquals 之外，可用子句最终就会作为过滤器应用。
	 *
	 * 这看起来开销很大，但在大多数实际情况下，需要考虑的外表关系集合数量
	 * 并不会太多。作为不满足该情况时的安全阀，我们使用一条启发式规则：将
	 * 所考虑的外表关系集合数量限制为所考虑子句数量的倍数。（不过，我们始终
	 * 会考虑单独使用每一个连接子句。）
	 *
	 * 为简化相关子句的选择，我们将每组外表关系表示为最大 clause_relids 集合——
	 * 也就是说，被索引的关系本身也包含在 relids 集合中。considered_relids
	 * 列出了我们已经尝试过的所有 relids 集合。
	 */
	for (indexcol = 0; indexcol < index->nkeycolumns; indexcol++)
	{
		/* 考虑每个适用的简单连接子句 */
		considered_clauses += list_length(jclauseset->indexclauses[indexcol]);
		consider_index_join_outer_rels(root, rel, index,
									   rclauseset, jclauseset, eclauseset,
									   bitindexpaths,
									   jclauseset->indexclauses[indexcol],
									   considered_clauses,
									   &considered_relids);
		/* 考虑每个适用的等价类连接子句 */
		considered_clauses += list_length(eclauseset->indexclauses[indexcol]);
		consider_index_join_outer_rels(root, rel, index,
									   rclauseset, jclauseset, eclauseset,
									   bitindexpaths,
									   eclauseset->indexclauses[indexcol],
									   considered_clauses,
									   &considered_relids);
	}
}

/*
 * consider_index_join_outer_rels
 * 	  根据子句列表中的子句 relids 生成参数化路径。
 *
 * 这是 consider_index_join_clauses 的核心实现；设计依据见其注释。
 *
 * 'rel'、'index'、'rclauseset'、'jclauseset'、'eclauseset' 和
 * 		'bitindexpaths' 的含义同上
 * 'indexjoinclauses' 是连接子句对应的 IndexClause 列表
 * 'considered_clauses' 是（截至目前）已考虑的子句总数
 * '*considered_relids' 是所有已考虑过的 relids 集合的列表
 */
static void
consider_index_join_outer_rels(PlannerInfo *root, RelOptInfo *rel,
							   IndexOptInfo *index,
							   IndexClauseSet *rclauseset,
							   IndexClauseSet *jclauseset,
							   IndexClauseSet *eclauseset,
							   List **bitindexpaths,
							   List *indexjoinclauses,
							   int considered_clauses,
							   List **considered_relids)
{
	ListCell   *lc;

	/* 检查给定列表中每个连接子句的 relids */
	foreach(lc, indexjoinclauses)
	{
		IndexClause *iclause = (IndexClause *) lfirst(lc);
		Relids		clause_relids = iclause->rinfo->clause_relids;
		EquivalenceClass *parent_ec = iclause->rinfo->parent_ec;
		int			num_considered_relids;

		/* 如果已经尝试过该 relids 集合，则无需重试 */
		if (list_member(*considered_relids, clause_relids))
			continue;

		/*
		 * 生成该子句的 relids 集合与每个此前已尝试集合的并集。这确保我们会将
		 * 该子句与先前子句的每个有价值子集组合尝试。然而，为避免子句众多时
		 * 规划时间呈指数级增长，将接受的 relid 集合数量限制为 10 * considered_clauses。
		 *
		 * 注意：get_join_index_paths 会向 *considered_relids 追加条目，但我们
		 * 无需在此循环内访问这些新添加的条目，因此这里不使用 foreach()。即使
		 * 访问了它们也无大碍，因为子集检查会拒绝它们；但这会浪费一些 CPU 周期。
		 */
		num_considered_relids = list_length(*considered_relids);
		for (int pos = 0; pos < num_considered_relids; pos++)
		{
			Relids		oldrelids = (Relids) list_nth(*considered_relids, pos);

			/*
			 * 如果其中任一集合是另一集合的子集，则不可能产生新集合。
			 * 这并非完整的冗余检测，但简单且开销低。get_join_index_paths
			 * 会更仔细地检查是否已经生成过相同的 relids 集合。
			 */
			if (bms_subset_compare(clause_relids, oldrelids) != BMS_DIFFERENT)
				continue;

			/*
			 * 如果此子句派生自某个等价类，子句列表中可能还包含派生自同一等价类的
			 * 其他子句。我们不应认为将此子句与其中某个子句组合能产生有价值的
			 * 不同参数化方案；因此，如果使用 oldrelids 时本已包含派生自同一等价类的
			 * 任何子句，则直接跳过。
			 */
			if (parent_ec &&
				eclass_already_used(parent_ec, oldrelids,
									indexjoinclauses))
				continue;

			/*
			 * 如果已考虑的 relid 集合数量超出我们的启发式上限，则停止考虑
			 * 子句组合。不过，我们仍会单独考虑当前子句（见此循环下方）。
			 */
			if (list_length(*considered_relids) >= 10 * considered_clauses)
				break;

			/* 好的，尝试并集集合 */
			get_join_index_paths(root, rel, index,
								 rclauseset, jclauseset, eclauseset,
								 bitindexpaths,
								 bms_union(clause_relids, oldrelids),
								 considered_relids);
		}

		/* 同时单独尝试此 relids 集合 */
		get_join_index_paths(root, rel, index,
							 rclauseset, jclauseset, eclauseset,
							 bitindexpaths,
							 clause_relids,
							 considered_relids);
	}
}

/*
 * get_join_index_paths
 * 	  使用来自指定外表关系的子句生成索引路径。
 * 	  除了生成路径外，如果 relids 尚未在 *considered_relids 中，
 * 	  还会将其加入。
 *
 * 这是 consider_index_join_clauses 的核心实现；设计依据见其注释。
 *
 * 'rel'、'index'、'rclauseset'、'jclauseset'、'eclauseset'、
 * 		'bitindexpaths'、'considered_relids' 的含义同上
 * 'relids' 是当前要考虑的 relids 集合（目标关系加上一个或多个外表关系）
 */
static void
get_join_index_paths(PlannerInfo *root, RelOptInfo *rel,
					 IndexOptInfo *index,
					 IndexClauseSet *rclauseset,
					 IndexClauseSet *jclauseset,
					 IndexClauseSet *eclauseset,
					 List **bitindexpaths,
					 Relids relids,
					 List **considered_relids)
{
	IndexClauseSet clauseset;
	int			indexcol;

	/* 如果已经考虑过该 relids 集合，不要重复劳动 */
	if (list_member(*considered_relids, relids))
		return;

	/* 识别可用于此 relids 集合的索引子句 */
	MemSet(&clauseset, 0, sizeof(clauseset));

	for (indexcol = 0; indexcol < index->nkeycolumns; indexcol++)
	{
		ListCell   *lc;

		/* 先找出适用的简单连接子句 */
		foreach(lc, jclauseset->indexclauses[indexcol])
		{
			IndexClause *iclause = (IndexClause *) lfirst(lc);

			if (bms_is_subset(iclause->rinfo->clause_relids, relids))
				clauseset.indexclauses[indexcol] =
					lappend(clauseset.indexclauses[indexcol], iclause);
		}

		/*
		 * 添加适用的等价类连接子句。为每个列生成的子句彼此冗余
		 * （参见 generate_implied_equalities_for_column），因此我们至多只需要
		 * 一个。这是"使用所有可用索引子句"这一通用规则的唯一例外。
		 */
		foreach(lc, eclauseset->indexclauses[indexcol])
		{
			IndexClause *iclause = (IndexClause *) lfirst(lc);

			if (bms_is_subset(iclause->rinfo->clause_relids, relids))
			{
				clauseset.indexclauses[indexcol] =
					lappend(clauseset.indexclauses[indexcol], iclause);
				break;
			}
		}

		/* 添加约束子句 */
		clauseset.indexclauses[indexcol] =
			list_concat(clauseset.indexclauses[indexcol],
						rclauseset->indexclauses[indexcol]);

		if (clauseset.indexclauses[indexcol] != NIL)
			clauseset.nonempty = true;
	}

	/* 应当已经找到某些子句，否则是调用方传入了不合理的 relids */
	Assert(clauseset.nonempty);

	/* 使用收集到的子句集合构建索引路径 */
	get_index_paths(root, rel, index, &clauseset, bitindexpaths);

	/*
	 * 记录我们已经考虑过该 relids 集合的路径。
	 */
	*considered_relids = lappend(*considered_relids, relids);
}

/*
 * eclass_already_used
 * 		如果任何可用于 oldrelids 的连接子句派生自指定的等价类，则返回 true。
 */
static bool
eclass_already_used(EquivalenceClass *parent_ec, Relids oldrelids,
					List *indexjoinclauses)
{
	ListCell   *lc;

	foreach(lc, indexjoinclauses)
	{
		IndexClause *iclause = (IndexClause *) lfirst(lc);
		RestrictInfo *rinfo = iclause->rinfo;

		if (rinfo->parent_ec == parent_ec &&
			bms_is_subset(rinfo->clause_relids, oldrelids))
			return true;
	}
	return false;
}


/*
 * get_index_paths
 * 	  给定一个索引及其一组索引子句，构建 IndexPath。
 *
 * 普通索引路径直接发送给 add_path，而潜在的位图索引路径则添加到
 * *bitindexpaths 中供后续处理。
 *
 * 这是 build_index_paths() 的一个相当简单的前端。其存在理由主要是为了
 * 正确处理 ScalarArrayOpExpr 过滤条件。如果索引访问方法（AM）原生支持
 * 它们，我们只需将其包含在简单索引路径中；否则，应在构建简单索引路径时
 * 排除它们，然后再单独尝试将其包含在位图路径中。
 */
static void
get_index_paths(PlannerInfo *root, RelOptInfo *rel,
				IndexOptInfo *index, IndexClauseSet *clauses,
				List **bitindexpaths)
{
	List	   *indexpaths;
	bool		skip_nonnative_saop = false;
	ListCell   *lc;

	/*
	 * 使用这些子句构建简单索引路径。仅当索引访问方法原生支持时，
	 * 才允许 ScalarArrayOpExpr 子句。
	 */
	indexpaths = build_index_paths(root, rel,
								   index, clauses,
								   index->predOK,
								   ST_ANYSCAN,
								   &skip_nonnative_saop);

	/*
	 * 将所有能够构成普通 IndexScan 计划的路径提交给 add_path。（一条
	 * 普通 IndexPath 既可以表示普通的 IndexScan，也可以表示 IndexOnlyScan，
	 * 但就此处目的而言该区别无关紧要。不过，某些索引可能仅支持位图扫描，
	 * 对于这些路径不得在此提交给 add_path。）
	 *
	 * 此外，挑出可用作位图扫描的路径。为此，必须丢弃不支持位图扫描的索引，
	 * 并且我们也只对具有一定选择率的路径感兴趣；应当丢弃仅为满足排序目的
	 * 而生成的路径。
	 */
	foreach(lc, indexpaths)
	{
		IndexPath  *ipath = (IndexPath *) lfirst(lc);

		if (index->amhasgettuple)
			add_path(rel, (Path *) ipath);

		if (index->amhasgetbitmap &&
			(ipath->path.pathkeys == NIL ||
			 ipath->indexselectivity < 1.0))
			*bitindexpaths = lappend(*bitindexpaths, ipath);
	}

	/*
	 * 如果存在索引无法原生处理的 ScalarArrayOpExpr 子句，则生成依赖
	 * 执行器管理的 ScalarArrayOpExpr 的位图扫描路径。
	 */
	if (skip_nonnative_saop)
	{
		indexpaths = build_index_paths(root, rel,
									   index, clauses,
									   false,
									   ST_BITMAPSCAN,
									   NULL);
		*bitindexpaths = list_concat(*bitindexpaths, indexpaths);
	}
}

/*
 * build_index_paths
 * 	  给定一个索引及其一组索引子句，构建零个或多个 IndexPath。
 * 	  它还会构建零个或多个部分 IndexPath。
 *
 * 我们返回一个路径列表，原因在于：(1) 此例程会检查某些导致不应生成
 * 任何 IndexPath 的情形；(2) 在某些情况下，我们希望同时考虑正向扫描和
 * 反向扫描，以获得两种排序顺序。注意，路径只是返回给调用方，并不会立即
 * 提交给 add_path()。
 *
 * 在顶层，useful_predicate 应当恰好等于该索引的 predOK 标志（即，若索引
 * 具有可由约束子句证明的谓词，则为 true）。在处理 OR 子句的某个分支时，
 * 如果谓词的证明依赖于当前 OR 列表，则 useful_predicate 应为 true。
 * 注意，如果索引具有无法证明的谓词，绝不应调用此例程。
 *
 * scantype 指明我们要创建普通索引扫描、位图索引扫描，还是两者都要。
 * 当其值为 ST_BITMAPSCAN 时，我们在决定一条 Path 是否值得生成时不会
 * 考虑索引顺序。
 *
 * 如果 skip_nonnative_saop 非 NULL，我们会忽略索引访问方法不直接支持的
 * ScalarArrayOpExpr 子句；如果找到任何此类子句，会将 *skip_nonnative_saop
 * 设为 true（调用方必须将该变量初始化为 false）。如果它为 NULL，则不忽略
 * ScalarArrayOpExpr 子句。
 *
 * 'rel' 是该索引对应的堆关系
 * 'index' 是要为其生成路径的索引
 * 'clauses' 是可索引子句（IndexClause 节点）的集合
 * 'useful_predicate' 指明索引是否具有有用的谓词
 * 'scantype' 指明我们需要普通扫描还是位图扫描支持
 * 'skip_nonnative_saop' 指明当索引 AM 不支持时是否接受 SAOP
 */
static List *
build_index_paths(PlannerInfo *root, RelOptInfo *rel,
				  IndexOptInfo *index, IndexClauseSet *clauses,
				  bool useful_predicate,
				  ScanTypeControl scantype,
				  bool *skip_nonnative_saop)
{
	List	   *result = NIL;
	IndexPath  *ipath;
	List	   *index_clauses;
	Relids		outer_relids;
	double		loop_count;
	List	   *orderbyclauses;
	List	   *orderbyclausecols;
	List	   *index_pathkeys;
	List	   *useful_pathkeys;
	bool		pathkeys_possibly_useful;
	bool		index_is_ordered;
	bool		index_only_scan;
	int			indexcol;

	Assert(skip_nonnative_saop != NULL || scantype == ST_BITMAPSCAN);

	/*
	 * 检查索引是否支持所需的扫描类型
	 */
	switch (scantype)
	{
		case ST_INDEXSCAN:
			if (!index->amhasgettuple)
				return NIL;
			break;
		case ST_BITMAPSCAN:
			if (!index->amhasgetbitmap)
				return NIL;
			break;
		case ST_ANYSCAN:
			/* 两者之一或全部皆可 */
			break;
	}

	/*
	 * 1. 将按列划分的 IndexClause 列表合并为一个总列表。
	 *
	 * 在结果列表中，子句按索引键排序，使列号构成非递减序列。
	 * （B-树及其他地方可能依赖这一顺序。）如果索引访问方法允许，
	 * 该列表可以为空。
	 *
	 * 我们同时构建一个 Relids 集合，指明所选子句需要哪些外表关系。
	 * 任何 lateral_relids 也会包含在其中，除此之外不做其他处理。
	 */
	index_clauses = NIL;
	outer_relids = bms_copy(rel->lateral_relids);
	for (indexcol = 0; indexcol < index->nkeycolumns; indexcol++)
	{
		ListCell   *lc;

		foreach(lc, clauses->indexclauses[indexcol])
		{
			IndexClause *iclause = (IndexClause *) lfirst(lc);
			RestrictInfo *rinfo = iclause->rinfo;

			if (skip_nonnative_saop && !index->amsearcharray &&
				IsA(rinfo->clause, ScalarArrayOpExpr))
			{
				/*
				 * 调用方要求我们生成省略所有底层索引访问方法缺乏原生支持的
				 * ScalarArrayOpExpr 子句的 IndexPath。
				 *
				 * 我们必须省略此子句（并告知调用方）。
				 */
				*skip_nonnative_saop = true;
				continue;
			}

			/* 允许包含此子句 */
			index_clauses = lappend(index_clauses, iclause);
			outer_relids = bms_add_members(outer_relids,
										   rinfo->clause_relids);
		}

		/*
		 * 如果没有子句匹配第一个索引列，则检查 amoptionalkey 限制。
		 * 对于 amoptionalkey = false 的索引，除非至少有一个索引子句，
		 * 否则不能在其上生成扫描。（在处理第一列之后的列时，该检查不会失败；
		 * 第一列之后的列没有任何子句始终是可以的。）
		 */
		if (index_clauses == NIL && !index->amoptionalkey)
			return NIL;
	}

	/* 我们不希望索引自身的关系出现在 outer_relids 中 */
	outer_relids = bms_del_member(outer_relids, rel->relid);

	/* 出于代价估算目的计算 loop_count */
	loop_count = get_loop_count(root, rel->relid, outer_relids);

	/*
	 * 2. 计算描述索引顺序的路径键（如果有），然后查看其中有多少
	 * 对当前查询实际有用。如果我们只是尝试构建位图索引扫描，则此步骤无关紧要。
	 */
	pathkeys_possibly_useful = (scantype != ST_BITMAPSCAN &&
								has_useful_pathkeys(root, rel));
	index_is_ordered = (index->sortopfamily != NULL);
	if (index_is_ordered && pathkeys_possibly_useful)
	{
		index_pathkeys = build_index_pathkeys(root, index,
											  ForwardScanDirection);
		useful_pathkeys = truncate_useless_pathkeys(root, rel,
													index_pathkeys);
		orderbyclauses = NIL;
		orderbyclausecols = NIL;
	}
	else if (index->amcanorderbyop && pathkeys_possibly_useful)
	{
		/*
		 * 检查是否能为 query_pathkeys 或至少其某个前缀生成排序操作符。
		 * 仅匹配 query_pathkeys 的前缀也允许在索引的部分有序结果上考虑
		 * 增量排序。
		 */
		match_pathkeys_to_index(index, root->query_pathkeys,
								&orderbyclauses,
								&orderbyclausecols);
		if (list_length(root->query_pathkeys) == list_length(orderbyclauses))
			useful_pathkeys = root->query_pathkeys;
		else
			useful_pathkeys = list_copy_head(root->query_pathkeys,
											 list_length(orderbyclauses));
	}
	else
	{
		useful_pathkeys = NIL;
		orderbyclauses = NIL;
		orderbyclausecols = NIL;
	}

	/*
	 * 3. 检查是否可行使用仅索引扫描。如果我们不是在构建普通索引扫描，
	 * 则无需关心，因为位图扫描本来就不支持从索引直接获取数据。
	 */
	index_only_scan = (scantype != ST_BITMAPSCAN &&
					   check_index_only(rel, index));

	/*
	 * 4. 若满足以下任一条件，则生成索引扫描路径：当前子句中存在相关约束子句，
	 * 或索引顺序对后续归并或最终输出排序可能有用，或索引具有有用的谓词，
	 * 或可以使用仅索引扫描。
	 */
	if (index_clauses != NIL || useful_pathkeys != NIL || useful_predicate ||
		index_only_scan)
	{
		ipath = create_index_path(root, index,
								  index_clauses,
								  orderbyclauses,
								  orderbyclausecols,
								  useful_pathkeys,
								  ForwardScanDirection,
								  index_only_scan,
								  outer_relids,
								  loop_count,
								  false);
		result = lappend(result, ipath);

		/*
		 * 如果合适，考虑并行索引扫描。我们不允许为位图索引扫描使用并行索引扫描。
		 */
		if (index->amcanparallel &&
			rel->consider_parallel && outer_relids == NULL &&
			scantype != ST_BITMAPSCAN)
		{
			ipath = create_index_path(root, index,
									  index_clauses,
									  orderbyclauses,
									  orderbyclausecols,
									  useful_pathkeys,
									  ForwardScanDirection,
									  index_only_scan,
									  outer_relids,
									  loop_count,
									  true);

			/*
			 * 如果对路径估算代价后发现不值得使用并行工作进程，就直接释放它。
			 */
			if (ipath->path.parallel_workers > 0)
				add_partial_path(rel, (Path *) ipath);
			else
				pfree(ipath);
		}
	}

	/*
	 * 5. 如果索引是有序的，反向扫描可能也会有价值。
	 */
	if (index_is_ordered && pathkeys_possibly_useful)
	{
		index_pathkeys = build_index_pathkeys(root, index,
											  BackwardScanDirection);
		useful_pathkeys = truncate_useless_pathkeys(root, rel,
													index_pathkeys);
		if (useful_pathkeys != NIL)
		{
			ipath = create_index_path(root, index,
									  index_clauses,
									  NIL,
									  NIL,
									  useful_pathkeys,
									  BackwardScanDirection,
									  index_only_scan,
									  outer_relids,
									  loop_count,
									  false);
			result = lappend(result, ipath);

			/* 如果合适，考虑并行索引扫描 */
			if (index->amcanparallel &&
				rel->consider_parallel && outer_relids == NULL &&
				scantype != ST_BITMAPSCAN)
			{
				ipath = create_index_path(root, index,
										  index_clauses,
										  NIL,
										  NIL,
										  useful_pathkeys,
										  BackwardScanDirection,
										  index_only_scan,
										  outer_relids,
										  loop_count,
										  true);

				/*
				 * 如果对路径估算代价后发现不值得使用并行工作进程，就直接释放它。
				 */
				if (ipath->path.parallel_workers > 0)
					add_partial_path(rel, (Path *) ipath);
				else
					pfree(ipath);
			}
		}
	}

	return result;
}

/*
 * build_paths_for_OR
 * 	  给定来自某个 OR 子句的一个分支的约束子句列表，
 * 	  为该关系构建所有匹配的 IndexPath。
 *
 * 这里必须扫描关系的所有索引，因为位图 OR 树可以使用多个索引。
 *
 * 调用方实际提供了两个约束子句列表：一些"当前"子句和一些"其他"子句。
 * 这两个列表都可以自由用于匹配索引键，但索引必须至少使用一个"当前"子句
 * 才被视为可用。这样做的动机来自如下示例：
 * 		WHERE (x = 42) AND (... OR (y = 52 AND z = 77) OR ....)
 * 在考虑 OR 的 y/z 子句时，我们可以将 "x = 42" 作为可用索引条件之一；
 * 但不应将该子句匹配到仅包含 x 的索引，因为此类 Path 在上层就已经生成了。
 * 因此，对于该 OR 子句，我们可以使用 (x, y, z) 索引或 (x, y) 索引，
 * 但不能使用仅含 x 的索引。处理部分索引时，如果索引谓词匹配到某个"当前"子句，
 * 同样会使该索引变为可用。
 *
 * 'rel' 是要为其生成索引路径的关系
 * 'clauses' 是当前的子句列表（RestrictInfo 节点）
 * 'other_clauses' 是额外的上层子句列表
 */
static List *
build_paths_for_OR(PlannerInfo *root, RelOptInfo *rel,
				   List *clauses, List *other_clauses)
{
	List	   *result = NIL;
	List	   *all_clauses = NIL;	/* 直到需要时才计算 */
	ListCell   *lc;

	foreach(lc, rel->indexlist)
	{
		IndexOptInfo *index = (IndexOptInfo *) lfirst(lc);
		IndexClauseSet clauseset;
		List	   *indexpaths;
		bool		useful_predicate;

		/* 如果索引不支持位图扫描，则忽略它 */
		if (!index->amhasgetbitmap)
			continue;

		/*
		 * 忽略与查询不匹配的部分索引。如果部分索引被标记为 predOK，我们知道它是
		 * 可用的。否则，必须测试新增子句是否足以蕴含该谓词。如果是，就可以在当前
		 * 上下文中使用该索引。
		 *
		 * 当且仅当谓词是使用当前子句集合证明出来的，我们才将 useful_predicate
		 * 设为 true。这是为了防止将 predOK 索引匹配到 OR 的某个分支，那虽是合法
		 * 但毫无意义的低效计划。（直接单独扫描该 predOK 索引即可得到更好的计划，
		 * 无需使用 OR。）
		 */
		useful_predicate = false;
		if (index->indpred != NIL)
		{
			if (index->predOK)
			{
				/* 可用，但不要设置 useful_predicate */
			}
			else
			{
				/* 如果尚未构造 all_clauses，则构造它 */
				if (all_clauses == NIL)
					all_clauses = list_concat_copy(clauses, other_clauses);

				if (!predicate_implied_by(index->indpred, all_clauses, false))
					continue;	/* 完全无法使用该索引 */

				if (!predicate_implied_by(index->indpred, other_clauses, false))
					useful_predicate = true;
			}
		}

		/*
		 * 识别能够匹配该索引的约束子句。
		 */
		MemSet(&clauseset, 0, sizeof(clauseset));
		match_clauses_to_index(root, clauses, index, &clauseset);

		/*
		 * 如果到目前为止没有匹配项，且索引谓词也没有用，则不需要它。
		 */
		if (!clauseset.nonempty && !useful_predicate)
			continue;

		/*
		 * 将"其他"约束子句添加到 clauseset 中。
		 */
		match_clauses_to_index(root, other_clauses, index, &clauseset);

		/*
		 * 如果可能，构建路径。
		 */
		indexpaths = build_index_paths(root, rel,
									   index, &clauseset,
									   useful_predicate,
									   ST_BITMAPSCAN,
									   NULL);
		result = list_concat(result, indexpaths);
	}

	return result;
}

/*
 * 在 group_similar_or_args() 中用于分组相似 OR 子句参数的辅助结构体。
 * 它表示有关 OR 子句参数及其匹配索引键的信息。
 */
typedef struct
{
	int			indexnum;		/* 匹配索引的下标；若无匹配索引，则为 -1 */
	int			colnum;			/* 匹配列的下标；若无匹配索引，则为 -1 */
	Oid			opno;			/* OpClause 操作符的 OID；若不是 OpExpr，则为 InvalidOid */
	Oid			inputcollid;	/* OpClause 输入排序规则的 OID */
	int			argindex;		/* 该子句在参数列表中的下标 */
	int			groupindex;		/* 相似子句组中第一个子句的 argindex 值 */
} OrArgIndexMatch;

/*
 * OrArgIndexMatch 的比较函数，用于提供将相似 OR 子句参数排在一起的排序顺序。
 */
static int
or_arg_index_match_cmp(const void *a, const void *b)
{
	const OrArgIndexMatch *match_a = (const OrArgIndexMatch *) a;
	const OrArgIndexMatch *match_b = (const OrArgIndexMatch *) b;

	if (match_a->indexnum < match_b->indexnum)
		return -1;
	else if (match_a->indexnum > match_b->indexnum)
		return 1;

	if (match_a->colnum < match_b->colnum)
		return -1;
	else if (match_a->colnum > match_b->colnum)
		return 1;

	if (match_a->opno < match_b->opno)
		return -1;
	else if (match_a->opno > match_b->opno)
		return 1;

	if (match_a->inputcollid < match_b->inputcollid)
		return -1;
	else if (match_a->inputcollid > match_b->inputcollid)
		return 1;

	if (match_a->argindex < match_b->argindex)
		return -1;
	else if (match_a->argindex > match_b->argindex)
		return 1;

	return 0;
}

/*
 * OrArgIndexMatch 的另一个比较函数。它先按 groupindex 将各组排在一起，
 * 再按 argindex 对组内项进行排序。
 */
static int
or_arg_index_match_cmp_group(const void *a, const void *b)
{
	const OrArgIndexMatch *match_a = (const OrArgIndexMatch *) a;
	const OrArgIndexMatch *match_b = (const OrArgIndexMatch *) b;

	if (match_a->groupindex < match_b->groupindex)
		return -1;
	else if (match_a->groupindex > match_b->groupindex)
		return 1;

	if (match_a->argindex < match_b->argindex)
		return -1;
	else if (match_a->argindex > match_b->argindex)
		return 1;

	return 0;
}

/*
 * group_similar_or_args
 * 		将传入的 OR-restrictinfo 转换为子 restrictinfo 列表，
 * 		每个子 restrictinfo 包含源 rinfo 中一组相似的 OR 子句参数。
 *
 * 相似 OR 子句参数的形式为 "indexkey op constant"，并具有相同的 indexkey、
 * 操作符和排序规则。常量可以是 Const 或 Param。它可能会在稍后的
 * match_clause_to_indexcol() 中被用来将整个 OR-sub-rinfo 转换为 SAOP 子句。
 *
 * 返回处理后的 OR 子句参数列表。
 */
static List *
group_similar_or_args(PlannerInfo *root, RelOptInfo *rel, RestrictInfo *rinfo)
{
	int			n;
	int			i;
	int			group_start;
	OrArgIndexMatch *matches;
	bool		matched = false;
	ListCell   *lc;
	ListCell   *lc2;
	List	   *orargs;
	List	   *result = NIL;
	Index		relid = rel->relid;

	Assert(IsA(rinfo->orclause, BoolExpr));
	orargs = ((BoolExpr *) rinfo->orclause)->args;
	n = list_length(orargs);

	/*
	 * 为避免 N^2 行为，先沿 OR 子句参数列表做一次辅助遍历。
	 * 对于每个参数，填充 OrArgIndexMatch 结构体，供下一步排序这些参数使用。
	 */
	i = -1;
	matches = palloc_array(OrArgIndexMatch, n);
	foreach(lc, orargs)
	{
		Node	   *arg = lfirst(lc);
		RestrictInfo *argrinfo;
		OpExpr	   *clause;
		Oid			opno;
		Node	   *leftop,
				   *rightop;
		Node	   *nonConstExpr;
		int			indexnum;
		int			colnum;

		i++;
		matches[i].argindex = i;
		matches[i].groupindex = i;
		matches[i].indexnum = -1;
		matches[i].colnum = -1;
		matches[i].opno = InvalidOid;
		matches[i].inputcollid = InvalidOid;

		if (!IsA(arg, RestrictInfo))
			continue;

		argrinfo = castNode(RestrictInfo, arg);

		/* 只有操作符子句才能匹配 */
		if (!IsA(argrinfo->clause, OpExpr))
			continue;

		clause = (OpExpr *) argrinfo->clause;
		opno = clause->opno;

		/* 只有二元操作符才能匹配 */
		if (list_length(clause->args) != 2)
			continue;

		/*
		 * 忽略操作数上方的任何 RelabelType 节点。在二进制兼容操作符的情况下，
		 * 为了能够应用索引扫描需要这样做。注意：我们可以假设至多只有一个
		 * RelabelType 节点；如果有多个，eval_const_expressions() 会将其化简。
		 */
		leftop = get_leftop(clause);
		if (IsA(leftop, RelabelType))
			leftop = (Node *) ((RelabelType *) leftop)->arg;

		rightop = get_rightop(clause);
		if (IsA(rightop, RelabelType))
			rightop = (Node *) ((RelabelType *) rightop)->arg;

		/*
		 * 检查形如 (indexkey operator constant) 或 (constant operator indexkey) 的子句。
		 * 不过此时我们还不知道具体针对哪个索引。因此，先尝试区分潜在的索引键和常量，
		 * 再在所有索引中搜索匹配的索引键。
		 */
		if (bms_is_member(relid, argrinfo->right_relids) &&
			!bms_is_member(relid, argrinfo->left_relids) &&
			!contain_volatile_functions(leftop))
		{
			opno = get_commutator(opno);

			if (!OidIsValid(opno))
			{
				/* 不存在交换子操作符，无法反转操作数顺序 */
				continue;
			}
			nonConstExpr = rightop;
		}
		else if (bms_is_member(relid, argrinfo->left_relids) &&
				 !bms_is_member(relid, argrinfo->right_relids) &&
				 !contain_volatile_functions(rightop))
		{
			nonConstExpr = leftop;
		}
		else
		{
			continue;
		}

		/*
		 * 将非常量部分匹配到索引键。单个非常量部分可能会匹配多个索引键。
		 * 这没关系，我们停在第一个匹配的索引键即可。由于每个子句都会以相同方式
		 * 做出这一选择，相似子句无论如何都会被分到一起。
		 */
		indexnum = 0;
		foreach(lc2, rel->indexlist)
		{
			IndexOptInfo *index = (IndexOptInfo *) lfirst(lc2);

			/*
			 * 如果索引不支持位图扫描或 SAOP 子句，则忽略它。
			 */
			if (!index->amhasgetbitmap || !index->amsearcharray)
				continue;

			for (colnum = 0; colnum < index->nkeycolumns; colnum++)
			{
				if (match_index_to_operand(nonConstExpr, colnum, index))
				{
					matches[i].indexnum = indexnum;
					matches[i].colnum = colnum;
					matches[i].opno = opno;
					matches[i].inputcollid = clause->inputcollid;
					matched = true;
					break;
				}
			}

			/*
			 * 一旦成功将 nonConstExpr 匹配到某个索引列，就停止遍历索引。
			 */
			if (matches[i].indexnum >= 0)
				break;
			indexnum++;
		}
	}

	/*
	 * 快速路径检查：如果没有子句匹配到索引列，在此阶段就可以直接放弃
	 * 并原样返回子句列表。
	 */
	if (!matched)
	{
		pfree(matches);
		return orargs;
	}

	/*
	 * 对子句排序，使相似子句排在一起。但与此同时，我们希望尽可能少地
	 * 改变子句的顺序。为此，我们对每组相似子句重新排序，使组内第一项保持
	 * 在原位，其余项移至其后。因此，如果没有相似子句，子句顺序保持不变。
	 * 当存在一些分组时，必要的重排会发生，而其余子句仍留在各自原位。
	 * 这是通过为每个子句分配一个 'groupindex' 实现的：即该组第一项在
	 * 原始子句列表中的序号。
	 */
	qsort(matches, n, sizeof(OrArgIndexMatch), or_arg_index_match_cmp);

	/* 为排序后的子句分配 groupindex */
	for (i = 1; i < n; i++)
	{
		/*
		 * 当两个子句相似且应属于同一组时，从前一个子句复制 'groupindex'。
		 * 由于我们按正向顺序遍历子句，所有子句的 'groupindex' 都会等于
		 * 组内第一个子句的 'groupindex'。
		 */
		if (matches[i].indexnum == matches[i - 1].indexnum &&
			matches[i].colnum == matches[i - 1].colnum &&
			matches[i].opno == matches[i - 1].opno &&
			matches[i].inputcollid == matches[i - 1].inputcollid &&
			matches[i].indexnum != -1)
			matches[i].groupindex = matches[i - 1].groupindex;
	}

	/* 先按 groupindex、再按 argindex 对子句重新排序 */
	qsort(matches, n, sizeof(OrArgIndexMatch), or_arg_index_match_cmp_group);

	/*
	 * 将相似子句归入单个子 restrictinfo。副作用：生成的约束列表将按
	 * indexnum 和 colnum 排序。
	 */
	group_start = 0;
	for (i = 1; i <= n; i++)
	{
		/* 检查是否为组边界 */
		if (group_start >= 0 &&
			(i == n ||
			 matches[i].indexnum != matches[group_start].indexnum ||
			 matches[i].colnum != matches[group_start].colnum ||
			 matches[i].opno != matches[group_start].opno ||
			 matches[i].inputcollid != matches[group_start].inputcollid ||
			 matches[i].indexnum == -1))
		{
			/*
			 * 组内只有一个子句：将其"原样"添加到上层 OR 中。
			 */
			if (i - group_start == 1)
			{
				result = lappend(result,
								 list_nth(orargs,
										  matches[group_start].argindex));
			}
			else
			{
				/*
				 * 组内有两个或更多子句：创建一个嵌套 OR。
				 */
				List	   *args = NIL;
				List	   *rargs = NIL;
				RestrictInfo *subrinfo;
				int			j;

				Assert(i - group_start >= 2);

				/* 构建嵌套 OR 的参数列表 */
				for (j = group_start; j < i; j++)
				{
					Node	   *arg = list_nth(orargs, matches[j].argindex);

					rargs = lappend(rargs, arg);
					if (IsA(arg, RestrictInfo))
						args = lappend(args, ((RestrictInfo *) arg)->clause);
					else
						args = lappend(args, arg);
				}

				/* 构建嵌套 OR 并用 RestrictInfo 封装 */
				subrinfo = make_plain_restrictinfo(root,
												   make_orclause(args),
												   make_orclause(rargs),
												   rinfo->is_pushed_down,
												   rinfo->has_clone,
												   rinfo->is_clone,
												   rinfo->pseudoconstant,
												   rinfo->security_level,
												   rinfo->required_relids,
												   rinfo->incompatible_relids,
												   rinfo->outer_relids);
				result = lappend(result, subrinfo);
			}

			group_start = i;
		}
	}
	pfree(matches);
	return result;
}

/*
 * make_bitmap_paths_for_or_group
 * 		为 group_similar_or_args() 生成的一组相似 OR 子句参数生成位图路径。
 *
 * 此函数考虑两种情况：(1) 将一组子句作为整体匹配到索引；(2) 将各个子句
 * 逐个匹配。(1) 通常是最优解；如果不是，(2) 通常是较好的替代方案。
 *
 * 理想情况下，我们可以考虑将参数任意拆分为子组，但这可能导致不可接受的
 * 计算复杂度。因此我们只考虑上述两种情况。
 */
static List *
make_bitmap_paths_for_or_group(PlannerInfo *root, RelOptInfo *rel,
							   RestrictInfo *ri, List *other_clauses)
{
	List	   *jointlist = NIL;
	List	   *splitlist = NIL;
	ListCell   *lc;
	List	   *orargs;
	List	   *args = ((BoolExpr *) ri->orclause)->args;
	Cost		jointcost = 0.0,
				splitcost = 0.0;
	Path	   *bitmapqual;
	List	   *indlist;

	/*
	 * 首先，尝试将整个组匹配到单个索引。
	 */
	orargs = list_make1(ri);
	indlist = build_paths_for_OR(root, rel,
								 orargs,
								 other_clauses);
	if (indlist != NIL)
	{
		bitmapqual = choose_bitmap_and(root, rel, indlist);
		jointcost = bitmapqual->total_cost;
		jointlist = list_make1(bitmapqual);
	}

	/*
	 * 如果我们成功找到了一个将这组 OR 子句参数作为整体使用的位图扫描，
	 * 只要没有可能让逐个匹配更高效的其他子句，就可以跳过逐个匹配
	 * OR 子句参数的步骤。
	 */
	if (jointlist != NIL && other_clauses == NIL)
		return jointlist;

	/*
	 * 同时也尝试逐个匹配所包含的全部子句。
	 */
	foreach(lc, args)
	{
		orargs = list_make1(lfirst(lc));

		indlist = build_paths_for_OR(root, rel,
									 orargs,
									 other_clauses);

		if (indlist == NIL)
		{
			splitlist = NIL;
			break;
		}

		bitmapqual = choose_bitmap_and(root, rel, indlist);
		splitcost += bitmapqual->total_cost;
		splitlist = lappend(splitlist, bitmapqual);
	}

	/*
	 * 选择最佳方案。
	 */
	if (splitlist == NIL)
		return jointlist;
	else if (jointlist == NIL)
		return splitlist;
	else
		return (jointcost < splitcost) ? jointlist : splitlist;
}


/*
 * generate_bitmap_or_paths
 * 		遍历子句列表以查找 OR 子句，并为每个可以通过该方式处理的 OR 子句
 * 		生成一个 BitmapOrPath。返回生成的 BitmapOrPath 列表。
 *
 * other_clauses 是为生成 indexquals 而可假定为真的附加子句列表，但不在其中
 * 搜索 OR。（动机参见 build_paths_for_OR()。）
 */
static List *
generate_bitmap_or_paths(PlannerInfo *root, RelOptInfo *rel,
						 List *clauses, List *other_clauses)
{
	List	   *result = NIL;
	List	   *all_clauses;
	ListCell   *lc;

	/*
	 * 我们可以同时使用当前子句和其他子句作为 build_paths_for_OR 的上下文；
	 * 无需从列表中移除 OR。
	 */
	all_clauses = list_concat_copy(clauses, other_clauses);

	foreach(lc, clauses)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, lc);
		List	   *pathlist;
		Path	   *bitmapqual;
		ListCell   *j;
		List	   *groupedArgs;
		List	   *inner_other_clauses = NIL;

		/* 忽略非 OR 的 RestrictInfo */
		if (!restriction_is_or_clause(rinfo))
			continue;

		/*
		 * 我们必须能够为 OR 的每个分支至少匹配一个索引，否则无法使用它。
		 */
		pathlist = NIL;

		/*
		 * 将相似的 OR 子句参数分组到专用的 RestrictInfo 中，因为这些
		 * RestrictInfo 中的每一个都有机会作为整体匹配索引。
		 */
		groupedArgs = group_similar_or_args(root, rel, rinfo);

		if (groupedArgs != ((BoolExpr *) rinfo->orclause)->args)
		{
			/*
			 * rinfo 的某些部分可能已被分组。在这种情况下，我们有一组子 rinfo，
			 * 它们合起来与 rinfo 完全等价。因此，需要从其他子句中移除 rinfo。
			 * match_clauses_to_index 通过比较指向原始 rinfo 的指针来检测重复的
			 * iclause，而这些指针会不相同。所以，必须删除 rinfo 以避免索引子句
			 * 列表中出现事实上的重复子句。
			 */
			inner_other_clauses = list_delete(list_copy(all_clauses), rinfo);
		}

		foreach(j, groupedArgs)
		{
			Node	   *orarg = (Node *) lfirst(j);
			List	   *indlist;

			/* OR 参数应当是 AND 或子 RestrictInfo */
			if (is_andclause(orarg))
			{
				List	   *andargs = ((BoolExpr *) orarg)->args;

				indlist = build_paths_for_OR(root, rel,
											 andargs,
											 all_clauses);

				/* 递归处理，以防存在子 OR */
				indlist = list_concat(indlist,
									  generate_bitmap_or_paths(root, rel,
															   andargs,
															   all_clauses));
			}
			else if (restriction_is_or_clause(castNode(RestrictInfo, orarg)))
			{
				RestrictInfo *ri = castNode(RestrictInfo, orarg);

				/*
				 * 为这组相似的 OR 子句参数生成位图路径。
				 */
				indlist = make_bitmap_paths_for_or_group(root,
														 rel, ri,
														 inner_other_clauses);

				if (indlist == NIL)
				{
					pathlist = NIL;
					break;
				}
				else
				{
					pathlist = list_concat(pathlist, indlist);
					continue;
				}
			}
			else
			{
				RestrictInfo *ri = castNode(RestrictInfo, orarg);
				List	   *orargs;

				orargs = list_make1(ri);

				indlist = build_paths_for_OR(root, rel,
											 orargs,
											 all_clauses);
			}

			/*
			 * 如果没有任何项匹配该分支，我们就无法处理此 OR 子句。
			 */
			if (indlist == NIL)
			{
				pathlist = NIL;
				break;
			}

			/*
			 * 好的，选出最有希望的 AND 组合，并将其添加到 pathlist。
			 */
			bitmapqual = choose_bitmap_and(root, rel, indlist);
			pathlist = lappend(pathlist, bitmapqual);
		}

		if (inner_other_clauses != NIL)
			list_free(inner_other_clauses);

		/*
		 * 如果每个分支都有匹配项，则将它们转换为 BitmapOrPath 并添加到结果列表。
		 */
		if (pathlist != NIL)
		{
			bitmapqual = (Path *) create_bitmap_or_path(root, rel, pathlist);
			result = lappend(result, bitmapqual);
		}
	}

	return result;
}


/*
 * choose_bitmap_and
 * 		给定非空的位图路径列表，用 AND 将它们合并为一条路径。
 *
 * 这是一个不平凡的决策，因为我们可以合法地使用给定路径集合的任意子集。
 * 我们希望在选择率和计算位图的代价之间取得良好权衡。
 *
 * 结果要么是某一条输入路径，要么是组合多条输入路径的 BitmapAndPath。
 */
static Path *
choose_bitmap_and(PlannerInfo *root, RelOptInfo *rel, List *paths)
{
	int			npaths = list_length(paths);
	PathClauseUsage **pathinfoarray;
	PathClauseUsage *pathinfo;
	List	   *clauselist;
	List	   *bestpaths = NIL;
	Cost		bestcost = 0;
	int			i,
				j;
	ListCell   *l;

	Assert(npaths > 0);			/* 否则属于调用方错误 */
	if (npaths == 1)
		return (Path *) linitial(paths);	/* 简单情况 */

	/*
	 * 理论上，我们应当考虑给定路径的每一个非空子集。但在实践中，鉴于估算本身
	 * 比较粗糙，更不必说高层 AND 和 OR 子句可能产生的影响，这样做似乎过于
	 * 繁琐。此外，如果路径数量很大，由于工作量会按 O(2^N) 增长，这样做完全
	 * 不切实际。
	 *
	 * 作为启发式策略，我们首先检查使用完全相同的 WHERE 子句 + 索引谓词条件
	 * 集合的路径，并在每组中只保留扫描代价最低的路径，拒绝其余路径。这主要
	 * 用于剔除那些虽然包含目标列、但也包含无关列的索引。（在 DBA 过度创建
	 * 各种变体索引的情况下，这能大幅减少后续需要考虑的路径数量。）
	 *
	 * 接着我们按扫描代价从低到高对保留下来的路径排序，并对每条路径考虑仅以
	 * 该路径作为位图扫描的基础。然后，我们考虑由该路径加上后续（代价更高）
	 * 的每条路径所构成的位图 AND 扫描；如果添加某条后续路径能降低估算的总扫描
	 * 代价，就将其加入。这意味着我们考虑的路径组合数约为 O(N^2) 而非 O(2^N)，
	 * 这相当可以接受，尤其是经过预过滤步骤后 N 通常已经比较小。最终返回这些
	 * 组合中代价最低的一条。
	 *
	 * 我们只考虑不包含两个索引使用同一 WHERE 子句的 AND 组合。这有点权宜之计：
	 * 之所以需要这样做，是因为 costsize.c 和 clausesel.c 对冗余子句的处理还不够
	 * 智能。它们通常会对冗余子句重复计算，产生过小的选择率，从而使一个冗余的
	 * AND 步骤看起来像是降低了总代价。也许将来这些代码会更智能，届时我们就能
	 * 移除此限制。（不过请注意，这也防范了完全重复的输入路径——这种情形可能
	 * 发生，因为 match_join_clauses_to_index 会找到 extract_restriction_or_clauses
	 * 从中提取出 OR 约束子句的同一组 OR 连接子句。）
	 *
	 * 出于同样的原因，我们也拒绝索引谓词子句与另一子句重复的 AND 组合。在这里，
	 * 我们发现有必要更加严格：如果某个部分索引的任何谓词子句可由截至目前已使用
	 * 的 WHERE 子句和谓词子句集合蕴含，就拒绝该部分索引。这覆盖了诸如：先在
	 * 普通索引上使用条件 "x = 42"，再接着对部分索引 "WHERE x >= 40 AND x < 50"
	 * 进行无子句扫描这样的情况。该部分索引之所以被接受，仅仅是因为存在 "x = 42"，
	 * 因此允许它会导致部分重复计算选择率。（我们也可以在常规过滤条件子句上使用
	 * predicate_implied_by，以实现更智能但代价高得多的冗余检查——但在大多数情况
	 * 下，简单的相等比较似乎已足够。）
	 */

	/*
	 * 提取子句使用信息，并检测使用完全相同子句集合的任何路径；在每组中
	 * 仅保留扫描代价最低的一条。保留下来的路径放入数组以便使用 qsort 排序。
	 */
	pathinfoarray = palloc_array(PathClauseUsage *, npaths);
	clauselist = NIL;
	npaths = 0;
	foreach(l, paths)
	{
		Path	   *ipath = (Path *) lfirst(l);

		pathinfo = classify_index_clause_usage(ipath, &clauselist);

		/* 如果不可分类，则将其视为不同于所有其他路径 */
		if (pathinfo->unclassifiable)
		{
			pathinfoarray[npaths++] = pathinfo;
			continue;
		}

		for (i = 0; i < npaths; i++)
		{
			if (!pathinfoarray[i]->unclassifiable &&
				bms_equal(pathinfo->clauseids, pathinfoarray[i]->clauseids))
				break;
		}
		if (i < npaths)
		{
			/* clauseids 重复，保留代价更低的一条 */
			Cost		ncost;
			Cost		ocost;
			Selectivity nselec;
			Selectivity oselec;

			cost_bitmap_tree_node(pathinfo->path, &ncost, &nselec);
			cost_bitmap_tree_node(pathinfoarray[i]->path, &ocost, &oselec);
			if (ncost < ocost)
				pathinfoarray[i] = pathinfo;
		}
		else
		{
			/* clauseids 不重复，加入数组 */
			pathinfoarray[npaths++] = pathinfo;
		}
	}

	/* 如果只剩一条路径，处理完成 */
	if (npaths == 1)
		return pathinfoarray[0]->path;

	/* 按索引访问代价对保留下来的路径排序 */
	qsort(pathinfoarray, npaths, sizeof(PathClauseUsage *),
		  path_usage_comparator);

	/*
	 * 对于每个保留下来的索引，将其视为"AND 组首领"，查看添加后续任意索引
	 * 是否能生成总代价比之前更低的 AND 路径。然后选出代价最低的 AND 组。
	 *
	 * 注意：无子句或不可分类的路径具有空的 clauseids，因此它们既不会被此处的
	 * clauseids 过滤器拒绝，也不会导致后续路径被该过滤器拒绝。
	 */
	for (i = 0; i < npaths; i++)
	{
		Cost		costsofar;
		List	   *qualsofar;
		Bitmapset  *clauseidsofar;

		pathinfo = pathinfoarray[i];
		paths = list_make1(pathinfo->path);
		costsofar = bitmap_scan_cost_est(root, rel, pathinfo->path);
		qualsofar = list_concat_copy(pathinfo->quals, pathinfo->preds);
		clauseidsofar = bms_copy(pathinfo->clauseids);

		for (j = i + 1; j < npaths; j++)
		{
			Cost		newcost;

			pathinfo = pathinfoarray[j];
			/* 检查冗余 */
			if (bms_overlap(pathinfo->clauseids, clauseidsofar))
				continue;		/* 视为冗余 */
			if (pathinfo->preds)
			{
				bool		redundant = false;

				/* 我们分别检查每个谓词子句 */
				foreach(l, pathinfo->preds)
				{
					Node	   *np = (Node *) lfirst(l);

					if (predicate_implied_by(list_make1(np), qualsofar, false))
					{
						redundant = true;
						break;	/* 跳出内层 foreach 循环 */
					}
				}
				if (redundant)
					continue;
			}
			/* 先试探性地将新路径加入 paths，以便估算代价 */
			paths = lappend(paths, pathinfo->path);
			newcost = bitmap_and_cost_est(root, rel, paths);
			if (newcost < costsofar)
			{
				/* 在 paths 中保留新路径，更新辅助变量 */
				costsofar = newcost;
				qualsofar = list_concat(qualsofar, pathinfo->quals);
				qualsofar = list_concat(qualsofar, pathinfo->preds);
				clauseidsofar = bms_add_members(clauseidsofar,
												pathinfo->clauseids);
			}
			else
			{
				/* 拒绝新路径，将其从 paths 列表中移除 */
				paths = list_truncate(paths, list_length(paths) - 1);
			}
		}

		/* 保留代价最低的 AND 组（或单条路径） */
		if (i == 0 || costsofar < bestcost)
		{
			bestpaths = paths;
			bestcost = costsofar;
		}

		/* 做些简单清理（不过我们也不强求彻底清理） */
		list_free(qualsofar);
	}

	if (list_length(bestpaths) == 1)
		return (Path *) linitial(bestpaths);	/* 无需 AND */
	return (Path *) create_bitmap_and_path(root, rel, bestpaths);
}

/* qsort 比较函数，按索引访问代价递增顺序排序 */
static int
path_usage_comparator(const void *a, const void *b)
{
	PathClauseUsage *pa = *(PathClauseUsage *const *) a;
	PathClauseUsage *pb = *(PathClauseUsage *const *) b;
	Cost		acost;
	Cost		bcost;
	Selectivity aselec;
	Selectivity bselec;

	cost_bitmap_tree_node(pa->path, &acost, &aselec);
	cost_bitmap_tree_node(pb->path, &bcost, &bselec);

	/*
	 * 如果代价相同，则按选择率排序。
	 */
	if (acost < bcost)
		return -1;
	if (acost > bcost)
		return 1;

	if (aselec < bselec)
		return -1;
	if (aselec > bselec)
		return 1;

	return 0;
}

/*
 * 估算使用单条索引路径（可能是 BitmapAnd 或 BitmapOr 节点）实际执行
 * 位图扫描的代价。
 */
static Cost
bitmap_scan_cost_est(PlannerInfo *root, RelOptInfo *rel, Path *ipath)
{
	BitmapHeapPath bpath;

	/* 设置一个临时的虚设 BitmapHeapPath */
	bpath.path.type = T_BitmapHeapPath;
	bpath.path.pathtype = T_BitmapHeapScan;
	bpath.path.parent = rel;
	bpath.path.pathtarget = rel->reltarget;
	bpath.path.param_info = ipath->param_info;
	bpath.path.pathkeys = NIL;
	bpath.bitmapqual = ipath;

	/*
	 * 在不考虑并行的情况下检查临时路径的代价。
	 * 并行位图堆路径将在后续阶段考虑。
	 */
	bpath.path.parallel_workers = 0;

	/* 现在可以调用 cost_bitmap_heap_scan 了 */
	cost_bitmap_heap_scan(&bpath.path, root, rel,
						  bpath.path.param_info,
						  ipath,
						  get_loop_count(root, rel->relid,
										 PATH_REQ_OUTER(ipath)));

	return bpath.path.total_cost;
}

/*
 * 估算使用给定输入实际执行 BitmapAnd 扫描的代价。
 */
static Cost
bitmap_and_cost_est(PlannerInfo *root, RelOptInfo *rel, List *paths)
{
	BitmapAndPath *apath;

	/*
	 * 不如直接在这里构建一个真正的 BitmapAndPath，因为该工作稍显复杂，
	 * 仅为了省一次 palloc 而重复编写并不划算。
	 */
	apath = create_bitmap_and_path(root, rel, paths);

	return bitmap_scan_cost_est(root, rel, (Path *) apath);
}


/*
 * classify_index_clause_usage
 * 		构造一个 PathClauseUsage 结构体，用于描述给定索引扫描路径
 * 		所使用的 WHERE 子句和索引谓词子句。如果两个子句满足 equal()，
 * 		我们就认为它们相同。
 *
 * 将来某天我们也许会想把这些信息迁入 Path 数据结构本身，但目前它仅在
 * choose_bitmap_and() 内部需要。
 *
 * *clauselist 按需使用并扩展，以标识连续多次调用中遇到的所有不同子句。
 * 调用方在一组调用的第一次调用前必须将其初始化为 NIL。
 */
static PathClauseUsage *
classify_index_clause_usage(Path *path, List **clauselist)
{
	PathClauseUsage *result;
	Bitmapset  *clauseids;
	ListCell   *lc;

	result = palloc_object(PathClauseUsage);
	result->path = path;

	/* 递归查找路径所使用的 quals 和 preds */
	result->quals = NIL;
	result->preds = NIL;
	find_indexpath_quals(path, &result->quals, &result->preds);

	/*
	 * 有些机器生成的查询包含数量离谱的过滤条件子句。为避免甚至在这一初步
	 * 分类阶段就陷入 O(N^2) 行为，我们需要限制能在 *clauselist 中累积的
	 * 条目数量。将任何 quals + preds 超过 100 个的路径视为不可分类，这会使
	 * 调用代码将其视为不同于所有其他路径。
	 */
	if (list_length(result->quals) + list_length(result->preds) > 100)
	{
		result->clauseids = NULL;
		result->unclassifiable = true;
		return result;
	}

	/* 构建一个表示 quals 和 preds 的位图集合 */
	clauseids = NULL;
	foreach(lc, result->quals)
	{
		Node	   *node = (Node *) lfirst(lc);

		clauseids = bms_add_member(clauseids,
								   find_list_position(node, clauselist));
	}
	foreach(lc, result->preds)
	{
		Node	   *node = (Node *) lfirst(lc);

		clauseids = bms_add_member(clauseids,
								   find_list_position(node, clauselist));
	}
	result->clauseids = clauseids;
	result->unclassifiable = false;

	return result;
}


/*
 * find_indexpath_quals
 *
 * 给定普通或位图索引扫描的 Path 结构，提取该 Path 中使用的所有索引子句和
 * 索引谓词条件列表。这些内容会追加到 *quals 和 *preds 的初始内容之后
 * （因此调用方应将它们初始化为 NIL）。
 *
 * 注意，我们并非试图精确表达该 Path 的 AND/OR 语义，而只是找出所有用到的
 * 基础条件。
 *
 * 结果列表包含指向 Path 中所用表达式的指针，但所有列表单元都是新建的，
 * 因此可以安全地对列表进行破坏性修改（例如与其他列表连接）。
 */
static void
find_indexpath_quals(Path *bitmapqual, List **quals, List **preds)
{
	if (IsA(bitmapqual, BitmapAndPath))
	{
		BitmapAndPath *apath = (BitmapAndPath *) bitmapqual;
		ListCell   *l;

		foreach(l, apath->bitmapquals)
		{
			find_indexpath_quals((Path *) lfirst(l), quals, preds);
		}
	}
	else if (IsA(bitmapqual, BitmapOrPath))
	{
		BitmapOrPath *opath = (BitmapOrPath *) bitmapqual;
		ListCell   *l;

		foreach(l, opath->bitmapquals)
		{
			find_indexpath_quals((Path *) lfirst(l), quals, preds);
		}
	}
	else if (IsA(bitmapqual, IndexPath))
	{
		IndexPath  *ipath = (IndexPath *) bitmapqual;
		ListCell   *l;

		foreach(l, ipath->indexclauses)
		{
			IndexClause *iclause = (IndexClause *) lfirst(l);

			*quals = lappend(*quals, iclause->rinfo->clause);
		}
		*preds = list_concat(*preds, ipath->indexinfo->indpred);
	}
	else
		elog(ERROR, "unrecognized node type: %d", nodeTag(bitmapqual));
}


/*
 * find_list_position
 * 		返回给定节点在给定节点列表中的位置（从 0 开始计数）。如果它与
 * 		列表中任何现有成员都不满足 equal()，则将其添加到末尾并返回该位置。
 */
static int
find_list_position(Node *node, List **nodelist)
{
	int			i;
	ListCell   *lc;

	i = 0;
	foreach(lc, *nodelist)
	{
		Node	   *oldnode = (Node *) lfirst(lc);

		if (equal(node, oldnode))
			return i;
		i++;
	}

	*nodelist = lappend(*nodelist, node);

	return i;
}


/*
 * check_index_only
 * 		确定该索引是否可以使用仅索引扫描。
 */
static bool
check_index_only(RelOptInfo *rel, IndexOptInfo *index)
{
	bool		result;
	Bitmapset  *attrs_used = NULL;
	Bitmapset  *index_canreturn_attrs = NULL;
	ListCell   *lc;
	int			i;

	/* 如果不允许考虑仅索引扫描，直接放弃 */
	if ((rel->pgs_mask & PGS_CONSIDER_INDEXONLY) == 0)
		return false;

	/*
	 * 检查关系所需的全部属性是否都可以从该索引获取。
	 */

	/*
	 * 首先，识别连接或最终输出所需的全部属性。
	 * 注意：我们必须查看 rel 的目标列表，而不是 attr_needed 数据，因为
	 * 继承子关系不会计算 attr_needed。
	 */
	pull_varattnos((Node *) rel->reltarget->exprs, rel->relid, &attrs_used);

	/*
	 * 添加约束子句所使用的全部属性；但只考虑那些不被索引谓词所蕴含的子句，
	 * 因为被蕴含的子句无需在计划中显式检查。
	 *
	 * 注意：如果我们确定索引不是有损的，则仅在索引过滤条件中使用的属性在
	 * 运行时也不需要。不过，要准确计入这一点比较复杂，而且在大多数情况下
	 * 也无所谓，因为无论如何我们都会得出这些属性可从索引获取的结论。
	 */
	foreach(lc, index->indrestrictinfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		pull_varattnos((Node *) rinfo->clause, rel->relid, &attrs_used);
	}

	/*
	 * 构造一个位图集合，表示该索引在仅索引扫描中可以返回的列。
	 */
	for (i = 0; i < index->ncolumns; i++)
	{
		int			attno = index->indexkeys[i];

		/*
		 * 目前，我们直接忽略索引表达式。以后或许可以对它们做些处理。
		 */
		if (attno == 0)
			continue;

		if (index->canreturn[i])
			index_canreturn_attrs =
				bms_add_member(index_canreturn_attrs,
							   attno - FirstLowInvalidHeapAttributeNumber);
	}

	/* 是否已具备全部必需的属性？ */
	result = bms_is_subset(attrs_used, index_canreturn_attrs);

	bms_free(attrs_used);
	bms_free(index_canreturn_attrs);

	return result;
}

/*
 * get_loop_count
 * 		选择用于为具有给定外表 relids 集合的参数化路径估算代价的循环次数估计值。
 *
 * 由于我们在开始生成连接关系之前就生成了参数化路径，因此无法准确预测
 * 参数化路径会被迭代多少次；我们不知道哪个关系会位于嵌套循环的外侧。
 * 不过，我们仍应设法在路径代价估算中考虑多次迭代。这里体现的启发式策略
 * 是使用该路径所用连接子句中所需的最小其他基关系的行数。（我们也可以考虑
 * 最大的那个，但那似乎过于乐观。）对于只涉及一个其他关系的情况，这当然
 * 是正确答案；对于多路连接的情况，它似乎也是一个合理的零阶近似。
 *
 * 此外，我们还会检查每个连接子句的另一侧是否位于当前关系所在外侧的某个
 * 半连接的内侧。如果是，参数化路径唯一可能被使用的方式就是半连接的右侧
 * 已去重，因此我们应使用右侧的唯一行数，而不是该关系的原始行数。
 *
 * 注意：为使之生效，allpaths.c 必须在开始计算路径之前，或至少在调用
 * create_index_paths() 之前，建立全部基关系的大小估算。
 */
static double
get_loop_count(PlannerInfo *root, Index cur_relid, Relids outer_relids)
{
	double		result;
	int			outer_relid;

	/* 对于非参数化路径，直接快速返回 1.0 */
	if (outer_relids == NULL)
		return 1.0;

	result = 0.0;
	outer_relid = -1;
	while ((outer_relid = bms_next_member(outer_relids, outer_relid)) >= 0)
	{
		RelOptInfo *outer_rel;
		double		rowcount;

		/* 出于谨慎：忽略无效的 relid 下标 */
		if (outer_relid >= root->simple_rel_array_size)
			continue;
		outer_rel = root->simple_rel_array[outer_relid];
		if (outer_rel == NULL)
			continue;
		Assert(outer_rel->relid == outer_relid);	/* 对数组做合理性检查 */

		/* 其他关系可能已被证明为空，若是如此则忽略 */
		if (IS_DUMMY_REL(outer_rel))
			continue;

		/* 否则，该关系的 rows 估算此时应当已经有效 */
		Assert(outer_rel->rows > 0);

		/* 检查该关系是否位于任何半连接的内侧 */
		rowcount = adjust_rowcount_for_semijoins(root,
												 cur_relid,
												 outer_relid,
												 outer_rel->rows);

		/* 记住外表关系中最小的行数估算值 */
		if (result == 0.0 || result > rowcount)
			result = rowcount;
	}
	/* 如果未找到有效关系（不应发生），则返回 1.0 */
	return (result > 0.0) ? result : 1.0;
}

/*
 * 检查 outer_relid 是否位于 cur_relid 所在外侧的任何半连接的内侧。
 * 如果是，则用半连接右侧估算的唯一行数替换 rowcount（前提是它更小，
 * 当然也可能并非如此）。该估算比较粗糙，但这是当前阶段我们能做到的最佳结果。
 */
static double
adjust_rowcount_for_semijoins(PlannerInfo *root,
							  Index cur_relid,
							  Index outer_relid,
							  double rowcount)
{
	ListCell   *lc;

	foreach(lc, root->join_info_list)
	{
		SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) lfirst(lc);

		if (sjinfo->jointype == JOIN_SEMI &&
			bms_is_member(cur_relid, sjinfo->syn_lefthand) &&
			bms_is_member(outer_relid, sjinfo->syn_righthand))
		{
			/* 估算去重后的行数 */
			double		nraw;
			double		nunique;

			nraw = approximate_joinrel_size(root, sjinfo->syn_righthand);
			nunique = estimate_num_groups(root,
										  sjinfo->semi_rhs_exprs,
										  nraw,
										  NULL,
										  NULL);
			if (rowcount > nunique)
				rowcount = nunique;
		}
	}
	return rowcount;
}

/*
 * 对连接关系的大小做一个近似估算。
 *
 * 此时我们还没有足够信息来得出精确估算，因此只是将各基关系的大小相乘。
 * 幸运的是，对于半连接右侧只有一个关系的最常见情况，这本来就是正确答案。
 * 此外，estimate_num_groups() 对其 input_rows 参数只有很弱的依赖（基本上
 * 只将其用作上限）。因此，即使严重高估了右侧的原始大小，我们或许仍能获得
 * 相当不错的最终结果。
 */
static double
approximate_joinrel_size(PlannerInfo *root, Relids relids)
{
	double		rowcount = 1.0;
	int			relid;

	relid = -1;
	while ((relid = bms_next_member(relids, relid)) >= 0)
	{
		RelOptInfo *rel;

		/* 出于谨慎：忽略无效的 relid 下标 */
		if (relid >= root->simple_rel_array_size)
			continue;
		rel = root->simple_rel_array[relid];
		if (rel == NULL)
			continue;
		Assert(rel->relid == relid);	/* 对数组做合理性检查 */

		/* 关系可能已被证明为空，若是如此则忽略 */
		if (IS_DUMMY_REL(rel))
			continue;

		/* 否则，该关系的 rows 估算此时应当已经有效 */
		Assert(rel->rows > 0);

		/* 累积乘积 */
		rowcount *= rel->rows;
	}
	return rowcount;
}


/****************************************************************************
 * 				----  检查查询子句的例程  ----
 ****************************************************************************/

/*
 * match_restriction_clauses_to_index
 * 	  识别与该索引匹配的关系约束子句。
 * 	  匹配的子句添加到 *clauseset 中。
 */
static void
match_restriction_clauses_to_index(PlannerInfo *root,
								   IndexOptInfo *index,
								   IndexClauseSet *clauseset)
{
	/* 可以忽略被索引谓词蕴含的子句 */
	match_clauses_to_index(root, index->indrestrictinfo, index, clauseset);
}

/*
 * match_join_clauses_to_index
 * 	  识别与该索引匹配的关系连接子句。
 * 	  匹配的子句添加到 *clauseset 中。
 * 	  此外，将任何可能可用的连接 OR 子句添加到 *joinorclauses 中。
 * 	  它们也可能由 match_clause_to_index() 作为整体处理。
 */
static void
match_join_clauses_to_index(PlannerInfo *root,
							RelOptInfo *rel, IndexOptInfo *index,
							IndexClauseSet *clauseset,
							List **joinorclauses)
{
	ListCell   *lc;

	/* 扫描关系的连接子句 */
	foreach(lc, rel->joininfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		/* 检查子句是否可以移动到此关系 */
		if (!join_clause_is_movable_to(rinfo, rel))
			continue;

		/*
		 * 可能可用，因此检查它是否匹配索引或是 OR 子句。这里使用
		 * list_append_unique_ptr() 是为了避免在对不同索引处理相同子句时
		 * 可能出现重复。
		 */
		if (restriction_is_or_clause(rinfo))
			*joinorclauses = list_append_unique_ptr(*joinorclauses, rinfo);

		match_clause_to_index(root, rinfo, index, clauseset);
	}
}

/*
 * match_eclass_clauses_to_index
 * 	  识别与该索引匹配的等价类连接子句。
 * 	  匹配的子句添加到 *clauseset 中。
 */
static void
match_eclass_clauses_to_index(PlannerInfo *root, IndexOptInfo *index,
							  IndexClauseSet *clauseset)
{
	int			indexcol;

	/* 如果关系不在任何此类等价类中，则无需处理 */
	if (!index->rel->has_eclass_joins)
		return;

	for (indexcol = 0; indexcol < index->nkeycolumns; indexcol++)
	{
		ec_member_matches_arg arg;
		List	   *clauses;

		/* 生成子句，跳过任何连接到 lateral_referencers 的子句 */
		arg.index = index;
		arg.indexcol = indexcol;
		clauses = generate_implied_equalities_for_column(root,
														 index->rel,
														 ec_member_matches_indexcol,
														 &arg,
														 index->rel->lateral_referencers);

		/*
		 * 我们必须检查结果是否确实匹配索引，因为对于非 B-树索引，等价类的相等
		 * 操作符可能不在索引的操作符类中（参见 ec_member_matches_indexcol）。
		 */
		match_clauses_to_index(root, clauses, index, clauseset);
	}
}

/*
 * match_clauses_to_index
 * 	  对列表中的每个子句执行 match_clause_to_index()。
 * 	  匹配的子句添加到 *clauseset 中。
 */
static void
match_clauses_to_index(PlannerInfo *root,
					   List *clauses,
					   IndexOptInfo *index,
					   IndexClauseSet *clauseset)
{
	ListCell   *lc;

	foreach(lc, clauses)
	{
		RestrictInfo *rinfo = lfirst_node(RestrictInfo, lc);

		match_clause_to_index(root, rinfo, index, clauseset);
	}
}

/*
 * match_clause_to_index
 * 	  测试某个过滤条件子句是否可用于索引。
 *
 * 如果该子句可用，则在 *clauseset 的对应列表中添加一个 IndexClause 条目。
 * （*clauseset 在首次调用前必须初始化为零。）
 *
 * 注意：在某些情况下，我们可能会看到来自多处的相同 RestrictInfo。
 * 通过拒绝重复添加同一个子句来防范冗余输出（指针相等作为检查已足够）。
 *
 * 注意：定义不良的索引可能会有多个匹配的列。如果是这样，我们总是选择
 * 第一个匹配项；这可以避免因将同一子句重复用于不同索引列而夸大索引选择率。
 */
static void
match_clause_to_index(PlannerInfo *root,
					  RestrictInfo *rinfo,
					  IndexOptInfo *index,
					  IndexClauseSet *clauseset)
{
	int			indexcol;

	/*
	 * 绝不要将伪常量匹配到索引。（通常反正也不会发生匹配，因为伪常量子句
	 * 不可能包含 Var，但如果有人在常量上建立表达式索引怎么办？在部分索引上
	 * 这样做也不是完全没有道理。）
	 */
	if (rinfo->pseudoconstant)
		return;

	/*
	 * 如果子句因为必须等待某个安全级别更低的约束子句之后执行而无法用作
	 * indexqual，则拒绝它。
	 */
	if (!restriction_is_securely_promotable(rinfo, index->rel))
		return;

	/* 好的，检查每个索引键列是否匹配 */
	for (indexcol = 0; indexcol < index->nkeycolumns; indexcol++)
	{
		IndexClause *iclause;
		ListCell   *lc;

		/* 忽略重复项 */
		foreach(lc, clauseset->indexclauses[indexcol])
		{
			iclause = (IndexClause *) lfirst(lc);

			if (iclause->rinfo == rinfo)
				return;
		}

		/* 好的，尝试将该子句匹配到索引列 */
		iclause = match_clause_to_indexcol(root,
										   rinfo,
										   indexcol,
										   index);
		if (iclause)
		{
			/* 成功，因此记录下来 */
			clauseset->indexclauses[indexcol] =
				lappend(clauseset->indexclauses[indexcol], iclause);
			clauseset->nonempty = true;
			return;
		}
	}
}

/*
 * match_clause_to_indexcol()
 * 	  确定某个约束子句是否匹配索引的某一列，如果匹配，则构建一个
 * 	  描述细节的 IndexClause 节点。
 *
 * 	  正常情况下，要匹配索引，操作符子句：
 *
 * 	  (1)  必须形如 (indexkey op const) 或 (const op indexkey)；并且
 * 	  (2)  必须包含属于该列对应索引操作符族的操作符；并且
 * 	  (3)  如果排序规则相关，必须匹配索引的排序规则。
 *
 * 	  我们对 "const" 的定义非常宽松：只要不涉及易失函数或该索引所属关系的
 * 	  Var，任何表达式都允许。特别是，属于查询中其他关系的 Var 在这里是被
 * 	  接受的，因为该形式的子句可以用于参数化索引扫描。妥善管理约束子句和
 * 	  连接子句是上层代码的职责。
 *
 * 	  注意：我们确实需要检查子句 "const" 一侧是否包含该索引所属关系的 Var，
 * 	  因为像 (a.f1 OP (b.f2 OP a.f3)) 这样的子句无法通过 a.f1 上的参数化
 * 	  索引扫描处理，而像 (a.f1 OP (b.f2 OP c.f3)) 这样的子句可以。
 *
 * 	  目前，执行器只能处理 indexkey 在左侧的 indexqual，因此对于 indexkey
 * 	  在右侧的子句，只有在能够交换操作数使键位于左侧时才能使用。我们通过
 * 	  生成一个以正确交换后的操作符子句作为派生 indexqual 的 IndexClause
 * 	  来处理这种情况。
 *
 * 	  如果索引具有排序规则，则子句必须具有相同的排序规则。对于无排序规则的
 * 	  索引，我们假定这无关紧要；对于像 "hstore ? text" 这样的情况这是必需的，
 * 	  其中 hstore 的操作符不关心排序规则，但子句仍会因 text 参数而被标记上
 * 	  排序规则。（该逻辑体现在宏 IndexCollMatchesExprColl 中。）
 *
 * 	  也可以将 RowCompareExpr 子句匹配到索引（不过目前只有 B-树索引处理它）。
 *
 * 	  当子句形如 "indexkey op ANY (arrayconst)" 时，也可以将 ScalarArrayOpExpr
 * 	  子句匹配到索引。
 *
 * 	  如果某个 OR 子句列表可能被转换为单个 ScalarArrayOpExpr 子句，也可以
 * 	  将其匹配到索引。成功后，返回的索引子句将包含转换后的子句。
 *
 * 	  对于布尔索引，也可以将子句直接匹配到 indexkey；或者子句可能是
 * 	  (NOT indexkey)。
 *
 * 	  最后但同样重要的是，某些操作符和函数可以通过处理，从一个本身不可索引的
 * 	  子句中推导出（通常是有损的）indexqual。如果我们看到 OpExpr 或 FuncExpr
 * 	  的任意操作数匹配索引键，且该函数附带有规划器支持函数，我们就会调用该
 * 	  支持函数以查看是否能构建出这样的 indexqual。
 *
 * 'rinfo' 是待测试的子句（作为 RestrictInfo 节点）。
 * 'indexcol' 是 'index' 的列号（从 0 开始计数）。
 * 'index' 是目标索引。
 *
 * 如果该子句可用于此索引键，则返回对应的 IndexClause；否则返回 NULL。
 *
 * 注意：如果子句是 AND 子句，本例程始终返回 NULL。
 * 上层例程负责处理 OR 和 AND 子句。不过，OR 子句可以通过
 * match_orclause_to_indexcol() 作为整体匹配。
 */
static IndexClause *
match_clause_to_indexcol(PlannerInfo *root,
						 RestrictInfo *rinfo,
						 int indexcol,
						 IndexOptInfo *index)
{
	IndexClause *iclause;
	Expr	   *clause = rinfo->clause;
	Oid			opfamily;

	Assert(indexcol < index->nkeycolumns);

	/*
	 * 历史上这段代码一直处理 NULL 子句。现在大概不会再出现了，
	 * 不过我们继续保留处理也无妨。
	 */
	if (clause == NULL)
		return NULL;

	/* 先检查布尔索引的情况。 */
	opfamily = index->opfamily[indexcol];
	if (IsBooleanOpfamily(opfamily))
	{
		iclause = match_boolean_index_clause(root, rinfo, indexcol, index);
		if (iclause)
			return iclause;
	}

	/*
	 * 子句必须是操作符子句、函数子句、ScalarArrayOpExpr、RowCompareExpr，
	 * 或者可转换为 SAOP 的 OR 子句。另外，如果索引支持，我们还可以处理
	 * IS NULL/NOT NULL 子句。
	 */
	if (IsA(clause, OpExpr))
	{
		return match_opclause_to_indexcol(root, rinfo, indexcol, index);
	}
	else if (IsA(clause, FuncExpr))
	{
		return match_funcclause_to_indexcol(root, rinfo, indexcol, index);
	}
	else if (IsA(clause, ScalarArrayOpExpr))
	{
		return match_saopclause_to_indexcol(root, rinfo, indexcol, index);
	}
	else if (IsA(clause, RowCompareExpr))
	{
		return match_rowcompare_to_indexcol(root, rinfo, indexcol, index);
	}
	else if (restriction_is_or_clause(rinfo))
	{
		return match_orclause_to_indexcol(root, rinfo, indexcol, index);
	}
	else if (index->amsearchnulls && IsA(clause, NullTest))
	{
		NullTest   *nt = (NullTest *) clause;

		if (!nt->argisrow &&
			match_index_to_operand((Node *) nt->arg, indexcol, index))
		{
			iclause = makeNode(IndexClause);
			iclause->rinfo = rinfo;
			iclause->indexquals = list_make1(rinfo);
			iclause->lossy = false;
			iclause->indexcol = indexcol;
			iclause->indexcols = NIL;
			return iclause;
		}
	}

	return NULL;
}

/*
 * IsBooleanOpfamily
 * 	  检测某个操作符族是否支持布尔相等作为操作符。
 *
 * 如果操作符族 OID 位于内置对象范围内，我们可以依赖关于哪些内置操作符族
 * 支持此功能的硬编码知识。对于扩展操作符族，则别无选择，只能执行 catcache 查找。
 */
static bool
IsBooleanOpfamily(Oid opfamily)
{
	if (opfamily < FirstNormalObjectId)
		return IsBuiltinBooleanOpfamily(opfamily);
	else
		return op_in_opfamily(BooleanEqualOperator, opfamily);
}

/*
 * match_boolean_index_clause
 * 	  识别可匹配到布尔索引的约束子句。
 *
 * 这里的思路是，对于支持 BooleanEqualOperator 的布尔列索引，我们可以将
 * 对 indexkey 的直接引用转换为 "indexkey = true"，将 "NOT indexkey" 转换为
 * "indexkey = false" 等，从而能够使用索引的 "=" 操作符对该表达式进行索引。
 * 自 Postgres 8.1 起，我们必须这样做，因为常量化简会执行反向变换；没有这段
 * 代码，就完全无法使用此类索引。
 *
 * 仅当 IsBooleanOpfamily() 识别出该索引的操作符族时才应调用此函数。
 * 我们检查子句是否匹配索引键，如果匹配，则构建合适的 IndexClause。
 */
static IndexClause *
match_boolean_index_clause(PlannerInfo *root,
						   RestrictInfo *rinfo,
						   int indexcol,
						   IndexOptInfo *index)
{
	Node	   *clause = (Node *) rinfo->clause;
	Expr	   *op = NULL;

	/* 直接匹配？ */
	if (match_index_to_operand(clause, indexcol, index))
	{
		/* 转换为 indexkey = TRUE */
		op = make_opclause(BooleanEqualOperator, BOOLOID, false,
						   (Expr *) clause,
						   (Expr *) makeBoolConst(true, false),
						   InvalidOid, InvalidOid);
	}
	/* NOT 子句？ */
	else if (is_notclause(clause))
	{
		Node	   *arg = (Node *) get_notclausearg((Expr *) clause);

		if (match_index_to_operand(arg, indexcol, index))
		{
			/* 转换为 indexkey = FALSE */
			op = make_opclause(BooleanEqualOperator, BOOLOID, false,
							   (Expr *) arg,
							   (Expr *) makeBoolConst(false, false),
							   InvalidOid, InvalidOid);
		}
	}

	/*
	 * 由于我们只考虑 WHERE 顶层的子句，因此也可以将 indexkey IS TRUE 和
	 * indexkey IS FALSE 转换为索引搜索。对 NULL 的不同语义并不重要。
	 */
	else if (clause && IsA(clause, BooleanTest))
	{
		BooleanTest *btest = (BooleanTest *) clause;
		Node	   *arg = (Node *) btest->arg;

		if (btest->booltesttype == IS_TRUE &&
			match_index_to_operand(arg, indexcol, index))
		{
			/* 转换为 indexkey = TRUE */
			op = make_opclause(BooleanEqualOperator, BOOLOID, false,
							   (Expr *) arg,
							   (Expr *) makeBoolConst(true, false),
							   InvalidOid, InvalidOid);
		}
		else if (btest->booltesttype == IS_FALSE &&
				 match_index_to_operand(arg, indexcol, index))
		{
			/* 转换为 indexkey = FALSE */
			op = make_opclause(BooleanEqualOperator, BOOLOID, false,
							   (Expr *) arg,
							   (Expr *) makeBoolConst(false, false),
							   InvalidOid, InvalidOid);
		}
	}

	/*
	 * 如果成功从给定过滤条件构造出了操作符子句，就必须将其封装在 IndexClause 中。
	 * 它不是有损的。
	 */
	if (op)
	{
		IndexClause *iclause = makeNode(IndexClause);

		iclause->rinfo = rinfo;
		iclause->indexquals = list_make1(make_simple_restrictinfo(root, op));
		iclause->lossy = false;
		iclause->indexcol = indexcol;
		iclause->indexcols = NIL;
		return iclause;
	}

	return NULL;
}

/*
 * match_opclause_to_indexcol()
 * 	  处理 match_clause_to_indexcol() 的 OpExpr 情况，
 * 	  相关注释请参见该函数。
 */
static IndexClause *
match_opclause_to_indexcol(PlannerInfo *root,
						   RestrictInfo *rinfo,
						   int indexcol,
						   IndexOptInfo *index)
{
	IndexClause *iclause;
	OpExpr	   *clause = (OpExpr *) rinfo->clause;
	Node	   *leftop,
			   *rightop;
	Oid			expr_op;
	Oid			expr_coll;
	Index		index_relid;
	Oid			opfamily;
	Oid			idxcollation;

	/*
	 * 只处理二元操作符。（理论上，规划器支持函数可以处理一元操作符，
	 * 但检查它的开销似乎不太值得。）
	 */
	if (list_length(clause->args) != 2)
		return NULL;

	leftop = (Node *) linitial(clause->args);
	rightop = (Node *) lsecond(clause->args);
	expr_op = clause->opno;
	expr_coll = clause->inputcollid;

	index_relid = index->rel->relid;
	opfamily = index->opfamily[indexcol];
	idxcollation = index->indexcollations[indexcol];

	/*
	 * 检查形如 (indexkey operator constant) 或 (constant operator indexkey) 的子句。
	 * 关于常量性的说明，参见 match_clause_to_indexcol 的注释。
	 *
	 * 注意，我们不会就非此形式的子句询问支持函数。同样，原则上也许可以做点什么，
	 * 但似乎不值得花费 CPU 周期去检查。
	 */
	if (match_index_to_operand(leftop, indexcol, index) &&
		!bms_is_member(index_relid, rinfo->right_relids) &&
		!contain_volatile_functions(rightop))
	{
		if (IndexCollMatchesExprColl(idxcollation, expr_coll) &&
			op_in_opfamily(expr_op, opfamily))
		{
			iclause = makeNode(IndexClause);
			iclause->rinfo = rinfo;
			iclause->indexquals = list_make1(rinfo);
			iclause->lossy = false;
			iclause->indexcol = indexcol;
			iclause->indexcols = NIL;
			return iclause;
		}

		/*
		 * 如果未找到该索引操作符族的成员，则尝试该操作符底层函数的支持函数。
		 */
		set_opfuncid(clause);	/* 确保我们已拥有 opfuncid */
		return get_index_clause_from_support(root,
											 rinfo,
											 clause->opfuncid,
											 0, /* indexarg 在左侧 */
											 indexcol,
											 index);
	}

	if (match_index_to_operand(rightop, indexcol, index) &&
		!bms_is_member(index_relid, rinfo->left_relids) &&
		!contain_volatile_functions(leftop))
	{
		if (IndexCollMatchesExprColl(idxcollation, expr_coll))
		{
			Oid			comm_op = get_commutator(expr_op);

			if (OidIsValid(comm_op) &&
				op_in_opfamily(comm_op, opfamily))
			{
				RestrictInfo *commrinfo;

				/* 构建交换后的 OpExpr 和 RestrictInfo */
				commrinfo = commute_restrictinfo(rinfo, comm_op);

				/* 构造一个 IndexClause，将其标记为派生过滤条件 */
				iclause = makeNode(IndexClause);
				iclause->rinfo = rinfo;
				iclause->indexquals = list_make1(commrinfo);
				iclause->lossy = false;
				iclause->indexcol = indexcol;
				iclause->indexcols = NIL;
				return iclause;
			}
		}

		/*
		 * 如果未找到该索引操作符族的成员，则尝试该操作符底层函数的支持函数。
		 */
		set_opfuncid(clause);	/* 确保我们已拥有 opfuncid */
		return get_index_clause_from_support(root,
											 rinfo,
											 clause->opfuncid,
											 1, /* indexarg 在右侧 */
											 indexcol,
											 index);
	}

	return NULL;
}

/*
 * match_funcclause_to_indexcol()
 * 	  处理 match_clause_to_indexcol() 的 FuncExpr 情况，
 * 	  相关注释请参见该函数。
 */
static IndexClause *
match_funcclause_to_indexcol(PlannerInfo *root,
							 RestrictInfo *rinfo,
							 int indexcol,
							 IndexOptInfo *index)
{
	FuncExpr   *clause = (FuncExpr *) rinfo->clause;
	int			indexarg;
	ListCell   *lc;

	/*
	 * 我们对函数子句没有内置的处理能力，但如果存在规划器支持函数，它也许能
	 * 做些处理。不过，为了减少浪费的规划开销，仅在至少有一个参数匹配目标
	 * 索引列时才调用支持函数。
	 *
	 * 注意，我们不要求其他参数一定是伪常量；这必须由支持函数自行检查。
	 * 这是为了允许只有部分其他参数需要包含在 indexqual 中的情况。
	 */
	indexarg = 0;
	foreach(lc, clause->args)
	{
		Node	   *op = (Node *) lfirst(lc);

		if (match_index_to_operand(op, indexcol, index))
		{
			return get_index_clause_from_support(root,
												 rinfo,
												 clause->funcid,
												 indexarg,
												 indexcol,
												 index);
		}

		indexarg++;
	}

	return NULL;
}

/*
 * get_index_clause_from_support()
 * 		如果函数具有规划器支持函数，则尝试使用该支持函数创建的
 * 		indexqual 构造 IndexClause。
 */
static IndexClause *
get_index_clause_from_support(PlannerInfo *root,
							  RestrictInfo *rinfo,
							  Oid funcid,
							  int indexarg,
							  int indexcol,
							  IndexOptInfo *index)
{
	Oid			prosupport = get_func_support(funcid);
	SupportRequestIndexCondition req;
	List	   *sresult;

	if (!OidIsValid(prosupport))
		return NULL;

	req.type = T_SupportRequestIndexCondition;
	req.root = root;
	req.funcid = funcid;
	req.node = (Node *) rinfo->clause;
	req.indexarg = indexarg;
	req.index = index;
	req.indexcol = indexcol;
	req.opfamily = index->opfamily[indexcol];
	req.indexcollation = index->indexcollations[indexcol];

	req.lossy = true;			/* 默认假设 */

	sresult = (List *)
		DatumGetPointer(OidFunctionCall1(prosupport,
										 PointerGetDatum(&req)));

	if (sresult != NIL)
	{
		IndexClause *iclause = makeNode(IndexClause);
		List	   *indexquals = NIL;
		ListCell   *lc;

		/*
		 * 支持函数 API 规定它应直接返回裸子句，因此此处我们必须将每个子句
		 * 封装在 RestrictInfo 中。
		 */
		foreach(lc, sresult)
		{
			Expr	   *clause = (Expr *) lfirst(lc);

			indexquals = lappend(indexquals,
								 make_simple_restrictinfo(root, clause));
		}

		iclause->rinfo = rinfo;
		iclause->indexquals = indexquals;
		iclause->lossy = req.lossy;
		iclause->indexcol = indexcol;
		iclause->indexcols = NIL;

		return iclause;
	}

	return NULL;
}

/*
 * match_saopclause_to_indexcol()
 * 	  处理 match_clause_to_indexcol() 的 ScalarArrayOpExpr 情况，
 * 	  相关注释请参见该函数。
 */
static IndexClause *
match_saopclause_to_indexcol(PlannerInfo *root,
							 RestrictInfo *rinfo,
							 int indexcol,
							 IndexOptInfo *index)
{
	ScalarArrayOpExpr *saop = (ScalarArrayOpExpr *) rinfo->clause;
	Node	   *leftop,
			   *rightop;
	Relids		right_relids;
	Oid			expr_op;
	Oid			expr_coll;
	Index		index_relid;
	Oid			opfamily;
	Oid			idxcollation;

	/* 我们只接受 ANY 子句，不接受 ALL */
	if (!saop->useOr)
		return NULL;
	leftop = (Node *) linitial(saop->args);
	rightop = (Node *) lsecond(saop->args);
	right_relids = pull_varnos(root, rightop);
	expr_op = saop->opno;
	expr_coll = saop->inputcollid;

	index_relid = index->rel->relid;
	opfamily = index->opfamily[indexcol];
	idxcollation = index->indexcollations[indexcol];

	/*
	 * 必须使 indexkey 位于左侧，且数组参数为伪常量。
	 */
	if (match_index_to_operand(leftop, indexcol, index) &&
		!bms_is_member(index_relid, right_relids) &&
		!contain_volatile_functions(rightop))
	{
		if (IndexCollMatchesExprColl(idxcollation, expr_coll) &&
			op_in_opfamily(expr_op, opfamily))
		{
			IndexClause *iclause = makeNode(IndexClause);

			iclause->rinfo = rinfo;
			iclause->indexquals = list_make1(rinfo);
			iclause->lossy = false;
			iclause->indexcol = indexcol;
			iclause->indexcols = NIL;
			return iclause;
		}

		/*
		 * 目前我们不就 ScalarArrayOpExpr 询问支持函数，尽管原则上可以这样做。
		 */
	}

	return NULL;
}

/*
 * match_rowcompare_to_indexcol()
 * 	  处理 match_clause_to_indexcol() 的 RowCompareExpr 情况，
 * 	  相关注释请参见该函数。
 *
 * 在本例程中，我们检查行比较的第一列是否匹配目标索引列。这足以保证
 * 能够从 RowCompareExpr 构造出某种索引条件——其余部分由
 * expand_indexqual_rowcompare() 处理。
 */
static IndexClause *
match_rowcompare_to_indexcol(PlannerInfo *root,
							 RestrictInfo *rinfo,
							 int indexcol,
							 IndexOptInfo *index)
{
	RowCompareExpr *clause = (RowCompareExpr *) rinfo->clause;
	Index		index_relid;
	Oid			opfamily;
	Oid			idxcollation;
	Node	   *leftop,
			   *rightop;
	bool		var_on_left;
	Oid			expr_op;
	Oid			expr_coll;

	/* 如果不是处理 B-树索引，直接放弃 */
	if (index->relam != BTREE_AM_OID)
		return NULL;

	index_relid = index->rel->relid;
	opfamily = index->opfamily[indexcol];
	idxcollation = index->indexcollations[indexcol];

	/*
	 * 我们本来可以要求 RowCompareExpr 中记录的操作符族与索引列的操作符族
	 * 相同来执行匹配，但在存在逆序排序操作符族时这可能会失败：RowCompareExpr
	 * 选择了正向还是逆序排序族带有偶然性。因此只查看操作符，只要它是索引
	 * 操作符族的成员（如果 indexkey 在右侧，则先交换）就认为匹配。其余操作符
	 * 是否也能匹配索引，我们留待稍后处理。
	 */
	leftop = (Node *) linitial(clause->largs);
	rightop = (Node *) linitial(clause->rargs);
	expr_op = linitial_oid(clause->opnos);
	expr_coll = linitial_oid(clause->inputcollids);

	/* 如果相关，排序规则必须匹配 */
	if (!IndexCollMatchesExprColl(idxcollation, expr_coll))
		return NULL;

	/*
	 * 这些语法检查与 match_opclause_to_indexcol() 中的相同
	 */
	if (match_index_to_operand(leftop, indexcol, index) &&
		!bms_is_member(index_relid, pull_varnos(root, rightop)) &&
		!contain_volatile_functions(rightop))
	{
		/* 好的，indexkey 在左侧 */
		var_on_left = true;
	}
	else if (match_index_to_operand(rightop, indexcol, index) &&
			 !bms_is_member(index_relid, pull_varnos(root, leftop)) &&
			 !contain_volatile_functions(leftop))
	{
		/* indexkey 在右侧，因此交换操作符 */
		expr_op = get_commutator(expr_op);
		if (expr_op == InvalidOid)
			return NULL;
		var_on_left = false;
	}
	else
		return NULL;

	/* 如果操作符是操作符族中正确类型的成员，就没问题 */
	switch (get_op_opfamily_strategy(expr_op, opfamily))
	{
		case BTLessStrategyNumber:
		case BTLessEqualStrategyNumber:
		case BTGreaterEqualStrategyNumber:
		case BTGreaterStrategyNumber:
			return expand_indexqual_rowcompare(root,
											   rinfo,
											   indexcol,
											   index,
											   expr_op,
											   var_on_left);
	}

	return NULL;
}

/*
 * match_orclause_to_indexcol()
 * 	  在 OR 表达式可转换为 ScalarArrayOpExpr 的情况下，处理
 * 	  match_clause_to_indexcol() 的 OR-expr 情况。
 *
 * 在本例程中，我们尝试将 OR 子句参数列表转换为匹配目标索引列的单个
 * SAOP 表达式。成功时返回一个包含转换后表达式的 IndexClause。
 * 转换失败则返回 NULL。
 */
static IndexClause *
match_orclause_to_indexcol(PlannerInfo *root,
						   RestrictInfo *rinfo,
						   int indexcol,
						   IndexOptInfo *index)
{
	BoolExpr   *orclause = (BoolExpr *) rinfo->orclause;
	List	   *consts = NIL;
	Node	   *indexExpr = NULL;
	Oid			matchOpno = InvalidOid;
	Oid			consttype = InvalidOid;
	Oid			arraytype = InvalidOid;
	Oid			inputcollid = InvalidOid;
	bool		firstTime = true;
	bool		haveNonConst = false;
	Index		indexRelid = index->rel->relid;
	ScalarArrayOpExpr *saopexpr;
	IndexClause *iclause;
	ListCell   *lc;

	/* 如果索引不支持 SAOP 子句，直接放弃 */
	if (!index->amsearcharray)
		return NULL;

	/*
	 * 尝试将一组 OR 子句转换为单个 SAOP 表达式。每个 OR 项必须形如：
	 * (indexkey operator constant) 或 (constant operator indexkey)。
	 * 所有项的操作符必须匹配。一旦发现任何不支持的情况，立即跳出循环
	 * 放弃处理并返回 NULL。
	 */
	foreach(lc, orclause->args)
	{
		RestrictInfo *subRinfo = (RestrictInfo *) lfirst(lc);
		OpExpr	   *subClause;
		Oid			opno;
		Node	   *leftop,
				   *rightop;
		Node	   *constExpr;

		/* 如果不是 RestrictInfo（即它是子 AND），则无法使用 */
		if (!IsA(subRinfo, RestrictInfo))
			break;

		/* 只有操作符子句才能匹配 */
		if (!IsA(subRinfo->clause, OpExpr))
			break;

		subClause = (OpExpr *) subRinfo->clause;
		opno = subClause->opno;

		/* 只有二元操作符才能匹配 */
		if (list_length(subClause->args) != 2)
			break;

		/*
		 * 检查形如 (indexkey operator constant) 或 (constant operator indexkey) 的子句。
		 * 这些检查应当与 match_opclause_to_indexcol 保持一致。
		 */
		leftop = (Node *) linitial(subClause->args);
		rightop = (Node *) lsecond(subClause->args);
		if (match_index_to_operand(leftop, indexcol, index) &&
			!bms_is_member(indexRelid, subRinfo->right_relids) &&
			!contain_volatile_functions(rightop))
		{
			indexExpr = leftop;
			constExpr = rightop;
		}
		else if (match_index_to_operand(rightop, indexcol, index) &&
				 !bms_is_member(indexRelid, subRinfo->left_relids) &&
				 !contain_volatile_functions(leftop))
		{
			opno = get_commutator(opno);
			if (!OidIsValid(opno))
			{
				/* 不存在交换子操作符，无法反转顺序 */
				break;
			}
			indexExpr = rightop;
			constExpr = leftop;
		}
		else
		{
			break;
		}

		/*
		 * 保存第一个匹配过滤条件的操作符、类型和排序规则信息。然后检查
		 * 后续过滤条件是否与第一个匹配。
		 */
		if (firstTime)
		{
			matchOpno = opno;
			consttype = exprType(constExpr);
			arraytype = get_array_type(consttype);
			inputcollid = subClause->inputcollid;

			/*
			 * 检查操作符是否存在于操作符族中，以及表达式排序规则是否匹配索引
			 * 排序规则。此外，必须存在相应的数组类型以便稍后构造数组。
			 */
			if (!IndexCollMatchesExprColl(index->indexcollations[indexcol],
										  inputcollid) ||
				!op_in_opfamily(matchOpno, index->opfamily[indexcol]) ||
				!OidIsValid(arraytype))
				break;

			/*
			 * 如果任一类型为 RECORD 则禁止转换，主要是因为我们无法确定所有
			 * 右侧表达式都具有相同的记录类型。
			 */
			if (consttype == RECORDOID || exprType(indexExpr) == RECORDOID)
				break;

			firstTime = false;
		}
		else
		{
			if (matchOpno != opno ||
				inputcollid != subClause->inputcollid ||
				consttype != exprType(constExpr))
				break;
		}

		/*
		 * 右侧输入不必一定是普通的 Const，但如果存在非 Const 项，需要告知
		 * make_SAOP_expr。
		 */
		if (!IsA(constExpr, Const))
			haveNonConst = true;

		consts = lappend(consts, constExpr);
	}

	/*
	 * 处理因遇到不支持的过滤条件而跳出循环导致的转换失败。同时也检查
	 * 是否拥有 indexExpr，以防 OR 列表不知为何为空（不应发生）。
	 * 返回 NULL 表示转换失败。
	 */
	if (lc != NULL || indexExpr == NULL)
	{
		list_free(consts);		/* 干脆这样返回 */
		return NULL;
	}

	/*
	 * 构建新的 SAOP 节点。我们使用最后一个 OR 分支的 indexExpr；由于所有
	 * 分支都通过了 match_index_to_operand，使用哪一个都无关紧要。不过使用
	 * 两次 "inputcollid" 有点取巧：尽管数组元素属于无排序规则类型，生成的数组
	 * Const 节点仍可能被标上排序规则。不过不太可能有地方对此报错，因此我们
	 * 懒得做得更精确。
	 */
	saopexpr = make_SAOP_expr(matchOpno, indexExpr, consttype, inputcollid,
							  inputcollid, consts, haveNonConst);
	Assert(saopexpr != NULL);

	/*
	 * 最后，基于 SAOP 节点构建 IndexClause。它不是有损的。
	 */
	iclause = makeNode(IndexClause);
	iclause->rinfo = rinfo;
	iclause->indexquals = list_make1(make_simple_restrictinfo(root,
															  (Expr *) saopexpr));
	iclause->lossy = false;
	iclause->indexcol = indexcol;
	iclause->indexcols = NIL;
	return iclause;
}

/*
 * expand_indexqual_rowcompare --- 展开单个 RowCompareExpr 形式的 indexqual 条件
 *
 * 已知行比较的第一列匹配索引的指定列。只要行比较的其他列以"相同方向"匹配
 * 索引（即 indexkey 全在子句的同一侧，且操作符都是操作符族中相同类型的成员），
 * 我们就可以将它们用作索引过滤条件。
 *
 * 如果 RowCompareExpr 的所有列都以这种方式匹配，我们就原样使用它，仅在必要时
 * 将其交换以使 indexkey 位于左侧。
 *
 * 否则，我们构建一个缩短后的 RowCompareExpr（如果匹配超过一列）或一个简单的
 * OpExpr（如果仅匹配第一列）。在这些情况下，修改后的子句总是 "<=" 或 ">="，
 * 即便原始子句是 "<" 或 ">"，这是匹配可能符合原始条件的所有行所必需的。
 * （这样做是在构建行比较的有损版本，因此将 lossy 设为 true。）
 *
 * 注意：这实际上只是 match_rowcompare_to_indexcol 的后半部分，但为了便于理解
 * 而将其拆出。
 */
static IndexClause *
expand_indexqual_rowcompare(PlannerInfo *root,
							RestrictInfo *rinfo,
							int indexcol,
							IndexOptInfo *index,
							Oid expr_op,
							bool var_on_left)
{
	IndexClause *iclause = makeNode(IndexClause);
	RowCompareExpr *clause = (RowCompareExpr *) rinfo->clause;
	int			op_strategy;
	Oid			op_lefttype;
	Oid			op_righttype;
	int			matching_cols;
	List	   *expr_ops;
	List	   *opfamilies;
	List	   *lefttypes;
	List	   *righttypes;
	List	   *new_ops;
	List	   *var_args;
	List	   *non_var_args;

	iclause->rinfo = rinfo;
	iclause->indexcol = indexcol;

	if (var_on_left)
	{
		var_args = clause->largs;
		non_var_args = clause->rargs;
	}
	else
	{
		var_args = clause->rargs;
		non_var_args = clause->largs;
	}

	get_op_opfamily_properties(expr_op, index->opfamily[indexcol], false,
							   &op_strategy,
							   &op_lefttype,
							   &op_righttype);

	/* 初始化用于记录使用了哪些索引列的返回列表 */
	iclause->indexcols = list_make1_int(indexcol);

	/* 构建操作符、操作符族和操作符数据类型的列表，以备需要 */
	expr_ops = list_make1_oid(expr_op);
	opfamilies = list_make1_oid(index->opfamily[indexcol]);
	lefttypes = list_make1_oid(op_lefttype);
	righttypes = list_make1_oid(op_righttype);

	/*
	 * 查看其余列中有多少列以相同方式匹配某个索引列。与 match_clause_to_indexcol()
	 * 中一样，只要潜在索引条件的"另一侧"不使用被索引关系的 Var 即可。
	 */
	matching_cols = 1;

	while (matching_cols < list_length(var_args))
	{
		Node	   *varop = (Node *) list_nth(var_args, matching_cols);
		Node	   *constop = (Node *) list_nth(non_var_args, matching_cols);
		int			i;

		expr_op = list_nth_oid(clause->opnos, matching_cols);
		if (!var_on_left)
		{
			/* indexkey 在右侧，因此交换操作符 */
			expr_op = get_commutator(expr_op);
			if (expr_op == InvalidOid)
				break;			/* 操作符不可用 */
		}
		if (bms_is_member(index->rel->relid, pull_varnos(root, constop)))
			break;				/* 不可行，Var 在错误的一侧 */
		if (contain_volatile_functions(constop))
			break;				/* 不可行，比较值是易失的 */

		/*
		 * Var 一侧可以匹配索引的任意键列。
		 */
		for (i = 0; i < index->nkeycolumns; i++)
		{
			if (match_index_to_operand(varop, i, index) &&
				get_op_opfamily_strategy(expr_op,
										 index->opfamily[i]) == op_strategy &&
				IndexCollMatchesExprColl(index->indexcollations[i],
										 list_nth_oid(clause->inputcollids,
													  matching_cols)))
				break;
		}
		if (i >= index->nkeycolumns)
			break;				/* 未找到匹配项 */

		/* 将列号添加到返回列表中 */
		iclause->indexcols = lappend_int(iclause->indexcols, i);

		/* 将操作符信息添加到列表中 */
		get_op_opfamily_properties(expr_op, index->opfamily[i], false,
								   &op_strategy,
								   &op_lefttype,
								   &op_righttype);
		expr_ops = lappend_oid(expr_ops, expr_op);
		opfamilies = lappend_oid(opfamilies, index->opfamily[i]);
		lefttypes = lappend_oid(lefttypes, op_lefttype);
		righttypes = lappend_oid(righttypes, op_righttype);

		/* 此列匹配，继续扫描 */
		matching_cols++;
	}

	/* 如果所有列都可用作索引过滤条件，则结果不是有损的 */
	iclause->lossy = (matching_cols != list_length(clause->opnos));

	/*
	 * 如果 Var 在左侧且所有列都可用作索引过滤条件，我们可以原样使用
	 * rinfo->clause。
	 */
	if (var_on_left && !iclause->lossy)
		iclause->indexquals = list_make1(rinfo);
	else
	{
		/*
		 * 我们必须生成修改后的行比较表达式（可能只是一个 OpExpr）。
		 * 麻烦的部分是将 < 改为 <= 或将 > 改为 >=，因此先处理这一步。
		 */
		if (!iclause->lossy)
		{
			/* 非常简单，直接使用交换后的操作符 */
			new_ops = expr_ops;
		}
		else if (op_strategy == BTLessEqualStrategyNumber ||
				 op_strategy == BTGreaterEqualStrategyNumber)
		{
			/* 简单，直接使用相同（可能已交换）的操作符 */
			new_ops = list_truncate(expr_ops, matching_cols);
		}
		else
		{
			ListCell   *opfamilies_cell;
			ListCell   *lefttypes_cell;
			ListCell   *righttypes_cell;

			if (op_strategy == BTLessStrategyNumber)
				op_strategy = BTLessEqualStrategyNumber;
			else if (op_strategy == BTGreaterStrategyNumber)
				op_strategy = BTGreaterEqualStrategyNumber;
			else
				elog(ERROR, "unexpected strategy number %d", op_strategy);
			new_ops = NIL;
			forthree(opfamilies_cell, opfamilies,
					 lefttypes_cell, lefttypes,
					 righttypes_cell, righttypes)
			{
				Oid			opfam = lfirst_oid(opfamilies_cell);
				Oid			lefttype = lfirst_oid(lefttypes_cell);
				Oid			righttype = lfirst_oid(righttypes_cell);

				expr_op = get_opfamily_member(opfam, lefttype, righttype,
											  op_strategy);
				if (!OidIsValid(expr_op))	/* 不应发生 */
					elog(ERROR, "missing operator %d(%u,%u) in opfamily %u",
						 op_strategy, lefttype, righttype, opfam);
				new_ops = lappend_oid(new_ops, expr_op);
			}
		}

		/* 如果有多个匹配列，创建一个缩短后的行比较表达式 */
		if (matching_cols > 1)
		{
			RowCompareExpr *rc = makeNode(RowCompareExpr);

			rc->cmptype = (CompareType) op_strategy;
			rc->opnos = new_ops;
			rc->opfamilies = list_copy_head(clause->opfamilies,
											matching_cols);
			rc->inputcollids = list_copy_head(clause->inputcollids,
											  matching_cols);
			rc->largs = list_copy_head(var_args, matching_cols);
			rc->rargs = list_copy_head(non_var_args, matching_cols);
			iclause->indexquals = list_make1(make_simple_restrictinfo(root,
																	  (Expr *) rc));
		}
		else
		{
			Expr	   *op;

			/* 在这种情况下我们不报告索引列列表 */
			iclause->indexcols = NIL;

			op = make_opclause(linitial_oid(new_ops), BOOLOID, false,
							   copyObject(linitial(var_args)),
							   copyObject(linitial(non_var_args)),
							   InvalidOid,
							   linitial_oid(clause->inputcollids));
			iclause->indexquals = list_make1(make_simple_restrictinfo(root, op));
		}
	}

	return iclause;
}


/****************************************************************************
 * 				----  检查排序操作符的例程	----
 ****************************************************************************/

/*
 * match_pathkeys_to_index
 * 		针对给定的 'index' 和 'pathkeys'，输出一组适合的 ORDER BY 表达式
 * 		（每个形如 "indexedcol operator pseudoconstant"），以及一个整数列表，
 * 		记录每个子句对应的索引列号（从 0 开始）。
 *
 * 该函数尝试为 pathkey 列表中的每一项找到对应的 ORDER BY 和索引列号；
 * 但如果无法将某个 pathkey 匹配到索引列，则仅返回截至目前已匹配成功的项。
 * 这使得对部分匹配感兴趣的调用方也能获得它们。调用方可通过检查输出列表的
 * 长度来区分部分匹配与完全匹配。完全匹配时，输出列表中将针对给定 'pathkeys'
 * 列表中的每一项各有一个元素。
 */
static void
match_pathkeys_to_index(IndexOptInfo *index, List *pathkeys,
						List **orderby_clauses_p,
						List **clause_columns_p)
{
	ListCell   *lc1;

	*orderby_clauses_p = NIL;	/* 设置默认结果 */
	*clause_columns_p = NIL;

	/* 此处仅关注具有 amcanorderbyop 属性的索引 */
	if (!index->amcanorderbyop)
		return;

	foreach(lc1, pathkeys)
	{
		PathKey    *pathkey = (PathKey *) lfirst(lc1);
		bool		found = false;
		EquivalenceMemberIterator it;
		EquivalenceMember *member;


		/* Pathkey 必须请求目标操作符族的默认排序顺序 */
		if (pathkey->pk_cmptype != COMPARE_LT || pathkey->pk_nulls_first)
			return;

		/* 如果等价类是易失的，就没有希望使用索引扫描 */
		if (pathkey->pk_eclass->ec_has_volatile)
			return;

		/*
		 * 尝试将等价类成员表达式匹配到索引。注意，也会考虑子等价类成员，但仅当
		 * 它们属于目标关系时。（与常规成员不同，同一表达式可能是多个等价类的
		 * 子成员。因此，同一索引可能被认为匹配多个路径键列表，这在这里是允许的。
		 * 另参见 get_eclass_for_sort_expr。）
		 */
		setup_eclass_member_iterator(&it, pathkey->pk_eclass,
									 index->rel->relids);
		while ((member = eclass_member_iterator_next(&it)) != NULL)
		{
			int			indexcol;

			/* 如果它引用了其他关系，就不可能匹配 */
			if (!bms_equal(member->em_relids, index->rel->relids))
				continue;

			/*
			 * 我们允许索引的任意列匹配每个路径键；它们不必像你可能预期的那样从左到右
			 * 依次匹配。这对 GiST 是正确的；对 SP-GiST 而言无关紧要，因为它本来就
			 * 不支持多列；而现有其他访问方法都不支持 amcanorderbyop。未来对于其他实现，
			 * 我们可能需要不同的逻辑。
			 */
			for (indexcol = 0; indexcol < index->nkeycolumns; indexcol++)
			{
				Expr	   *expr;

				expr = match_clause_to_ordering_op(index,
												   indexcol,
												   member->em_expr,
												   pathkey->pk_opfamily);
				if (expr)
				{
					*orderby_clauses_p = lappend(*orderby_clauses_p, expr);
					*clause_columns_p = lappend_int(*clause_columns_p, indexcol);
					found = true;
					break;
				}
			}

			if (found)			/* 无需查看其余成员 */
				break;
		}

		/*
		 * 当此路径键无法匹配到索引时，返回截至目前已找到的匹配项。
		 */
		if (!found)
			return;
	}
}

/*
 * match_clause_to_ordering_op
 * 	  确定某个排序操作符表达式是否匹配索引列。
 *
 * 	  这与 match_clause_to_indexcol 类似，但更简单。我们只关心简单的
 * 	  OpExpr 情况。输入是被用于排序的裸表达式，它必须形如
 * 	  (indexkey op const) 或 (const op indexkey)，其中 op 是该列所在
 * 	  操作符族的排序操作符。
 *
 * 'index' 是目标索引。
 * 'indexcol' 是 'index' 的列号（从 0 开始计数）。
 * 'clause' 是待测试的排序表达式。
 * 'pk_opfamily' 是描述所需排序顺序的 B-树操作符族。
 *
 * 注意，目前我们不考虑排序操作符结果的排序规则。在实际情况中，结果类型
 * 通常是数值类型，因而没有排序规则；即使它有排序规则，也不太清楚应该与
 * 什么进行匹配。索引的排序规则应当匹配排序操作符的输入排序规则，而不是
 * 其结果。
 *
 * 如果成功，当 indexkey 在左侧时原样返回 'clause'，否则返回 'clause' 的
 * 交换副本。如果不匹配，则返回 NULL。
 */
static Expr *
match_clause_to_ordering_op(IndexOptInfo *index,
							int indexcol,
							Expr *clause,
							Oid pk_opfamily)
{
	Oid			opfamily;
	Oid			idxcollation;
	Node	   *leftop,
			   *rightop;
	Oid			expr_op;
	Oid			expr_coll;
	Oid			sortfamily;
	bool		commuted;

	Assert(indexcol < index->nkeycolumns);

	opfamily = index->opfamily[indexcol];
	idxcollation = index->indexcollations[indexcol];

	/*
	 * 子句必须是二元操作符子句。
	 */
	if (!is_opclause(clause))
		return NULL;
	leftop = get_leftop(clause);
	rightop = get_rightop(clause);
	if (!leftop || !rightop)
		return NULL;
	expr_op = ((OpExpr *) clause)->opno;
	expr_coll = ((OpExpr *) clause)->inputcollid;

	/*
	 * 如果排序规则错误，我们可以立即放弃整个处理。
	 */
	if (!IndexCollMatchesExprColl(idxcollation, expr_coll))
		return NULL;

	/*
	 * 检查形如 (indexkey operator constant) 或 (constant operator indexkey) 的子句。
	 */
	if (match_index_to_operand(leftop, indexcol, index) &&
		!contain_var_clause(rightop) &&
		!contain_volatile_functions(rightop))
	{
		commuted = false;
	}
	else if (match_index_to_operand(rightop, indexcol, index) &&
			 !contain_var_clause(leftop) &&
			 !contain_volatile_functions(leftop))
	{
		/* 可能匹配，但我们需要一个交换后的操作符 */
		expr_op = get_commutator(expr_op);
		if (expr_op == InvalidOid)
			return NULL;
		commuted = true;
	}
	else
		return NULL;

	/*
	 * 该（交换后的）操作符是否是该操作符族的排序操作符？如果是，
	 * 它是否产生正确的排序语义？
	 */
	sortfamily = get_op_opfamily_sortfamily(expr_op, opfamily);
	if (sortfamily != pk_opfamily)
		return NULL;

	/* 找到匹配项。返回 clause 或其交换版本。 */
	if (commuted)
	{
		OpExpr	   *newclause = makeNode(OpExpr);

		/* 浅拷贝 clause 的所有字段 */
		memcpy(newclause, clause, sizeof(OpExpr));

		/* 交换它 */
		newclause->opno = expr_op;
		newclause->opfuncid = InvalidOid;
		newclause->args = list_make2(rightop, leftop);

		clause = (Expr *) newclause;
	}

	return clause;
}


/****************************************************************************
 * 				----  执行部分索引谓词测试的例程	----
 ****************************************************************************/

/*
 * check_index_predicates
 * 		为指定关系的每个索引设置由谓词派生的 IndexOptInfo 字段。
 *
 * 如果索引是部分索引且其谓词对于当前查询得到满足（即查询的 WHERE 子句
 * 蕴含该谓词），则将 predOK 设为 true。
 *
 * indrestrictinfo 被设置为关系的 baserestrictinfo 列表减去任何由索引谓词
 * 蕴含的条件。（显然，对于非部分索引，这与 baserestrictinfo 相同。）
 * 在某些情况下，使用该索引时可以从计划中丢弃这些条件。
 *
 * 以前有可能在向关系添加更多约束后重新运行此函数，从而可能让我们证明
 * 更多索引为 OK。这种情况现在不再发生（至少在核心代码的用法中如此），
 * 但这段代码仍然支持这样做，以防扩展想要修改 baserestrictinfo 列表。
 * 我们假设添加更多约束不会使一个已为 predOK 的索引变为非 predOK。不过，
 * 每次都必须重新计算 indrestrictinfo，以确保任何新添加的约束在需要时能
 * 进入其中。
 */
void
check_index_predicates(PlannerInfo *root, RelOptInfo *rel)
{
	List	   *clauselist;
	bool		have_partial;
	bool		is_target_rel;
	Relids		otherrels;
	ListCell   *lc;

	/* 索引仅在基关系或 "other" 成员关系上可用。 */
	Assert(IS_SIMPLE_REL(rel));

	/*
	 * 将 indrestrictinfo 列表初始化为与 baserestrictinfo 相同，并检查是否存在
	 * 任何部分索引。如果不存在，这就是我们需要做的全部工作。
	 */
	have_partial = false;
	foreach(lc, rel->indexlist)
	{
		IndexOptInfo *index = (IndexOptInfo *) lfirst(lc);

		index->indrestrictinfo = rel->baserestrictinfo;
		if (index->indpred)
			have_partial = true;
	}
	if (!have_partial)
		return;

	/*
	 * 构造一个为了证明索引可用而可假定为真的子句列表。关系的约束子句始终
	 * 可用，任何"可移动到"此关系的连接子句也可用。此外，我们还可以考虑任何
	 * 可由等价类派生的连接子句（按定义，它们必定"可移动到"此关系）。
	 */
	clauselist = list_copy(rel->baserestrictinfo);

	/* 扫描关系的连接子句 */
	foreach(lc, rel->joininfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		/* 检查子句是否可以移动到此关系 */
		if (!join_clause_is_movable_to(rinfo, rel))
			continue;

		clauselist = lappend(clauselist, rinfo);
	}

	/*
	 * 加入任何可由等价类派生的连接子句。为 generate_join_implied_equalities
	 * 计算正确的 relid 集合略有棘手，因为该关系可能是子关系而非真正的基关系，
	 * 而在那种情况下我们必须从 all_query_rels 中减去其父关系的 relid。
	 * 此外，我们绝不能考虑仅在可将此关系置为 NULL 的外连接之后才可计算的子句。
	 */
	if (rel->reloptkind == RELOPT_OTHER_MEMBER_REL)
		otherrels = bms_difference(root->all_query_rels,
								   find_childrel_parents(root, rel));
	else
		otherrels = bms_difference(root->all_query_rels, rel->relids);
	otherrels = bms_del_members(otherrels, rel->nulling_relids);

	if (!bms_is_empty(otherrels))
		clauselist =
			list_concat(clauselist,
						generate_join_implied_equalities(root,
														 bms_union(rel->relids,
																   otherrels),
														 otherrels,
														 rel,
														 NULL));

	/*
	 * 通常我们会从 indrestrictinfo 中移除由部分索引谓词蕴含的过滤条件，
	 * 表示使用该索引的索引扫描计划无需显式检查它们。但是，如果该关系是
	 * UPDATE/DELETE/MERGE/SELECT FOR UPDATE 的目标关系，我们就不能从计划中
	 * 移除此类过滤条件，因为它们需要留在计划中，以便在 EvalPlanQual 测试时
	 * 能够正确地重新检查。也许将来我们会想不管怎样都从主计划中移除此类过滤
	 * 条件，并通过旁路通道传给 EvalPlanQual；但目前，对于目标关系我们根本不
	 * 移除任何被蕴含的过滤条件。
	 */
	is_target_rel = (bms_is_member(rel->relid, root->all_result_relids) ||
					 get_plan_rowmark(root->rowMarks, rel->relid) != NULL);

	/*
	 * 现在尝试证明每个索引谓词为真，并计算部分索引的 indrestrictinfo 列表。
	 * 注意，即使对于非 predOK 索引，我们也会计算 indrestrictinfo 列表；这似乎
	 * 有点浪费，但我们也许能在 OR 子句中使用此类索引，参见
	 * generate_bitmap_or_paths()。
	 */
	foreach(lc, rel->indexlist)
	{
		IndexOptInfo *index = (IndexOptInfo *) lfirst(lc);
		ListCell   *lcr;

		if (index->indpred == NIL)
			continue;			/* 此处忽略非部分索引 */

		if (!index->predOK)		/* 如果已证明为 OK，不要重复工作 */
			index->predOK = predicate_implied_by(index->indpred, clauselist,
												 false);

		/* 如果关系是更新目标，保持 indrestrictinfo 为上方设置的值 */
		if (is_target_rel)
			continue;

		/*
		 * 如果索引是 !amoptionalkey，也保持 indrestrictinfo 为上方设置的值。
		 * 否则我们可能会移除第一个索引键的所有过滤条件，然后完全无法生成索引扫描。
		 * 做得更有选择性会更好，但我们尚未识别出哪些过滤条件（如果有）匹配第一个
		 * 索引键。
		 */
		if (!index->amoptionalkey)
			continue;

		/* 否则将 indrestrictinfo 计算为未被蕴含的过滤条件 */
		index->indrestrictinfo = NIL;
		foreach(lcr, rel->baserestrictinfo)
		{
			RestrictInfo *rinfo = (RestrictInfo *) lfirst(lcr);

			/* predicate_implied_by() 假定第一个参数是不可变的（immutable） */
			if (contain_mutable_functions((Node *) rinfo->clause) ||
				!predicate_implied_by(list_make1(rinfo->clause),
									  index->indpred, false))
				index->indrestrictinfo = lappend(index->indrestrictinfo, rinfo);
		}
	}
}

/****************************************************************************
 * 				----  检查外部可见条件的例程  ----
 ****************************************************************************/

/*
 * ec_member_matches_indexcol
 * 	  测试某个等价类成员是否匹配索引列。
 *
 * 这是供 generate_implied_equalities_for_column 使用的回调。
 */
static bool
ec_member_matches_indexcol(PlannerInfo *root, RelOptInfo *rel,
						   EquivalenceClass *ec, EquivalenceMember *em,
						   void *arg)
{
	IndexOptInfo *index = ((ec_member_matches_arg *) arg)->index;
	int			indexcol = ((ec_member_matches_arg *) arg)->indexcol;
	Oid			curFamily;
	Oid			curCollation;

	Assert(indexcol < index->nkeycolumns);

	curFamily = index->opfamily[indexcol];
	curCollation = index->indexcollations[indexcol];

	/*
	 * 如果是 B-树索引，且其操作符族与等价类不兼容，我们可以直接拒绝它，因为
	 * 由该等价类生成的任何子句都无法用于该索引。对于非 B-树索引，我们无法
	 * 轻易判断由等价类生成的子句是否可用于该索引，因此不检查操作符族。这可能
	 * 意味着我们会为一个无用的等价类返回 "true"，因此必须重新检查
	 * generate_implied_equalities_for_column 的结果；参见
	 * match_eclass_clauses_to_index。
	 */
	if (index->relam == BTREE_AM_OID &&
		!list_member_oid(ec->ec_opfamilies, curFamily))
		return false;

	/* 不过，对于所有索引类型，我们都要求排序规则匹配 */
	if (!IndexCollMatchesExprColl(curCollation, ec->ec_collation))
		return false;

	return match_index_to_operand((Node *) em->em_expr, indexcol, index);
}

/*
 * relation_has_unique_index_for
 * 	  确定由于一组相等条件约束了某个唯一索引的全部列，该关系是否
 * 	  可被证明至多有一行满足这些条件。
 *
 * 这些条件以 RestrictInfo 节点列表的形式提供，调用方已经确定每个条件都是
 * 一个可归并连接的相等条件，其中一侧是属于该关系的表达式，另一侧是不涉及
 * 该关系的表达式。临时的 outer_is_left 标志用于标识我们应当查看哪一侧：
 * 如果 outer_is_left 为 false 则看左侧，如果为 true 则看右侧。
 *
 * 调用方只需提供源自连接的相等条件；本例程会自动加入任何可用的
 * baserestrictinfo 子句。（注意，传入的 restrictlist 会被破坏性修改！）
 *
 * 如果 extra_clauses 非 NULL，则返回用于推导唯一性的 baserestrictinfo 子句。
 */
bool
relation_has_unique_index_for(PlannerInfo *root, RelOptInfo *rel,
							  List *restrictlist, List **extra_clauses)
{
	ListCell   *ic;

	/* 如果没有索引则短路返回... */
	if (rel->indexlist == NIL)
		return false;

	/*
	 * 检查该关系的约束子句，查找可添加到 restrictlist 中的可用 var = const
	 * 子句。
	 */
	foreach(ic, rel->baserestrictinfo)
	{
		RestrictInfo *restrictinfo = (RestrictInfo *) lfirst(ic);

		/*
		 * 注意：约束子句不会设置 can_join，但如果它具有可归并连接的操作符且
		 * 不包含易失函数，则会设置 mergeopfamilies。
		 */
		if (restrictinfo->mergeopfamilies == NIL)
			continue;			/* 不可归并连接 */

		/*
		 * 该子句当然只引用给定关系。如果任一侧是伪常量，我们就可以使用它。
		 */
		if (bms_is_empty(restrictinfo->left_relids))
		{
			/* 右侧是内侧 */
			restrictinfo->outer_is_left = true;
		}
		else if (bms_is_empty(restrictinfo->right_relids))
		{
			/* 左侧是内侧 */
			restrictinfo->outer_is_left = false;
		}
		else
			continue;

		/* 好的，加入列表 */
		restrictlist = lappend(restrictlist, restrictinfo);
	}

	/* 短路处理简单情况 */
	if (restrictlist == NIL)
		return false;

	/* 检查该关系的每个索引 ... */
	foreach(ic, rel->indexlist)
	{
		IndexOptInfo *ind = (IndexOptInfo *) lfirst(ic);
		int			c;
		List	   *exprs = NIL;

		/*
		 * 如果索引不是唯一的、不是立即强制执行的，或者它是部分索引，那么在这里
		 * 毫无用处。我们无法利用 predOK 的部分唯一索引，因为
		 * check_index_predicates() 也会利用连接谓词来判断部分索引是否可用。
		 * 而这里我们需要在计算任何连接之前就成立的证明。
		 */
		if (!ind->unique || !ind->immediate || ind->indpred != NIL)
			continue;

		/*
		 * 尝试在条件列表中找到每个索引列。这是 O(N^2) 或更差复杂度，但我们预期
		 * 所有列表都很短。
		 */
		for (c = 0; c < ind->nkeycolumns; c++)
		{
			ListCell   *lc;

			foreach(lc, restrictlist)
			{
				RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);
				Node	   *rexpr;

				/*
				 * 该条件的相等操作符必须是索引操作符族的成员，否则它所断言的相等行为
				 * 对该索引而言并非正确的类型。我们先检查这一点，因为这可能是开销最低的测试。
				 */
				if (!list_member_oid(rinfo->mergeopfamilies, ind->opfamily[c]))
					continue;

				/*
				 * 索引的排序规则必须在相等性上与子句的输入排序规则一致，否则该索引的
				 * 唯一性并不蕴含该子句相等语义下的唯一性。
				 */
				if (!collations_agree_on_equality(ind->indexcollations[c],
												  exprInputCollation((Node *) rinfo->clause)))
					continue;

				/* 好的，检查条件操作数是否匹配索引键 */
				if (rinfo->outer_is_left)
					rexpr = get_rightop(rinfo->clause);
				else
					rexpr = get_leftop(rinfo->clause);

				if (match_index_to_operand(rexpr, c, ind))
				{
					if (bms_membership(rinfo->clause_relids) == BMS_SINGLETON)
					{
						MemoryContext oldMemCtx =
							MemoryContextSwitchTo(root->planner_cxt);

						/*
						 * 将过滤子句添加到列表中，使调用方能知道唯一性是否并非仅由连接子句确立。
						 */
						Assert(bms_is_empty(rinfo->left_relids) ||
							   bms_is_empty(rinfo->right_relids));
						if (extra_clauses)
							exprs = lappend(exprs, rinfo);
						MemoryContextSwitchTo(oldMemCtx);
					}

					break;		/* 找到匹配项；该列是唯一的 */
				}
			}

			if (lc == NULL)
				break;			/* 无匹配项；该索引对我们没有帮助 */
		}

		/* 是否匹配了该索引的所有键列？ */
		if (c == ind->nkeycolumns)
		{
			if (extra_clauses)
				*extra_clauses = exprs;
			return true;
		}
	}

	return false;
}

/*
 * indexcol_is_bool_constant_for_query
 *
 * 如果某个索引列被查询的 WHERE 条件约束为常量值，那么它在排序顺序考量中
 * 就无关紧要。通常这意味着我们有一个约束子句 WHERE indexcol = constant，
 * 它会被转换为包含常量的 EquivalenceClass，并由 build_index_pathkeys()
 * 识别为冗余。但如果索引列是布尔变量（或表达式），我们就不会看到
 * WHERE indexcol = constant，因为表达式预处理会将其化简为 "WHERE indexcol"
 * 或 "WHERE NOT indexcol"。因此我们不会有匹配的 EquivalenceClass（除非查询
 * 还包含 "ORDER BY indexcol"）。为了让此类情况与非布尔值表现一致，提供此函数
 * 来检测指定索引列是否匹配某个布尔约束子句。
 */
bool
indexcol_is_bool_constant_for_query(PlannerInfo *root,
									IndexOptInfo *index,
									int indexcol)
{
	ListCell   *lc;

	/* 如果索引不是布尔类型的，就不可能得到匹配 */
	if (!IsBooleanOpfamily(index->opfamily[indexcol]))
		return false;

	/* 检查索引所属关系的每个约束子句 */
	foreach(lc, index->rel->baserestrictinfo)
	{
		RestrictInfo *rinfo = (RestrictInfo *) lfirst(lc);

		/*
		 * 与 match_clause_to_indexcol 中一样，绝不要将伪常量匹配到索引。
		 * （在这里这样做在语义上也许没问题，但匹配成功的几率微乎其微，因此不要
		 * 浪费 CPU 周期。）
		 */
		if (rinfo->pseudoconstant)
			continue;

		/* 查看是否能将子句表达式匹配到索引列 */
		if (match_boolean_index_clause(root, rinfo, indexcol, index))
			return true;
	}

	return false;
}


/****************************************************************************
 * 				----  检查操作数的例程  ----
 ****************************************************************************/

/*
 * match_index_to_operand()
 * 	  用于测试索引键与约束子句或连接子句一侧操作数是否匹配的通用测试。
 *
 * operand: 待与索引比较的节点树
 * indexcol: 索引的列号（从 0 开始计数）
 * index: 目标索引
 *
 * 注意，这里我们不关心排序规则；如果调用方处理的操作符涉及排序规则，
 * 必须由调用方检查排序规则是否匹配。
 *
 * 此函数导出供 selfuncs.c 使用。
 */
bool
match_index_to_operand(Node *operand,
					   int indexcol,
					   IndexOptInfo *index)
{
	int			indkey;

	/*
	 * 忽略操作数中包含的任何 PlaceHolderVar 节点。在操作数（或子树）被封装在
	 * PlaceHolderVar 中以强制独立标识或作为外连接结果的情况下，为了能够应用
	 * 索引扫描需要这样做。
	 */
	operand = strip_noop_phvs(operand);

	/*
	 * 忽略操作数上方的任何 RelabelType 节点。在二进制兼容操作符的情况下，
	 * 为了能够应用索引扫描需要这样做。
	 *
	 * 注意：这里必须处理嵌套的 RelabelType 节点。虽然 eval_const_expressions()
	 * 已将其化简为至多一层，但我们先前剥离 PlaceHolderVar 的操作可能使原本分离
	 * 的 RelabelType 变得相邻。
	 */
	while (operand && IsA(operand, RelabelType))
		operand = (Node *) ((RelabelType *) operand)->arg;

	indkey = index->indexkeys[indexcol];
	if (indkey != 0)
	{
		/*
		 * 简单索引列；操作数必须是匹配的 Var。
		 */
		if (operand && IsA(operand, Var) &&
			index->rel->relid == ((Var *) operand)->varno &&
			indkey == ((Var *) operand)->varattno &&
			((Var *) operand)->varnullingrels == NULL)
			return true;
	}
	else
	{
		/*
		 * 索引表达式；查找正确的表达式。（通过使本例程的所有调用方复杂化可以避免
		 * 这次搜索；似乎不值得。）
		 */
		ListCell   *indexpr_item;
		int			i;
		Node	   *indexkey;

		indexpr_item = list_head(index->indexprs);
		for (i = 0; i < indexcol; i++)
		{
			if (index->indexkeys[i] == 0)
			{
				if (indexpr_item == NULL)
					elog(ERROR, "wrong number of index expressions");
				indexpr_item = lnext(index->indexprs, indexpr_item);
			}
		}
		if (indexpr_item == NULL)
			elog(ERROR, "wrong number of index expressions");
		indexkey = (Node *) lfirst(indexpr_item);

		/*
		 * 它是否匹配操作数？再次剥离任何重新标记（RelabelType）。
		 */
		if (indexkey && IsA(indexkey, RelabelType))
			indexkey = (Node *) ((RelabelType *) indexkey)->arg;

		if (equal(indexkey, operand))
			return true;
	}

	return false;
}

/*
 * is_pseudo_constant_for_index()
 * 	  测试给定表达式是否可用作索引扫描比较值。
 *
 * 索引扫描比较值不得包含任何易失函数，也不能包含索引所属表本身的任何 Var。
 * 不过可以包含其他表的 Var；那种情况下我们将生成一个可用于参数化索引扫描的
 * indexqual。因此，这是比 is_pseudo_constant_clause() 更弱的条件。
 *
 * 此函数导出供规划器支持函数使用，它们可以访问 IndexOptInfo，但无法访问
 * RestrictInfo 基础设施。它执行与上方 match_opclause_to_indexcol() 等函数
 * 相同的测试，但那些函数会尽可能依赖 RestrictInfo 关于变量归属的信息。
 *
 * expr: 待检查的节点树
 * index: 目标索引
 */
bool
is_pseudo_constant_for_index(PlannerInfo *root, Node *expr, IndexOptInfo *index)
{
	/* pull_varnos 比易失性检查开销更低，因此先执行它 */
	if (bms_is_member(index->rel->relid, pull_varnos(root, expr)))
		return false;			/* 不可行，包含该表的 Var */
	if (contain_volatile_functions(expr))
		return false;			/* 不可行，比较值是易失的 */
	return true;
}
