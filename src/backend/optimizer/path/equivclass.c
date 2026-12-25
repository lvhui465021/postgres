/*-------------------------------------------------------------------------
 *
 * equivclass.c
 * 	  用于管理 EquivalenceClass（等价类）的例程
 *
 * 有关 EquivalenceClass 的讨论，参见 src/backend/optimizer/README。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/path/equivclass.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include <limits.h>

#include "access/stratnum.h"
#include "catalog/pg_type.h"
#include "common/hashfn.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/appendinfo.h"
#include "optimizer/clauses.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/paths.h"
#include "optimizer/planmain.h"
#include "optimizer/restrictinfo.h"
#include "rewrite/rewriteManip.h"
#include "utils/lsyscache.h"


static EquivalenceMember *make_eq_member(EquivalenceClass *ec,
										 Expr *expr, Relids relids,
										 JoinDomain *jdomain,
										 EquivalenceMember *parent,
										 Oid datatype);
static EquivalenceMember *add_eq_member(EquivalenceClass *ec,
										Expr *expr, Relids relids,
										JoinDomain *jdomain,
										Oid datatype);
static EquivalenceMember *add_child_eq_member(PlannerInfo *root,
											  EquivalenceClass *ec,
											  int ec_index, Expr *expr,
											  Relids relids,
											  JoinDomain *jdomain,
											  EquivalenceMember *parent_em,
											  Oid datatype,
											  Index child_relid);
static void generate_base_implied_equalities_const(PlannerInfo *root,
												   EquivalenceClass *ec);
static void generate_base_implied_equalities_no_const(PlannerInfo *root,
													  EquivalenceClass *ec);
static void generate_base_implied_equalities_broken(PlannerInfo *root,
													EquivalenceClass *ec);
static List *generate_join_implied_equalities_normal(PlannerInfo *root,
													 EquivalenceClass *ec,
													 Relids join_relids,
													 Relids outer_relids,
													 Relids inner_relids);
static List *generate_join_implied_equalities_broken(PlannerInfo *root,
													 EquivalenceClass *ec,
													 Relids nominal_join_relids,
													 Relids outer_relids,
													 Relids nominal_inner_relids,
													 RelOptInfo *inner_rel);
static Oid	select_equality_operator(EquivalenceClass *ec,
									 Oid lefttype, Oid righttype);
static RestrictInfo *create_join_clause(PlannerInfo *root,
										EquivalenceClass *ec, Oid opno,
										EquivalenceMember *leftem,
										EquivalenceMember *rightem,
										EquivalenceClass *parent_ec);
static bool reconsider_outer_join_clause(PlannerInfo *root,
										 OuterJoinClauseInfo *ojcinfo,
										 bool outer_on_left);
static bool reconsider_full_join_clause(PlannerInfo *root,
										OuterJoinClauseInfo *ojcinfo);
static JoinDomain *find_join_domain(PlannerInfo *root, Relids relids);
static Bitmapset *get_eclass_indexes_for_relids(PlannerInfo *root,
												Relids relids);
static Bitmapset *get_common_eclass_indexes(PlannerInfo *root, Relids relids1,
											Relids relids2);
static void ec_build_derives_hash(PlannerInfo *root, EquivalenceClass *ec);
static void ec_add_derived_clauses(EquivalenceClass *ec, List *clauses);
static void ec_add_derived_clause(EquivalenceClass *ec, RestrictInfo *clause);
static void ec_add_clause_to_derives_hash(EquivalenceClass *ec, RestrictInfo *rinfo);
static void ec_clear_derived_clauses(EquivalenceClass *ec);
static RestrictInfo *ec_search_clause_for_ems(PlannerInfo *root, EquivalenceClass *ec,
											  EquivalenceMember *leftem,
											  EquivalenceMember *rightem,
											  EquivalenceClass *parent_ec);
static RestrictInfo *ec_search_derived_clause_for_ems(PlannerInfo *root,
													  EquivalenceClass *ec,
													  EquivalenceMember *leftem,
													  EquivalenceMember *rightem,
													  EquivalenceClass *parent_ec);

/*
 * 用于标识派生子句的哈希键。
 *
 * 不得手动填充此结构体。请使用 fill_ec_derives_key()
 * 将其设置为规范形式。
 */
typedef struct
{
	EquivalenceMember *em1;
	EquivalenceMember *em2;
	EquivalenceClass *parent_ec;
} ECDerivesKey;

/* ec_derives_hash 中的哈希表条目。 */
typedef struct
{
	uint32		status;
	ECDerivesKey key;
	RestrictInfo *rinfo;
} ECDerivesEntry;

/* 从链表切换为哈希表的阈值 */
#define EC_DERIVES_HASH_THRESHOLD 32

#define SH_PREFIX               derives
#define SH_ELEMENT_TYPE			ECDerivesEntry
#define SH_KEY_TYPE             ECDerivesKey
#define SH_KEY                  key
#define SH_HASH_KEY(tb, key)	\
	hash_bytes((const unsigned char *) &(key), sizeof(ECDerivesKey))
#define SH_EQUAL(tb, a, b)		\
	((a).em1 == (b).em1 && (a).em2 == (b).em2 && (a).parent_ec == (b).parent_ec)
#define SH_SCOPE                static inline
#define SH_DECLARE
#define SH_DEFINE
#include "lib/simplehash.h"

/*
 * process_equivalence
 * 	  给定子句包含可归并连接的操作符，且不是外连接过滤条件，
 * 	  因此其两侧在任何两者都可计算的位置都可视作相等；
 * 	  而且这种相等性还可以传递扩展。若适用，将此信息记录在
 * 	  EquivalenceClass 数据结构中。成功返回 true，否则返回 false
 * 	  （此时调用方应将该子句作为普通子句而非等价子句处理）。
 *
 * 在某些情况下，虽然无法将子句转换为 EquivalenceClass 信息，
 * 但仍可将其修改为比原形式更有用的形式。此时，*p_restrictinfo
 * 将被替换为新的 RestrictInfo，调用方应使用新对象继续处理。
 *
 * jdomain 是找到该子句所在的连接域（JoinDomain）。
 * 如 optimizer/README 所述，这会限制由 EquivalenceClass 推导出的
 * 结论的适用范围。
 *
 * 如果候选等价子句包含泄漏函数（leaky 函数）且 security_level 大于 0，
 * 我们会拒绝它。EC 求值规则要求我们在特定连接层级应用特定测试，
 * 无法容忍因 security_level 原因而延迟任何测试。通过拒绝可能需要
 * 安全延迟的候选子句，我们确保 EC 子句在应当应用时即可安全应用。
 *
 * 成功返回时，我们还会将子句的 left_ec/right_ec 字段初始化为指向
 * 代表它的 EquivalenceClass，从而节省后续查找开销。
 *
 * 注意：构造合并后的 EquivalenceClass 是标准的并查集（UNION-FIND）问题，
 * 存在比简单链表更优的数据结构。如果这段代码日后成为性能瓶颈，
 * 可以对其加速——但就目前而言，简单就是美。
 *
 * 注意：此函数仅在规划器启动阶段调用，不在 GEQO 探索期间调用，
 * 因此无需担心是否处于正确的内存上下文中。
 */
bool
process_equivalence(PlannerInfo *root,
					RestrictInfo **p_restrictinfo,
					JoinDomain *jdomain)
{
	RestrictInfo *restrictinfo = *p_restrictinfo;
	Expr	   *clause = restrictinfo->clause;
	Oid			opno,
				collation,
				item1_type,
				item2_type;
	Expr	   *item1;
	Expr	   *item2;
	Relids		item1_relids,
				item2_relids;
	List	   *opfamilies;
	EquivalenceClass *ec1,
			   *ec2;
	EquivalenceMember *em1,
			   *em2;
	ListCell   *lc1;
	int			ec2_idx;

	/* 不应已被标记为已生成等价类 */
	Assert(restrictinfo->left_ec == NULL);
	Assert(restrictinfo->right_ec == NULL);

	/* 若因安全考虑可能需要推迟求值，则拒绝 */
	if (restrictinfo->security_level > 0 && !restrictinfo->leakproof)
		return false;

	/* 从给定子句中提取信息 */
	Assert(is_opclause(clause));
	opno = ((OpExpr *) clause)->opno;
	collation = ((OpExpr *) clause)->inputcollid;
	item1 = (Expr *) get_leftop(clause);
	item2 = (Expr *) get_rightop(clause);
	item1_relids = restrictinfo->left_relids;
	item2_relids = restrictinfo->right_relids;

	/*
	 * 确保两个输入表达式都暴露所需的排序规则（它们的类型应该已经正确）；
	 * 参见 canonicalize_ec_expression 的注释。
	 */
	item1 = canonicalize_ec_expression(item1,
									   exprType((Node *) item1),
									   collation);
	item2 = canonicalize_ec_expression(item2,
									   exprType((Node *) item2),
									   collation);

	/*
	 * 形如 X=X 的子句无法转换为 EquivalenceClass。
	 * 否则我们要么得到单成员 EC（丢失了该子句曾经存在的信息），
	 * 要么构造出含重复成员的 EC（引发其他问题）。
	 */
	if (equal(item1, item2))
	{
		/*
		 * 如果操作符是严格（strict）的，则该子句可直接视作 "X IS NOT NULL"。
		 * （因为我们知道正在处理顶层 qual，可以忽略 FALSE 与 NULL 结果的区别。）
		 * 进行这一转换是值得的，因为相比 X=X，我们通常能获得准确得多的选择率估算。
		 *
		 * 如果操作符不是严格（strict）的，我们无法确定它对 NULL 的行为，
		 * 因此不要尝试优化它。
		 */
		set_opfuncid((OpExpr *) clause);
		if (func_strict(((OpExpr *) clause)->opfuncid))
		{
			NullTest   *ntest = makeNode(NullTest);

			ntest->arg = item1;
			ntest->nulltesttype = IS_NOT_NULL;
			ntest->argisrow = false;	/* 即使参数是复合类型也正确 */
			ntest->location = -1;

			*p_restrictinfo =
				make_restrictinfo(root,
								  (Expr *) ntest,
								  restrictinfo->is_pushed_down,
								  restrictinfo->has_clone,
								  restrictinfo->is_clone,
								  restrictinfo->pseudoconstant,
								  restrictinfo->security_level,
								  NULL,
								  restrictinfo->incompatible_relids,
								  restrictinfo->outer_relids);
		}
		return false;
	}

	/*
	 * 我们使用操作符的声明输入类型，而非输入表达式的 exprType()，
	 * 作为操作符族查找的名义数据类型。这假定 B-树操作符在注册时
	 * 其 amoplefttype 和 amoprighttype 始终等于其声明输入类型。
	 * 无论如何我们构造 EquivalenceMember 节点都需要这些信息，
	 * 而现在提取它们还可以利用类型比较来短路部分 equal() 测试。
	 */
	op_input_types(opno, &item1_type, &item2_type);

	opfamilies = restrictinfo->mergeopfamilies;

	/*
	 * 遍历现有的 EquivalenceClass，查找与 item1 和 item2 的匹配项。
	 * 可能出现以下结果：
	 *
	 * 1. 在同一个 EC 中找到两者。该等价关系已知，无需操作。
	 *
	 * 2. 在两个不同的 EC 中分别找到两者。将这两个 EC 合并。
	 *
	 * 3. 只找到其中一个。将另一个加入该 EC。
	 *
	 * 4. 两者均未找到。新建一个包含两个成员的 EC。
	 *
	 * 注意：由于所有 EC 均通过此过程或 get_eclass_for_sort_expr() 中
	 * 类似的搜索构造，我们不可能在多个现有非易失性（nonvolatile）EC 中
	 * 匹配到同一项。因此找到第一个匹配项时即可停止。
	 */
	ec1 = ec2 = NULL;
	em1 = em2 = NULL;
	ec2_idx = -1;
	foreach(lc1, root->eq_classes)
	{
		EquivalenceClass *cur_ec = (EquivalenceClass *) lfirst(lc1);
		ListCell   *lc2;

		/* 绝不匹配到易失性（volatile）EC */
		if (cur_ec->ec_has_volatile)
			continue;

		/*
		 * 排序规则必须匹配；先检查这一项，因为其代价比操作符族比较更低。
		 */
		if (collation != cur_ec->ec_collation)
			continue;

		/*
		 * "匹配" 要求 B-树操作符族集合匹配。此处使用 equal() 所带来的
		 * 影响参见 get_mergejoin_opfamilies() 的注释。
		 */
		if (!equal(opfamilies, cur_ec->ec_opfamilies))
			continue;

		/* 预期此时尚无任何子成员 */
		Assert(cur_ec->ec_childmembers == NULL);

		foreach(lc2, cur_ec->ec_members)
		{
			EquivalenceMember *cur_em = (EquivalenceMember *) lfirst(lc2);

			/* ec_members 中不应存在子成员 */
			Assert(!cur_em->em_is_child);

			/*
			 * 仅在同一个 JoinDomain 内匹配常量（参见 optimizer/README）。
			 */
			if (cur_em->em_is_const && cur_em->em_jdomain != jdomain)
				continue;

			if (!ec1 &&
				item1_type == cur_em->em_datatype &&
				equal(item1, cur_em->em_expr))
			{
				ec1 = cur_ec;
				em1 = cur_em;
				if (ec2)
					break;
			}

			if (!ec2 &&
				item2_type == cur_em->em_datatype &&
				equal(item2, cur_em->em_expr))
			{
				ec2 = cur_ec;
				ec2_idx = foreach_current_index(lc1);
				em2 = cur_em;
				if (ec1)
					break;
			}
		}

		if (ec1 && ec2)
			break;
	}

	/* 遍历完成，检查找到的结果 */

	if (ec1 && ec2)
	{
		/* 若为情形 1，除添加到 sources 外无需其他操作 */
		if (ec1 == ec2)
		{
			ec1->ec_sources = lappend(ec1->ec_sources, restrictinfo);
			ec1->ec_min_security = Min(ec1->ec_min_security,
									   restrictinfo->security_level);
			ec1->ec_max_security = Max(ec1->ec_max_security,
									   restrictinfo->security_level);
			/* 将 RI 标记为与此等价类关联 */
			restrictinfo->left_ec = ec1;
			restrictinfo->right_ec = ec1;
			/* 将 RI 标记为可用于这一对 EM */
			restrictinfo->left_em = em1;
			restrictinfo->right_em = em2;
			return true;
		}

		/*
		 * 情形 2：需要合并 ec1 和 ec2。EC 达到规范状态后绝不应发生这种情况；
		 * 否则，合并可能导致 PathKey 不再规范，并且移除 eq_classes 列表条目
		 * 会破坏关系的等价类索引。
		 */
		if (root->ec_merging_done)
			elog(ERROR, "too late to merge equivalence classes");

		/*
		 * 我们将 ec2 的成员加入 ec1，然后将 ec2 的 ec_merged 链接指向 ec1，
		 * 并从 eq_classes 列表中移除 ec2。我们不能直接删除 ec2，因为那可能
		 * 在现有的 PathKey 中留下悬空指针。我们将其保留并附上链接，
		 * 以便后续能找到合并后的 EC。
		 */
		ec1->ec_members = list_concat(ec1->ec_members, ec2->ec_members);
		ec1->ec_sources = list_concat(ec1->ec_sources, ec2->ec_sources);

		/*
		 * 将 ec2 的派生子句追加到 ec1->ec_derives_list，并在存在
		 * ec1->ec_derives_hash 时一并加入其中。
		 */
		ec_add_derived_clauses(ec1, ec2->ec_derives_list);
		ec1->ec_relids = bms_join(ec1->ec_relids, ec2->ec_relids);
		ec1->ec_has_const |= ec2->ec_has_const;
		/* 不可能需要设置 has_volatile */
		ec1->ec_min_security = Min(ec1->ec_min_security,
								   ec2->ec_min_security);
		ec1->ec_max_security = Max(ec1->ec_max_security,
								   ec2->ec_max_security);
		ec2->ec_merged = ec1;
		root->eq_classes = list_delete_nth_cell(root->eq_classes, ec2_idx);
		/* 仅用于避免调试时因悬空指针引起混淆： */
		ec2->ec_members = NIL;
		ec2->ec_sources = NIL;
		ec_clear_derived_clauses(ec2);
		ec2->ec_relids = NULL;
		ec1->ec_sources = lappend(ec1->ec_sources, restrictinfo);
		ec1->ec_min_security = Min(ec1->ec_min_security,
								   restrictinfo->security_level);
		ec1->ec_max_security = Max(ec1->ec_max_security,
								   restrictinfo->security_level);
		/* 将 RI 标记为与此等价类关联 */
		restrictinfo->left_ec = ec1;
		restrictinfo->right_ec = ec1;
		/* 将 RI 标记为可用于这一对 EM */
		restrictinfo->left_em = em1;
		restrictinfo->right_em = em2;
	}
	else if (ec1)
	{
		/* 情形 3：将 item2 加入 ec1 */
		em2 = add_eq_member(ec1, item2, item2_relids,
							jdomain, item2_type);
		ec1->ec_sources = lappend(ec1->ec_sources, restrictinfo);
		ec1->ec_min_security = Min(ec1->ec_min_security,
								   restrictinfo->security_level);
		ec1->ec_max_security = Max(ec1->ec_max_security,
								   restrictinfo->security_level);
		/* 将 RI 标记为与此等价类关联 */
		restrictinfo->left_ec = ec1;
		restrictinfo->right_ec = ec1;
		/* 将 RI 标记为可用于这一对 EM */
		restrictinfo->left_em = em1;
		restrictinfo->right_em = em2;
	}
	else if (ec2)
	{
		/* 情形 3：将 item1 加入 ec2 */
		em1 = add_eq_member(ec2, item1, item1_relids,
							jdomain, item1_type);
		ec2->ec_sources = lappend(ec2->ec_sources, restrictinfo);
		ec2->ec_min_security = Min(ec2->ec_min_security,
								   restrictinfo->security_level);
		ec2->ec_max_security = Max(ec2->ec_max_security,
								   restrictinfo->security_level);
		/* 将 RI 标记为与此等价类关联 */
		restrictinfo->left_ec = ec2;
		restrictinfo->right_ec = ec2;
		/* 将 RI 标记为可用于这一对 EM */
		restrictinfo->left_em = em1;
		restrictinfo->right_em = em2;
	}
	else
	{
		/* 情形 4：新建一个包含两个成员的 EC */
		EquivalenceClass *ec = makeNode(EquivalenceClass);

		ec->ec_opfamilies = opfamilies;
		ec->ec_collation = collation;
		ec->ec_childmembers_size = 0;
		ec->ec_members = NIL;
		ec->ec_childmembers = NULL;
		ec->ec_sources = list_make1(restrictinfo);
		ec->ec_derives_list = NIL;
		ec->ec_derives_hash = NULL;
		ec->ec_relids = NULL;
		ec->ec_has_const = false;
		ec->ec_has_volatile = false;
		ec->ec_broken = false;
		ec->ec_sortref = 0;
		ec->ec_min_security = restrictinfo->security_level;
		ec->ec_max_security = restrictinfo->security_level;
		ec->ec_merged = NULL;
		em1 = add_eq_member(ec, item1, item1_relids,
							jdomain, item1_type);
		em2 = add_eq_member(ec, item2, item2_relids,
							jdomain, item2_type);

		root->eq_classes = lappend(root->eq_classes, ec);

		/* 将 RI 标记为与此等价类关联 */
		restrictinfo->left_ec = ec;
		restrictinfo->right_ec = ec;
		/* 将 RI 标记为可用于这一对 EM */
		restrictinfo->left_em = em1;
		restrictinfo->right_em = em2;
	}

	return true;
}

/*
 * canonicalize_ec_expression
 *
 * 此函数确保表达式暴露预期的类型和排序规则，从而使其与其他
 * 应当 equal() 的等价类表达式确实相等。
 *
 * 数据类型的规则是：暴露类型应与作为该 EC 操作符族中操作符输入时
 * 的类型一致；这通常是操作符的声明输入类型，但在多态操作符情形下
 * 不需要重新标注（对比 parse_coerce.c 的行为）。来自过滤条件的表达式
 * 通常已经具有正确类型，但来自索引键的表达式可能没有（因为它们在
 * pg_index 中不带显式 RelabelType 表示），排序表达式也存在同样问题
 * （因为解析器同样不严格地为它们添加 RelabelType）。此类情形与
 * 实际操作符是二进制兼容的，因此添加一个 RelabelType 即可。
 *
 * 此外，表达式的暴露排序规则必须与 EC 的排序规则匹配。这很重要，
 * 因为在类似 "foo < bar COLLATE baz" 的比较中，解析器返回时
 * 只有一个表达式具有正确的暴露排序规则。强制两者都拥有该排序规则
 * 可确保此类结构的所有变体写法表现一致。同样，我们可以挂载一个
 * RelabelType 来强制设置正确的暴露排序规则。（在 EC 成员中完全不标注
 * 排序规则或许也行得通，但这有风险，因为系统的某些部分期望
 * exprCollation() 对排序键返回正确结果。）
 */
Expr *
canonicalize_ec_expression(Expr *expr, Oid req_type, Oid req_collation)
{
	Oid			expr_type = exprType((Node *) expr);

	/*
	 * 对于输入类型为多态的操作符类，直接保持相同的暴露类型。
	 * 为此目的，RECORD 操作符类的行为类似于多态类型操作符类。
	 */
	if (IsPolymorphicType(req_type) || req_type == RECORDOID)
		req_type = expr_type;

	/*
	 * 如果表达式已经暴露了正确的类型和排序规则，则无需操作。
	 */
	if (expr_type != req_type ||
		exprCollation((Node *) expr) != req_collation)
	{
		/*
		 * 如果必须更改表达式的类型，则将 typmod 设为 -1，因为新类型可能
		 * 不具有相同的 typmod 解释。若仅需更改排序规则，则保留暴露的 typmod。
		 */
		int32		req_typmod;

		if (expr_type != req_type)
			req_typmod = -1;
		else
			req_typmod = exprTypmod((Node *) expr);

		/*
		 * 使用 applyRelabelType 以保留常量平坦性（const-flatness）。
		 * 这很重要，因为 eval_const_expressions 已经执行完毕。
		 */
		expr = (Expr *) applyRelabelType((Node *) expr,
										 req_type, req_typmod, req_collation,
										 COERCE_IMPLICIT_CAST, -1, false);
	}

	return expr;
}

/*
 * make_eq_member
 * 		构建一个新的 EquivalenceMember，但不将其加入 EC。
 * 		如果 "parent" 为 NULL，则结果为父成员，否则为子成员。
 */
static EquivalenceMember *
make_eq_member(EquivalenceClass *ec, Expr *expr, Relids relids,
			   JoinDomain *jdomain, EquivalenceMember *parent, Oid datatype)
{
	EquivalenceMember *em = makeNode(EquivalenceMember);

	em->em_expr = expr;
	em->em_relids = relids;
	em->em_is_const = false;
	em->em_is_child = (parent != NULL);
	em->em_datatype = datatype;
	em->em_jdomain = jdomain;
	em->em_parent = parent;

	if (bms_is_empty(relids))
	{
		/*
		 * 不含 Var，假定它是一个伪常量。这对于 process_equivalence() 生成的
		 * 条目是正确的，因为 WHERE 子句不能包含聚合函数或集合返回函数（SRF），
		 * 而且在调用 process_equivalence() 之前已检查过非易失性。
		 * 但 get_eclass_for_sort_expr() 必须做更多检查。我们把检查放在那里
		 * 而不是这里，以节省等价类情形的开销。
		 */
		Assert(!parent);
		em->em_is_const = true;
		ec->ec_has_const = true;
		/* 它不可能影响 ec_relids */
	}

	return em;
}

/*
 * add_eq_member - 构建一个新的非子 EquivalenceMember 并将其加入 "ec"。
 */
static EquivalenceMember *
add_eq_member(EquivalenceClass *ec, Expr *expr, Relids relids,
			  JoinDomain *jdomain, Oid datatype)
{
	EquivalenceMember *em = make_eq_member(ec, expr, relids, jdomain,
										   NULL, datatype);

	/* 加入成员列表 */
	ec->ec_members = lappend(ec->ec_members, em);

	/* 记录父成员的 relids */
	ec->ec_relids = bms_add_members(ec->ec_relids, relids);

	return em;
}

/*
 * add_child_eq_member
 * 		创建一个 em_is_child=true 的 EquivalenceMember 并将其加入 "ec"。
 *
 * "root" 是 "ec" 所属的 PlannerInfo。
 * "ec" 是要添加子成员的 EquivalenceClass。
 * "ec_index" 是 "ec" 在 root->eq_classes 中的索引；如果无需维护
 * RelOptInfo.eclass_indexes，则为 -1。
 * "expr" 是新成员的 em_expr。
 * "relids" 是新成员的 "em_relids"。
 * "jdomain" 是新成员的 "em_jdomain"。
 * "parent_em" 是待创建子成员的父成员。
 * "datatype" 是新成员的 em_datatype。
 * "child_relid" 定义将该成员添加到 ec_childmembers 的哪个元素中。
 * 这通常是 RELOPT_OTHER_MEMBER_REL，但对于集合操作，可以是代表集合操作子关系的
 * RELOPT_BASEREL。
 */
static EquivalenceMember *
add_child_eq_member(PlannerInfo *root, EquivalenceClass *ec, int ec_index,
					Expr *expr, Relids relids, JoinDomain *jdomain,
					EquivalenceMember *parent_em, Oid datatype,
					Index child_relid)
{
	EquivalenceMember *em;

	Assert(parent_em != NULL);

	/*
	 * 分配用于存储子成员的数组（一个按 relid 索引的 List 数组），
	 * 或者在必要时扩展现有数组。
	 */
	if (unlikely(ec->ec_childmembers_size < root->simple_rel_array_size))
	{
		if (ec->ec_childmembers == NULL)
			ec->ec_childmembers = palloc0_array(List *, root->simple_rel_array_size);
		else
			ec->ec_childmembers = repalloc0_array(ec->ec_childmembers, List *,
												  ec->ec_childmembers_size,
												  root->simple_rel_array_size);

		ec->ec_childmembers_size = root->simple_rel_array_size;
	}

	em = make_eq_member(ec, expr, relids, jdomain, parent_em, datatype);

	/* 将成员添加到给定 child_relid 对应的 ec_childmembers List 中 */
	ec->ec_childmembers[child_relid] = lappend(ec->ec_childmembers[child_relid], em);

	/* 为子关系记录此 EC 索引 */
	if (ec_index >= 0)
	{
		RelOptInfo *child_rel = root->simple_rel_array[child_relid];

		child_rel->eclass_indexes =
			bms_add_member(child_rel->eclass_indexes, ec_index);
	}

	return em;
}


/*
 * get_eclass_for_sort_expr
 * 	  给定一个表达式以及操作符族/排序规则信息，查找它所属的现有
 * 	  等价类；若不存在，则按需为其构造一个新的单成员 EquivalenceClass。
 *
 * sortref 是来源 SortGroupClause 的 SortGroupRef（若有），否则为 0。
 * （如果表达式是易失性的，它绝不应为 0！）
 *
 * 如果 rel 不为 NULL，它标识我们正在为其考虑路径的特定关系，
 * 并表明可以考虑该关系的子 EC 成员。否则忽略子成员。
 * （注意：由于子 EC 成员不保证唯一，非 NULL 值意味着可能有多个 EC
 * 匹配该表达式；此时返回哪一个取决于顺序。这有点烦人，但仅发生在边角情形，
 * 因此目前我们仅返回第一个匹配项。另参见
 * generate_implied_equalities_for_column 和 match_pathkeys_to_index。）
 *
 * 如果 create_it 为 true，则在没有匹配项时构造新的 EquivalenceClass。
 * 如果 create_it 为 false，则在没有匹配项时直接返回 NULL。
 *
 * 此函数在 EquivalenceClass 合并前后均可安全使用；因为它从不触发合并，
 * 不会使任何现有 EC 或 PathKey 失效。不过，在路径生成开始后添加的 EC
 * 作用有限，因此通常最好事先创建它们。
 *
 * 注意：操作符族的选择必须与 process_equivalence() 的方式保持一致，
 * 即由可归并连接的等值操作符生成。否则我们可能无法检测到有效等价关系，
 * 从而生成较差（但并非不正确）的计划。
 */
EquivalenceClass *
get_eclass_for_sort_expr(PlannerInfo *root,
						 Expr *expr,
						 List *opfamilies,
						 Oid opcintype,
						 Oid collation,
						 Index sortref,
						 Relids rel,
						 bool create_it)
{
	JoinDomain *jdomain;
	Relids		expr_relids;
	EquivalenceClass *newec;
	EquivalenceMember *newem;
	ListCell   *lc1;
	MemoryContext oldcontext;

	/*
	 * 确保表达式暴露正确的类型和排序规则。
	 */
	expr = canonicalize_ec_expression(expr, opcintype, collation);

	/*
	 * 由于 SortGroupClause 节点是顶层表达式（GROUP BY、ORDER BY 等），
	 * 可以假定它们属于顶层 JoinDomain。
	 */
	jdomain = linitial_node(JoinDomain, root->join_domains);

	/*
	 * 遍历现有的 EquivalenceClass 查找匹配项
	 */
	foreach(lc1, root->eq_classes)
	{
		EquivalenceClass *cur_ec = (EquivalenceClass *) lfirst(lc1);
		EquivalenceMemberIterator it;
		EquivalenceMember *cur_em;

		/*
		 * 绝不匹配到易失性（volatile）EC，除非我们正在查看同一易失性
		 * SortGroupClause 的另一处引用。
		 */
		if (cur_ec->ec_has_volatile &&
			(sortref == 0 || sortref != cur_ec->ec_sortref))
			continue;

		if (collation != cur_ec->ec_collation)
			continue;
		if (!equal(opfamilies, cur_ec->ec_opfamilies))
			continue;

		setup_eclass_member_iterator(&it, cur_ec, rel);
		while ((cur_em = eclass_member_iterator_next(&it)) != NULL)
		{
			/*
			 * 忽略子成员，除非它们匹配本次请求。
			 */
			if (cur_em->em_is_child &&
				!bms_equal(cur_em->em_relids, rel))
				continue;

			/*
			 * 仅在同一个 JoinDomain 内匹配常量（参见 optimizer/README）。
			 */
			if (cur_em->em_is_const && cur_em->em_jdomain != jdomain)
				continue;

			if (opcintype == cur_em->em_datatype &&
				equal(expr, cur_em->em_expr))
				return cur_ec;	/* Match! */
		}
	}

	/* 未找到匹配项；调用方是否需要返回 NULL？ */
	if (!create_it)
		return NULL;

	/*
	 * 好的，构造一个新的单成员 EC
	 *
	 * 此处必须确保在正确的内存上下文中构造该 EC。
	 */
	oldcontext = MemoryContextSwitchTo(root->planner_cxt);

	newec = makeNode(EquivalenceClass);
	newec->ec_opfamilies = list_copy(opfamilies);
	newec->ec_collation = collation;
	newec->ec_childmembers_size = 0;
	newec->ec_members = NIL;
	newec->ec_childmembers = NULL;
	newec->ec_sources = NIL;
	newec->ec_derives_list = NIL;
	newec->ec_derives_hash = NULL;
	newec->ec_relids = NULL;
	newec->ec_has_const = false;
	newec->ec_has_volatile = contain_volatile_functions((Node *) expr);
	newec->ec_broken = false;
	newec->ec_sortref = sortref;
	newec->ec_min_security = UINT_MAX;
	newec->ec_max_security = 0;
	newec->ec_merged = NULL;

	if (newec->ec_has_volatile && sortref == 0) /* 不应发生 */
		elog(ERROR, "volatile EquivalenceClass has no sortref");

	/*
	 * 获取表达式中出现的精确 relid 集合。
	 */
	expr_relids = pull_varnos(root, (Node *) expr);

	newem = add_eq_member(newec, copyObject(expr), expr_relids,
						  jdomain, opcintype);

	/*
	 * add_eq_member 不会检查易失函数、集合返回函数、聚合函数或窗口函数，
	 * 但这些都可能出现在排序表达式中；因此必须检查其 const 标记是否正确。
	 */
	if (newec->ec_has_const)
	{
		if (newec->ec_has_volatile ||
			expression_returns_set((Node *) expr) ||
			contain_agg_clause((Node *) expr) ||
			contain_window_function((Node *) expr))
		{
			newec->ec_has_const = false;
			newem->em_is_const = false;
		}
	}

	root->eq_classes = lappend(root->eq_classes, newec);

	/*
	 * 如果 EC 合并已完成，我们必须收尾：将新 EC 加入其所提及关系的
	 * eclass_indexes 中。
	 */
	if (root->ec_merging_done)
	{
		int			ec_index = list_length(root->eq_classes) - 1;
		int			i = -1;

		while ((i = bms_next_member(newec->ec_relids, i)) > 0)
		{
			RelOptInfo *rel = root->simple_rel_array[i];

			/* 忽略 RTE_GROUP RTE */
			if (i == root->group_rtindex)
				continue;

			if (rel == NULL)	/* 必须是外连接 */
			{
				Assert(bms_is_member(i, root->outer_join_rels));
				continue;
			}

			Assert(rel->reloptkind == RELOPT_BASEREL);

			rel->eclass_indexes = bms_add_member(rel->eclass_indexes,
												 ec_index);
		}
	}

	MemoryContextSwitchTo(oldcontext);

	return newec;
}

/*
 * find_ec_member_matching_expr
 * 		查找匹配给定 expr 的 EquivalenceClass 成员（若有）；
 * 		若无匹配则返回 NULL。
 *
 * "匹配" 定义为 "剥离 RelabelType 后 equal"。
 * 这用于识别排序表达式，对于某些涉及二进制兼容排序操作符的情形，
 * 需要允许二进制兼容的重新标注（relabeling）。
 *
 * 除非子 EC 成员属于给定的 "relids"，否则予以忽略。
 */
EquivalenceMember *
find_ec_member_matching_expr(EquivalenceClass *ec,
							 Expr *expr,
							 Relids relids)
{
	EquivalenceMemberIterator it;
	EquivalenceMember *em;

	/* 忽略两端的二进制兼容重新标注 */
	while (expr && IsA(expr, RelabelType))
		expr = ((RelabelType *) expr)->arg;

	setup_eclass_member_iterator(&it, ec, relids);
	while ((em = eclass_member_iterator_next(&it)) != NULL)
	{
		Expr	   *emexpr;

		/*
		 * 我们不应尝试按包含常量的等价类进行排序，
		 * 因此无需继续考虑此类情形。
		 */
		if (em->em_is_const)
			continue;

		/*
		 * 忽略子成员，除非它们属于所请求的关系。
		 */
		if (em->em_is_child &&
			!bms_is_subset(em->em_relids, relids))
			continue;

		/*
		 * 如果剥离重新标注后为同一表达式，则匹配。
		 */
		emexpr = em->em_expr;
		while (emexpr && IsA(emexpr, RelabelType))
			emexpr = ((RelabelType *) emexpr)->arg;

		if (equal(emexpr, expr))
			return em;
	}

	return NULL;
}

/*
 * find_computable_ec_member
 * 		查找可由 "exprs" 中出现的表达式计算出的 EquivalenceClass 成员；
 * 		若无匹配则返回 NULL。
 *
 * "exprs" 可以是裸表达式树列表，也可以是 TargetEntry 节点列表。
 * 通常它包含 Var，可能还有 Aggref 和 WindowFunc；不过，在考虑 appendrel
 * 成员时，列表可能包含任意表达式。如果某个 EC 成员所需的全部 Var、
 * PlaceHolderVar、Aggref 和 WindowFunc 都出现在 "exprs" 中，
 * 我们就认为该 EC 成员是可计算的。
 *
 * 这一定义存在一些微妙之处：例如，如果 EC 成员是 Var_A + 1，
 * 而 "exprs" 中是 Var_A + 2，它仍然是可计算的。这是因为在最终计划树中，
 * EC 成员的表达式将作为当前由 "exprs" 表示的同一计划节点目标列表的一部分来计算。
 * 因此如果现有 tlist 成员能获得 Var_A，那么在 EC 表达式中使用它也必定可行。
 *
 * 与 find_ec_member_matching_expr 不同，此处不对二进制兼容的重新标注做特殊处理。
 * 这是有意的：如果我们必须以此方式计算表达式，setrefs.c 会要求 Var 与
 * 源 tlist 精确匹配。
 *
 * 除非子 EC 成员属于给定的 "relids"，否则予以忽略。
 * 此外，如果设置了 "require_parallel_safe"，也会忽略非并行安全的表达式。
 *
 * 注意：某些调用方出于表示方便会传入 root == NULL。
 * 当 require_parallel_safe 为 false 时这是允许的。
 */
EquivalenceMember *
find_computable_ec_member(PlannerInfo *root,
						  EquivalenceClass *ec,
						  List *exprs,
						  Relids relids,
						  bool require_parallel_safe)
{
	List	   *exprvars;
	EquivalenceMemberIterator it;
	EquivalenceMember *em;

	/*
	 * 提取 "exprs" 中出现的 Var 和类 Var（quasi-Var）节点。
	 * 在典型的非 appendrel 情形下，这只是同一列表的另一种表示。
	 * 不过，它确实消除了普通表达式列表与 TargetEntry 列表之间的差异。
	 */
	exprvars = pull_var_clause((Node *) exprs,
							   PVC_INCLUDE_AGGREGATES |
							   PVC_INCLUDE_WINDOWFUNCS |
							   PVC_INCLUDE_PLACEHOLDERS);

	setup_eclass_member_iterator(&it, ec, relids);
	while ((em = eclass_member_iterator_next(&it)) != NULL)
	{
		List	   *emvars;
		ListCell   *lc2;

		/*
		 * 我们不应尝试按包含常量的等价类进行排序，
		 * 因此无需继续考虑此类情形。
		 */
		if (em->em_is_const)
			continue;

		/*
		 * 忽略子成员，除非它们属于所请求的关系。
		 */
		if (em->em_is_child &&
			!bms_is_subset(em->em_relids, relids))
			continue;

		/*
		 * 如果所有 Var 和类 Var 都出现在 "exprs" 中，则匹配。
		 */
		emvars = pull_var_clause((Node *) em->em_expr,
								 PVC_INCLUDE_AGGREGATES |
								 PVC_INCLUDE_WINDOWFUNCS |
								 PVC_INCLUDE_PLACEHOLDERS);
		foreach(lc2, emvars)
		{
			if (!list_member(exprvars, lfirst(lc2)))
				break;
		}
		list_free(emvars);
		if (lc2)
			continue;			/* 遇到了不可用的 Var */

		/*
		 * 如果调用方要求，拒绝非并行安全的表达式。
		 * 我们将此检查放在最后，因为它的开销相当大。
		 */
		if (require_parallel_safe &&
			!is_parallel_safe(root, (Node *) em->em_expr))
			continue;

		return em;				/* 找到可用表达式 */
	}

	return NULL;
}

/*
 * relation_can_be_sorted_early
 * 		该关系能否在最终输出步骤之前按此 EC 排序？
 *
 * 要成功，我们必须找到一个 EC 成员，使 prepare_sort_from_pathkeys 知道
 * 如何以该关系的 reltarget 为输入进行排序。由于所要求的排序将在计划的
 * 扫描/连接部分 "提前" 完成，因此还有几项额外约束。
 * 此外，如果设置了 "require_parallel_safe"，还会忽略非并行安全的表达式。
 *
 * 将来也许会希望返回所识别出的 EquivalenceMember，
 * 但目前调用方只关心是否存在这样的成员。
 */
bool
relation_can_be_sorted_early(PlannerInfo *root, RelOptInfo *rel,
							 EquivalenceClass *ec, bool require_parallel_safe)
{
	PathTarget *target = rel->reltarget;
	EquivalenceMember *em;
	ListCell   *lc;

	/*
	 * 立即拒绝易失性（volatile）EC；此类排序必须始终推迟。
	 */
	if (ec->ec_has_volatile)
		return false;

	/*
	 * 尝试查找直接匹配某个 reltarget 成员的 EM。
	 */
	foreach(lc, target->exprs)
	{
		Expr	   *targetexpr = (Expr *) lfirst(lc);

		em = find_ec_member_matching_expr(ec, targetexpr, rel->relids);
		if (!em)
			continue;

		/*
		 * 拒绝涉及集合返回函数（SRF）的表达式，因为它们也无法提前计算。
		 * （注意：此测试和下一项测试实际上都在检查 targetexpr 的属性，
		 * 因此无需考虑是否有其他 EC 成员更合适。）
		 */
		if (expression_returns_set((Node *) em->em_expr))
			continue;

		/*
		 * 如果调用方要求，拒绝非并行安全的表达式。
		 * 我们将此检查放在最后，因为它的开销相当大。
		 */
		if (require_parallel_safe &&
			!is_parallel_safe(root, (Node *) em->em_expr))
			continue;

		return true;
	}

	/*
	 * 尝试查找可由 reltarget 计算出的表达式。
	 */
	em = find_computable_ec_member(root, ec, target->exprs, rel->relids,
								   require_parallel_safe);
	if (!em)
		return false;

	/*
	 * 拒绝涉及集合返回函数（SRF）的表达式，因为它们也无法提前计算。
	 * （这种情况下无需查找另一个 EC 成员；因为 SRF 不能出现在 WHERE 中，
	 * 它们不可能属于多成员 EC。）
	 */
	if (expression_returns_set((Node *) em->em_expr))
		return false;

	return true;
}

/*
 * generate_base_implied_equalities
 * 	  生成可从等价类推导出的所有约束子句。
 *
 * 当 EC 包含伪常量时，我们的策略是为其他每个成员（包括其他常量）
 * 生成 "member = const1" 子句，其中 const1 是第一个常量成员。
 * 如果能做到这一点，我们就不需要任何 "var = var" 比较，
 * 因为已经成功地在各 Var 的产生处约束了它们。
 * 如果由于缺少跨类型操作符而无法生成其中任何子句，
 * 我们就回退到下文所述的 "ec_broken" 策略。
 * （XXX 如果存在多个不同类型的常量，或许从不同的常量成员出发
 * 可以成功生成所有必需的子句；但这似乎是一个过于牵强的边角情形，
 * 不值得为此花费大量开销。）
 *
 * 对于不含伪常量的 EC，我们为属于同一基表关系的每对成员生成派生子句
 * "member1 = member2"（实际上，如果同一基表关系有超过两个成员，
 * 只需生成足以将它们彼此连通的子句）。这提供了递归的基础情形：
 * 基表关系扫描输出的每一行都将约束该 EC 中所有可计算的成员相等。
 * 随着每个连接路径的形成，我们将动态添加额外的派生子句来维持这一不变式
 * （参见 generate_join_implied_equalities）。
 *
 * 如果 EC 使用的操作符族未提供完整的跨类型等值操作符集合，
 * 我们可能会无法生成维持不变式所需的子句。（例如：给定
 * "WHERE a.x = b.y AND b.y = a.z"，若无法生成作为 A 上约束子句的
 * "a.x = a.z"，该方案就会失效。）此时我们将 EC 标记为 "ec_broken"，
 * 并回退到在适当时候重新输出其原始来源 RestrictInfo。
 * 我们不会尝试撤回已从该损坏 EC 生成的派生子句，因此由于冗余子句
 * 导致选择率估算不佳，生成的计划可能较差。但正确解决方案是修复操作符族...
 *
 * 此函数派生的等值子句会传递给 process_implied_equality（位于 plan/initsplan.c），
 * 以插入 RestrictInfo 数据结构中。注意，此函数必须在过滤条件的初始扫描之后、
 * Path 构造开始之前调用。
 *
 * 此处我们不尝试避免生成重复的 RestrictInfo：不会在 EC 中现有的来源子句
 * 或派生子句中搜索匹配项。这样做似乎并不值得。
 */
void
generate_base_implied_equalities(PlannerInfo *root)
{
	int			ec_index;
	ListCell   *lc;

	/*
	 * 至此，我们已经完成对查询中等价关系信息的吸收，因此不应再发生
	 * EC 合并，eq_classes 列表中保留的 EC 可视为规范（canonical）形式。
	 * （但注意，仍可能通过 get_eclass_for_sort_expr() 添加新的单成员 EC。）
	 */
	root->ec_merging_done = true;

	ec_index = 0;
	foreach(lc, root->eq_classes)
	{
		EquivalenceClass *ec = (EquivalenceClass *) lfirst(lc);
		bool		can_generate_joinclause = false;
		int			i;

		Assert(ec->ec_merged == NULL);	/* 否则不应出现在列表中 */
		Assert(!ec->ec_broken); /* 至少目前还不会... */

		/*
		 * 生成作为约束子句的隐含等式。
		 * 单成员 EC 无论在此处还是在连接层都不会产生任何推导。
		 */
		if (list_length(ec->ec_members) > 1)
		{
			if (ec->ec_has_const)
				generate_base_implied_equalities_const(root, ec);
			else
				generate_base_implied_equalities_no_const(root, ec);

			/* 若无法生成必需的派生子句，则执行恢复 */
			if (ec->ec_broken)
				generate_base_implied_equalities_broken(root, ec);

			/* 检测此 EC 是否可能生成连接子句 */
			can_generate_joinclause =
				(bms_membership(ec->ec_relids) == BMS_MULTIPLE);
		}

		/*
		 * 用提及每个基表关系的所有等价类在 eq_classes 中的索引来标记这些基表关系
		 * （此时它们应该都已存在）。这使我们在后续查找中免于搜索。
		 * 顺便还可以标记存在待处理等价类连接的基表关系；
		 * 这是 has_relevant_eclass_joinclause() 的低开销版本。
		 */
		i = -1;
		while ((i = bms_next_member(ec->ec_relids, i)) > 0)
		{
			RelOptInfo *rel = root->simple_rel_array[i];

			/* 忽略 RTE_GROUP RTE */
			if (i == root->group_rtindex)
				continue;

			if (rel == NULL)	/* 必须是外连接 */
			{
				Assert(bms_is_member(i, root->outer_join_rels));
				continue;
			}

			Assert(rel->reloptkind == RELOPT_BASEREL);

			rel->eclass_indexes = bms_add_member(rel->eclass_indexes,
												 ec_index);

			if (can_generate_joinclause)
				rel->has_eclass_joins = true;
		}

		ec_index++;
	}
}

/*
 * EC 包含伪常量时的 generate_base_implied_equalities
 */
static void
generate_base_implied_equalities_const(PlannerInfo *root,
									   EquivalenceClass *ec)
{
	EquivalenceMember *const_em = NULL;
	ListCell   *lc;

	/*
	 * 在仅有一个 "var = const" 子句的平凡情形下，直接将原子句推回
	 * 主规划器机制。换种方式处理没有任何好处，还能省去重新构造和重新分析
	 * 一个与原等值子句完全等价的新子句的开销。
	 */
	if (list_length(ec->ec_members) == 2 &&
		list_length(ec->ec_sources) == 1)
	{
		RestrictInfo *restrictinfo = (RestrictInfo *) linitial(ec->ec_sources);

		distribute_restrictinfo_to_rels(root, restrictinfo);
		return;
	}

	/* 预期此时尚无任何子成员 */
	Assert(ec->ec_childmembers == NULL);

	/*
	 * 寻找要使用的常量成员。相比伪常量（如 Param），我们更倾向于使用
	 * 真正的常量，因为约束排除机制可能根据生成的 "var = const" 等式
	 * 排除关系，而 "var = param" 对此不起作用。
	 */
	foreach(lc, ec->ec_members)
	{
		EquivalenceMember *cur_em = (EquivalenceMember *) lfirst(lc);

		if (cur_em->em_is_const)
		{
			const_em = cur_em;
			if (IsA(cur_em->em_expr, Const))
				break;
		}
	}
	Assert(const_em != NULL);

	/* 针对其他每个成员生成派生等式 */
	foreach(lc, ec->ec_members)
	{
		EquivalenceMember *cur_em = (EquivalenceMember *) lfirst(lc);
		Oid			eq_op;
		RestrictInfo *rinfo;

		/* ec_members 中不应存在子成员 */
		Assert(!cur_em->em_is_child);
		if (cur_em == const_em)
			continue;
		eq_op = select_equality_operator(ec,
										 cur_em->em_datatype,
										 const_em->em_datatype);
		if (!OidIsValid(eq_op))
		{
			/* failed... */
			ec->ec_broken = true;
			break;
		}

		/*
		 * 使用常量的 em_jdomain 作为 qualscope，以便当生成的子句不含变量
		 * （即两个 EM 都是常量）时，它将在连接域层级上强制执行。
		 */
		rinfo = process_implied_equality(root, eq_op, ec->ec_collation,
										 cur_em->em_expr, const_em->em_expr,
										 const_em->em_jdomain->jd_relids,
										 ec->ec_min_security,
										 cur_em->em_is_const);

		/*
		 * 如果子句未退化为常量，则填入可归并连接子句的正确标记，
		 * 并将其保存为派生子句。（我们不会直接复用此类子句，
		 * 但后续的选择率估算可能会查阅它们。注意，派生子句的这一用途
		 * 与其用于连接子句的用途不重叠，因为我们从不从 ec_has_const 等价类
		 * 生成连接子句。）
		 */
		if (rinfo && rinfo->mergeopfamilies)
		{
			/* 它并非冗余，因此不要设置 parent_ec */
			rinfo->left_ec = rinfo->right_ec = ec;
			rinfo->left_em = cur_em;
			rinfo->right_em = const_em;
			ec_add_derived_clause(ec, rinfo);
		}
	}
}

/*
 * EC 不含伪常量时的 generate_base_implied_equalities
 */
static void
generate_base_implied_equalities_no_const(PlannerInfo *root,
										  EquivalenceClass *ec)
{
	EquivalenceMember **prev_ems;
	ListCell   *lc;

	/*
	 * 我们遍历一次 EC 成员，并跟踪每个基表关系最近见到的成员。
	 * 当看到同一基表关系的另一个成员时，生成 "prev_em = cur_em"。
	 * 这产生的派生子句数量最少，但有可能在某种顺序下失败，而另一种顺序却能成功。
	 * XXX FIXME：改用类似构造合并 EC 的并查集（UNION-FIND）算法。
	 * （对每个关系使用链表的链表。）
	 */
	prev_ems = (EquivalenceMember **)
		palloc0(root->simple_rel_array_size * sizeof(EquivalenceMember *));

	/* 预期此时尚无任何子成员 */
	Assert(ec->ec_childmembers == NULL);

	foreach(lc, ec->ec_members)
	{
		EquivalenceMember *cur_em = (EquivalenceMember *) lfirst(lc);
		int			relid;

		/* ec_members 中不应存在子成员 */
		Assert(!cur_em->em_is_child);

		if (!bms_get_singleton_member(cur_em->em_relids, &relid))
			continue;
		Assert(relid < root->simple_rel_array_size);

		if (prev_ems[relid] != NULL)
		{
			EquivalenceMember *prev_em = prev_ems[relid];
			Oid			eq_op;
			RestrictInfo *rinfo;

			eq_op = select_equality_operator(ec,
											 prev_em->em_datatype,
											 cur_em->em_datatype);
			if (!OidIsValid(eq_op))
			{
				/* failed... */
				ec->ec_broken = true;
				break;
			}

			/*
			 * 表达式不是常量，因此传入的 qualscope 绝不会用于放置生成的子句。
			 * 只需确保它覆盖两个表达式即可，em_relids 应当能满足这一点。
			 */
			rinfo = process_implied_equality(root, eq_op, ec->ec_collation,
											 prev_em->em_expr, cur_em->em_expr,
											 cur_em->em_relids,
											 ec->ec_min_security,
											 false);

			/*
			 * 如果子句未退化为常量，则填入可归并连接子句的正确标记。
			 * 我们不将其记录为派生子句，因为目前无需重新查找此类子句，
			 * 也不希望用非连接子句使派生子句集合变得杂乱。
			 */
			if (rinfo && rinfo->mergeopfamilies)
			{
				/* 它并非冗余，因此不要设置 parent_ec */
				rinfo->left_ec = rinfo->right_ec = ec;
				rinfo->left_em = prev_em;
				rinfo->right_em = cur_em;
			}
		}
		prev_ems[relid] = cur_em;
	}

	pfree(prev_ems);

	/*
	 * 我们还必须确保成员子句中使用的所有 Var 在我们可能尝试引用它们的
	 * 任何连接节点处都可用。目前我们强制让所有 Var 在该等价类的所有连接节点处
	 * 都可用。也许可以通过预先分析更倾向连接哪些成员来改进，
	 * 但这并不比 8.3 之前代码的行为更差。
	 */
	foreach(lc, ec->ec_members)
	{
		EquivalenceMember *cur_em = (EquivalenceMember *) lfirst(lc);
		List	   *vars = pull_var_clause((Node *) cur_em->em_expr,
										   PVC_RECURSE_AGGREGATES |
										   PVC_RECURSE_WINDOWFUNCS |
										   PVC_INCLUDE_PLACEHOLDERS);

		add_vars_to_targetlist(root, vars, ec->ec_relids);
		list_free(vars);
	}
}

/*
 * generate_base_implied_equalities 失败后的清理工作
 *
 * 此处必须将 EC 中所有零关系或单关系的来源 RestrictInfo 推回
 * 主 RestrictInfo 数据结构。多关系子句稍后将由
 * generate_join_implied_equalities() 重新输出。
 * （这样做是为了与上升一两层连接后才设置 ec_broken 的情形保持一致。）
 * 不过，对于包含常量的 EC，可以采取更简单的策略，直接立即抛回所有来源
 * RestrictInfo；这行得通，因为我们知道此类 EC 之后不会再变成损坏状态。
 * （这一规则为 generate_join_implied_equalities 中忽略 ec_has_const EC
 * 提供了依据，即使它们已损坏。）
 */
static void
generate_base_implied_equalities_broken(PlannerInfo *root,
										EquivalenceClass *ec)
{
	ListCell   *lc;

	foreach(lc, ec->ec_sources)
	{
		RestrictInfo *restrictinfo = (RestrictInfo *) lfirst(lc);

		if (ec->ec_has_const ||
			bms_membership(restrictinfo->required_relids) != BMS_MULTIPLE)
			distribute_restrictinfo_to_rels(root, restrictinfo);
	}
}


/*
 * generate_join_implied_equalities
 * 	  生成可从等价类推导出的所有连接子句。
 *
 * 在连接节点处，我们必须强制执行足够的约束子句，以确保在该节点处
 * 所有可计算的等价类成员相等。由于需要强制执行的子句集合可能随输入
 * 子关系的不同而变化，我们必须对每对连接关系重新计算。
 * 因此，每次调用都会构建并返回一个新的 RestrictInfo 节点 List。
 *
 * 除了在连接节点使用外，此函数还可用于生成基于等价类的连接子句，
 * 供基表关系的参数化扫描使用。将内关系指定为 RelOptInfo 而将外关系
 * 指定为 Relids 这种不对称设计的理由是，这一用法发生在构建任何连接
 * RelOptInfo 之前。
 *
 * 参数化扫描的一个烦人特例是：内关系可以是 appendrel 的子关系
 * （即 "other rel"）。此时我们必须使用子 EC 成员生成合适的子句。
 * 调用前必须已为该子关系执行过 add_child_rel_equivalences。
 *
 * 返回的结果足以用于归并、哈希和普通嵌套循环连接方法。
 * 此处不考虑选择对参数化索引扫描最优的子句。indxpath.c 会自行选择
 * 要使用的子句；如果此处选出的子句与那些子句冗余，多余的子句会在
 * createplan 阶段利用我们提供的 parent_ec 标记消除
 * （参见 is_redundant_derived_clause()）。
 *
 * 由于我们在考虑不同连接路径时很可能多次需要相同的连接子句，
 * 我们避免生成多份副本：每当选择一对 EquivalenceMember 进行连接时，
 * 都会检查该对成员是否匹配任何原始子句（在 ec_sources 中）或之前
 * 构建的派生子句。这节省了内存，并允许复用 RestrictInfo 中缓存的信息。
 * 我们还避免生成交换律意义上的重复子句，即若算法选择了 "a.x = b.y"
 * 但已有 "b.y = a.x"，则返回现有子句。
 *
 * 如果正在考虑外连接，sjinfo 为关联的 OJ 信息；否则可为 NULL。
 *
 * join_relids 应始终等于 bms_union(outer_relids, inner_rel->relids)
 * 再加上 add_outer_joins_to_relids() 会添加的内容。我们本可在内部
 * 计算它以简化此函数的 API，但大多数调用方手头本来就有这个值。
 */
List *
generate_join_implied_equalities(PlannerInfo *root,
								 Relids join_relids,
								 Relids outer_relids,
								 RelOptInfo *inner_rel,
								 SpecialJoinInfo *sjinfo)
{
	List	   *result = NIL;
	Relids		inner_relids = inner_rel->relids;
	Relids		nominal_inner_relids;
	Relids		nominal_join_relids;
	Bitmapset  *matching_ecs;
	int			i;

	/* 如果内关系是子关系，需要额外的准备操作 */
	if (IS_OTHER_REL(inner_rel))
	{
		Assert(!bms_is_empty(inner_rel->top_parent_relids));

		/* 获取最顶层父关系的 relid 集合 */
		nominal_inner_relids = inner_rel->top_parent_relids;
		/* EC 将标记为父关系的 relid，而非子关系的 */
		nominal_join_relids = bms_union(outer_relids, nominal_inner_relids);
		nominal_join_relids = add_outer_joins_to_relids(root,
														nominal_join_relids,
														sjinfo,
														NULL);
	}
	else
	{
		nominal_inner_relids = inner_relids;
		nominal_join_relids = join_relids;
	}

	/*
	 * 检查所有可能相关的等价类。
	 *
	 * 如果正在考虑外连接，必须包含同时提及任一输入关系和该外连接 relid 的
	 * "连接" 子句；它们表示必须在此次连接处应用的连接后过滤子句。
	 * 我们没有可低开销识别此类等价类的基础设施，因此直接回退为检查提及
	 * nominal_join_relids 中任何成员的所有等价类。
	 *
	 * 在内连接处可以更智能：仅考虑同时提及两个输入关系的等价类。
	 */
	if (sjinfo && sjinfo->ojrelid != 0)
		matching_ecs = get_eclass_indexes_for_relids(root, nominal_join_relids);
	else
		matching_ecs = get_common_eclass_indexes(root, nominal_inner_relids,
												 outer_relids);

	i = -1;
	while ((i = bms_next_member(matching_ecs, i)) >= 0)
	{
		EquivalenceClass *ec = (EquivalenceClass *) list_nth(root->eq_classes, i);
		List	   *sublist = NIL;

		/* 包含常量的 EC 无需进一步强制执行 */
		if (ec->ec_has_const)
			continue;

		/* 单成员 EC 不会产生任何推导 */
		if (list_length(ec->ec_members) <= 1)
			continue;

		/* 合理性检查：此等价类与该连接存在重叠 */
		Assert(bms_overlap(ec->ec_relids, nominal_join_relids));

		if (!ec->ec_broken)
			sublist = generate_join_implied_equalities_normal(root,
															  ec,
															  join_relids,
															  outer_relids,
															  inner_relids);

		/* 若无法生成必需的派生子句，则执行恢复 */
		if (ec->ec_broken)
			sublist = generate_join_implied_equalities_broken(root,
															  ec,
															  nominal_join_relids,
															  outer_relids,
															  nominal_inner_relids,
															  inner_rel);

		result = list_concat(result, sublist);
	}

	return result;
}

/*
 * generate_join_implied_equalities_for_ecs
 * 	  与上述函数相同，但仅考虑列出的 EC。
 *
 * 对于当前唯一的调用方，可以假定 sjinfo == NULL，即我们不关心
 * 外连接过滤子句。这一点日后可能需要更改。
 */
List *
generate_join_implied_equalities_for_ecs(PlannerInfo *root,
										 List *eclasses,
										 Relids join_relids,
										 Relids outer_relids,
										 RelOptInfo *inner_rel)
{
	List	   *result = NIL;
	Relids		inner_relids = inner_rel->relids;
	Relids		nominal_inner_relids;
	Relids		nominal_join_relids;
	ListCell   *lc;

	/* 如果内关系是子关系，需要额外的准备操作 */
	if (IS_OTHER_REL(inner_rel))
	{
		Assert(!bms_is_empty(inner_rel->top_parent_relids));

		/* 获取最顶层父关系的 relid 集合 */
		nominal_inner_relids = inner_rel->top_parent_relids;
		/* EC 将标记为父关系的 relid，而非子关系的 */
		nominal_join_relids = bms_union(outer_relids, nominal_inner_relids);
	}
	else
	{
		nominal_inner_relids = inner_relids;
		nominal_join_relids = join_relids;
	}

	foreach(lc, eclasses)
	{
		EquivalenceClass *ec = (EquivalenceClass *) lfirst(lc);
		List	   *sublist = NIL;

		/* 包含常量的 EC 无需进一步强制执行 */
		if (ec->ec_has_const)
			continue;

		/* 单成员 EC 不会产生任何推导 */
		if (list_length(ec->ec_members) <= 1)
			continue;

		/* 也可以快速忽略任何与该连接无重叠的 EC */
		if (!bms_overlap(ec->ec_relids, nominal_join_relids))
			continue;

		if (!ec->ec_broken)
			sublist = generate_join_implied_equalities_normal(root,
															  ec,
															  join_relids,
															  outer_relids,
															  inner_relids);

		/* 若无法生成必需的派生子句，则执行恢复 */
		if (ec->ec_broken)
			sublist = generate_join_implied_equalities_broken(root,
															  ec,
															  nominal_join_relids,
															  outer_relids,
															  nominal_inner_relids,
															  inner_rel);

		result = list_concat(result, sublist);
	}

	return result;
}

/*
 * 针对仍有效的 EC 执行 generate_join_implied_equalities
 */
static List *
generate_join_implied_equalities_normal(PlannerInfo *root,
										EquivalenceClass *ec,
										Relids join_relids,
										Relids outer_relids,
										Relids inner_relids)
{
	List	   *result = NIL;
	List	   *new_members = NIL;
	List	   *outer_members = NIL;
	List	   *inner_members = NIL;
	EquivalenceMemberIterator it;
	EquivalenceMember *cur_em;

	/*
	 * 首先，扫描 EC 以识别可在外关系处计算、可在内关系处计算，
	 * 或可在本连接关系处计算但无法在任一输入关系处计算的成员值。
	 * 外关系成员应已被强制相等，内关系成员同理。我们需要创建子句
	 * 强制所有新近可计算的成员彼此相等且至少与一个输入成员相等，
	 * 此外还要强制至少一个外关系成员与至少一个内关系成员相等。
	 */
	setup_eclass_member_iterator(&it, ec, join_relids);
	while ((cur_em = eclass_member_iterator_next(&it)) != NULL)
	{
		/*
		 * 无需显式检查子 EC 成员。针对 join_relids 的这项测试会忽略它们，
		 * 除非正在考虑子内关系，这正是我们想要的行为。
		 */
		if (!bms_is_subset(cur_em->em_relids, join_relids))
			continue;			/* 尚不可计算，或子成员不匹配 */

		if (bms_is_subset(cur_em->em_relids, outer_relids))
			outer_members = lappend(outer_members, cur_em);
		else if (bms_is_subset(cur_em->em_relids, inner_relids))
			inner_members = lappend(inner_members, cur_em);
		else
			new_members = lappend(new_members, cur_em);
	}

	/*
	 * 首先，按需选择连接子句。我们可以令任意一个外侧成员等于任意一个内侧成员，
	 * 但必须找到存在操作符族成员操作符的数据类型组合。如果有多种选择，
	 * 我们偏好简单的 Var 成员（可能带有 RelabelType），因为它们：
	 * (a) 在运行时计算代价最低，且 (b) 最有可能拥有有用的统计信息。
	 * 此外，优先选择同时支持哈希连接（hashjoinable）的操作符。
	 */
	if (outer_members && inner_members)
	{
		EquivalenceMember *best_outer_em = NULL;
		EquivalenceMember *best_inner_em = NULL;
		Oid			best_eq_op = InvalidOid;
		int			best_score = -1;
		RestrictInfo *rinfo;
		ListCell   *lc1;

		foreach(lc1, outer_members)
		{
			EquivalenceMember *outer_em = (EquivalenceMember *) lfirst(lc1);
			ListCell   *lc2;

			foreach(lc2, inner_members)
			{
				EquivalenceMember *inner_em = (EquivalenceMember *) lfirst(lc2);
				Oid			eq_op;
				int			score;

				eq_op = select_equality_operator(ec,
												 outer_em->em_datatype,
												 inner_em->em_datatype);
				if (!OidIsValid(eq_op))
					continue;
				score = 0;
				if (IsA(outer_em->em_expr, Var) ||
					(IsA(outer_em->em_expr, RelabelType) &&
					 IsA(((RelabelType *) outer_em->em_expr)->arg, Var)))
					score++;
				if (IsA(inner_em->em_expr, Var) ||
					(IsA(inner_em->em_expr, RelabelType) &&
					 IsA(((RelabelType *) inner_em->em_expr)->arg, Var)))
					score++;
				if (op_hashjoinable(eq_op,
									exprType((Node *) outer_em->em_expr)))
					score++;
				if (score > best_score)
				{
					best_outer_em = outer_em;
					best_inner_em = inner_em;
					best_eq_op = eq_op;
					best_score = score;
					if (best_score == 3)
						break;	/* 无需继续查找 */
				}
			}
			if (best_score == 3)
				break;			/* 无需继续查找 */
		}
		if (best_score < 0)
		{
			/* failed... */
			ec->ec_broken = true;
			return NIL;
		}

		/*
		 * 创建子句，设置 parent_ec 以标记其与其他连接子句冗余
		 */
		rinfo = create_join_clause(root, ec, best_eq_op,
								   best_outer_em, best_inner_em,
								   ec);

		result = lappend(result, rinfo);
	}

	/*
	 * 现在处理为涉及连接两侧 Var 的表达式构建约束。
	 * 我们必须强制所有这些表达式彼此相等，并且至少与一个旧成员（若有）相等。
	 *
	 * XXX 与 generate_base_implied_equalities_no_const 中一样，
	 * 此处本可以更智能以避免跨类型情形下不必要的失败。
	 * 目前仍采用那里使用的从左到右方法。
	 */
	if (new_members)
	{
		List	   *old_members = list_concat(outer_members, inner_members);
		EquivalenceMember *prev_em = NULL;
		RestrictInfo *rinfo;
		ListCell   *lc1;

		/* 目前任意选取第一个 old_member 来使用 */
		if (old_members)
			new_members = lappend(new_members, linitial(old_members));

		foreach(lc1, new_members)
		{
			cur_em = (EquivalenceMember *) lfirst(lc1);

			if (prev_em != NULL)
			{
				Oid			eq_op;

				eq_op = select_equality_operator(ec,
												 prev_em->em_datatype,
												 cur_em->em_datatype);
				if (!OidIsValid(eq_op))
				{
					/* failed... */
					ec->ec_broken = true;
					return NIL;
				}
				/* 不要设置 parent_ec，此 qual 不是冗余的！ */
				rinfo = create_join_clause(root, ec, eq_op,
										   prev_em, cur_em,
										   NULL);

				result = lappend(result, rinfo);
			}
			prev_em = cur_em;
		}
	}

	return result;
}

/*
 * generate_join_implied_equalities 失败后的清理工作
 *
 * 返回可在此次连接处强制执行的所有原始 RestrictInfo。
 *
 * 在子内关系的情形下，我们必须将原始 RestrictInfo 从父关系 Var
 * 转换为子关系 Var。
 */
static List *
generate_join_implied_equalities_broken(PlannerInfo *root,
										EquivalenceClass *ec,
										Relids nominal_join_relids,
										Relids outer_relids,
										Relids nominal_inner_relids,
										RelOptInfo *inner_rel)
{
	List	   *result = NIL;
	ListCell   *lc;

	foreach(lc, ec->ec_sources)
	{
		RestrictInfo *restrictinfo = (RestrictInfo *) lfirst(lc);
		Relids		clause_relids = restrictinfo->required_relids;

		if (bms_is_subset(clause_relids, nominal_join_relids) &&
			!bms_is_subset(clause_relids, outer_relids) &&
			!bms_is_subset(clause_relids, nominal_inner_relids))
			result = lappend(result, restrictinfo);
	}

	/*
	 * 如果需要转换，直接暴力对所有 RestrictInfo 一次性应用
	 * adjust_appendrel_attrs。这会导致返回未包含在 EC 派生子句中的
	 * RestrictInfo，但应当不会有任何重复；而且这是一个足够窄的边角情形，
	 * 无论如何都不值得为此过度操心。
	 *
	 * 由于 inner_rel 可能是 ec_sources 子句所提及基表关系的间接后代，
	 * 必须做好应用多层 Var 转换的准备。
	 */
	if (IS_OTHER_REL(inner_rel) && result != NIL)
		result = (List *) adjust_appendrel_attrs_multilevel(root,
															(Node *) result,
															inner_rel,
															inner_rel->top_parent);

	return result;
}


/*
 * select_equality_operator
 * 	  选择合适的等值操作符以比较两个 EC 成员
 *
 * 如果找不到适用于该数据类型组合的操作符，返回 InvalidOid
 */
static Oid
select_equality_operator(EquivalenceClass *ec, Oid lefttype, Oid righttype)
{
	ListCell   *lc;

	foreach(lc, ec->ec_opfamilies)
	{
		Oid			opfamily = lfirst_oid(lc);
		Oid			opno;

		opno = get_opfamily_member_for_cmptype(opfamily, lefttype, righttype, COMPARE_EQ);
		if (!OidIsValid(opno))
			continue;
		/* 如果查询中没有屏障 qual，则无需担心泄漏（leaky）操作符 */
		if (ec->ec_max_security == 0)
			return opno;
		/* 否则，要求所选操作符必须是防泄漏（leakproof）的 */
		if (get_func_leakproof(get_opcode(opno)))
			return opno;
	}
	return InvalidOid;
}


/*
 * create_join_clause
 * 	  查找或创建一个用给定操作符（或其交换操作符，因为结果中操作数的
 * 	  顺序不作保证）比较两个给定 EC 成员的 RestrictInfo。
 *
 * parent_ec 要么等于 ec（若该子句是可能冗余的连接子句），要么为 NULL
 * （否则）。必须将其视作匹配条件的一部分——比较同样两个 EM 的子句
 * 可能在一条连接路径中是连接子句，而在另一条中是约束子句。
 */
static RestrictInfo *
create_join_clause(PlannerInfo *root,
				   EquivalenceClass *ec, Oid opno,
				   EquivalenceMember *leftem,
				   EquivalenceMember *rightem,
				   EquivalenceClass *parent_ec)
{
	RestrictInfo *rinfo;
	RestrictInfo *parent_rinfo = NULL;
	MemoryContext oldcontext;

	rinfo = ec_search_clause_for_ems(root, ec, leftem, rightem, parent_ec);
	if (rinfo)
		return rinfo;

	/*
	 * 不存在，因此在规划器上下文中构建它以便复用。
	 * （在常规规划中不重要，但在 GEQO 中绝对关键。）
	 */
	oldcontext = MemoryContextSwitchTo(root->planner_cxt);

	/*
	 * 如果任一 EM 是子成员，递归创建对应的父成员对父成员子句，
	 * 以便我们可以复制它的 rinfo_serial。
	 */
	if (leftem->em_is_child || rightem->em_is_child)
	{
		EquivalenceMember *leftp = leftem->em_parent ? leftem->em_parent : leftem;
		EquivalenceMember *rightp = rightem->em_parent ? rightem->em_parent : rightem;

		parent_rinfo = create_join_clause(root, ec, opno,
										  leftp, rightp,
										  parent_ec);
	}

	rinfo = build_implied_join_equality(root,
										opno,
										ec->ec_collation,
										leftem->em_expr,
										rightem->em_expr,
										bms_union(leftem->em_relids,
												  rightem->em_relids),
										ec->ec_min_security);

	/*
	 * 如果任一 EM 是子成员，强制让子句的 clause_relids 包含该子关系的 relid。
	 * 通常它已经包含，但如果我们正在考虑带有伪常量转换变量的 appendrel 子关系
	 * （即包含常量输出项的 UNION ALL 子查询），情况并非如此。
	 * 必须这样做，以便 join_clause_is_movable_into() 认为该子句应在正确的位置求值。
	 */
	if (leftem->em_is_child)
		rinfo->clause_relids = bms_add_members(rinfo->clause_relids,
											   leftem->em_relids);
	if (rightem->em_is_child)
		rinfo->clause_relids = bms_add_members(rinfo->clause_relids,
											   rightem->em_relids);

	/* 如果是子子句，复制父子句的 rinfo_serial */
	if (parent_rinfo)
		rinfo->rinfo_serial = parent_rinfo->rinfo_serial;
	else
	{
		RestrictInfo *counterpart;

		/*
		 * 如果已存在比较同样两个 EM 但 parent_ec 标记相反的子句，
		 * 采用其 rinfo_serial：这两个子句强制执行相同条件，必须共享同一个
		 * 序列号，以免在计划中多次强制执行该条件。
		 */
		counterpart = ec_search_clause_for_ems(root, ec, leftem, rightem,
											   parent_ec ? NULL : ec);
		if (counterpart)
			rinfo->rinfo_serial = counterpart->rinfo_serial;
	}

	/* 将该子句标记为冗余或非冗余 */
	rinfo->parent_ec = parent_ec;

	/*
	 * 我们知道 left_ec/right_ec 的正确值（即当前这个 EC），
	 * 因此直接设置即可，避免再次查找。
	 */
	rinfo->left_ec = ec;
	rinfo->right_ec = ec;

	/* 标记为可用于这些 EM */
	rinfo->left_em = leftem;
	rinfo->right_em = rightem;
	/* 并保存以备复用 */
	ec_add_derived_clause(ec, rinfo);

	MemoryContextSwitchTo(oldcontext);

	return rinfo;
}


/*
 * reconsider_outer_join_clauses
 * 	  重新检查由 distribute_qual_to_rels() 搁置的所有外连接子句，
 * 	  看看能否从中推导出任何 EquivalenceClass。然后，如果它们未变成冗余，
 * 	  则将其推送到常规连接子句列表中。
 *
 * 当存在作为外连接子句的可归并连接子句 A = B 时，我们不能盲目地将其与
 * 其他子句 A = C 组合以推导出 B = C，因为事实上 "等式" A = B
 * 在外连接之上未必成立（其中一个变量可能为 NULL）。
 * 尽管如此，仍有某些情形可以利用传递性添加 qual 子句。
 *
 * 此处查找的一种情形是外连接子句 OUTERVAR = INNERVAR，同时还存在
 * 等价子句 OUTERVAR = CONSTANT。将子句 INNERVAR = CONSTANT 下推到
 * 内侧（可空）关系的求值中是安全且有用的，因为任何不满足此条件的
 * 内侧行无论如何都不会对外连接结果有所贡献。（它们可能连接到的任何
 * 外侧行都会被下推的等价子句过滤掉。）
 *
 * 注意，上述规则不适用于全外连接；考虑生成的等价子句涉及外连接外部
 * 关系的情形也没有多大意义，因为此类子句反正无法下推到内侧扫描中。
 * 因此，限制在 outervar = pseudoconstant 并不会真正放弃什么。
 *
 * 对于全外连接情形，只有当它是 FULL JOIN USING 且合并列具有等价关系
 * MERGEDVAR = CONSTANT 时，我们才能做点有用的事。到达此处时，
 * 合并列将表现为
 * 		COALESCE(LEFTVAR, RIGHTVAR)
 * 并且我们将有一个全连接子句 LEFTVAR = RIGHTVAR，可将 COALESCE 表达式
 * 与之匹配。在这种情形下，可以将 LEFTVAR = CONSTANT 和 RIGHTVAR = CONSTANT
 * 下推到输入关系中，因为任何不满足这些条件的行都不可能对连接结果有所贡献。
 *
 * 同样，尝试处理将 mergedvar 与非伪常量进行比较的子句也不会带来什么收益。
 * 因此我们可以利用 EquivalenceClass 来搜索与常量等价的匹配变量。
 * 需要关注的外连接子句已由 distribute_qual_to_rels 为我们累积起来。
 *
 * 找到此类情形时，我们通过生成新的等价子句 INNERVAR = CONSTANT
 * （或 LEFTVAR 等）并将其推入 EquivalenceClass 结构来实现所需的更改。
 * 这是因为我们可能已经知道 INNERVAR 与其他某些 Var 等价，也希望将该常量
 * 传播给它们。注意，将 INNERVAR 现有的任何 EC 与 OUTERVAR 的 EC 合并
 * 是不安全的——那可能导致将常量约束从 INNERVAR 传播到 OUTERVAR，
 * 这是非常错误的。
 *
 * INNERVAR 也可能是另一个外连接子句的 OUTERVAR，此时该过程可以重复。
 * 因此我们反复遍历子句列表，直到无法再做出进一步推导。每当做出一次推导，
 * 我们就从列表中移除生成它的子句，因为不想重复做出同一推导。
 *
 * 如果没有为被搁置的外连接子句找到任何匹配，必须将其传给
 * distribute_restrictinfo_to_rels() 以重新放回常规连接子句处理流程。
 * 不过，如果确实生成了派生子句，那么该外连接子句就是冗余的。
 * 我们仍必须将某个子句放回常规处理流程，否则该连接会被视作无子句连接，
 * 并在连接顺序搜索期间尽量避免。我们通过生成一个常量 TRUE 子句来处理
 * 这种情况，该子句标记为具有与被移除的外连接子句相同的 required_relids 等，
 * 从而使其成为正确关系之间的连接子句。
 */
void
reconsider_outer_join_clauses(PlannerInfo *root)
{
	bool		found;
	ListCell   *cell;

	/* 外层循环不断重复，直到找不到更多推导 */
	do
	{
		found = false;

		/* 处理 LEFT JOIN 子句 */
		foreach(cell, root->left_join_clauses)
		{
			OuterJoinClauseInfo *ojcinfo = (OuterJoinClauseInfo *) lfirst(cell);

			if (reconsider_outer_join_clause(root, ojcinfo, true))
			{
				RestrictInfo *rinfo = ojcinfo->rinfo;

				found = true;
				/* 将其从列表中移除 */
				root->left_join_clauses =
					foreach_delete_current(root->left_join_clauses, cell);
				/* 放回一个占位替代子句（参见上文注释） */
				rinfo = make_restrictinfo(root,
										  (Expr *) makeBoolConst(true, false),
										  rinfo->is_pushed_down,
										  rinfo->has_clone,
										  rinfo->is_clone,
										  false,	/* pseudoconstant */
										  0,	/* security_level */
										  rinfo->required_relids,
										  rinfo->incompatible_relids,
										  rinfo->outer_relids);
				distribute_restrictinfo_to_rels(root, rinfo);
			}
		}

		/* 处理 RIGHT JOIN 子句 */
		foreach(cell, root->right_join_clauses)
		{
			OuterJoinClauseInfo *ojcinfo = (OuterJoinClauseInfo *) lfirst(cell);

			if (reconsider_outer_join_clause(root, ojcinfo, false))
			{
				RestrictInfo *rinfo = ojcinfo->rinfo;

				found = true;
				/* 将其从列表中移除 */
				root->right_join_clauses =
					foreach_delete_current(root->right_join_clauses, cell);
				/* 放回一个占位替代子句（参见上文注释） */
				rinfo = make_restrictinfo(root,
										  (Expr *) makeBoolConst(true, false),
										  rinfo->is_pushed_down,
										  rinfo->has_clone,
										  rinfo->is_clone,
										  false,	/* pseudoconstant */
										  0,	/* security_level */
										  rinfo->required_relids,
										  rinfo->incompatible_relids,
										  rinfo->outer_relids);
				distribute_restrictinfo_to_rels(root, rinfo);
			}
		}

		/* 处理 FULL JOIN 子句 */
		foreach(cell, root->full_join_clauses)
		{
			OuterJoinClauseInfo *ojcinfo = (OuterJoinClauseInfo *) lfirst(cell);

			if (reconsider_full_join_clause(root, ojcinfo))
			{
				RestrictInfo *rinfo = ojcinfo->rinfo;

				found = true;
				/* 将其从列表中移除 */
				root->full_join_clauses =
					foreach_delete_current(root->full_join_clauses, cell);
				/* 放回一个占位替代子句（参见上文注释） */
				rinfo = make_restrictinfo(root,
										  (Expr *) makeBoolConst(true, false),
										  rinfo->is_pushed_down,
										  rinfo->has_clone,
										  rinfo->is_clone,
										  false,	/* pseudoconstant */
										  0,	/* security_level */
										  rinfo->required_relids,
										  rinfo->incompatible_relids,
										  rinfo->outer_relids);
				distribute_restrictinfo_to_rels(root, rinfo);
			}
		}
	} while (found);

	/* 现在，必须放回所有剩余子句 */
	foreach(cell, root->left_join_clauses)
	{
		OuterJoinClauseInfo *ojcinfo = (OuterJoinClauseInfo *) lfirst(cell);

		distribute_restrictinfo_to_rels(root, ojcinfo->rinfo);
	}
	foreach(cell, root->right_join_clauses)
	{
		OuterJoinClauseInfo *ojcinfo = (OuterJoinClauseInfo *) lfirst(cell);

		distribute_restrictinfo_to_rels(root, ojcinfo->rinfo);
	}
	foreach(cell, root->full_join_clauses)
	{
		OuterJoinClauseInfo *ojcinfo = (OuterJoinClauseInfo *) lfirst(cell);

		distribute_restrictinfo_to_rels(root, ojcinfo->rinfo);
	}
}

/*
 * 针对单个 LEFT/RIGHT JOIN 子句的 reconsider_outer_join_clauses
 *
 * 如果能够通过该子句传播常量，则返回 true。
 */
static bool
reconsider_outer_join_clause(PlannerInfo *root, OuterJoinClauseInfo *ojcinfo,
							 bool outer_on_left)
{
	RestrictInfo *rinfo = ojcinfo->rinfo;
	SpecialJoinInfo *sjinfo = ojcinfo->sjinfo;
	Expr	   *outervar,
			   *innervar;
	Oid			opno,
				collation,
				left_type,
				right_type,
				inner_datatype;
	Relids		inner_relids;
	ListCell   *lc1;

	Assert(is_opclause(rinfo->clause));
	opno = ((OpExpr *) rinfo->clause)->opno;
	collation = ((OpExpr *) rinfo->clause)->inputcollid;

	/* 从子句中提取所需信息 */
	op_input_types(opno, &left_type, &right_type);
	if (outer_on_left)
	{
		outervar = (Expr *) get_leftop(rinfo->clause);
		innervar = (Expr *) get_rightop(rinfo->clause);
		inner_datatype = right_type;
		inner_relids = rinfo->right_relids;
	}
	else
	{
		outervar = (Expr *) get_rightop(rinfo->clause);
		innervar = (Expr *) get_leftop(rinfo->clause);
		inner_datatype = left_type;
		inner_relids = rinfo->left_relids;
	}

	/* 扫描 EquivalenceClass 以匹配 outervar */
	foreach(lc1, root->eq_classes)
	{
		EquivalenceClass *cur_ec = (EquivalenceClass *) lfirst(lc1);
		bool		match;
		ListCell   *lc2;

		/* 预期此时尚无任何子成员 */
		Assert(cur_ec->ec_childmembers == NULL);

		/* 忽略不含伪常量的 EC */
		if (!cur_ec->ec_has_const)
			continue;
		/* 绝不匹配到易失性（volatile）EC */
		if (cur_ec->ec_has_volatile)
			continue;
		/* 在语义上也必须与外连接子句匹配 */
		if (collation != cur_ec->ec_collation)
			continue;
		if (!equal(rinfo->mergeopfamilies, cur_ec->ec_opfamilies))
			continue;
		/* 它是否包含 outervar 的匹配项？ */
		match = false;
		foreach(lc2, cur_ec->ec_members)
		{
			EquivalenceMember *cur_em = (EquivalenceMember *) lfirst(lc2);

			/* ec_members 中不应存在子成员 */
			Assert(!cur_em->em_is_child);
			if (equal(outervar, cur_em->em_expr))
			{
				match = true;
				break;
			}
		}
		if (!match)
			continue;			/* 无匹配，忽略此 EC */

		/*
		 * 是的，它确实包含！尝试针对 EC 中的每个 CONSTANT 生成子句
		 * INNERVAR = CONSTANT。注意，至少必须成功处理一个常量，
		 * 才能决定丢弃该外连接子句。
		 */
		match = false;
		foreach(lc2, cur_ec->ec_members)
		{
			EquivalenceMember *cur_em = (EquivalenceMember *) lfirst(lc2);
			Oid			eq_op;
			RestrictInfo *newrinfo;
			JoinDomain *jdomain;

			if (!cur_em->em_is_const)
				continue;		/* 忽略非常量成员 */
			eq_op = select_equality_operator(cur_ec,
											 inner_datatype,
											 cur_em->em_datatype);
			if (!OidIsValid(eq_op))
				continue;		/* 无法生成等式 */
			newrinfo = build_implied_join_equality(root,
												   eq_op,
												   cur_ec->ec_collation,
												   innervar,
												   cur_em->em_expr,
												   bms_copy(inner_relids),
												   cur_ec->ec_min_security);
			/* 此等式在该 OJ 的子 JoinDomain 内成立 */
			jdomain = find_join_domain(root, sjinfo->syn_righthand);
			if (process_equivalence(root, &newrinfo, jdomain))
				match = true;
		}

		/*
		 * 如果能够令 INNERVAR 等于任一常量，则报告成功。
		 * 否则退出搜索循环，因为我们知道 OUTERVAR 最多出现在一个 EC 中。
		 */
		if (match)
			return true;
		else
			break;
	}

	return false;				/* 未能做出任何推导 */
}

/*
 * 针对单个 FULL JOIN 子句的 reconsider_outer_join_clauses
 *
 * 如果能够通过该子句传播常量，则返回 true。
 */
static bool
reconsider_full_join_clause(PlannerInfo *root, OuterJoinClauseInfo *ojcinfo)
{
	RestrictInfo *rinfo = ojcinfo->rinfo;
	SpecialJoinInfo *sjinfo = ojcinfo->sjinfo;
	Relids		fjrelids = bms_make_singleton(sjinfo->ojrelid);
	Expr	   *leftvar;
	Expr	   *rightvar;
	Oid			opno,
				collation,
				left_type,
				right_type;
	Relids		left_relids,
				right_relids;
	ListCell   *lc1;

	/* 从子句中提取所需信息 */
	Assert(is_opclause(rinfo->clause));
	opno = ((OpExpr *) rinfo->clause)->opno;
	collation = ((OpExpr *) rinfo->clause)->inputcollid;
	op_input_types(opno, &left_type, &right_type);
	leftvar = (Expr *) get_leftop(rinfo->clause);
	rightvar = (Expr *) get_rightop(rinfo->clause);
	left_relids = rinfo->left_relids;
	right_relids = rinfo->right_relids;

	foreach(lc1, root->eq_classes)
	{
		EquivalenceClass *cur_ec = (EquivalenceClass *) lfirst(lc1);
		EquivalenceMember *coal_em = NULL;
		bool		match;
		bool		matchleft;
		bool		matchright;
		ListCell   *lc2;
		int			coal_idx = -1;

		/* 预期此时尚无任何子成员 */
		Assert(cur_ec->ec_childmembers == NULL);

		/* 忽略不含伪常量的 EC */
		if (!cur_ec->ec_has_const)
			continue;
		/* 绝不匹配到易失性（volatile）EC */
		if (cur_ec->ec_has_volatile)
			continue;
		/* 在语义上也必须与外连接子句匹配 */
		if (collation != cur_ec->ec_collation)
			continue;
		if (!equal(rinfo->mergeopfamilies, cur_ec->ec_opfamilies))
			continue;

		/*
		 * 它是否包含 COALESCE(leftvar, rightvar) 结构？
		 *
		 * 可以假定 COALESCE() 的输入顺序与连接子句相同，因为在我们关心的情形下
		 * 两者都是自动生成的。
		 *
		 * XXX 目前在跨类型情形下可能匹配失败，因为 COALESCE 会包含类型转换操作，
		 * 而连接子句可能不会（如果这两个列类型之间存在跨类型归并连接操作符）。
		 * 剥离上述 COALESCE 参数中的隐式类型转换是否安全？
		 */
		match = false;
		foreach(lc2, cur_ec->ec_members)
		{
			coal_em = (EquivalenceMember *) lfirst(lc2);

			/* ec_members 中不应存在子成员 */
			Assert(!coal_em->em_is_child);
			if (IsA(coal_em->em_expr, CoalesceExpr))
			{
				CoalesceExpr *cexpr = (CoalesceExpr *) coal_em->em_expr;
				Node	   *cfirst;
				Node	   *csecond;

				if (list_length(cexpr->args) != 2)
					continue;
				cfirst = (Node *) linitial(cexpr->args);
				csecond = (Node *) lsecond(cexpr->args);

				/*
				 * COALESCE 参数会被标记为可能被该全连接置空，而我们希望生成应用于
				 * 连接输入的子句。因此在将 cfirst/csecond 与 leftvar/rightvar
				 * 比较之前，必须从它们的 nullingrels 字段中剥离该连接。
				 * （也许为 FULL JOIN USING 输出列设计不那么别扭的表示方式后，
				 * 就不再需要这样做了？）
				 */
				cfirst = remove_nulling_relids(cfirst, fjrelids, NULL);
				csecond = remove_nulling_relids(csecond, fjrelids, NULL);

				if (equal(leftvar, cfirst) && equal(rightvar, csecond))
				{
					coal_idx = foreach_current_index(lc2);
					match = true;
					break;
				}
			}
		}
		if (!match)
			continue;			/* 无匹配，忽略此 EC */

		/*
		 * 是的，它确实包含！尝试针对 EC 中的每个 CONSTANT 生成子句
		 * LEFTVAR = CONSTANT 和 RIGHTVAR = CONSTANT。注意，每个 Var
		 * 至少必须成功处理一个常量，才能决定丢弃该外连接子句。
		 */
		matchleft = matchright = false;
		foreach(lc2, cur_ec->ec_members)
		{
			EquivalenceMember *cur_em = (EquivalenceMember *) lfirst(lc2);
			Oid			eq_op;
			RestrictInfo *newrinfo;
			JoinDomain *jdomain;

			if (!cur_em->em_is_const)
				continue;		/* 忽略非常量成员 */
			eq_op = select_equality_operator(cur_ec,
											 left_type,
											 cur_em->em_datatype);
			if (OidIsValid(eq_op))
			{
				newrinfo = build_implied_join_equality(root,
													   eq_op,
													   cur_ec->ec_collation,
													   leftvar,
													   cur_em->em_expr,
													   bms_copy(left_relids),
													   cur_ec->ec_min_security);
				/* 此等式在左侧子 JoinDomain 内成立 */
				jdomain = find_join_domain(root, sjinfo->syn_lefthand);
				if (process_equivalence(root, &newrinfo, jdomain))
					matchleft = true;
			}
			eq_op = select_equality_operator(cur_ec,
											 right_type,
											 cur_em->em_datatype);
			if (OidIsValid(eq_op))
			{
				newrinfo = build_implied_join_equality(root,
													   eq_op,
													   cur_ec->ec_collation,
													   rightvar,
													   cur_em->em_expr,
													   bms_copy(right_relids),
													   cur_ec->ec_min_security);
				/* 此等式在右侧子 JoinDomain 内成立 */
				jdomain = find_join_domain(root, sjinfo->syn_righthand);
				if (process_equivalence(root, &newrinfo, jdomain))
					matchright = true;
			}
		}

		/*
		 * 如果能够令两个 Var 都等于常量，就大功告成，可以作为冗余子句
		 * 丢弃该全连接子句。此外，还可以从 EC 中移除 COALESCE 条目，
		 * 因为添加的约束确保它始终具有预期的值。（我们不费心去更新
		 * ec_relids 或 ec_sources。）
		 */
		if (matchleft && matchright)
		{
			cur_ec->ec_members = list_delete_nth_cell(cur_ec->ec_members, coal_idx);
			return true;
		}

		/*
		 * 否则退出搜索循环，因为我们知道 COALESCE 最多出现在一个 EC 中
		 * （XXX 如果上述允许剥离类型转换，这一点是否可能不再成立？）
		 */
		break;
	}

	return false;				/* 未能做出任何推导 */
}

/*
 * find_join_domain
 * 	  查找包含在给定 relid 集合内的最顶层 JoinDomain。
 *
 * （我们本可以以复杂化别处 API 为代价来避免这次搜索，
 * 但那似乎不值得。）
 */
static JoinDomain *
find_join_domain(PlannerInfo *root, Relids relids)
{
	ListCell   *lc;

	foreach(lc, root->join_domains)
	{
		JoinDomain *jdomain = (JoinDomain *) lfirst(lc);

		if (bms_is_subset(jdomain->jd_relids, relids))
			return jdomain;
	}
	elog(ERROR, "failed to find appropriate JoinDomain");
	return NULL;				/* 使编译器保持安静 */
}


/*
 * exprs_known_equal
 * 	  检测两个表达式是否因等价关系而已知相等。
 *
 * 如果给定了 opfamily，则表达式必须按该操作符族的语义已知相等
 * （注意，它必须是 B-树操作符族，因为 equivclass.c 仅处理此类操作符族）。
 * 如果 opfamily 为 InvalidOid，则在按任意操作符族语义相等时都返回 true；
 * 这比较模糊，但用于估算目的是可行的。
 *
 * 注意：不专门检查 "equal(item1, item2)"；若可能传入相同的项，
 * 调用方必须自行检查该情形。
 */
bool
exprs_known_equal(PlannerInfo *root, Node *item1, Node *item2, Oid opfamily)
{
	ListCell   *lc1;

	foreach(lc1, root->eq_classes)
	{
		EquivalenceClass *ec = (EquivalenceClass *) lfirst(lc1);
		bool		item1member = false;
		bool		item2member = false;
		ListCell   *lc2;

		/* 绝不匹配到易失性（volatile）EC */
		if (ec->ec_has_volatile)
			continue;

		/*
		 * 此处可以考虑 ec_broken 的 EC。损坏状态仅意味着我们未能推导出
		 * 所有本想推导的隐含子句；它并不使我们所掌握的 "成员相等" 这一知识失效。
		 */

		/* 如果此 EC 不使用指定的操作符族，则忽略 */
		if (OidIsValid(opfamily) &&
			!list_member_oid(ec->ec_opfamilies, opfamily))
			continue;

		/* 此处忽略子成员 */
		foreach(lc2, ec->ec_members)
		{
			EquivalenceMember *em = (EquivalenceMember *) lfirst(lc2);

			/* ec_members 中不应存在子成员 */
			Assert(!em->em_is_child);
			if (equal(item1, em->em_expr))
				item1member = true;
			else if (equal(item2, em->em_expr))
				item2member = true;
			/* 一旦证明相等即退出 */
			if (item1member && item2member)
				return true;
		}
	}
	return false;
}


/*
 * match_eclasses_to_foreign_key_col
 * 	  检查某个外键列匹配是否由任何等价类证明。
 *
 * 如果外键第 colno 列的被引用 Var 与引用 Var 因任何等价类而已知相等，
 * 则返回该等价类；否则返回 NULL。（原则上，如果涉及多种排序规则，
 * 可能存在多个匹配的等价类，但由于排序规则不影响相等性，此处忽略这一细节。）
 * 除输入格式外，这与 exprs_known_equal 非常相似。
 *
 * 成功时，我们还将 fkinfo->eclass[colno] 设置为匹配的等价类，
 * 并将 fkinfo->fk_eclass_member[colno] 设置为引用 Var 对应的等价类成员。
 */
EquivalenceClass *
match_eclasses_to_foreign_key_col(PlannerInfo *root,
								  ForeignKeyOptInfo *fkinfo,
								  int colno)
{
	Index		var1varno = fkinfo->con_relid;
	AttrNumber	var1attno = fkinfo->conkey[colno];
	Index		var2varno = fkinfo->ref_relid;
	AttrNumber	var2attno = fkinfo->confkey[colno];
	Oid			eqop = fkinfo->conpfeqop[colno];
	RelOptInfo *rel1 = root->simple_rel_array[var1varno];
	RelOptInfo *rel2 = root->simple_rel_array[var2varno];
	List	   *opfamilies = NIL;	/* 仅在需要时计算 */
	Bitmapset  *matching_ecs;
	int			i;

	/* 仅考虑同时提及两个关系的等价类 */
	Assert(root->ec_merging_done);
	Assert(IS_SIMPLE_REL(rel1));
	Assert(IS_SIMPLE_REL(rel2));
	matching_ecs = bms_intersect(rel1->eclass_indexes,
								 rel2->eclass_indexes);

	i = -1;
	while ((i = bms_next_member(matching_ecs, i)) >= 0)
	{
		EquivalenceClass *ec = (EquivalenceClass *) list_nth(root->eq_classes,
															 i);
		EquivalenceMember *item1_em = NULL;
		EquivalenceMember *item2_em = NULL;
		ListCell   *lc2;

		/* 绝不匹配到易失性（volatile）EC */
		if (ec->ec_has_volatile)
			continue;

		/*
		 * 此处可以考虑 "损坏" 的 EC，参见 exprs_known_equal。
		 * 此处忽略子成员。
		 */
		foreach(lc2, ec->ec_members)
		{
			EquivalenceMember *em = (EquivalenceMember *) lfirst(lc2);
			Var		   *var;

			/* ec_members 中不应存在子成员 */
			Assert(!em->em_is_child);

			/* EM 必须是 Var，可能带有 RelabelType */
			var = (Var *) em->em_expr;
			while (var && IsA(var, RelabelType))
				var = (Var *) ((RelabelType *) var)->arg;
			if (!(var && IsA(var, Var)))
				continue;

			/* 是否匹配？ */
			if (var->varno == var1varno && var->varattno == var1attno)
				item1_em = em;
			else if (var->varno == var2varno && var->varattno == var2attno)
				item2_em = em;

			/* 是否已在此 EC 中找到 PK 列和 FK 列？ */
			if (item1_em && item2_em)
			{
				/*
				 * 若 eqop 匹配 EC 的操作符族，则成功。我们本可在扫描成员前测试这一点，
				 * 但先测试成员匹配可能代价更低。
				 */
				if (opfamilies == NIL)	/* 若尚未计算则进行计算 */
					opfamilies = get_mergejoin_opfamilies(eqop);
				if (equal(opfamilies, ec->ec_opfamilies))
				{
					fkinfo->eclass[colno] = ec;
					fkinfo->fk_eclass_member[colno] = item2_em;
					return ec;
				}
				/* 否则结束此 EC 的处理，继续下一个 */
				break;
			}
		}
	}
	return NULL;
}

/*
 * find_derived_clause_for_ec_member
 * 	  搜索提及给定 EM 的先前派生子句。
 *
 * 该等价类应为 ec_has_const EC，且该 EM 为其中的非常量成员。
 * 这应当能确保仅有一个派生子句提及该 EM（并令其等于一个常量）。
 * 如果找不到此类子句，返回 NULL。
 */
RestrictInfo *
find_derived_clause_for_ec_member(PlannerInfo *root,
								  EquivalenceClass *ec,
								  EquivalenceMember *em)
{
	Assert(ec->ec_has_const);
	Assert(!em->em_is_const);

	return ec_search_derived_clause_for_ems(root, ec, em, NULL, NULL);
}


/*
 * add_child_rel_equivalences
 * 	  搜索引用 child_rel 根父关系的 EC 成员，并添加引用 child_rel 的
 * 	  转换后成员。
 *
 * 注意，除非至少有某种理由相信所生成的 EC 成员会有用，
 * 否则根本不会调用此函数。
 *
 * parent_rel 和 child_rel 本可从 appinfo 推导得出，但既然调用方
 * 已经计算过它们，不妨直接传入。
 *
 * 当 parent_rel 不是顶层基表关系时，不会使用传入的 AppendRelInfo，
 * 因为它给出的是从 parent_rel 出发的映射，而我们需要转换引用顶层父关系的
 * EC 表达式。不过使用它比使用 adjust_appendrel_attrs_multilevel() 更快，
 * 因此只要能用就优先使用它。
 */
void
add_child_rel_equivalences(PlannerInfo *root,
						   AppendRelInfo *appinfo,
						   RelOptInfo *parent_rel,
						   RelOptInfo *child_rel)
{
	Relids		top_parent_relids = child_rel->top_parent_relids;
	Relids		child_relids = child_rel->relids;
	int			i;

	/*
	 * EC 合并应当已完成，因此可以使用父关系的 eclass_indexes 来避免
	 * 遍历全部 root->eq_classes。
	 */
	Assert(root->ec_merging_done);
	Assert(IS_SIMPLE_REL(parent_rel));

	i = -1;
	while ((i = bms_next_member(parent_rel->eclass_indexes, i)) >= 0)
	{
		EquivalenceClass *cur_ec = (EquivalenceClass *) list_nth(root->eq_classes, i);

		/*
		 * 如果此 EC 包含易失性表达式，那么生成子 EM 会非常危险，因此跳过它。
		 * 我们依赖易失性 EC 仅包含一个 EM 这一事实。
		 */
		if (cur_ec->ec_has_volatile)
			continue;

		/* 合理性检查：eclass_indexes 仅包含 parent_rel 的 EC */
		Assert(bms_is_subset(top_parent_relids, cur_ec->ec_relids));

		foreach_node(EquivalenceMember, cur_em, cur_ec->ec_members)
		{
			if (cur_em->em_is_const)
				continue;		/* 此处忽略常量 */

			/* ec_members 中不应存在子成员 */
			Assert(!cur_em->em_is_child);

			/*
			 * 仅考虑引用并可在 child 的最顶层父关系处计算的成员。
			 * 尤其希望排除具有非空 varnullingrels 的父关系 Var。
			 * 如果转换后的表达式不是简单 Var，转换它们可能会失败；
			 * 而且无论如何，这都不会产生对构建子关系计划有任何用处的成员。
			 */
			if (bms_is_subset(cur_em->em_relids, top_parent_relids) &&
				!bms_is_empty(cur_em->em_relids))
			{
				/* 好的，生成转换后的子成员版本 */
				Expr	   *child_expr;
				Relids		new_relids;

				if (parent_rel->reloptkind == RELOPT_BASEREL)
				{
					/* 简单的单层转换 */
					child_expr = (Expr *)
						adjust_appendrel_attrs(root,
											   (Node *) cur_em->em_expr,
											   1, &appinfo);
				}
				else
				{
					/* 必须执行多层转换 */
					child_expr = (Expr *)
						adjust_appendrel_attrs_multilevel(root,
														  (Node *) cur_em->em_expr,
														  child_rel,
														  child_rel->top_parent);
				}

				/*
				 * 转换 em_relids 以保持匹配。注意，此处不要调用 pull_varnos(child_expr)，
				 * 因为例如转换可能已替换为一个常量，而我们不希望将子成员标记为常量。
				 */
				new_relids = bms_difference(cur_em->em_relids,
											top_parent_relids);
				new_relids = bms_add_members(new_relids, child_relids);

				add_child_eq_member(root,
									cur_ec,
									i,
									child_expr,
									new_relids,
									cur_em->em_jdomain,
									cur_em,
									cur_em->em_datatype,
									child_rel->relid);
			}
		}
	}
}

/*
 * add_child_join_rel_equivalences
 * 	  类似 add_child_rel_equivalences()，但用于连接关系
 *
 * 此处查找与顶层父连接关系相关的 EC，并添加引用此子连接关系的
 * 转换后成员表达式。
 *
 * 注意，除非至少有某种理由相信所生成的 EC 成员会有用，
 * 否则根本不会调用此函数。
 */
void
add_child_join_rel_equivalences(PlannerInfo *root,
								int nappinfos, AppendRelInfo **appinfos,
								RelOptInfo *parent_joinrel,
								RelOptInfo *child_joinrel)
{
	Relids		top_parent_relids = child_joinrel->top_parent_relids;
	Relids		child_relids = child_joinrel->relids;
	Bitmapset  *matching_ecs;
	MemoryContext oldcontext;
	int			i;

	Assert(IS_JOIN_REL(child_joinrel) && IS_JOIN_REL(parent_joinrel));

	/* 只需考虑提及父连接关系的 EC */
	matching_ecs = get_eclass_indexes_for_relids(root, top_parent_relids);

	/*
	 * 如果是在 GEQO 连接规划期间调用，仍必须在主规划器上下文中创建任何
	 * 新 EC 成员，以避免在 GEQO 上下文重置后留下损坏的 EC 数据结构。
	 * 这存在问题，因为会在重复的 GEQO 周期中泄漏内存。
	 * 不过就目前而言，内存膨胀好过崩溃。如果这成为实际问题，
	 * 就必须采取措施避免生成重复的 EC 成员。
	 */
	oldcontext = MemoryContextSwitchTo(root->planner_cxt);

	i = -1;
	while ((i = bms_next_member(matching_ecs, i)) >= 0)
	{
		EquivalenceClass *cur_ec = (EquivalenceClass *) list_nth(root->eq_classes, i);

		/*
		 * 如果此 EC 包含易失性表达式，那么生成子 EM 会非常危险，因此跳过它。
		 * 我们依赖易失性 EC 仅包含一个 EM 这一事实。
		 */
		if (cur_ec->ec_has_volatile)
			continue;

		/* 对 get_eclass_indexes_for_relids 结果进行合理性检查 */
		Assert(bms_overlap(top_parent_relids, cur_ec->ec_relids));

		foreach_node(EquivalenceMember, cur_em, cur_ec->ec_members)
		{
			if (cur_em->em_is_const)
				continue;		/* 此处忽略常量 */

			/* ec_members 中不应存在子成员 */
			Assert(!cur_em->em_is_child);

			/*
			 * 可以忽略仅引用单个基表关系的表达式，因为 add_child_rel_equivalences
			 * 应当已经处理过它们。
			 */
			if (bms_membership(cur_em->em_relids) != BMS_MULTIPLE)
				continue;

			/* 此成员是否引用 child 的最顶层父关系？ */
			if (bms_overlap(cur_em->em_relids, top_parent_relids))
			{
				/* 是的，生成转换后的子成员版本 */
				Expr	   *child_expr;
				Relids		new_relids;

				if (parent_joinrel->reloptkind == RELOPT_JOINREL)
				{
					/* 简单的单层转换 */
					child_expr = (Expr *)
						adjust_appendrel_attrs(root,
											   (Node *) cur_em->em_expr,
											   nappinfos, appinfos);
				}
				else
				{
					/* 必须执行多层转换 */
					Assert(parent_joinrel->reloptkind == RELOPT_OTHER_JOINREL);
					child_expr = (Expr *)
						adjust_appendrel_attrs_multilevel(root,
														  (Node *) cur_em->em_expr,
														  child_joinrel,
														  child_joinrel->top_parent);
				}

				/*
				 * 转换 em_relids 以保持匹配。注意，此处不要调用 pull_varnos(child_expr)，
				 * 因为例如转换可能已替换为一个常量，而我们不希望将子成员标记为常量。
				 */
				new_relids = bms_difference(cur_em->em_relids,
											top_parent_relids);
				new_relids = bms_add_members(new_relids, child_relids);

				/*
				 * 将新的子成员添加到 EquivalenceClass 中。由于这是一个具有多个组成
				 * relid 的 RELOPT_OTHER_JOINREL，在等价类中没有理想的存放位置。
				 * 通常，子成员存储在 ec_childmembers[] 数组中与其 relid 对应的元素中，
				 * 但此处有多个组成 relid，因此没有单一的 ec_childmembers[] 数组元素
				 * 可用于存储此成员。为了仍能在遍历 EquivalenceMemberIterator 的循环中
				 * 正确找到该成员，我们选择仅将其存储在 ec_childmembers 数组的第一个组成
				 * relid 槽中。只要 setup_eclass_member_iterator() 的调用方指定了该
				 * RELOPT_OTHER_JOINREL 的全部组成 relid（它们确实会这样做），
				 * 就能够找到该成员。如果选择将该成员存储到所有组成 relid 对应的每个
				 * ec_childmembers[] 元素中，只会导致 eclass_member_iterator_next()
				 * 多次找到同一成员，纯属浪费开销。
				 */
				add_child_eq_member(root,
									cur_ec,
									-1,
									child_expr,
									new_relids,
									cur_em->em_jdomain,
									cur_em,
									cur_em->em_datatype,
									bms_next_member(child_joinrel->relids, -1));
			}
		}
	}

	MemoryContextSwitchTo(oldcontext);
}

/*
 * add_setop_child_rel_equivalences
 * 		为 "child_tlist" 中的每个非 resjunk 目标添加等价类成员，
 * 		加入到对应 setop_pathkey 的 pk_eclass 中的 EquivalenceClass 中。
 *
 * "root" 是属于顶层集合操作的 PlannerInfo。
 * "child_rel" 是我们正在为其添加 EquivalenceMember 的子关系的 RelOptInfo。
 * "child_tlist" 是集合操作子关系的目标列表。我们作为 EquivalenceMember
 * 添加的正是该目标列表中的表达式。
 * "setop_pathkeys" 是一个 PathKey 列表，它必须为 "child_tlist" 中的每个
 * 非 resjunk 目标包含一个条目。
 */
void
add_setop_child_rel_equivalences(PlannerInfo *root, RelOptInfo *child_rel,
								 List *child_tlist, List *setop_pathkeys)
{
	ListCell   *lc;
	ListCell   *lc2 = list_head(setop_pathkeys);

	foreach(lc, child_tlist)
	{
		TargetEntry *tle = lfirst_node(TargetEntry, lc);
		EquivalenceMember *parent_em;
		PathKey    *pk;

		if (tle->resjunk)
			continue;

		if (lc2 == NULL)
			elog(ERROR, "too few pathkeys for set operation");

		pk = lfirst_node(PathKey, lc2);
		parent_em = linitial(pk->pk_eclass->ec_members);

		/*
		 * 可以安全地将 ec_members 列表中的第一个成员作为父成员传入，
		 * 因为它是 generate_union_paths 中最先添加的；同样，JoinDomain
		 * 也可以取该 PathKey 的 EquivalenceClass 的初始成员的 JoinDomain。
		 * 我们将 ec_index 传为 -1，因为我们在循环结束后统一维护 child_rel 的
		 * eclass_indexes。
		 */
		add_child_eq_member(root,
							pk->pk_eclass,
							-1,
							tle->expr,
							child_rel->relids,
							parent_em->em_jdomain,
							parent_em,
							exprType((Node *) tle->expr),
							child_rel->relid);

		lc2 = lnext(setop_pathkeys, lc2);
	}

	/*
	 * transformSetOperationStmt() 确保目标列表从不包含任何 resjunk 列，
	 * 因此 "root" 中存在的所有等价类都必定已在上述循环中获得了新成员。
	 * 将它们添加到 child_rel 的 eclass_indexes 中。
	 */
	child_rel->eclass_indexes = bms_add_range(child_rel->eclass_indexes, 0,
											  list_length(root->eq_classes) - 1);
}

/*
 * setup_eclass_member_iterator
 * 	  设置一个 EquivalenceMemberIterator "it"，以遍历给定 "ec" 中的
 * 	  所有父 EquivalenceMember 以及属于给定 "ec" 的子成员。
 *
 * 该迭代器返回：
 * 	- 直接存储在 "ec" 的 ec_members 中的所有父成员，以及；
 * 	- 通过 add_child_eq_member() 添加到给定 ec、且调用时指定的
 * 	  child_relid 属于 "child_relids" 参数的任何子成员。
 *
 * 注意：
 * 给定的 "child_relids" 在迭代器的生命周期内必须保持已分配且不被修改。
 *
 * 参数：
 * 	"it" 是待设置迭代器的指针。通常在栈上分配。
 * 	"ec" 是要遍历其成员的 EquivalenceClass。
 * 	"child_relids" 是需要返回哪些子成员对应的 relids。
 */
void
setup_eclass_member_iterator(EquivalenceMemberIterator *it,
							 EquivalenceClass *ec, Relids child_relids)
{
	it->ec = ec;
	/* 若该类未设置子成员数组，则无需设置此字段 */
	it->child_relids = ec->ec_childmembers != NULL ? child_relids : NULL;
	it->current_relid = -1;
	it->current_list = ec->ec_members;
	it->current_cell = list_head(it->current_list);
}

/*
 * eclass_member_iterator_next
 * 	  从由 setup_eclass_member_iterator() 设置的 EquivalenceMemberIterator
 * 	  "it" 中获取下一个 EquivalenceMember。若已无剩余成员则返回 NULL，
 * 	  此后调用方不得对该迭代器再次调用 eclass_member_iterator_next()。
 */
EquivalenceMember *
eclass_member_iterator_next(EquivalenceMemberIterator *it)
{
	while (it->current_list != NULL)
	{
		while (it->current_cell != NULL)
		{
			EquivalenceMember *em;

	nextcell:
			em = lfirst_node(EquivalenceMember, it->current_cell);
			it->current_cell = lnext(it->current_list, it->current_cell);
			return em;
		}

		/* 搜索下一个要从中返回成员的列表 */
		while ((it->current_relid = bms_next_member(it->child_relids, it->current_relid)) > 0)
		{
			/*
			 * 出于防御性考虑，以防传入的 relids 超出我们为 ec_childmembers 数组
			 * 分配的大小。
			 */
			if (it->current_relid >= it->ec->ec_childmembers_size)
				return NULL;

			it->current_list = it->ec->ec_childmembers[it->current_relid];

			/* 如果此列表中有成员，则使用它。 */
			if (it->current_list != NIL)
			{
				/* 将 current_cell 指向此列表的头部 */
				it->current_cell = list_head(it->current_list);
				goto nextcell;
			}
		}
		return NULL;
	}

	return NULL;
}

/*
 * generate_implied_equalities_for_column
 * 	  创建可用于特定列的 EC 派生连接子句。
 *
 * indxpath.c 使用它从 EC 中提取可能可走索引的连接子句，外部数据包装器
 * （FDW）也可将其用于类似目的。我们假设只关心单表 Var 上的表达式，
 * 但调用方会提供一个回调函数来精确标识它希望了解哪些此类表达式。
 *
 * 我们假设任何给定的表列/索引列只会出现在一个 EC 中。（除最病态的
 * 情形外应当如此；即使不是，我们反正也在首个匹配项处停止。）因此，
 * 返回的是一个冗余子句列表，将该表列/索引列与已知和它相等的每个其他关系
 * 值分别相等。这些子句中的任意一个都可用于创建参数化路径，同时使用多个
 * 没有价值。（不过，为每个子句分别创建一条参数化路径确实值得，
 * 因为这会带来不同的连接顺序。）
 *
 * 调用方可以传入一个我们不希望与之连接的 Relids 集合，
 * 以省去创建无用子句的开销。
 */
List *
generate_implied_equalities_for_column(PlannerInfo *root,
									   RelOptInfo *rel,
									   ec_matches_callback_type callback,
									   void *callback_arg,
									   Relids prohibited_rels)
{
	List	   *result = NIL;
	bool		is_child_rel = (rel->reloptkind == RELOPT_OTHER_MEMBER_REL);
	Relids		parent_relids;
	int			i;

	/* 此时应该可以安全依赖 eclass_indexes */
	Assert(root->ec_merging_done);

	/* 索引仅在基表关系或 "other" 成员关系上可用。 */
	Assert(IS_SIMPLE_REL(rel));

	/* 如果是子关系，需要知道它的父关系是什么 */
	if (is_child_rel)
		parent_relids = find_childrel_parents(root, rel);
	else
		parent_relids = NULL;	/* 未使用，但让编译器保持安静 */

	i = -1;
	while ((i = bms_next_member(rel->eclass_indexes, i)) >= 0)
	{
		EquivalenceClass *cur_ec = (EquivalenceClass *) list_nth(root->eq_classes, i);
		EquivalenceMemberIterator it;
		EquivalenceMember *cur_em;
		ListCell   *lc2;

		/* 合理性检查：eclass_indexes 仅包含 rel 的 EC */
		Assert(is_child_rel || bms_is_subset(rel->relids, cur_ec->ec_relids));

		/*
		 * 若为常量 EC 或单成员 EC，则不会生成连接子句
		 * （后一项测试也覆盖了易失性情形）
		 */
		if (cur_ec->ec_has_const || list_length(cur_ec->ec_members) <= 1)
			continue;

		/*
		 * 扫描成员，寻找与目标列的匹配项。注意会考虑子 EC 成员，
		 * 但仅当它们属于目标关系时。（与常规成员不同，同一表达式可能是
		 * 多个 EC 的子成员。因此，子关系的目标列匹配到哪一个 EC 可能取决于
		 * 顺序。这有点烦人，但仅发生在边角情形，因此目前我们仅返回第一个
		 * 匹配项。另参见 get_eclass_for_sort_expr。）
		 */
		setup_eclass_member_iterator(&it, cur_ec, rel->relids);
		while ((cur_em = eclass_member_iterator_next(&it)) != NULL)
		{
			if (bms_equal(cur_em->em_relids, rel->relids) &&
				callback(root, rel, cur_ec, cur_em, callback_arg))
				break;
		}

		if (!cur_em)
			continue;

		/*
		 * 找到匹配项。扫描其余 EC 成员并尝试生成连接子句。
		 * 此处忽略子成员。
		 */
		foreach(lc2, cur_ec->ec_members)
		{
			EquivalenceMember *other_em = (EquivalenceMember *) lfirst(lc2);
			Oid			eq_op;
			RestrictInfo *rinfo;

			/* ec_members 中不应存在子成员 */
			Assert(!other_em->em_is_child);

			/* 确保它将是连接到不同关系的连接 */
			if (other_em == cur_em ||
				bms_overlap(other_em->em_relids, rel->relids))
				continue;

			/* 若调用方不希望连接到此关系，则放弃 */
			if (bms_overlap(other_em->em_relids, prohibited_rels))
				continue;

			/*
			 * 此外，如果是子关系，避免生成连接到其父关系的无用连接。
			 */
			if (is_child_rel &&
				bms_overlap(parent_relids, other_em->em_relids))
				continue;

			eq_op = select_equality_operator(cur_ec,
											 cur_em->em_datatype,
											 other_em->em_datatype);
			if (!OidIsValid(eq_op))
				continue;

			/* 设置 parent_ec 以标记其与其他连接子句冗余 */
			rinfo = create_join_clause(root, cur_ec, eq_op,
									   cur_em, other_em,
									   cur_ec);

			result = lappend(result, rinfo);
		}

		/*
		 * 如果因某种原因未能创建任何连接子句，不妨继续扫描各 EC 寻找
		 * 其他匹配。但如果确实创建了任何子句，就已完成，因为不希望返回
		 * 非冗余子句。
		 */
		if (result)
			break;
	}

	return result;
}

/*
 * have_relevant_eclass_joinclause
 * 		检测是否存在可能产生涉及两个给定关系的连接子句的
 * 		EquivalenceClass。
 *
 * 这本质上是 generate_join_implied_equalities() 的大幅精简版本。
 * 注意，偶尔误报 "是" 是可以接受的。因此无需操心诸如缺少跨类型操作符
 * 是否会导致子句实际无法生成之类的细节。漏报也并非总是致命的：
 * 它们会降低（但不会完全阻止）对特定连接路径的探索。
 */
bool
have_relevant_eclass_joinclause(PlannerInfo *root,
								RelOptInfo *rel1, RelOptInfo *rel2)
{
	Bitmapset  *matching_ecs;
	int			i;

	/*
	 * 仅检查同时提及 rel1 和 rel2 的等价类。
	 *
	 * 注意，我们不考虑某个等价类生成仅提及其中一个关系加上可由它们
	 * 组成的外连接的 "连接" 子句的可能性。虽然此类子句在组成该外连接时
	 * 必须正确强制执行，但它们似乎不足以成为将该连接优先于其他连接的理由。
	 * 连接顺序规则会在必要时强制执行该连接。
	 */
	matching_ecs = get_common_eclass_indexes(root, rel1->relids,
											 rel2->relids);

	i = -1;
	while ((i = bms_next_member(matching_ecs, i)) >= 0)
	{
		EquivalenceClass *ec = (EquivalenceClass *) list_nth(root->eq_classes,
															 i);

		/*
		 * 合理性检查：get_common_eclass_indexes 仅返回同时包含两个关系的 EC。
		 */
		Assert(bms_overlap(rel1->relids, ec->ec_relids));
		Assert(bms_overlap(rel2->relids, ec->ec_relids));

		/*
		 * 若为单成员则不会生成连接子句（此测试也覆盖了易失性情形）
		 */
		if (list_length(ec->ec_members) <= 1)
			continue;

		/*
		 * 无需检查 EC 的各个成员，因为我们只关心每个关系是否与至少一个成员的
		 * relids 重叠，而 get_common_eclass_indexes() 以及上文的单成员检查
		 * 足以证明这一点。（与 have_relevant_joinclause() 一样，不要求 EC
		 * 能够形成恰好关联这两个给定关系的连接子句，只要能形成提及两者的
		 * 连接子句即可；若两者均与 ec_relids 重叠，这一点必然成立。）
		 *
		 * 注意我们不检查 ec_broken；若要检查，就需要一条单独的代码路径来遍历
		 * ec_sources。反正直接检查成员关系作为可能略显乐观的启发式判断是可行的。
		 *
		 * 我们也不检查 ec_has_const，尽管常量等价类不会生成真正的连接子句。
		 * 这是因为如果存在 "WHERE a.x = b.y and a.x = 42"，仍值得考虑在 a 和 b
		 * 之间进行连接，因为连接结果可能很小，即便最终会变成无条件的嵌套循环。
		 */

		return true;
	}

	return false;
}


/*
 * has_relevant_eclass_joinclause
 * 		检测是否存在可能产生涉及给定关系与其他任意关系的连接子句的
 * 		EquivalenceClass。
 *
 * 这与 have_relevant_eclass_joinclause 相同，只是另一个关系隐式定义为
 * "查询中的所有其他内容"。
 */
bool
has_relevant_eclass_joinclause(PlannerInfo *root, RelOptInfo *rel1)
{
	Bitmapset  *matched_ecs;
	int			i;

	/* 仅检查提及 rel1 的等价类 */
	matched_ecs = get_eclass_indexes_for_relids(root, rel1->relids);

	i = -1;
	while ((i = bms_next_member(matched_ecs, i)) >= 0)
	{
		EquivalenceClass *ec = (EquivalenceClass *) list_nth(root->eq_classes,
															 i);

		/*
		 * 若为单成员则不会生成连接子句（此测试也覆盖了易失性情形）
		 */
		if (list_length(ec->ec_members) <= 1)
			continue;

		/*
		 * 根据 have_relevant_eclass_joinclause 中的注释，只要找到同时提及
		 * 此关系和某个其他关系的 EC 即可。
		 */
		if (!bms_is_subset(ec->ec_relids, rel1->relids))
			return true;
	}

	return false;
}


/*
 * eclass_useful_for_merging
 * 	  检测该 EC 是否可能针对指定关系产生任何可归并连接的连接子句。
 *
 * 这只是一个启发式测试，无需精确；误报 "是" 好过误报 "否"。
 * 因此无需操心诸如缺少跨类型操作符是否会导致子句实际无法生成之类的细节。
 */
bool
eclass_useful_for_merging(PlannerInfo *root,
						  EquivalenceClass *eclass,
						  RelOptInfo *rel)
{
	Relids		relids;
	ListCell   *lc;

	Assert(!eclass->ec_merged);

	/*
	 * 若为常量 EC 或单成员 EC，则不会生成连接子句
	 * （后一项测试也覆盖了易失性情形）
	 */
	if (eclass->ec_has_const || list_length(eclass->ec_members) <= 1)
		return false;

	/*
	 * 注意我们不检查 ec_broken；若要检查，就需要一条单独的代码路径来遍历
	 * ec_sources。反正直接检查成员作为可能略显乐观的启发式判断是可行的。
	 */

	/* 若指定关系是子关系，则必须考虑最顶层父关系 */
	if (IS_OTHER_REL(rel))
	{
		Assert(!bms_is_empty(rel->top_parent_relids));
		relids = rel->top_parent_relids;
	}
	else
		relids = rel->relids;

	/* 若 rel 已包含该等价类的全部成员，则无需搜索 */
	if (bms_is_subset(eclass->ec_relids, relids))
		return false;

	/*
	 * 要进行连接，需要一个不在给定关系中的成员。此处忽略子成员。
	 */
	foreach(lc, eclass->ec_members)
	{
		EquivalenceMember *cur_em = (EquivalenceMember *) lfirst(lc);

		/* ec_members 中不应存在子成员 */
		Assert(!cur_em->em_is_child);

		if (!bms_overlap(cur_em->em_relids, relids))
			return true;
	}

	return false;
}


/*
 * is_redundant_derived_clause
 * 		测试 rinfo 是否与 clauselist 中任一子句派生自同一 EC；
 * 		若是，则可认为它表示的条件与列表中的该成员冗余。
 */
bool
is_redundant_derived_clause(RestrictInfo *rinfo, List *clauselist)
{
	EquivalenceClass *parent_ec = rinfo->parent_ec;
	ListCell   *lc;

	/* 若不是来自某个 EC 的可能冗余子句，则直接返回 false */
	if (parent_ec == NULL)
		return false;

	foreach(lc, clauselist)
	{
		RestrictInfo *otherrinfo = (RestrictInfo *) lfirst(lc);

		if (otherrinfo->parent_ec == parent_ec)
			return true;
	}

	return false;
}

/*
 * is_redundant_with_indexclauses
 * 		测试 rinfo 是否与 IndexClause 列表中的任一子句冗余。
 * 		此处为方便起见，同时测试简单同一性，以及是否与列表中的任一成员
 * 		派生自同一 EC。
 */
bool
is_redundant_with_indexclauses(RestrictInfo *rinfo, List *indexclauses)
{
	EquivalenceClass *parent_ec = rinfo->parent_ec;
	ListCell   *lc;

	foreach(lc, indexclauses)
	{
		IndexClause *iclause = lfirst_node(IndexClause, lc);
		RestrictInfo *otherrinfo = iclause->rinfo;

		/* 若索引子句是有损的（lossy），它不会精确强制执行该条件 */
		if (iclause->lossy)
			continue;

		/* 若为同一子句则匹配（指针相等应当足够） */
		if (rinfo == otherrinfo)
			return true;
		/* 若派生自同一 EC 则匹配 */
		if (parent_ec && otherrinfo->parent_ec == parent_ec)
			return true;

		/*
		 * 无需查看 iclause->indexquals 中的派生子句；若父子句不匹配，
		 * 它们也不可能匹配。
		 */
	}

	return false;
}

/*
 * get_eclass_indexes_for_relids
 * 		构建并返回一个 Bitmapset，包含提及这些 relids 中任一关系的所有
 * 		等价类在 root 的 eq_classes 列表中的索引
 */
static Bitmapset *
get_eclass_indexes_for_relids(PlannerInfo *root, Relids relids)
{
	Bitmapset  *ec_indexes = NULL;
	int			i = -1;

	/* 此时应该可以安全依赖 eclass_indexes */
	Assert(root->ec_merging_done);

	while ((i = bms_next_member(relids, i)) > 0)
	{
		RelOptInfo *rel = root->simple_rel_array[i];

		/* 忽略 RTE_GROUP RTE */
		if (i == root->group_rtindex)
			continue;

		if (rel == NULL)		/* 必须是外连接 */
		{
			Assert(bms_is_member(i, root->outer_join_rels));
			continue;
		}

		ec_indexes = bms_add_members(ec_indexes, rel->eclass_indexes);
	}
	return ec_indexes;
}

/*
 * get_common_eclass_indexes
 * 		构建并返回一个 Bitmapset，包含同时提及 relids1 和 relids2 中
 * 		关系的所有等价类在 root 的 eq_classes 列表中的索引。
 */
static Bitmapset *
get_common_eclass_indexes(PlannerInfo *root, Relids relids1, Relids relids2)
{
	Bitmapset  *rel1ecs;
	Bitmapset  *rel2ecs;
	int			relid;

	rel1ecs = get_eclass_indexes_for_relids(root, relids1);

	/*
	 * 当 relids2 是单元素集合时，可以直接使用该关系的 eclass_indexes。
	 */
	if (bms_get_singleton_member(relids2, &relid))
		rel2ecs = root->simple_rel_array[relid]->eclass_indexes;
	else
		rel2ecs = get_eclass_indexes_for_relids(root, relids2);

	/* 计算并返回公共 EC 索引，复用左侧输入。 */
	return bms_int_members(rel1ecs, rel2ecs);
}

/*
 * ec_build_derives_hash
 * 	  构建用于派生子句查找的辅助哈希表。
 */
static void
ec_build_derives_hash(PlannerInfo *root, EquivalenceClass *ec)
{
	Assert(!ec->ec_derives_hash);

	/*
	 * 创建哈希表。
	 *
	 * 我们将 list_length(ec->ec_derives_list) 作为初始大小传入。
	 * simplehash 会将其除以填充因子（通常为 0.9）并向上取整到下一个
	 * 2 的幂，因此在阈值附近通常会得到至少 64 个桶。
	 * 这避免了立即扩容，又无需硬编码特定大小。
	 */
	ec->ec_derives_hash = derives_create(root->planner_cxt,
										 list_length(ec->ec_derives_list),
										 NULL);

	foreach_node(RestrictInfo, rinfo, ec->ec_derives_list)
		ec_add_clause_to_derives_hash(ec, rinfo);
}

/*
 * ec_add_derived_clause
 * 		将子句添加到给定 EquivalenceClass 的派生子句集合中。
 * 		始终追加到 ec_derives_list；若存在 ec_derives_hash，则同时加入其中。
 *
 * 同时断言派生子句的预期不变式。
 */
static void
ec_add_derived_clause(EquivalenceClass *ec, RestrictInfo *clause)
{
	/*
	 * 常量（若存在）始终放在右侧（RHS）；参见
	 * generate_base_implied_equalities_const()。左侧（LHS）绝不为常量。
	 */
	Assert(!clause->left_em->em_is_const);

	/*
	 * 包含常量的子句绝不会被视作冗余，因此不会设置 parent_ec。
	 */
	Assert(!clause->parent_ec || !clause->right_em->em_is_const);

	ec->ec_derives_list = lappend(ec->ec_derives_list, clause);
	if (ec->ec_derives_hash)
		ec_add_clause_to_derives_hash(ec, clause);
}

/*
 * ec_add_derived_clauses
 * 		将子句列表添加到由给定 EquivalenceClass 派生的子句集合中；
 * 		按需加入列表和哈希表。
 *
 * 此函数与 ec_add_derived_clause() 类似，但针对一次性向
 * ec_derives_list 添加多个子句进行了优化。此处不重复
 * ec_add_derived_clause() 中的断言，因为假定输入子句已经过验证。
 */
static void
ec_add_derived_clauses(EquivalenceClass *ec, List *clauses)
{
	ec->ec_derives_list = list_concat(ec->ec_derives_list, clauses);
	if (ec->ec_derives_hash)
		foreach_node(RestrictInfo, rinfo, clauses)
			ec_add_clause_to_derives_hash(ec, rinfo);
}

/*
 * fill_ec_derives_key
 * 		为 ec_derives_hash 查找或插入计算规范键。
 *
 * 派生子句通过一对 EquivalenceMember 和一个父 EquivalenceClass 查找。
 * 为避免存储或搜索两种 EM 顺序，我们将键规范化：
 *
 * - 对于涉及两个非常量 EM 的子句，em1 设为内存地址较低的 EM，
 *   em2 设为另一个 EM。
 * - 对于涉及常量 EM 的子句，调用方必须将非常量 EM 作为 leftem 传入，
 *   并将 rightem 设为 NULL；随后我们将 em1 = NULL 且 em2 = leftem。
 */
static inline void
fill_ec_derives_key(ECDerivesKey *key,
					EquivalenceMember *leftem,
					EquivalenceMember *rightem,
					EquivalenceClass *parent_ec)
{
	Assert(leftem);				/* 查找或插入时始终需要 */

	if (rightem == NULL)
	{
		key->em1 = NULL;
		key->em2 = leftem;
	}
	else if (leftem < rightem)
	{
		key->em1 = leftem;
		key->em2 = rightem;
	}
	else
	{
		key->em1 = rightem;
		key->em2 = leftem;
	}
	key->parent_ec = parent_ec;
}

/*
 * ec_add_clause_to_derives_hash
 * 		将派生子句添加到给定 EquivalenceClass 的 ec_derives_hash 中。
 *
 * 每个子句都与一个规范化键关联。对于包含常量的子句，
 * 仅使用非常量 EM 进行查找；参见 fill_ec_derives_key() 中的注释。
 */
static void
ec_add_clause_to_derives_hash(EquivalenceClass *ec, RestrictInfo *rinfo)
{
	ECDerivesKey key;
	ECDerivesEntry *entry;
	bool		found;

	/*
	 * 常量始终放在右侧（RHS）；参见 generate_base_implied_equalities_const()。
	 */
	Assert(!rinfo->left_em->em_is_const);

	/*
	 * 包含常量的子句绝不会被视作冗余，因此不会设置 parent_ec。
	 */
	Assert(!rinfo->parent_ec || !rinfo->right_em->em_is_const);

	/*
	 * 参见 fill_ec_derives_key() 了解详情：我们使用规范化键以避免存储
	 * 两种 EM 顺序。对于常量 EM，键中仅包含非常量 EM。
	 */
	fill_ec_derives_key(&key,
						rinfo->left_em,
						rinfo->right_em->em_is_const ? NULL : rinfo->right_em,
						rinfo->parent_ec);
	entry = derives_insert(ec->ec_derives_hash, key, &found);
	Assert(!found);
	entry->rinfo = rinfo;
}

/*
 * ec_clear_derived_clauses
 *      重置 ec_derives_list 和 ec_derives_hash。
 *
 * 我们显式销毁哈希表，因为它可能占用大量空间。该列表保存相同的条目集合，
 * 当涉及数千个分区时可能同样庞大，因此我们也释放它——尽管我们通常不释放列表。
 */
static void
ec_clear_derived_clauses(EquivalenceClass *ec)
{
	list_free(ec->ec_derives_list);
	ec->ec_derives_list = NIL;

	if (ec->ec_derives_hash)
	{
		derives_destroy(ec->ec_derives_hash);
		ec->ec_derives_hash = NULL;
	}
}

/*
 * ec_search_clause_for_ems
 * 		从 ec_sources 或 ec_derives 中搜索使给定的一对
 * 		EquivalenceMember 相等的现有 RestrictInfo。
 *
 * 返回操作数按给定顺序或交换顺序匹配的子句。我们过去要求操作符 OID 匹配，
 * 但已放弃该要求，因为此处出现任何语义不同的操作符都将表明操作符族已损坏。
 *
 * 如果找不到匹配子句，返回 NULL。
 */
static RestrictInfo *
ec_search_clause_for_ems(PlannerInfo *root, EquivalenceClass *ec,
						 EquivalenceMember *leftem, EquivalenceMember *rightem,
						 EquivalenceClass *parent_ec)
{
	/* 检查原始来源子句 */
	foreach_node(RestrictInfo, rinfo, ec->ec_sources)
	{
		if (rinfo->left_em == leftem &&
			rinfo->right_em == rightem &&
			rinfo->parent_ec == parent_ec)
			return rinfo;
		if (rinfo->left_em == rightem &&
			rinfo->right_em == leftem &&
			rinfo->parent_ec == parent_ec)
			return rinfo;
	}

	/* 在 ec_sources 中未找到；搜索派生子句 */
	return ec_search_derived_clause_for_ems(root, ec, leftem, rightem,
											parent_ec);
}

/*
 * ec_search_derived_clause_for_ems
 * 		搜索两个 EquivalenceMember 之间现有的派生子句。
 *
 * 如果派生子句数量超过阈值，则切换为哈希表查找；
 * 否则线性扫描 ec_derives_list。
 *
 * 涉及常量的子句通过将非常量 EM 作为 leftem 传入、并将 rightem 设为 NULL
 * 来查找。这种情况下，预期找到一个常量在右侧（RHS）的子句。
 *
 * 搜索列表时，我们将每个给定的 EM 与每个子句的两侧进行比较。
 * 但对于哈希表查找，则构造规范化键并执行单次查找。
 */
static RestrictInfo *
ec_search_derived_clause_for_ems(PlannerInfo *root, EquivalenceClass *ec,
								 EquivalenceMember *leftem,
								 EquivalenceMember *rightem,
								 EquivalenceClass *parent_ec)
{
	/* 当列表变得 "过长" 时切换为使用哈希查找。 */
	if (!ec->ec_derives_hash &&
		list_length(ec->ec_derives_list) >= EC_DERIVES_HASH_THRESHOLD)
		ec_build_derives_hash(root, ec);

	/* 若哈希表可用则执行哈希表查找 */
	if (ec->ec_derives_hash)
	{
		ECDerivesKey key;
		RestrictInfo *rinfo;
		ECDerivesEntry *entry;

		fill_ec_derives_key(&key, leftem, rightem, parent_ec);
		entry = derives_lookup(ec->ec_derives_hash, key);
		if (entry)
		{
			rinfo = entry->rinfo;
			Assert(rinfo);
			Assert(rightem || rinfo->right_em->em_is_const);
			return rinfo;
		}
	}
	else
	{
		/* 回退为在 ec_derives_list 上线性搜索 */
		foreach_node(RestrictInfo, rinfo, ec->ec_derives_list)
		{
			/* 处理特殊情形：仅通过非常量 EM 查找 */
			if (!rightem &&
				rinfo->left_em == leftem)
			{
				Assert(rinfo->right_em->em_is_const);
				return rinfo;
			}
			if (rinfo->left_em == leftem &&
				rinfo->right_em == rightem &&
				rinfo->parent_ec == parent_ec)
				return rinfo;
			if (rinfo->left_em == rightem &&
				rinfo->right_em == leftem &&
				rinfo->parent_ec == parent_ec)
				return rinfo;
		}
	}

	return NULL;
}
