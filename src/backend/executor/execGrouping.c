/*-------------------------------------------------------------------------
 *
 * execGrouping.c
 * 	  用于分组、哈希与聚合的执行器辅助例程
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/execGrouping.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include <math.h>

#include "access/htup_details.h"
#include "access/parallel.h"
#include "common/hashfn.h"
#include "executor/executor.h"
#include "miscadmin.h"
#include "utils/lsyscache.h"

static int	TupleHashTableMatch(struct tuplehash_hash *tb, MinimalTuple tuple1, MinimalTuple tuple2);
static inline uint32 TupleHashTableHash_internal(struct tuplehash_hash *tb,
												 MinimalTuple tuple);
static inline TupleHashEntry LookupTupleHashEntry_internal(TupleHashTable hashtable,
														   TupleTableSlot *slot,
														   bool *isnew, uint32 hash);

/*
 * 定义用于元组哈希表代码生成的参数。该接口*也*在 execnodes.h 中声明
 * （以生成外部可见的类型）。
 */
#define SH_PREFIX tuplehash
#define SH_ELEMENT_TYPE TupleHashEntryData
#define SH_KEY_TYPE MinimalTuple
#define SH_KEY firstTuple
#define SH_HASH_KEY(tb, key) TupleHashTableHash_internal(tb, key)
#define SH_EQUAL(tb, a, b) TupleHashTableMatch(tb, a, b) == 0
#define SH_SCOPE extern
#define SH_STORE_HASH
#define SH_GET_HASH(tb, a) a->hash
#define SH_DEFINE
#include "lib/simplehash.h"


/*****************************************************************************
 * 		用于将元组分组在一起的辅助例程
 *****************************************************************************/

/*
 * execTuplesMatchPrepare
 * 		构建可使用 ExecQual() 求值的表达式，用于返回
 * 		ExprContext 的内/外元组是否 NOT DISTINCT。
 */
ExprState *
execTuplesMatchPrepare(TupleDesc desc,
					   int numCols,
					   const AttrNumber *keyColIdx,
					   const Oid *eqOperators,
					   const Oid *collations,
					   PlanState *parent)
{
	Oid		   *eqFunctions;
	int			i;
	ExprState  *expr;

	if (numCols == 0)
		return NULL;

	eqFunctions = (Oid *) palloc(numCols * sizeof(Oid));

	/* 查找等值比较函数 */
	for (i = 0; i < numCols; i++)
		eqFunctions[i] = get_opcode(eqOperators[i]);

	/* 构建实际表达式 */
	expr = ExecBuildGroupingEqual(desc, desc, NULL, NULL,
								  numCols, keyColIdx, eqFunctions, collations,
								  parent);

	return expr;
}

/*
 * execTuplesHashPrepare
 * 		查找 TupleHashTable 所需的等值比较函数和哈希函数。
 *
 * 这与 execTuplesMatchPrepare 类似，但我们还需要找到与等值操作符
 * 关联的哈希函数。*eqFunctions 和 *hashFunctions 接收 palloc 分配的结果数组。
 *
 * 注意：我们预期传入的操作符不是跨类型比较。
 */
void
execTuplesHashPrepare(int numCols,
					  const Oid *eqOperators,
					  Oid **eqFuncOids,
					  FmgrInfo **hashFunctions)
{
	int			i;

	*eqFuncOids = (Oid *) palloc(numCols * sizeof(Oid));
	*hashFunctions = (FmgrInfo *) palloc(numCols * sizeof(FmgrInfo));

	for (i = 0; i < numCols; i++)
	{
		Oid			eq_opr = eqOperators[i];
		Oid			eq_function;
		Oid			left_hash_function;
		Oid			right_hash_function;

		eq_function = get_opcode(eq_opr);
		if (!get_op_hash_functions(eq_opr,
								   &left_hash_function, &right_hash_function))
			elog(ERROR, "could not find hash function for hash operator %u",
				 eq_opr);
		/* 这里不支持跨类型情况 */
		Assert(left_hash_function == right_hash_function);
		(*eqFuncOids)[i] = eq_function;
		fmgr_info(right_hash_function, &(*hashFunctions)[i]);
	}
}


/*****************************************************************************
 * 		用于全内存哈希表的辅助例程
 *
 * 这些例程构建用于将元组分组在一起的哈希表（例如用于哈希聚合）。
 * 对于传入的每一组互不相同（not-distinct）的元组，表中都有一个条目。
 *****************************************************************************/

/*
 * 构造一个空的 TupleHashTable
 *
 * 	parent：将拥有此哈希表的 PlanState 节点
 * 	inputDesc：输入元组的元组描述符
 * 	inputOps：输入元组的槽操作（slot ops）；若未知或不固定则为 NULL
 * 	numCols：要比较的列数（后续 4 个数组的长度）
 * 	keyColIdx：要比较的元组列索引
 * 	eqfuncoids：要使用的等值比较函数的 OID
 * 	hashfunctions：要使用的特定于数据类型的哈希函数的 FmgrInfo
 * 	collations：比较时要使用的排序规则
 * 	nelements：哈希表大小的初始估算值
 * 	additionalsize：可与哈希条目一同存储的数据大小
 * 	metacxt：用于长期数据与 simplehash 表的内存上下文
 * 	tuplescxt：用于存储哈希化元组本身的内存上下文
 * 	tempcxt：用于求值哈希函数和比较函数的短期内存上下文
 * 	use_variable_hash_iv：若为 true，则按并行工作进程调整哈希 IV
 *
 * hashfunctions 数组可使用 execTuplesHashPrepare() 生成。请注意它们
 * 不是跨类型函数，而是预期在两侧都看到表的数据类型。
 *
 * 请注意，keyColIdx、hashfunctions 和 collations 数组必须分配在
 * 生命周期至少与哈希表相同的存储空间中。
 *
 * metacxt 和 tuplescxt 是分离的，因为通常希望 tuplescxt 使用 BumpContext
 * 以避免内存浪费，而 metacxt 必须支持 pfree，以便在 simplehash 表需要扩容时
 * 释放旧表。（我们可以通过在内部管理 tuplescxt 来简化 TupleHashTable 的 API，
 * 但这对 nodeAgg.c 和 nodeSubplan.c 不利，因为它们将单个 tuplescxt 用于多个
 * 需要一起重置的 TupleHashTable。）
 *
 * LookupTupleHashEntry、FindTupleHashEntry 及相关函数可能会在 tempcxt 中
 * 泄漏内存。调用方有责任相当频繁地重置该上下文，通常是每处理一个元组重置一次。
 * （我们这样做，而不是在哈希表内部管理额外上下文，因为在许多情况下，调用方可以
 * 指定一个本身无论如何都需要按元组重置的 tempcxt。）
 *
 * 目前我们不提供 DestroyTupleHashTable 功能；哈希表将在销毁 metacxt 时
 * 一并清理。（有些调用方会显式删除 tuplescxt，不过只要确保它是 metacxt 的
 * 子上下文就足够了。）只要表达式求值基础设施的行为仍然类似，就没有太大必要
 * 在这里做得更复杂。
 */
TupleHashTable
BuildTupleHashTable(PlanState *parent,
					TupleDesc inputDesc,
					const TupleTableSlotOps *inputOps,
					int numCols,
					AttrNumber *keyColIdx,
					const Oid *eqfuncoids,
					FmgrInfo *hashfunctions,
					Oid *collations,
					double nelements,
					Size additionalsize,
					MemoryContext metacxt,
					MemoryContext tuplescxt,
					MemoryContext tempcxt,
					bool use_variable_hash_iv)
{
	TupleHashTable hashtable;
	uint32		nbuckets;
	MemoryContext oldcontext;
	uint32		hash_iv = 0;

	/*
	 * tuplehash_create 需要一个 uint32 元素计数，因此我们最好将传入的
	 * nelements 钳制到该范围内。既然必须这么做，不妨也防范一下诸如 0 或 NaN
	 * 之类的完全异常输入。但在这里强制执行诸如不超过 hash_mem 之类的约束
	 * 并不是我们的职责：调用方应该已经处理过这一点，而且我们没有足够的信息
	 * 来事后重新判断。
	 */
	if (isnan(nelements) || nelements <= 0)
		nbuckets = 1;
	else if (nelements >= PG_UINT32_MAX)
		nbuckets = PG_UINT32_MAX;
	else
		nbuckets = (uint32) nelements;

	/* tuplescxt 必须独立，否则 ResetTupleHashTable 会出错 */
	Assert(metacxt != tuplescxt);

	/* 确保 additionalsize 按 maxalign 对齐 */
	additionalsize = MAXALIGN(additionalsize);

	oldcontext = MemoryContextSwitchTo(metacxt);

	hashtable = palloc_object(TupleHashTableData);

	hashtable->numCols = numCols;
	hashtable->keyColIdx = keyColIdx;
	hashtable->tab_collations = collations;
	hashtable->tuplescxt = tuplescxt;
	hashtable->tempcxt = tempcxt;
	hashtable->additionalsize = additionalsize;
	hashtable->tableslot = NULL;	/* 将在首次查找时创建 */
	hashtable->inputslot = NULL;
	hashtable->in_hash_expr = NULL;
	hashtable->cur_eq_func = NULL;

	/*
	 * 如果正在使用并行执行，即使领导后端自己在执行扫描，我们也不希望在所有
	 * 工作进程中以完全相同的方式创建哈希表。由于哈希表是按键空间顺序遍历的，
	 * 在所有进程中以相同方式创建很可能会在初始低估表大小时导致哈希表"不均衡"。
	 */
	if (use_variable_hash_iv)
		hash_iv = murmurhash32(ParallelWorkerNumber);

	hashtable->hashtab = tuplehash_create(metacxt, nbuckets, hashtable);

	/*
	 * 仅为安全起见拷贝输入元组描述符 --- 我们假设所有输入元组都具有等价的描述符。
	 */
	hashtable->tableslot = MakeSingleTupleTableSlot(CreateTupleDescCopy(inputDesc),
													&TTSOpsMinimalTuple);

	/* 为所有列构建哈希 ExprState */
	hashtable->tab_hash_expr = ExecBuildHash32FromAttrs(inputDesc,
														inputOps,
														hashfunctions,
														collations,
														numCols,
														keyColIdx,
														parent,
														hash_iv);

	/* 为所有列构建比较器 */
	hashtable->tab_eq_func = ExecBuildGroupingEqual(inputDesc, inputDesc,
													inputOps,
													&TTSOpsMinimalTuple,
													numCols,
													keyColIdx, eqfuncoids, collations,
													parent);

	/*
	 * 虽然不够美观，但不关闭此上下文而改用依赖包含它的内存上下文被重置
	 * 是可以接受的，因为 ExecBuildGroupingEqual() 只构建调用函数的非常简单的
	 * 表达式（即不会用到 RegisterExprContextCallback()）。
	 */
	hashtable->exprcontext = CreateStandaloneExprContext();

	MemoryContextSwitchTo(oldcontext);

	return hashtable;
}

/*
 * 将哈希表的内容重置为空，同时保留所有非内容状态。
 *
 * 注意：在多个 TupleHashTable 共享一个 tuplescxt 的用法中，所有哈希表
 * 必须一起重置，因为第一个哈希表的重置调用会销毁它们全部的数据。对剩余
 * 哈希表的额外重置调用会冗余地重置 tuplescxt，但鉴于 mcxt.c 中的 isReset
 * 标志，这足够廉价，无需刻意避免。
 */
void
ResetTupleHashTable(TupleHashTable hashtable)
{
	tuplehash_reset(hashtable->hashtab);
	MemoryContextReset(hashtable->tuplescxt);
}

/*
 * 估算拥有 nentries 个条目的 TupleHashTable 所需的空间大小，前提是元组
 * 的平均数据宽度为 tupleWidth，且调用方要求每个条目额外保留 additionalsize
 * 字节的空间。
 *
 * 如果结果会溢出 size_t，则返回 SIZE_MAX。
 *
 * nentries 的类型为 "double"，因为该函数用于规划器，而规划器通常使用
 * double 类型的行数估算值。因此我们需要在某处将其钳制为整数，不如就在
 * 这里做。我们确实预期该值不是 NaN 或负数，否则结果将是垃圾值。
 */
Size
EstimateTupleHashTableSpace(double nentries,
							Size tupleWidth,
							Size additionalsize)
{
	Size		sh_space;
	double		tuples_space;

	/* 首先估算 simplehash 表所需的空间 */
	sh_space = tuplehash_estimate_space(nentries);

	/* 如果那部分已经太大，就直接放弃 */
	if (sh_space >= SIZE_MAX)
		return sh_space;

	/*
	 * 计算哈希化元组及其附加数据所需的空间。nentries 必须大致合理，
	 * 因此计算此乘积应当是安全的。
	 *
	 * 我们假设哈希化元组将保存在 BumpContext 中，以便没有额外的每元组开销。
	 *
	 * （注意，这仅在关闭 MEMORY_CONTEXT_CHECKING 时才准确，否则 bump.c 会为
	 * 每个元组添加一个 MemoryChunk 头。不过，让调试构建做出与生产构建不同的
	 * 规划选择似乎并不可取，因此我们始终假设生产构建的行为。）
	 */
	tuples_space = nentries * (MAXALIGN(SizeofMinimalTupleHeader) +
							   MAXALIGN(tupleWidth) +
							   MAXALIGN(additionalsize));

	/*
	 * 检查 size_t 溢出。这段代码比看起来更棘手，因为在 64 位机器上 SIZE_MAX
	 * 无法用 double 精确表示。我们必须显式强制转换以抑制编译器关于不精确转换的
	 * 警告，并且必须相信任何严格小于 "(double) SIZE_MAX" 的 double 值都会转换
	 * 为一个可表示的 size_t 值。
	 */
	if (sh_space + tuples_space >= (double) SIZE_MAX)
		return SIZE_MAX;

	/* 我们不费心估算各种杂项开销数据的大小 */
	return (Size) (sh_space + tuples_space);
}

/*
 * 查找或创建包含给定元组的元组组的哈希表条目。该元组必须与哈希表条目
 * 类型相同。
 *
 * 如果 isnew 为 NULL，我们不创建新条目；若未找到匹配项则返回 NULL。
 *
 * 如果 hash 不为 NULL，我们会将其设置为计算得到的哈希值。这允许调用方
 * 即使在没有返回条目时也能获取哈希值。
 *
 * 如果 isnew 不为 NULL，则在没有匹配现有条目时创建一个新条目。返回时，
 * 若条目为新建则 *isnew 为 true，若已存在则为 false。新条目中的附加数据
 * 已清零。
 */
TupleHashEntry
LookupTupleHashEntry(TupleHashTable hashtable, TupleTableSlot *slot,
					 bool *isnew, uint32 *hash)
{
	TupleHashEntry entry;
	MemoryContext oldContext;
	uint32		local_hash;

	/* 需要在短期内存上下文中运行哈希函数 */
	oldContext = MemoryContextSwitchTo(hashtable->tempcxt);

	/* 设置哈希函数和匹配函数所需的数据 */
	hashtable->inputslot = slot;
	hashtable->in_hash_expr = hashtable->tab_hash_expr;
	hashtable->cur_eq_func = hashtable->tab_eq_func;

	local_hash = TupleHashTableHash_internal(hashtable->hashtab, NULL);
	entry = LookupTupleHashEntry_internal(hashtable, slot, isnew, local_hash);

	if (hash != NULL)
		*hash = local_hash;

	Assert(entry == NULL || entry->hash == local_hash);

	MemoryContextSwitchTo(oldContext);

	return entry;
}

/*
 * 计算元组的哈希值
 */
uint32
TupleHashTableHash(TupleHashTable hashtable, TupleTableSlot *slot)
{
	MemoryContext oldContext;
	uint32		hash;

	hashtable->inputslot = slot;
	hashtable->in_hash_expr = hashtable->tab_hash_expr;

	/* 需要在短期内存上下文中运行哈希函数 */
	oldContext = MemoryContextSwitchTo(hashtable->tempcxt);

	hash = TupleHashTableHash_internal(hashtable->hashtab, NULL);

	MemoryContextSwitchTo(oldContext);

	return hash;
}

/*
 * LookupTupleHashEntry 的一个变体，供已计算过哈希值的调用方使用。
 */
TupleHashEntry
LookupTupleHashEntryHash(TupleHashTable hashtable, TupleTableSlot *slot,
						 bool *isnew, uint32 hash)
{
	TupleHashEntry entry;
	MemoryContext oldContext;

	/* 需要在短期内存上下文中运行哈希函数 */
	oldContext = MemoryContextSwitchTo(hashtable->tempcxt);

	/* 设置哈希函数和匹配函数所需的数据 */
	hashtable->inputslot = slot;
	hashtable->in_hash_expr = hashtable->tab_hash_expr;
	hashtable->cur_eq_func = hashtable->tab_eq_func;

	entry = LookupTupleHashEntry_internal(hashtable, slot, isnew, hash);
	Assert(entry == NULL || entry->hash == hash);

	MemoryContextSwitchTo(oldContext);

	return entry;
}

/*
 * 搜索与给定元组匹配的哈希表条目。如果没有匹配项，则不创建条目。
 * 这与 LookupTupleHashEntry 不创建条目的情形类似，区别在于它支持跨类型
 * 比较，即给定元组与表条目的类型不同。调用方必须为输入元组提供哈希
 * ExprState 以及等值比较 ExprState，因为它们可能不同于表的内部函数。
 */
TupleHashEntry
FindTupleHashEntry(TupleHashTable hashtable, TupleTableSlot *slot,
				   ExprState *eqcomp,
				   ExprState *hashexpr)
{
	TupleHashEntry entry;
	MemoryContext oldContext;
	MinimalTuple key;

	/* 需要在短期内存上下文中运行哈希函数 */
	oldContext = MemoryContextSwitchTo(hashtable->tempcxt);

	/* 设置哈希函数和匹配函数所需的数据 */
	hashtable->inputslot = slot;
	hashtable->in_hash_expr = hashexpr;
	hashtable->cur_eq_func = eqcomp;

	/* 搜索哈希表 */
	key = NULL;					/* 用于引用 inputslot 的标志 */
	entry = tuplehash_lookup(hashtable->hashtab, key);
	MemoryContextSwitchTo(oldContext);

	return entry;
}

/*
 * 如果 tuple 为 NULL，则改用输入槽。该约定避免了在虚拟输入元组实际需要
 * 拷贝进哈希表之前就物化它们。
 *
 * 此外，调用方必须为运行哈希函数选择合适的内存上下文。
 */
static uint32
TupleHashTableHash_internal(struct tuplehash_hash *tb,
							MinimalTuple tuple)
{
	TupleHashTable hashtable = (TupleHashTable) tb->private_data;
	uint32		hashkey;
	TupleTableSlot *slot;
	bool		isnull;

	if (tuple == NULL)
	{
		/* 处理当前针对该表的输入元组 */
		hashtable->exprcontext->ecxt_innertuple = hashtable->inputslot;
		hashkey = DatumGetUInt32(ExecEvalExpr(hashtable->in_hash_expr,
											  hashtable->exprcontext,
											  &isnull));
	}
	else
	{
		/*
		 * 处理已存储在表中的元组。
		 *
		 * （由于 simplehash.h 的使用方式是将哈希值存储在条目中，这种情况实际上
		 * 永远不会发生）
		 */
		slot = hashtable->exprcontext->ecxt_innertuple = hashtable->tableslot;
		ExecStoreMinimalTuple(tuple, slot, false);
		hashkey = DatumGetUInt32(ExecEvalExpr(hashtable->tab_hash_expr,
											  hashtable->exprcontext,
											  &isnull));
	}

	/*
	 * 上面完成的哈希计算即使带有初始值，也往往无法产生良好的哈希扰动。
	 * 将上述结果再经过 murmurhash32 处理可以获得近乎完美的哈希扰动。
	 */
	return murmurhash32(hashkey);
}

/*
 * 执行 LookupTupleHashEntry 和 LookupTupleHashEntryHash 的实际工作。
 * 这有助于避免在 LookupTupleHashEntry 中多次切换内存上下文。
 *
 * 注意：此函数可能会也可能不会切换内存上下文。调用方负责将其切换回去。
 */
static inline TupleHashEntry
LookupTupleHashEntry_internal(TupleHashTable hashtable, TupleTableSlot *slot,
							  bool *isnew, uint32 hash)
{
	TupleHashEntryData *entry;
	bool		found;
	MinimalTuple key;

	key = NULL;					/* 用于引用 inputslot 的标志 */

	if (isnew)
	{
		entry = tuplehash_insert_hash(hashtable->hashtab, key, hash, &found);

		if (found)
		{
			/* 找到已存在的条目 */
			*isnew = false;
		}
		else
		{
			/* 创建了新条目 */
			*isnew = true;

			MemoryContextSwitchTo(hashtable->tuplescxt);

			/*
			 * 将第一个元组拷贝到元组上下文中，并在分配前请求额外的 additionalsize 字节。
			 *
			 * 调用方可以通过 TupleHashEntryGetAdditional() 获取指向附加数据的指针，
			 * 并在那里存储任意数据。将元组和附加数据放在同一块分配内存中，可以避免在
			 * TupleHashEntryData 中存储额外指针或分配额外的内存块。
			 */
			entry->firstTuple = ExecCopySlotMinimalTupleExtra(slot,
															  hashtable->additionalsize);
		}
	}
	else
	{
		entry = tuplehash_lookup_hash(hashtable->hashtab, key, hash);
	}

	return entry;
}

/*
 * 检查两个元组（假定哈希值相同）是否匹配
 */
static int
TupleHashTableMatch(struct tuplehash_hash *tb, MinimalTuple tuple1, MinimalTuple tuple2)
{
	TupleTableSlot *slot1;
	TupleTableSlot *slot2;
	TupleHashTable hashtable = (TupleHashTable) tb->private_data;
	ExprContext *econtext = hashtable->exprcontext;

	/*
	 * 我们假设 simplehash.h 只会在第一个参数是实际表条目、第二个参数是
	 * LookupTupleHashEntry 的哑 TupleHashEntryData 时调用我们。反向情况
	 * 也可以支持，但目前不需要。
	 */
	Assert(tuple1 != NULL);
	slot1 = hashtable->tableslot;
	ExecStoreMinimalTuple(tuple1, slot1, false);
	Assert(tuple2 == NULL);
	slot2 = hashtable->inputslot;

	/* 对于跨类型比较，inputslot 必须放在第一位 */
	econtext->ecxt_innertuple = slot2;
	econtext->ecxt_outertuple = slot1;
	return !ExecQualAndReset(hashtable->cur_eq_func, econtext);
}
