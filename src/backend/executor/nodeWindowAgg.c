/*-------------------------------------------------------------------------
 *
 * nodeWindowAgg.c
 * 	  处理 WindowAgg 节点的例程。
 *
 * WindowAgg 节点在输入元组集合的适当分区上求值"窗口函数"。任意一个
 * WindowAgg 仅针对单个窗口规范工作，但它可以求值共享同一窗口规范的多个
 * 窗口函数。输入元组必须按排序顺序送入，其中 PARTITION BY 列（如有）作为
 * 主排序键，ORDER BY 列（如有）作为次排序键。（如果查询涉及多个窗口规范，
 * 规划器会按需生成一堆 WindowAgg 节点，中间插入 Sort 节点。）
 *
 * 由于窗口函数可能需要访问当前分区中的任意行或全部行，我们将分区的行累积
 * 到一个 tuplestore 中。窗口函数通过 WindowObject API 调用，以便它们按需
 * 访问这些行。
 *
 * 我们还支持将普通聚合函数用作窗口函数。对于这些函数，会为每个分区模拟
 * 常规的 Agg 节点环境。按照 SQL 规范的要求，输出结果表示该聚合函数在当前
 * 行的窗口帧中所有行上的值。
 *
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeWindowAgg.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/htup_details.h"
#include "catalog/objectaccess.h"
#include "catalog/pg_aggregate.h"
#include "catalog/pg_proc.h"
#include "common/int.h"
#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeWindowAgg.h"
#include "miscadmin.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/clauses.h"
#include "optimizer/optimizer.h"
#include "parser/parse_agg.h"
#include "parser/parse_coerce.h"
#include "utils/acl.h"
#include "utils/builtins.h"
#include "utils/datum.h"
#include "utils/expandeddatum.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"
#include "utils/regproc.h"
#include "utils/syscache.h"
#include "utils/tuplestore.h"
#include "windowapi.h"

/*
 * 所有窗口函数 API 都使用此对象调用，它作为 fcinfo->context 传递给窗口
 * 函数。
 */
typedef struct WindowObjectData
{
	NodeTag		type;
	WindowAggState *winstate;	/* 父 WindowAggState */
	List	   *argstates;		/* 函数参数的 ExprState 树 */
	void	   *localmem;		/* WinGetPartitionLocalMemory 的内存块 */
	int			markptr;		/* 此函数的 tuplestore 标记指针 */
	int			readptr;		/* 此函数的 tuplestore 读取指针 */
	int64		markpos;		/* markptr 当前停留的行 */
	int64		seekpos;		/* readptr 当前停留的行 */
	uint8	  **notnull_info;	/* 每个函数参数的非空信息 */
	int64	   *num_notnull_info;	/* 跟踪每个函数参数的 notnull_info
 * 数组大小（分区中的元组数量） */
	bool	   *notnull_info_cacheable; /* 能否缓存 notnull_info？ */

	/*
	 * 空值处理选项。取值为以下之一：NO_NULLTREATMENT、PARSER_IGNORE_NULLS、
	 * PARSER_RESPECT_NULLS 或 IGNORE_NULLS。
	 */
	int			ignore_nulls;
} WindowObjectData;

/*
 * 对于本节点处理的每个窗口函数和窗口聚合，我们都有一个
 * WindowStatePerFunc 结构。
 */
typedef struct WindowStatePerFuncData
{
	/* 指向此工作状态所对应的 WindowFunc 表达式节点和状态节点的链接 */
	WindowFuncExprState *wfuncstate;
	WindowFunc *wfunc;

	int			numArguments;	/* 参数个数 */

	FmgrInfo	flinfo;			/* 窗口函数的 fmgr 查找数据 */

	Oid			winCollation;	/* 为窗口函数推导出的排序规则 */

	/*
	 * 我们需要每个函数结果的长度和按值传递信息，以便知道如何复制/删除值。
	 */
	int16		resulttypeLen;
	bool		resulttypeByVal;

	bool		plain_agg;		/* 它是否只是一个普通聚合函数？ */
	int			aggno;			/* 如果是，则为其 WindowStatePerAggData 的索引 */

	WindowObject winobj;		/* 窗口函数 API 中使用的对象 */
} WindowStatePerFuncData;

/*
 * 对于普通聚合窗口函数，我们还有一个这样的结构。
 */
typedef struct WindowStatePerAggData
{
	/* 状态转移函数的 OID */
	Oid			transfn_oid;
	Oid			invtransfn_oid; /* 可能为 InvalidOid */
	Oid			finalfn_oid;	/* 可能为 InvalidOid */

	/*
	 * 状态转移函数的 fmgr 查找数据——仅当对应 OID 不是 InvalidOid 时有效。
	 * 特别注意 fn_strict 标志保存在此处。
	 */
	FmgrInfo	transfn;
	FmgrInfo	invtransfn;
	FmgrInfo	finalfn;

	int			numFinalArgs;	/* 传递给 finalfn 的参数个数 */

	/*
	 * 来自 pg_aggregate 项的初始值
	 */
	Datum		initValue;
	bool		initValueIsNull;

	/*
	 * 当前帧边界的缓存值
	 */
	Datum		resultValue;
	bool		resultValueIsNull;

	/*
	 * 我们需要聚合函数的输入、结果和状态转移数据类型的长度和按值传递信息，
	 * 以便知道如何复制/删除值。
	 */
	int16		inputtypeLen,
				resulttypeLen,
				transtypeLen;
	bool		inputtypeByVal,
				resulttypeByVal,
				transtypeByVal;

	int			wfuncno;		/* 关联的 WindowStatePerFuncData 的索引 */

	/* 保存状态转移值及可能的其他辅助数据的内存上下文 */
	MemoryContext aggcontext;	/* 可以是私有的，也可以是 winstate->aggcontext */

	/* 当前状态转移值 */
	Datum		transValue;		/* 当前状态转移值 */
	bool		transValueIsNull;

	int64		transValueCount;	/* 当前已聚合的行数 */

	/* eval_windowaggregates() 局部使用的数据 */
	bool		restart;		/* 在此周期中是否需要重启此聚合？ */
} WindowStatePerAggData;

static void initialize_windowaggregate(WindowAggState *winstate,
									   WindowStatePerFunc perfuncstate,
									   WindowStatePerAgg peraggstate);
static void advance_windowaggregate(WindowAggState *winstate,
									WindowStatePerFunc perfuncstate,
									WindowStatePerAgg peraggstate);
static bool advance_windowaggregate_base(WindowAggState *winstate,
										 WindowStatePerFunc perfuncstate,
										 WindowStatePerAgg peraggstate);
static void finalize_windowaggregate(WindowAggState *winstate,
									 WindowStatePerFunc perfuncstate,
									 WindowStatePerAgg peraggstate,
									 Datum *result, bool *isnull);

static void eval_windowaggregates(WindowAggState *winstate);
static void eval_windowfunction(WindowAggState *winstate,
								WindowStatePerFunc perfuncstate,
								Datum *result, bool *isnull);

static void begin_partition(WindowAggState *winstate);
static void spool_tuples(WindowAggState *winstate, int64 pos);
static void release_partition(WindowAggState *winstate);

static int	row_is_in_frame(WindowObject winobj, int64 pos,
							TupleTableSlot *slot, bool fetch_tuple);
static void update_frameheadpos(WindowAggState *winstate);
static void update_frametailpos(WindowAggState *winstate);
static void update_grouptailpos(WindowAggState *winstate);

static WindowStatePerAggData *initialize_peragg(WindowAggState *winstate,
												WindowFunc *wfunc,
												WindowStatePerAgg peraggstate);
static Datum GetAggInitVal(Datum textInitVal, Oid transtype);

static bool are_peers(WindowAggState *winstate, TupleTableSlot *slot1,
					  TupleTableSlot *slot2);
static bool window_gettupleslot(WindowObject winobj, int64 pos,
								TupleTableSlot *slot);

static Datum ignorenulls_getfuncarginframe(WindowObject winobj, int argno,
										   int relpos, int seektype,
										   bool set_mark, bool *isnull,
										   bool *isout);
static Datum gettuple_eval_partition(WindowObject winobj, int argno,
									 int64 abs_pos, bool *isnull,
									 bool *isout);
static void init_notnull_info(WindowObject winobj,
							  WindowStatePerFunc perfuncstate);
static void grow_notnull_info(WindowObject winobj,
							  int64 pos, int argno);
static uint8 get_notnull_info(WindowObject winobj,
							  int64 pos, int argno);
static void put_notnull_info(WindowObject winobj,
							 int64 pos, int argno, bool isnull);

/*
 * 非空信息位数组由 2 位项组成
 */
#define	NN_UNKNOWN	0x00		/* 值尚未计算 */
#define	NN_NULL		0x01		/* NULL */
#define	NN_NOTNULL	0x02		/* 非空（NOT NULL） */
#define	NN_MASK		0x03		/* NOT NULL MAP 的掩码 */
#define NN_BITS_PER_MEMBER	2	/* 非空映射中的位数 */
/* 每个变量中的项数 */
#define NN_ITEM_PER_VAR	(BITS_PER_BYTE / NN_BITS_PER_MEMBER)
/* 将映射位置转换为字节偏移量 */
#define NN_POS_TO_BYTES(pos)	((pos) / NN_ITEM_PER_VAR)
/* 将字节偏移量转换为映射位置 */
#define NN_BYTES_TO_POS(bytes)	((bytes) * NN_ITEM_PER_VAR)
/* 计算移位位数 */
#define	NN_SHIFT(pos)	((pos) % NN_ITEM_PER_VAR) * NN_BITS_PER_MEMBER

/*
 * initialize_windowaggregate
 * 对应于 nodeAgg.c 中的 initialize_aggregates
 */
static void
initialize_windowaggregate(WindowAggState *winstate,
						   WindowStatePerFunc perfuncstate,
						   WindowStatePerAgg peraggstate)
{
	MemoryContext oldContext;

	/*
	 * 如果使用的是私有 aggcontext，我们可以在此处重置它。但如果该上下文是
	 * 共享的，我们不知道还有哪些其他聚合可能仍需要它，因此必须留给调用方在
	 * 适当的时机重置。
	 */
	if (peraggstate->aggcontext != winstate->aggcontext)
		MemoryContextReset(peraggstate->aggcontext);

	if (peraggstate->initValueIsNull)
		peraggstate->transValue = peraggstate->initValue;
	else
	{
		oldContext = MemoryContextSwitchTo(peraggstate->aggcontext);
		peraggstate->transValue = datumCopy(peraggstate->initValue,
											peraggstate->transtypeByVal,
											peraggstate->transtypeLen);
		MemoryContextSwitchTo(oldContext);
	}
	peraggstate->transValueIsNull = peraggstate->initValueIsNull;
	peraggstate->transValueCount = 0;
	peraggstate->resultValue = (Datum) 0;
	peraggstate->resultValueIsNull = true;
}

/*
 * advance_windowaggregate
 * 对应于 nodeAgg.c 中的 advance_aggregates
 */
static void
advance_windowaggregate(WindowAggState *winstate,
						WindowStatePerFunc perfuncstate,
						WindowStatePerAgg peraggstate)
{
	LOCAL_FCINFO(fcinfo, FUNC_MAX_ARGS);
	WindowFuncExprState *wfuncstate = perfuncstate->wfuncstate;
	int			numArguments = perfuncstate->numArguments;
	Datum		newVal;
	ListCell   *arg;
	int			i;
	MemoryContext oldContext;
	ExprContext *econtext = winstate->tmpcontext;
	ExprState  *filter = wfuncstate->aggfilter;

	oldContext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	/* 跳过任何被 FILTER 过滤掉的行 */
	if (filter)
	{
		bool		isnull;
		Datum		res = ExecEvalExpr(filter, econtext, &isnull);

		if (isnull || !DatumGetBool(res))
		{
			MemoryContextSwitchTo(oldContext);
			return;
		}
	}

	/* 我们从 1 开始，因为第 0 个参数将是状态转移值 */
	i = 1;
	foreach(arg, wfuncstate->args)
	{
		ExprState  *argstate = (ExprState *) lfirst(arg);

		fcinfo->args[i].value = ExecEvalExpr(argstate, econtext,
											 &fcinfo->args[i].isnull);
		i++;
	}

	if (peraggstate->transfn.fn_strict)
	{
		/*
		 * 对于严格（strict）的 transfn，当有 NULL 输入时什么也不会发生；我们
		 * 只是保留之前的 transValue。注意 transValueCount 也不会改变。
		 */
		for (i = 1; i <= numArguments; i++)
		{
			if (fcinfo->args[i].isnull)
			{
				MemoryContextSwitchTo(oldContext);
				return;
			}
		}

		/*
		 * 对于初始值为 NULL 的严格状态转移函数，我们使用第一个非 NULL 输入作为
		 * 初始状态。（我们已经检查过聚合函数的输入类型与其状态转移类型二进制
		 * 兼容，因此在此直接复制是没问题的。）
		 *
		 * 如果 datum 是按引用传递的，我们必须将其复制到 aggcontext 中。由于旧的
		 * transValue 是 NULL，因此不需要 pfree 它。
		 */
		if (peraggstate->transValueCount == 0 && peraggstate->transValueIsNull)
		{
			MemoryContextSwitchTo(peraggstate->aggcontext);
			peraggstate->transValue = datumCopy(fcinfo->args[1].value,
												peraggstate->transtypeByVal,
												peraggstate->transtypeLen);
			peraggstate->transValueIsNull = false;
			peraggstate->transValueCount = 1;
			MemoryContextSwitchTo(oldContext);
			return;
		}

		if (peraggstate->transValueIsNull)
		{
			/*
			 * 不要用 NULL 输入调用严格函数。注意，尽管有上面的测试，如果 transfn 是
			 * 严格的*并且*在上一个周期返回了 NULL，仍有可能到达这里。如果发生这种
			 * 情况，我们会将 NULL 一路传播到最后。不过，这只可能在没有逆状态转移函数
			 * 时发生，因为有逆状态转移函数时我们禁止状态转移回 NULL。
			 */
			MemoryContextSwitchTo(oldContext);
			Assert(!OidIsValid(peraggstate->invtransfn_oid));
			return;
		}
	}

	/*
	 * 可以调用状态转移函数。调用期间设置 winstate->curaggcontext，以便
	 * AggCheckCallContext 可能使用。
	 */
	InitFunctionCallInfoData(*fcinfo, &(peraggstate->transfn),
							 numArguments + 1,
							 perfuncstate->winCollation,
							 (Node *) winstate, NULL);
	fcinfo->args[0].value = peraggstate->transValue;
	fcinfo->args[0].isnull = peraggstate->transValueIsNull;
	winstate->curaggcontext = peraggstate->aggcontext;
	newVal = FunctionCallInvoke(fcinfo);
	winstate->curaggcontext = NULL;

	/*
	 * 移动聚合状态转移函数不得返回空值，见 advance_windowaggregate_base()。
	 */
	if (fcinfo->isnull && OidIsValid(peraggstate->invtransfn_oid))
		ereport(ERROR,
				(errcode(ERRCODE_NULL_VALUE_NOT_ALLOWED),
				 errmsg("moving-aggregate transition function must not return null")));

	/*
	 * 我们必须跟踪包含在 transValue 中的行数，因为要移除最后一个输入时，
	 * advance_windowaggregate_base() 不能调用逆状态转移函数，而只能将
	 * transValue 重置回其初始值。
	 */
	peraggstate->transValueCount++;

	/*
	 * 如果是按引用传递的数据类型，必须将新值复制到 aggcontext 中并释放之前的
	 * transValue。但如果 transfn 返回了指向其第一个输入的指针，我们就无需做
	 * 任何事情。此外，如果 transfn 返回了指向已经是 aggcontext 子对象的读写
	 * 扩展对象的指针，则假定我们可以直接采纳该值而无需复制。（参见
	 * ExecAggCopyTransValue 的注释，此处代码与其重复。）
	 */
	if (!peraggstate->transtypeByVal &&
		DatumGetPointer(newVal) != DatumGetPointer(peraggstate->transValue))
	{
		if (!fcinfo->isnull)
		{
			MemoryContextSwitchTo(peraggstate->aggcontext);
			if (DatumIsReadWriteExpandedObject(newVal,
											   false,
											   peraggstate->transtypeLen) &&
				MemoryContextGetParent(DatumGetEOHP(newVal)->eoh_context) == CurrentMemoryContext)
				 /* 什么也不做 */ ;
			else
				newVal = datumCopy(newVal,
								   peraggstate->transtypeByVal,
								   peraggstate->transtypeLen);
		}
		if (!peraggstate->transValueIsNull)
		{
			if (DatumIsReadWriteExpandedObject(peraggstate->transValue,
											   false,
											   peraggstate->transtypeLen))
				DeleteExpandedObject(peraggstate->transValue);
			else
				pfree(DatumGetPointer(peraggstate->transValue));
		}
	}

	MemoryContextSwitchTo(oldContext);
	peraggstate->transValue = newVal;
	peraggstate->transValueIsNull = fcinfo->isnull;
}

/*
 * advance_windowaggregate_base
 * 从聚合中移除最旧的元组。
 *
 * 这与 advance_windowaggregate 非常相似，只是我们将调用逆状态转移函数
 * （调用方必须已检查其可用）。
 *
 * 如果成功从该聚合中移除了当前行，则返回 true；否则返回 false（在后一种
 * 情况下，调用方负责通过重启聚合来清理）。
 */
static bool
advance_windowaggregate_base(WindowAggState *winstate,
							 WindowStatePerFunc perfuncstate,
							 WindowStatePerAgg peraggstate)
{
	LOCAL_FCINFO(fcinfo, FUNC_MAX_ARGS);
	WindowFuncExprState *wfuncstate = perfuncstate->wfuncstate;
	int			numArguments = perfuncstate->numArguments;
	Datum		newVal;
	ListCell   *arg;
	int			i;
	MemoryContext oldContext;
	ExprContext *econtext = winstate->tmpcontext;
	ExprState  *filter = wfuncstate->aggfilter;

	oldContext = MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	/* 跳过任何被 FILTER 过滤掉的行 */
	if (filter)
	{
		bool		isnull;
		Datum		res = ExecEvalExpr(filter, econtext, &isnull);

		if (isnull || !DatumGetBool(res))
		{
			MemoryContextSwitchTo(oldContext);
			return true;
		}
	}

	/* 我们从 1 开始，因为第 0 个参数将是状态转移值 */
	i = 1;
	foreach(arg, wfuncstate->args)
	{
		ExprState  *argstate = (ExprState *) lfirst(arg);

		fcinfo->args[i].value = ExecEvalExpr(argstate, econtext,
											 &fcinfo->args[i].isnull);
		i++;
	}

	if (peraggstate->invtransfn.fn_strict)
	{
		/*
		 * 对于严格的 (inv)transfn，当有 NULL 输入时什么也不会发生；我们只是保留
		 * 之前的 transValue。注意 transValueCount 也不会改变。
		 */
		for (i = 1; i <= numArguments; i++)
		{
			if (fcinfo->args[i].isnull)
			{
				MemoryContextSwitchTo(oldContext);
				return true;
			}
		}
	}

	/* 应当仍然有一个已添加但尚未移除的值 */
	Assert(peraggstate->transValueCount > 0);

	/*
	 * 在移动聚合模式下，状态绝不能为 NULL，除非可能是在尚未聚合任何行之前
	 * （在这一点上肯定不是这种情况）。这一限制允许我们将逆函数返回的 NULL
	 * 结果解释为"抱歉，这种情况下无法执行逆状态转移"。我们已经在
	 * advance_windowaggregate 中检查过这一点，但为了安全起见，再次检查。
	 */
	if (peraggstate->transValueIsNull)
		elog(ERROR, "aggregate transition value is NULL before inverse transition");

	/*
	 * 我们不得使用逆状态转移函数来移除最后一个输入。这样做会产生非 NULL 状态，
	 * 而之后我们应该处于初始状态（该状态很可能是 NULL）。因此，在这种情况下，
	 * 我们改为简单地重新初始化该聚合。
	 */
	if (peraggstate->transValueCount == 1)
	{
		MemoryContextSwitchTo(oldContext);
		initialize_windowaggregate(winstate,
								   &winstate->perfunc[peraggstate->wfuncno],
								   peraggstate);
		return true;
	}

	/*
	 * 可以调用逆状态转移函数。调用期间设置 winstate->curaggcontext，以便
	 * AggCheckCallContext 可能使用。
	 */
	InitFunctionCallInfoData(*fcinfo, &(peraggstate->invtransfn),
							 numArguments + 1,
							 perfuncstate->winCollation,
							 (Node *) winstate, NULL);
	fcinfo->args[0].value = peraggstate->transValue;
	fcinfo->args[0].isnull = peraggstate->transValueIsNull;
	winstate->curaggcontext = peraggstate->aggcontext;
	newVal = FunctionCallInvoke(fcinfo);
	winstate->curaggcontext = NULL;

	/*
	 * 如果函数返回 NULL，则报告失败，强制重启。
	 */
	if (fcinfo->isnull)
	{
		MemoryContextSwitchTo(oldContext);
		return false;
	}

	/* 更新包含在 transValue 中的行数 */
	peraggstate->transValueCount--;

	/*
	 * 如果是按引用传递的数据类型，必须将新值复制到 aggcontext 中并释放之前的
	 * transValue。但如果 invtransfn 返回了指向其第一个输入的指针，我们就无需
	 * 做任何事情。此外，如果 invtransfn 返回了指向已经是 aggcontext 子对象的
	 * 读写扩展对象的指针，则假定我们可以直接采纳该值而无需复制。（参见
	 * ExecAggCopyTransValue 的注释，此处代码与其重复。）
	 *
	 * 注意：这里的空值检查永远不会触发，但让这段代码看起来与
	 * advance_windowaggregate 完全一致似乎最好。
	 */
	if (!peraggstate->transtypeByVal &&
		DatumGetPointer(newVal) != DatumGetPointer(peraggstate->transValue))
	{
		if (!fcinfo->isnull)
		{
			MemoryContextSwitchTo(peraggstate->aggcontext);
			if (DatumIsReadWriteExpandedObject(newVal,
											   false,
											   peraggstate->transtypeLen) &&
				MemoryContextGetParent(DatumGetEOHP(newVal)->eoh_context) == CurrentMemoryContext)
				 /* 什么也不做 */ ;
			else
				newVal = datumCopy(newVal,
								   peraggstate->transtypeByVal,
								   peraggstate->transtypeLen);
		}
		if (!peraggstate->transValueIsNull)
		{
			if (DatumIsReadWriteExpandedObject(peraggstate->transValue,
											   false,
											   peraggstate->transtypeLen))
				DeleteExpandedObject(peraggstate->transValue);
			else
				pfree(DatumGetPointer(peraggstate->transValue));
		}
	}

	MemoryContextSwitchTo(oldContext);
	peraggstate->transValue = newVal;
	peraggstate->transValueIsNull = fcinfo->isnull;

	return true;
}

/*
 * finalize_windowaggregate
 * 对应于 nodeAgg.c 中的 finalize_aggregate
 */
static void
finalize_windowaggregate(WindowAggState *winstate,
						 WindowStatePerFunc perfuncstate,
						 WindowStatePerAgg peraggstate,
						 Datum *result, bool *isnull)
{
	MemoryContext oldContext;

	oldContext = MemoryContextSwitchTo(winstate->ss.ps.ps_ExprContext->ecxt_per_tuple_memory);

	/*
	 * 如果聚合函数提供了 finalfn 则应用它，否则返回 transValue。
	 */
	if (OidIsValid(peraggstate->finalfn_oid))
	{
		LOCAL_FCINFO(fcinfo, FUNC_MAX_ARGS);
		int			numFinalArgs = peraggstate->numFinalArgs;
		bool		anynull;
		int			i;

		InitFunctionCallInfoData(fcinfodata.fcinfo, &(peraggstate->finalfn),
								 numFinalArgs,
								 perfuncstate->winCollation,
								 (Node *) winstate, NULL);
		fcinfo->args[0].value =
			MakeExpandedObjectReadOnly(peraggstate->transValue,
									   peraggstate->transValueIsNull,
									   peraggstate->transtypeLen);
		fcinfo->args[0].isnull = peraggstate->transValueIsNull;
		anynull = peraggstate->transValueIsNull;

		/* 用空值填充任何剩余的参数位置 */
		for (i = 1; i < numFinalArgs; i++)
		{
			fcinfo->args[i].value = (Datum) 0;
			fcinfo->args[i].isnull = true;
			anynull = true;
		}

		if (fcinfo->flinfo->fn_strict && anynull)
		{
			/* 不要用 NULL 输入调用严格函数 */
			*result = (Datum) 0;
			*isnull = true;
		}
		else
		{
			Datum		res;

			winstate->curaggcontext = peraggstate->aggcontext;
			res = FunctionCallInvoke(fcinfo);
			winstate->curaggcontext = NULL;
			*isnull = fcinfo->isnull;
			*result = MakeExpandedObjectReadOnly(res,
												 fcinfo->isnull,
												 peraggstate->resulttypeLen);
		}
	}
	else
	{
		*result =
			MakeExpandedObjectReadOnly(peraggstate->transValue,
									   peraggstate->transValueIsNull,
									   peraggstate->transtypeLen);
		*isnull = peraggstate->transValueIsNull;
	}

	MemoryContextSwitchTo(oldContext);
}

/*
 * eval_windowaggregates
 * 求值用作窗口函数的普通聚合函数
 *
 * 这在两方面不同于 nodeAgg.c。第一，如果窗口的帧起始位置发生移动，我们
 * 使用逆状态转移函数（如果存在）从状态转移值中移除行。第二，我们期望能够
 * 在向同一个状态转移值上继续聚合更多数据之后，重复调用聚合的最终函数。
 * 这不是 nodeAgg.c 所要求的行为。
 */
static void
eval_windowaggregates(WindowAggState *winstate)
{
	WindowStatePerAgg peraggstate;
	int			wfuncno,
				numaggs,
				numaggs_restart,
				i;
	int64		aggregatedupto_nonrestarted;
	MemoryContext oldContext;
	ExprContext *econtext;
	WindowObject agg_winobj;
	TupleTableSlot *agg_row_slot;
	TupleTableSlot *temp_slot;

	numaggs = winstate->numaggs;
	if (numaggs == 0)
		return;					/* 无事可做 */

	/* 最终输出执行在 ps_ExprContext 中进行 */
	econtext = winstate->ss.ps.ps_ExprContext;
	agg_winobj = winstate->agg_winobj;
	agg_row_slot = winstate->agg_row_slot;
	temp_slot = winstate->temp_slot_1;

	/*
	 * 如果窗口的帧起始子句是 UNBOUNDED_PRECEDING 且未指定排除子句，那么窗口帧
	 * 由从分区开头向前延伸的一组连续行组成，随着当前行向前推进，行只会进入帧
	 * 而不会离开帧。这使得我们可以使用增量策略来求值聚合函数：对添加到帧中
	 * 的每一行运行状态转移函数，并在需要当前聚合值时运行最终函数。这比朴素地
	 * 为每个当前行重新运行整个聚合计算要高效得多。这确实假定最终函数不会破坏
	 * 正在运行的状态转移值，但我们在 nodeAgg.c 中也有同样的假定（当它重新扫描
	 * 现有哈希表时）。
	 *
	 * 如果帧起始位置有时确实会移动，那么只要连续的行共享同一个帧头，我们仍然
	 * 可以像上面那样优化；但如果帧头移动超过了先前的帧头，我们就尝试使用聚合
	 * 函数的逆状态转移函数移除那些行。此函数将聚合的当前状态恢复到仿佛被移除
	 * 的行从未被聚合过一样。逆状态转移函数可以选择返回 NULL，表示该函数无法
	 * 从聚合中移除该元组。如果发生这种情况，或者聚合函数根本没有逆状态转移
	 * 函数，我们就必须对新帧边界内的所有元组从头重新执行聚合。
	 *
	 * 如果存在任何排除子句，我们可能不得不在非连续的行集合上进行聚合，因此
	 * 放弃增量优化并为每一行重新计算。（对于某些帧结束选项，帧也许无论如何
	 * 总是连续的，但那是留待以后研究的优化。）
	 *
	 * 在许多常见情况下，多行共享同一个帧，从而共享同一个聚合值。（特别是，
	 * 如果 RANGE 窗口中没有 ORDER BY，那么所有行都是同等行，因此它们的窗口
	 * 帧都等于整个分区。）我们通过以下方式优化此类情况：在到达同等行组的
	 * 第一行时计算一次聚合值，然后为所有后续行返回保存的值。
	 *
	 * 'aggregatedupto' 跟踪尚未累积到聚合状态转移值中的第一行。每当我们
	 * 开始一个新的同等行组时，就向前累积到该同等行组的末尾。
	 */

	/*
	 * 首先，更新帧头位置。
	 *
	 * 帧头永远不应该向后移动，如果真的向后移动了，下面的代码也无法处理，
	 * 因此为了安全起见，如果发生了就报错。
	 */
	update_frameheadpos(winstate);
	if (winstate->frameheadpos < winstate->aggregatedbase)
		elog(ERROR, "window frame head moved backward");

	/*
	 * 如果与前一行相比帧没有变化，我们就可以复用先前在本函数底部保存的结果值。
	 * 由于我们还不知道当前帧的末尾，因此无法对此进行完全检查。但如果帧结束
	 * 模式是 UNBOUNDED FOLLOWING 或 CURRENT ROW，没有指定排除子句，并且当前
	 * 行位于前一行的帧内，那么两帧的末尾必然重合。注意，在第一行上
	 * aggregatedbase == aggregatedupto，意味着此测试必然失败，所以我们不需要
	 * 在这里显式检查"没有前一行"的情况。
	 */
	if (winstate->aggregatedbase == winstate->frameheadpos &&
		(winstate->frameOptions & (FRAMEOPTION_END_UNBOUNDED_FOLLOWING |
								   FRAMEOPTION_END_CURRENT_ROW)) &&
		!(winstate->frameOptions & FRAMEOPTION_EXCLUSION) &&
		winstate->aggregatedbase <= winstate->currentpos &&
		winstate->aggregatedupto > winstate->currentpos)
	{
		for (i = 0; i < numaggs; i++)
		{
			peraggstate = &winstate->peragg[i];
			wfuncno = peraggstate->wfuncno;
			econtext->ecxt_aggvalues[wfuncno] = peraggstate->resultValue;
			econtext->ecxt_aggnulls[wfuncno] = peraggstate->resultValueIsNull;
		}
		return;
	}

	/*----------
	 * 初始化重启标志。
	 *
	 * 在以下情况下我们会重启聚合：
	 * 	 - 如果正在处理分区中的第一行，或
	 * 	 - 如果帧头移动了且我们无法使用逆状态转移函数，或
	 * 	 - 我们有 EXCLUSION 子句，或
	 * 	 - 如果新帧与旧帧不重叠
	 *
	 * 注意，在最后一种情况下我们严格来说并不需要重启，但如果无论如何都要从
	 * 聚合中移除所有行，重启肯定更快。
	 * ----------
	 */
	numaggs_restart = 0;
	for (i = 0; i < numaggs; i++)
	{
		peraggstate = &winstate->peragg[i];
		if (winstate->currentpos == 0 ||
			(winstate->aggregatedbase != winstate->frameheadpos &&
			 !OidIsValid(peraggstate->invtransfn_oid)) ||
			(winstate->frameOptions & FRAMEOPTION_EXCLUSION) ||
			winstate->aggregatedupto <= winstate->frameheadpos)
		{
			peraggstate->restart = true;
			numaggs_restart++;
		}
		else
			peraggstate->restart = false;
	}

	/*
	 * 如果我们有任何可能移动的聚合，就尝试通过从聚合中移除掉出帧顶部的输入行
	 * 来推进 aggregatedbase 以匹配帧头。这可能会失败，即
	 * advance_windowaggregate_base() 可能返回 false，此时我们将在下面重启该聚合。
	 */
	while (numaggs_restart < numaggs &&
		   winstate->aggregatedbase < winstate->frameheadpos)
	{
		/*
		 * 获取待移除元组中的下一个元组。这永远不应该失败，因为我们之前应该已经
		 * 访问过这里了。
		 */
		if (!window_gettupleslot(agg_winobj, winstate->aggregatedbase,
								 temp_slot))
			elog(ERROR, "could not re-fetch previously fetched frame row");

		/* 为求值聚合参数设置元组上下文 */
		winstate->tmpcontext->ecxt_outertuple = temp_slot;

		/*
		 * 为窗口中的每个聚合函数执行逆状态转移，除非它已被标记为需要重启。
		 */
		for (i = 0; i < numaggs; i++)
		{
			bool		ok;

			peraggstate = &winstate->peragg[i];
			if (peraggstate->restart)
				continue;

			wfuncno = peraggstate->wfuncno;
			ok = advance_windowaggregate_base(winstate,
											  &winstate->perfunc[wfuncno],
											  peraggstate);
			if (!ok)
			{
				/* 逆状态转移函数已失败，必须重启 */
				peraggstate->restart = true;
				numaggs_restart++;
			}
		}

		/* 在每个元组之后重置每输入元组上下文 */
		ResetExprContext(winstate->tmpcontext);

		/* 并推进已聚合行状态 */
		winstate->aggregatedbase++;
		ExecClearTuple(temp_slot);
	}

	/*
	 * 如果我们成功推进了所有聚合的基准行，aggregatedbase 现在就等于
	 * frameheadpos；但如果任何聚合失败了，我们必须强制更新 aggregatedbase。
	 */
	winstate->aggregatedbase = winstate->frameheadpos;

	/*
	 * 如果我们为聚合创建了标记指针，则使其保持推进到帧头位置，以便 tuplestore
	 * 可以丢弃不再需要的行。
	 */
	if (agg_winobj->markptr >= 0)
		WinSetMarkPosition(agg_winobj, winstate->frameheadpos);

	/*
	 * 现在重启需要重启的聚合。
	 *
	 * 我们假定，如果*任何*聚合重启，使用共享上下文的聚合就总是重启，因此在
	 * 这种情况下我们可以清理共享的 aggcontext。私有 aggcontext 在其所属聚合
	 * 重启时由 initialize_windowaggregate() 重置。如果我们不重启某个聚合，
	 * 就需要释放先前为它保存的任何结果，否则会泄漏内存。
	 */
	if (numaggs_restart > 0)
		MemoryContextReset(winstate->aggcontext);
	for (i = 0; i < numaggs; i++)
	{
		peraggstate = &winstate->peragg[i];

		/* 如果*任何*聚合重启，使用共享上下文的聚合必须重启 */
		Assert(peraggstate->aggcontext != winstate->aggcontext ||
			   numaggs_restart == 0 ||
			   peraggstate->restart);

		if (peraggstate->restart)
		{
			wfuncno = peraggstate->wfuncno;
			initialize_windowaggregate(winstate,
									   &winstate->perfunc[wfuncno],
									   peraggstate);
		}
		else if (!peraggstate->resultValueIsNull)
		{
			if (!peraggstate->resulttypeByVal)
				pfree(DatumGetPointer(peraggstate->resultValue));
			peraggstate->resultValue = (Datum) 0;
			peraggstate->resultValueIsNull = true;
		}
	}

	/*
	 * 未重启的聚合现在包含 aggregatedbase（即 frameheadpos）与 aggregatedupto
	 * 之间的行，而已重启的聚合不包含任何行。因此，如果存在任何已重启的聚合，
	 * 我们必须从 frameheadpos 开始重新聚合；否则可以直接从 aggregatedupto
	 * 继续。我们必须记住 aggregatedupto 的旧值，以知道需要跳过推进未重启聚合
	 * 到什么位置。如果我们修改了 aggregatedupto，还必须按照下面的循环不变量
	 * 清空 agg_row_slot。
	 */
	aggregatedupto_nonrestarted = winstate->aggregatedupto;
	if (numaggs_restart > 0 &&
		winstate->aggregatedupto != winstate->frameheadpos)
	{
		winstate->aggregatedupto = winstate->frameheadpos;
		ExecClearTuple(agg_row_slot);
	}

	/*
	 * 不断推进，直到到达不在帧内的行（或分区末尾）。
	 *
	 * 注意循环不变量：agg_row_slot 要么为空，要么保存着位于 aggregatedupto
	 * 位置的行。我们在处理完一行之后再推进 aggregatedupto。
	 */
	for (;;)
	{
		int			ret;

		/* 如果尚未获取，则获取下一行 */
		if (TupIsNull(agg_row_slot))
		{
			if (!window_gettupleslot(agg_winobj, winstate->aggregatedupto,
									 agg_row_slot))
				break;			/* 一定是到达了分区末尾 */
		}

		/*
		 * 如果不会再有行处于帧内，则退出循环。如果当前行不在帧内但帧内可能还有
		 * 更多行，则跳过聚合。
		 */
		ret = row_is_in_frame(agg_winobj, winstate->aggregatedupto,
							  agg_row_slot, false);
		if (ret < 0)
			break;
		if (ret == 0)
			goto next_tuple;

		/* 为求值聚合参数设置元组上下文 */
		winstate->tmpcontext->ecxt_outertuple = agg_row_slot;

		/* 将行累积到各聚合中 */
		for (i = 0; i < numaggs; i++)
		{
			peraggstate = &winstate->peragg[i];

			/* 未重启的聚合跳过，直到 aggregatedupto_nonrestarted */
			if (!peraggstate->restart &&
				winstate->aggregatedupto < aggregatedupto_nonrestarted)
				continue;

			wfuncno = peraggstate->wfuncno;
			advance_windowaggregate(winstate,
									&winstate->perfunc[wfuncno],
									peraggstate);
		}

next_tuple:
		/* 在每个元组之后重置每输入元组上下文 */
		ResetExprContext(winstate->tmpcontext);

		/* 并推进已聚合行状态 */
		winstate->aggregatedupto++;
		ExecClearTuple(agg_row_slot);
	}

	/* 帧末尾永远不应该向后移动 */
	Assert(aggregatedupto_nonrestarted <= winstate->aggregatedupto);

	/*
	 * 完成聚合的最终计算，并填充 result/isnull 字段。
	 */
	for (i = 0; i < numaggs; i++)
	{
		Datum	   *result;
		bool	   *isnull;

		peraggstate = &winstate->peragg[i];
		wfuncno = peraggstate->wfuncno;
		result = &econtext->ecxt_aggvalues[wfuncno];
		isnull = &econtext->ecxt_aggnulls[wfuncno];
		finalize_windowaggregate(winstate,
								 &winstate->perfunc[wfuncno],
								 peraggstate,
								 result, isnull);

		/*
		 * 保存结果，以防下一行共享同一个帧。
		 *
		 * XXX 在某些帧模式（例如 ROWS/END_CURRENT_ROW）下，我们可以提前知道
		 * 下一行不可能共享同一个帧。是否值得检测这种情况并跳过这段代码？
		 */
		if (!peraggstate->resulttypeByVal && !*isnull)
		{
			oldContext = MemoryContextSwitchTo(peraggstate->aggcontext);
			peraggstate->resultValue =
				datumCopy(*result,
						  peraggstate->resulttypeByVal,
						  peraggstate->resulttypeLen);
			MemoryContextSwitchTo(oldContext);
		}
		else
		{
			peraggstate->resultValue = *result;
		}
		peraggstate->resultValueIsNull = *isnull;
	}
}

/*
 * eval_windowfunction
 *
 * 窗口函数的参数不在这里求值，因为窗口函数可能需要随机访问分区中的任意行。
 * 窗口函数使用特殊的 WinGetFuncArgInPartition 和 WinGetFuncArgInFrame 函数
 * 来为其所需的行求值参数。
 */
static void
eval_windowfunction(WindowAggState *winstate, WindowStatePerFunc perfuncstate,
					Datum *result, bool *isnull)
{
	LOCAL_FCINFO(fcinfo, FUNC_MAX_ARGS);
	MemoryContext oldContext;

	oldContext = MemoryContextSwitchTo(winstate->ss.ps.ps_ExprContext->ecxt_per_tuple_memory);

	/*
	 * 保护固定大小的 fcinfo。通常这在创建 WindowFunc 时就已经检查过，但我们
	 * 有可能正在查看来自某个已存储视图的语法解析树，而该视图是由 FUNC_MAX_ARGS
	 * 值不同的服务器可执行文件生成的。
	 */
	if (perfuncstate->numArguments > FUNC_MAX_ARGS)
		ereport(ERROR,
				(errcode(ERRCODE_TOO_MANY_ARGUMENTS),
				 errmsg_plural("cannot pass more than %d argument to a function",
							   "cannot pass more than %d arguments to a function",
							   FUNC_MAX_ARGS,
							   FUNC_MAX_ARGS)));

	/*
	 * 我们不会向窗口函数传递任何普通参数，但会向其传递参数个数，以便允许窗口
	 * 函数实现支持可变数量的参数。真正的信息通过经由 fcinfo->context 传入的
	 * WindowObject 传递。
	 */
	InitFunctionCallInfoData(*fcinfo, &(perfuncstate->flinfo),
							 perfuncstate->numArguments,
							 perfuncstate->winCollation,
							 (Node *) perfuncstate->winobj, NULL);
	/* 以防万一，将所有常规参数槽设为 NULL */
	for (int argno = 0; argno < perfuncstate->numArguments; argno++)
		fcinfo->args[argno].isnull = true;
	/* 窗口函数也没有当前聚合上下文 */
	winstate->curaggcontext = NULL;

	*result = FunctionCallInvoke(fcinfo);
	*isnull = fcinfo->isnull;

	/*
	 * 窗口函数可能返回了一个按引用传递的结果，而该结果只是指向某个
	 * WindowObject 临时槽的指针。如果它是唯一使用该 WindowObject 的窗口函数，
	 * 那没有问题；但如果存在多个函数，我们最好复制该结果，以确保它不会被后续
	 * 的窗口函数覆盖破坏。
	 */
	if (!perfuncstate->resulttypeByVal && !fcinfo->isnull &&
		winstate->numfuncs > 1)
		*result = datumCopy(*result,
							perfuncstate->resulttypeByVal,
							perfuncstate->resulttypeLen);

	MemoryContextSwitchTo(oldContext);
}

/*
 * prepare_tuplestore
 * 		为 WindowAggState 的 frameOptions 准备 tuplestore 以及所有必需的
 * 		读取指针。
 *
 * 注意：我们使用 pg_noinline 以避免仅调用一次的代码使调用函数膨胀。
 */
static pg_noinline void
prepare_tuplestore(WindowAggState *winstate)
{
	WindowAgg  *node = (WindowAgg *) winstate->ss.ps.plan;
	int			frameOptions = winstate->frameOptions;
	int			numfuncs = winstate->numfuncs;

	/* 如果已经完成了，我们不应该被调用 */
	Assert(winstate->buffer == NULL);

	/* 创建新的 tuplestore */
	winstate->buffer = tuplestore_begin_heap(false, false, work_mem);

	/*
	 * 为 tuplestore 设置读取指针。current 指针不需要 BACKWARD 能力，但每个
	 * 窗口函数的读取指针需要，而且如果我们可能需要重启聚合，聚合指针也需要。
	 */
	winstate->current_ptr = 0;	/* 读取指针 0 是预分配的 */

	/* 重置 current 指针的默认 REWIND 能力位 */
	tuplestore_set_eflags(winstate->buffer, 0);

	/* 如果需要，为聚合创建读取指针 */
	if (winstate->numaggs > 0)
	{
		WindowObject agg_winobj = winstate->agg_winobj;
		int			readptr_flags = 0;

		/*
		 * 如果帧头可能移动，或者存在 EXCLUSION 子句，我们可能需要重启聚合 ...
		 */
		if (!(frameOptions & FRAMEOPTION_START_UNBOUNDED_PRECEDING) ||
			(frameOptions & FRAMEOPTION_EXCLUSION))
		{
			/* ... 因此创建一个标记指针来跟踪帧头 */
			agg_winobj->markptr = tuplestore_alloc_read_pointer(winstate->buffer, 0);
			/* 并且读取指针需要 BACKWARD 能力 */
			readptr_flags |= EXEC_FLAG_BACKWARD;
		}

		agg_winobj->readptr = tuplestore_alloc_read_pointer(winstate->buffer,
															readptr_flags);
	}

	/* 为每个真正的窗口函数创建标记指针和读取指针 */
	for (int i = 0; i < numfuncs; i++)
	{
		WindowStatePerFunc perfuncstate = &(winstate->perfunc[i]);

		if (!perfuncstate->plain_agg)
		{
			WindowObject winobj = perfuncstate->winobj;

			winobj->markptr = tuplestore_alloc_read_pointer(winstate->buffer,
															0);
			winobj->readptr = tuplestore_alloc_read_pointer(winstate->buffer,
															EXEC_FLAG_BACKWARD);
		}
	}

	/*
	 * 如果处于 RANGE 或 GROUPS 模式，那么除了某些退化情况外，确定帧边界需要
	 * 物理访问帧端点行。我们创建读取指针来指向这些行，以简化访问并确保
	 * tuplestore 不会过早丢弃端点行。（必须在与 update_frameheadpos 和
	 * update_frametailpos 需要指针完全相同的情况下创建指针。）
	 */
	winstate->framehead_ptr = winstate->frametail_ptr = -1; /* 如果不使用 */

	if (frameOptions & (FRAMEOPTION_RANGE | FRAMEOPTION_GROUPS))
	{
		if (((frameOptions & FRAMEOPTION_START_CURRENT_ROW) &&
			 node->ordNumCols != 0) ||
			(frameOptions & FRAMEOPTION_START_OFFSET))
			winstate->framehead_ptr =
				tuplestore_alloc_read_pointer(winstate->buffer, 0);
		if (((frameOptions & FRAMEOPTION_END_CURRENT_ROW) &&
			 node->ordNumCols != 0) ||
			(frameOptions & FRAMEOPTION_END_OFFSET))
			winstate->frametail_ptr =
				tuplestore_alloc_read_pointer(winstate->buffer, 0);
	}

	/*
	 * 如果我们有一个需要知道当前行同等行组边界的排除子句，就创建一个读取指针
	 * 来跟踪同等行组的尾部位置（即下一个同等行组的第一行）。头部位置不需要
	 * 自己的指针，因为我们在推进当前行时会顺带维护它。
	 */
	winstate->grouptail_ptr = -1;

	if ((frameOptions & (FRAMEOPTION_EXCLUDE_GROUP |
						 FRAMEOPTION_EXCLUDE_TIES)) &&
		node->ordNumCols != 0)
	{
		winstate->grouptail_ptr =
			tuplestore_alloc_read_pointer(winstate->buffer, 0);
	}
}

/*
 * begin_partition
 * 开始缓冲下一个分区的行。
 */
static void
begin_partition(WindowAggState *winstate)
{
	PlanState  *outerPlan = outerPlanState(winstate);
	int			numfuncs = winstate->numfuncs;

	winstate->partition_spooled = false;
	winstate->framehead_valid = false;
	winstate->frametail_valid = false;
	winstate->grouptail_valid = false;
	winstate->spooled_rows = 0;
	winstate->currentpos = 0;
	winstate->frameheadpos = 0;
	winstate->frametailpos = 0;
	winstate->currentgroup = 0;
	winstate->frameheadgroup = 0;
	winstate->frametailgroup = 0;
	winstate->groupheadpos = 0;
	winstate->grouptailpos = -1;	/* 参见 update_grouptailpos */
	ExecClearTuple(winstate->agg_row_slot);
	if (winstate->framehead_slot)
		ExecClearTuple(winstate->framehead_slot);
	if (winstate->frametail_slot)
		ExecClearTuple(winstate->frametail_slot);

	/*
	 * 如果这是第一个分区，我们需要获取第一行输入行并存入 first_part_slot。
	 */
	if (TupIsNull(winstate->first_part_slot))
	{
		TupleTableSlot *outerslot = ExecProcNode(outerPlan);

		if (!TupIsNull(outerslot))
			ExecCopySlot(winstate->first_part_slot, outerslot);
		else
		{
			/* 外表计划为空，因此我们无事可做 */
			winstate->partition_spooled = true;
			winstate->more_partitions = false;
			return;
		}
	}

	/* 如果尚未创建，则创建新的 tuplestore。 */
	if (unlikely(winstate->buffer == NULL))
		prepare_tuplestore(winstate);

	winstate->next_partition = false;

	if (winstate->numaggs > 0)
	{
		WindowObject agg_winobj = winstate->agg_winobj;

		/* 重置聚合函数的标记位置和查找（seek）位置 */
		agg_winobj->markpos = -1;
		agg_winobj->seekpos = -1;

		/* 同时重置聚合的行计数器 */
		winstate->aggregatedbase = 0;
		winstate->aggregatedupto = 0;
	}

	/* 重置每个真正窗口函数的标记位置和查找位置 */
	for (int i = 0; i < numfuncs; i++)
	{
		WindowStatePerFunc perfuncstate = &(winstate->perfunc[i]);

		if (!perfuncstate->plain_agg)
		{
			WindowObject winobj = perfuncstate->winobj;

			winobj->markpos = -1;
			winobj->seekpos = -1;

			/* 重置非空映射 */
			if (winobj->ignore_nulls == IGNORE_NULLS ||
				winobj->ignore_nulls == PARSER_IGNORE_NULLS)
			{
				int			numargs = perfuncstate->numArguments;

				for (int j = 0; j < numargs; j++)
				{
					int			n = winobj->num_notnull_info[j];

					if (n > 0)
						memset(winobj->notnull_info[j], 0,
							   NN_POS_TO_BYTES(n));
				}
			}
		}
	}

	/*
	 * 将第一个元组存入 tuplestore（现在它总是可用的；我们要么在上面读取了它，
	 * 要么在上一分区末尾保存了它）
	 */
	tuplestore_puttupleslot(winstate->buffer, winstate->first_part_slot);
	winstate->spooled_rows++;
}

/*
 * 从外表节点读取元组，直到并包括位置 'pos'，并将它们存入 tuplestore。
 * 如果 pos 为 -1，则读取整个分区。
 */
static void
spool_tuples(WindowAggState *winstate, int64 pos)
{
	WindowAgg  *node = (WindowAgg *) winstate->ss.ps.plan;
	PlanState  *outerPlan;
	TupleTableSlot *outerslot;
	MemoryContext oldcontext;

	if (!winstate->buffer)
		return;					/* 仅作安全检查 */
	if (winstate->partition_spooled)
		return;					/* 整个分区已经处理完毕 */

	/*
	 * 处于直通（pass-through）模式时，我们可以直接耗尽当前分区中的所有元组。
	 * 我们不再需要这些元组来继续求值窗口函数，但如果本节点不是顶层窗口，我们
	 * 确实需要保留它们，因为上方的另一个 WindowAgg 节点必须看到这些元组。
	 */
	if (winstate->status != WINDOWAGG_RUN)
	{
		Assert(winstate->status == WINDOWAGG_PASSTHROUGH ||
			   winstate->status == WINDOWAGG_PASSTHROUGH_STRICT);

		pos = -1;
	}

	/*
	 * 如果 tuplestore 已经溢出到磁盘，交替读写会因频繁刷盘而变得相当昂贵。
	 * 一次性强制将整个分区缓冲（spool）下来反而更便宜。
	 *
	 * XXX 这是一个糟糕的权宜之计——最好在 tuplestore 内部修复该性能问题。
	 * FIXME
	 */
	else if (!tuplestore_in_memory(winstate->buffer))
		pos = -1;

	outerPlan = outerPlanState(winstate);

	/* 必须处于查询上下文中才能调用 outerplan */
	oldcontext = MemoryContextSwitchTo(winstate->ss.ps.ps_ExprContext->ecxt_per_query_memory);

	while (winstate->spooled_rows <= pos || pos == -1)
	{
		outerslot = ExecProcNode(outerPlan);
		if (TupIsNull(outerslot))
		{
			/* 到达最后一个分区的末尾 */
			winstate->partition_spooled = true;
			winstate->more_partitions = false;
			break;
		}

		if (node->partNumCols > 0)
		{
			ExprContext *econtext = winstate->tmpcontext;

			econtext->ecxt_innertuple = winstate->first_part_slot;
			econtext->ecxt_outertuple = outerslot;

			/* 检查此元组是否仍属于当前分区 */
			if (!ExecQualAndReset(winstate->partEqfunction, econtext))
			{
				/*
				 * 分区末尾；复制该元组以供下一周期使用。
				 */
				ExecCopySlot(winstate->first_part_slot, outerslot);
				winstate->partition_spooled = true;
				winstate->more_partitions = true;
				break;
			}
		}

		/*
		 * 记住该元组，除非我们是顶层窗口并且处于直通模式。
		 */
		if (winstate->status != WINDOWAGG_PASSTHROUGH_STRICT)
		{
			/* 仍在分区内，因此将其存入 tuplestore */
			tuplestore_puttupleslot(winstate->buffer, outerslot);
			winstate->spooled_rows++;
		}
	}

	MemoryContextSwitchTo(oldcontext);
}

/*
 * release_partition
 * 清除分区内保存的信息，包括 tuplestore 和聚合结果。
 */
static void
release_partition(WindowAggState *winstate)
{
	int			i;

	for (i = 0; i < winstate->numfuncs; i++)
	{
		WindowStatePerFunc perfuncstate = &(winstate->perfunc[i]);

		/* 释放此窗口函数的任何分区局部状态 */
		if (perfuncstate->winobj)
			perfuncstate->winobj->localmem = NULL;
	}

	/*
	 * 释放所有分区局部内存（特别是我们在上面循环中可能已经破坏了指针的任何
	 * 分区局部状态，以及任何聚合临时数据）。我们不依赖逐个 pfree，因为某些
	 * 聚合函数可能分配了我们没有直接指针的数据。
	 */
	MemoryContextReset(winstate->partcontext);
	MemoryContextReset(winstate->aggcontext);
	for (i = 0; i < winstate->numaggs; i++)
	{
		if (winstate->peragg[i].aggcontext != winstate->aggcontext)
			MemoryContextReset(winstate->peragg[i].aggcontext);
	}

	if (winstate->buffer)
		tuplestore_clear(winstate->buffer);
	winstate->partition_spooled = false;
	winstate->next_partition = true;
}

/*
 * row_is_in_frame
 * 根据我们的窗口帧规则判断某一行是否在当前行的窗口帧内
 *
 * 如果 fetch_tuple 为 false，调用方必须已经确定该行在分区内，且已将其
 * 获取到一个槽中。本函数仅封装帧规则。
 *
 * 返回值：
 * -1：该行在帧外，且后续任何行都不可能在帧内
 * 0：该行在帧外，但后续行可能在帧内
 * 1：该行在帧内
 *
 * 可能会覆盖 winstate->temp_slot_2。
 */
static int
row_is_in_frame(WindowObject winobj, int64 pos, TupleTableSlot *slot,
				bool fetch_tuple)
{
	WindowAggState *winstate = winobj->winstate;
	int			frameOptions = winstate->frameOptions;

	Assert(pos >= 0);			/* 否则为调用方错误 */

	/*
	 * 首先，检查帧起始条件。我们不妨始终将此工作委托给 update_frameheadpos；
	 * 它不会增加任何显著开销。
	 */
	update_frameheadpos(winstate);
	if (pos < winstate->frameheadpos)
		return 0;

	/*
	 * 到目前为止一切正常，现在检查帧结束条件。在这里，我们在简单情况下避免
	 * 调用 update_frametailpos，以免把元组缓冲到超出必要的更远位置。
	 */
	if (frameOptions & FRAMEOPTION_END_CURRENT_ROW)
	{
		if (frameOptions & FRAMEOPTION_ROWS)
		{
			/* 当前行之后的行都在帧外 */
			if (pos > winstate->currentpos)
				return -1;
		}
		else if (frameOptions & (FRAMEOPTION_RANGE | FRAMEOPTION_GROUPS))
		{
			/* 后续非同等行在帧外 */
			if (pos > winstate->currentpos)
			{
				if (fetch_tuple)	/* 是否需要获取元组？ */
					if (!window_gettupleslot(winobj, pos, slot))
						return -1;
				if (!are_peers(winstate, slot, winstate->ss.ss_ScanTupleSlot))
					return -1;
			}
		}
		else
			Assert(false);
	}
	else if (frameOptions & FRAMEOPTION_END_OFFSET)
	{
		if (frameOptions & FRAMEOPTION_ROWS)
		{
			int64		offset = DatumGetInt64(winstate->endOffsetValue);
			int64		frameendpos = 0;

			/* 当前行 + offset 之后的行都在帧外 */
			if (frameOptions & FRAMEOPTION_END_OFFSET_PRECEDING)
				offset = -offset;

			/*
			 * 如果发生溢出，说明帧末尾超出了 int64 的范围。由于 currentpos >= 0，
			 * 这只可能是正溢出。我们将其视为帧延伸到分区末尾。
			 */
			if (!pg_add_s64_overflow(winstate->currentpos, offset,
									 &frameendpos) &&
				pos > frameendpos)
				return -1;
		}
		else if (frameOptions & (FRAMEOPTION_RANGE | FRAMEOPTION_GROUPS))
		{
			/* 复杂情况，因此委托给 update_frametailpos */
			update_frametailpos(winstate);
			if (pos >= winstate->frametailpos)
				return -1;
		}
		else
			Assert(false);
	}

	/* 检查排除子句 */
	if (frameOptions & FRAMEOPTION_EXCLUDE_CURRENT_ROW)
	{
		if (pos == winstate->currentpos)
			return 0;
	}
	else if ((frameOptions & FRAMEOPTION_EXCLUDE_GROUP) ||
			 ((frameOptions & FRAMEOPTION_EXCLUDE_TIES) &&
			  pos != winstate->currentpos))
	{
		WindowAgg  *node = (WindowAgg *) winstate->ss.ps.plan;

		/* 如果没有 ORDER BY，则所有行相互都是同等行 */
		if (node->ordNumCols == 0)
			return 0;
		/* 否则，检查同等行组边界 */
		if (pos >= winstate->groupheadpos)
		{
			update_grouptailpos(winstate);
			if (pos < winstate->grouptailpos)
				return 0;
		}
	}

	/* 如果到达这里，则说明在帧内 */
	return 1;
}

/*
 * update_frameheadpos
 * 使 frameheadpos 对当前行有效
 *
 * 注意，计算 frameheadpos 时不考虑任何窗口排除子句；为此目的，即使当前行
 * 和/或其同等行稍后必须被排除，它们也被视为帧的一部分。
 *
 * 可能会覆盖 winstate->temp_slot_2。
 */
static void
update_frameheadpos(WindowAggState *winstate)
{
	WindowAgg  *node = (WindowAgg *) winstate->ss.ps.plan;
	int			frameOptions = winstate->frameOptions;
	MemoryContext oldcontext;

	if (winstate->framehead_valid)
		return;					/* 对当前行而言已知 */

	/* 我们可能会在短生命周期的内存上下文中被调用 */
	oldcontext = MemoryContextSwitchTo(winstate->ss.ps.ps_ExprContext->ecxt_per_query_memory);

	if (frameOptions & FRAMEOPTION_START_UNBOUNDED_PRECEDING)
	{
		/* 在 UNBOUNDED PRECEDING 模式下，帧头总是第 0 行 */
		winstate->frameheadpos = 0;
		winstate->framehead_valid = true;
	}
	else if (frameOptions & FRAMEOPTION_START_CURRENT_ROW)
	{
		if (frameOptions & FRAMEOPTION_ROWS)
		{
			/* 在 ROWS 模式下，帧头与当前行相同 */
			winstate->frameheadpos = winstate->currentpos;
			winstate->framehead_valid = true;
		}
		else if (frameOptions & (FRAMEOPTION_RANGE | FRAMEOPTION_GROUPS))
		{
			/* 如果没有 ORDER BY，则所有行相互都是同等行 */
			if (node->ordNumCols == 0)
			{
				winstate->frameheadpos = 0;
				winstate->framehead_valid = true;
				MemoryContextSwitchTo(oldcontext);
				return;
			}

			/*
			 * 在 RANGE 或 GROUPS START_CURRENT_ROW 模式下，帧头是当前行的第一个同等行。
			 * 我们在 framehead_slot 中保留最后已知的帧头行的副本，并按需推进。注意，
			 * 如果到达分区末尾，我们将使 frameheadpos = end+1 且 framehead_slot 为空。
			 */
			tuplestore_select_read_pointer(winstate->buffer,
										   winstate->framehead_ptr);
			if (winstate->frameheadpos == 0 &&
				TupIsNull(winstate->framehead_slot))
			{
				/* 如果尚未获取，则将第一行获取到 framehead_slot 中 */
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->framehead_slot))
					elog(ERROR, "unexpected end of tuplestore");
			}

			while (!TupIsNull(winstate->framehead_slot))
			{
				if (are_peers(winstate, winstate->framehead_slot,
							  winstate->ss.ss_ScanTupleSlot))
					break;		/* 此行就是正确的帧头 */
				/* 注意，即使获取失败，我们也推进 frameheadpos */
				winstate->frameheadpos++;
				spool_tuples(winstate, winstate->frameheadpos);
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->framehead_slot))
					break;		/* 分区末尾 */
			}
			winstate->framehead_valid = true;
		}
		else
			Assert(false);
	}
	else if (frameOptions & FRAMEOPTION_START_OFFSET)
	{
		if (frameOptions & FRAMEOPTION_ROWS)
		{
			/* 在 ROWS 模式下，边界在物理上是当前行的前/后 n 行 */
			int64		offset = DatumGetInt64(winstate->startOffsetValue);

			if (frameOptions & FRAMEOPTION_START_OFFSET_PRECEDING)
				offset = -offset;

			/*
			 * 如果发生溢出，说明帧头超出了 int64 的范围。由于 currentpos >= 0，
			 * 这只可能是正溢出。我们将其视为超出分区末尾。
			 */
			if (pg_add_s64_overflow(winstate->currentpos, offset,
									&winstate->frameheadpos))
				winstate->frameheadpos = PG_INT64_MAX;

			/* 帧头不能跑到第一行之前 */
			if (winstate->frameheadpos < 0)
				winstate->frameheadpos = 0;
			else if (winstate->frameheadpos > winstate->currentpos + 1)
			{
				/* 确保 frameheadpos 没有超过分区末尾 */
				spool_tuples(winstate, winstate->frameheadpos - 1);
				if (winstate->frameheadpos > winstate->spooled_rows)
					winstate->frameheadpos = winstate->spooled_rows;
			}
			winstate->framehead_valid = true;
		}
		else if (frameOptions & FRAMEOPTION_RANGE)
		{
			/*
			 * 在 RANGE START_OFFSET 模式下，帧头是相对于当前行满足 in_range 约束的
			 * 第一行。我们在 framehead_slot 中保留最后已知的帧头行的副本，并按需推进。
			 * 注意，如果到达分区末尾，我们将使 frameheadpos = end+1 且 framehead_slot
			 * 为空。
			 */
			int			sortCol = node->ordColIdx[0];
			bool		sub,
						less;

			/* 必须有一个排序列 */
			Assert(node->ordNumCols == 1);

			/* 预计算 in_range 检查所需的标志 */
			if (frameOptions & FRAMEOPTION_START_OFFSET_PRECEDING)
				sub = true;		/* 从当前行减去 startOffset */
			else
				sub = false;	/* 加上它 */
			less = false;		/* 通常，我们希望帧头 >= sum */
			/* 如果排序顺序是降序，则翻转两个标志 */
			if (!winstate->inRangeAsc)
			{
				sub = !sub;
				less = true;
			}

			tuplestore_select_read_pointer(winstate->buffer,
										   winstate->framehead_ptr);
			if (winstate->frameheadpos == 0 &&
				TupIsNull(winstate->framehead_slot))
			{
				/* 如果尚未获取，则将第一行获取到 framehead_slot 中 */
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->framehead_slot))
					elog(ERROR, "unexpected end of tuplestore");
			}

			while (!TupIsNull(winstate->framehead_slot))
			{
				Datum		headval,
							currval;
				bool		headisnull,
							currisnull;

				headval = slot_getattr(winstate->framehead_slot, sortCol,
									   &headisnull);
				currval = slot_getattr(winstate->ss.ss_ScanTupleSlot, sortCol,
									   &currisnull);
				if (headisnull || currisnull)
				{
					/* 行序仅取决于 nulls_first */
					if (winstate->inRangeNullsFirst)
					{
						/* 如果 head 为空而 curr 不为空，则推进 head */
						if (!headisnull || currisnull)
							break;
					}
					else
					{
						/* 如果 head 不为空而 curr 为空，则推进 head */
						if (headisnull || !currisnull)
							break;
					}
				}
				else
				{
					if (DatumGetBool(FunctionCall5Coll(&winstate->startInRangeFunc,
													   winstate->inRangeColl,
													   headval,
													   currval,
													   winstate->startOffsetValue,
													   BoolGetDatum(sub),
													   BoolGetDatum(less))))
						break;	/* 此行就是正确的帧头 */
				}
				/* 注意，即使获取失败，我们也推进 frameheadpos */
				winstate->frameheadpos++;
				spool_tuples(winstate, winstate->frameheadpos);
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->framehead_slot))
					break;		/* 分区末尾 */
			}
			winstate->framehead_valid = true;
		}
		else if (frameOptions & FRAMEOPTION_GROUPS)
		{
			/*
			 * 在 GROUPS START_OFFSET 模式下，帧头是其组号满足偏移量约束的第一个同等
			 * 行组的第一行。我们在 framehead_slot 中保留最后已知的帧头行的副本，并按需
			 * 推进。注意，如果到达分区末尾，我们将使 frameheadpos = end+1 且
			 * framehead_slot 为空。
			 */
			int64		offset = DatumGetInt64(winstate->startOffsetValue);
			int64		minheadgroup = 0;

			if (frameOptions & FRAMEOPTION_START_OFFSET_PRECEDING)
				minheadgroup = winstate->currentgroup - offset;
			else
			{
				/*
				 * 如果发生溢出，说明目标组超出了 int64 的范围。我们将其视为"无穷大"，
				 * 这确保下面的循环推进到分区末尾。
				 */
				if (pg_add_s64_overflow(winstate->currentgroup, offset,
										&minheadgroup))
					minheadgroup = PG_INT64_MAX;
			}

			tuplestore_select_read_pointer(winstate->buffer,
										   winstate->framehead_ptr);
			if (winstate->frameheadpos == 0 &&
				TupIsNull(winstate->framehead_slot))
			{
				/* 如果尚未获取，则将第一行获取到 framehead_slot 中 */
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->framehead_slot))
					elog(ERROR, "unexpected end of tuplestore");
			}

			while (!TupIsNull(winstate->framehead_slot))
			{
				if (winstate->frameheadgroup >= minheadgroup)
					break;		/* 此行就是正确的帧头 */
				ExecCopySlot(winstate->temp_slot_2, winstate->framehead_slot);
				/* 注意，即使获取失败，我们也推进 frameheadpos */
				winstate->frameheadpos++;
				spool_tuples(winstate, winstate->frameheadpos);
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->framehead_slot))
					break;		/* 分区末尾 */
				if (!are_peers(winstate, winstate->temp_slot_2,
							   winstate->framehead_slot))
					winstate->frameheadgroup++;
			}
			ExecClearTuple(winstate->temp_slot_2);
			winstate->framehead_valid = true;
		}
		else
			Assert(false);
	}
	else
		Assert(false);

	MemoryContextSwitchTo(oldcontext);
}

/*
 * update_frametailpos
 * 使 frametailpos 对当前行有效
 *
 * 注意，计算 frametailpos 时不考虑任何窗口排除子句；为此目的，即使当前行
 * 和/或其同等行稍后必须被排除，它们也被视为帧的一部分。
 *
 * 可能会覆盖 winstate->temp_slot_2。
 */
static void
update_frametailpos(WindowAggState *winstate)
{
	WindowAgg  *node = (WindowAgg *) winstate->ss.ps.plan;
	int			frameOptions = winstate->frameOptions;
	MemoryContext oldcontext;

	if (winstate->frametail_valid)
		return;					/* 对当前行而言已知 */

	/* 我们可能会在短生命周期的内存上下文中被调用 */
	oldcontext = MemoryContextSwitchTo(winstate->ss.ps.ps_ExprContext->ecxt_per_query_memory);

	if (frameOptions & FRAMEOPTION_END_UNBOUNDED_FOLLOWING)
	{
		/* 在 UNBOUNDED FOLLOWING 模式下，所有分区行都在帧内 */
		spool_tuples(winstate, -1);
		winstate->frametailpos = winstate->spooled_rows;
		winstate->frametail_valid = true;
	}
	else if (frameOptions & FRAMEOPTION_END_CURRENT_ROW)
	{
		if (frameOptions & FRAMEOPTION_ROWS)
		{
			/* 在 ROWS 模式下，恰好直到当前行的所有行都在帧内 */
			winstate->frametailpos = winstate->currentpos + 1;
			winstate->frametail_valid = true;
		}
		else if (frameOptions & (FRAMEOPTION_RANGE | FRAMEOPTION_GROUPS))
		{
			/* 如果没有 ORDER BY，则所有行相互都是同等行 */
			if (node->ordNumCols == 0)
			{
				spool_tuples(winstate, -1);
				winstate->frametailpos = winstate->spooled_rows;
				winstate->frametail_valid = true;
				MemoryContextSwitchTo(oldcontext);
				return;
			}

			/*
			 * 在 RANGE 或 GROUPS END_CURRENT_ROW 模式下，帧末尾是当前行的最后一个同等
			 * 行，帧尾是其后的那一行（如有）。我们在 frametail_slot 中保留最后已知的
			 * 帧尾行的副本，并按需推进。注意，如果到达分区末尾，我们将使
			 * frametailpos = end+1 且 frametail_slot 为空。
			 */
			tuplestore_select_read_pointer(winstate->buffer,
										   winstate->frametail_ptr);
			if (winstate->frametailpos == 0 &&
				TupIsNull(winstate->frametail_slot))
			{
				/* 如果尚未获取，则将第一行获取到 frametail_slot 中 */
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->frametail_slot))
					elog(ERROR, "unexpected end of tuplestore");
			}

			while (!TupIsNull(winstate->frametail_slot))
			{
				if (winstate->frametailpos > winstate->currentpos &&
					!are_peers(winstate, winstate->frametail_slot,
							   winstate->ss.ss_ScanTupleSlot))
					break;		/* 此行就是帧尾 */
				/* 注意，即使获取失败，我们也推进 frametailpos */
				winstate->frametailpos++;
				spool_tuples(winstate, winstate->frametailpos);
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->frametail_slot))
					break;		/* 分区末尾 */
			}
			winstate->frametail_valid = true;
		}
		else
			Assert(false);
	}
	else if (frameOptions & FRAMEOPTION_END_OFFSET)
	{
		if (frameOptions & FRAMEOPTION_ROWS)
		{
			/* 在 ROWS 模式下，边界在物理上是当前行的前/后 n 行 */
			int64		offset = DatumGetInt64(winstate->endOffsetValue);

			if (frameOptions & FRAMEOPTION_END_OFFSET_PRECEDING)
				offset = -offset;

			/*
			 * 如果发生溢出，说明帧尾超出了 int64 的范围。由于 currentpos >= 0，
			 * 这只可能是正溢出。我们将其视为超出分区末尾。
			 */
			if (pg_add_s64_overflow(winstate->currentpos, offset,
									&winstate->frametailpos) ||
				pg_add_s64_overflow(winstate->frametailpos, 1,
									&winstate->frametailpos))
				winstate->frametailpos = PG_INT64_MAX;

			/* frametailpos 的最小允许值是 0 */
			if (winstate->frametailpos < 0)
				winstate->frametailpos = 0;
			else if (winstate->frametailpos > winstate->currentpos + 1)
			{
				/* 确保 frametailpos 没有超过分区末尾 */
				spool_tuples(winstate, winstate->frametailpos - 1);
				if (winstate->frametailpos > winstate->spooled_rows)
					winstate->frametailpos = winstate->spooled_rows;
			}
			winstate->frametail_valid = true;
		}
		else if (frameOptions & FRAMEOPTION_RANGE)
		{
			/*
			 * 在 RANGE END_OFFSET 模式下，帧末尾是相对于当前行满足 in_range 约束的
			 * 最后一行，帧尾是其后的那一行（如有）。我们在 frametail_slot 中保留最后
			 * 已知的帧尾行的副本，并按需推进。注意，如果到达分区末尾，我们将使
			 * frametailpos = end+1 且 frametail_slot 为空。
			 */
			int			sortCol = node->ordColIdx[0];
			bool		sub,
						less;

			/* 必须有一个排序列 */
			Assert(node->ordNumCols == 1);

			/* 预计算 in_range 检查所需的标志 */
			if (frameOptions & FRAMEOPTION_END_OFFSET_PRECEDING)
				sub = true;		/* 从当前行减去 endOffset */
			else
				sub = false;	/* 加上它 */
			less = true;		/* 通常，我们希望帧尾 <= sum */
			/* 如果排序顺序是降序，则翻转两个标志 */
			if (!winstate->inRangeAsc)
			{
				sub = !sub;
				less = false;
			}

			tuplestore_select_read_pointer(winstate->buffer,
										   winstate->frametail_ptr);
			if (winstate->frametailpos == 0 &&
				TupIsNull(winstate->frametail_slot))
			{
				/* 如果尚未获取，则将第一行获取到 frametail_slot 中 */
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->frametail_slot))
					elog(ERROR, "unexpected end of tuplestore");
			}

			while (!TupIsNull(winstate->frametail_slot))
			{
				Datum		tailval,
							currval;
				bool		tailisnull,
							currisnull;

				tailval = slot_getattr(winstate->frametail_slot, sortCol,
									   &tailisnull);
				currval = slot_getattr(winstate->ss.ss_ScanTupleSlot, sortCol,
									   &currisnull);
				if (tailisnull || currisnull)
				{
					/* 行序仅取决于 nulls_first */
					if (winstate->inRangeNullsFirst)
					{
						/* 如果 tail 为空或 curr 不为空，则推进 tail */
						if (!tailisnull)
							break;
					}
					else
					{
						/* 如果 tail 不为空或 curr 为空，则推进 tail */
						if (!currisnull)
							break;
					}
				}
				else
				{
					if (!DatumGetBool(FunctionCall5Coll(&winstate->endInRangeFunc,
														winstate->inRangeColl,
														tailval,
														currval,
														winstate->endOffsetValue,
														BoolGetDatum(sub),
														BoolGetDatum(less))))
						break;	/* 此行就是正确的帧尾 */
				}
				/* 注意，即使获取失败，我们也推进 frametailpos */
				winstate->frametailpos++;
				spool_tuples(winstate, winstate->frametailpos);
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->frametail_slot))
					break;		/* 分区末尾 */
			}
			winstate->frametail_valid = true;
		}
		else if (frameOptions & FRAMEOPTION_GROUPS)
		{
			/*
			 * 在 GROUPS END_OFFSET 模式下，帧末尾是其组号满足偏移量约束的最后一个同等
			 * 行组的最后一行，帧尾是其后的那一行（如有）。我们在 frametail_slot 中
			 * 保留最后已知的帧尾行的副本，并按需推进。注意，如果到达分区末尾，我们将使
			 * frametailpos = end+1 且 frametail_slot 为空。
			 */
			int64		offset = DatumGetInt64(winstate->endOffsetValue);
			int64		maxtailgroup = 0;

			if (frameOptions & FRAMEOPTION_END_OFFSET_PRECEDING)
				maxtailgroup = winstate->currentgroup - offset;
			else
			{
				/*
				 * 如果发生溢出，说明目标组超出了 int64 的范围。我们将其视为"无穷大"，
				 * 这确保下面的循环推进到分区末尾。
				 */
				if (pg_add_s64_overflow(winstate->currentgroup, offset,
										&maxtailgroup))
					maxtailgroup = PG_INT64_MAX;
			}

			tuplestore_select_read_pointer(winstate->buffer,
										   winstate->frametail_ptr);
			if (winstate->frametailpos == 0 &&
				TupIsNull(winstate->frametail_slot))
			{
				/* 如果尚未获取，则将第一行获取到 frametail_slot 中 */
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->frametail_slot))
					elog(ERROR, "unexpected end of tuplestore");
			}

			while (!TupIsNull(winstate->frametail_slot))
			{
				if (winstate->frametailgroup > maxtailgroup)
					break;		/* 此行就是正确的帧尾 */
				ExecCopySlot(winstate->temp_slot_2, winstate->frametail_slot);
				/* 注意，即使获取失败，我们也推进 frametailpos */
				winstate->frametailpos++;
				spool_tuples(winstate, winstate->frametailpos);
				if (!tuplestore_gettupleslot(winstate->buffer, true, true,
											 winstate->frametail_slot))
					break;		/* 分区末尾 */
				if (!are_peers(winstate, winstate->temp_slot_2,
							   winstate->frametail_slot))
					winstate->frametailgroup++;
			}
			ExecClearTuple(winstate->temp_slot_2);
			winstate->frametail_valid = true;
		}
		else
			Assert(false);
	}
	else
		Assert(false);

	MemoryContextSwitchTo(oldcontext);
}

/*
 * update_grouptailpos
 * 使 grouptailpos 对当前行有效
 *
 * 可能会覆盖 winstate->temp_slot_2。
 */
static void
update_grouptailpos(WindowAggState *winstate)
{
	WindowAgg  *node = (WindowAgg *) winstate->ss.ps.plan;
	MemoryContext oldcontext;

	if (winstate->grouptail_valid)
		return;					/* 对当前行而言已知 */

	/* 我们可能会在短生命周期的内存上下文中被调用 */
	oldcontext = MemoryContextSwitchTo(winstate->ss.ps.ps_ExprContext->ecxt_per_query_memory);

	/* 如果没有 ORDER BY，则所有行相互都是同等行 */
	if (node->ordNumCols == 0)
	{
		spool_tuples(winstate, -1);
		winstate->grouptailpos = winstate->spooled_rows;
		winstate->grouptail_valid = true;
		MemoryContextSwitchTo(oldcontext);
		return;
	}

	/*
	 * 因为仅当当前行推进到新的同等行组时才会重置 grouptail_valid，所以我们
	 * 总是知道需要将 grouptailpos 至少推进一行。因此，与否则相似的帧尾跟踪
	 * 情况不同，我们不需要持久化存储组尾行。
	 */
	Assert(winstate->grouptailpos <= winstate->currentpos);
	tuplestore_select_read_pointer(winstate->buffer,
								   winstate->grouptail_ptr);
	for (;;)
	{
		/* 注意，即使获取失败，我们也推进 grouptailpos */
		winstate->grouptailpos++;
		spool_tuples(winstate, winstate->grouptailpos);
		if (!tuplestore_gettupleslot(winstate->buffer, true, true,
									 winstate->temp_slot_2))
			break;				/* 分区末尾 */
		if (winstate->grouptailpos > winstate->currentpos &&
			!are_peers(winstate, winstate->temp_slot_2,
					   winstate->ss.ss_ScanTupleSlot))
			break;				/* 此行就是组尾 */
	}
	ExecClearTuple(winstate->temp_slot_2);
	winstate->grouptail_valid = true;

	MemoryContextSwitchTo(oldcontext);
}

/*
 * calculate_frame_offsets
 * 		确定 WindowAgg 帧选项的 startOffsetValue 和 endOffsetValue 值。
 */
static pg_noinline void
calculate_frame_offsets(PlanState *pstate)
{
	WindowAggState *winstate = castNode(WindowAggState, pstate);
	ExprContext *econtext;
	int			frameOptions = winstate->frameOptions;
	Datum		value;
	bool		isnull;
	int16		len;
	bool		byval;

	/* 确保我们在此扫描中之前未被调用过 */
	Assert(winstate->all_first);

	econtext = winstate->ss.ps.ps_ExprContext;

	if (frameOptions & FRAMEOPTION_START_OFFSET)
	{
		Assert(winstate->startOffset != NULL);
		value = ExecEvalExprSwitchContext(winstate->startOffset,
										  econtext,
										  &isnull);
		if (isnull)
			ereport(ERROR,
					(errcode(ERRCODE_NULL_VALUE_NOT_ALLOWED),
					 errmsg("frame starting offset must not be null")));
		/* 将值复制到查询级生命周期的内存上下文中 */
		get_typlenbyval(exprType((Node *) winstate->startOffset->expr),
						&len,
						&byval);
		winstate->startOffsetValue = datumCopy(value, byval, len);
		if (frameOptions & (FRAMEOPTION_ROWS | FRAMEOPTION_GROUPS))
		{
			/* 已知该值为 int8 */
			int64		offset = DatumGetInt64(value);

			if (offset < 0)
				ereport(ERROR,
						(errcode(ERRCODE_INVALID_PRECEDING_OR_FOLLOWING_SIZE),
						 errmsg("frame starting offset must not be negative")));
		}
	}

	if (frameOptions & FRAMEOPTION_END_OFFSET)
	{
		Assert(winstate->endOffset != NULL);
		value = ExecEvalExprSwitchContext(winstate->endOffset,
										  econtext,
										  &isnull);
		if (isnull)
			ereport(ERROR,
					(errcode(ERRCODE_NULL_VALUE_NOT_ALLOWED),
					 errmsg("frame ending offset must not be null")));
		/* 将值复制到查询级生命周期的内存上下文中 */
		get_typlenbyval(exprType((Node *) winstate->endOffset->expr),
						&len,
						&byval);
		winstate->endOffsetValue = datumCopy(value, byval, len);
		if (frameOptions & (FRAMEOPTION_ROWS | FRAMEOPTION_GROUPS))
		{
			/* 已知该值为 int8 */
			int64		offset = DatumGetInt64(value);

			if (offset < 0)
				ereport(ERROR,
						(errcode(ERRCODE_INVALID_PRECEDING_OR_FOLLOWING_SIZE),
						 errmsg("frame ending offset must not be negative")));
		}
	}
	winstate->all_first = false;
}

/* -----------------
 * ExecWindowAgg
 *
 * 	ExecWindowAgg 从其外表子计划接收元组并将其存入 tuplestore，然后处理
 * 	窗口函数。此节点既不减少也不筛选任何行，因此返回的行数与其外表子计划
 * 	的结果完全相同。
 * -----------------
 */
static TupleTableSlot *
ExecWindowAgg(PlanState *pstate)
{
	WindowAggState *winstate = castNode(WindowAggState, pstate);
	TupleTableSlot *slot;
	ExprContext *econtext;
	int			i;
	int			numfuncs;

	CHECK_FOR_INTERRUPTS();

	if (winstate->status == WINDOWAGG_DONE)
		return NULL;

	/*
	 * 在第一次调用时（或重新扫描之后）计算帧偏移量值（如有）。假定这些值在
	 * 整个扫描期间保持不变；如果用户给出一个易变（volatile）表达式，我们将
	 * 只使用其初始值。
	 */
	if (unlikely(winstate->all_first))
		calculate_frame_offsets(pstate);

	/* 我们需要循环，因为 runCondition 或 qual 可能会过滤掉元组 */
	for (;;)
	{
		if (winstate->next_partition)
		{
			/* 为第一个分区进行初始化，并设置 current row = 0 */
			begin_partition(winstate);
			/* 如果没有输入行，我们会在下面检测到并退出 */
		}
		else
		{
			/* 在分区内推进当前行 */
			winstate->currentpos++;
			/* 这可能意味着帧也发生了移动 */
			winstate->framehead_valid = false;
			winstate->frametail_valid = false;
			/* 这里我们不需要使 grouptail 失效；见下文 */
		}

		/*
		 * 如果尚未缓冲，则缓冲直到并包括当前行的所有元组
		 */
		spool_tuples(winstate, winstate->currentpos);

		/* 如果到达了此分区的末尾，则移至下一个分区 */
		if (winstate->partition_spooled &&
			winstate->currentpos >= winstate->spooled_rows)
		{
			release_partition(winstate);

			if (winstate->more_partitions)
			{
				begin_partition(winstate);
				Assert(winstate->spooled_rows > 0);

				/* 切换分区时退出直通模式 */
				winstate->status = WINDOWAGG_RUN;
			}
			else
			{
				/* 没有更多分区了？我们完成了 */
				winstate->status = WINDOWAGG_DONE;
				return NULL;
			}
		}

		/* 最终输出执行在 ps_ExprContext 中进行 */
		econtext = winstate->ss.ps.ps_ExprContext;

		/* 为当前行清除每输出元组上下文 */
		ResetExprContext(econtext);

		/*
		 * 从 tuplestore 读取当前行，并保存到 ScanTupleSlot 中。（我们不能依赖
		 * outerplan 的输出槽，因为我们可能需要读取超过当前行的位置。此外，我们
		 * 必须实际从 tuplestore 中复制出该行，因为窗口函数求值可能会导致
		 * tuplestore 将其状态转储到磁盘。）
		 *
		 * 在 GROUPS 模式中，或在跟踪面向同等行组的排除子句时，我们还必须检测
		 * 何时进入新的同等行组，并在发生时更新相关状态。我们使用 temp_slot_2
		 * 临时保存前一行以达到此目的。
		 *
		 * 当前行一定在 tuplestore 中，因为我们上面已经缓冲了它。
		 */
		tuplestore_select_read_pointer(winstate->buffer, winstate->current_ptr);
		if ((winstate->frameOptions & (FRAMEOPTION_GROUPS |
									   FRAMEOPTION_EXCLUDE_GROUP |
									   FRAMEOPTION_EXCLUDE_TIES)) &&
			winstate->currentpos > 0)
		{
			ExecCopySlot(winstate->temp_slot_2, winstate->ss.ss_ScanTupleSlot);
			if (!tuplestore_gettupleslot(winstate->buffer, true, true,
										 winstate->ss.ss_ScanTupleSlot))
				elog(ERROR, "unexpected end of tuplestore");
			if (!are_peers(winstate, winstate->temp_slot_2,
						   winstate->ss.ss_ScanTupleSlot))
			{
				winstate->currentgroup++;
				winstate->groupheadpos = winstate->currentpos;
				winstate->grouptail_valid = false;
			}
			ExecClearTuple(winstate->temp_slot_2);
		}
		else
		{
			if (!tuplestore_gettupleslot(winstate->buffer, true, true,
										 winstate->ss.ss_ScanTupleSlot))
				elog(ERROR, "unexpected end of tuplestore");
		}

		/* 处于直通模式时不要对窗口函数求值 */
		if (winstate->status == WINDOWAGG_RUN)
		{
			/*
			 * 求值真正的窗口函数
			 */
			numfuncs = winstate->numfuncs;
			for (i = 0; i < numfuncs; i++)
			{
				WindowStatePerFunc perfuncstate = &(winstate->perfunc[i]);

				if (perfuncstate->plain_agg)
					continue;
				eval_windowfunction(winstate, perfuncstate,
									&(econtext->ecxt_aggvalues[perfuncstate->wfuncstate->wfuncno]),
									&(econtext->ecxt_aggnulls[perfuncstate->wfuncstate->wfuncno]));
			}

			/*
			 * 求值聚合函数
			 */
			if (winstate->numaggs > 0)
				eval_windowaggregates(winstate);
		}

		/*
		 * 如果我们为帧边界或组边界创建了辅助读取指针，则强制保持它们处于最新状态，
		 * 因为我们不知道窗口函数是否会执行需要它们的操作。未能推进这些指针将导致
		 * 无法从 tuplestore 中裁剪数据，这很糟糕。（如果我们能提前知道窗口函数
		 * 是否会使用帧边界信息，就可以从一开始跳过创建这些指针...但不幸的是，
		 * 窗口函数 API 并不要求这样做。）
		 */
		if (winstate->framehead_ptr >= 0)
			update_frameheadpos(winstate);
		if (winstate->frametail_ptr >= 0)
			update_frametailpos(winstate);
		if (winstate->grouptail_ptr >= 0)
			update_grouptailpos(winstate);

		/*
		 * 从 tuplestore 中截断所有不再需要的行。
		 */
		tuplestore_trim(winstate->buffer);

		/*
		 * 使用窗口函数结果和当前行构造并返回投影元组。设置 ecxt_outertuple 可
		 * 安排任何 Var 相对于该行进行求值。
		 */
		econtext->ecxt_outertuple = winstate->ss.ss_ScanTupleSlot;

		slot = ExecProject(winstate->ss.ps.ps_ProjInfo);

		if (winstate->status == WINDOWAGG_RUN)
		{
			econtext->ecxt_scantuple = slot;

			/*
			 * 现在求值运行条件（run condition），看看我们是否需要进入直通模式，或者
			 * 可能完全停止。
			 */
			if (!ExecQual(winstate->runcondition, econtext))
			{
				/*
				 * 确定要进入哪种模式。如果没有 PARTITION BY 子句且我们是顶层 WindowAgg，
				 * 那么我们就完成了。此元组及任何未来元组都不可能匹配 runcondition。然而，
				 * 当存在 PARTITION BY 子句或者我们不是顶层窗口时，我们不能就此停止，因为
				 * 我们需要要么处理其他分区，要么确保我们上方的 WindowAgg 节点接收到处理
				 * 其 WindowFunc 所需的全部元组。
				 */
				if (winstate->use_pass_through)
				{
					/*
					 * 切换到直通模式时，我们最好将聚合结果置为 NULL，因为它们不再更新，将其
					 * 置为 NULL 可避免旧的过期结果残留。其中一些可能是按引用传递的类型，因此
					 * 我们不能让它们指向已释放的内存。规划器坚持要求 runcondition 中使用的
					 * 过滤条件是严格的，因此顶层 WindowAgg 总会在过滤子句中将这些 NULL 过滤掉。
					 */
					numfuncs = winstate->numfuncs;
					for (i = 0; i < numfuncs; i++)
					{
						econtext->ecxt_aggvalues[i] = (Datum) 0;
						econtext->ecxt_aggnulls[i] = true;
					}

					/*
					 * 当存在 PARTITION BY 子句时，顶层窗口需要 STRICT 直通模式。否则，我们
					 * 必须确保保存不匹配 runcondition 的元组，以便上方的 WindowAgg 可以使用
					 * 它们。
					 */
					if (winstate->top_window)
					{
						winstate->status = WINDOWAGG_PASSTHROUGH_STRICT;
						continue;
					}
					else
					{
						winstate->status = WINDOWAGG_PASSTHROUGH;
					}
				}
				else
				{
					/*
					 * 不需要直通。我们可以直接返回 NULL。不会再有其他元组匹配 runcondition。
					 */
					winstate->status = WINDOWAGG_DONE;
					return NULL;
				}
			}

			/*
			 * 在顶层 WindowAgg 中过滤掉我们不需要的任何元组。
			 */
			if (!ExecQual(winstate->ss.ps.qual, econtext))
			{
				InstrCountFiltered1(winstate, 1);
				continue;
			}

			break;
		}

		/*
		 * 当不处于 WINDOWAGG_RUN 模式时，除非我们是顶层窗口，否则仍然必须返回
		 * 此元组。
		 */
		else if (!winstate->top_window)
			break;
	}

	return slot;
}

/* -----------------
 * ExecInitWindowAgg
 *
 * 	为规划器生成的 WindowAgg 节点创建运行时信息，并初始化其外表子树
 * -----------------
 */
WindowAggState *
ExecInitWindowAgg(WindowAgg *node, EState *estate, int eflags)
{
	WindowAggState *winstate;
	Plan	   *outerPlan;
	ExprContext *econtext;
	ExprContext *tmpcontext;
	WindowStatePerFunc perfunc;
	WindowStatePerAgg peragg;
	int			frameOptions = node->frameOptions;
	int			numfuncs,
				wfuncno,
				numaggs,
				aggno;
	TupleDesc	scanDesc;
	ListCell   *l;

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 创建状态结构
	 */
	winstate = makeNode(WindowAggState);
	winstate->ss.ps.plan = (Plan *) node;
	winstate->ss.ps.state = estate;
	winstate->ss.ps.ExecProcNode = ExecWindowAgg;

	/* 将帧选项复制到状态节点以便于访问 */
	winstate->frameOptions = frameOptions;

	/*
	 * 创建表达式上下文。我们需要两个：一个用于每输入元组处理，一个用于每输出
	 * 元组处理。我们取了个巧，使用 ExecAssignExprContext() 来构建这两个上下文。
	 */
	ExecAssignExprContext(estate, &winstate->ss.ps);
	tmpcontext = winstate->ss.ps.ps_ExprContext;
	winstate->tmpcontext = tmpcontext;
	ExecAssignExprContext(estate, &winstate->ss.ps);

	/* 为分区局部内存等存储创建长生命周期内存上下文 */
	winstate->partcontext =
		AllocSetContextCreate(CurrentMemoryContext,
							  "WindowAgg Partition",
							  ALLOCSET_DEFAULT_SIZES);

	/*
	 * 为聚合状态转移值等创建中生命周期内存上下文。
	 *
	 * 注意，每个移动聚合都使用自己私有的上下文，而不是这一个。
	 */
	winstate->aggcontext =
		AllocSetContextCreate(CurrentMemoryContext,
							  "WindowAgg Aggregates",
							  ALLOCSET_DEFAULT_SIZES);

	/* 只有顶层 WindowAgg 才可能有 qual */
	Assert(node->plan.qual == NIL || node->topWindow);

	/* 初始化过滤条件（qual） */
	winstate->ss.ps.qual = ExecInitQual(node->plan.qual,
										(PlanState *) winstate);

	/*
	 * 如果我们从查询规划器收到了运行条件，则设置它。设置后，这可能允许我们进入
	 * 直通模式，从而无需对当前分区中的 WindowFunc 执行进一步求值，或者当所有
	 * 元组都在同一分区中时可能完全停止返回元组。
	 */
	winstate->runcondition = ExecInitQual(node->runCondition,
										  (PlanState *) winstate);

	/*
	 * 当我们不是顶层 WindowAgg 节点，或者我们是顶层节点但有 PARTITION BY
	 * 子句时，当 runCondition 变为 false 时，我们必须进入某种
	 * WINDOWAGG_PASSTHROUGH* 模式。
	 */
	winstate->use_pass_through = !node->topWindow || node->partNumCols > 0;

	/* 记住我们是顶层窗口还是位于顶层窗口之下 */
	winstate->top_window = node->topWindow;

	/*
	 * 初始化子节点
	 */
	outerPlan = outerPlan(node);
	outerPlanState(winstate) = ExecInitNode(outerPlan, estate, eflags);

	/*
	 * 初始化源元组类型（这也是我们将存入 tuplestore 并在所有工作槽中使用的
	 * 元组类型）。
	 */
	ExecCreateScanSlotFromOuterPlan(estate, &winstate->ss, &TTSOpsMinimalTuple);
	scanDesc = winstate->ss.ss_ScanTupleSlot->tts_tupleDescriptor;

	/* 外表元组不是子节点的元组，而总是最小元组 */
	winstate->ss.ps.outeropsset = true;
	winstate->ss.ps.outerops = &TTSOpsMinimalTuple;
	winstate->ss.ps.outeropsfixed = true;

	/*
	 * 元组表初始化
	 */
	winstate->first_part_slot = ExecInitExtraTupleSlot(estate, scanDesc,
													   &TTSOpsMinimalTuple);
	winstate->agg_row_slot = ExecInitExtraTupleSlot(estate, scanDesc,
													&TTSOpsMinimalTuple);
	winstate->temp_slot_1 = ExecInitExtraTupleSlot(estate, scanDesc,
												   &TTSOpsMinimalTuple);
	winstate->temp_slot_2 = ExecInitExtraTupleSlot(estate, scanDesc,
												   &TTSOpsMinimalTuple);

	/*
	 * 仅在需要时创建帧头槽和帧尾槽（必须在与 update_frameheadpos 和
	 * update_frametailpos 需要它们完全相同的情况下创建槽）
	 */
	winstate->framehead_slot = winstate->frametail_slot = NULL;

	if (frameOptions & (FRAMEOPTION_RANGE | FRAMEOPTION_GROUPS))
	{
		if (((frameOptions & FRAMEOPTION_START_CURRENT_ROW) &&
			 node->ordNumCols != 0) ||
			(frameOptions & FRAMEOPTION_START_OFFSET))
			winstate->framehead_slot = ExecInitExtraTupleSlot(estate, scanDesc,
															  &TTSOpsMinimalTuple);
		if (((frameOptions & FRAMEOPTION_END_CURRENT_ROW) &&
			 node->ordNumCols != 0) ||
			(frameOptions & FRAMEOPTION_END_OFFSET))
			winstate->frametail_slot = ExecInitExtraTupleSlot(estate, scanDesc,
															  &TTSOpsMinimalTuple);
	}

	/*
	 * 初始化结果槽、类型和投影。
	 */
	ExecInitResultTupleSlotTL(&winstate->ss.ps, &TTSOpsVirtual);
	ExecAssignProjectionInfo(&winstate->ss.ps, NULL);

	/* 设置用于比较元组的数据 */
	if (node->partNumCols > 0)
		winstate->partEqfunction =
			execTuplesMatchPrepare(scanDesc,
								   node->partNumCols,
								   node->partColIdx,
								   node->partOperators,
								   node->partCollations,
								   &winstate->ss.ps);

	if (node->ordNumCols > 0)
		winstate->ordEqfunction =
			execTuplesMatchPrepare(scanDesc,
								   node->ordNumCols,
								   node->ordColIdx,
								   node->ordOperators,
								   node->ordCollations,
								   &winstate->ss.ps);

	/*
	 * WindowAgg 节点和 Agg 节点一样使用 aggvalues 和 aggnulls。
	 */
	numfuncs = winstate->numfuncs;
	numaggs = winstate->numaggs;
	econtext = winstate->ss.ps.ps_ExprContext;
	econtext->ecxt_aggvalues = palloc0_array(Datum, numfuncs);
	econtext->ecxt_aggnulls = palloc0_array(bool, numfuncs);

	/*
	 * 分配每窗口函数/每聚合函数状态信息。
	 */
	perfunc = palloc0_array(WindowStatePerFuncData, numfuncs);
	peragg = palloc0_array(WindowStatePerAggData, numaggs);
	winstate->perfunc = perfunc;
	winstate->peragg = peragg;

	wfuncno = -1;
	aggno = -1;
	foreach(l, winstate->funcs)
	{
		WindowFuncExprState *wfuncstate = (WindowFuncExprState *) lfirst(l);
		WindowFunc *wfunc = wfuncstate->wfunc;
		WindowStatePerFunc perfuncstate;
		AclResult	aclresult;
		int			i;

		if (wfunc->winref != node->winref)	/* 规划器出错了吗？ */
			elog(ERROR, "WindowFunc with winref %u assigned to WindowAgg with winref %u",
				 wfunc->winref, node->winref);

		/* 查找先前重复的窗口函数 */
		for (i = 0; i <= wfuncno; i++)
		{
			if (equal(wfunc, perfunc[i].wfunc) &&
				!contain_volatile_functions((Node *) wfunc))
				break;
		}
		if (i <= wfuncno)
		{
			/* 找到与现有项的匹配，因此直接标记它 */
			wfuncstate->wfuncno = i;
			continue;
		}

		/* 没有找到，因此分配一个新的 PerAgg 记录 */
		perfuncstate = &perfunc[++wfuncno];

		/* 用结果数组中分配的索引标记 WindowFunc 状态节点 */
		wfuncstate->wfuncno = wfuncno;

		/* 检查调用窗口函数的权限 */
		aclresult = object_aclcheck(ProcedureRelationId, wfunc->winfnoid, GetUserId(),
									ACL_EXECUTE);
		if (aclresult != ACLCHECK_OK)
			aclcheck_error(aclresult, OBJECT_FUNCTION,
						   get_func_name(wfunc->winfnoid));
		InvokeFunctionExecuteHook(wfunc->winfnoid);

		/* 填充 perfuncstate 数据 */
		perfuncstate->wfuncstate = wfuncstate;
		perfuncstate->wfunc = wfunc;
		perfuncstate->numArguments = list_length(wfuncstate->args);
		perfuncstate->winCollation = wfunc->inputcollid;

		get_typlenbyval(wfunc->wintype,
						&perfuncstate->resulttypeLen,
						&perfuncstate->resulttypeByVal);

		/*
		 * 如果它实际上只是一个普通聚合函数，我们将为它模拟 Agg 环境。
		 */
		perfuncstate->plain_agg = wfunc->winagg;
		if (wfunc->winagg)
		{
			WindowStatePerAgg peraggstate;

			perfuncstate->aggno = ++aggno;
			peraggstate = &winstate->peragg[aggno];
			initialize_peragg(winstate, wfunc, peraggstate);
			peraggstate->wfuncno = wfuncno;
		}
		else
		{
			WindowObject winobj = makeNode(WindowObjectData);

			winobj->winstate = winstate;
			winobj->argstates = wfuncstate->args;
			winobj->localmem = NULL;
			perfuncstate->winobj = winobj;
			winobj->ignore_nulls = wfunc->ignore_nulls;
			init_notnull_info(winobj, perfuncstate);

			/* 它是一个真正的窗口函数，因此设置以便调用它。 */
			fmgr_info_cxt(wfunc->winfnoid, &perfuncstate->flinfo,
						  econtext->ecxt_per_query_memory);
			fmgr_info_set_expr((Node *) wfunc, &perfuncstate->flinfo);
		}
	}

	/* 更新 numfuncs 和 numaggs 以匹配找到的唯一函数数量 */
	winstate->numfuncs = wfuncno + 1;
	winstate->numaggs = aggno + 1;

	/* 如果需要，为聚合设置 WindowObject */
	if (winstate->numaggs > 0)
	{
		WindowObject agg_winobj = makeNode(WindowObjectData);

		agg_winobj->winstate = winstate;
		agg_winobj->argstates = NIL;
		agg_winobj->localmem = NULL;
		/* 确保 markptr = -1 以使其无效。它可能不会被使用 */
		agg_winobj->markptr = -1;
		agg_winobj->readptr = -1;
		winstate->agg_winobj = agg_winobj;
	}

	/* 将状态设为运行中 */
	winstate->status = WINDOWAGG_RUN;

	/* 初始化帧边界偏移量表达式 */
	winstate->startOffset = ExecInitExpr((Expr *) node->startOffset,
										 (PlanState *) winstate);
	winstate->endOffset = ExecInitExpr((Expr *) node->endOffset,
									   (PlanState *) winstate);

	/* 如果需要，查找 in_range 支持函数 */
	if (OidIsValid(node->startInRangeFunc))
		fmgr_info(node->startInRangeFunc, &winstate->startInRangeFunc);
	if (OidIsValid(node->endInRangeFunc))
		fmgr_info(node->endInRangeFunc, &winstate->endInRangeFunc);
	winstate->inRangeColl = node->inRangeColl;
	winstate->inRangeAsc = node->inRangeAsc;
	winstate->inRangeNullsFirst = node->inRangeNullsFirst;

	winstate->all_first = true;
	winstate->partition_spooled = false;
	winstate->more_partitions = false;
	winstate->next_partition = true;

	return winstate;
}

/* -----------------
 * ExecEndWindowAgg
 * -----------------
 */
void
ExecEndWindowAgg(WindowAggState *node)
{
	PlanState  *outerPlan;
	int			i;

	if (node->buffer != NULL)
	{
		tuplestore_end(node->buffer);

		/* 置空以便 release_partition 跳过 tuplestore_clear() */
		node->buffer = NULL;
	}

	release_partition(node);

	for (i = 0; i < node->numaggs; i++)
	{
		if (node->peragg[i].aggcontext != node->aggcontext)
			MemoryContextDelete(node->peragg[i].aggcontext);
	}
	MemoryContextDelete(node->partcontext);
	MemoryContextDelete(node->aggcontext);

	pfree(node->perfunc);
	pfree(node->peragg);

	outerPlan = outerPlanState(node);
	ExecEndNode(outerPlan);
}

/* -----------------
 * ExecReScanWindowAgg
 * -----------------
 */
void
ExecReScanWindowAgg(WindowAggState *node)
{
	PlanState  *outerPlan = outerPlanState(node);
	ExprContext *econtext = node->ss.ps.ps_ExprContext;

	node->status = WINDOWAGG_RUN;
	node->all_first = true;

	/* 释放 tuplestore 等资源 */
	release_partition(node);

	/* 释放所有临时元组，尤其是 first_part_slot */
	ExecClearTuple(node->ss.ss_ScanTupleSlot);
	ExecClearTuple(node->first_part_slot);
	ExecClearTuple(node->agg_row_slot);
	ExecClearTuple(node->temp_slot_1);
	ExecClearTuple(node->temp_slot_2);
	if (node->framehead_slot)
		ExecClearTuple(node->framehead_slot);
	if (node->frametail_slot)
		ExecClearTuple(node->frametail_slot);

	/* 忘记当前的 wfunc 值 */
	MemSet(econtext->ecxt_aggvalues, 0, sizeof(Datum) * node->numfuncs);
	MemSet(econtext->ecxt_aggnulls, 0, sizeof(bool) * node->numfuncs);

	/*
	 * 如果子节点的 chgParam 不为空，则首次 ExecProcNode 会重新扫描该计划。
	 */
	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}

/*
 * initialize_peragg
 *
 * 与 nodeAgg.c 中的几乎相同，只是我们目前不支持 DISTINCT。
 */
static WindowStatePerAggData *
initialize_peragg(WindowAggState *winstate, WindowFunc *wfunc,
				  WindowStatePerAgg peraggstate)
{
	Oid			inputTypes[FUNC_MAX_ARGS];
	int			numArguments;
	HeapTuple	aggTuple;
	Form_pg_aggregate aggform;
	Oid			aggtranstype;
	AttrNumber	initvalAttNo;
	AclResult	aclresult;
	bool		use_ma_code;
	Oid			transfn_oid,
				invtransfn_oid,
				finalfn_oid;
	bool		finalextra;
	char		finalmodify;
	Expr	   *transfnexpr,
			   *invtransfnexpr,
			   *finalfnexpr;
	Datum		textInitVal;
	int			i;
	ListCell   *lc;

	numArguments = list_length(wfunc->args);

	/*
	 * 检查参数数量，以保护此处以及稍后节点执行中的固定大小数组。
	 *
	 * 聚合函数最多可以有 FUNC_MAX_ARGS-1 个参数（对比 AggregateCreate，我们
	 * 希望匹配其错误消息）。通常这在创建 WindowFunc 时就已经检查过，但我们
	 * 有可能正在查看来自某个已存储视图的语法解析树，而该视图是由 FUNC_MAX_ARGS
	 * 值不同的服务器可执行文件生成的，或者是由 parse_func.c 未强制执行正确限制
	 * 的可执行文件生成的。
	 */
	if (numArguments > FUNC_MAX_ARGS - 1)
		ereport(ERROR,
				(errcode(ERRCODE_TOO_MANY_ARGUMENTS),
				 errmsg_plural("aggregates cannot have more than %d argument",
							   "aggregates cannot have more than %d arguments",
							   FUNC_MAX_ARGS - 1,
							   FUNC_MAX_ARGS - 1)));

	i = 0;
	foreach(lc, wfunc->args)
	{
		inputTypes[i++] = exprType((Node *) lfirst(lc));
	}

	aggTuple = SearchSysCache1(AGGFNOID, ObjectIdGetDatum(wfunc->winfnoid));
	if (!HeapTupleIsValid(aggTuple))
		elog(ERROR, "cache lookup failed for aggregate %u",
			 wfunc->winfnoid);
	aggform = (Form_pg_aggregate) GETSTRUCT(aggTuple);

	/*
	 * 确定是否要使用移动聚合实现，并从 pg_aggregate 项中收集正确的字段集合。
	 *
	 * 某个聚合函数可能提供了安全的移动聚合实现和不安全的普通实现，此时我们
	 * 别无选择。否则，如果帧头不会移动，就不需要移动聚合代码。即使我们想使用
	 * 它，如果聚合函数的参数（以及 FILTER 子句，如有）包含任何易变（volatile）
	 * 函数调用，也不要使用它。否则，重启与不重启聚合之间的差异将对用户可见。
	 *
	 * 当参数或 FILTER 子句中存在子计划时，我们也不冒险使用移动聚合。这一部分
	 * 是因为 contain_volatile_functions() 不会深入子计划内部检查；但子计划的
	 * 输出可能易变还有其他原因。例如，syncscan 模式可能导致结果不可重复。
	 */
	if (!OidIsValid(aggform->aggminvtransfn))
		use_ma_code = false;	/* 必要条件 */
	else if (aggform->aggmfinalmodify == AGGMODIFY_READ_ONLY &&
			 aggform->aggfinalmodify != AGGMODIFY_READ_ONLY)
		use_ma_code = true;		/* 出于安全考虑不得不做此决定 */
	else if (winstate->frameOptions & FRAMEOPTION_START_UNBOUNDED_PRECEDING)
		use_ma_code = false;	/* 帧头不可移动 */
	else if (contain_volatile_functions((Node *) wfunc))
		use_ma_code = false;	/* 避免可能的行为变化 */
	else if (contain_subplans((Node *) wfunc))
		use_ma_code = false;	/* 子计划可能包含易变函数 */
	else
		use_ma_code = true;		/* 是的，使用它 */
	if (use_ma_code)
	{
		peraggstate->transfn_oid = transfn_oid = aggform->aggmtransfn;
		peraggstate->invtransfn_oid = invtransfn_oid = aggform->aggminvtransfn;
		peraggstate->finalfn_oid = finalfn_oid = aggform->aggmfinalfn;
		finalextra = aggform->aggmfinalextra;
		finalmodify = aggform->aggmfinalmodify;
		aggtranstype = aggform->aggmtranstype;
		initvalAttNo = Anum_pg_aggregate_aggminitval;
	}
	else
	{
		peraggstate->transfn_oid = transfn_oid = aggform->aggtransfn;
		peraggstate->invtransfn_oid = invtransfn_oid = InvalidOid;
		peraggstate->finalfn_oid = finalfn_oid = aggform->aggfinalfn;
		finalextra = aggform->aggfinalextra;
		finalmodify = aggform->aggfinalmodify;
		aggtranstype = aggform->aggtranstype;
		initvalAttNo = Anum_pg_aggregate_agginitval;
	}

	/*
	 * ExecInitWindowAgg 已经检查了调用聚合函数的权限
	 * ... 但我们仍需检查各组成函数
	 */

	/* 检查聚合函数所有者是否有权限调用各组成函数 */
	{
		HeapTuple	procTuple;
		Oid			aggOwner;

		procTuple = SearchSysCache1(PROCOID,
									ObjectIdGetDatum(wfunc->winfnoid));
		if (!HeapTupleIsValid(procTuple))
			elog(ERROR, "cache lookup failed for function %u",
				 wfunc->winfnoid);
		aggOwner = ((Form_pg_proc) GETSTRUCT(procTuple))->proowner;
		ReleaseSysCache(procTuple);

		aclresult = object_aclcheck(ProcedureRelationId, transfn_oid, aggOwner,
									ACL_EXECUTE);
		if (aclresult != ACLCHECK_OK)
			aclcheck_error(aclresult, OBJECT_FUNCTION,
						   get_func_name(transfn_oid));
		InvokeFunctionExecuteHook(transfn_oid);

		if (OidIsValid(invtransfn_oid))
		{
			aclresult = object_aclcheck(ProcedureRelationId, invtransfn_oid, aggOwner,
										ACL_EXECUTE);
			if (aclresult != ACLCHECK_OK)
				aclcheck_error(aclresult, OBJECT_FUNCTION,
							   get_func_name(invtransfn_oid));
			InvokeFunctionExecuteHook(invtransfn_oid);
		}

		if (OidIsValid(finalfn_oid))
		{
			aclresult = object_aclcheck(ProcedureRelationId, finalfn_oid, aggOwner,
										ACL_EXECUTE);
			if (aclresult != ACLCHECK_OK)
				aclcheck_error(aclresult, OBJECT_FUNCTION,
							   get_func_name(finalfn_oid));
			InvokeFunctionExecuteHook(finalfn_oid);
		}
	}

	/*
	 * 如果所选的 finalfn 不是只读的，我们就无法将此聚合作为窗口函数运行。
	 * 这是一个面向用户的错误，因此我们在错误消息上比本函数的其他地方更用心。
	 */
	if (finalmodify != AGGMODIFY_READ_ONLY)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("aggregate function %s does not support use as a window function",
						format_procedure(wfunc->winfnoid))));

	/* 确定要传递给 finalfn 的参数个数 */
	if (finalextra)
		peraggstate->numFinalArgs = numArguments + 1;
	else
		peraggstate->numFinalArgs = 1;

	/* 如果是多态类型，则解析状态转移状态的实际类型 */
	aggtranstype = resolve_aggregate_transtype(wfunc->winfnoid,
											   aggtranstype,
											   inputTypes,
											   numArguments);

	/* 使用实际的参数和结果类型构建表达式树 */
	build_aggregate_transfn_expr(inputTypes,
								 numArguments,
								 0, /* 目前还没有有序集合窗口函数 */
								 false, /* 目前还没有可变参数窗口函数 */
								 aggtranstype,
								 wfunc->inputcollid,
								 transfn_oid,
								 invtransfn_oid,
								 &transfnexpr,
								 &invtransfnexpr);

	/* 为调用 transfn 和 finalfn 设置基础设施 */
	fmgr_info(transfn_oid, &peraggstate->transfn);
	fmgr_info_set_expr((Node *) transfnexpr, &peraggstate->transfn);

	if (OidIsValid(invtransfn_oid))
	{
		fmgr_info(invtransfn_oid, &peraggstate->invtransfn);
		fmgr_info_set_expr((Node *) invtransfnexpr, &peraggstate->invtransfn);
	}

	if (OidIsValid(finalfn_oid))
	{
		build_aggregate_finalfn_expr(inputTypes,
									 peraggstate->numFinalArgs,
									 aggtranstype,
									 wfunc->wintype,
									 wfunc->inputcollid,
									 finalfn_oid,
									 &finalfnexpr);
		fmgr_info(finalfn_oid, &peraggstate->finalfn);
		fmgr_info_set_expr((Node *) finalfnexpr, &peraggstate->finalfn);
	}

	/* 获取相关数据类型的信息 */
	get_typlenbyval(wfunc->wintype,
					&peraggstate->resulttypeLen,
					&peraggstate->resulttypeByVal);
	get_typlenbyval(aggtranstype,
					&peraggstate->transtypeLen,
					&peraggstate->transtypeByVal);

	/*
	 * initval 可能为空，因此不要尝试把它当作结构字段来访问。必须老老实实地
	 * 通过 SysCacheGetAttr 来获取。
	 */
	textInitVal = SysCacheGetAttr(AGGFNOID, aggTuple, initvalAttNo,
								  &peraggstate->initValueIsNull);

	if (peraggstate->initValueIsNull)
		peraggstate->initValue = (Datum) 0;
	else
		peraggstate->initValue = GetAggInitVal(textInitVal,
											   aggtranstype);

	/*
	 * 如果 transfn 是严格的且 initval 为 NULL，确保输入类型和状态转移类型相同
	 * （或至少二进制兼容），以便可以使用第一个输入值作为初始 transValue。
	 * 这应当在定义聚合时已经检查过，但以防 transfn 的严格性属性被修改，我们
	 * 必须再次检查。
	 */
	if (peraggstate->transfn.fn_strict && peraggstate->initValueIsNull)
	{
		if (numArguments < 1 ||
			!IsBinaryCoercible(inputTypes[0], aggtranstype))
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
					 errmsg("aggregate %u needs to have compatible input type and transition type",
							wfunc->winfnoid)));
	}

	/*
	 * 坚持要求正向和逆向状态转移函数具有相同的严格性设置。允许它们不同将
	 * 需要在 advance_windowaggregate 和 advance_windowaggregate_base 中处理
	 * 更多特殊情况，而没有任何明显好处。这应当在定义聚合时已经检查过，但以防
	 * 任一函数的严格性属性被修改，我们必须再次检查。
	 */
	if (OidIsValid(invtransfn_oid) &&
		peraggstate->transfn.fn_strict != peraggstate->invtransfn.fn_strict)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
				 errmsg("strictness of aggregate's forward and inverse transition functions must match")));

	/*
	 * 移动聚合使用自己独立的 aggcontext。
	 *
	 * 这是必需的，因为它们可能在不同的时间重启，否则我们可能永远无法重置
	 * 共享上下文。我们不能让聚合函数自己负责清理自己，因为严格的聚合函数在
	 * 我们移除其最后一个非 NULL 输入时必须重启，而聚合函数不会察觉这件事
	 * 正在发生。此外，仅在重启时对 transValue 执行 pfree() 也没有帮助，因为
	 * 我们会漏掉任何间接引用的数据。理论上，我们可以为移动聚合制定不同于传统
	 * 普通聚合的内存分配规则，但这看起来很糟糕，且容易导致内存泄漏。
	 */
	if (OidIsValid(invtransfn_oid))
		peraggstate->aggcontext =
			AllocSetContextCreate(CurrentMemoryContext,
								  "WindowAgg Per Aggregate",
								  ALLOCSET_DEFAULT_SIZES);
	else
		peraggstate->aggcontext = winstate->aggcontext;

	ReleaseSysCache(aggTuple);

	return peraggstate;
}

static Datum
GetAggInitVal(Datum textInitVal, Oid transtype)
{
	Oid			typinput,
				typioparam;
	char	   *strInitVal;
	Datum		initVal;

	getTypeInputInfo(transtype, &typinput, &typioparam);
	strInitVal = TextDatumGetCString(textInitVal);
	initVal = OidInputFunctionCall(typinput, strInitVal,
								   typioparam, -1);
	pfree(strInitVal);
	return initVal;
}

/*
 * are_peers
 * 比较两行，根据 ORDER BY 子句判断它们是否相等
 *
 * 注意：这不考虑窗口帧模式。
 */
static bool
are_peers(WindowAggState *winstate, TupleTableSlot *slot1,
		  TupleTableSlot *slot2)
{
	WindowAgg  *node = (WindowAgg *) winstate->ss.ps.plan;
	ExprContext *econtext = winstate->tmpcontext;

	/* 如果没有 ORDER BY，则所有行相互都是同等行 */
	if (node->ordNumCols == 0)
		return true;

	econtext->ecxt_outertuple = slot1;
	econtext->ecxt_innertuple = slot2;
	return ExecQualAndReset(winstate->ordEqfunction, econtext);
}

/*
 * window_gettupleslot
 * 	使用 winobj 的读取指针，将当前分区的第 pos 个元组获取到一个槽中
 *
 * 如果成功则返回 true，如果没有该行则返回 false
 */
static bool
window_gettupleslot(WindowObject winobj, int64 pos, TupleTableSlot *slot)
{
	WindowAggState *winstate = winobj->winstate;
	MemoryContext oldcontext;

	/* 经常被连续重复调用 */
	CHECK_FOR_INTERRUPTS();

	/* 此处不允许向 spool_tuples 传入 -1 */
	if (pos < 0)
		return false;

	/* 如有必要，将该元组缓冲进 spool */
	spool_tuples(winstate, pos);

	if (pos >= winstate->spooled_rows)
		return false;

	if (pos < winobj->markpos)
		elog(ERROR, "cannot fetch row before WindowObject's mark position");

	oldcontext = MemoryContextSwitchTo(winstate->ss.ps.ps_ExprContext->ecxt_per_query_memory);

	tuplestore_select_read_pointer(winstate->buffer, winobj->readptr);

	/*
	 * 向前推进或向后倒回，直到距目标元组只有一行之遥。
	 */
	if (winobj->seekpos < pos - 1)
	{
		if (!tuplestore_skiptuples(winstate->buffer,
								   pos - 1 - winobj->seekpos,
								   true))
			elog(ERROR, "unexpected end of tuplestore");
		winobj->seekpos = pos - 1;
	}
	else if (winobj->seekpos > pos + 1)
	{
		if (!tuplestore_skiptuples(winstate->buffer,
								   winobj->seekpos - (pos + 1),
								   false))
			elog(ERROR, "unexpected end of tuplestore");
		winobj->seekpos = pos + 1;
	}
	else if (winobj->seekpos == pos)
	{
		/*
		 * 目前没有用于重新获取当前位置元组的 API。我们必须先向前移动一个元组，
		 * 再向后移动一个元组。（我们不反过来做，是因为那样可能会尝试获取标记之前
		 * 的行，而这是不允许的。）XXX 这种情况值得优化。
		 */
		tuplestore_advance(winstate->buffer, true);
		winobj->seekpos++;
	}

	/*
	 * 现在我们应该停留在紧挨着目标元组之前或之后的那个元组上，因此只需视
	 * 情况向前或向后获取即可。
	 *
	 * 注意，我们要求 tuplestore_gettupleslot 制作所获取元组的物理副本。这确保
	 * 在操作 tuplestore 的整个过程中槽的内容保持有效，某些调用方正依赖这一点。
	 */
	if (winobj->seekpos > pos)
	{
		if (!tuplestore_gettupleslot(winstate->buffer, false, true, slot))
			elog(ERROR, "unexpected end of tuplestore");
		winobj->seekpos--;
	}
	else
	{
		if (!tuplestore_gettupleslot(winstate->buffer, true, true, slot))
			elog(ERROR, "unexpected end of tuplestore");
		winobj->seekpos++;
	}

	Assert(winobj->seekpos == pos);

	MemoryContextSwitchTo(oldcontext);

	return true;
}

/*
 * gettuple_eval_partition
 * 获取分区中的元组，并在其上求值窗口函数的参数表达式。
 */
static Datum
gettuple_eval_partition(WindowObject winobj, int argno,
						int64 abs_pos, bool *isnull, bool *isout)
{
	WindowAggState *winstate;
	ExprContext *econtext;
	TupleTableSlot *slot;

	winstate = winobj->winstate;
	slot = winstate->temp_slot_1;
	if (!window_gettupleslot(winobj, abs_pos, slot))
	{
		/* 超出分区范围 */
		if (isout)
			*isout = true;
		*isnull = true;
		return (Datum) 0;
	}

	if (isout)
		*isout = false;
	econtext = winstate->ss.ps.ps_ExprContext;
	econtext->ecxt_outertuple = slot;
	return ExecEvalExpr((ExprState *) list_nth
						(winobj->argstates, argno),
						econtext, isnull);
}

/*
 * ignorenulls_getfuncarginframe
 * 对于 IGNORE NULLS，获取帧中的下一个非空值，向前或向后移动，直到找到值
 * 或到达帧末尾。
 */
static Datum
ignorenulls_getfuncarginframe(WindowObject winobj, int argno,
							  int relpos, int seektype, bool set_mark,
							  bool *isnull, bool *isout)
{
	WindowAggState *winstate;
	ExprContext *econtext;
	TupleTableSlot *slot;
	Datum		datum;
	int64		abs_pos;
	int64		mark_pos;
	int			notnull_offset;
	int			notnull_relpos;
	int			forward;

	Assert(WindowObjectIsValid(winobj));
	winstate = winobj->winstate;
	econtext = winstate->ss.ps.ps_ExprContext;
	slot = winstate->temp_slot_1;
	datum = (Datum) 0;
	notnull_offset = 0;
	notnull_relpos = abs(relpos);

	switch (seektype)
	{
		case WINDOW_SEEK_CURRENT:
			elog(ERROR, "WINDOW_SEEK_CURRENT is not supported for WinGetFuncArgInFrame");
			abs_pos = mark_pos = 0; /* 让编译器保持安静 */
			break;
		case WINDOW_SEEK_HEAD:
			/* 拒绝 relpos < 0 很简单，并能简化下面的代码 */
			if (relpos < 0)
				goto out_of_frame;
			update_frameheadpos(winstate);
			abs_pos = winstate->frameheadpos;
			mark_pos = winstate->frameheadpos;
			forward = 1;
			break;
		case WINDOW_SEEK_TAIL:
			/* 拒绝 relpos > 0 很简单，并能简化下面的代码 */
			if (relpos > 0)
				goto out_of_frame;
			update_frametailpos(winstate);
			abs_pos = winstate->frametailpos - 1;
			mark_pos = 0;		/* 让编译器保持安静 */
			forward = -1;
			break;
		default:
			elog(ERROR, "unrecognized window seek type: %d", seektype);
			abs_pos = mark_pos = 0; /* 让编译器保持安静 */
			break;
	}

	/*
	 * 获取帧中的下一个非空值，向前或向后移动，直到找到值或到达帧末尾。
	 */
	do
	{
		int			inframe;
		int			v;

		/*
		 * 检查明显超出帧的情况。我们需要这样做，是因为我们不能在调用
		 * row_is_in_frame 之前调用 window_gettupleslot，而前者假定 abs_pos
		 * 永远不为负。
		 */
		if (abs_pos < 0)
			goto out_of_frame;

		/* 检查该行是否在帧内 */
		inframe = row_is_in_frame(winobj, abs_pos, slot, true);
		if (inframe == -1)
			goto out_of_frame;
		else if (inframe == 0)
			goto advance;

		if (isout)
			*isout = false;

		v = get_notnull_info(winobj, abs_pos, argno);
		if (v == NN_NULL)		/* 已知该行为 NULL */
			goto advance;

		else if (v == NN_UNKNOWN)	/* 需要检查是否为 NULL */
		{
			if (!window_gettupleslot(winobj, abs_pos, slot))
				goto out_of_frame;

			econtext->ecxt_outertuple = slot;
			datum = ExecEvalExpr(
								 (ExprState *) list_nth(winobj->argstates,
														argno), econtext,
								 isnull);
			if (!*isnull)
				notnull_offset++;

			/* 记录行状态 */
			put_notnull_info(winobj, abs_pos, argno, *isnull);
		}
		else					/* 已知该行为非 NULL */
		{
			notnull_offset++;
			if (notnull_offset > notnull_relpos)
			{
				/* 为了准备退出此循环，需要设置 datum */
				if (!window_gettupleslot(winobj, abs_pos, slot))
					goto out_of_frame;

				econtext->ecxt_outertuple = slot;
				datum = ExecEvalExpr(
									 (ExprState *) list_nth
									 (winobj->argstates, argno),
									 econtext, isnull);
			}
		}
advance:
		abs_pos += forward;
	} while (notnull_offset <= notnull_relpos);

	if (set_mark)
		WinSetMarkPosition(winobj, mark_pos);

	return datum;

out_of_frame:
	if (isout)
		*isout = true;
	*isnull = true;
	return (Datum) 0;
}


/*
 * init_notnull_info
 * 初始化非空映射。
 */
static void
init_notnull_info(WindowObject winobj, WindowStatePerFunc perfuncstate)
{
	int			numargs = perfuncstate->numArguments;

	if (winobj->ignore_nulls == PARSER_IGNORE_NULLS)
	{
		int			argno = 0;
		ListCell   *lc;

		winobj->notnull_info = palloc0_array(uint8 *, numargs);
		winobj->num_notnull_info = palloc0_array(int64, numargs);
		winobj->notnull_info_cacheable = palloc_array(bool, numargs);

		foreach(lc, perfuncstate->wfunc->args)
		{
			Node	   *arg = (Node *) lfirst(lc);

			winobj->notnull_info_cacheable[argno] =
				!contain_volatile_functions(arg) &&
				!contain_subplans(arg);

			argno++;
		}
	}
}

/*
 * grow_notnull_info
 * 如有必要，扩展 notnull_info。
 * pos：非空信息位置
 * argno：参数编号
 */
static void
grow_notnull_info(WindowObject winobj, int64 pos, int argno)
{
/* notnull 信息成员的初始数量 */
#define	INIT_NOT_NULL_INFO_NUM	128

	if (pos >= winobj->num_notnull_info[argno])
	{
		/* 我们可能会在短生命周期的内存上下文中被调用 */
		MemoryContext oldcontext = MemoryContextSwitchTo
			(winobj->winstate->ss.ps.ps_ExprContext->ecxt_per_query_memory);

		for (;;)
		{
			Size		oldsize = NN_POS_TO_BYTES
				(winobj->num_notnull_info[argno]);
			Size		newsize;

			if (oldsize == 0)	/* 尚未为此参数分配内存 */
			{
				newsize = NN_POS_TO_BYTES(INIT_NOT_NULL_INFO_NUM);
				winobj->notnull_info[argno] = palloc0(newsize);
			}
			else
			{
				newsize = oldsize * 2;
				winobj->notnull_info[argno] =
					repalloc0(winobj->notnull_info[argno], oldsize, newsize);
			}
			winobj->num_notnull_info[argno] = NN_BYTES_TO_POS(newsize);
			if (winobj->num_notnull_info[argno] > pos)
				break;
		}
		MemoryContextSwitchTo(oldcontext);
	}
}

/*
 * get_notnull_info
 * 检索映射
 * pos：映射位置
 * argno：参数编号
 */
static uint8
get_notnull_info(WindowObject winobj, int64 pos, int argno)
{
	uint8	   *mbp;
	uint8		mb;
	int64		bpos;

	if (!winobj->notnull_info_cacheable[argno])
		return NN_UNKNOWN;

	grow_notnull_info(winobj, pos, argno);
	bpos = NN_POS_TO_BYTES(pos);
	mbp = winobj->notnull_info[argno];
	mb = mbp[bpos];
	return (mb >> (NN_SHIFT(pos))) & NN_MASK;
}

/*
 * put_notnull_info
 * 更新映射
 * pos：映射位置
 * argno：参数编号
 * isnull：指示是否为 NULL
 */
static void
put_notnull_info(WindowObject winobj, int64 pos, int argno, bool isnull)
{
	uint8	   *mbp;
	uint8		mb;
	int64		bpos;
	uint8		val = isnull ? NN_NULL : NN_NOTNULL;
	int			shift;

	if (!winobj->notnull_info_cacheable[argno])
		return;

	grow_notnull_info(winobj, pos, argno);
	bpos = NN_POS_TO_BYTES(pos);
	mbp = winobj->notnull_info[argno];
	mb = mbp[bpos];
	shift = NN_SHIFT(pos);
	mb &= ~(NN_MASK << shift);	/* 清除映射 */
	mb |= (val << shift);		/* 更新映射 */
	mbp[bpos] = mb;
}

/***********************************************************************
 * 暴露给窗口函数的 API
 ***********************************************************************/


/*
 * WinCheckAndInitializeNullTreatment
 * 		检查空值处理子句并设置 ignore_nulls
 *
 * 窗口函数应当调用此函数，以检查是否在它们不允许的情况下被传入了空值处理
 * 子句，或者用于设置 ignore_nulls。
 */
void
WinCheckAndInitializeNullTreatment(WindowObject winobj,
								   bool allowNullTreatment,
								   FunctionCallInfo fcinfo)
{
	Assert(WindowObjectIsValid(winobj));
	if (winobj->ignore_nulls != NO_NULLTREATMENT && !allowNullTreatment)
	{
		const char *funcname = get_func_name(fcinfo->flinfo->fn_oid);

		if (!funcname)
			elog(ERROR, "could not get function name");
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("function %s does not allow RESPECT/IGNORE NULLS",
						funcname)));
	}
	else if (winobj->ignore_nulls == PARSER_IGNORE_NULLS)
		winobj->ignore_nulls = IGNORE_NULLS;
}

/*
 * WinGetPartitionLocalMemory
 * 		获取存活到分区处理结束为止的工作内存
 *
 * 在给定分区内首次调用时，这会分配并清零请求大小的空间。后续调用只是返回
 * 同一块内存。
 *
 * 以此方式获取的内存通常用于保存应当在每个新分区自动重置的状态。如果窗口
 * 函数想要在整个查询期间保留状态，可以按常规方式使用 fcinfo->fn_extra。
 */
void *
WinGetPartitionLocalMemory(WindowObject winobj, Size sz)
{
	Assert(WindowObjectIsValid(winobj));
	if (winobj->localmem == NULL)
		winobj->localmem =
			MemoryContextAllocZero(winobj->winstate->partcontext, sz);
	return winobj->localmem;
}

/*
 * WinGetCurrentPosition
 * 		返回当前行在当前分区内的位置（从 0 开始计数）。
 */
int64
WinGetCurrentPosition(WindowObject winobj)
{
	Assert(WindowObjectIsValid(winobj));
	return winobj->winstate->currentpos;
}

/*
 * WinGetPartitionRowCount
 * 		返回当前分区中包含的总行数。
 *
 * 注意：这是一个相对昂贵的操作，因为它会强制立即将整个分区"缓冲"（spool）
 * 进 tuplestore。不过，一旦执行过一次，同一分区内的后续调用就会很廉价。
 */
int64
WinGetPartitionRowCount(WindowObject winobj)
{
	Assert(WindowObjectIsValid(winobj));
	spool_tuples(winobj->winstate, -1);
	return winobj->winstate->spooled_rows;
}

/*
 * WinSetMarkPosition
 * 		设置窗口对象的"标记"位置，这是它在当前分区内后续所有操作中允许获取的
 * 		最旧行号（从 0 开始计数）。
 *
 * 窗口函数并非必须调用此函数，但鼓励在可能时将标记向前移动，以控制
 * tuplestore 的大小并避免必须将行溢出到磁盘。
 */
void
WinSetMarkPosition(WindowObject winobj, int64 markpos)
{
	WindowAggState *winstate;

	Assert(WindowObjectIsValid(winobj));
	winstate = winobj->winstate;

	if (markpos < winobj->markpos)
		elog(ERROR, "cannot move WindowObject's mark position backward");
	tuplestore_select_read_pointer(winstate->buffer, winobj->markptr);
	if (markpos > winobj->markpos)
	{
		tuplestore_skiptuples(winstate->buffer,
							  markpos - winobj->markpos,
							  true);
		winobj->markpos = markpos;
	}
	tuplestore_select_read_pointer(winstate->buffer, winobj->readptr);
	if (markpos > winobj->seekpos)
	{
		tuplestore_skiptuples(winstate->buffer,
							  markpos - winobj->seekpos,
							  true);
		winobj->seekpos = markpos;
	}
}

/*
 * WinRowsArePeers
 * 		比较两行（由分区内的绝对位置指定），根据 ORDER BY 子句判断它们是否
 * 		相等。
 *
 * 注意：这不考虑窗口帧模式。
 */
bool
WinRowsArePeers(WindowObject winobj, int64 pos1, int64 pos2)
{
	WindowAggState *winstate;
	WindowAgg  *node;
	TupleTableSlot *slot1;
	TupleTableSlot *slot2;
	bool		res;

	Assert(WindowObjectIsValid(winobj));
	winstate = winobj->winstate;
	node = (WindowAgg *) winstate->ss.ps.plan;

	/* 如果没有 ORDER BY，则所有行都是同等行；无需费心获取它们 */
	if (node->ordNumCols == 0)
		return true;

	/*
	 * 注意：这里可以使用 temp_slot_2，因为我们没有调用任何与帧相关的函数
	 * （那些函数往往会覆盖 temp_slot_2）。
	 */
	slot1 = winstate->temp_slot_1;
	slot2 = winstate->temp_slot_2;

	if (!window_gettupleslot(winobj, pos1, slot1))
		elog(ERROR, "specified position is out of window: " INT64_FORMAT,
			 pos1);
	if (!window_gettupleslot(winobj, pos2, slot2))
		elog(ERROR, "specified position is out of window: " INT64_FORMAT,
			 pos2);

	res = are_peers(winstate, slot1, slot2);

	ExecClearTuple(slot1);
	ExecClearTuple(slot2);

	return res;
}

/*
 * WinGetFuncArgInPartition
 * 		在分区的指定行上求值窗口函数的参数表达式。该行以 lseek(2) 风格标识，
 * 		即相对于当前行、第一行或最后一行。
 *
 * argno：要求值的参数编号（从 0 开始计数）
 * relpos：相对于定位位置的有符号行偏移量
 * seektype：WINDOW_SEEK_CURRENT、WINDOW_SEEK_HEAD 或 WINDOW_SEEK_TAIL
 * set_mark：如果找到该行且 set_mark 为 true，则副作用是将标记移动到该行。
 * isnull：输出参数，接收结果的 isnull 状态
 * isout：输出参数，设为指示目标行位置是否超出分区（如果调用方不关心，可以
 * 		传入 NULL）
 *
 * 指定不存在的行不是错误，它只会产生空值结果（如果 isout 不为 NULL，还会
 * 将 *isout 设为 true）。
 */
Datum
WinGetFuncArgInPartition(WindowObject winobj, int argno,
						 int relpos, int seektype, bool set_mark,
						 bool *isnull, bool *isout)
{
	WindowAggState *winstate;
	int64		abs_pos;
	int64		mark_pos;
	Datum		datum;
	bool		null_treatment;
	int			notnull_offset;
	int			notnull_relpos;
	int			forward;
	bool		myisout;
	bool		got_datum;

	Assert(WindowObjectIsValid(winobj));
	winstate = winobj->winstate;

	null_treatment = (winobj->ignore_nulls == IGNORE_NULLS && relpos != 0);

	switch (seektype)
	{
		case WINDOW_SEEK_CURRENT:
			if (null_treatment)
				abs_pos = winstate->currentpos;
			else
				abs_pos = winstate->currentpos + relpos;
			break;
		case WINDOW_SEEK_HEAD:
			if (null_treatment)
				abs_pos = 0;
			else
				abs_pos = relpos;
			break;
		case WINDOW_SEEK_TAIL:
			spool_tuples(winstate, -1);
			abs_pos = winstate->spooled_rows - 1 + relpos;
			break;
		default:
			elog(ERROR, "unrecognized window seek type: %d", seektype);
			abs_pos = 0;		/* 让编译器保持安静 */
			break;
	}

	/* 如果未指定 IGNORE NULLS，则是简单情况 */
	if (!null_treatment)
	{
		/* 获取元组并在分区内求值 */
		datum = gettuple_eval_partition(winobj, argno,
										abs_pos, isnull, &myisout);
		if (!myisout && set_mark)
			WinSetMarkPosition(winobj, abs_pos);
		if (isout)
			*isout = myisout;
		return datum;
	}

	/* 为循环做准备 */
	notnull_offset = 0;
	notnull_relpos = abs(relpos);
	forward = relpos > 0 ? 1 : -1;
	myisout = false;
	got_datum = false;
	datum = 0;

	/*
	 * 对于 IGNORE NULLS + WINDOW_SEEK_CURRENT + relpos > 0 的情况，为了找出
	 * 目标行，我们可能会获取到超过当前行 + relpos 位置的数据。如果我们在
	 * abs_pos 处设置标记，下一次调用 WinGetFuncArgInPartition 或
	 * WinGetFuncArgInFrame（在窗口函数有多个参数的情况下）可能会失败并报错
	 * "cannot fetch row before WindowObject's mark position"。因此将标记位置
	 * 保持在 currentpos。
	 */
	if (seektype == WINDOW_SEEK_CURRENT && relpos > 0)
		mark_pos = winstate->currentpos;
	else
	{
		/*
		 * 对于其他情况，我们不知道调用方下一次会获取哪个位置的行。另外，对于
		 * relpos < 0 的情况（向后移动），我们也不能设置标记。对于这些情况，我们
		 * 总是将标记设在 0。
		 */
		mark_pos = 0;
	}

	/*
	 * 获取分区中的下一个非空值，向前或向后移动，直到找到值或到达分区末尾。
	 * 我们缓存空值状态，因为可能会多次重复这一过程。
	 */
	do
	{
		int			nn_info;	/* 非 NULL 状态 */

		abs_pos += forward;
		if (abs_pos < 0)		/* 明显超出分区范围 */
			break;

		/* 检查已缓存的非空信息 */
		nn_info = get_notnull_info(winobj, abs_pos, argno);
		if (nn_info == NN_NOTNULL)	/* 已知该行为非 NULL */
			notnull_offset++;
		else if (nn_info == NN_NULL)	/* 已知该行为 NULL */
			continue;			/* 继续向前或向后移动 */
		else					/* 需要检查是否为 NULL */
		{
			/*
			 * 尚不存在非空信息。获取元组并在分区内求值函数参数。保留返回值以防此行
			 * 就是目标行；重新求值易变参数可能会产生不同的空值状态。
			 */
			datum = gettuple_eval_partition(winobj, argno,
											abs_pos, isnull, &myisout);
			if (myisout)		/* 超出分区范围？ */
				break;
			if (!*isnull)
			{
				notnull_offset++;
				if (notnull_offset >= notnull_relpos)
					got_datum = true;
			}
			/* 记录行状态 */
			put_notnull_info(winobj, abs_pos, argno, *isnull);
		}
	} while (notnull_offset < notnull_relpos);

	/* 获取元组并在分区内求值函数参数 */
	if (!got_datum)
		datum = gettuple_eval_partition(winobj, argno,
										abs_pos, isnull, &myisout);
	if (!myisout && set_mark)
		WinSetMarkPosition(winobj, mark_pos);
	if (isout)
		*isout = myisout;

	return datum;
}

/*
 * WinGetFuncArgInFrame
 * 		在窗口帧的指定行上求值窗口函数的参数表达式。该行以 lseek(2) 风格
 * 		标识，即相对于帧的第一行或最后一行。（这里我们不支持
 * 		WINDOW_SEEK_CURRENT，因为如果当前行不属于该帧，它的含义并不清晰。）
 *
 * argno：要求值的参数编号（从 0 开始计数）
 * relpos：相对于定位位置的有符号行偏移量
 * seektype：WINDOW_SEEK_HEAD 或 WINDOW_SEEK_TAIL
 * set_mark：如果找到该行/在帧内且 set_mark 为 true，则副作用是将标记移动
 * 		到该行。
 * isnull：输出参数，接收结果的 isnull 状态
 * isout：输出参数，设为指示目标行位置是否超出帧（如果调用方不关心，可以
 * 		传入 NULL）
 *
 * 指定不存在或不在帧内的行不是错误，它只会产生空值结果（如果 isout 不为
 * NULL，还会将 *isout 设为 true）。
 *
 * 注意，某些排除子句选项会导致帧内行在分区中不连续的情况。但在度量
 * relpos 时，我们只统计帧内行。
 *
 * set_mark 标志被解释为：调用方在连续调用中会指定恒定（或者可能单调递增）
 * 的 relpos，这样*如果没有排除子句*，就不会需要获取先前已获取行之前的
 * 行。但我们不指望调用方知道如何处理排除子句。因此，如果存在排除子句，
 * 在给定上述关于 relpos 的假定下，我们负责将标记请求调整为安全的值。
 */
Datum
WinGetFuncArgInFrame(WindowObject winobj, int argno,
					 int relpos, int seektype, bool set_mark,
					 bool *isnull, bool *isout)
{
	WindowAggState *winstate;
	ExprContext *econtext;
	TupleTableSlot *slot;
	int64		abs_pos;
	int64		mark_pos;

	Assert(WindowObjectIsValid(winobj));
	winstate = winobj->winstate;
	econtext = winstate->ss.ps.ps_ExprContext;
	slot = winstate->temp_slot_1;

	if (winobj->ignore_nulls == IGNORE_NULLS)
		return ignorenulls_getfuncarginframe(winobj, argno, relpos, seektype,
											 set_mark, isnull, isout);

	switch (seektype)
	{
		case WINDOW_SEEK_CURRENT:
			elog(ERROR, "WINDOW_SEEK_CURRENT is not supported for WinGetFuncArgInFrame");
			abs_pos = mark_pos = 0; /* 让编译器保持安静 */
			break;
		case WINDOW_SEEK_HEAD:
			/* 拒绝 relpos < 0 很简单，并能简化下面的代码 */
			if (relpos < 0)
				goto out_of_frame;
			update_frameheadpos(winstate);
			abs_pos = winstate->frameheadpos + relpos;
			mark_pos = abs_pos;

			/*
			 * 如果启用了排除选项则将其考虑在内，但只推进 abs_pos 而不推进 mark_pos。
			 * 这防止当前行的同等行组发生变化时导致尝试获取先前某个标记位置之前的行。
			 *
			 * 注意，在某些边界情况（例如当前行在帧外）下，这些计算理论上过于简单，
			 * 但这没关系，因为我们最终会判定该行在帧外。我们不试图避免获取帧末尾之后
			 * 的行；这种情况在某些场景下无论如何都会发生。
			 */
			switch (winstate->frameOptions & FRAMEOPTION_EXCLUSION)
			{
				case 0:
					/* 无需调整 */
					break;
				case FRAMEOPTION_EXCLUDE_CURRENT_ROW:
					if (abs_pos >= winstate->currentpos &&
						winstate->currentpos >= winstate->frameheadpos)
						abs_pos++;
					break;
				case FRAMEOPTION_EXCLUDE_GROUP:
					update_grouptailpos(winstate);
					if (abs_pos >= winstate->groupheadpos &&
						winstate->grouptailpos > winstate->frameheadpos)
					{
						int64		overlapstart = Max(winstate->groupheadpos,
													   winstate->frameheadpos);

						abs_pos += winstate->grouptailpos - overlapstart;
					}
					break;
				case FRAMEOPTION_EXCLUDE_TIES:
					update_grouptailpos(winstate);
					if (abs_pos >= winstate->groupheadpos &&
						winstate->grouptailpos > winstate->frameheadpos)
					{
						int64		overlapstart = Max(winstate->groupheadpos,
													   winstate->frameheadpos);

						if (abs_pos == overlapstart)
							abs_pos = winstate->currentpos;
						else
							abs_pos += winstate->grouptailpos - overlapstart - 1;
					}
					break;
				default:
					elog(ERROR, "unrecognized frame option state: 0x%x",
						 winstate->frameOptions);
					break;
			}
			break;
		case WINDOW_SEEK_TAIL:
			/* 拒绝 relpos > 0 很简单，并能简化下面的代码 */
			if (relpos > 0)
				goto out_of_frame;
			update_frametailpos(winstate);
			abs_pos = winstate->frametailpos - 1 + relpos;

			/*
			 * 如果启用了排除选项则将其考虑在内。如果没有排除选项，我们可以安全地将
			 * 标记设在所访问的行处。但如果存在排除选项，我们只能标记帧起始位置，因为
			 * 我们无法确定将来该排除选项会导致我们在帧内向后回溯多远。此外，这里我们
			 * 还必须实际对照 frameheadpos 进行检查，因为如果标记可能已经在帧起始位置，
			 * 尝试获取帧起始位置之前的行是不安全的。
			 */
			switch (winstate->frameOptions & FRAMEOPTION_EXCLUSION)
			{
				case 0:
					/* 无需调整 */
					mark_pos = abs_pos;
					break;
				case FRAMEOPTION_EXCLUDE_CURRENT_ROW:
					if (abs_pos <= winstate->currentpos &&
						winstate->currentpos < winstate->frametailpos)
						abs_pos--;
					update_frameheadpos(winstate);
					if (abs_pos < winstate->frameheadpos)
						goto out_of_frame;
					mark_pos = winstate->frameheadpos;
					break;
				case FRAMEOPTION_EXCLUDE_GROUP:
					update_grouptailpos(winstate);
					if (abs_pos < winstate->grouptailpos &&
						winstate->groupheadpos < winstate->frametailpos)
					{
						int64		overlapend = Min(winstate->grouptailpos,
													 winstate->frametailpos);

						abs_pos -= overlapend - winstate->groupheadpos;
					}
					update_frameheadpos(winstate);
					if (abs_pos < winstate->frameheadpos)
						goto out_of_frame;
					mark_pos = winstate->frameheadpos;
					break;
				case FRAMEOPTION_EXCLUDE_TIES:
					update_grouptailpos(winstate);
					if (abs_pos < winstate->grouptailpos &&
						winstate->groupheadpos < winstate->frametailpos)
					{
						int64		overlapend = Min(winstate->grouptailpos,
													 winstate->frametailpos);

						if (abs_pos == overlapend - 1)
							abs_pos = winstate->currentpos;
						else
							abs_pos -= overlapend - 1 - winstate->groupheadpos;
					}
					update_frameheadpos(winstate);
					if (abs_pos < winstate->frameheadpos)
						goto out_of_frame;
					mark_pos = winstate->frameheadpos;
					break;
				default:
					elog(ERROR, "unrecognized frame option state: 0x%x",
						 winstate->frameOptions);
					mark_pos = 0;	/* 让编译器保持安静 */
					break;
			}
			break;
		default:
			elog(ERROR, "unrecognized window seek type: %d", seektype);
			abs_pos = mark_pos = 0; /* 让编译器保持安静 */
			break;
	}

	if (!window_gettupleslot(winobj, abs_pos, slot))
		goto out_of_frame;

	/* 上面的代码并未检测所有帧外情况，因此进行检查 */
	if (row_is_in_frame(winobj, abs_pos, slot, false) <= 0)
		goto out_of_frame;

	if (isout)
		*isout = false;
	if (set_mark)
		WinSetMarkPosition(winobj, mark_pos);
	econtext->ecxt_outertuple = slot;
	return ExecEvalExpr((ExprState *) list_nth(winobj->argstates, argno),
						econtext, isnull);

out_of_frame:
	if (isout)
		*isout = true;
	*isnull = true;
	return (Datum) 0;
}

/*
 * WinGetFuncArgCurrent
 * 		在当前行上求值窗口函数的参数表达式。
 *
 * argno：要求值的参数编号（从 0 开始计数）
 * isnull：输出参数，接收结果的 isnull 状态
 *
 * 注意：这与针对当前行的 WinGetFuncArgInPartition 或 WinGetFuncArgInFrame
 * 并不完全等价，因为即使 WindowObject 的标记已被设置在当前行之后，它仍会
 * 成功。这通常应当用于窗口函数的"普通"参数，例如 lead() 或 lag() 的偏移
 * 量参数。
 */
Datum
WinGetFuncArgCurrent(WindowObject winobj, int argno, bool *isnull)
{
	WindowAggState *winstate;
	ExprContext *econtext;

	Assert(WindowObjectIsValid(winobj));
	winstate = winobj->winstate;

	econtext = winstate->ss.ps.ps_ExprContext;

	econtext->ecxt_outertuple = winstate->ss.ss_ScanTupleSlot;
	return ExecEvalExpr((ExprState *) list_nth(winobj->argstates, argno),
						econtext, isnull);
}
