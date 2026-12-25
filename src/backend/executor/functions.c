/*-------------------------------------------------------------------------
 *
 * functions.c
 * 	  SQL 语言函数的执行
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/functions.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/htup_details.h"
#include "access/xact.h"
#include "catalog/pg_proc.h"
#include "catalog/pg_type.h"
#include "executor/functions.h"
#include "funcapi.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/nodeFuncs.h"
#include "parser/parse_coerce.h"
#include "parser/parse_collate.h"
#include "parser/parse_func.h"
#include "rewrite/rewriteHandler.h"
#include "storage/proc.h"
#include "tcop/utility.h"
#include "utils/builtins.h"
#include "utils/datum.h"
#include "utils/funccache.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"
#include "utils/plancache.h"
#include "utils/snapmgr.h"
#include "utils/syscache.h"
#include "utils/tuplestore.h"


/*
 * 用于在 SQL 函数中收集查询输出的专用 DestReceiver
 */
typedef struct
{
	DestReceiver pub;			/* 公开已知的函数指针 */
	Tuplestorestate *tstore;	/* 存放结果元组的位置，或 NULL */
	JunkFilter *filter;			/* 用于转换元组类型的过滤器 */
} DR_sqlfunction;

/*
 * 我们为函数中的每个查询维护一条 execution_state 记录。每条记录引用其查询
 * 对应的计划树。如果查询当前处于 F_EXEC_RUN 状态，则还会有一个 QueryDesc。
 *
 * "next" 字段将从同一原始语法解析树生成的所有 execution_state 记录串联
 * 起来。（仅在对原始语法解析树进行规则展开时才会出现多于一条记录。）目前
 * 这个链表结构基本上只是历史遗留，因为为了便于内存管理，我们将这些记录
 * 分配在数组中。以后我们会将其移除。
 */
typedef enum
{
	F_EXEC_START, F_EXEC_RUN, F_EXEC_DONE,
} ExecStatus;

typedef struct execution_state
{
	struct execution_state *next;
	ExecStatus	status;
	bool		setsResult;		/* 如果此查询产生函数结果，则为 true */
	bool		lazyEval;		/* 如果应一次获取一行，则为 true */
	PlannedStmt *stmt;			/* 此查询的计划 */
	QueryDesc  *qd;				/* 除非 status == RUN，否则为 NULL */
} execution_state;


/*
 * 与 SQL 语言函数关联的数据保存在两个主要数据结构中：
 *
 * 1. SQLFunctionHashEntry 是一个长生命周期（可能是会话级生命周期）的
 * 结构体，保存我们从该函数的 pg_proc 行中所需的全部信息。此外，它还持有
 * 指向管理函数内查询计划创建的 CachedPlanSource 的指针。一个
 * SQLFunctionHashEntry 可能在函数的多次并发执行之间共享，因此不得包含
 * 任何特定于某次执行的状态；但其 use_count 必须反映指向它的
 * SQLFunctionCache 结构体数量。如果函数的 pg_proc 行被更新，我们将丢弃
 * 并重新生成 SQLFunctionHashEntry 及其附属数据。（另请注意，如果函数是
 * 多态的或用作触发器，则每次用法都会有单独的 SQLFunctionHashEntry，以便
 * 我们只需考虑一组相关的数据类型。）该结构体本身位于由 funccache.c 管理
 * 的内存中，其附属数据保存在以下两个上下文之一中：
 * 	* pcontext（"parse context"）保存我们从 pg_proc 行读取的原始语法
 * 	  解析树或 Query 树。它们将在需要时被转换为 CachedPlanSource。
 * 	  一旦最后一个完成转换，即可释放 pcontext。
 * 	* hcontext（"hash context"）保存属于 SQLFunctionHashEntry 的其他
 * 	  所有内容。
 *
 * 2. SQLFunctionCache 是单个 FmgrInfo 结构体的附属数据。它由 FmgrInfo
 * 结构体的 fn_extra 字段指向，并且始终分配在 FmgrInfo 的 fn_mcxt 中。它
 * 持有对当前查询的 CachedPlan 的引用，以及其他特定于执行的数据。少数
 * 附属项（例如 ParamListInfo 对象）也直接保存在 fn_mcxt（此处也称为
 * fcontext）中。但大多数附属数据位于 jfcontext 或 subcontext 中。
 */

typedef struct SQLFunctionHashEntry
{
	CachedFunction cfunc;		/* 由 funccache.c 管理的字段 */

	char	   *fname;			/* 函数名（用于错误消息） */
	char	   *src;			/* 函数体文本（用于错误消息） */

	SQLFunctionParseInfoPtr pinfo;	/* 用于解析器回调钩子的数据 */
	int16	   *argtyplen;		/* 输入参数类型的长度 */

	Oid			rettype;		/* 实际返回类型 */
	int16		typlen;			/* 返回类型的长度 */
	bool		typbyval;		/* 如果返回类型按值传递，则为 true */
	bool		returnsSet;		/* 如果返回多行，则为 true */
	bool		returnsTuple;	/* 如果返回整行元组结果，则为 true */
	bool		readonly_func;	/* 若以 "read only" 模式运行，则为 true */
	char		prokind;		/* pg_proc 行中的 prokind */

	TupleDesc	rettupdesc;		/* 结果元组描述符 */

	List	   *source_list;	/* 从 pg_proc 读取的 RawStmt 或 Query */
	int			num_queries;	/* source_list 的原始长度 */
	bool		raw_source;		/* 如果 source_list 包含 RawStmt，则为 true */

	List	   *plansource_list;	/* 函数查询对应的 CachedPlanSource */

	MemoryContext pcontext;		/* 保存 source_list 的内存上下文 */
	MemoryContext hcontext;		/* 保存其他所有内容的内存上下文 */
} SQLFunctionHashEntry;

typedef struct SQLFunctionCache
{
	SQLFunctionHashEntry *func; /* 关联的 SQLFunctionHashEntry */

	bool		active;			/* 我们是否正在执行此缓存条目？ */
	bool		lazyEvalOK;		/* 如果 lazyEval 是安全的，则为 true */
	bool		shutdown_reg;	/* 如果已注册关闭回调，则为 true */
	bool		lazyEval;		/* 如果对结果查询使用 lazyEval，则为 true */
	bool		randomAccess;	/* 如果 tstore 需要随机访问，则为 true */
	bool		ownSubcontext;	/* subcontext 是否真的是一个独立上下文？ */

	ParamListInfo paramLI;		/* 表示当前参数的 Param 列表 */

	Tuplestorestate *tstore;	/* 为 SRF 累积结果的位置 */
	MemoryContext tscontext;	/* tstore 应所在的内存上下文 */

	JunkFilter *junkFilter;		/* 如果函数返回 VOID，则为 NULL */
	int			jf_generation;	/* 跟踪 junkFilter 是否为最新状态 */

	/*
	 * 在执行函数内的某个特定查询期间，cplan 是我们为该查询获取的
	 * CachedPlan，而 eslist 是 CachedPlan 中各独立计划的 execution_state
	 * 记录链表。如果进入 fmgr_sql 时 eslist 不为 NULL，则说明我们正在恢复
	 * 一个 lazyEval 模式集合返回函数的执行。
	 *
	 * next_query_index 是要从中获取 CachedPlan 的下一个 CachedPlanSource 的
	 * 0 基索引。
	 */
	CachedPlan *cplan;			/* 当前查询的计划（如有） */
	ResourceOwner cowner;		/* CachedPlan 注册在此所有者下 */
	int			next_query_index;	/* 下一个要运行的 CachedPlanSource 的索引 */

	execution_state *eslist;	/* execution_state 记录链表 */
	execution_state *esarray;	/* eslist 的存储空间 */
	int			esarray_len;	/* esarray[] 的已分配长度 */

	/* 如果为正值，则这是我们正在处理的查询的 1 基索引 */
	int			error_query_index;

	MemoryContext fcontext;		/* 保存此结构体及其全部附属数据的内存上下文 */
	MemoryContext jfcontext;	/* 保存 junkFilter、结果槽及相关数据的附属内存上下文 */
	MemoryContext subcontext;	/* 用于子执行器的附属内存上下文 */

	/* 用于释放我们对 SQLFunctionHashEntry 引用计数的回调 */
	MemoryContextCallback mcb;
} SQLFunctionCache;

typedef SQLFunctionCache *SQLFunctionCachePtr;


/* 非导出函数原型 */
static Node *sql_fn_param_ref(ParseState *pstate, ParamRef *pref);
static Node *sql_fn_post_column_ref(ParseState *pstate,
									ColumnRef *cref, Node *var);
static Node *sql_fn_make_param(SQLFunctionParseInfoPtr pinfo,
							   int paramno, int location);
static Node *sql_fn_resolve_param_name(SQLFunctionParseInfoPtr pinfo,
									   const char *paramname, int location);
static SQLFunctionCache *init_sql_fcache(FunctionCallInfo fcinfo,
										 bool lazyEvalOK);
static bool init_execution_state(SQLFunctionCachePtr fcache);
static void prepare_next_query(SQLFunctionHashEntry *func);
static void sql_compile_callback(FunctionCallInfo fcinfo,
								 HeapTuple procedureTuple,
								 const CachedFunctionHashKey *hashkey,
								 CachedFunction *cfunc,
								 bool forValidator);
static void sql_delete_callback(CachedFunction *cfunc);
static void sql_postrewrite_callback(List *querytree_list, void *arg);
static void postquel_start(execution_state *es, SQLFunctionCachePtr fcache);
static bool postquel_getnext(execution_state *es, SQLFunctionCachePtr fcache);
static void postquel_end(execution_state *es, SQLFunctionCachePtr fcache);
static void postquel_sub_params(SQLFunctionCachePtr fcache,
								FunctionCallInfo fcinfo);
static Datum postquel_get_single_result(TupleTableSlot *slot,
										FunctionCallInfo fcinfo,
										SQLFunctionCachePtr fcache);
static void sql_compile_error_callback(void *arg);
static void sql_exec_error_callback(void *arg);
static void ShutdownSQLFunction(Datum arg);
static void RemoveSQLFunctionCache(void *arg);
static void check_sql_fn_statement(List *queryTreeList);
static bool check_sql_stmt_retval(List *queryTreeList,
								  Oid rettype, TupleDesc rettupdesc,
								  char prokind, bool insertDroppedCols);
static bool coerce_fn_result_column(TargetEntry *src_tle,
									Oid res_type, int32 res_typmod,
									bool tlist_is_modifiable,
									List **upper_tlist,
									bool *upper_tlist_nontrivial);
static List *get_sql_fn_result_tlist(List *queryTreeList);
static void sqlfunction_startup(DestReceiver *self, int operation, TupleDesc typeinfo);
static bool sqlfunction_receive(TupleTableSlot *slot, DestReceiver *self);
static void sqlfunction_shutdown(DestReceiver *self);
static void sqlfunction_destroy(DestReceiver *self);


/*
 * 准备用于解析 SQL 函数体的 SQLFunctionParseInfo 结构体
 *
 * 这包括解析多态参数的实际类型。
 *
 * call_expr 可以传入 NULL，但若存在任何多态参数，我们将失败。
 */
SQLFunctionParseInfoPtr
prepare_sql_fn_parse_info(HeapTuple procedureTuple,
						  Node *call_expr,
						  Oid inputCollation)
{
	SQLFunctionParseInfoPtr pinfo;
	Form_pg_proc procedureStruct = (Form_pg_proc) GETSTRUCT(procedureTuple);
	int			nargs;

	pinfo = (SQLFunctionParseInfoPtr) palloc0_object(SQLFunctionParseInfo);

	/* （仅）函数名可用于限定参数名 */
	pinfo->fname = pstrdup(NameStr(procedureStruct->proname));

	/* 保存函数的输入排序规则 */
	pinfo->collation = inputCollation;

	/*
	 * 从 pg_proc 条目复制输入参数类型，然后解析所有多态类型。
	 */
	pinfo->nargs = nargs = procedureStruct->pronargs;
	if (nargs > 0)
	{
		Oid		   *argOidVect;
		int			argnum;

		argOidVect = (Oid *) palloc(nargs * sizeof(Oid));
		memcpy(argOidVect,
			   procedureStruct->proargtypes.values,
			   nargs * sizeof(Oid));

		for (argnum = 0; argnum < nargs; argnum++)
		{
			Oid			argtype = argOidVect[argnum];

			if (IsPolymorphicType(argtype))
			{
				argtype = get_call_expr_argtype(call_expr, argnum);
				if (argtype == InvalidOid)
					ereport(ERROR,
							(errcode(ERRCODE_DATATYPE_MISMATCH),
							 errmsg("could not determine actual type of argument declared %s",
									format_type_be(argOidVect[argnum]))));
				argOidVect[argnum] = argtype;
			}
		}

		pinfo->argtypes = argOidVect;
	}

	/*
	 * 如果存在，也收集参数名
	 */
	if (nargs > 0)
	{
		Datum		proargnames;
		Datum		proargmodes;
		int			n_arg_names;
		bool		isNull;

		proargnames = SysCacheGetAttr(PROCNAMEARGSNSP, procedureTuple,
									  Anum_pg_proc_proargnames,
									  &isNull);
		if (isNull)
			proargnames = PointerGetDatum(NULL);	/* 仅为保险起见 */

		proargmodes = SysCacheGetAttr(PROCNAMEARGSNSP, procedureTuple,
									  Anum_pg_proc_proargmodes,
									  &isNull);
		if (isNull)
			proargmodes = PointerGetDatum(NULL);	/* 仅为保险起见 */

		n_arg_names = get_func_input_arg_names(proargnames, proargmodes,
											   &pinfo->argnames);

		/* 谨慎起见：如果数组条目过少则忽略结果 */
		if (n_arg_names < nargs)
			pinfo->argnames = NULL;
	}
	else
		pinfo->argnames = NULL;

	return pinfo;
}

/*
 * 用于解析 SQL 函数体的解析器设置钩子。
 */
void
sql_fn_parser_setup(struct ParseState *pstate, SQLFunctionParseInfoPtr pinfo)
{
	pstate->p_pre_columnref_hook = NULL;
	pstate->p_post_columnref_hook = sql_fn_post_column_ref;
	pstate->p_paramref_hook = sql_fn_param_ref;
	/* 无需使用 p_coerce_param_hook */
	pstate->p_ref_hook_state = pinfo;
}

/*
 * sql_fn_post_column_ref		针对 ColumnRef 的解析器回调
 */
static Node *
sql_fn_post_column_ref(ParseState *pstate, ColumnRef *cref, Node *var)
{
	SQLFunctionParseInfoPtr pinfo = (SQLFunctionParseInfoPtr) pstate->p_ref_hook_state;
	int			nnames;
	Node	   *field1;
	Node	   *subfield = NULL;
	const char *name1;
	const char *name2 = NULL;
	Node	   *param;

	/*
	 * 绝不覆盖表列引用。这相当于将参数名视为位于各条 SQL 命令外部的作用域
	 * 中，这正是我们想要的。
	 */
	if (var != NULL)
		return NULL;

	/*----------
	 * 允许的语法为：
	 *
	 * A		A = 参数名
	 * A.B		A = 函数名，B = 参数名
	 * 			或：A = record 类型参数名，B = 字段名
	 * 			（第一种可能优先）
	 * A.B.C	A = 函数名，B = record 类型参数名，
	 * 			C = 字段名
	 * A.*		对复合类型参数 A 的整行引用。
	 * A.B.*	同上，其中 A = 函数名，B = 参数名
	 *
	 * 此处，对于最后两种情况只需忽略 "*"——主解析器会负责展开整行引用。
	 * ----------
	 */
	nnames = list_length(cref->fields);

	if (nnames > 3)
		return NULL;

	if (IsA(llast(cref->fields), A_Star))
		nnames--;

	field1 = (Node *) linitial(cref->fields);
	name1 = strVal(field1);
	if (nnames > 1)
	{
		subfield = (Node *) lsecond(cref->fields);
		name2 = strVal(subfield);
	}

	if (nnames == 3)
	{
		/*
		 * 三段式名称：如果第一部分与函数名不匹配，我们可以立即失败。否则，查找
		 * 第二部分，并将第三部分视为字段引用。
		 */
		if (strcmp(name1, pinfo->fname) != 0)
			return NULL;

		param = sql_fn_resolve_param_name(pinfo, name2, cref->location);

		subfield = (Node *) lthird(cref->fields);
		Assert(IsA(subfield, String));
	}
	else if (nnames == 2 && strcmp(name1, pinfo->fname) == 0)
	{
		/*
		 * 第一部分匹配函数名的两段式名称：先看第二部分是否匹配任何参数名。
		 */
		param = sql_fn_resolve_param_name(pinfo, name2, cref->location);

		if (param)
		{
			/* 是的，因此这是参数引用，没有子字段 */
			subfield = NULL;
		}
		else
		{
			/* 不是，因此尝试作为参数名和子字段进行匹配 */
			param = sql_fn_resolve_param_name(pinfo, name1, cref->location);
		}
	}
	else
	{
		/* 单个名称，或参数名后跟子字段 */
		param = sql_fn_resolve_param_name(pinfo, name1, cref->location);
	}

	if (!param)
		return NULL;			/* 不匹配 */

	if (subfield)
	{
		/*
		 * 必定是对复合类型参数字段的引用；否则 ParseFuncOrColumn 将返回 NULL，
		 * 我们会在调用方处失败返回。
		 */
		param = ParseFuncOrColumn(pstate,
								  list_make1(subfield),
								  list_make1(param),
								  pstate->p_last_srf,
								  NULL,
								  false,
								  cref->location);
	}

	return param;
}

/*
 * sql_fn_param_ref		针对 ParamRef（$n 符号）的解析器回调
 */
static Node *
sql_fn_param_ref(ParseState *pstate, ParamRef *pref)
{
	SQLFunctionParseInfoPtr pinfo = (SQLFunctionParseInfoPtr) pstate->p_ref_hook_state;
	int			paramno = pref->number;

	/* 检查参数号是否有效 */
	if (paramno <= 0 || paramno > pinfo->nargs)
		return NULL;			/* 未知参数号 */

	return sql_fn_make_param(pinfo, paramno, pref->location);
}

/*
 * sql_fn_make_param		为给定的 paramno 构造一个 Param 节点
 */
static Node *
sql_fn_make_param(SQLFunctionParseInfoPtr pinfo,
				  int paramno, int location)
{
	Param	   *param;

	param = makeNode(Param);
	param->paramkind = PARAM_EXTERN;
	param->paramid = paramno;
	param->paramtype = pinfo->argtypes[paramno - 1];
	param->paramtypmod = -1;
	param->paramcollid = get_typcollation(param->paramtype);
	param->location = location;

	/*
	 * 如果我们有函数输入排序规则，允许它覆盖参数符号的类型派生排序规则。
	 * （XXX 如果类型排序规则不是默认排序规则，或许不应这样做？）
	 */
	if (OidIsValid(pinfo->collation) && OidIsValid(param->paramcollid))
		param->paramcollid = pinfo->collation;

	return (Node *) param;
}

/*
 * 搜索给定名称的函数参数；如果存在，为其构造并返回一个 Param 节点。
 * 如果不存在，返回 NULL。sql_fn_post_column_ref 的辅助函数。
 */
static Node *
sql_fn_resolve_param_name(SQLFunctionParseInfoPtr pinfo,
						  const char *paramname, int location)
{
	int			i;

	if (pinfo->argnames == NULL)
		return NULL;

	for (i = 0; i < pinfo->nargs; i++)
	{
		if (pinfo->argnames[i] && strcmp(pinfo->argnames[i], paramname) == 0)
			return sql_fn_make_param(pinfo, i + 1, location);
	}

	return NULL;
}

/*
 * 初始化 SQL 函数的 SQLFunctionCache
 */
static SQLFunctionCache *
init_sql_fcache(FunctionCallInfo fcinfo, bool lazyEvalOK)
{
	FmgrInfo   *finfo = fcinfo->flinfo;
	SQLFunctionHashEntry *func;
	SQLFunctionCache *fcache;

	/*
	 * 如果这是此 FmgrInfo 的首次执行，则设置一个缓存结构体（初始包含空指针）。
	 * 该缓存必须与 FmgrInfo 生命周期相同，因此放在 fn_mcxt 中。同时注册一个
	 * 内存上下文回调，以便在删除 fn_mcxt 时调用。
	 */
	fcache = finfo->fn_extra;
	if (fcache == NULL)
	{
		fcache = (SQLFunctionCache *)
			MemoryContextAllocZero(finfo->fn_mcxt, sizeof(SQLFunctionCache));
		fcache->fcontext = finfo->fn_mcxt;
		fcache->mcb.func = RemoveSQLFunctionCache;
		fcache->mcb.arg = fcache;
		MemoryContextRegisterResetCallback(finfo->fn_mcxt, &fcache->mcb);
		finfo->fn_extra = fcache;
	}

	/*
	 * 如果 SQLFunctionCache 标记为 active，则说明我们一定在之前的执行中
	 * 出错退出了。重置状态。（看起来在 SQL 函数的递归调用期间也可能到达
	 * 此处，但实际上不会，因为那种情况不会复用同一个 FmgrInfo。）
	 */
	if (fcache->active)
	{
		/*
		 * 通常，这段代码应清空与 ShutdownSQLFunction 相同的全部字段。注意，
		 * 我们必须直接清空 fcache->cplan 而不调用 ReleaseCachedPlan，因为先前
		 * 执行的错误清理工作已经负责释放了该计划。同样，如果 tstore 仍然设置着，
		 * 则它指向的是无效数据。
		 */
		fcache->cplan = NULL;
		fcache->eslist = NULL;
		fcache->tstore = NULL;
		fcache->shutdown_reg = false;
		fcache->active = false;
	}

	/*
	 * 如果我们正在恢复一个集合返回函数的执行，就继续使用同一个缓存。我们不
	 * 要求 funccache.c 重新验证 SQLFunctionHashEntry：我们希望使用函数的
	 * 初始定义运行至完成。
	 */
	if (fcache->eslist != NULL)
	{
		Assert(fcache->func != NULL);
		return fcache;
	}

	/*
	 * 查找或重新验证长生命周期的哈希条目。当 get_call_result_type() 的结果
	 * 为复合类型时，使哈希键依赖于该结果，以便我们可以安全地假设：如果复合
	 * 行类型发生变化，我们将构建一个新的哈希条目。
	 */
	func = (SQLFunctionHashEntry *)
		cached_function_compile(fcinfo,
								(CachedFunction *) fcache->func,
								sql_compile_callback,
								sql_delete_callback,
								sizeof(SQLFunctionHashEntry),
								true,
								false);

	/*
	 * 将哈希指针安装到 SQLFunctionCache 中，并递增其引用计数以反映这一点。
	 * 如果 cached_function_compile 返回给我们的哈希条目不同于之前使用的条目，
	 * 我们必须递减旧条目的引用计数。
	 */
	if (func != fcache->func)
	{
		if (fcache->func != NULL)
		{
			Assert(fcache->func->cfunc.use_count > 0);
			fcache->func->cfunc.use_count--;
		}
		fcache->func = func;
		func->cfunc.use_count++;
		/* 假设我们需要重建 junkFilter */
		fcache->junkFilter = NULL;
	}

	/*
	 * 我们正在开始函数的一次新执行，因此将参数转换为适当格式。
	 */
	postquel_sub_params(fcache, fcinfo);

	/* 同时为新执行重置 lazyEval 状态。 */
	fcache->lazyEvalOK = lazyEvalOK;
	fcache->lazyEval = false;

	/* 同时重置我们在函数中所处位置的数据。 */
	fcache->eslist = NULL;
	fcache->next_query_index = 0;
	fcache->error_query_index = 0;

	return fcache;
}

/*
 * 为 SQL 函数中的下一条查询设置每查询 execution_state 记录。
 *
 * 如果成功返回 true，如果没有更多查询则返回 false。
 */
static bool
init_execution_state(SQLFunctionCachePtr fcache)
{
	CachedPlanSource *plansource;
	execution_state *preves = NULL;
	execution_state *lasttages = NULL;
	int			nstmts;
	ListCell   *lc;

	/*
	 * 如果之前有查询，则清理其遗留状态。
	 */
	if (fcache->cplan)
	{
		ReleaseCachedPlan(fcache->cplan, fcache->cowner);
		fcache->cplan = NULL;
	}
	fcache->eslist = NULL;

	/*
	 * 获取下一个 CachedPlanSource，若没有更多则停止。我们可能需要创建下一个
	 * CachedPlanSource；若如此，先推进 error_query_index，以便在
	 * prepare_next_query 中检测到的错误归咎于正确的语句。
	 */
	if (fcache->next_query_index >= list_length(fcache->func->plansource_list))
	{
		if (fcache->next_query_index >= fcache->func->num_queries)
			return false;
		fcache->error_query_index++;
		prepare_next_query(fcache->func);
	}
	else
		fcache->error_query_index++;

	plansource = (CachedPlanSource *) list_nth(fcache->func->plansource_list,
											   fcache->next_query_index);
	fcache->next_query_index++;

	/*
	 * 为此 CachedPlanSource 中的查询生成计划。将 CachedPlan 注册到当前资源
	 * 所有者。（在此保存 cowner 主要是出于谨慎，但这样我们就无需假设在
	 * ShutdownSQLFunction 运行时 CurrentResourceOwner 仍然相同。）
	 */
	fcache->cowner = CurrentResourceOwner;
	fcache->cplan = GetCachedPlan(plansource,
								  fcache->paramLI,
								  fcache->cowner,
								  NULL);

	/*
	 * 如有必要，扩大 esarray[] 以容纳所需状态。
	 */
	nstmts = list_length(fcache->cplan->stmt_list);
	if (nstmts > fcache->esarray_len)
	{
		if (fcache->esarray == NULL)
			fcache->esarray = (execution_state *)
				MemoryContextAlloc(fcache->fcontext,
								   sizeof(execution_state) * nstmts);
		else
			fcache->esarray = repalloc_array(fcache->esarray,
											 execution_state, nstmts);
		fcache->esarray_len = nstmts;
	}

	/*
	 * 构建 execution_state 列表，以匹配所含计划的数量。
	 */
	foreach(lc, fcache->cplan->stmt_list)
	{
		PlannedStmt *stmt = lfirst_node(PlannedStmt, lc);
		execution_state *newes;

		/*
		 * 预先检查所有命令在函数中的有效性。这通常应与 spi.c 应用的限制保持一致。
		 */
		if (stmt->commandType == CMD_UTILITY)
		{
			if (IsA(stmt->utilityStmt, CopyStmt) &&
				((CopyStmt *) stmt->utilityStmt)->filename == NULL)
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
						 errmsg("cannot COPY to/from client in an SQL function")));

			if (IsA(stmt->utilityStmt, TransactionStmt))
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				/* translator: %s is a SQL statement name */
						 errmsg("%s is not allowed in an SQL function",
								CreateCommandName(stmt->utilityStmt))));
		}

		if (fcache->func->readonly_func && !CommandIsReadOnly(stmt))
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
			/* translator: %s is a SQL statement name */
					 errmsg("%s is not allowed in a non-volatile function",
							CreateCommandName((Node *) stmt))));

		/* 好了，为此查询构建 execution_state */
		newes = &fcache->esarray[foreach_current_index(lc)];
		if (preves)
			preves->next = newes;
		else
			fcache->eslist = newes;

		newes->next = NULL;
		newes->status = F_EXEC_START;
		newes->setsResult = false;	/* 可能在下面修改 */
		newes->lazyEval = false;	/* 可能在下面修改 */
		newes->stmt = stmt;
		newes->qd = NULL;

		if (stmt->canSetTag)
			lasttages = newes;

		preves = newes;
	}

	/*
	 * 如果这不是最后一个 CachedPlanSource，那么此处就完成了。否则，我们
	 * 需要准备如何返回结果的相关信息。
	 */
	if (fcache->next_query_index < fcache->func->num_queries)
		return true;

	/*
	 * 构造一个 JunkFilter，用于将返回的行类型强制转换为所需形式；除非结果
	 * 类型是 VOID，此时没有任何需要强制转换的东西。（XXX 通常 JunkFilter
	 * 并没有做什么特别的事情，但本模块的大部分代码无论如何都期望它存在。）
	 *
	 * 通常我们可以在多次执行间复用 JunkFilter，但如果最后一个
	 * CachedPlanSource 的计划发生了变化，最好重新构建它。
	 *
	 * JunkFilter、其结果槽及其 tupledesc 保存在一个附属内存上下文中，以便
	 * 我们在需要时能轻松地释放它们。
	 */
	if (fcache->func->rettype != VOIDOID &&
		(fcache->junkFilter == NULL ||
		 fcache->jf_generation != fcache->cplan->generation))
	{
		TupleTableSlot *slot;
		List	   *resulttlist;
		MemoryContext oldcontext;

		/* 创建或重置 jfcontext */
		if (fcache->jfcontext == NULL)
			fcache->jfcontext = AllocSetContextCreate(fcache->fcontext,
													  "SQL function junkfilter",
													  ALLOCSET_SMALL_SIZES);
		else
			MemoryContextReset(fcache->jfcontext);
		oldcontext = MemoryContextSwitchTo(fcache->jfcontext);

		slot = MakeSingleTupleTableSlot(NULL, &TTSOpsMinimalTuple);

		/*
		 * 重新获取最终语句的（可能已修改的）输出 tlist。到了这一步，如果不存在
		 * 输出 tlist，我们应该已经抛出了错误。
		 */
		resulttlist = get_sql_fn_result_tlist(plansource->query_list);

		/*
		 * 如果结果是复合类型，且我们正在返回整行元组结果，则需要为任何已删除的
		 * 列插入 NULL。在单列结果的情况下，复合列值内部可能存在已删除的列，但这
		 * 不是此处的问题。resulttlist 中不应存在 resjunk 条目，因此在第二种
		 * 情况下 JunkFilter 肯定是空操作。
		 */
		if (fcache->func->rettupdesc && fcache->func->returnsTuple)
			fcache->junkFilter = ExecInitJunkFilterConversion(resulttlist,
															  fcache->func->rettupdesc,
															  slot);
		else
			fcache->junkFilter = ExecInitJunkFilter(resulttlist, slot);

		/*
		 * resulttlist 树属于计划缓存（plancache），可能会因为计划缓存失效而在
		 * 我们脚下消失。虽然我们可以通过复制它来防止这种情况，但这只是浪费周期，
		 * 因为 JunkFilter 不再需要它了。（它只会被 ExecFindJunkAttribute() 使用，
		 * 而此处并不使用该函数。）为确保没有悬空指针残留，清除 JunkFilter 的指针。
		 */
		fcache->junkFilter->jf_targetList = NIL;

		/* 确保输出行类型已正确登记（bless） */
		if (fcache->func->returnsTuple)
			BlessTupleDesc(fcache->junkFilter->jf_resultSlot->tts_tupleDescriptor);

		/* 将 JunkFilter 标记为最新 */
		fcache->jf_generation = fcache->cplan->generation;

		MemoryContextSwitchTo(oldcontext);
	}

	if (fcache->func->returnsSet &&
		!fcache->func->returnsTuple &&
		type_is_rowtype(fcache->func->rettype))
	{
		/*
		 * 将行类型作为标量返回 --- 物化模式无法工作。目前覆盖调用方对物化模式的
		 * 任何偏好就足够了，但未来这可能需要更多工作。
		 */
		fcache->lazyEvalOK = true;
	}

	/*
	 * 将最后一个 canSetTag 查询标记为提供函数结果；然后，如果它是普通 SELECT，
	 * 将其标记为惰性求值（lazy evaluation）。如果它不是 SELECT，我们必须始终
	 * 将其运行至完成。
	 *
	 * 注意：未来我们可能会为是否使用惰性求值增加更多条件。不过，只要函数不
	 * 返回集合，我们就应优先使用它，因为那种情况下获取超过一行是无用的。
	 *
	 * 注意：如果函数返回 VOID（表现为未创建 junkfilter），则不要设置
	 * setsResult。这确保我们会丢弃此类函数中最后一条语句的任何输出。
	 */
	if (lasttages && fcache->junkFilter)
	{
		lasttages->setsResult = true;
		if (fcache->lazyEvalOK &&
			lasttages->stmt->commandType == CMD_SELECT &&
			!lasttages->stmt->hasModifyingCTE)
			fcache->lazyEval = lasttages->lazyEval = true;
	}

	return true;
}

/*
 * 将 SQL 函数的下一条查询从源形式（RawStmt 或 Query）转换为
 * CachedPlanSource。如果这是最后一条查询，同时确定函数是否 returnsTuple。
 */
static void
prepare_next_query(SQLFunctionHashEntry *func)
{
	int			qindex;
	bool		islast;
	CachedPlanSource *plansource;
	List	   *queryTree_list;
	MemoryContext oldcontext;

	/* 我们应该处理哪条查询？ */
	qindex = list_length(func->plansource_list);
	Assert(qindex < func->num_queries); /* 否则是调用方错误 */
	islast = (qindex + 1 >= func->num_queries);

	/*
	 * 解析和/或重写查询，创建一个持有原始语法解析树副本的 CachedPlanSource。
	 * 注意一个细节：我们为每棵原始语法解析树制作副本，以确保 pcontext 中的
	 * source_list 在语义分析和重写期间保持未被修改。这通常是不必要的，但
	 * 我们必须这样做，以防在语义分析期间引发错误。否则，重新尝试执行该函数
	 * 时会回到此处，并试图基于已被破坏的 source_list 进行工作。
	 */
	if (!func->raw_source)
	{
		/* 源查询已通过语义分析 */
		Query	   *parsetree = list_nth_node(Query, func->source_list, qindex);

		parsetree = copyObject(parsetree);
		plansource = CreateCachedPlanForQuery(parsetree,
											  func->src,
											  CreateCommandTag((Node *) parsetree));
		AcquireRewriteLocks(parsetree, true, false);
		queryTree_list = pg_rewrite_query(parsetree);
	}
	else
	{
		/* 源查询是原始语法解析树 */
		RawStmt    *parsetree = list_nth_node(RawStmt, func->source_list, qindex);

		parsetree = copyObject(parsetree);
		plansource = CreateCachedPlan(parsetree,
									  func->src,
									  CreateCommandTag(parsetree->stmt));
		queryTree_list = pg_analyze_and_rewrite_withcb(parsetree,
													   func->src,
													   (ParserSetupHook) sql_fn_parser_setup,
													   func->pinfo,
													   NULL);
	}

	/*
	 * 检查是否存在我们不想允许的语句。
	 */
	check_sql_fn_statement(queryTree_list);

	/*
	 * 如果这是最后一条查询，检查函数是否返回它声明的类型。虽然在简单情况下
	 * 这已在定义函数时完成，但我们必须重新检查，因为函数查询中使用的数据库
	 * 对象可能已经改变了类型。如果函数有任何多态参数，我们无论如何也必须
	 * 重新检查。此外，check_sql_stmt_retval 会负责注入任何所需的列类型强制
	 * 转换。（但我们不要求它为已删除的列插入 NULL；这由 junkfilter 处理。）
	 *
	 * 注意：我们根据返回的是整行元组结果还是仅单列来设置 func->returnsTuple。
	 * 在后一种情况下，我们清除 returnsTuple，因为即使它是行类型列，我们也
	 * 无需表现出与标量结果情况不同的行为。（不过，那种情况下我们必须强制使用
	 * 惰性求值模式；否则就需要额外代码将行类型列展开为多列，因为我们无法通知
	 * 调用方去这样做。）
	 */
	if (islast)
		func->returnsTuple = check_sql_stmt_retval(queryTree_list,
												   func->rettype,
												   func->rettupdesc,
												   func->prokind,
												   false);

	/*
	 * 既然 check_sql_stmt_retval 已完成它的工作，我们可以完成计划缓存条目的
	 * 创建。
	 */
	CompleteCachedPlan(plansource,
					   queryTree_list,
					   NULL,
					   NULL,
					   0,
					   (ParserSetupHook) sql_fn_parser_setup,
					   func->pinfo,
					   CURSOR_OPT_PARALLEL_OK | CURSOR_OPT_NO_SCROLL,
					   false);

	/*
	 * 安装重写后（post-rewrite）钩子。如果这是最后一条语句，其参数为哈希条目，
	 * 否则为 NULL。
	 */
	SetPostRewriteHook(plansource,
					   sql_postrewrite_callback,
					   islast ? func : NULL);

	/*
	 * 虽然 CachedPlanSource 可以自行管理内存，但指向它们的 List 最好放在
	 * hcontext 中。
	 */
	oldcontext = MemoryContextSwitchTo(func->hcontext);
	func->plansource_list = lappend(func->plansource_list, plansource);
	MemoryContextSwitchTo(oldcontext);

	/*
	 * 一旦我们将 CachedPlanSource 链接到列表中，就将其标记为 "saved"。
	 */
	SaveCachedPlan(plansource);

	/*
	 * 最后，如果这是最后一条语句，我们可以清空保存原始查询树的 pcontext；
	 * 它们现在都已安全地复制到 CachedPlanSource 中。
	 */
	if (islast)
	{
		func->source_list = NIL;	/* 避免悬空指针 */
		MemoryContextDelete(func->pcontext);
		func->pcontext = NULL;
	}
}

/*
 * 填充一个新的 SQLFunctionHashEntry。
 *
 * 传入的 "cfunc" 结构体预计已清零，CachedFunction 字段除外（此处不碰）。
 *
 * 我们预期在短生命周期的内存上下文（通常是查询的每元组上下文）中被调用。
 * 要成为哈希条目一部分的数据必须视情况复制到 hcontext 或 pcontext 中。
 */
static void
sql_compile_callback(FunctionCallInfo fcinfo,
					 HeapTuple procedureTuple,
					 const CachedFunctionHashKey *hashkey,
					 CachedFunction *cfunc,
					 bool forValidator)
{
	SQLFunctionHashEntry *func = (SQLFunctionHashEntry *) cfunc;
	Form_pg_proc procedureStruct = (Form_pg_proc) GETSTRUCT(procedureTuple);
	ErrorContextCallback comperrcontext;
	MemoryContext hcontext;
	MemoryContext pcontext;
	MemoryContext oldcontext = CurrentMemoryContext;
	Oid			rettype;
	TupleDesc	rettupdesc;
	Datum		tmp;
	bool		isNull;
	List	   *source_list;

	/*
	 * 为编译期间的 ereport() 设置错误回溯支持。（这主要用于报告来自
	 * pg_parse_query 的解析错误。）
	 */
	comperrcontext.callback = sql_compile_error_callback;
	comperrcontext.arg = func;
	comperrcontext.previous = error_context_stack;
	error_context_stack = &comperrcontext;

	/*
	 * 创建哈希条目的内存上下文。目前它是调用方上下文的子上下文，这样如果
	 * 中途失败，它就会自动消失。
	 */
	hcontext = AllocSetContextCreate(CurrentMemoryContext,
									 "SQL function",
									 ALLOCSET_SMALL_SIZES);

	/*
	 * 创建生命周期没那么长的 pcontext。我们将其作为 hcontext 的子上下文，
	 * 这样它就不需要单独删除。
	 */
	pcontext = AllocSetContextCreate(hcontext,
									 "SQL function parse trees",
									 ALLOCSET_SMALL_SIZES);
	func->pcontext = pcontext;

	/*
	 * 立即复制函数名，以便错误报告回调使用，并用作内存上下文标识符
	 */
	func->fname = MemoryContextStrdup(hcontext,
									  NameStr(procedureStruct->proname));
	MemoryContextSetIdentifier(hcontext, func->fname);

	/*
	 * 解析任何多态性，获取实际结果类型，以及如果它是行类型，则获取对应的
	 * tupdesc。
	 */
	(void) get_call_result_type(fcinfo, &rettype, &rettupdesc);

	func->rettype = rettype;
	if (rettupdesc)
	{
		MemoryContextSwitchTo(hcontext);
		func->rettupdesc = CreateTupleDescCopy(rettupdesc);
		MemoryContextSwitchTo(oldcontext);
	}

	/* 获取结果类型的 typlen 和 byval 信息 */
	get_typlenbyval(rettype, &func->typlen, &func->typbyval);

	/* 记住我们是否返回 setof 某种类型 */
	func->returnsSet = procedureStruct->proretset;

	/* 记住函数是否为 STABLE/IMMUTABLE */
	func->readonly_func =
		(procedureStruct->provolatile != PROVOLATILE_VOLATILE);

	/* 记住例程类型 */
	func->prokind = procedureStruct->prokind;

	/*
	 * 我们需要将实际参数类型传递给解析器。同时确保参数符号被视为具有函数
	 * 解析后的输入排序规则。
	 */
	MemoryContextSwitchTo(hcontext);
	func->pinfo = prepare_sql_fn_parse_info(procedureTuple,
											fcinfo->flinfo->fn_expr,
											PG_GET_COLLATION());
	MemoryContextSwitchTo(oldcontext);

	/*
	 * 既然已经有了已解析的参数类型，就收集它们的 typlen 以供
	 * postquel_sub_params 使用。
	 */
	func->argtyplen = (int16 *)
		MemoryContextAlloc(hcontext, func->pinfo->nargs * sizeof(int16));
	for (int i = 0; i < func->pinfo->nargs; i++)
		func->argtyplen[i] = get_typlen(func->pinfo->argtypes[i]);

	/*
	 * 当然我们还需要函数体文本。
	 */
	tmp = SysCacheGetAttrNotNull(PROCOID, procedureTuple, Anum_pg_proc_prosrc);
	func->src = MemoryContextStrdup(hcontext,
									TextDatumGetCString(tmp));

	/* 如果存在 prosqlbody，则使用它而不是 prosrc。 */
	tmp = SysCacheGetAttr(PROCOID,
						  procedureTuple,
						  Anum_pg_proc_prosqlbody,
						  &isNull);
	if (!isNull)
	{
		/* 源查询已通过语义分析 */
		Node	   *n;

		n = stringToNode(TextDatumGetCString(tmp));
		if (IsA(n, List))
			source_list = linitial_node(List, castNode(List, n));
		else
			source_list = list_make1(n);
		func->raw_source = false;
	}
	else
	{
		/* 源查询是原始语法解析树 */
		source_list = pg_parse_query(func->src);
		func->raw_source = true;
	}

	/*
	 * 注意：我们必须保存查询数量，以便在丢弃 source_list 之后仍记得有多少条
	 * 查询。
	 */
	func->num_queries = list_length(source_list);

	/*
	 * 边界情况：空函数体仅在返回 VOID 时才允许。通常我们在
	 * check_sql_stmt_retval 中验证最后一条语句是否返回正确内容，但如果没有
	 * 最后一条语句，我们永远不会执行到那里。
	 */
	if (func->num_queries == 0 && rettype != VOIDOID)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
				 errmsg("return type mismatch in function declared to return %s",
						format_type_be(rettype)),
				 errdetail("Function's final statement must be SELECT or INSERT/UPDATE/DELETE/MERGE RETURNING.")));

	/* 暂时将源树保存在 pcontext 中。 */
	MemoryContextSwitchTo(pcontext);
	func->source_list = copyObject(source_list);
	MemoryContextSwitchTo(oldcontext);

	/*
	 * 我们现在有了一个完全有效的哈希条目，因此将 hcontext 重新挂载到
	 * CacheMemoryContext 下以使所有附属数据具有长生命周期，直到此时才安装
	 * hcontext 链接，以便 sql_delete_callback 知道需要删除它。
	 */
	MemoryContextSetParent(hcontext, CacheMemoryContext);
	func->hcontext = hcontext;

	error_context_stack = comperrcontext.previous;
}

/*
 * funccache.c 使用的删除回调。
 *
 * 释放 cfunc 中任何可释放的附属数据，但不释放 struct CachedFunction 本身。
 */
static void
sql_delete_callback(CachedFunction *cfunc)
{
	SQLFunctionHashEntry *func = (SQLFunctionHashEntry *) cfunc;
	ListCell   *lc;

	/* 释放 CachedPlanSource */
	foreach(lc, func->plansource_list)
	{
		CachedPlanSource *plansource = (CachedPlanSource *) lfirst(lc);

		DropCachedPlan(plansource);
	}
	func->plansource_list = NIL;

	/*
	 * 如果我们有 hcontext，释放它，从而清除所有附属数据。（如果仍有
	 * pcontext，这也会一并清除它。）
	 */
	if (func->hcontext)
		MemoryContextDelete(func->hcontext);
	func->hcontext = NULL;
}

/*
 * plancache.c 使用的重写后（post-rewrite）回调。
 *
 * 这必须与 prepare_next_query() 在重写和调用 CompleteCachedPlan() 之间
 * 所做的处理相匹配。
 */
static void
sql_postrewrite_callback(List *querytree_list, void *arg)
{
	/*
	 * 检查是否存在我们不想允许的语句。（目前这样做并没有实际意义，因为结果
	 * 不会与我们最初看到的有所不同。但它的开销很低，也许某天会派上用场。）
	 */
	check_sql_fn_statement(querytree_list);

	/*
	 * 如果这是最后一条查询，我们必须重做 check_sql_stmt_retval 对其目标列表
	 * 所做的处理。同时检查 returnsTuple 没有改变（它大概不可能改变，但谨慎
	 * 为上）。
	 */
	if (arg != NULL)
	{
		SQLFunctionHashEntry *func = (SQLFunctionHashEntry *) arg;
		bool		returnsTuple;

		returnsTuple = check_sql_stmt_retval(querytree_list,
											 func->rettype,
											 func->rettupdesc,
											 func->prokind,
											 false);
		if (returnsTuple != func->returnsTuple)
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
					 errmsg("cached plan must not change result type")));
	}
}

/* 启动一个 execution_state 节点的执行 */
static void
postquel_start(execution_state *es, SQLFunctionCachePtr fcache)
{
	DestReceiver *dest;
	MemoryContext oldcontext = CurrentMemoryContext;

	Assert(es->qd == NULL);

	/* 调用方应确保合适的快照处于活动状态 */
	Assert(ActiveSnapshotSet());

	/*
	 * 在集合返回函数（SRF）的 lazyEval 模式下，我们必须在 fcontext 的子上下文
	 * 中运行子执行器，以便它能够跨多次 fmgr_sql 调用存活。（XXX 对于长生命周期
	 * 的 FmgrInfo，此策略可能会导致内存泄漏，但目前尚不清楚还能将这些数据
	 * 放在哪里。幸运的是，几乎不存在通过生命周期超过调用查询的 FmgrInfo 调用
	 * 集合返回函数的情况。）否则，我们会在退出 fmgr_sql 之前将其运行至完成，
	 * 因此完全可以在调用方的上下文中运行。
	 */
	if (es->lazyEval && fcache->func->returnsSet)
	{
		fcache->subcontext = AllocSetContextCreate(fcache->fcontext,
												   "SQL function execution",
												   ALLOCSET_DEFAULT_SIZES);
		fcache->ownSubcontext = true;
	}
	else if (es->stmt->commandType == CMD_UTILITY)
	{
		/*
		 * 使用子执行器的代码路径在清理杂物方面做得不错，因为执行器会创建自己的
		 * 子上下文。在那种情况下，我们实际上不需要额外一层子上下文。不过，如果
		 * 这是一条实用命令（utility statement），它不会创建自己的子上下文，因此
		 * 最好创建一个能在完成时释放的子上下文。
		 */
		fcache->subcontext = AllocSetContextCreate(CurrentMemoryContext,
												   "SQL function execution",
												   ALLOCSET_DEFAULT_SIZES);
		fcache->ownSubcontext = true;
	}
	else
	{
		fcache->subcontext = CurrentMemoryContext;
		fcache->ownSubcontext = false;
	}

	/*
	 * 如果需要则构建 tuplestore，即当它是集合返回函数且我们在不使用 lazyEval
	 * 模式的情况下生成函数结果时。
	 */
	if (es->setsResult)
	{
		Assert(fcache->tstore == NULL);
		if (fcache->func->returnsSet && !es->lazyEval)
		{
			MemoryContextSwitchTo(fcache->tscontext);
			fcache->tstore = tuplestore_begin_heap(fcache->randomAccess,
												   false, work_mem);
		}
	}

	/* 切换到所选的子上下文（可能是空操作） */
	MemoryContextSwitchTo(fcache->subcontext);

	/*
	 * 如果此查询产生函数结果，则使用我们的自定义 DestReceiver 收集其输出；
	 * 否则丢弃任何输出。
	 */
	if (es->setsResult)
	{
		DR_sqlfunction *myState;

		dest = CreateDestReceiver(DestSQLFunction);
		/* 将所需信息向下传递给目标接收器例程 */
		myState = (DR_sqlfunction *) dest;
		Assert(myState->pub.mydest == DestSQLFunction);
		myState->tstore = fcache->tstore;	/* 可能为 NULL */
		myState->filter = fcache->junkFilter;

		/* 务必确保 junkfilter 的结果槽为空 */
		ExecClearTuple(fcache->junkFilter->jf_resultSlot);
	}
	else
		dest = None_Receiver;

	es->qd = CreateQueryDesc(es->stmt,
							 fcache->func->src,
							 GetActiveSnapshot(),
							 InvalidSnapshot,
							 dest,
							 fcache->paramLI,
							 es->qd ? es->qd->queryEnv : NULL,
							 0);

	/* 实用命令不需要执行器。 */
	if (es->qd->operation != CMD_UTILITY)
	{
		/*
		 * 在 lazyEval 模式下，不要让执行器设置 AfterTrigger 上下文。这不仅是优化，
		 * 更是必需的，因为我们不能在仍有压栈的 AfterTrigger 层处于活动状态时退出
		 * 函数执行。我们小心确保不对任何可能触发触发器入队的语句选择 lazyEval 模式。
		 */
		int			eflags;

		if (es->lazyEval)
			eflags = EXEC_FLAG_SKIP_TRIGGERS;
		else
			eflags = 0;			/* 默认的运行至完成标志 */
		ExecutorStart(es->qd, eflags);
	}

	es->status = F_EXEC_RUN;

	MemoryContextSwitchTo(oldcontext);
}

/* 运行一个 execution_state；要么运行至完成，要么运行至第一个结果行 */
/* 如果运行至完成则返回 true */
static bool
postquel_getnext(execution_state *es, SQLFunctionCachePtr fcache)
{
	bool		result;
	MemoryContext oldcontext;

	/* 在 subcontext 中运行子执行器 */
	oldcontext = MemoryContextSwitchTo(fcache->subcontext);

	if (es->qd->operation == CMD_UTILITY)
	{
		ProcessUtility(es->qd->plannedstmt,
					   fcache->func->src,
					   true,	/* 保护函数缓存的语法解析树 */
					   PROCESS_UTILITY_QUERY,
					   es->qd->params,
					   es->qd->queryEnv,
					   es->qd->dest,
					   NULL);
		result = true;			/* 从不提前停止 */
	}
	else
	{
		/* 除非是 lazyEval，否则将常规命令运行至完成 */
		uint64		count = (es->lazyEval) ? 1 : 0;

		ExecutorRun(es->qd, ForwardScanDirection, count);

		/*
		 * 如果请求运行至完成或没有返回元组，则命令必然已完成。
		 */
		result = (count == 0 || es->qd->estate->es_processed == 0);
	}

	MemoryContextSwitchTo(oldcontext);

	return result;
}

/* 关闭一个 execution_state 节点的执行 */
static void
postquel_end(execution_state *es, SQLFunctionCachePtr fcache)
{
	MemoryContext oldcontext;

	/* 在 subcontext 中运行子执行器 */
	oldcontext = MemoryContextSwitchTo(fcache->subcontext);

	/* 将状态标记为 done，以确保不会调用两次 ExecutorEnd */
	es->status = F_EXEC_DONE;

	/* 实用命令不需要执行器。 */
	if (es->qd->operation != CMD_UTILITY)
	{
		ExecutorFinish(es->qd);
		ExecutorEnd(es->qd);
	}

	es->qd->dest->rDestroy(es->qd->dest);

	FreeQueryDesc(es->qd);
	es->qd = NULL;

	MemoryContextSwitchTo(oldcontext);

	/* 如果 subcontext 确实是一个独立的上下文，则删除它 */
	if (fcache->ownSubcontext)
		MemoryContextDelete(fcache->subcontext);
	fcache->subcontext = NULL;
}

/* 构建表示当前参数的 ParamListInfo 数组 */
static void
postquel_sub_params(SQLFunctionCachePtr fcache,
					FunctionCallInfo fcinfo)
{
	int			nargs = fcinfo->nargs;

	if (nargs > 0)
	{
		ParamListInfo paramLI;
		Oid		   *argtypes = fcache->func->pinfo->argtypes;
		int16	   *argtyplen = fcache->func->argtyplen;

		if (fcache->paramLI == NULL)
		{
			/* 首次经过时：构建一个持久的 ParamListInfo 结构体 */
			MemoryContext oldcontext;

			oldcontext = MemoryContextSwitchTo(fcache->fcontext);
			paramLI = makeParamList(nargs);
			fcache->paramLI = paramLI;
			MemoryContextSwitchTo(oldcontext);
		}
		else
		{
			paramLI = fcache->paramLI;
			Assert(paramLI->numParams == nargs);
		}

		for (int i = 0; i < nargs; i++)
		{
			ParamExternData *prm = &paramLI->params[i];

			/*
			 * 如果传入的参数值是可读写（R/W）的扩展 Datum，我们将其强制设为只读
			 * （R/O）。我们本来完全有权修改它，但问题是如果该参数在函数中被引用不止
			 * 一次，较早的引用可能会修改较晚的引用所看到的值，这是绝对不行的。如果
			 * 我们能确定函数计划中 Param 节点的数量，本可以做得更好；但我们可能尚未
			 * 规划所有语句，也没有计划树遍历基础设施。（检查语法解析树是不够的，因为
			 * 规划期间可能会发生函数内联。）
			 */
			prm->isnull = fcinfo->args[i].isnull;
			prm->value = MakeExpandedObjectReadOnly(fcinfo->args[i].value,
													prm->isnull,
													argtyplen[i]);
			/* 允许将该值替换到定制计划中 */
			prm->pflags = PARAM_FLAG_CONST;
			prm->ptype = argtypes[i];
		}
	}
	else
		fcache->paramLI = NULL;
}

/*
 * 从单个结果行提取 SQL 函数的值。这同时用于标量（非集合）函数和惰性求值
 * 集合结果的每一行。我们预期当前内存上下文是 fmgr_sql 调用方的内存上下文。
 */
static Datum
postquel_get_single_result(TupleTableSlot *slot,
						   FunctionCallInfo fcinfo,
						   SQLFunctionCachePtr fcache)
{
	Datum		value;

	/*
	 * 准备返回函数值。对于按引用传递的数据类型，务必将结果复制到当前上下文中。
	 * 我们不能把数据留在 TupleTableSlot 中，因为返回前必须清空该槽。
	 */
	if (fcache->func->returnsTuple)
	{
		/* 我们必须将整个元组作为 Datum 返回。 */
		fcinfo->isnull = false;
		value = ExecFetchSlotHeapTupleDatum(slot);
	}
	else
	{
		/*
		 * 返回标量，我们必须从 SELECT 结果的第一列提取它，并在需要时复制到当前
		 * 上下文中。
		 */
		value = slot_getattr(slot, 1, &(fcinfo->isnull));

		if (!fcinfo->isnull)
			value = datumCopy(value, fcache->func->typbyval, fcache->func->typlen);
	}

	/* 清空槽以备下次使用 */
	ExecClearTuple(slot);

	return value;
}

/*
 * fmgr_sql：SQL 函数的函数调用管理器
 */
Datum
fmgr_sql(PG_FUNCTION_ARGS)
{
	SQLFunctionCachePtr fcache;
	ErrorContextCallback sqlerrcontext;
	MemoryContext tscontext;
	bool		randomAccess;
	bool		lazyEvalOK;
	bool		pushed_snapshot;
	execution_state *es;
	TupleTableSlot *slot;
	Datum		result;

	/* 检查调用上下文 */
	if (fcinfo->flinfo->fn_retset)
	{
		ReturnSetInfo *rsi = (ReturnSetInfo *) fcinfo->resultinfo;

		/*
		 * 为简单起见，我们要求调用方同时支持两种集合求值模式。某些情况下我们必须
		 * 使用其中一种或另一种，而在知晓之前推迟检查并不值得。但请注意，我们不要
		 * 求调用方提供 expectedDesc。
		 */
		if (!rsi || !IsA(rsi, ReturnSetInfo) ||
			(rsi->allowedModes & SFRM_ValuePerCall) == 0 ||
			(rsi->allowedModes & SFRM_Materialize) == 0)
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
					 errmsg("set-valued function called in context that cannot accept a set")));
		randomAccess = rsi->allowedModes & SFRM_Materialize_Random;
		lazyEvalOK = !(rsi->allowedModes & SFRM_Materialize_Preferred);
		/* 如果使用 tuplestore，它必须具有查询级生命周期 */
		tscontext = rsi->econtext->ecxt_per_query_memory;
	}
	else
	{
		randomAccess = false;
		lazyEvalOK = true;
		/* 我们将不需要 tuplestore */
		tscontext = NULL;
	}

	/*
	 * 如果正在开始全新执行，则初始化 fcache。
	 */
	fcache = init_sql_fcache(fcinfo, lazyEvalOK);

	/* 将 fcache 标记为 active */
	fcache->active = true;

	/* 记住稍后构造 tuplestore 可能需要的信息 */
	fcache->tscontext = tscontext;
	fcache->randomAccess = randomAccess;

	/*
	 * 现在我们可以为 ereport() 设置错误回溯支持
	 */
	sqlerrcontext.callback = sql_exec_error_callback;
	sqlerrcontext.arg = fcache;
	sqlerrcontext.previous = error_context_stack;
	error_context_stack = &sqlerrcontext;

	/*
	 * 查找第一个未完成的 execution_state。如果没有，则前进到函数中的下一条
	 * 查询。
	 */
	do
	{
		es = fcache->eslist;
		while (es && es->status == F_EXEC_DONE)
			es = es->next;
		if (es)
			break;
	} while (init_execution_state(fcache));

	/*
	 * 逐一执行函数中的每条命令，直到用尽所有命令或从惰性求值的 SELECT 获取
	 * 到一个结果行。
	 *
	 * 关于快照管理的说明：
	 *
	 * 在只读函数中，我们直接使用外围查询的快照。
	 *
	 * 在非只读函数中，我们依赖这样一个事实：绝不会在函数的各条查询之间挂起
	 * 执行；在完成之前挂起执行的唯一原因是从惰性求值的 SELECT 返回一行。
	 * 因此，首次进入此循环时，我们要么启动一条新查询（并压入一个新快照），
	 * 要么从现有查询描述符重新建立活动快照。如果需要在循环的后续迭代中启动
	 * 新查询，我们要么需要新快照（且 pushed_snapshot 为 false），要么现有
	 * 快照位于活动栈上，我们可以直接递增其命令 ID。
	 */
	pushed_snapshot = false;
	while (es)
	{
		bool		completed;

		if (es->status == F_EXEC_START)
		{
			/*
			 * 如果不是只读函数，务必为每条命令推进命令计数器，以使本事务中迄今为止的
			 * 所有工作都可见。如果尚未有快照则获取一个新快照，否则只需递增现有快照
			 * 中的命令 ID。
			 */
			if (!fcache->func->readonly_func)
			{
				CommandCounterIncrement();
				if (!pushed_snapshot)
				{
					PushActiveSnapshot(GetTransactionSnapshot());
					pushed_snapshot = true;
				}
				else
					UpdateActiveSnapshotCommandId();
			}

			postquel_start(es, fcache);
		}
		else if (!fcache->func->readonly_func && !pushed_snapshot)
		{
			/* 重新进入函数时重新建立活动快照 */
			PushActiveSnapshot(es->qd->snapshot);
			pushed_snapshot = true;
		}

		completed = postquel_getnext(es, fcache);

		/*
		 * 如果命令已运行至完成，我们现在就可以关闭它。需要返回的任何行都已安全
		 * 存放在结果槽或 tuplestore 中，而且我们希望确保（例如）AFTER 触发器在
		 * 返回任何内容之前被触发。此外，如果函数不返回集合，我们无论如何也可以
		 * 关闭它，因为它必定是一个 SELECT，且我们不关心获取更多结果行。
		 */
		if (completed || !fcache->func->returnsSet)
			postquel_end(es, fcache);

		/*
		 * 如果我们没有关闭它（意味着获得了惰性求值的行），则跳出循环。否则，
		 * 我们将继续执行直到整个函数完成，依赖 tuplestore 保存最终要返回的数据。
		 * 这是必要的，因为设置结果的 INSERT/UPDATE/DELETE RETURNING 后面可能
		 * 跟着规则插入的其他命令，而我们希望在返回任何内容之前完成所有这些命令。
		 */
		if (es->status != F_EXEC_DONE)
			break;

		/*
		 * 前进到下一个 execution_state，以及可能的下一条查询。
		 */
		es = es->next;
		while (!es)
		{
			/*
			 * 清除当前快照，以便我们为新查询列表获取一个新快照。这确保在原始查询
			 * 边界处获取新快照，与交互式执行的行为保持一致。
			 */
			if (pushed_snapshot)
			{
				PopActiveSnapshot();
				pushed_snapshot = false;
			}

			if (!init_execution_state(fcache))
				break;			/* 函数结束 */

			es = fcache->eslist;
		}
	}

	/*
	 * 结果槽或 tuplestore 现在包含了我们应该返回的行。
	 */
	if (fcache->func->returnsSet)
	{
		ReturnSetInfo *rsi = (ReturnSetInfo *) fcinfo->resultinfo;

		if (es)
		{
			/*
			 * 如果我们在完成前停止了，我们必定有一个惰性求值的行。
			 */
			Assert(es->lazyEval);
			/* junkfilter 的结果槽包含查询结果元组 */
			Assert(fcache->junkFilter);
			slot = fcache->junkFilter->jf_resultSlot;
			Assert(!TTS_EMPTY(slot));
			/* 将结果提取为 Datum，并从槽中复制出来 */
			result = postquel_get_single_result(slot, fcinfo, fcache);

			/*
			 * 通知调用方我们尚未完成。
			 */
			rsi->isDone = ExprMultipleResult;

			/*
			 * 确保在 exprcontext 未运行至完成时我们也能被干净地关闭。
			 */
			if (!fcache->shutdown_reg)
			{
				RegisterExprContextCallback(rsi->econtext,
											ShutdownSQLFunction,
											PointerGetDatum(fcache));
				fcache->shutdown_reg = true;
			}
		}
		else if (fcache->lazyEval)
		{
			/*
			 * 我们已完成一次惰性求值。通知调用方已结束。
			 */
			rsi->isDone = ExprEndResult;

			fcinfo->isnull = true;
			result = (Datum) 0;

			/* 如果注册了关闭回调，则注销它 */
			if (fcache->shutdown_reg)
			{
				UnregisterExprContextCallback(rsi->econtext,
											  ShutdownSQLFunction,
											  PointerGetDatum(fcache));
				fcache->shutdown_reg = false;
			}
		}
		else
		{
			/*
			 * 我们已完成一次非惰性求值。返回 tuplestore 中的所有内容。（使用完毕后
			 * 释放 tuplestore 现在是调用方的责任。）
			 *
			 * 注意一个边界情况：如果函数声明为返回 SETOF VOID，我们可能在未创建
			 * tuplestore 的情况下到达此处。ExecMakeTableFunctionResult 会处理空的
			 * setResult。
			 */
			Assert(fcache->tstore || fcache->func->rettype == VOIDOID);
			rsi->returnMode = SFRM_Materialize;
			rsi->setResult = fcache->tstore;
			fcache->tstore = NULL;
			/* 必须复制 desc，因为 execSRF.c 会释放它 */
			if (fcache->junkFilter)
				rsi->setDesc = CreateTupleDescCopy(fcache->junkFilter->jf_cleanTupType);

			fcinfo->isnull = true;
			result = (Datum) 0;

			/* 如果注册了关闭回调，则注销它 */
			if (fcache->shutdown_reg)
			{
				UnregisterExprContextCallback(rsi->econtext,
											  ShutdownSQLFunction,
											  PointerGetDatum(fcache));
				fcache->shutdown_reg = false;
			}
		}
	}
	else
	{
		/*
		 * 非集合函数。如果获取到一行则返回它；否则返回 NULL。
		 */
		if (fcache->junkFilter)
		{
			/* junkfilter 的结果槽包含查询结果元组 */
			slot = fcache->junkFilter->jf_resultSlot;
			if (!TTS_EMPTY(slot))
				result = postquel_get_single_result(slot, fcinfo, fcache);
			else
			{
				fcinfo->isnull = true;
				result = (Datum) 0;
			}
		}
		else
		{
			/* 仅应在 VOID 函数和过程中到达此处 */
			Assert(fcache->func->rettype == VOIDOID);
			fcinfo->isnull = true;
			result = (Datum) 0;
		}
	}

	/* 如果压入了快照，则弹出它 */
	if (pushed_snapshot)
		PopActiveSnapshot();

	/*
	 * 如果我们已遍历完函数中的每条命令，则已完成。重置状态，以便在下次调用
	 * 时重新开始。
	 */
	if (es == NULL)
		fcache->eslist = NULL;

	/* 将 fcache 标记为 inactive */
	fcache->active = false;

	error_context_stack = sqlerrcontext.previous;

	return result;
}


/*
 * 错误上下文回调，用于在编译期间提供回溯信息
 */
static void
sql_compile_error_callback(void *arg)
{
	SQLFunctionHashEntry *func = (SQLFunctionHashEntry *) arg;
	int			syntaxerrposition;

	/*
	 * 如果 sql_compile_callback() 还没来得及复制函数名，我们就无能为力了
	 */
	if (func->fname == NULL)
		return;

	/*
	 * 如果存在语法错误位置，则转换为内部语法错误
	 */
	syntaxerrposition = geterrposition();
	if (syntaxerrposition > 0 && func->src != NULL)
	{
		errposition(0);
		internalerrposition(syntaxerrposition);
		internalerrquery(func->src);
	}

	/*
	 * sql_compile_callback() 不做任何逐查询处理，因此只需将上下文报告为
	 * "during startup"。
	 */
	errcontext("SQL function \"%s\" during startup", func->fname);
}

/*
 * 错误上下文回调，用于在运行时提供调用栈回溯信息
 */
static void
sql_exec_error_callback(void *arg)
{
	SQLFunctionCachePtr fcache = (SQLFunctionCachePtr) arg;
	int			syntaxerrposition;

	/*
	 * 如果存在语法错误位置，则转换为内部语法错误
	 */
	syntaxerrposition = geterrposition();
	if (syntaxerrposition > 0 && fcache->func->src != NULL)
	{
		errposition(0);
		internalerrposition(syntaxerrposition);
		internalerrquery(fcache->func->src);
	}

	/*
	 * 如果我们在执行函数内某条可识别的查询时失败，则报告该查询。否则称其为
	 * "during startup"。
	 */
	if (fcache->error_query_index > 0)
		errcontext("SQL function \"%s\" statement %d",
				   fcache->func->fname, fcache->error_query_index);
	else
		errcontext("SQL function \"%s\" during startup", fcache->func->fname);
}


/*
 * ExprContext 回调函数
 *
 * 当集合返回 SQL 函数正在运行时，我们在活动的 ExprContext 中注册此回调，
 * 以防该函数需要在运行至完成前关闭。注意，错误中止期间不会调用此函数，但
 * 我们也不需要它，因为事务中止会负责释放执行器资源。
 */
static void
ShutdownSQLFunction(Datum arg)
{
	SQLFunctionCachePtr fcache = (SQLFunctionCachePtr) DatumGetPointer(arg);
	execution_state *es;

	es = fcache->eslist;
	while (es)
	{
		/* 关闭任何仍在运行的执行状态 */
		if (es->status == F_EXEC_RUN)
		{
			/* 为任何被调用的函数重新建立活动快照 */
			if (!fcache->func->readonly_func)
				PushActiveSnapshot(es->qd->snapshot);

			postquel_end(es, fcache);

			if (!fcache->func->readonly_func)
				PopActiveSnapshot();
		}
		es = es->next;
	}
	fcache->eslist = NULL;

	/* 如果有 tuplestore 则释放它 */
	if (fcache->tstore)
		tuplestore_end(fcache->tstore);
	fcache->tstore = NULL;

	/* 如果有 CachedPlan 则释放它 */
	if (fcache->cplan)
		ReleaseCachedPlan(fcache->cplan, fcache->cowner);
	fcache->cplan = NULL;

	/* execUtils 会注销该回调... */
	fcache->shutdown_reg = false;
}

/*
 * MemoryContext 回调函数
 *
 * 我们在包含 SQLFunctionCache 结构体的内存上下文中注册此回调。当该内存
 * 上下文被重置或删除时，我们释放缓存对长生命周期哈希条目持有的引用计数
 * （如有）。注意，即使在错误中止期间也会执行此操作。
 */
static void
RemoveSQLFunctionCache(void *arg)
{
	SQLFunctionCache *fcache = (SQLFunctionCache *) arg;

	/* 释放对 SQLFunctionHashEntry 的引用计数 */
	if (fcache->func != NULL)
	{
		Assert(fcache->func->cfunc.use_count > 0);
		fcache->func->cfunc.use_count--;
		/* 这应该没有必要，但为保险起见还是置空： */
		fcache->func = NULL;
	}
}

/*
 * check_sql_fn_statements
 *
 * 检查 SQL 函数中的语句。如果存在任何不可接受的内容，则报错退出。
 */
void
check_sql_fn_statements(List *queryTreeLists)
{
	ListCell   *lc;

	/* 传入的是 Query 子列表的列表 */
	foreach(lc, queryTreeLists)
	{
		List	   *sublist = lfirst_node(List, lc);

		check_sql_fn_statement(sublist);
	}
}

/*
 * 同上，针对单个 Query 子列表。
 */
static void
check_sql_fn_statement(List *queryTreeList)
{
	ListCell   *lc;

	foreach(lc, queryTreeList)
	{
		Query	   *query = lfirst_node(Query, lc);

		/*
		 * 禁止调用带输出参数的过程。当前实现会直接丢弃输出值，除非该语句是最后
		 * 一条。按照 SQL 标准，我们应当按名称为输出值赋值。此处禁止这种用法，
		 * 为未来改进保留空间。
		 */
		if (query->commandType == CMD_UTILITY &&
			IsA(query->utilityStmt, CallStmt))
		{
			CallStmt   *stmt = (CallStmt *) query->utilityStmt;

			if (stmt->outargs != NIL)
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
						 errmsg("calling procedures with output arguments is not supported in SQL functions")));
		}
	}
}

/*
 * check_sql_fn_retval()
 * 		检查 SQL 语法解析树列表的列表的返回值。
 *
 * SQL 函数的返回值是该函数中最后一个 canSetTag 查询返回的值。我们在此处
 * 执行一些临时的类型检查和强制转换，以确保函数返回其应返回的类型。注意，
 * 我们实际上可能会修改最后一条查询以使其匹配！
 *
 * 如果 SQL 函数返回其最终语句的整行元组结果，此函数返回 true；如果仅
 * 返回该语句的第一列结果，则返回 false。如果最终语句返回的类型完全不
 * 正确，则会抛出错误。
 *
 * 注意，由于我们允许 "SELECT rowtype_expression"，因此即使声明的函数
 * 返回类型是行类型，结果也可能是 false。
 *
 * 对于多态函数，传入的 rettype 必须是该函数实际解析后的输出类型。（这
 * 意味着我们无法在定义多态函数期间检查其类型。）如果确实看到多态
 * rettype，我们将抛出错误，说明它不是受支持的 rettype。
 *
 * 如果函数返回复合类型，传入的 rettupdesc 应当描述预期的输出。如果
 * rettupdesc 为 NULL，我们无法验证输出是否匹配；这只应发生在
 * fmgr_sql_validator() 中，或者当函数返回 RECORD 且调用方实际上并不
 * 关心具体是哪种复合类型时。
 *
 * （通常，rettype 和 rettupdesc 由 get_call_result_type 或其同族函数计算。）
 *
 * 除了强制转换各个输出列外，我们还可以修改输出，为 rettupdesc 中出现的
 * 任何已删除列包含虚拟 NULL 列。这仅在调用方要求时才会执行。
 */
bool
check_sql_fn_retval(List *queryTreeLists,
					Oid rettype, TupleDesc rettupdesc,
					char prokind,
					bool insertDroppedCols)
{
	List	   *queryTreeList;

	/*
	 * 我们只考虑最后一个 Query 节点子列表，这样只有最后一条原始语句才有资格
	 * 产生结果。这是相对于 v18 之前版本的变更；以前的版本会回退到最后一个
	 * 包含 canSetTag 查询的语句，从而忽略末尾任何被重写为 DO INSTEAD NOTHING
	 * 的语句。那种行为没有文档记录，也没有充分理由，只是早期编码的遗留产物。
	 *
	 * 如果函数体完全为空，则按最后一条查询被重写为空来处理。
	 */
	if (queryTreeLists != NIL)
		queryTreeList = llast_node(List, queryTreeLists);
	else
		queryTreeList = NIL;

	return check_sql_stmt_retval(queryTreeList,
								 rettype, rettupdesc,
								 prokind, insertDroppedCols);
}

/*
 * 与 check_sql_fn_retval 类似，但只传入最后一条查询重写后的查询列表。
 */
static bool
check_sql_stmt_retval(List *queryTreeList,
					  Oid rettype, TupleDesc rettupdesc,
					  char prokind, bool insertDroppedCols)
{
	bool		is_tuple_result = false;
	Query	   *parse;
	ListCell   *parse_cell;
	List	   *tlist;
	int			tlistlen;
	bool		tlist_is_modifiable;
	char		fn_typtype;
	List	   *upper_tlist = NIL;
	bool		upper_tlist_nontrivial = false;
	ListCell   *lc;

	/*
	 * 如果它被声明为返回 VOID，我们就不管函数里面有什么。（这也一并处理了
	 * 没有输出参数的过程。）
	 */
	if (rettype == VOIDOID)
		return false;

	/*
	 * 在 Query 节点列表中查找最后一个 canSetTag 查询。这不一定是最后一个语法
	 * 解析树，因为规则重写可能会在用户所写内容之后插入查询。
	 */
	parse = NULL;
	parse_cell = NULL;
	foreach(lc, queryTreeList)
	{
		Query	   *q = lfirst_node(Query, lc);

		if (q->canSetTag)
		{
			parse = q;
			parse_cell = lc;
		}
	}

	/*
	 * 如果它是普通 SELECT，则返回目标列表所指的内容。否则，如果它是带
	 * RETURNING 的 INSERT/UPDATE/DELETE/MERGE，则返回 RETURNING 的内容。
	 * 否则，函数返回类型必须为 VOID。
	 *
	 * 注意：最终是否要用 QueryReturnsTuples 替换此测试？不过我们需要更通用
	 * 的确定输出类型的方法。另外，将 FETCH 或 EXECUTE 视为返回可确定行类型
	 * 似乎过于危险，因为它们依赖于生命周期相对较短的实体。
	 */
	if (parse &&
		parse->commandType == CMD_SELECT)
	{
		tlist = parse->targetList;
		/* 除非是集合操作查询中的虚拟 tlist，否则 tlist 可修改 */
		tlist_is_modifiable = (parse->setOperations == NULL);
	}
	else if (parse &&
			 (parse->commandType == CMD_INSERT ||
			  parse->commandType == CMD_UPDATE ||
			  parse->commandType == CMD_DELETE ||
			  parse->commandType == CMD_MERGE) &&
			 parse->returningList)
	{
		tlist = parse->returningList;
		/* returningList 始终可以修改 */
		tlist_is_modifiable = true;
	}
	else
	{
		/* 最后一条语句是实用命令，或者它被重写为空 */
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
				 errmsg("return type mismatch in function declared to return %s",
						format_type_be(rettype)),
				 errdetail("Function's final statement must be SELECT or INSERT/UPDATE/DELETE/MERGE RETURNING.")));
		return false;			/* 让编译器保持安静 */
	}

	/*
	 * 好了，检查目标列表返回的内容是否与声明的类型匹配，必要时进行修改。如果
	 * 可能，我们将任何强制转换步骤直接插入最终语句的目标列表中。不过，这可
	 * 能会冒改变语句语义的风险——例如，我们不能安全地改变分组列的输出类型。
	 * 在这种情况下，我们通过插入额外一层实际上仅执行投影的 Query 来处理强制
	 * 转换。
	 */

	/*
	 * 统计结果目标列表中的非 junk 条目数。
	 */
	tlistlen = ExecCleanTargetListLength(tlist);

	fn_typtype = get_typtype(rettype);

	if (fn_typtype == TYPTYPE_BASE ||
		fn_typtype == TYPTYPE_DOMAIN ||
		fn_typtype == TYPTYPE_ENUM ||
		fn_typtype == TYPTYPE_RANGE ||
		fn_typtype == TYPTYPE_MULTIRANGE)
	{
		/*
		 * 对于标量类型返回，目标列表必须恰好有一个非 junk 条目，且其类型必须可
		 * 强制转换为 rettype。
		 */
		TargetEntry *tle;

		if (tlistlen != 1)
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
					 errmsg("return type mismatch in function declared to return %s",
							format_type_be(rettype)),
					 errdetail("Final statement must return exactly one column.")));

		/* 此处我们假设 tlist 中非 junk TLE 必须位于最前面 */
		tle = (TargetEntry *) linitial(tlist);
		Assert(!tle->resjunk);

		if (!coerce_fn_result_column(tle, rettype, -1,
									 tlist_is_modifiable,
									 &upper_tlist,
									 &upper_tlist_nontrivial))
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
					 errmsg("return type mismatch in function declared to return %s",
							format_type_be(rettype)),
					 errdetail("Actual return type is %s.",
							   format_type_be(exprType((Node *) tle->expr)))));
	}
	else if (fn_typtype == TYPTYPE_COMPOSITE || rettype == RECORDOID)
	{
		/*
		 * 返回行类型。
		 *
		 * 注意，我们不会将基于复合类型的域（domain over composite）视为 "rowtype"
		 * 返回类型；它会走上面的标量分支。这是因为我们只提供逐列的隐式类型转换，
		 * 不会转换完整的记录结果。因此，产生基于复合类型的域结果的唯一方式是将
		 * 其作为显式单列结果来计算。下面紧接着的单复合列代码路径本可以处理此类
		 * 情况，但不会被执行到。
		 */
		int			tupnatts;	/* 元组中的物理列数 */
		int			tuplogcols; /* 元组中未删除列的数量 */
		int			colindex;	/* 物理列索引 */

		/*
		 * 如果目标列表只有一个非 junk 条目，且该表达式具有或可强制转换为声明的
		 * 返回类型，则将其作为结果。这允许例如 'SELECT func2()' 这样的写法，其中
		 * func2 与调用它的函数具有相同的复合返回类型。这一规定带来了一定歧义——
		 * 也许该表达式本意是复合结果的唯一字段——但只要我们不热衷于发明从标量到
		 * 复合类型的强制转换，它的效果就足够好。
		 *
		 * XXX 注意，如果 rettype 是 RECORD 而表达式是命名复合类型（反之亦然），
		 * 无论记录类型是否真正匹配，此强制转换都会成功。目前我们依赖运行时类型
		 * 检查来捕获任何差异，但如果能在解析时做得更好会更好。
		 *
		 * 然而，对于过程我们绝对不得这样做。带有输出参数的过程其 rettype 为
		 * RECORD，而且 CALL 代码期望获得与输出参数列表对应的结果，即使只有一个
		 * 复合类型参数也是如此。
		 */
		if (tlistlen == 1 && prokind != PROKIND_PROCEDURE)
		{
			TargetEntry *tle = (TargetEntry *) linitial(tlist);

			Assert(!tle->resjunk);
			if (coerce_fn_result_column(tle, rettype, -1,
										tlist_is_modifiable,
										&upper_tlist,
										&upper_tlist_nontrivial))
			{
				/* 注意我们没有设置 is_tuple_result */
				goto tlist_coercion_finished;
			}
		}

		/*
		 * 如果调用方没有提供预期的 tupdesc，我们无法进行任何进一步检查。假设
		 * 我们返回的是整行元组。
		 */
		if (rettupdesc == NULL)
			return true;

		/*
		 * 验证目标列表是否与返回元组类型匹配。我们扫描非 resjunk 列，并在必要时
		 * 对其进行强制转换以匹配未删除属性的数据类型。对于已删除属性，如果调用
		 * 方有此要求，则插入 NULL 结果列。
		 */
		tupnatts = rettupdesc->natts;
		tuplogcols = 0;			/* 我们将在遍历过程中统计未删除列 */
		colindex = 0;

		foreach(lc, tlist)
		{
			TargetEntry *tle = (TargetEntry *) lfirst(lc);
			Form_pg_attribute attr;

			/* resjunk 列可以直接忽略 */
			if (tle->resjunk)
				continue;

			do
			{
				colindex++;
				if (colindex > tupnatts)
					ereport(ERROR,
							(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
							 errmsg("return type mismatch in function declared to return %s",
									format_type_be(rettype)),
							 errdetail("Final statement returns too many columns.")));
				attr = TupleDescAttr(rettupdesc, colindex - 1);
				if (attr->attisdropped && insertDroppedCols)
				{
					Expr	   *null_expr;

					/* 我们插入的 NULL 的类型并不重要 */
					null_expr = (Expr *) makeConst(INT4OID,
												   -1,
												   InvalidOid,
												   sizeof(int32),
												   (Datum) 0,
												   true,	/* isnull */
												   true /* byval */ );
					upper_tlist = lappend(upper_tlist,
										  makeTargetEntry(null_expr,
														  list_length(upper_tlist) + 1,
														  NULL,
														  false));
					upper_tlist_nontrivial = true;
				}
			} while (attr->attisdropped);
			tuplogcols++;

			if (!coerce_fn_result_column(tle,
										 attr->atttypid, attr->atttypmod,
										 tlist_is_modifiable,
										 &upper_tlist,
										 &upper_tlist_nontrivial))
				ereport(ERROR,
						(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
						 errmsg("return type mismatch in function declared to return %s",
								format_type_be(rettype)),
						 errdetail("Final statement returns %s instead of %s at column %d.",
								   format_type_be(exprType((Node *) tle->expr)),
								   format_type_be(attr->atttypid),
								   tuplogcols)));
		}

		/* rettupdesc 中剩余的列最好全部已被删除 */
		for (colindex++; colindex <= tupnatts; colindex++)
		{
			if (!TupleDescCompactAttr(rettupdesc, colindex - 1)->attisdropped)
				ereport(ERROR,
						(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
						 errmsg("return type mismatch in function declared to return %s",
								format_type_be(rettype)),
						 errdetail("Final statement returns too few columns.")));
			if (insertDroppedCols)
			{
				Expr	   *null_expr;

				/* 我们插入的 NULL 的类型并不重要 */
				null_expr = (Expr *) makeConst(INT4OID,
											   -1,
											   InvalidOid,
											   sizeof(int32),
											   (Datum) 0,
											   true,	/* isnull */
											   true /* byval */ );
				upper_tlist = lappend(upper_tlist,
									  makeTargetEntry(null_expr,
													  list_length(upper_tlist) + 1,
													  NULL,
													  false));
				upper_tlist_nontrivial = true;
			}
		}

		/* 报告我们正在返回整行元组结果 */
		is_tuple_result = true;
	}
	else
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
				 errmsg("return type %s is not supported for SQL functions",
						format_type_be(rettype))));

tlist_coercion_finished:

	/*
	 * 如有必要，通过注入额外一层仅执行投影的 Query 来修改最终 Query。（对
	 * 非 SELECT 查询这样做会很可疑，但我们从不需要那样做；RETURNING 列表
	 * 始终可以原地修改。）
	 */
	if (upper_tlist_nontrivial)
	{
		Query	   *newquery;
		List	   *colnames;
		RangeTblEntry *rte;
		RangeTblRef *rtr;

		Assert(parse->commandType == CMD_SELECT);

		/* 上层 Query 结构体的绝大部分可以保持为零/NULL */
		newquery = makeNode(Query);
		newquery->commandType = CMD_SELECT;
		newquery->querySource = parse->querySource;
		newquery->canSetTag = true;
		newquery->targetList = upper_tlist;

		/* 我们需要为子查询 RTE 提供一个还算合理的 colnames 列表 */
		colnames = NIL;
		foreach(lc, parse->targetList)
		{
			TargetEntry *tle = (TargetEntry *) lfirst(lc);

			if (tle->resjunk)
				continue;
			colnames = lappend(colnames,
							   makeString(tle->resname ? tle->resname : ""));
		}

		/* 为子查询构建合适的 RTE */
		rte = makeNode(RangeTblEntry);
		rte->rtekind = RTE_SUBQUERY;
		rte->subquery = parse;
		rte->eref = makeAlias("unnamed_subquery", colnames);
		rte->lateral = false;
		rte->inh = false;
		rte->inFromCl = true;
		newquery->rtable = list_make1(rte);

		rtr = makeNode(RangeTblRef);
		rtr->rtindex = 1;
		newquery->jointree = makeFromExpr(list_make1(rtr), NULL);

		/*
		 * 如果原始查询启用了行级安全，确保新查询也标记为启用了行级安全。
		 */
		newquery->hasRowSecurity = parse->hasRowSecurity;

		/* 在查询列表的正确元素中替换原始查询 */
		lfirst(parse_cell) = newquery;
	}

	return is_tuple_result;
}

/*
 * 为 check_sql_fn_retval 处理一个函数结果列
 *
 * 将输出值强制转换为所需的类型/typmod，并为此向 *upper_tlist 添加一列。
 * 如果我们添加了不只是 Var 的上层 tlist 项，则将 *upper_tlist_nontrivial
 * 设为 true。
 *
 * 如果没问题则返回 true，如果无法强制转换为所需类型则返回 false（此时未做
 * 任何修改）
 */
static bool
coerce_fn_result_column(TargetEntry *src_tle,
						Oid res_type,
						int32 res_typmod,
						bool tlist_is_modifiable,
						List **upper_tlist,
						bool *upper_tlist_nontrivial)
{
	TargetEntry *new_tle;
	Expr	   *new_tle_expr;
	Node	   *cast_result;

	/*
	 * 如果 TLE 带有 sortgroupref 标记，不要修改它，因为它很可能被 ORDER BY、
	 * DISTINCT 等引用，改变其类型会破坏查询语义。否则，除非查询整体上对此
	 * 存在问题，否则原地修改是安全的。
	 */
	if (tlist_is_modifiable && src_tle->ressortgroupref == 0)
	{
		/* 如有必要，可以原地修改 src_tle */
		cast_result = coerce_to_target_type(NULL,
											(Node *) src_tle->expr,
											exprType((Node *) src_tle->expr),
											res_type, res_typmod,
											COERCION_ASSIGNMENT,
											COERCE_IMPLICIT_CAST,
											-1);
		if (cast_result == NULL)
			return false;
		assign_expr_collations(NULL, cast_result);
		src_tle->expr = (Expr *) cast_result;
		/* 创建一个引用（可能已修改的）TLE 的 Var */
		new_tle_expr = (Expr *) makeVarFromTargetEntry(1, src_tle);
	}
	else
	{
		/* 任何类型转换都必须发生在上层 tlist 中 */
		Var		   *var = makeVarFromTargetEntry(1, src_tle);

		cast_result = coerce_to_target_type(NULL,
											(Node *) var,
											var->vartype,
											res_type, res_typmod,
											COERCION_ASSIGNMENT,
											COERCE_IMPLICIT_CAST,
											-1);
		if (cast_result == NULL)
			return false;
		assign_expr_collations(NULL, cast_result);
		/* 强制转换实际上起作用了吗？ */
		if (cast_result != (Node *) var)
			*upper_tlist_nontrivial = true;
		new_tle_expr = (Expr *) cast_result;
	}
	new_tle = makeTargetEntry(new_tle_expr,
							  list_length(*upper_tlist) + 1,
							  src_tle->resname, false);
	*upper_tlist = lappend(*upper_tlist, new_tle);
	return true;
}

/*
 * 在给定的已解析并重写的 Query 列表中，提取最后一个 canSetTag 查询的目标
 * 列表。如果不存在则返回 NIL。
 */
static List *
get_sql_fn_result_tlist(List *queryTreeList)
{
	Query	   *parse = NULL;
	ListCell   *lc;

	foreach(lc, queryTreeList)
	{
		Query	   *q = lfirst_node(Query, lc);

		if (q->canSetTag)
			parse = q;
	}
	if (parse &&
		parse->commandType == CMD_SELECT)
		return parse->targetList;
	else if (parse &&
			 (parse->commandType == CMD_INSERT ||
			  parse->commandType == CMD_UPDATE ||
			  parse->commandType == CMD_DELETE ||
			  parse->commandType == CMD_MERGE) &&
			 parse->returningList)
		return parse->returningList;
	else
		return NIL;
}


/*
 * CreateSQLFunctionDestReceiver -- 创建一个合适的 DestReceiver 对象
 */
DestReceiver *
CreateSQLFunctionDestReceiver(void)
{
	DR_sqlfunction *self = palloc0_object(DR_sqlfunction);

	self->pub.receiveSlot = sqlfunction_receive;
	self->pub.rStartup = sqlfunction_startup;
	self->pub.rShutdown = sqlfunction_shutdown;
	self->pub.rDestroy = sqlfunction_destroy;
	self->pub.mydest = DestSQLFunction;

	/* 私有字段将由 postquel_start 设置 */

	return (DestReceiver *) self;
}

/*
 * sqlfunction_startup --- 执行器启动
 */
static void
sqlfunction_startup(DestReceiver *self, int operation, TupleDesc typeinfo)
{
	/* 空操作 */
}

/*
 * sqlfunction_receive --- 接收一个元组
 */
static bool
sqlfunction_receive(TupleTableSlot *slot, DestReceiver *self)
{
	DR_sqlfunction *myState = (DR_sqlfunction *) self;

	if (myState->tstore)
	{
		/* 我们正在将集合结果的全部元组收集到 tuplestore 中 */

		/* 按需过滤元组 */
		slot = ExecFilterJunk(myState->filter, slot);

		/* 将过滤后的元组存入 tuplestore */
		tuplestore_puttupleslot(myState->tstore, slot);
	}
	else
	{
		/*
		 * 我们只需要第一个元组，它将保存在 junkfilter 的结果槽中。忽略任何后续
		 * 传入的元组。
		 */
		if (TTS_EMPTY(myState->filter->jf_resultSlot))
		{
			/* 按需过滤元组 */
			slot = ExecFilterJunk(myState->filter, slot);
			Assert(slot == myState->filter->jf_resultSlot);

			/* 物化该槽，使其保留按引用传递的值 */
			ExecMaterializeSlot(slot);
		}
	}

	return true;
}

/*
 * sqlfunction_shutdown --- 执行器结束
 */
static void
sqlfunction_shutdown(DestReceiver *self)
{
	/* 空操作 */
}

/*
 * sqlfunction_destroy --- 释放 DestReceiver 对象
 */
static void
sqlfunction_destroy(DestReceiver *self)
{
	pfree(self);
}
