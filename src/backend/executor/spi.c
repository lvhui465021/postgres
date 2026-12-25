/*-------------------------------------------------------------------------
 *
 * spi.c
 * 				服务器编程接口（SPI）
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/spi.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/htup_details.h"
#include "access/printtup.h"
#include "access/sysattr.h"
#include "access/xact.h"
#include "catalog/heap.h"
#include "catalog/pg_type.h"
#include "commands/trigger.h"
#include "executor/executor.h"
#include "executor/spi_priv.h"
#include "tcop/pquery.h"
#include "tcop/utility.h"
#include "utils/builtins.h"
#include "utils/datum.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"
#include "utils/rel.h"
#include "utils/snapmgr.h"
#include "utils/syscache.h"
#include "utils/tuplestore.h"
#include "utils/typcache.h"


/*
 * 这些全局变量是各种 SPI 函数 API 的一部分（这是一个糟糕的 API 选择，
 * 但现在改已经太晚了）。为了降低不同 SPI 调用者之间相互干扰的风险，
 * 我们在进入/退出 SPI 嵌套层级时保存并恢复它们。
 */
uint64		SPI_processed = 0;
SPITupleTable *SPI_tuptable = NULL;
int			SPI_result = 0;

static _SPI_connection *_SPI_stack = NULL;
static _SPI_connection *_SPI_current = NULL;
static int	_SPI_stack_depth = 0;	/* _SPI_stack 的已分配大小 */
static int	_SPI_connected = -1;	/* 当前栈索引 */

typedef struct SPICallbackArg
{
	const char *query;
	RawParseMode mode;
} SPICallbackArg;

static Portal SPI_cursor_open_internal(const char *name, SPIPlanPtr plan,
									   ParamListInfo paramLI, bool read_only);

static void _SPI_prepare_plan(const char *src, SPIPlanPtr plan);

static void _SPI_prepare_oneshot_plan(const char *src, SPIPlanPtr plan);

static int	_SPI_execute_plan(SPIPlanPtr plan, const SPIExecuteOptions *options,
							  Snapshot snapshot, Snapshot crosscheck_snapshot,
							  bool fire_triggers);

static ParamListInfo _SPI_convert_params(int nargs, Oid *argtypes,
										 const Datum *Values, const char *Nulls);

static int	_SPI_pquery(QueryDesc *queryDesc, bool fire_triggers, uint64 tcount);

static void _SPI_error_callback(void *arg);

static void _SPI_cursor_operation(Portal portal,
								  FetchDirection direction, long count,
								  DestReceiver *dest);

static SPIPlanPtr _SPI_make_plan_non_temp(SPIPlanPtr plan);
static SPIPlanPtr _SPI_save_plan(SPIPlanPtr plan);

static int	_SPI_begin_call(bool use_exec);
static int	_SPI_end_call(bool use_exec);
static MemoryContext _SPI_execmem(void);
static MemoryContext _SPI_procmem(void);
static bool _SPI_checktuples(void);


/* =================== 接口函数 =================== */

int
SPI_connect(void)
{
	return SPI_connect_ext(0);
}

int
SPI_connect_ext(int options)
{
	int			newdepth;

	/* 如有必要则扩大栈 */
	if (_SPI_stack == NULL)
	{
		if (_SPI_connected != -1 || _SPI_stack_depth != 0)
			elog(ERROR, "SPI stack corrupted");
		newdepth = 16;
		_SPI_stack = (_SPI_connection *)
			MemoryContextAlloc(TopMemoryContext,
							   newdepth * sizeof(_SPI_connection));
		_SPI_stack_depth = newdepth;
	}
	else
	{
		if (_SPI_stack_depth <= 0 || _SPI_stack_depth <= _SPI_connected)
			elog(ERROR, "SPI stack corrupted");
		if (_SPI_stack_depth == _SPI_connected + 1)
		{
			newdepth = _SPI_stack_depth * 2;
			_SPI_stack = (_SPI_connection *)
				repalloc(_SPI_stack,
						 newdepth * sizeof(_SPI_connection));
			_SPI_stack_depth = newdepth;
		}
	}

	/* 进入新的栈层级 */
	_SPI_connected++;
	Assert(_SPI_connected >= 0 && _SPI_connected < _SPI_stack_depth);

	_SPI_current = &(_SPI_stack[_SPI_connected]);
	_SPI_current->processed = 0;
	_SPI_current->tuptable = NULL;
	_SPI_current->execSubid = InvalidSubTransactionId;
	slist_init(&_SPI_current->tuptables);
	_SPI_current->procCxt = NULL;	/* 以防我们创建它们失败 */
	_SPI_current->execCxt = NULL;
	_SPI_current->connectSubid = GetCurrentSubTransactionId();
	_SPI_current->queryEnv = NULL;
	_SPI_current->atomic = (options & SPI_OPT_NONATOMIC ? false : true);
	_SPI_current->internal_xact = false;
	_SPI_current->outer_processed = SPI_processed;
	_SPI_current->outer_tuptable = SPI_tuptable;
	_SPI_current->outer_result = SPI_result;

	/*
	 * 为此过程创建内存上下文
	 *
	 * 在原子上下文（正常情况）中，我们使用 TopTransactionContext，
	 * 否则使用 PortalContext，以便它能跨越事务边界存活。
	 *
	 * XXX 在所有情况下都使用 PortalContext 作为父上下文可能会更好，
	 * 但我们可能并不处于 portal 内部（考虑延迟触发器执行）。或许
	 * CurTransactionContext 可以作为一个选项？目前这无关紧要，因为我们会在
	 * AtEOSubXact_SPI() 中显式清理；但也请参见 AtEOXact_SPI()。
	 */
	_SPI_current->procCxt = AllocSetContextCreate(_SPI_current->atomic ? TopTransactionContext : PortalContext,
												  "SPI Proc",
												  ALLOCSET_DEFAULT_SIZES);
	_SPI_current->execCxt = AllocSetContextCreate(_SPI_current->atomic ? TopTransactionContext : _SPI_current->procCxt,
												  "SPI Exec",
												  ALLOCSET_DEFAULT_SIZES);
	/* ... 并切换到该过程的上下文 */
	_SPI_current->savedcxt = MemoryContextSwitchTo(_SPI_current->procCxt);

	/*
	 * 重置 API 全局变量，使当前调用者不会意外依赖外层调用者的状态。
	 */
	SPI_processed = 0;
	SPI_tuptable = NULL;
	SPI_result = 0;

	return SPI_OK_CONNECT;
}

int
SPI_finish(void)
{
	int			res;

	res = _SPI_begin_call(false);	/* 只需检查我们是否已连接 */
	if (res < 0)
		return res;

	/* 恢复过程调用之前的内存上下文 */
	MemoryContextSwitchTo(_SPI_current->savedcxt);

	/* 释放过程调用中使用的内存（包括 tuptables） */
	MemoryContextDelete(_SPI_current->execCxt);
	_SPI_current->execCxt = NULL;
	MemoryContextDelete(_SPI_current->procCxt);
	_SPI_current->procCxt = NULL;

	/*
	 * 恢复外层 API 变量，尤其是 SPI_tuptable，它很可能指向一个
	 * 刚刚已删除的 tuptable
	 */
	SPI_processed = _SPI_current->outer_processed;
	SPI_tuptable = _SPI_current->outer_tuptable;
	SPI_result = _SPI_current->outer_result;

	/* 退出栈层级 */
	_SPI_connected--;
	if (_SPI_connected < 0)
		_SPI_current = NULL;
	else
		_SPI_current = &(_SPI_stack[_SPI_connected]);

	return SPI_OK_FINISH;
}

/*
 * SPI_start_transaction 是一个空操作，仅为向后兼容而保留。
 * SPI 调用者 *始终* 处于事务内部。
 */
void
SPI_start_transaction(void)
{
}

static void
_SPI_commit(bool chain)
{
	MemoryContext oldcontext = CurrentMemoryContext;
	SavedTransactionCharacteristics savetc;

	/*
	 * 如果我们处于不允许终止事务的上下文中，则报错。（注意：此处和
	 * _SPI_rollback 应当是唯一抛出 ERRCODE_INVALID_TRANSACTION_TERMINATION
	 * 的地方，以便调用者能够确切知道发生了什么。）
	 */
	if (_SPI_current->atomic)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_TRANSACTION_TERMINATION),
				 errmsg("invalid transaction termination")));

	/*
	 * 这一限制是建立在 SPI 之上的过程语言（PL）所要求的。它们使用子事务来
	 * 建立异常块，预期在出错时将整个块一起回滚。在这样的块中终止顶层事务会
	 * 违背这一设计。未来的 PL 实现可能对此有不同的想法，届时可能需要细化此
	 * 限制，或者将该检查从 SPI 移至 PL 中。不过请注意，下面的代码依赖当前
	 * 不处于子事务之中。
	 */
	if (IsSubTransaction())
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_TRANSACTION_TERMINATION),
				 errmsg("cannot commit while a subtransaction is active")));

	if (chain)
		SaveTransactionCharacteristics(&savetc);

	/* 捕获 COMMIT 期间发生的任何错误 */
	PG_TRY();
	{
		/* 保护当前 SPI 栈条目不被删除 */
		_SPI_current->internal_xact = true;

		/*
		 * 保持任何 PL 可能正在使用的已钉住的 portal。我们必须在更改事务状态之前
		 * 执行此操作，因为这会运行可能抛出错误的用户定义代码。
		 */
		HoldPinnedPortals();

		/* 释放与 portal 关联的快照 */
		ForgetPortalSnapshots();

		/* 执行实际操作 */
		CommitTransactionCommand();

		/* 立即开始一个新事务 */
		StartTransactionCommand();
		if (chain)
			RestoreTransactionCharacteristics(&savetc);

		MemoryContextSwitchTo(oldcontext);

		_SPI_current->internal_xact = false;
	}
	PG_CATCH();
	{
		ErrorData  *edata;

		/* 在调用者的上下文中保存错误信息 */
		MemoryContextSwitchTo(oldcontext);
		edata = CopyErrorData();
		FlushErrorState();

		/*
		 * 中止失败的事务。如果这也失败，我们只能继续向上传播错误...
		 * 我们对此无能为力。
		 */
		AbortCurrentTransaction();

		/* ... 并开始一个新事务 */
		StartTransactionCommand();
		if (chain)
			RestoreTransactionCharacteristics(&savetc);

		MemoryContextSwitchTo(oldcontext);

		_SPI_current->internal_xact = false;

		/* 现在我们已完成事务清理，重新抛出该错误 */
		ReThrowError(edata);
	}
	PG_END_TRY();
}

void
SPI_commit(void)
{
	_SPI_commit(false);
}

void
SPI_commit_and_chain(void)
{
	_SPI_commit(true);
}

static void
_SPI_rollback(bool chain)
{
	MemoryContext oldcontext = CurrentMemoryContext;
	SavedTransactionCharacteristics savetc;

	/* 参见 _SPI_commit() 中的注释 */
	if (_SPI_current->atomic)
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_TRANSACTION_TERMINATION),
				 errmsg("invalid transaction termination")));

	/* 参见 _SPI_commit() 中的注释 */
	if (IsSubTransaction())
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_TRANSACTION_TERMINATION),
				 errmsg("cannot roll back while a subtransaction is active")));

	if (chain)
		SaveTransactionCharacteristics(&savetc);

	/* 捕获 ROLLBACK 期间发生的任何错误 */
	PG_TRY();
	{
		/* 保护当前 SPI 栈条目不被删除 */
		_SPI_current->internal_xact = true;

		/*
		 * 保持任何 PL 可能正在使用的已钉住的 portal。我们必须在更改事务状态之前
		 * 执行此操作，因为这会运行可能抛出错误的用户定义代码，而且无论如何都无法
		 * 在已中止的事务中运行。
		 */
		HoldPinnedPortals();

		/* 释放与 portal 关联的快照 */
		ForgetPortalSnapshots();

		/* 执行实际操作 */
		AbortCurrentTransaction();

		/* 立即开始一个新事务 */
		StartTransactionCommand();
		if (chain)
			RestoreTransactionCharacteristics(&savetc);

		MemoryContextSwitchTo(oldcontext);

		_SPI_current->internal_xact = false;
	}
	PG_CATCH();
	{
		ErrorData  *edata;

		/* 在调用者的上下文中保存错误信息 */
		MemoryContextSwitchTo(oldcontext);
		edata = CopyErrorData();
		FlushErrorState();

		/*
		 * 再次尝试中止失败的事务。如果这也失败，我们只能继续向上传播错误...
		 * 我们对此无能为力。
		 */
		AbortCurrentTransaction();

		/* ... 并开始一个新事务 */
		StartTransactionCommand();
		if (chain)
			RestoreTransactionCharacteristics(&savetc);

		MemoryContextSwitchTo(oldcontext);

		_SPI_current->internal_xact = false;

		/* 现在我们已完成事务清理，重新抛出该错误 */
		ReThrowError(edata);
	}
	PG_END_TRY();
}

void
SPI_rollback(void)
{
	_SPI_rollback(false);
}

void
SPI_rollback_and_chain(void)
{
	_SPI_rollback(true);
}

/*
 * 在事务提交或中止时清理 SPI 状态。
 */
void
AtEOXact_SPI(bool isCommit)
{
	bool		found = false;

	/*
	 * 弹出栈条目，如果遇到标记为 internal_xact 的条目则停止
	 * （该条目属于 SPI_commit 或 SPI_rollback 的调用者）。
	 */
	while (_SPI_connected >= 0)
	{
		_SPI_connection *connection = &(_SPI_stack[_SPI_connected]);

		if (connection->internal_xact)
			break;

		found = true;

		/*
		 * 我们无需显式释放该过程的内存上下文，因为当其父上下文销毁时它们会自动
		 * 消失；参见 SPI_connect_ext 中的说明。
		 */

		/*
		 * 恢复外层全局变量并弹出栈条目。与 SPI_finish() 不同，我们不会冒着
		 * 切换到可能已经销毁的内存上下文的风险。
		 */
		SPI_processed = connection->outer_processed;
		SPI_tuptable = connection->outer_tuptable;
		SPI_result = connection->outer_result;

		_SPI_connected--;
		if (_SPI_connected < 0)
			_SPI_current = NULL;
		else
			_SPI_current = &(_SPI_stack[_SPI_connected]);
	}

	/* 我们应当仅在 ABORT 期间发现需要弹出的条目。 */
	if (found && isCommit)
		ereport(WARNING,
				(errcode(ERRCODE_WARNING),
				 errmsg("transaction left non-empty SPI stack"),
				 errhint("Check for missing \"SPI_finish\" calls.")));
}

/*
 * 在子事务提交或中止时清理 SPI 状态。
 *
 * 在提交期间，当前子事务不应遗留任何未关闭的条目；如果发现任何条目，
 * 我们发出警告。
 */
void
AtEOSubXact_SPI(bool isCommit, SubTransactionId mySubid)
{
	bool		found = false;

	while (_SPI_connected >= 0)
	{
		_SPI_connection *connection = &(_SPI_stack[_SPI_connected]);

		if (connection->connectSubid != mySubid)
			break;				/* 它下面也不可能有其他条目 */

		if (connection->internal_xact)
			break;

		found = true;

		/*
		 * 显式释放过程内存（参见 SPI_connect 中的说明）
		 */
		if (connection->execCxt)
		{
			MemoryContextDelete(connection->execCxt);
			connection->execCxt = NULL;
		}
		if (connection->procCxt)
		{
			MemoryContextDelete(connection->procCxt);
			connection->procCxt = NULL;
		}

		/*
		 * 恢复外层全局变量并弹出栈条目。与 SPI_finish() 不同，我们不会冒着
		 * 切换到可能已经销毁的内存上下文的风险。
		 */
		SPI_processed = connection->outer_processed;
		SPI_tuptable = connection->outer_tuptable;
		SPI_result = connection->outer_result;

		_SPI_connected--;
		if (_SPI_connected < 0)
			_SPI_current = NULL;
		else
			_SPI_current = &(_SPI_stack[_SPI_connected]);
	}

	if (found && isCommit)
		ereport(WARNING,
				(errcode(ERRCODE_WARNING),
				 errmsg("subtransaction left non-empty SPI stack"),
				 errhint("Check for missing \"SPI_finish\" calls.")));

	/*
	 * 如果正在中止子事务，且该子事务外围存在打开的 SPI 上下文，
	 * 则进行清理以防止内存泄漏。
	 */
	if (_SPI_current && !isCommit)
	{
		slist_mutable_iter siter;

		/*
		 * 如果当前执行器操作是在当前子事务内启动的，则丢弃执行器状态
		 * （实质上是强制执行 _SPI_end_call(true)）。
		 */
		if (_SPI_current->execSubid >= mySubid)
		{
			_SPI_current->execSubid = InvalidSubTransactionId;
			MemoryContextReset(_SPI_current->execCxt);
		}

		/* 丢弃在当前子事务内创建的任何元组表 */
		slist_foreach_modify(siter, &_SPI_current->tuptables)
		{
			SPITupleTable *tuptable;

			tuptable = slist_container(SPITupleTable, next, siter.cur);
			if (tuptable->subid >= mySubid)
			{
				/*
				 * 如果这里使用 SPI_freetuptable()，它对 tuptables 列表的内部搜索会使
				 * 该操作变成 O(N^2)。因此改为手动释放 tuptable。此处行为应当与
				 * SPI_freetuptable() 保持一致。
				 */
				slist_delete_current(&siter);
				if (tuptable == _SPI_current->tuptable)
					_SPI_current->tuptable = NULL;
				if (tuptable == SPI_tuptable)
					SPI_tuptable = NULL;
				MemoryContextDelete(tuptable->tuptabcxt);
			}
		}
	}
}

/*
 * 我们是否正在过程（即非原子 SPI 上下文）内部执行？
 */
bool
SPI_inside_nonatomic_context(void)
{
	if (_SPI_current == NULL)
		return false;			/* 完全不处于任何 SPI 上下文中 */
	/* 这些检查必须与 _SPI_commit 对原子性的判定保持一致： */
	if (_SPI_current->atomic)
		return false;			/* 它是原子的（即函数而非过程） */
	if (IsSubTransaction())
		return false;			/* 如果位于子事务内，则为原子的 */
	return true;
}


/* 解析、规划并执行查询字符串 */
int
SPI_execute(const char *src, bool read_only, long tcount)
{
	_SPI_plan	plan;
	SPIExecuteOptions options;
	int			res;

	if (src == NULL || tcount < 0)
		return SPI_ERROR_ARGUMENT;

	res = _SPI_begin_call(true);
	if (res < 0)
		return res;

	memset(&plan, 0, sizeof(_SPI_plan));
	plan.magic = _SPI_PLAN_MAGIC;
	plan.parse_mode = RAW_PARSE_DEFAULT;
	plan.cursor_options = CURSOR_OPT_PARALLEL_OK;

	_SPI_prepare_oneshot_plan(src, &plan);

	memset(&options, 0, sizeof(options));
	options.read_only = read_only;
	options.tcount = tcount;

	res = _SPI_execute_plan(&plan, &options,
							InvalidSnapshot, InvalidSnapshot,
							true);

	_SPI_end_call(true);
	return res;
}

/* SPI_execute 的已弃用版本 */
int
SPI_exec(const char *src, long tcount)
{
	return SPI_execute(src, false, tcount);
}

/* 使用可扩展选项解析、规划并执行查询字符串 */
int
SPI_execute_extended(const char *src,
					 const SPIExecuteOptions *options)
{
	int			res;
	_SPI_plan	plan;

	if (src == NULL || options == NULL)
		return SPI_ERROR_ARGUMENT;

	res = _SPI_begin_call(true);
	if (res < 0)
		return res;

	memset(&plan, 0, sizeof(_SPI_plan));
	plan.magic = _SPI_PLAN_MAGIC;
	plan.parse_mode = RAW_PARSE_DEFAULT;
	plan.cursor_options = CURSOR_OPT_PARALLEL_OK;
	if (options->params)
	{
		plan.parserSetup = options->params->parserSetup;
		plan.parserSetupArg = options->params->parserSetupArg;
	}

	_SPI_prepare_oneshot_plan(src, &plan);

	res = _SPI_execute_plan(&plan, options,
							InvalidSnapshot, InvalidSnapshot,
							true);

	_SPI_end_call(true);
	return res;
}

/* 执行先前已准备的计划 */
int
SPI_execute_plan(SPIPlanPtr plan, const Datum *Values, const char *Nulls,
				 bool read_only, long tcount)
{
	SPIExecuteOptions options;
	int			res;

	if (plan == NULL || plan->magic != _SPI_PLAN_MAGIC || tcount < 0)
		return SPI_ERROR_ARGUMENT;

	if (plan->nargs > 0 && Values == NULL)
		return SPI_ERROR_PARAM;

	res = _SPI_begin_call(true);
	if (res < 0)
		return res;

	memset(&options, 0, sizeof(options));
	options.params = _SPI_convert_params(plan->nargs, plan->argtypes,
										 Values, Nulls);
	options.read_only = read_only;
	options.tcount = tcount;

	res = _SPI_execute_plan(plan, &options,
							InvalidSnapshot, InvalidSnapshot,
							true);

	_SPI_end_call(true);
	return res;
}

/* SPI_execute_plan 的已弃用版本 */
int
SPI_execp(SPIPlanPtr plan, const Datum *Values, const char *Nulls, long tcount)
{
	return SPI_execute_plan(plan, Values, Nulls, false, tcount);
}

/* 执行先前已准备的计划 */
int
SPI_execute_plan_extended(SPIPlanPtr plan,
						  const SPIExecuteOptions *options)
{
	int			res;

	if (plan == NULL || plan->magic != _SPI_PLAN_MAGIC || options == NULL)
		return SPI_ERROR_ARGUMENT;

	res = _SPI_begin_call(true);
	if (res < 0)
		return res;

	res = _SPI_execute_plan(plan, options,
							InvalidSnapshot, InvalidSnapshot,
							true);

	_SPI_end_call(true);
	return res;
}

/* 执行先前已准备的计划 */
int
SPI_execute_plan_with_paramlist(SPIPlanPtr plan, ParamListInfo params,
								bool read_only, long tcount)
{
	SPIExecuteOptions options;
	int			res;

	if (plan == NULL || plan->magic != _SPI_PLAN_MAGIC || tcount < 0)
		return SPI_ERROR_ARGUMENT;

	res = _SPI_begin_call(true);
	if (res < 0)
		return res;

	memset(&options, 0, sizeof(options));
	options.params = params;
	options.read_only = read_only;
	options.tcount = tcount;

	res = _SPI_execute_plan(plan, &options,
							InvalidSnapshot, InvalidSnapshot,
							true);

	_SPI_end_call(true);
	return res;
}

/*
 * SPI_execute_snapshot -- 与 SPI_execute_plan 相同，但允许调用者精确指定
 * 要使用的快照，这些快照会在此处注册。此外，调用者还可以指定将 AFTER
 * 触发器作为外层查询的一部分排队，而不是在命令结束时立即触发。
 *
 * 目前 spi.sgml 中未记录此函数，因为它仅打算供 RI 触发器使用。
 *
 * 传入 snapshot == InvalidSnapshot 将选择正常行为，即为每个查询获取新快照。
 */
int
SPI_execute_snapshot(SPIPlanPtr plan,
					 const Datum *Values, const char *Nulls,
					 Snapshot snapshot, Snapshot crosscheck_snapshot,
					 bool read_only, bool fire_triggers, long tcount)
{
	SPIExecuteOptions options;
	int			res;

	if (plan == NULL || plan->magic != _SPI_PLAN_MAGIC || tcount < 0)
		return SPI_ERROR_ARGUMENT;

	if (plan->nargs > 0 && Values == NULL)
		return SPI_ERROR_PARAM;

	res = _SPI_begin_call(true);
	if (res < 0)
		return res;

	memset(&options, 0, sizeof(options));
	options.params = _SPI_convert_params(plan->nargs, plan->argtypes,
										 Values, Nulls);
	options.read_only = read_only;
	options.tcount = tcount;

	res = _SPI_execute_plan(plan, &options,
							snapshot, crosscheck_snapshot,
							fire_triggers);

	_SPI_end_call(true);
	return res;
}

/*
 * SPI_execute_with_args -- 使用提供的参数规划并执行查询
 *
 * 这在功能上等价于先调用 SPI_prepare 再调用 SPI_execute_plan。
 */
int
SPI_execute_with_args(const char *src,
					  int nargs, Oid *argtypes,
					  const Datum *Values, const char *Nulls,
					  bool read_only, long tcount)
{
	int			res;
	_SPI_plan	plan;
	ParamListInfo paramLI;
	SPIExecuteOptions options;

	if (src == NULL || nargs < 0 || tcount < 0)
		return SPI_ERROR_ARGUMENT;

	if (nargs > 0 && (argtypes == NULL || Values == NULL))
		return SPI_ERROR_PARAM;

	res = _SPI_begin_call(true);
	if (res < 0)
		return res;

	memset(&plan, 0, sizeof(_SPI_plan));
	plan.magic = _SPI_PLAN_MAGIC;
	plan.parse_mode = RAW_PARSE_DEFAULT;
	plan.cursor_options = CURSOR_OPT_PARALLEL_OK;
	plan.nargs = nargs;
	plan.argtypes = argtypes;
	plan.parserSetup = NULL;
	plan.parserSetupArg = NULL;

	paramLI = _SPI_convert_params(nargs, argtypes,
								  Values, Nulls);

	_SPI_prepare_oneshot_plan(src, &plan);

	memset(&options, 0, sizeof(options));
	options.params = paramLI;
	options.read_only = read_only;
	options.tcount = tcount;

	res = _SPI_execute_plan(&plan, &options,
							InvalidSnapshot, InvalidSnapshot,
							true);

	_SPI_end_call(true);
	return res;
}

SPIPlanPtr
SPI_prepare(const char *src, int nargs, Oid *argtypes)
{
	return SPI_prepare_cursor(src, nargs, argtypes, 0);
}

SPIPlanPtr
SPI_prepare_cursor(const char *src, int nargs, Oid *argtypes,
				   int cursorOptions)
{
	_SPI_plan	plan;
	SPIPlanPtr	result;

	if (src == NULL || nargs < 0 || (nargs > 0 && argtypes == NULL))
	{
		SPI_result = SPI_ERROR_ARGUMENT;
		return NULL;
	}

	SPI_result = _SPI_begin_call(true);
	if (SPI_result < 0)
		return NULL;

	memset(&plan, 0, sizeof(_SPI_plan));
	plan.magic = _SPI_PLAN_MAGIC;
	plan.parse_mode = RAW_PARSE_DEFAULT;
	plan.cursor_options = cursorOptions;
	plan.nargs = nargs;
	plan.argtypes = argtypes;
	plan.parserSetup = NULL;
	plan.parserSetupArg = NULL;

	_SPI_prepare_plan(src, &plan);

	/* 将计划复制到过程上下文 */
	result = _SPI_make_plan_non_temp(&plan);

	_SPI_end_call(true);

	return result;
}

SPIPlanPtr
SPI_prepare_extended(const char *src,
					 const SPIPrepareOptions *options)
{
	_SPI_plan	plan;
	SPIPlanPtr	result;

	if (src == NULL || options == NULL)
	{
		SPI_result = SPI_ERROR_ARGUMENT;
		return NULL;
	}

	SPI_result = _SPI_begin_call(true);
	if (SPI_result < 0)
		return NULL;

	memset(&plan, 0, sizeof(_SPI_plan));
	plan.magic = _SPI_PLAN_MAGIC;
	plan.parse_mode = options->parseMode;
	plan.cursor_options = options->cursorOptions;
	plan.nargs = 0;
	plan.argtypes = NULL;
	plan.parserSetup = options->parserSetup;
	plan.parserSetupArg = options->parserSetupArg;

	_SPI_prepare_plan(src, &plan);

	/* 将计划复制到过程上下文 */
	result = _SPI_make_plan_non_temp(&plan);

	_SPI_end_call(true);

	return result;
}

SPIPlanPtr
SPI_prepare_params(const char *src,
				   ParserSetupHook parserSetup,
				   void *parserSetupArg,
				   int cursorOptions)
{
	_SPI_plan	plan;
	SPIPlanPtr	result;

	if (src == NULL)
	{
		SPI_result = SPI_ERROR_ARGUMENT;
		return NULL;
	}

	SPI_result = _SPI_begin_call(true);
	if (SPI_result < 0)
		return NULL;

	memset(&plan, 0, sizeof(_SPI_plan));
	plan.magic = _SPI_PLAN_MAGIC;
	plan.parse_mode = RAW_PARSE_DEFAULT;
	plan.cursor_options = cursorOptions;
	plan.nargs = 0;
	plan.argtypes = NULL;
	plan.parserSetup = parserSetup;
	plan.parserSetupArg = parserSetupArg;

	_SPI_prepare_plan(src, &plan);

	/* 将计划复制到过程上下文 */
	result = _SPI_make_plan_non_temp(&plan);

	_SPI_end_call(true);

	return result;
}

int
SPI_keepplan(SPIPlanPtr plan)
{
	ListCell   *lc;

	if (plan == NULL || plan->magic != _SPI_PLAN_MAGIC ||
		plan->saved || plan->oneshot)
		return SPI_ERROR_ARGUMENT;

	/*
	 * 将其标记为已保存，重新挂载到 CacheMemoryContext 下，并将所有组成
	 * CachedPlanSource 标记为已保存。该序列不会在中途失败，因此不存在长期
	 * 内存泄漏的风险。
	 */
	plan->saved = true;
	MemoryContextSetParent(plan->plancxt, CacheMemoryContext);

	foreach(lc, plan->plancache_list)
	{
		CachedPlanSource *plansource = (CachedPlanSource *) lfirst(lc);

		SaveCachedPlan(plansource);
	}

	return 0;
}

SPIPlanPtr
SPI_saveplan(SPIPlanPtr plan)
{
	SPIPlanPtr	newplan;

	if (plan == NULL || plan->magic != _SPI_PLAN_MAGIC)
	{
		SPI_result = SPI_ERROR_ARGUMENT;
		return NULL;
	}

	SPI_result = _SPI_begin_call(false);	/* 不要更改上下文 */
	if (SPI_result < 0)
		return NULL;

	newplan = _SPI_save_plan(plan);

	SPI_result = _SPI_end_call(false);

	return newplan;
}

int
SPI_freeplan(SPIPlanPtr plan)
{
	ListCell   *lc;

	if (plan == NULL || plan->magic != _SPI_PLAN_MAGIC)
		return SPI_ERROR_ARGUMENT;

	/* 释放 plancache 条目 */
	foreach(lc, plan->plancache_list)
	{
		CachedPlanSource *plansource = (CachedPlanSource *) lfirst(lc);

		DropCachedPlan(plansource);
	}

	/* 现在移除 _SPI_plan 及其 plancxt 中的附属数据 */
	MemoryContextDelete(plan->plancxt);

	return 0;
}

HeapTuple
SPI_copytuple(HeapTuple tuple)
{
	MemoryContext oldcxt;
	HeapTuple	ctuple;

	if (tuple == NULL)
	{
		SPI_result = SPI_ERROR_ARGUMENT;
		return NULL;
	}

	if (_SPI_current == NULL)
	{
		SPI_result = SPI_ERROR_UNCONNECTED;
		return NULL;
	}

	oldcxt = MemoryContextSwitchTo(_SPI_current->savedcxt);

	ctuple = heap_copytuple(tuple);

	MemoryContextSwitchTo(oldcxt);

	return ctuple;
}

HeapTupleHeader
SPI_returntuple(HeapTuple tuple, TupleDesc tupdesc)
{
	MemoryContext oldcxt;
	HeapTupleHeader dtup;

	if (tuple == NULL || tupdesc == NULL)
	{
		SPI_result = SPI_ERROR_ARGUMENT;
		return NULL;
	}

	if (_SPI_current == NULL)
	{
		SPI_result = SPI_ERROR_UNCONNECTED;
		return NULL;
	}

	/* 对于 RECORD 结果，确保已分配 typmod */
	if (tupdesc->tdtypeid == RECORDOID &&
		tupdesc->tdtypmod < 0)
		assign_record_type_typmod(tupdesc);

	oldcxt = MemoryContextSwitchTo(_SPI_current->savedcxt);

	dtup = DatumGetHeapTupleHeader(heap_copy_tuple_as_datum(tuple, tupdesc));

	MemoryContextSwitchTo(oldcxt);

	return dtup;
}

HeapTuple
SPI_modifytuple(Relation rel, HeapTuple tuple, int natts, int *attnum,
				const Datum *Values, const char *Nulls)
{
	MemoryContext oldcxt;
	HeapTuple	mtuple;
	int			numberOfAttributes;
	Datum	   *v;
	bool	   *n;
	int			i;

	if (rel == NULL || tuple == NULL || natts < 0 || attnum == NULL || Values == NULL)
	{
		SPI_result = SPI_ERROR_ARGUMENT;
		return NULL;
	}

	if (_SPI_current == NULL)
	{
		SPI_result = SPI_ERROR_UNCONNECTED;
		return NULL;
	}

	oldcxt = MemoryContextSwitchTo(_SPI_current->savedcxt);

	SPI_result = 0;

	numberOfAttributes = rel->rd_att->natts;
	v = palloc_array(Datum, numberOfAttributes);
	n = palloc_array(bool, numberOfAttributes);

	/* 获取旧的值和空值标记 */
	heap_deform_tuple(tuple, rel->rd_att, v, n);

	/* 替换值和空值标记 */
	for (i = 0; i < natts; i++)
	{
		if (attnum[i] <= 0 || attnum[i] > numberOfAttributes)
			break;
		v[attnum[i] - 1] = Values[i];
		n[attnum[i] - 1] = (Nulls && Nulls[i] == 'n');
	}

	if (i == natts)				/* *attnum 中无错误 */
	{
		mtuple = heap_form_tuple(rel->rd_att, v, n);

		/*
		 * copy the identification info of the old tuple: t_ctid, t_self, and
		 * OID (if any)
		 */
		mtuple->t_data->t_ctid = tuple->t_data->t_ctid;
		mtuple->t_self = tuple->t_self;
		mtuple->t_tableOid = tuple->t_tableOid;
	}
	else
	{
		mtuple = NULL;
		SPI_result = SPI_ERROR_NOATTRIBUTE;
	}

	pfree(v);
	pfree(n);

	MemoryContextSwitchTo(oldcxt);

	return mtuple;
}

int
SPI_fnumber(TupleDesc tupdesc, const char *fname)
{
	int			res;
	const FormData_pg_attribute *sysatt;

	for (res = 0; res < tupdesc->natts; res++)
	{
		Form_pg_attribute attr = TupleDescAttr(tupdesc, res);

		if (namestrcmp(&attr->attname, fname) == 0 &&
			!attr->attisdropped)
			return res + 1;
	}

	sysatt = SystemAttributeByName(fname);
	if (sysatt != NULL)
		return sysatt->attnum;

	/* SPI_ERROR_NOATTRIBUTE 不同于所有系统列编号 */
	return SPI_ERROR_NOATTRIBUTE;
}

char *
SPI_fname(TupleDesc tupdesc, int fnumber)
{
	const FormData_pg_attribute *att;

	SPI_result = 0;

	if (fnumber > tupdesc->natts || fnumber == 0 ||
		fnumber <= FirstLowInvalidHeapAttributeNumber)
	{
		SPI_result = SPI_ERROR_NOATTRIBUTE;
		return NULL;
	}

	if (fnumber > 0)
		att = TupleDescAttr(tupdesc, fnumber - 1);
	else
		att = SystemAttributeDefinition(fnumber);

	return pstrdup(NameStr(att->attname));
}

char *
SPI_getvalue(HeapTuple tuple, TupleDesc tupdesc, int fnumber)
{
	Datum		val;
	bool		isnull;
	Oid			typoid,
				foutoid;
	bool		typisvarlena;

	SPI_result = 0;

	if (fnumber > tupdesc->natts || fnumber == 0 ||
		fnumber <= FirstLowInvalidHeapAttributeNumber)
	{
		SPI_result = SPI_ERROR_NOATTRIBUTE;
		return NULL;
	}

	val = heap_getattr(tuple, fnumber, tupdesc, &isnull);
	if (isnull)
		return NULL;

	if (fnumber > 0)
		typoid = TupleDescAttr(tupdesc, fnumber - 1)->atttypid;
	else
		typoid = (SystemAttributeDefinition(fnumber))->atttypid;

	getTypeOutputInfo(typoid, &foutoid, &typisvarlena);

	return OidOutputFunctionCall(foutoid, val);
}

Datum
SPI_getbinval(HeapTuple tuple, TupleDesc tupdesc, int fnumber, bool *isnull)
{
	SPI_result = 0;

	if (fnumber > tupdesc->natts || fnumber == 0 ||
		fnumber <= FirstLowInvalidHeapAttributeNumber)
	{
		SPI_result = SPI_ERROR_NOATTRIBUTE;
		*isnull = true;
		return (Datum) 0;
	}

	return heap_getattr(tuple, fnumber, tupdesc, isnull);
}

char *
SPI_gettype(TupleDesc tupdesc, int fnumber)
{
	Oid			typoid;
	HeapTuple	typeTuple;
	char	   *result;

	SPI_result = 0;

	if (fnumber > tupdesc->natts || fnumber == 0 ||
		fnumber <= FirstLowInvalidHeapAttributeNumber)
	{
		SPI_result = SPI_ERROR_NOATTRIBUTE;
		return NULL;
	}

	if (fnumber > 0)
		typoid = TupleDescAttr(tupdesc, fnumber - 1)->atttypid;
	else
		typoid = (SystemAttributeDefinition(fnumber))->atttypid;

	typeTuple = SearchSysCache1(TYPEOID, ObjectIdGetDatum(typoid));

	if (!HeapTupleIsValid(typeTuple))
	{
		SPI_result = SPI_ERROR_TYPUNKNOWN;
		return NULL;
	}

	result = pstrdup(NameStr(((Form_pg_type) GETSTRUCT(typeTuple))->typname));
	ReleaseSysCache(typeTuple);
	return result;
}

/*
 * 获取列的数据类型 OID。
 *
 * 对于 typmod 和 typcollation 没有类似函数。极少数需要它们的调用者
 * 应当直接检查 TupleDesc。
 */
Oid
SPI_gettypeid(TupleDesc tupdesc, int fnumber)
{
	SPI_result = 0;

	if (fnumber > tupdesc->natts || fnumber == 0 ||
		fnumber <= FirstLowInvalidHeapAttributeNumber)
	{
		SPI_result = SPI_ERROR_NOATTRIBUTE;
		return InvalidOid;
	}

	if (fnumber > 0)
		return TupleDescAttr(tupdesc, fnumber - 1)->atttypid;
	else
		return (SystemAttributeDefinition(fnumber))->atttypid;
}

char *
SPI_getrelname(Relation rel)
{
	return pstrdup(RelationGetRelationName(rel));
}

char *
SPI_getnspname(Relation rel)
{
	return get_namespace_name(RelationGetNamespace(rel));
}

void *
SPI_palloc(Size size)
{
	if (_SPI_current == NULL)
		elog(ERROR, "SPI_palloc called while not connected to SPI");

	return MemoryContextAlloc(_SPI_current->savedcxt, size);
}

void *
SPI_repalloc(void *pointer, Size size)
{
	/* 不再需要担心内存块原本位于哪个上下文中... */
	return repalloc(pointer, size);
}

void
SPI_pfree(void *pointer)
{
	/* 不再需要担心内存块原本位于哪个上下文中... */
	pfree(pointer);
}

Datum
SPI_datumTransfer(Datum value, bool typByVal, int typLen)
{
	MemoryContext oldcxt;
	Datum		result;

	if (_SPI_current == NULL)
		elog(ERROR, "SPI_datumTransfer called while not connected to SPI");

	oldcxt = MemoryContextSwitchTo(_SPI_current->savedcxt);

	result = datumTransfer(value, typByVal, typLen);

	MemoryContextSwitchTo(oldcxt);

	return result;
}

void
SPI_freetuple(HeapTuple tuple)
{
	/* 不再需要担心元组原本位于哪个上下文中... */
	heap_freetuple(tuple);
}

void
SPI_freetuptable(SPITupleTable *tuptable)
{
	bool		found = false;

	/* 如果为 NULL 指针则忽略调用 */
	if (tuptable == NULL)
		return;

	/*
	 * 仅在最顶层的 SPI 上下文中搜索匹配的元组表。
	 */
	if (_SPI_current != NULL)
	{
		slist_mutable_iter siter;

		/* 在活动列表中查找 tuptable，然后将其移除 */
		slist_foreach_modify(siter, &_SPI_current->tuptables)
		{
			SPITupleTable *tt;

			tt = slist_container(SPITupleTable, next, siter.cur);
			if (tt == tuptable)
			{
				slist_delete_current(&siter);
				found = true;
				break;
			}
		}
	}

	/*
	 * 如果在最顶层的 SPI 上下文中未找到，则拒绝删除。
	 * 这主要是为了防止重复删除，但也可能防止其他错误。由于不删除 tuptable
	 * 最坏的后果只是暂时的内存泄漏，因此这里仅发出 WARNING。
	 */
	if (!found)
	{
		elog(WARNING, "attempt to delete invalid SPITupleTable %p", tuptable);
		return;
	}

	/* 为安全起见，重置可能指向 tuptable 的全局变量 */
	if (tuptable == _SPI_current->tuptable)
		_SPI_current->tuptable = NULL;
	if (tuptable == SPI_tuptable)
		SPI_tuptable = NULL;

	/* 释放属于 tuptable 的所有内存 */
	MemoryContextDelete(tuptable->tuptabcxt);
}


/*
 * SPI_cursor_open()
 *
 * 	将已准备的 SPI 计划打开为 portal
 */
Portal
SPI_cursor_open(const char *name, SPIPlanPtr plan,
				const Datum *Values, const char *Nulls,
				bool read_only)
{
	Portal		portal;
	ParamListInfo paramLI;

	/* 在调用者的上下文中构建临时的 ParamListInfo */
	paramLI = _SPI_convert_params(plan->nargs, plan->argtypes,
								  Values, Nulls);

	portal = SPI_cursor_open_internal(name, plan, paramLI, read_only);

	/* 已用完临时的 ParamListInfo */
	if (paramLI)
		pfree(paramLI);

	return portal;
}


/*
 * SPI_cursor_open_with_args()
 *
 * 解析并规划查询，然后将其打开为 portal。
 */
Portal
SPI_cursor_open_with_args(const char *name,
						  const char *src,
						  int nargs, Oid *argtypes,
						  const Datum *Values, const char *Nulls,
						  bool read_only, int cursorOptions)
{
	Portal		result;
	_SPI_plan	plan;
	ParamListInfo paramLI;

	if (src == NULL || nargs < 0)
		elog(ERROR, "SPI_cursor_open_with_args called with invalid arguments");

	if (nargs > 0 && (argtypes == NULL || Values == NULL))
		elog(ERROR, "SPI_cursor_open_with_args called with missing parameters");

	SPI_result = _SPI_begin_call(true);
	if (SPI_result < 0)
		elog(ERROR, "SPI_cursor_open_with_args called while not connected");

	memset(&plan, 0, sizeof(_SPI_plan));
	plan.magic = _SPI_PLAN_MAGIC;
	plan.parse_mode = RAW_PARSE_DEFAULT;
	plan.cursor_options = cursorOptions;
	plan.nargs = nargs;
	plan.argtypes = argtypes;
	plan.parserSetup = NULL;
	plan.parserSetupArg = NULL;

	/* 在执行器上下文中构建临时的 ParamListInfo */
	paramLI = _SPI_convert_params(nargs, argtypes,
								  Values, Nulls);

	_SPI_prepare_plan(src, &plan);

	/* 我们无需复制该计划；SPI_cursor_open_internal 会完成复制 */

	result = SPI_cursor_open_internal(name, &plan, paramLI, read_only);

	/* 并进行清理 */
	_SPI_end_call(true);

	return result;
}


/*
 * SPI_cursor_open_with_paramlist()
 *
 * 	与 SPI_cursor_open 相同，但参数（如果有）作为 ParamListInfo 传入，
 * 	从而支持动态确定参数集
 */
Portal
SPI_cursor_open_with_paramlist(const char *name, SPIPlanPtr plan,
							   ParamListInfo params, bool read_only)
{
	return SPI_cursor_open_internal(name, plan, params, read_only);
}

/* 解析查询并将其打开为游标 */
Portal
SPI_cursor_parse_open(const char *name,
					  const char *src,
					  const SPIParseOpenOptions *options)
{
	Portal		result;
	_SPI_plan	plan;

	if (src == NULL || options == NULL)
		elog(ERROR, "SPI_cursor_parse_open called with invalid arguments");

	SPI_result = _SPI_begin_call(true);
	if (SPI_result < 0)
		elog(ERROR, "SPI_cursor_parse_open called while not connected");

	memset(&plan, 0, sizeof(_SPI_plan));
	plan.magic = _SPI_PLAN_MAGIC;
	plan.parse_mode = RAW_PARSE_DEFAULT;
	plan.cursor_options = options->cursorOptions;
	if (options->params)
	{
		plan.parserSetup = options->params->parserSetup;
		plan.parserSetupArg = options->params->parserSetupArg;
	}

	_SPI_prepare_plan(src, &plan);

	/* 我们无需复制该计划；SPI_cursor_open_internal 会完成复制 */

	result = SPI_cursor_open_internal(name, &plan,
									  options->params, options->read_only);

	/* 并进行清理 */
	_SPI_end_call(true);

	return result;
}


/*
 * SPI_cursor_open_internal()
 *
 * 	SPI_cursor_open 各变体的公共代码
 */
static Portal
SPI_cursor_open_internal(const char *name, SPIPlanPtr plan,
						 ParamListInfo paramLI, bool read_only)
{
	CachedPlanSource *plansource;
	CachedPlan *cplan;
	List	   *stmt_list;
	char	   *query_string;
	Snapshot	snapshot;
	MemoryContext oldcontext;
	Portal		portal;
	SPICallbackArg spicallbackarg;
	ErrorContextCallback spierrcontext;

	/*
	 * 检查该计划是否属于 Portal 代码会特判为返回单个元组集的类型。
	 */
	if (!SPI_is_cursor_plan(plan))
	{
		/* 尽量给出友好的错误信息 */
		const char *cmdtag;

		if (list_length(plan->plancache_list) != 1)
			ereport(ERROR,
					(errcode(ERRCODE_INVALID_CURSOR_DEFINITION),
					 errmsg("cannot open multi-query plan as cursor")));
		plansource = (CachedPlanSource *) linitial(plan->plancache_list);
		/* 未能通过 SPI_is_cursor_plan() 的 SELECT 一定是 SELECT INTO */
		if (plansource->commandTag == CMDTAG_SELECT)
			cmdtag = "SELECT INTO";
		else
			cmdtag = GetCommandTagName(plansource->commandTag);
		ereport(ERROR,
				(errcode(ERRCODE_INVALID_CURSOR_DEFINITION),
		/* translator: %s is name of a SQL command, eg INSERT */
				 errmsg("cannot open %s query as cursor", cmdtag)));
	}

	Assert(list_length(plan->plancache_list) == 1);
	plansource = (CachedPlanSource *) linitial(plan->plancache_list);

	/* 压入 SPI 栈 */
	if (_SPI_begin_call(true) < 0)
		elog(ERROR, "SPI_cursor_open called while not connected");

	/* 重置 SPI 结果（注意我们故意不触碰 lastoid） */
	SPI_processed = 0;
	SPI_tuptable = NULL;
	_SPI_current->processed = 0;
	_SPI_current->tuptable = NULL;

	/* 创建 portal */
	if (name == NULL || name[0] == '\0')
	{
		/* 使用随机且不冲突的名称 */
		portal = CreateNewPortal();
	}
	else
	{
		/* 在此路径中，如果同名 portal 已存在则报错 */
		portal = CreatePortal(name, false, false);
	}

	/* 将计划的查询字符串复制到 portal 中 */
	query_string = MemoryContextStrdup(portal->portalContext,
									   plansource->query_string);

	/*
	 * 为 ereport() 设置错误回溯支持，以防 GetCachedPlan 抛出错误。
	 */
	spicallbackarg.query = plansource->query_string;
	spicallbackarg.mode = plan->parse_mode;
	spierrcontext.callback = _SPI_error_callback;
	spierrcontext.arg = &spicallbackarg;
	spierrcontext.previous = error_context_stack;
	error_context_stack = &spierrcontext;

	/*
	 * 注意：对于已保存的计划，在 GetCachedPlan 与 PortalDefineQuery 之间不得发生
	 * 任何失败；否则会导致我们的 plancache 引用计数泄漏。
	 */

	/* 如有需要则重新规划，并为 portal 递增计划引用计数 */
	cplan = GetCachedPlan(plansource, paramLI, NULL, _SPI_current->queryEnv);
	stmt_list = cplan->stmt_list;

	if (!plan->saved)
	{
		/*
		 * 我们不希望 portal 依赖未保存的 CachedPlanSource，因此必须将计划复制到
		 * portal 的上下文中。此处出错会导致我们对计划的引用计数泄漏，但这无关紧要，
		 * 因为该计划未保存，本来就是临时的。
		 */
		oldcontext = MemoryContextSwitchTo(portal->portalContext);
		stmt_list = copyObject(stmt_list);
		MemoryContextSwitchTo(oldcontext);
		ReleaseCachedPlan(cplan, NULL);
		cplan = NULL;			/* portal 不应依赖 cplan */
	}

	/*
	 * 设置 portal。
	 */
	PortalDefineQuery(portal,
					  NULL,		/* 无语句名称 */
					  query_string,
					  plansource->commandTag,
					  stmt_list,
					  cplan);

	/*
	 * 设置 portal 选项。默认 SCROLL 类型的选择方式与 PerformCursorOpen 相同。
	 */
	portal->cursorOptions = plan->cursor_options;
	if (!(portal->cursorOptions & (CURSOR_OPT_SCROLL | CURSOR_OPT_NO_SCROLL)))
	{
		if (list_length(stmt_list) == 1 &&
			linitial_node(PlannedStmt, stmt_list)->commandType != CMD_UTILITY &&
			linitial_node(PlannedStmt, stmt_list)->rowMarks == NIL &&
			ExecSupportsBackwardScan(linitial_node(PlannedStmt, stmt_list)->planTree))
			portal->cursorOptions |= CURSOR_OPT_SCROLL;
		else
			portal->cursorOptions |= CURSOR_OPT_NO_SCROLL;
	}

	/*
	 * 禁止在 SELECT FOR UPDATE 上使用 SCROLL。这与 transformDeclareCursorStmt
	 * 中的检查并不重复，因为游标选项可能并未经过那里。
	 */
	if (portal->cursorOptions & CURSOR_OPT_SCROLL)
	{
		if (list_length(stmt_list) == 1 &&
			linitial_node(PlannedStmt, stmt_list)->commandType != CMD_UTILITY &&
			linitial_node(PlannedStmt, stmt_list)->rowMarks != NIL)
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
					 errmsg("DECLARE SCROLL CURSOR ... FOR UPDATE/SHARE is not supported"),
					 errdetail("Scrollable cursors must be READ ONLY.")));
	}

	/* 使当前查询环境在执行期对 portal 可用。 */
	portal->queryEnv = _SPI_current->queryEnv;

	/*
	 * 如果要求只读，我们最好检查是否为只读查询。这无法更早完成，因为我们需要
	 * 查看已完成规划的查询。（特别是，我们不想在 GetCachedPlan 与
	 * PortalDefineQuery 之间执行此检查，因为在这些步骤之间抛出错误会导致
	 * plancache 引用计数泄漏。）
	 */
	if (read_only)
	{
		ListCell   *lc;

		foreach(lc, stmt_list)
		{
			PlannedStmt *pstmt = lfirst_node(PlannedStmt, lc);

			if (!CommandIsReadOnly(pstmt))
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				/* translator: %s is a SQL statement name */
						 errmsg("%s is not allowed in a non-volatile function",
								CreateCommandName((Node *) pstmt))));
		}
	}

	/* 设置要使用的快照。 */
	if (read_only)
		snapshot = GetActiveSnapshot();
	else
	{
		CommandCounterIncrement();
		snapshot = GetTransactionSnapshot();
	}

	/*
	 * 如果计划有参数，则将其复制到 portal 中。注意，这必须在重新验证计划之后
	 * 完成，因为在动态参数场景下，参数集合可能在重新解析期间发生变化。
	 */
	if (paramLI)
	{
		oldcontext = MemoryContextSwitchTo(portal->portalContext);
		paramLI = copyParamList(paramLI);
		MemoryContextSwitchTo(oldcontext);
	}

	/*
	 * 启动 portal 执行。
	 */
	PortalStart(portal, paramLI, 0, snapshot);

	Assert(portal->strategy != PORTAL_MULTI_QUERY);

	/* 弹出错误上下文栈 */
	error_context_stack = spierrcontext.previous;

	/* 弹出 SPI 栈 */
	_SPI_end_call(true);

	/* 返回已创建的 portal */
	return portal;
}


/*
 * SPI_cursor_find()
 *
 * 	查找现有已打开游标的 portal
 */
Portal
SPI_cursor_find(const char *name)
{
	return GetPortalByName(name);
}


/*
 * SPI_cursor_fetch()
 *
 * 	从游标获取行
 */
void
SPI_cursor_fetch(Portal portal, bool forward, long count)
{
	_SPI_cursor_operation(portal,
						  forward ? FETCH_FORWARD : FETCH_BACKWARD, count,
						  CreateDestReceiver(DestSPI));
	/* 我们知道 DestSPI 接收器不需要 destroy 调用 */
}


/*
 * SPI_cursor_move()
 *
 * 	在游标中移动
 */
void
SPI_cursor_move(Portal portal, bool forward, long count)
{
	_SPI_cursor_operation(portal,
						  forward ? FETCH_FORWARD : FETCH_BACKWARD, count,
						  None_Receiver);
}


/*
 * SPI_scroll_cursor_fetch()
 *
 * 	在可滚动游标中获取行
 */
void
SPI_scroll_cursor_fetch(Portal portal, FetchDirection direction, long count)
{
	_SPI_cursor_operation(portal,
						  direction, count,
						  CreateDestReceiver(DestSPI));
	/* 我们知道 DestSPI 接收器不需要 destroy 调用 */
}


/*
 * SPI_scroll_cursor_move()
 *
 * 	在可滚动游标中移动
 */
void
SPI_scroll_cursor_move(Portal portal, FetchDirection direction, long count)
{
	_SPI_cursor_operation(portal, direction, count, None_Receiver);
}


/*
 * SPI_cursor_close()
 *
 * 	关闭游标
 */
void
SPI_cursor_close(Portal portal)
{
	if (!PortalIsValid(portal))
		elog(ERROR, "invalid portal in SPI cursor operation");

	PortalDrop(portal, false);
}

/*
 * 返回表示 argIndex 处参数类型 ID 的 Oid。第一个参数的索引为零。
 */
Oid
SPI_getargtypeid(SPIPlanPtr plan, int argIndex)
{
	if (plan == NULL || plan->magic != _SPI_PLAN_MAGIC ||
		argIndex < 0 || argIndex >= plan->nargs)
	{
		SPI_result = SPI_ERROR_ARGUMENT;
		return InvalidOid;
	}
	return plan->argtypes[argIndex];
}

/*
 * 返回已准备计划的参数个数。
 */
int
SPI_getargcount(SPIPlanPtr plan)
{
	if (plan == NULL || plan->magic != _SPI_PLAN_MAGIC)
	{
		SPI_result = SPI_ERROR_ARGUMENT;
		return -1;
	}
	return plan->nargs;
}

/*
 * 如果计划恰好包含一条命令，且该命令向调用者返回元组（例如 SELECT 或
 * INSERT ... RETURNING，但不包括 SELECT ... INTO），则返回 true。
 * 本质上，该结果指示此命令是否可与 SPI_cursor_open 一起使用。
 *
 * 参数
 * 	  plan：先前使用 SPI_prepare 准备的计划
 */
bool
SPI_is_cursor_plan(SPIPlanPtr plan)
{
	CachedPlanSource *plansource;

	if (plan == NULL || plan->magic != _SPI_PLAN_MAGIC)
	{
		SPI_result = SPI_ERROR_ARGUMENT;
		return false;
	}

	if (list_length(plan->plancache_list) != 1)
	{
		SPI_result = 0;
		return false;			/* 重写前的命令数不等于 1 */
	}
	plansource = (CachedPlanSource *) linitial(plan->plancache_list);

	/*
	 * 我们过去会在此处强制重新验证缓存计划，但现在看来没有必要：
	 * 失效可能意味着计划返回元组的行类型发生变化，
	 * 但不会改变它是否返回元组。
	 */
	SPI_result = 0;

	/* 它是否返回元组？ */
	if (plansource->resultDesc)
		return true;

	return false;
}

/*
 * SPI_plan_is_valid --- 测试 SPI 计划当前是否有效
 * （即未标记为需要重新验证）。
 *
 * 使用此函数前请参阅 CachedPlanIsValid 的说明。
 */
bool
SPI_plan_is_valid(SPIPlanPtr plan)
{
	ListCell   *lc;

	Assert(plan->magic == _SPI_PLAN_MAGIC);

	foreach(lc, plan->plancache_list)
	{
		CachedPlanSource *plansource = (CachedPlanSource *) lfirst(lc);

		if (!CachedPlanIsValid(plansource))
			return false;
	}
	return true;
}

/*
 * SPI_result_code_string --- 将任意 SPI 返回码转换为字符串
 *
 * 这在错误消息中通常很有用。大多数调用者可能只会传入负数（错误情况）
 * 返回码，但为了通用性，我们也能识别成功返回码。
 */
const char *
SPI_result_code_string(int code)
{
	static char buf[64];

	switch (code)
	{
		case SPI_ERROR_CONNECT:
			return "SPI_ERROR_CONNECT";
		case SPI_ERROR_COPY:
			return "SPI_ERROR_COPY";
		case SPI_ERROR_OPUNKNOWN:
			return "SPI_ERROR_OPUNKNOWN";
		case SPI_ERROR_UNCONNECTED:
			return "SPI_ERROR_UNCONNECTED";
		case SPI_ERROR_ARGUMENT:
			return "SPI_ERROR_ARGUMENT";
		case SPI_ERROR_PARAM:
			return "SPI_ERROR_PARAM";
		case SPI_ERROR_TRANSACTION:
			return "SPI_ERROR_TRANSACTION";
		case SPI_ERROR_NOATTRIBUTE:
			return "SPI_ERROR_NOATTRIBUTE";
		case SPI_ERROR_NOOUTFUNC:
			return "SPI_ERROR_NOOUTFUNC";
		case SPI_ERROR_TYPUNKNOWN:
			return "SPI_ERROR_TYPUNKNOWN";
		case SPI_ERROR_REL_DUPLICATE:
			return "SPI_ERROR_REL_DUPLICATE";
		case SPI_ERROR_REL_NOT_FOUND:
			return "SPI_ERROR_REL_NOT_FOUND";
		case SPI_OK_CONNECT:
			return "SPI_OK_CONNECT";
		case SPI_OK_FINISH:
			return "SPI_OK_FINISH";
		case SPI_OK_FETCH:
			return "SPI_OK_FETCH";
		case SPI_OK_UTILITY:
			return "SPI_OK_UTILITY";
		case SPI_OK_SELECT:
			return "SPI_OK_SELECT";
		case SPI_OK_SELINTO:
			return "SPI_OK_SELINTO";
		case SPI_OK_INSERT:
			return "SPI_OK_INSERT";
		case SPI_OK_DELETE:
			return "SPI_OK_DELETE";
		case SPI_OK_UPDATE:
			return "SPI_OK_UPDATE";
		case SPI_OK_CURSOR:
			return "SPI_OK_CURSOR";
		case SPI_OK_INSERT_RETURNING:
			return "SPI_OK_INSERT_RETURNING";
		case SPI_OK_DELETE_RETURNING:
			return "SPI_OK_DELETE_RETURNING";
		case SPI_OK_UPDATE_RETURNING:
			return "SPI_OK_UPDATE_RETURNING";
		case SPI_OK_REWRITTEN:
			return "SPI_OK_REWRITTEN";
		case SPI_OK_REL_REGISTER:
			return "SPI_OK_REL_REGISTER";
		case SPI_OK_REL_UNREGISTER:
			return "SPI_OK_REL_UNREGISTER";
		case SPI_OK_TD_REGISTER:
			return "SPI_OK_TD_REGISTER";
		case SPI_OK_MERGE:
			return "SPI_OK_MERGE";
		case SPI_OK_MERGE_RETURNING:
			return "SPI_OK_MERGE_RETURNING";
	}
	/* 无法识别的返回码... 返回一些有用的信息... */
	sprintf(buf, "Unrecognized SPI code %d", code);
	return buf;
}

/*
 * SPI_plan_get_plan_sources --- 获取 SPI 计划底层的 CachedPlanSource 列表。
 *
 * 注意：不检查这些 CachedPlanSource 是否为最新。
 *
 * 导出此函数是为了供 PL/pgSQL 使用（这比让 PL/pgSQL 直接深入查看
 * SPIPlan 内部要好）。它未记录在 spi.sgml 中，因为我们不太希望有太多
 * 地方使用此函数。
 */
List *
SPI_plan_get_plan_sources(SPIPlanPtr plan)
{
	Assert(plan->magic == _SPI_PLAN_MAGIC);
	return plan->plancache_list;
}

/*
 * SPI_plan_get_cached_plan --- 如果 SPI 计划恰好包含一个 CachedPlanSource，
 * 则获取其通用 CachedPlan。否则返回 NULL。
 *
 * 计划的引用计数会递增（如果是已保存计划，还会记录在 CurrentResourceOwner 中）。
 * 调用者负责调用 ReleaseCachedPlan。
 *
 * 导出此函数是为了供 PL/pgSQL 使用（这比让 PL/pgSQL 直接深入查看
 * SPIPlan 内部要好）。它未记录在 spi.sgml 中，因为我们不太希望有太多
 * 地方使用此函数。
 */
CachedPlan *
SPI_plan_get_cached_plan(SPIPlanPtr plan)
{
	CachedPlanSource *plansource;
	CachedPlan *cplan;
	SPICallbackArg spicallbackarg;
	ErrorContextCallback spierrcontext;

	Assert(plan->magic == _SPI_PLAN_MAGIC);

	/* 此处不支持一次性计划 */
	if (plan->oneshot)
		return NULL;

	/* 必须恰好有一个 CachedPlanSource */
	if (list_length(plan->plancache_list) != 1)
		return NULL;
	plansource = (CachedPlanSource *) linitial(plan->plancache_list);

	/* 为 ereport() 设置错误回溯支持 */
	spicallbackarg.query = plansource->query_string;
	spicallbackarg.mode = plan->parse_mode;
	spierrcontext.callback = _SPI_error_callback;
	spierrcontext.arg = &spicallbackarg;
	spierrcontext.previous = error_context_stack;
	error_context_stack = &spierrcontext;

	/* 获取该查询的通用计划 */
	cplan = GetCachedPlan(plansource, NULL,
						  plan->saved ? CurrentResourceOwner : NULL,
						  _SPI_current->queryEnv);
	Assert(cplan == plansource->gplan);

	/* 弹出错误上下文栈 */
	error_context_stack = spierrcontext.previous;

	return cplan;
}


/* =================== 私有函数 =================== */

/*
 * spi_dest_startup
 * 		初始化以将执行器返回的元组接收到当前 SPI 过程的
 * 		SPITupleTable 中
 */
void
spi_dest_startup(DestReceiver *self, int operation, TupleDesc typeinfo)
{
	SPITupleTable *tuptable;
	MemoryContext oldcxt;
	MemoryContext tuptabcxt;

	if (_SPI_current == NULL)
		elog(ERROR, "spi_dest_startup called while not connected to SPI");

	if (_SPI_current->tuptable != NULL)
		elog(ERROR, "improper call to spi_dest_startup");

	/* 将元组表上下文创建为 procCxt 的子上下文 */

	oldcxt = _SPI_procmem();	/* 切换到过程内存上下文 */

	tuptabcxt = AllocSetContextCreate(CurrentMemoryContext,
									  "SPI TupTable",
									  ALLOCSET_DEFAULT_SIZES);
	MemoryContextSwitchTo(tuptabcxt);

	_SPI_current->tuptable = tuptable = palloc0_object(SPITupleTable);
	tuptable->tuptabcxt = tuptabcxt;
	tuptable->subid = GetCurrentSubTransactionId();

	/*
	 * 现在 tuptable 已足够有效，可由 AtEOSubXact_SPI 释放，因此将其放入
	 * SPI 上下文的 tuptables 列表中。这可确保即使接下来几行发生极不可能的
	 * 失败，也不会造成内存泄漏。
	 */
	slist_push_head(&_SPI_current->tuptables, &tuptable->next);

	/* 设置初始分配 */
	tuptable->alloced = 128;
	tuptable->vals = palloc_array(HeapTuple, tuptable->alloced);
	tuptable->numvals = 0;
	tuptable->tupdesc = CreateTupleDescCopy(typeinfo);

	MemoryContextSwitchTo(oldcxt);
}

/*
 * spi_printtup
 * 		将执行器检索到的元组存储到当前 SPI 过程的
 * 		SPITupleTable 中
 */
bool
spi_printtup(TupleTableSlot *slot, DestReceiver *self)
{
	SPITupleTable *tuptable;
	MemoryContext oldcxt;

	if (_SPI_current == NULL)
		elog(ERROR, "spi_printtup called while not connected to SPI");

	tuptable = _SPI_current->tuptable;
	if (tuptable == NULL)
		elog(ERROR, "improper call to spi_printtup");

	oldcxt = MemoryContextSwitchTo(tuptable->tuptabcxt);

	if (tuptable->numvals >= tuptable->alloced)
	{
		/* 将指针数组的大小加倍 */
		uint64		newalloced = tuptable->alloced * 2;

		tuptable->vals = (HeapTuple *) repalloc_huge(tuptable->vals,
													 newalloced * sizeof(HeapTuple));
		tuptable->alloced = newalloced;
	}

	tuptable->vals[tuptable->numvals] = ExecCopySlotHeapTuple(slot);
	(tuptable->numvals)++;

	MemoryContextSwitchTo(oldcxt);

	return true;
}

/*
 * 静态函数
 */

/*
 * 解析并分析查询字符串。
 *
 * 进入时，plan->argtypes 和 plan->nargs（或者 plan->parserSetup 和
 * plan->parserSetupArg）必须有效，plan->parse_mode 和 plan->cursor_options
 * 也必须有效。
 *
 * 结果存入 *plan 中（具体为 plan->plancache_list）。注意，结果数据全部位于
 * CurrentMemoryContext 或其子上下文中；实际上这意味着它们位于 SPI 执行器
 * 上下文中，而我们创建的是一个 "临时" SPIPlan。解析期间产生的垃圾数据也
 * 留在 CurrentMemoryContext 中。
 */
static void
_SPI_prepare_plan(const char *src, SPIPlanPtr plan)
{
	List	   *raw_parsetree_list;
	List	   *plancache_list;
	ListCell   *list_item;
	SPICallbackArg spicallbackarg;
	ErrorContextCallback spierrcontext;

	/*
	 * 为 ereport() 设置错误回溯支持
	 */
	spicallbackarg.query = src;
	spicallbackarg.mode = plan->parse_mode;
	spierrcontext.callback = _SPI_error_callback;
	spierrcontext.arg = &spicallbackarg;
	spierrcontext.previous = error_context_stack;
	error_context_stack = &spierrcontext;

	/*
	 * 将请求字符串解析为原始语法解析树列表。
	 */
	raw_parsetree_list = raw_parser(src, plan->parse_mode);

	/*
	 * 对每棵原始语法解析树执行解析分析和规则重写，并将结果存入未保存的
	 * plancache 条目中。
	 */
	plancache_list = NIL;

	foreach(list_item, raw_parsetree_list)
	{
		RawStmt    *parsetree = lfirst_node(RawStmt, list_item);
		List	   *stmt_list;
		CachedPlanSource *plansource;

		/*
		 * 在执行解析分析之前创建 CachedPlanSource，因为它需要看到未经修改的
		 * 原始语法解析树。
		 */
		plansource = CreateCachedPlan(parsetree,
									  src,
									  CreateCommandTag(parsetree->stmt));

		/*
		 * 如果提供了 parserSetup 钩子，则由其驱动参数数据类型，否则使用固定参数列表。
		 */
		if (plan->parserSetup != NULL)
		{
			Assert(plan->nargs == 0);
			stmt_list = pg_analyze_and_rewrite_withcb(parsetree,
													  src,
													  plan->parserSetup,
													  plan->parserSetupArg,
													  _SPI_current->queryEnv);
		}
		else
		{
			stmt_list = pg_analyze_and_rewrite_fixedparams(parsetree,
														   src,
														   plan->argtypes,
														   plan->nargs,
														   _SPI_current->queryEnv);
		}

		/* 完成 CachedPlanSource 的填充 */
		CompleteCachedPlan(plansource,
						   stmt_list,
						   NULL,
						   plan->argtypes,
						   plan->nargs,
						   plan->parserSetup,
						   plan->parserSetupArg,
						   plan->cursor_options,
						   false);	/* 非固定结果 */

		plancache_list = lappend(plancache_list, plansource);
	}

	plan->plancache_list = plancache_list;
	plan->oneshot = false;

	/*
	 * 弹出错误上下文栈
	 */
	error_context_stack = spierrcontext.previous;
}

/*
 * 解析查询字符串，但不进行分析。
 *
 * 这是 _SPI_prepare_plan 的简化版本，仅执行最初的原始解析。它创建
 * "one shot"（一次性）CachedPlanSource，在执行之前仍需完成解析分析。
 *
 * 使用 "one shot" 形式的 CachedPlanSource 的优势在于消除了数据复制和失效
 * 开销。推迟解析分析还能避免某些原始语法解析树是会影响后续语法解析树有效性
 * 的 DDL 命令时出现问题。这两点对于 SPI_execute() 及类似场景都是有益的。
 *
 * 结果存入 *plan 中（具体为 plan->plancache_list）。注意，结果数据全部位于
 * CurrentMemoryContext 或其子上下文中；实际上这意味着它们位于 SPI 执行器
 * 上下文中，而我们创建的是一个 "临时" SPIPlan。解析期间产生的垃圾数据也
 * 留在 CurrentMemoryContext 中。
 */
static void
_SPI_prepare_oneshot_plan(const char *src, SPIPlanPtr plan)
{
	List	   *raw_parsetree_list;
	List	   *plancache_list;
	ListCell   *list_item;
	SPICallbackArg spicallbackarg;
	ErrorContextCallback spierrcontext;

	/*
	 * 为 ereport() 设置错误回溯支持
	 */
	spicallbackarg.query = src;
	spicallbackarg.mode = plan->parse_mode;
	spierrcontext.callback = _SPI_error_callback;
	spierrcontext.arg = &spicallbackarg;
	spierrcontext.previous = error_context_stack;
	error_context_stack = &spierrcontext;

	/*
	 * 将请求字符串解析为原始语法解析树列表。
	 */
	raw_parsetree_list = raw_parser(src, plan->parse_mode);

	/*
	 * 构建 plancache 条目，但暂不执行解析分析。
	 */
	plancache_list = NIL;

	foreach(list_item, raw_parsetree_list)
	{
		RawStmt    *parsetree = lfirst_node(RawStmt, list_item);
		CachedPlanSource *plansource;

		plansource = CreateOneShotCachedPlan(parsetree,
											 src,
											 CreateCommandTag(parsetree->stmt));

		plancache_list = lappend(plancache_list, plansource);
	}

	plan->plancache_list = plancache_list;
	plan->oneshot = true;

	/*
	 * 弹出错误上下文栈
	 */
	error_context_stack = spierrcontext.previous;
}

/*
 * _SPI_execute_plan：使用给定选项执行给定计划
 *
 * options 包含可从 SPI 外部访问的选项：
 * params：要传递给查询的参数值
 * read_only：为 true 表示只读执行（不执行 CommandCounterIncrement）
 * allow_nonatomic：为 true 表示允许非原子的 CALL/DO 执行
 * must_return_tuples：如果查询不返回元组则抛出错误
 * tcount：执行的元组数量上限，0 表示无限制
 * dest：接收输出的 DestReceiver，NULL 表示正常 SPI 输出
 * owner：用于持有计划引用计数的 ResourceOwner；
 * 		如果为 NULL，则使用 CurrentResourceOwner（对于未保存计划忽略此项）
 *
 * 仅限内部访问的附加选项：
 * snapshot：要使用的查询快照，或 InvalidSnapshot 表示为每个查询获取新快照的
 * 		正常行为。
 * crosscheck_snapshot：供 RI 使用，其他所有调用者传入 InvalidSnapshot
 * fire_triggers：为 true 表示在查询结束时触发 AFTER 触发器（正常情况）；
 * 		为 false 表示将任何 AFTER 触发器推迟到外层查询结束时触发
 */
static int
_SPI_execute_plan(SPIPlanPtr plan, const SPIExecuteOptions *options,
				  Snapshot snapshot, Snapshot crosscheck_snapshot,
				  bool fire_triggers)
{
	int			my_res = 0;
	uint64		my_processed = 0;
	SPITupleTable *my_tuptable = NULL;
	int			res = 0;
	bool		allow_nonatomic;
	bool		pushed_active_snap = false;
	ResourceOwner plan_owner = options->owner;
	SPICallbackArg spicallbackarg;
	ErrorContextCallback spierrcontext;
	CachedPlan *cplan = NULL;
	ListCell   *lc1;

	/*
	 * 仅当设置了 options->allow_nonatomic，*且* 连接时给定了 SPI_OPT_NONATOMIC
	 * 标志，*且* 当前不处于子事务内时，我们才允许非原子行为。后两项检查与
	 * _SPI_commit() 是否允许提交的判断一致；更多说明请参见该函数。
	 */
	allow_nonatomic = options->allow_nonatomic &&
		!_SPI_current->atomic && !IsSubTransaction();

	/*
	 * 为 ereport() 设置错误回溯支持
	 */
	spicallbackarg.query = NULL;	/* 我们将在下面填充此项 */
	spicallbackarg.mode = plan->parse_mode;
	spierrcontext.callback = _SPI_error_callback;
	spierrcontext.arg = &spicallbackarg;
	spierrcontext.previous = error_context_stack;
	error_context_stack = &spierrcontext;

	/*
	 * 我们支持四种不同的快照管理行为：
	 *
	 * snapshot != InvalidSnapshot，read_only = true：原样使用给定的快照。
	 *
	 * snapshot != InvalidSnapshot，read_only = false：使用给定的快照，
	 * 并在每棵查询树之前通过推进其命令标识符来修改它。
	 *
	 * snapshot == InvalidSnapshot，read_only = true：对于不需要快照的查询，
	 * 不做任何事。对于需要快照的查询，确保存在 Portal 快照；然后使用该快照，
	 * 或者如果存在且不同的进入时 ActiveSnapshot，则使用后者。
	 *
	 * snapshot == InvalidSnapshot，read_only = false：对于不需要快照的查询，
	 * 不做任何事。对于需要快照的查询，确保存在 Portal 快照；然后在原子执行
	 * （!allow_nonatomic）模式下为每条用户命令获取一个全新的快照，并在命令内
	 * 每棵查询树之前推进其命令标识符。在 allow_nonatomic 模式下，我们直接
	 * 原样使用 Portal 快照。
	 *
	 * 在前两种情况下，我们可以只为整个计划列表将快照压栈一次。
	 *
	 * 注意，snapshot != InvalidSnapshot 意味着处于原子执行上下文。
	 */
	if (snapshot != InvalidSnapshot)
	{
		/* 此处故意测试 options 字段而非派生值 */
		Assert(!options->allow_nonatomic);
		if (options->read_only)
		{
			PushActiveSnapshot(snapshot);
			pushed_active_snap = true;
		}
		else
		{
			/* 确保我们拥有一份可修改的快照私有副本 */
			PushCopiedSnapshot(snapshot);
			pushed_active_snap = true;
		}
	}

	/*
	 * 确保如果计划已保存则有资源所有者（resource owner），否则没有。
	 */
	if (!plan->saved)
		plan_owner = NULL;
	else if (plan_owner == NULL)
		plan_owner = CurrentResourceOwner;

	/*
	 * 我们将 must_return_tuples 解释为 "必须至少有一条查询，且所有查询都必须返回
	 * 元组"。这比 SPI_is_cursor_plan 的检查略宽松，但似乎没有理由强制要求只有
	 * 一条查询。
	 */
	if (options->must_return_tuples && plan->plancache_list == NIL)
		ereport(ERROR,
				(errcode(ERRCODE_SYNTAX_ERROR),
				 errmsg("empty query does not return tuples")));

	foreach(lc1, plan->plancache_list)
	{
		CachedPlanSource *plansource = (CachedPlanSource *) lfirst(lc1);
		List	   *stmt_list;
		ListCell   *lc2;

		spicallbackarg.query = plansource->query_string;

		/*
		 * 如果这是一次性计划，我们仍然需要执行解析分析。
		 */
		if (plan->oneshot)
		{
			RawStmt    *parsetree = plansource->raw_parse_tree;
			const char *src = plansource->query_string;
			List	   *querytree_list;

			/*
			 * 如果提供了 parserSetup 钩子，则由其驱动参数数据类型，否则使用固定参数列表。
			 */
			if (parsetree == NULL)
				querytree_list = NIL;
			else if (plan->parserSetup != NULL)
			{
				Assert(plan->nargs == 0);
				querytree_list = pg_analyze_and_rewrite_withcb(parsetree,
															   src,
															   plan->parserSetup,
															   plan->parserSetupArg,
															   _SPI_current->queryEnv);
			}
			else
			{
				querytree_list = pg_analyze_and_rewrite_fixedparams(parsetree,
																	src,
																	plan->argtypes,
																	plan->nargs,
																	_SPI_current->queryEnv);
			}

			/* 完成 CachedPlanSource 的填充 */
			CompleteCachedPlan(plansource,
							   querytree_list,
							   NULL,
							   plan->argtypes,
							   plan->nargs,
							   plan->parserSetup,
							   plan->parserSetupArg,
							   plan->cursor_options,
							   false);	/* 非固定结果 */
		}

		/*
		 * 如果调用方要求，当查询不返回元组时报错。（重新规划不会改变这一点，
		 * 因此我们可以在重新规划之前检查。但直到解析分析之后才能检查，因此在
		 * 一次性计划的情况下，这是我们最早能进行检查的位置。）
		 */
		if (options->must_return_tuples && !plansource->resultDesc)
		{
			/* 尽量给出友好的错误信息 */
			const char *cmdtag;

			/* 没有 resultDesc 的 SELECT 一定是 SELECT INTO */
			if (plansource->commandTag == CMDTAG_SELECT)
				cmdtag = "SELECT INTO";
			else
				cmdtag = GetCommandTagName(plansource->commandTag);
			ereport(ERROR,
					(errcode(ERRCODE_SYNTAX_ERROR),
			/* translator: %s is name of a SQL command, eg INSERT */
					 errmsg("%s query does not return tuples", cmdtag)));
		}

		/*
		 * 如有需要则重新规划，并递增计划引用计数。如果是已保存的计划，该引用计数
		 * 必须由 plan_owner 支撑。
		 */
		cplan = GetCachedPlan(plansource, options->params,
							  plan_owner, _SPI_current->queryEnv);

		stmt_list = cplan->stmt_list;

		/*
		 * 如果未指定要使用的具体快照，且该语句列表需要快照，则设置快照。
		 */
		if (snapshot == InvalidSnapshot &&
			(list_length(stmt_list) > 1 ||
			 (list_length(stmt_list) == 1 &&
			  PlannedStmtRequiresSnapshot(linitial_node(PlannedStmt,
														stmt_list)))))
		{
			/*
			 * 首先，确保存在 Portal 级快照。这会在前一个操作是过程或 DO 块内的
			 * COMMIT 或 ROLLBACK 时回填快照栈。（我们不能更早放回 Portal 快照，
			 * 否则会破坏类似在 COMMIT 后紧接着执行 SET 或 LOCK 的情况。）每条语句列表
			 * 只需检查一次，因为 COMMIT/ROLLBACK/CALL/DO 不会出现在多语句列表中。
			 */
			EnsurePortalSnapshotExists();

			/*
			 * 在默认的非只读情况下，为每个语句列表获取一个新快照，替换我们在前一轮
			 * 压入的任何快照。不过在执行非原子操作时跳过这一步（此时我们完全依赖
			 * Portal 快照）。
			 */
			if (!options->read_only && !allow_nonatomic)
			{
				if (pushed_active_snap)
					PopActiveSnapshot();
				PushActiveSnapshot(GetTransactionSnapshot());
				pushed_active_snap = true;
			}
		}

		foreach(lc2, stmt_list)
		{
			PlannedStmt *stmt = lfirst_node(PlannedStmt, lc2);
			bool		canSetTag = stmt->canSetTag;
			DestReceiver *dest;

			/*
			 * 重置输出状态。（注意，如果使用的是非 SPI 接收器，_SPI_current->processed
			 * 将保持为零，这也是我们报告给调用者的值。在这种情况下，统计元组数是接收器
			 * 的职责。）
			 */
			_SPI_current->processed = 0;
			_SPI_current->tuptable = NULL;

			/* 检查不支持的情况。 */
			if (stmt->utilityStmt)
			{
				if (IsA(stmt->utilityStmt, CopyStmt))
				{
					CopyStmt   *cstmt = (CopyStmt *) stmt->utilityStmt;

					if (cstmt->filename == NULL)
					{
						my_res = SPI_ERROR_COPY;
						goto fail;
					}
				}
				else if (IsA(stmt->utilityStmt, TransactionStmt))
				{
					my_res = SPI_ERROR_TRANSACTION;
					goto fail;
				}
			}

			if (options->read_only && !CommandIsReadOnly(stmt))
				ereport(ERROR,
						(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				/* translator: %s is a SQL statement name */
						 errmsg("%s is not allowed in a non-volatile function",
								CreateCommandName((Node *) stmt))));

			/*
			 * 如果是非只读模式，在每条命令之前推进命令计数器并更新快照。
			 * （但如果快照不受我们控制，则跳过此步骤。）
			 */
			if (!options->read_only && pushed_active_snap)
			{
				CommandCounterIncrement();
				UpdateActiveSnapshotCommandId();
			}

			/*
			 * 选择合适的元组接收器。来自非 canSetTag 子查询的输出总是直接丢弃。
			 */
			if (!canSetTag)
				dest = CreateDestReceiver(DestNone);
			else if (options->dest)
				dest = options->dest;
			else
				dest = CreateDestReceiver(DestSPI);

			if (stmt->utilityStmt == NULL)
			{
				QueryDesc  *qdesc;
				Snapshot	snap;

				if (ActiveSnapshotSet())
					snap = GetActiveSnapshot();
				else
					snap = InvalidSnapshot;

				qdesc = CreateQueryDesc(stmt,
										plansource->query_string,
										snap, crosscheck_snapshot,
										dest,
										options->params,
										_SPI_current->queryEnv,
										0);
				res = _SPI_pquery(qdesc, fire_triggers,
								  canSetTag ? options->tcount : 0);
				FreeQueryDesc(qdesc);
			}
			else
			{
				ProcessUtilityContext context;
				QueryCompletion qc;

				/*
				 * 如果不允许非原子操作，则告知 ProcessUtility 当前处于原子执行上下文。
				 */
				if (allow_nonatomic)
					context = PROCESS_UTILITY_QUERY_NONATOMIC;
				else
					context = PROCESS_UTILITY_QUERY;

				InitializeQueryCompletion(&qc);
				ProcessUtility(stmt,
							   plansource->query_string,
							   true,	/* 保护 plancache 的节点树 */
							   context,
							   options->params,
							   _SPI_current->queryEnv,
							   dest,
							   &qc);

				/* 如果语句返回了元组，则更新 "processed" */
				if (_SPI_current->tuptable)
					_SPI_current->processed = _SPI_current->tuptable->numvals;

				res = SPI_OK_UTILITY;

				/*
				 * 某些实用工具语句即使不向调用者返回元组，也会返回行数。
				 */
				if (IsA(stmt->utilityStmt, CreateTableAsStmt))
				{
					CreateTableAsStmt *ctastmt = (CreateTableAsStmt *) stmt->utilityStmt;

					if (qc.commandTag == CMDTAG_SELECT)
						_SPI_current->processed = qc.nprocessed;
					else
					{
						/*
						 * 一定是未执行任何操作的 IF NOT EXISTS，或者是 CREATE ... WITH NO DATA。
						 */
						Assert(ctastmt->if_not_exists ||
							   ctastmt->into->skipData);
						_SPI_current->processed = 0;
					}

					/*
					 * 出于历史原因，如果 CREATE TABLE AS 写作 SELECT INTO，
					 * 则返回一个特殊的返回码。
					 */
					if (ctastmt->is_select_into)
						res = SPI_OK_SELINTO;
				}
				else if (IsA(stmt->utilityStmt, CopyStmt))
				{
					Assert(qc.commandTag == CMDTAG_COPY);
					_SPI_current->processed = qc.nprocessed;
				}
			}

			/*
			 * 最后一个 canSetTag 查询决定返回给调用者的状态值。注意释放所有未返回
			 * 的 tuptable，以避免事务内的内存泄漏。
			 */
			if (canSetTag)
			{
				my_processed = _SPI_current->processed;
				SPI_freetuptable(my_tuptable);
				my_tuptable = _SPI_current->tuptable;
				my_res = res;
			}
			else
			{
				SPI_freetuptable(_SPI_current->tuptable);
				_SPI_current->tuptable = NULL;
			}

			/*
			 * 我们不会向接收器发出 destroy 调用。无论如何 SPI 和 None 接收器都会忽略
			 * 它，而如果接收器是调用者提供的，销毁它也不是我们的职责。
			 */

			if (res < 0)
			{
				my_res = res;
				goto fail;
			}
		}

		/* 该计划已使用完毕，因此释放引用计数 */
		ReleaseCachedPlan(cplan, plan_owner);
		cplan = NULL;

		/*
		 * 如果是非只读模式，在最后一条命令之后推进命令计数器。这可确保其效果可见，
		 * 以防它是会影响下一个 CachedPlanSource 的 DDL。
		 */
		if (!options->read_only)
			CommandCounterIncrement();
	}

fail:

	/* 如果我们压入过快照，则将其从栈中弹出 */
	if (pushed_active_snap)
		PopActiveSnapshot();

	/* 我们不再需要缓存计划引用计数（如果有） */
	if (cplan)
		ReleaseCachedPlan(cplan, plan_owner);

	/*
	 * 弹出错误上下文栈
	 */
	error_context_stack = spierrcontext.previous;

	/* 为调用者保存结果 */
	SPI_processed = my_processed;
	SPI_tuptable = my_tuptable;

	/* tuptable 现在由调用者负责，而非 SPI */
	_SPI_current->tuptable = NULL;

	/*
	 * 如果所有查询都没有 canSetTag，则返回 SPI_OK_REWRITTEN。在 8.4 之前，
	 * 我们过去会返回最后一个查询的结果码但不返回其辅助结果，但这令人困惑。
	 */
	if (my_res == 0)
		my_res = SPI_OK_REWRITTEN;

	return my_res;
}

/*
 * 将查询参数数组转换为规划器和执行器所需的形式
 */
static ParamListInfo
_SPI_convert_params(int nargs, Oid *argtypes,
					const Datum *Values, const char *Nulls)
{
	ParamListInfo paramLI;

	if (nargs > 0)
	{
		paramLI = makeParamList(nargs);

		for (int i = 0; i < nargs; i++)
		{
			ParamExternData *prm = &paramLI->params[i];

			prm->value = Values[i];
			prm->isnull = (Nulls && Nulls[i] == 'n');
			prm->pflags = PARAM_FLAG_CONST;
			prm->ptype = argtypes[i];
		}
	}
	else
		paramLI = NULL;
	return paramLI;
}

static int
_SPI_pquery(QueryDesc *queryDesc, bool fire_triggers, uint64 tcount)
{
	int			operation = queryDesc->operation;
	int			eflags;
	int			res;

	switch (operation)
	{
		case CMD_SELECT:
			if (queryDesc->dest->mydest == DestNone)
			{
				/* 如果我们要丢弃结果，不要返回 SPI_OK_SELECT */
				res = SPI_OK_UTILITY;
			}
			else
				res = SPI_OK_SELECT;
			break;
		case CMD_INSERT:
			if (queryDesc->plannedstmt->hasReturning)
				res = SPI_OK_INSERT_RETURNING;
			else
				res = SPI_OK_INSERT;
			break;
		case CMD_DELETE:
			if (queryDesc->plannedstmt->hasReturning)
				res = SPI_OK_DELETE_RETURNING;
			else
				res = SPI_OK_DELETE;
			break;
		case CMD_UPDATE:
			if (queryDesc->plannedstmt->hasReturning)
				res = SPI_OK_UPDATE_RETURNING;
			else
				res = SPI_OK_UPDATE;
			break;
		case CMD_MERGE:
			if (queryDesc->plannedstmt->hasReturning)
				res = SPI_OK_MERGE_RETURNING;
			else
				res = SPI_OK_MERGE;
			break;
		default:
			return SPI_ERROR_OPUNKNOWN;
	}

#ifdef SPI_EXECUTOR_STATS
	if (ShowExecutorStats)
		ResetUsage();
#endif

	/* 选择执行选项 */
	if (fire_triggers)
		eflags = 0;				/* 默认的运行至完成标志 */
	else
		eflags = EXEC_FLAG_SKIP_TRIGGERS;

	ExecutorStart(queryDesc, eflags);

	ExecutorRun(queryDesc, ForwardScanDirection, tcount);

	_SPI_current->processed = queryDesc->estate->es_processed;

	if ((res == SPI_OK_SELECT || queryDesc->plannedstmt->hasReturning) &&
		queryDesc->dest->mydest == DestSPI)
	{
		if (_SPI_checktuples())
			elog(ERROR, "consistency check on SPI tuple count failed");
	}

	ExecutorFinish(queryDesc);
	ExecutorEnd(queryDesc);
	/* FreeQueryDesc 由调用者执行 */

#ifdef SPI_EXECUTOR_STATS
	if (ShowExecutorStats)
		ShowUsage("SPI EXECUTOR STATS");
#endif

	return res;
}

/*
 * _SPI_error_callback
 *
 * 当通过 SPI 调用的查询失败时添加上下文信息
 */
static void
_SPI_error_callback(void *arg)
{
	SPICallbackArg *carg = (SPICallbackArg *) arg;
	const char *query = carg->query;
	int			syntaxerrposition;

	if (query == NULL)			/* 以防 arg 尚未设置 */
		return;

	/*
	 * 如果存在语法错误位置，则转换为内部语法错误；
	 * 否则将该查询作为上下文栈中的一项处理
	 */
	syntaxerrposition = geterrposition();
	if (syntaxerrposition > 0)
	{
		errposition(0);
		internalerrposition(syntaxerrposition);
		internalerrquery(query);
	}
	else
	{
		/* 使用解析模式来决定如何描述该查询 */
		switch (carg->mode)
		{
			case RAW_PARSE_PLPGSQL_EXPR:
				errcontext("PL/pgSQL expression \"%s\"", query);
				break;
			case RAW_PARSE_PLPGSQL_ASSIGN1:
			case RAW_PARSE_PLPGSQL_ASSIGN2:
			case RAW_PARSE_PLPGSQL_ASSIGN3:
				errcontext("PL/pgSQL assignment \"%s\"", query);
				break;
			default:
				errcontext("SQL statement \"%s\"", query);
				break;
		}
	}
}

/*
 * _SPI_cursor_operation()
 *
 * 	在游标中执行 FETCH 或 MOVE
 */
static void
_SPI_cursor_operation(Portal portal, FetchDirection direction, long count,
					  DestReceiver *dest)
{
	uint64		nfetched;

	/* 检查 portal 是否有效 */
	if (!PortalIsValid(portal))
		elog(ERROR, "invalid portal in SPI cursor operation");

	/* 压入 SPI 栈 */
	if (_SPI_begin_call(true) < 0)
		elog(ERROR, "SPI cursor operation called while not connected");

	/* 重置 SPI 结果（注意我们故意不触碰 lastoid） */
	SPI_processed = 0;
	SPI_tuptable = NULL;
	_SPI_current->processed = 0;
	_SPI_current->tuptable = NULL;

	/* 运行游标 */
	nfetched = PortalRunFetch(portal,
							  direction,
							  count,
							  dest);

	/*
	 * 切勿将这次赋值与前面的函数调用合并。如果 portal 包含对使用 SPI 的函数
	 * 的调用，那么在 portal 运行期间 _SPI_stack 很可能会发生移动。控制返回时，
	 * _SPI_current 会指向正确的栈条目... 但该指针可能与之前不同。因此我们必须
	 * 确保在函数调用完成后重新获取该指针。
	 */
	_SPI_current->processed = nfetched;

	if (dest->mydest == DestSPI && _SPI_checktuples())
		elog(ERROR, "consistency check on SPI tuple count failed");

	/* 将结果放到位以供调用者访问 */
	SPI_processed = _SPI_current->processed;
	SPI_tuptable = _SPI_current->tuptable;

	/* tuptable 现在由调用者负责，而非 SPI */
	_SPI_current->tuptable = NULL;

	/* 弹出 SPI 栈 */
	_SPI_end_call(true);
}


static MemoryContext
_SPI_execmem(void)
{
	return MemoryContextSwitchTo(_SPI_current->execCxt);
}

static MemoryContext
_SPI_procmem(void)
{
	return MemoryContextSwitchTo(_SPI_current->procCxt);
}

/*
 * _SPI_begin_call：在已连接的过程内开始一次 SPI 操作
 *
 * 如果我们打算在此 SPI 操作期间使用该过程的 execCxt，则 use_exec 为 true。
 * 我们将切换到该上下文，并安排在 _SPI_end_call 时或出错时将其清理。
 */
static int
_SPI_begin_call(bool use_exec)
{
	if (_SPI_current == NULL)
		return SPI_ERROR_UNCONNECTED;

	if (use_exec)
	{
		/* 记住执行器操作何时启动 */
		_SPI_current->execSubid = GetCurrentSubTransactionId();
		/* 切换到执行器内存上下文 */
		_SPI_execmem();
	}

	return 0;
}

/*
 * _SPI_end_call：结束已连接过程内的一次 SPI 操作
 *
 * use_exec 必须与先前 _SPI_begin_call 中的取值相同
 *
 * 注意：此函数目前没有失败返回情况，因此调用者不检查返回值
 */
static int
_SPI_end_call(bool use_exec)
{
	if (use_exec)
	{
		/* 切换到过程内存上下文 */
		_SPI_procmem();
		/* 标记执行器上下文不再使用 */
		_SPI_current->execSubid = InvalidSubTransactionId;
		/* 并释放执行器内存 */
		MemoryContextReset(_SPI_current->execCxt);
	}

	return 0;
}

static bool
_SPI_checktuples(void)
{
	uint64		processed = _SPI_current->processed;
	SPITupleTable *tuptable = _SPI_current->tuptable;
	bool		failed = false;

	if (tuptable == NULL)		/* 尚未调用 spi_dest_startup */
		failed = true;
	else if (processed != tuptable->numvals)
		failed = true;

	return failed;
}

/*
 * 将 "临时" SPIPlan 转换为 "未保存" 计划。
 *
 * 传入的 _SPI_plan 结构体位于栈上，且其所有附属数据都位于当前 SPI 执行器
 * 上下文中或其下。将该计划复制到 SPI 过程上下文中，使其能存活过
 * _SPI_end_call()。为尽量减少数据复制，该函数会破坏性地修改输入计划，
 * 取出其中的 plancache 条目并将其重新挂载到新的 SPIPlan 上。
 */
static SPIPlanPtr
_SPI_make_plan_non_temp(SPIPlanPtr plan)
{
	SPIPlanPtr	newplan;
	MemoryContext parentcxt = _SPI_current->procCxt;
	MemoryContext plancxt;
	MemoryContext oldcxt;
	ListCell   *lc;

	/* 断言输入为临时 SPIPlan */
	Assert(plan->magic == _SPI_PLAN_MAGIC);
	Assert(plan->plancxt == NULL);
	/* 一次性计划无法保存 */
	Assert(!plan->oneshot);

	/*
	 * 在过程上下文下为该计划创建一个内存上下文。
	 * 我们预期该计划不会非常大。
	 */
	plancxt = AllocSetContextCreate(parentcxt,
									"SPI Plan",
									ALLOCSET_SMALL_SIZES);
	oldcxt = MemoryContextSwitchTo(plancxt);

	/* 将 _SPI_plan 结构体及其附属数据复制到新上下文中 */
	newplan = palloc0_object(_SPI_plan);
	newplan->magic = _SPI_PLAN_MAGIC;
	newplan->plancxt = plancxt;
	newplan->parse_mode = plan->parse_mode;
	newplan->cursor_options = plan->cursor_options;
	newplan->nargs = plan->nargs;
	if (plan->nargs > 0)
	{
		newplan->argtypes = palloc_array(Oid, plan->nargs);
		memcpy(newplan->argtypes, plan->argtypes, plan->nargs * sizeof(Oid));
	}
	else
		newplan->argtypes = NULL;
	newplan->parserSetup = plan->parserSetup;
	newplan->parserSetupArg = plan->parserSetupArg;

	/*
	 * 将所有 CachedPlanSource 重新挂载到过程上下文中。理论上这可能因 palloc
	 * 而在中途失败，但我们不太在意，因为出错时过程上下文和执行器上下文都会
	 * 销毁。
	 */
	foreach(lc, plan->plancache_list)
	{
		CachedPlanSource *plansource = (CachedPlanSource *) lfirst(lc);

		CachedPlanSetParentContext(plansource, parentcxt);

		/* 构建新列表，使列表单元格位于 plancxt 中 */
		newplan->plancache_list = lappend(newplan->plancache_list, plansource);
	}

	MemoryContextSwitchTo(oldcxt);

	/* 为安全起见，将 CachedPlanSource 从临时计划中断开链接 */
	plan->plancache_list = NIL;

	return newplan;
}

/*
 * 制作给定计划的 "已保存" 副本。
 */
static SPIPlanPtr
_SPI_save_plan(SPIPlanPtr plan)
{
	SPIPlanPtr	newplan;
	MemoryContext plancxt;
	MemoryContext oldcxt;
	ListCell   *lc;

	/* 一次性计划无法保存 */
	Assert(!plan->oneshot);

	/*
	 * 为该计划创建一个内存上下文。我们预期该计划不会非常大，因此使用小于默认值的
	 * 分配参数。在我们完成全部复制之前，它是一个临时上下文。
	 */
	plancxt = AllocSetContextCreate(CurrentMemoryContext,
									"SPI Plan",
									ALLOCSET_SMALL_SIZES);
	oldcxt = MemoryContextSwitchTo(plancxt);

	/* 将 SPI 计划复制到它自己的上下文中 */
	newplan = palloc0_object(_SPI_plan);
	newplan->magic = _SPI_PLAN_MAGIC;
	newplan->plancxt = plancxt;
	newplan->parse_mode = plan->parse_mode;
	newplan->cursor_options = plan->cursor_options;
	newplan->nargs = plan->nargs;
	if (plan->nargs > 0)
	{
		newplan->argtypes = palloc_array(Oid, plan->nargs);
		memcpy(newplan->argtypes, plan->argtypes, plan->nargs * sizeof(Oid));
	}
	else
		newplan->argtypes = NULL;
	newplan->parserSetup = plan->parserSetup;
	newplan->parserSetupArg = plan->parserSetupArg;

	/* 复制所有 plancache 条目 */
	foreach(lc, plan->plancache_list)
	{
		CachedPlanSource *plansource = (CachedPlanSource *) lfirst(lc);
		CachedPlanSource *newsource;

		newsource = CopyCachedPlan(plansource);
		newplan->plancache_list = lappend(newplan->plancache_list, newsource);
	}

	MemoryContextSwitchTo(oldcxt);

	/*
	 * 将其标记为已保存，重新挂载到 CacheMemoryContext 下，并将所有组成
	 * CachedPlanSource 标记为已保存。该序列不会在中途失败，因此不存在长期
	 * 内存泄漏的风险。
	 */
	newplan->saved = true;
	MemoryContextSetParent(newplan->plancxt, CacheMemoryContext);

	foreach(lc, newplan->plancache_list)
	{
		CachedPlanSource *plansource = (CachedPlanSource *) lfirst(lc);

		SaveCachedPlan(plansource);
	}

	return newplan;
}

/*
 * 按名称内部查找临时命名关系。
 */
static EphemeralNamedRelation
_SPI_find_ENR_by_name(const char *name)
{
	/* 内部静态函数；任何错误都是 SPI 本身的缺陷 */
	Assert(name != NULL);

	/* 如果未添加过 tuplestore，则快速退出 */
	if (_SPI_current->queryEnv == NULL)
		return NULL;

	return get_ENR(_SPI_current->queryEnv, name);
}

/*
 * 注册一个临时命名关系，供后续使用此 SPI 连接的规划器和执行器使用。
 */
int
SPI_register_relation(EphemeralNamedRelation enr)
{
	EphemeralNamedRelation match;
	int			res;

	if (enr == NULL || enr->md.name == NULL)
		return SPI_ERROR_ARGUMENT;

	res = _SPI_begin_call(false);	/* 保留当前内存上下文 */
	if (res < 0)
		return res;

	match = _SPI_find_ENR_by_name(enr->md.name);
	if (match)
		res = SPI_ERROR_REL_DUPLICATE;
	else
	{
		if (_SPI_current->queryEnv == NULL)
			_SPI_current->queryEnv = create_queryEnv();

		register_ENR(_SPI_current->queryEnv, enr);
		res = SPI_OK_REL_REGISTER;
	}

	_SPI_end_call(false);

	return res;
}

/*
 * 按名称注销临时命名关系。这可能是一个很少使用的函数，因为 SPI_finish 会
 * 自动清除它。
 */
int
SPI_unregister_relation(const char *name)
{
	EphemeralNamedRelation match;
	int			res;

	if (name == NULL)
		return SPI_ERROR_ARGUMENT;

	res = _SPI_begin_call(false);	/* 保留当前内存上下文 */
	if (res < 0)
		return res;

	match = _SPI_find_ENR_by_name(name);
	if (match)
	{
		unregister_ENR(_SPI_current->queryEnv, match->md.name);
		res = SPI_OK_REL_UNREGISTER;
	}
	else
		res = SPI_ERROR_REL_NOT_FOUND;

	_SPI_end_call(false);

	return res;
}

/*
 * 使用此 SPI 连接注册来自 'tdata' 的临时关系。这应该由 PL 实现的触发器
 * 处理程序在连接后调用，以便过渡表对此连接中运行的任何查询可见。
 */
int
SPI_register_trigger_data(TriggerData *tdata)
{
	if (tdata == NULL)
		return SPI_ERROR_ARGUMENT;

	if (tdata->tg_newtable)
	{
		EphemeralNamedRelation enr =
			palloc_object(EphemeralNamedRelationData);
		int			rc;

		enr->md.name = tdata->tg_trigger->tgnewtable;
		enr->md.reliddesc = tdata->tg_relation->rd_id;
		enr->md.tupdesc = NULL;
		enr->md.enrtype = ENR_NAMED_TUPLESTORE;
		enr->md.enrtuples = tuplestore_tuple_count(tdata->tg_newtable);
		enr->reldata = tdata->tg_newtable;
		rc = SPI_register_relation(enr);
		if (rc != SPI_OK_REL_REGISTER)
			return rc;
	}

	if (tdata->tg_oldtable)
	{
		EphemeralNamedRelation enr =
			palloc_object(EphemeralNamedRelationData);
		int			rc;

		enr->md.name = tdata->tg_trigger->tgoldtable;
		enr->md.reliddesc = tdata->tg_relation->rd_id;
		enr->md.tupdesc = NULL;
		enr->md.enrtype = ENR_NAMED_TUPLESTORE;
		enr->md.enrtuples = tuplestore_tuple_count(tdata->tg_oldtable);
		enr->reldata = tdata->tg_oldtable;
		rc = SPI_register_relation(enr);
		if (rc != SPI_OK_REL_REGISTER)
			return rc;
	}

	return SPI_OK_TD_REGISTER;
}
