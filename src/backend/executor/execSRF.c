/*-------------------------------------------------------------------------
 *
 * execSRF.c
 * 	  实现集合返回函数 API 的例程
 *
 * 本文件服务于 nodeFunctionscan.c 和 nodeProjectSet.c，根据 ReturnSetInfo
 * API 提供调用集合返回函数的公共代码。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/executor/execSRF.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/htup_details.h"
#include "catalog/objectaccess.h"
#include "catalog/pg_proc.h"
#include "funcapi.h"
#include "miscadmin.h"
#include "nodes/nodeFuncs.h"
#include "parser/parse_coerce.h"
#include "pgstat.h"
#include "utils/acl.h"
#include "utils/builtins.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"
#include "utils/tuplestore.h"
#include "utils/typcache.h"


/* 静态函数声明 */
static void init_sexpr(Oid foid, Oid input_collation, Expr *node,
					   SetExprState *sexpr, PlanState *parent,
					   MemoryContext sexprCxt, bool allowSRF, bool needDescForSRF);
static void ShutdownSetExpr(Datum arg);
static void ExecEvalFuncArgs(FunctionCallInfo fcinfo,
							 List *argList, ExprContext *econtext);
static void ExecPrepareTuplestoreResult(SetExprState *sexpr,
										ExprContext *econtext,
										Tuplestorestate *resultStore,
										TupleDesc resultDesc);
static void tupledesc_match(TupleDesc dst_tupdesc, TupleDesc src_tupdesc);


/*
 * 准备 FROM（ROWS FROM）中的函数调用以供执行。
 *
 * 此函数由 nodeFunctionscan.c 使用。
 */
SetExprState *
ExecInitTableFunctionResult(Expr *expr,
							ExprContext *econtext, PlanState *parent)
{
	SetExprState *state = makeNode(SetExprState);

	state->funcReturnsSet = false;
	state->expr = expr;
	state->func.fn_oid = InvalidOid;

	/*
	 * 通常传入的表达式树是 FuncExpr，因为语法只允许表函数引用的顶层出现函数
	 * 调用。不过，如果该函数不返回集合，规划器可能已经通过常量折叠或内联替换
	 * 了该函数调用。因此，如果看到任何其他类型的表达式节点，就通过通用的
	 * ExecEvalExpr() 代码执行它。不过，该代码路径不支持嵌在表达式内部的集合
	 * 返回函数。
	 */
	if (IsA(expr, FuncExpr))
	{
		FuncExpr   *func = (FuncExpr *) expr;

		state->funcReturnsSet = func->funcretset;
		state->args = ExecInitExprList(func->args, parent);

		init_sexpr(func->funcid, func->inputcollid, expr, state, parent,
				   econtext->ecxt_per_query_memory, func->funcretset, false);
	}
	else
	{
		state->elidedFuncState = ExecInitExpr(expr, parent);
	}

	return state;
}

/*
 * 		ExecMakeTableFunctionResult
 *
 * 求值表函数，并在 Tuplestore 对象中生成物化结果。
 *
 * 此函数由 nodeFunctionscan.c 使用。
 */
Tuplestorestate *
ExecMakeTableFunctionResult(SetExprState *setexpr,
							ExprContext *econtext,
							MemoryContext argContext,
							TupleDesc expectedDesc,
							bool randomAccess)
{
	Tuplestorestate *tupstore = NULL;
	TupleDesc	tupdesc = NULL;
	Oid			funcrettype;
	bool		returnsTuple;
	bool		returnsSet = false;
	FunctionCallInfo fcinfo;
	PgStat_FunctionCallUsage fcusage;
	ReturnSetInfo rsinfo;
	HeapTupleData tmptup;
	MemoryContext callerContext;
	bool		first_time = true;

	/*
	 * 在合适的内存上下文中执行每表函数操作。
	 *
	 * FunctionCallInfo 需要跨越对 ValuePerCall 函数的所有调用而存活，因此不能
	 * 在每元组上下文中分配。类似地，函数参数需要在生命周期长于每元组上下文的
	 * 上下文中求值：否则在内层循环重置每元组上下文时，参数值就会消失。由于
	 * 调用方的 CurrentMemoryContext 通常是查询级生命周期的上下文，我们不希望
	 * 在那里泄漏内存。我们要求调用方传入一个独立的内存上下文用于此事，每次
	 * 经过此处时都可以重置它，以避免内存膨胀。
	 */
	MemoryContextReset(argContext);
	callerContext = MemoryContextSwitchTo(argContext);

	funcrettype = exprType((Node *) setexpr->expr);

	returnsTuple = type_is_rowtype(funcrettype);

	/*
	 * 准备用于通信的 resultinfo 节点。即使不预期集合结果，我们也会这样做，
	 * 以便能够传递 expectedDesc。在通用表达式情况下，表达式实际上看不到该
	 * resultinfo，但我们仍然要设置它，因为我们会将其中的某些字段用作自己的
	 * 状态变量。
	 */
	rsinfo.type = T_ReturnSetInfo;
	rsinfo.econtext = econtext;
	rsinfo.expectedDesc = expectedDesc;
	rsinfo.allowedModes = (int) (SFRM_ValuePerCall | SFRM_Materialize | SFRM_Materialize_Preferred);
	if (randomAccess)
		rsinfo.allowedModes |= (int) SFRM_Materialize_Random;
	rsinfo.returnMode = SFRM_ValuePerCall;
	/* isDone 在下面填充 */
	rsinfo.setResult = NULL;
	rsinfo.setDesc = NULL;

	fcinfo = palloc(SizeForFunctionCallInfo(list_length(setexpr->args)));

	/*
	 * 通常传入的表达式树是 SetExprState，因为语法只允许表函数引用的顶层出现
	 * 函数调用。不过，如果该函数不返回集合，规划器可能已经通过常量折叠或内联
	 * 替换了该函数调用。因此，如果看到任何其他类型的表达式节点，就通过通用的
	 * ExecEvalExpr() 代码执行它；唯一区别是，我们没有机会向嵌在表达式内部的
	 * 任何函数传递特殊的 ReturnSetInfo。
	 */
	if (!setexpr->elidedFuncState)
	{
		/*
		 * 此路径与 ExecMakeFunctionResultSet 类似。
		 */
		returnsSet = setexpr->funcReturnsSet;
		InitFunctionCallInfoData(*fcinfo, &(setexpr->func),
								 list_length(setexpr->args),
								 setexpr->fcinfo->fncollation,
								 NULL, (Node *) &rsinfo);
		/* 求值函数的参数列表 */
		Assert(CurrentMemoryContext == argContext);
		ExecEvalFuncArgs(fcinfo, setexpr->args, econtext);

		/*
		 * 如果函数是严格（strict）的，且存在任何 NULL 参数，则跳过调用该函数，
		 * 并按返回 NULL 处理（在返回集合的情况下，按返回空集合处理）。
		 */
		if (setexpr->func.fn_strict)
		{
			int			i;

			for (i = 0; i < fcinfo->nargs; i++)
			{
				if (fcinfo->args[i].isnull)
					goto no_function_result;
			}
		}
	}
	else
	{
		/* 将 setexpr 视为通用表达式 */
		InitFunctionCallInfoData(*fcinfo, NULL, 0, InvalidOid, NULL, NULL);
	}

	/*
	 * 切换到短生命周期的内存上下文以调用函数或表达式。
	 */
	MemoryContextSwitchTo(econtext->ecxt_per_tuple_memory);

	/*
	 * 循环处理 ValuePerCall 协议（这也是通用 ExecEvalExpr 路径所需的相同行为）。
	 */
	for (;;)
	{
		Datum		result;

		CHECK_FOR_INTERRUPTS();

		/*
		 * 在每次调用函数或表达式之前重置每元组内存上下文。这可以清理函数在调用
		 * 期间可能泄漏的任何局部内存。
		 */
		ResetExprContext(econtext);

		/* 调用一次函数或表达式 */
		if (!setexpr->elidedFuncState)
		{
			pgstat_init_function_usage(fcinfo, &fcusage);

			fcinfo->isnull = false;
			rsinfo.isDone = ExprSingleResult;
			result = FunctionCallInvoke(fcinfo);

			pgstat_end_function_usage(&fcusage,
									  rsinfo.isDone != ExprMultipleResult);
		}
		else
		{
			result =
				ExecEvalExpr(setexpr->elidedFuncState, econtext, &fcinfo->isnull);
			rsinfo.isDone = ExprSingleResult;
		}

		/* 函数想要使用哪种协议？ */
		if (rsinfo.returnMode == SFRM_ValuePerCall)
		{
			/*
			 * 检查结果集是否结束。
			 */
			if (rsinfo.isDone == ExprEndResult)
				break;

			/*
			 * 如果是第一次经过此处，则为结果构建 tuplestore。对于标量函数结果类型，
			 * 同时构建合适的 tupdesc。
			 */
			if (first_time)
			{
				MemoryContext oldcontext =
					MemoryContextSwitchTo(econtext->ecxt_per_query_memory);

				tupstore = tuplestore_begin_heap(randomAccess, false, work_mem);
				rsinfo.setResult = tupstore;
				if (!returnsTuple)
				{
					tupdesc = CreateTemplateTupleDesc(1);
					TupleDescInitEntry(tupdesc,
									   (AttrNumber) 1,
									   "column",
									   funcrettype,
									   -1,
									   0);
					TupleDescFinalize(tupdesc);
					rsinfo.setDesc = tupdesc;
				}
				MemoryContextSwitchTo(oldcontext);
			}

			/*
			 * 存储当前结果集项。
			 */
			if (returnsTuple)
			{
				if (!fcinfo->isnull)
				{
					HeapTupleHeader td = DatumGetHeapTupleHeader(result);

					if (tupdesc == NULL)
					{
						MemoryContext oldcontext =
							MemoryContextSwitchTo(econtext->ecxt_per_query_memory);

						/*
						 * 这是函数返回的第一个非 NULL 结果。使用嵌入在行类型 Datum 中的类型信息
						 * 查找所需的 tupdesc。为该查询制作一份副本。
						 */
						tupdesc = lookup_rowtype_tupdesc_copy(HeapTupleHeaderGetTypeId(td),
															  HeapTupleHeaderGetTypMod(td));
						rsinfo.setDesc = tupdesc;
						MemoryContextSwitchTo(oldcontext);
					}
					else
					{
						/*
						 * 验证后续返回的所有行都具有相同的子类型；当类型为 RECORD 时这是必需的。
						 */
						if (HeapTupleHeaderGetTypeId(td) != tupdesc->tdtypeid ||
							HeapTupleHeaderGetTypMod(td) != tupdesc->tdtypmod)
							ereport(ERROR,
									(errcode(ERRCODE_DATATYPE_MISMATCH),
									 errmsg("rows returned by function are not all of the same row type")));
					}

					/*
					 * tuplestore_puttuple 需要一个 HeapTuple，而不是裸的 HeapTupleHeader，
					 * 但它并不需要全部字段。
					 */
					tmptup.t_len = HeapTupleHeaderGetDatumLength(td);
					tmptup.t_data = td;

					tuplestore_puttuple(tupstore, &tmptup);
				}
				else
				{
					/*
					 * 返回元组的函数给出了 NULL 结果；将其扩展为全空值行。我们依赖
					 * expectedDesc 来构造这样的行。（注意：如果 tuplestore_putvalues 保存了
					 * 所提供描述符中的 tdtypeid/tdtypmod，这里就会有问题，因为它们可能与
					 * 函数本身返回的不一致。但它并不会保存。）
					 */
					int			natts = expectedDesc->natts;
					bool	   *nullflags;

					nullflags = (bool *) palloc(natts * sizeof(bool));
					memset(nullflags, true, natts * sizeof(bool));
					tuplestore_putvalues(tupstore, expectedDesc, NULL, nullflags);
				}
			}
			else
			{
				/* 标量类型情况：直接存储函数结果 */
				tuplestore_putvalues(tupstore, tupdesc, &result, &fcinfo->isnull);
			}

			/*
			 * 是否已经完成？
			 */
			if (rsinfo.isDone != ExprMultipleResult)
				break;

			/*
			 * 检查集合返回函数是否已正确声明。（注意：由于历史原因，如果非 SRF 返回
			 * ExprEndResult，我们不报错，而是按返回 NULL 处理。）
			 */
			if (!returnsSet)
				ereport(ERROR,
						(errcode(ERRCODE_E_R_I_E_SRF_PROTOCOL_VIOLATED),
						 errmsg("table-function protocol for value-per-call mode was not followed")));
		}
		else if (rsinfo.returnMode == SFRM_Materialize)
		{
			/* 检查我们是否与函数作者的预期一致 */
			if (!first_time || rsinfo.isDone != ExprSingleResult || !returnsSet)
				ereport(ERROR,
						(errcode(ERRCODE_E_R_I_E_SRF_PROTOCOL_VIOLATED),
						 errmsg("table-function protocol for materialize mode was not followed")));
			/* 集合结果求值完成 */
			break;
		}
		else
			ereport(ERROR,
					(errcode(ERRCODE_E_R_I_E_SRF_PROTOCOL_VIOLATED),
					 errmsg("unrecognized table-function returnMode: %d",
							(int) rsinfo.returnMode)));

		first_time = false;
	}

no_function_result:

	/*
	 * 如果我们没有从函数获得任何内容（即空集合或 NULL 结果），就必须创建用于
	 * 返回的 tuplestore；如果它是非集合返回函数，则插入单个全空值行。与上面
	 * 一样，我们依赖 expectedDesc 来构造这个虚拟行。
	 */
	if (rsinfo.setResult == NULL)
	{
		MemoryContext oldcontext =
			MemoryContextSwitchTo(econtext->ecxt_per_query_memory);

		tupstore = tuplestore_begin_heap(randomAccess, false, work_mem);
		rsinfo.setResult = tupstore;
		MemoryContextSwitchTo(oldcontext);

		if (!returnsSet)
		{
			int			natts = expectedDesc->natts;
			bool	   *nullflags;

			nullflags = (bool *) palloc(natts * sizeof(bool));
			memset(nullflags, true, natts * sizeof(bool));
			tuplestore_putvalues(tupstore, expectedDesc, NULL, nullflags);
		}
	}

	/*
	 * 如果函数提供了 tupdesc，则交叉检查它。实际上我们只需要对返回 RECORD 的
	 * 函数这样做，但反正总是检查也无妨。
	 */
	if (rsinfo.setDesc)
	{
		tupledesc_match(expectedDesc, rsinfo.setDesc);

		/*
		 * 如果它是动态分配的 TupleDesc，则释放它：它通常是在每查询上下文中分配的，
		 * 因此我们必须避免在多次使用过程中发生泄漏。
		 */
		if (rsinfo.setDesc->tdrefcount == -1)
			FreeTupleDesc(rsinfo.setDesc);
	}

	MemoryContextSwitchTo(callerContext);

	/* 全部完成，返回 tuplestore */
	return rsinfo.setResult;
}


/*
 * 准备目标列表中的 SRF 函数调用以供执行。
 *
 * 此函数由 nodeProjectSet.c 使用。
 */
SetExprState *
ExecInitFunctionResultSet(Expr *expr,
						  ExprContext *econtext, PlanState *parent)
{
	SetExprState *state = makeNode(SetExprState);

	state->funcReturnsSet = true;
	state->expr = expr;
	state->func.fn_oid = InvalidOid;

	/*
	 * 初始化元数据。该表达式节点可能是 FuncExpr 或 OpExpr。
	 */
	if (IsA(expr, FuncExpr))
	{
		FuncExpr   *func = (FuncExpr *) expr;

		state->args = ExecInitExprList(func->args, parent);
		init_sexpr(func->funcid, func->inputcollid, expr, state, parent,
				   econtext->ecxt_per_query_memory, true, true);
	}
	else if (IsA(expr, OpExpr))
	{
		OpExpr	   *op = (OpExpr *) expr;

		state->args = ExecInitExprList(op->args, parent);
		init_sexpr(op->opfuncid, op->inputcollid, expr, state, parent,
				   econtext->ecxt_per_query_memory, true, true);
	}
	else
		elog(ERROR, "unrecognized node type: %d",
			 (int) nodeTag(expr));

	/* 除非所选函数返回集合，否则不应该到达这里 */
	Assert(state->func.fn_retset);

	return state;
}

/*
 * 		ExecMakeFunctionResultSet
 *
 * 求值集合返回函数的参数，然后调用函数本身。参数表达式中不能包含集合返回
 * 函数（规划器应该已经将它们的求值分离出去了）。
 *
 * 此函数应当在短生命周期（每元组）上下文中调用，而 argContext 需要存活到
 * 所有行都已返回（即 *isDone 设为 ExprEndResult 或 ExprSingleResult）。
 *
 * 此函数由 nodeProjectSet.c 使用。
 */
Datum
ExecMakeFunctionResultSet(SetExprState *fcache,
						  ExprContext *econtext,
						  MemoryContext argContext,
						  bool *isNull,
						  ExprDoneCond *isDone)
{
	List	   *arguments;
	Datum		result;
	FunctionCallInfo fcinfo;
	PgStat_FunctionCallUsage fcusage;
	ReturnSetInfo rsinfo;
	bool		callit;
	int			i;

restart:

	/* 防止因表达式过于复杂导致栈溢出 */
	check_stack_depth();

	/*
	 * 如果之前的函数调用以 tuplestore 形式返回了集合结果，则继续从 tuplestore
	 * 中读取行，直到读空为止。
	 */
	if (fcache->funcResultStore)
	{
		TupleTableSlot *slot = fcache->funcResultSlot;
		MemoryContext oldContext;
		bool		foundTup;

		/*
		 * 必须确保槽中的元组存活足够长的时间，否则清空槽时可能会尝试释放已经释放
		 * 的内存。
		 */
		oldContext = MemoryContextSwitchTo(slot->tts_mcxt);
		foundTup = tuplestore_gettupleslot(fcache->funcResultStore, true, false,
										   fcache->funcResultSlot);
		MemoryContextSwitchTo(oldContext);

		if (foundTup)
		{
			*isDone = ExprMultipleResult;
			if (fcache->funcReturnsTuple)
			{
				/* 我们必须将整个元组作为 Datum 返回。 */
				*isNull = false;
				return ExecFetchSlotHeapTupleDatum(fcache->funcResultSlot);
			}
			else
			{
				/* 提取第一列并将其作为标量返回。 */
				return slot_getattr(fcache->funcResultSlot, 1, isNull);
			}
		}
		/* tuplestore 已耗尽，因此进行清理 */
		tuplestore_end(fcache->funcResultStore);
		fcache->funcResultStore = NULL;
		*isDone = ExprEndResult;
		*isNull = true;
		return (Datum) 0;
	}

	/*
	 * arguments 是一个表达式列表，在传递给函数管理器之前需要先求值。如果上一次
	 * 调用已经完成了求值（即我们正在继续求值一个集合值函数），则跳过求值。
	 * 否则，将当前参数值收集到 fcinfo 中。
	 *
	 * 参数必须保存在至少能存活到该 SRF 返回全部行之后的内存上下文中，否则
	 * ValuePerCall SRF 在返回第一行之后将会引用已释放的内存。
	 */
	fcinfo = fcache->fcinfo;
	arguments = fcache->args;
	if (!fcache->setArgsValid)
	{
		MemoryContext oldContext = MemoryContextSwitchTo(argContext);

		ExecEvalFuncArgs(fcinfo, arguments, econtext);
		MemoryContextSwitchTo(oldContext);
	}
	else
	{
		/* 重置标志（下面可能会再次设置它） */
		fcache->setArgsValid = false;
	}

	/*
	 * 现在调用函数，传入已求值的参数值。
	 */

	/* 准备用于通信的 resultinfo 节点。 */
	fcinfo->resultinfo = (Node *) &rsinfo;
	rsinfo.type = T_ReturnSetInfo;
	rsinfo.econtext = econtext;
	rsinfo.expectedDesc = fcache->funcResultDesc;
	rsinfo.allowedModes = (int) (SFRM_ValuePerCall | SFRM_Materialize);
	/* 注意我们没有设置 SFRM_Materialize_Random 或 _Preferred */
	rsinfo.returnMode = SFRM_ValuePerCall;
	/* isDone 在下面填充 */
	rsinfo.setResult = NULL;
	rsinfo.setDesc = NULL;

	/*
	 * 如果函数是严格的，且存在任何 NULL 参数，则跳过调用该函数。
	 */
	callit = true;
	if (fcache->func.fn_strict)
	{
		for (i = 0; i < fcinfo->nargs; i++)
		{
			if (fcinfo->args[i].isnull)
			{
				callit = false;
				break;
			}
		}
	}

	if (callit)
	{
		pgstat_init_function_usage(fcinfo, &fcusage);

		fcinfo->isnull = false;
		rsinfo.isDone = ExprSingleResult;
		result = FunctionCallInvoke(fcinfo);
		*isNull = fcinfo->isnull;
		*isDone = rsinfo.isDone;

		pgstat_end_function_usage(&fcusage,
								  rsinfo.isDone != ExprMultipleResult);
	}
	else
	{
		/* 对于严格的 SRF，NULL 的结果是一个空集合 */
		result = (Datum) 0;
		*isNull = true;
		*isDone = ExprEndResult;
	}

	/* 函数想要使用哪种协议？ */
	if (rsinfo.returnMode == SFRM_ValuePerCall)
	{
		if (*isDone != ExprEndResult)
		{
			/*
			 * 保存当前参数值，以便在下一次调用时复用。
			 */
			if (*isDone == ExprMultipleResult)
			{
				fcache->setArgsValid = true;
				/* 如果尚未注册清理回调，则进行注册 */
				if (!fcache->shutdown_reg)
				{
					RegisterExprContextCallback(econtext,
												ShutdownSetExpr,
												PointerGetDatum(fcache));
					fcache->shutdown_reg = true;
				}
			}
		}
	}
	else if (rsinfo.returnMode == SFRM_Materialize)
	{
		/* 检查我们是否与函数作者的预期一致 */
		if (rsinfo.isDone != ExprSingleResult)
			ereport(ERROR,
					(errcode(ERRCODE_E_R_I_E_SRF_PROTOCOL_VIOLATED),
					 errmsg("table-function protocol for materialize mode was not followed")));
		if (rsinfo.setResult != NULL)
		{
			/* 准备从 tuplestore 返回值 */
			ExecPrepareTuplestoreResult(fcache, econtext,
										rsinfo.setResult,
										rsinfo.setDesc);
			/* 跳回顶部，开始从 tuplestore 返回结果 */
			goto restart;
		}
		/* 如果 setResult 仍为空，则将其视为空集合 */
		*isDone = ExprEndResult;
		*isNull = true;
		result = (Datum) 0;
	}
	else
		ereport(ERROR,
				(errcode(ERRCODE_E_R_I_E_SRF_PROTOCOL_VIOLATED),
				 errmsg("unrecognized table-function returnMode: %d",
						(int) rsinfo.returnMode)));

	return result;
}


/*
 * init_sexpr - 在首次使用时初始化 SetExprState 节点
 */
static void
init_sexpr(Oid foid, Oid input_collation, Expr *node,
		   SetExprState *sexpr, PlanState *parent,
		   MemoryContext sexprCxt, bool allowSRF, bool needDescForSRF)
{
	AclResult	aclresult;
	size_t		numargs = list_length(sexpr->args);

	/* 检查调用函数的权限 */
	aclresult = object_aclcheck(ProcedureRelationId, foid, GetUserId(), ACL_EXECUTE);
	if (aclresult != ACLCHECK_OK)
		aclcheck_error(aclresult, OBJECT_FUNCTION, get_func_name(foid));
	InvokeFunctionExecuteHook(foid);

	/*
	 * 对 nargs 进行安全检查。正常情况下这永远不会失败，因为解析器应该更早
	 * 检查。但如果编译服务器时使用的 FUNC_MAX_ARGS 小于 pg_proc 中声明的
	 * 某些函数参数个数，可能会失败？
	 */
	if (list_length(sexpr->args) > FUNC_MAX_ARGS)
		ereport(ERROR,
				(errcode(ERRCODE_TOO_MANY_ARGUMENTS),
				 errmsg_plural("cannot pass more than %d argument to a function",
							   "cannot pass more than %d arguments to a function",
							   FUNC_MAX_ARGS,
							   FUNC_MAX_ARGS)));

	/* 设置主要的 fmgr 查找信息 */
	fmgr_info_cxt(foid, &(sexpr->func), sexprCxt);
	fmgr_info_set_expr((Node *) sexpr->expr, &(sexpr->func));

	/* 同时初始化函数调用参数结构 */
	sexpr->fcinfo =
		(FunctionCallInfo) palloc(SizeForFunctionCallInfo(numargs));
	InitFunctionCallInfoData(*sexpr->fcinfo, &(sexpr->func),
							 numargs,
							 input_collation, NULL, NULL);

	/* 如果函数返回集合，检查调用方是否允许 */
	if (sexpr->func.fn_retset && !allowSRF)
		ereport(ERROR,
				(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
				 errmsg("set-valued function called in context that cannot accept a set"),
				 parent ? executor_errposition(parent->state,
											   exprLocation((Node *) node)) : 0));

	/* 否则，调用方应该已经正确标记了 sexpr */
	Assert(sexpr->func.fn_retset == sexpr->funcReturnsSet);

	/* 如果函数返回集合，准备预期的元组描述符 */
	if (sexpr->func.fn_retset && needDescForSRF)
	{
		TypeFuncClass functypclass;
		Oid			funcrettype;
		TupleDesc	tupdesc;
		MemoryContext oldcontext;

		functypclass = get_expr_result_type(sexpr->func.fn_expr,
											&funcrettype,
											&tupdesc);

		/* 必须将 tupdesc 保存在 sexpr 的上下文中 */
		oldcontext = MemoryContextSwitchTo(sexprCxt);

		if (functypclass == TYPEFUNC_COMPOSITE ||
			functypclass == TYPEFUNC_COMPOSITE_DOMAIN)
		{
			/* 复合数据类型，例如表的行类型 */
			Assert(tupdesc);
			/* 为了安全，必须从 typcache 中复制一份 */
			sexpr->funcResultDesc = CreateTupleDescCopy(tupdesc);
			sexpr->funcReturnsTuple = true;
		}
		else if (functypclass == TYPEFUNC_SCALAR)
		{
			/* 基本数据类型，即标量 */
			tupdesc = CreateTemplateTupleDesc(1);
			TupleDescInitEntry(tupdesc,
							   (AttrNumber) 1,
							   NULL,
							   funcrettype,
							   -1,
							   0);
			TupleDescFinalize(tupdesc);
			sexpr->funcResultDesc = tupdesc;
			sexpr->funcReturnsTuple = false;
		}
		else if (functypclass == TYPEFUNC_RECORD)
		{
			/* 如果函数不需要 expectedDesc，这样就可以工作 */
			sexpr->funcResultDesc = NULL;
			sexpr->funcReturnsTuple = true;
		}
		else
		{
			/* 否则，如果函数需要 expectedDesc，我们将会失败 */
			sexpr->funcResultDesc = NULL;
		}

		MemoryContextSwitchTo(oldcontext);
	}
	else
		sexpr->funcResultDesc = NULL;

	/* 初始化其余状态 */
	sexpr->funcResultStore = NULL;
	sexpr->funcResultSlot = NULL;
	sexpr->shutdown_reg = false;
}

/*
 * 回调函数，用于在 SetExprState 运行完成之前需要关闭它时进行清理
 */
static void
ShutdownSetExpr(Datum arg)
{
	SetExprState *sexpr = castNode(SetExprState, DatumGetPointer(arg));

	/* 如果我们有槽，确保它释放持有的任何 tuplestore 指针 */
	if (sexpr->funcResultSlot)
		ExecClearTuple(sexpr->funcResultSlot);

	/* 释放任何已打开的 tuplestore */
	if (sexpr->funcResultStore)
		tuplestore_end(sexpr->funcResultStore);
	sexpr->funcResultStore = NULL;

	/* 清除任何活跃的集合参数状态 */
	sexpr->setArgsValid = false;

	/* execUtils 会注销该回调... */
	sexpr->shutdown_reg = false;
}

/*
 * 求值函数的参数。
 */
static void
ExecEvalFuncArgs(FunctionCallInfo fcinfo,
				 List *argList,
				 ExprContext *econtext)
{
	int			i;
	ListCell   *arg;

	i = 0;
	foreach(arg, argList)
	{
		ExprState  *argstate = (ExprState *) lfirst(arg);

		fcinfo->args[i].value = ExecEvalExpr(argstate,
											 econtext,
											 &fcinfo->args[i].isnull);
		i++;
	}

	Assert(i == fcinfo->nargs);
}

/*
 * 		ExecPrepareTuplestoreResult
 *
 * ExecMakeFunctionResultSet 的子例程：准备从 tuplestore 函数结果中提取
 * 行。我们必须设置 funcResultSlot（除非在之前的调用周期中已完成），并验证
 * 函数返回了预期的元组描述符。
 */
static void
ExecPrepareTuplestoreResult(SetExprState *sexpr,
							ExprContext *econtext,
							Tuplestorestate *resultStore,
							TupleDesc resultDesc)
{
	sexpr->funcResultStore = resultStore;

	if (sexpr->funcResultSlot == NULL)
	{
		/* 创建一个槽，以便我们从 tuplestore 中读取数据 */
		TupleDesc	slotDesc;
		MemoryContext oldcontext;

		oldcontext = MemoryContextSwitchTo(sexpr->func.fn_mcxt);

		/*
		 * 如果我们无法从上下文中确定结果行类型，而且函数也没有返回 tupdesc，
		 * 则必须失败报错。
		 */
		if (sexpr->funcResultDesc)
			slotDesc = sexpr->funcResultDesc;
		else if (resultDesc)
		{
			/* 不要假定 resultDesc 是长生命周期的 */
			slotDesc = CreateTupleDescCopy(resultDesc);
		}
		else
		{
			ereport(ERROR,
					(errcode(ERRCODE_FEATURE_NOT_SUPPORTED),
					 errmsg("function returning setof record called in "
							"context that cannot accept type record")));
			slotDesc = NULL;	/* 让编译器保持安静 */
		}

		sexpr->funcResultSlot = MakeSingleTupleTableSlot(slotDesc,
														 &TTSOpsMinimalTuple);
		MemoryContextSwitchTo(oldcontext);
	}

	/*
	 * 如果函数提供了 tupdesc，则交叉检查它。实际上我们只需要对返回 RECORD 的
	 * 函数这样做，但反正总是检查也无妨。
	 */
	if (resultDesc)
	{
		if (sexpr->funcResultDesc)
			tupledesc_match(sexpr->funcResultDesc, resultDesc);

		/*
		 * 如果它是动态分配的 TupleDesc，则释放它：它通常是在每查询上下文中分配的，
		 * 因此我们必须避免在多次使用过程中发生泄漏。
		 */
		if (resultDesc->tdrefcount == -1)
			FreeTupleDesc(resultDesc);
	}

	/* 如果尚未注册清理回调，则进行注册 */
	if (!sexpr->shutdown_reg)
	{
		RegisterExprContextCallback(econtext,
									ShutdownSetExpr,
									PointerGetDatum(sexpr));
		sexpr->shutdown_reg = true;
	}
}

/*
 * 检查函数结果元组类型（src_tupdesc）是否与查询预期的类型（dst_tupdesc）
 * 匹配，或是否可视为匹配。如果不匹配，则调用 ereport 报错。
 *
 * 我们实际上只关心属性数量和数据类型。此外，只要物理存储匹配，我们可以
 * 忽略目标类型中已删除列的类型不匹配。这在一些涉及过期缓存计划的场景中
 * 很有用。
 */
static void
tupledesc_match(TupleDesc dst_tupdesc, TupleDesc src_tupdesc)
{
	int			i;

	if (dst_tupdesc->natts != src_tupdesc->natts)
		ereport(ERROR,
				(errcode(ERRCODE_DATATYPE_MISMATCH),
				 errmsg("function return row and query-specified return row do not match"),
				 errdetail_plural("Returned row contains %d attribute, but query expects %d.",
								  "Returned row contains %d attributes, but query expects %d.",
								  src_tupdesc->natts,
								  src_tupdesc->natts, dst_tupdesc->natts)));

	for (i = 0; i < dst_tupdesc->natts; i++)
	{
		Form_pg_attribute dattr = TupleDescAttr(dst_tupdesc, i);
		Form_pg_attribute sattr = TupleDescAttr(src_tupdesc, i);

		if (IsBinaryCoercible(sattr->atttypid, dattr->atttypid))
			continue;			/* 无需担心 */
		if (!dattr->attisdropped)
			ereport(ERROR,
					(errcode(ERRCODE_DATATYPE_MISMATCH),
					 errmsg("function return row and query-specified return row do not match"),
					 errdetail("Returned type %s at ordinal position %d, but query expects %s.",
							   format_type_be(sattr->atttypid),
							   i + 1,
							   format_type_be(dattr->atttypid))));

		if (dattr->attlen != sattr->attlen ||
			dattr->attalign != sattr->attalign)
			ereport(ERROR,
					(errcode(ERRCODE_DATATYPE_MISMATCH),
					 errmsg("function return row and query-specified return row do not match"),
					 errdetail("Physical storage mismatch on dropped attribute at ordinal position %d.",
							   i + 1)));
	}
}
