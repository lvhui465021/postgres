/*-------------------------------------------------------------------------
 *
 * prepagg.c
 * 	  用于预处理聚合函数调用的例程
 *
 * 如果查询中存在相同的聚合调用，它们只需要计算一次。此外，某些聚合
 * 函数可以共享同一个状态转移状态，因此我们只需要为它们分别调用最终
 * 函数。这些优化与聚合的执行方式无关。
 *
 * preprocess_aggrefs() 检测这些情况，为需要计算的每个聚合和状态转移
 * 状态创建 AggInfo 和 AggTransInfo 结构体，并相应地设置 Aggref 中的
 * "aggno" 和 "transno" 字段。它还会解析多态的状态转移类型，并相应地
 * 设置 "aggtranstype" 字段。
 *
 * XXX：AggInfo 和 AggTransInfo 结构体在规划后会被丢弃，因此执行器
 * 启动时必须执行一些与此处相同的状态转移函数和初始值查找。将来某天，
 * 我们或许想把这些信息传递给 Agg 节点，以节省执行器启动时的开销。
 * 不过 Agg 节点是在规划后期才构建的，因此这并不简单。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 *
 * IDENTIFICATION
 *	  src/backend/optimizer/prep/prepagg.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/htup_details.h"
#include "catalog/pg_aggregate.h"
#include "catalog/pg_type.h"
#include "nodes/nodeFuncs.h"
#include "nodes/pathnodes.h"
#include "optimizer/cost.h"
#include "optimizer/optimizer.h"
#include "optimizer/plancat.h"
#include "optimizer/prep.h"
#include "parser/parse_agg.h"
#include "utils/builtins.h"
#include "utils/datum.h"
#include "utils/fmgroids.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"
#include "utils/syscache.h"

static bool preprocess_aggrefs_walker(Node *node, PlannerInfo *root);
static int	find_compatible_agg(PlannerInfo *root, Aggref *newagg,
								List **same_input_transnos);
static int	find_compatible_trans(PlannerInfo *root, Aggref *newagg,
								  bool shareable,
								  Oid aggtransfn, Oid aggtranstype,
								  int transtypeLen, bool transtypeByVal,
								  Oid aggcombinefn,
								  Oid aggserialfn, Oid aggdeserialfn,
								  Datum initValue, bool initValueIsNull,
								  List *transnos);
static Datum GetAggInitVal(Datum textInitVal, Oid transtype);

/* -----------------
 * 解析所有 Aggref 的状态转移类型，并确定哪些 Aggref 可以共享聚合或
 * 状态转移状态。
 *
 * 关于聚合和状态转移函数的信息收集在 root->agginfos 和
 * root->aggtransinfos 列表中。每个 Aggref 的 "aggtranstype"、"aggno"
 * 和 "aggtransno" 字段都会被填入。
 *
 * 注意：这会原地修改输入表达式中的 Aggref！
 *
 * 我们尝试通过检测重复的聚合函数来进行优化，以便复用其状态和最终值，
 * 而不是不必要地独立重复计算。我们也会检测不同但可以共享相同状态转移
 * 状态的聚合。
 *
 * 场景：
 *
 * 1. 查询中出现相同的聚合函数调用：
 *
 * 	  SELECT SUM(x) FROM ... HAVING SUM(x) > 0
 *
 * 	  由于这些聚合相同，我们只需计算一次该值。两个聚合将共享相同的
 * 	  "aggno" 值。
 *
 * 2. 查询中出现两个不同的聚合函数，但这两个聚合具有相同的参数、
 * 	  状态转移函数和初始值（且大概具有不同的最终函数）：
 *
 * 	  SELECT AVG(x), STDDEV(x) FROM ...
 *
 * 	  在这种情况下，我们必须为不同的聚合创建新的 AggInfo，且需要
 * 	  分别调用最终函数，但只需要运行一次状态转移函数。（这要求最终
 * 	  函数不破坏状态转移状态，不过出于其他原因本来也要求如此。）
 *
 * 要使上述任一优化有效，状态转移阶段使用的所有聚合属性都必须相同，
 * 包括 ORDER BY、DISTINCT 和 FILTER 等任何修饰符，且参数中不得包含
 * 任何易失性（volatile）函数。
 * -----------------
 */
void
preprocess_aggrefs(PlannerInfo *root, Node *clause)
{
	(void) preprocess_aggrefs_walker(clause, root);
}

static void
preprocess_aggref(Aggref *aggref, PlannerInfo *root)
{
	HeapTuple	aggTuple;
	Form_pg_aggregate aggform;
	Oid			aggtransfn;
	Oid			aggfinalfn;
	Oid			aggcombinefn;
	Oid			aggserialfn;
	Oid			aggdeserialfn;
	Oid			aggtranstype;
	int32		aggtranstypmod;
	int32		aggtransspace;
	bool		shareable;
	int			aggno;
	int			transno;
	List	   *same_input_transnos;
	int16		resulttypeLen;
	bool		resulttypeByVal;
	Datum		textInitVal;
	Datum		initValue;
	bool		initValueIsNull;
	bool		transtypeByVal;
	int16		transtypeLen;
	Oid			inputTypes[FUNC_MAX_ARGS];
	int			numArguments;

	Assert(aggref->agglevelsup == 0);

	/*
	 * 从 pg_aggregate 获取有关聚合的信息。注意忽略移动聚合变体是正确的，
	 * 因为这里我们关心的是聚合而不是窗口函数。
	 */
	aggTuple = SearchSysCache1(AGGFNOID,
							   ObjectIdGetDatum(aggref->aggfnoid));
	if (!HeapTupleIsValid(aggTuple))
		elog(ERROR, "cache lookup failed for aggregate %u",
			 aggref->aggfnoid);
	aggform = (Form_pg_aggregate) GETSTRUCT(aggTuple);
	aggtransfn = aggform->aggtransfn;
	aggfinalfn = aggform->aggfinalfn;
	aggcombinefn = aggform->aggcombinefn;
	aggserialfn = aggform->aggserialfn;
	aggdeserialfn = aggform->aggdeserialfn;
	aggtranstype = aggform->aggtranstype;
	aggtransspace = aggform->aggtransspace;

	/*
	 * 解析可能为多态的聚合状态转移类型。
	 */

	/* 提取参数类型（忽略任何 ORDER BY 表达式） */
	numArguments = get_aggregate_argtypes(aggref, inputTypes);

	/* 如果是多态的，则解析状态转移状态的实际类型 */
	aggtranstype = resolve_aggregate_transtype(aggref->aggfnoid,
											   aggtranstype,
											   inputTypes,
											   numArguments);
	aggref->aggtranstype = aggtranstype;

	/*
	 * 如果状态转移状态与第一个被聚合输入具有相同类型，则假定它也具有相同的
	 * typmod（相同的宽度）。这适用于 MAX/MIN 等情况，在其他情况下大概也
	 * 有一定道理。
	 */
	aggtranstypmod = -1;
	if (aggref->args)
	{
		TargetEntry *tle = (TargetEntry *) linitial(aggref->args);

		if (aggtranstype == exprType((Node *) tle->expr))
			aggtranstypmod = exprTypmod((Node *) tle->expr);
	}

	/*
	 * 如果 finalfn 被标记为读写（read-write），我们就不能共享状态转移状态；
	 * 但对于 AGGMODIFY_SHAREABLE 聚合，共享状态是可以的。
	 *
	 * 原则上，在部分聚合中，即使最终函数被标记为读写，我们也可以共享状态
	 * 转移状态，因为部分聚合不执行最终函数。但现在就确定是否会执行部分聚合
	 * 还为时过早。
	 */
	shareable = (aggform->aggfinalmodify != AGGMODIFY_READ_WRITE);

	/* 获取输出值数据类型的信息 */
	get_typlenbyval(aggref->aggtype,
					&resulttypeLen,
					&resulttypeByVal);

	/* 获取初始值 */
	textInitVal = SysCacheGetAttr(AGGFNOID, aggTuple,
								  Anum_pg_aggregate_agginitval,
								  &initValueIsNull);
	if (initValueIsNull)
		initValue = (Datum) 0;
	else
		initValue = GetAggInitVal(textInitVal, aggtranstype);

	ReleaseSysCache(aggTuple);

	/*
	 * 1. 查看这是否与我们已经见过的另一个聚合函数调用相同。
	 */
	aggno = find_compatible_agg(root, aggref, &same_input_transnos);
	if (aggno != -1)
	{
		AggInfo    *agginfo = list_nth_node(AggInfo, root->agginfos, aggno);

		agginfo->aggrefs = lappend(agginfo->aggrefs, aggref);
		transno = agginfo->transno;
	}
	else
	{
		AggInfo    *agginfo = makeNode(AggInfo);

		agginfo->finalfn_oid = aggfinalfn;
		agginfo->aggrefs = list_make1(aggref);
		agginfo->shareable = shareable;

		aggno = list_length(root->agginfos);
		root->agginfos = lappend(root->agginfos, agginfo);

		/*
		 * 对其进行计数，并检查需要有序输入的情况。注意有序集（ordered-set）
		 * 聚合总是有非空的 aggorder。任何有序输入情况也会阻止部分聚合。
		 */
		if (aggref->aggorder != NIL || aggref->aggdistinct != NIL)
		{
			root->numOrderedAggs++;
			root->hasNonPartialAggs = true;
		}

		get_typlenbyval(aggtranstype,
						&transtypeLen,
						&transtypeByVal);

		/*
		 * 2. 查看此聚合是否可以与我们已经初始化的另一个聚合共享状态转移状态。
		 */
		transno = find_compatible_trans(root, aggref, shareable,
										aggtransfn, aggtranstype,
										transtypeLen, transtypeByVal,
										aggcombinefn,
										aggserialfn, aggdeserialfn,
										initValue, initValueIsNull,
										same_input_transnos);
		if (transno == -1)
		{
			AggTransInfo *transinfo = makeNode(AggTransInfo);

			transinfo->args = aggref->args;
			transinfo->aggfilter = aggref->aggfilter;
			transinfo->transfn_oid = aggtransfn;
			transinfo->combinefn_oid = aggcombinefn;
			transinfo->serialfn_oid = aggserialfn;
			transinfo->deserialfn_oid = aggdeserialfn;
			transinfo->aggtranstype = aggtranstype;
			transinfo->aggtranstypmod = aggtranstypmod;
			transinfo->transtypeLen = transtypeLen;
			transinfo->transtypeByVal = transtypeByVal;
			transinfo->aggtransspace = aggtransspace;
			transinfo->initValue = initValue;
			transinfo->initValueIsNull = initValueIsNull;

			transno = list_length(root->aggtransinfos);
			root->aggtransinfos = lappend(root->aggtransinfos, transinfo);

			/*
			 * 检查部分聚合是否可行，除非我们已经发现无法执行部分聚合。
			 */
			if (!root->hasNonPartialAggs)
			{
				/*
				 * 如果没有合并函数，则无法执行部分聚合。
				 */
				if (!OidIsValid(transinfo->combinefn_oid))
					root->hasNonPartialAggs = true;

				/*
				 * 如果我们有任何 transtype 为 INTERNAL 的聚合，则必须检查它们是否具有
				 * 序列化/反序列化函数；如果没有，我们就无法序列化部分聚合的结果。
				 */
				else if (transinfo->aggtranstype == INTERNALOID)
				{

					if (!OidIsValid(transinfo->serialfn_oid) ||
						!OidIsValid(transinfo->deserialfn_oid))
						root->hasNonSerialAggs = true;

					/*
					 * array_agg_serialize 和 array_agg_deserialize 使用非按值传递的聚合
					 * 输入类型的发送和接收函数。被聚合的类型有可能缺少这两个函数中的一个
					 * 或两个。在这种情况下，我们不得允许使用该聚合的序列化和反序列化函数。
					 * 最好不要对此作特例处理，而是在聚合内提供某种支持函数来处理，但目前
					 * 仅为这一个情况这样做似乎有些过度。
					 */
					if ((transinfo->serialfn_oid == F_ARRAY_AGG_SERIALIZE ||
						 transinfo->deserialfn_oid == F_ARRAY_AGG_DESERIALIZE) &&
						!agg_args_support_sendreceive(aggref))
						root->hasNonSerialAggs = true;
				}
			}
		}
		agginfo->transno = transno;
	}

	/*
	 * 填入 Aggref 中的字段（aggtranstype 已在上方设置）
	 */
	aggref->aggno = aggno;
	aggref->aggtransno = transno;
}

static bool
preprocess_aggrefs_walker(Node *node, PlannerInfo *root)
{
	if (node == NULL)
		return false;
	if (IsA(node, Aggref))
	{
		Aggref	   *aggref = (Aggref *) node;

		preprocess_aggref(aggref, root);

		/*
		 * 我们假定解析器已检查过聚合参数、直接参数或过滤子句中不包含聚合
		 * （至少不包含当前层级的聚合）。因此无需递归进入它们中的任何一个。
		 */
		return false;
	}
	Assert(!IsA(node, SubLink));
	return expression_tree_walker(node, preprocess_aggrefs_walker, root);
}


/*
 * find_compatible_agg - 搜索先前初始化的逐 Agg 结构体
 *
 * 搜索先前查看过的聚合，以找到一个与此聚合兼容且具有相同输入参数的
 * 聚合。如果找不到兼容的聚合，则返回 -1。
 *
 * 作为副作用，这还会收集现有、可共享且输入匹配的逐 Trans 结构体列表。
 * 如果找不到相同的 Aggref，该列表稍后会传给 find_compatible_trans，
 * 以查看我们是否至少可以复用另一个聚合的状态值。
 */
static int
find_compatible_agg(PlannerInfo *root, Aggref *newagg,
					List **same_input_transnos)
{
	ListCell   *lc;
	int			aggno;

	*same_input_transnos = NIL;

	/* 如果 aggref 包含易失性函数调用，我们不得复用它 */
	if (contain_volatile_functions((Node *) newagg))
		return -1;

	/*
	 * 搜索已见过的聚合列表。如果找到现有的相同聚合调用，就可以复用它。
	 * 在搜索期间，我们还会收集具有相同输入参数的 Aggref 列表。如果找不到
	 * 匹配的 Aggref，调用方仍有可能复用其中某个聚合的状态转移状态。
	 * （在此阶段我们只比较解析树；不同聚合是否共享相同的状态转移函数将在
	 * 稍后检查。）
	 */
	aggno = -1;
	foreach(lc, root->agginfos)
	{
		AggInfo    *agginfo = lfirst_node(AggInfo, lc);
		Aggref	   *existingRef;

		aggno++;

		existingRef = linitial_node(Aggref, agginfo->aggrefs);

		/* 以下所有各项都必须相同，否则不匹配 */
		if (newagg->inputcollid != existingRef->inputcollid ||
			newagg->aggtranstype != existingRef->aggtranstype ||
			newagg->aggstar != existingRef->aggstar ||
			newagg->aggvariadic != existingRef->aggvariadic ||
			newagg->aggkind != existingRef->aggkind ||
			!equal(newagg->args, existingRef->args) ||
			!equal(newagg->aggorder, existingRef->aggorder) ||
			!equal(newagg->aggdistinct, existingRef->aggdistinct) ||
			!equal(newagg->aggfilter, existingRef->aggfilter))
			continue;

		/* 如果是相同的聚合函数，则报告精确匹配 */
		if (newagg->aggfnoid == existingRef->aggfnoid &&
			newagg->aggtype == existingRef->aggtype &&
			newagg->aggcollid == existingRef->aggcollid &&
			equal(newagg->aggdirectargs, existingRef->aggdirectargs))
		{
			list_free(*same_input_transnos);
			*same_input_transnos = NIL;
			return aggno;
		}

		/*
		 * 不完全相同，但具有相同输入。如果最终函数允许共享，则将其 transno
		 * 返回给调用方，以备我们可能复用其逐 Trans 状态。（如果已经发生共享，
		 * 我们可能会多次报告同一个 transno。find_compatible_trans 足够便宜，
		 * 不值得为此耗费周期去避免。）
		 */
		if (agginfo->shareable)
			*same_input_transnos = lappend_int(*same_input_transnos,
											   agginfo->transno);
	}

	return -1;
}

/*
 * find_compatible_trans - 搜索先前初始化的逐 Trans 结构体
 *
 * 在 transno 列表中搜索具有相同状态转移函数和初始条件的逐 Trans
 * 结构体。（输入已验证匹配。）
 */
static int
find_compatible_trans(PlannerInfo *root, Aggref *newagg, bool shareable,
					  Oid aggtransfn, Oid aggtranstype,
					  int transtypeLen, bool transtypeByVal,
					  Oid aggcombinefn,
					  Oid aggserialfn, Oid aggdeserialfn,
					  Datum initValue, bool initValueIsNull,
					  List *transnos)
{
	ListCell   *lc;

	/* 如果此聚合不能共享状态转移状态，则放弃 */
	if (!shareable)
		return -1;

	foreach(lc, transnos)
	{
		int			transno = lfirst_int(lc);
		AggTransInfo *pertrans = list_nth_node(AggTransInfo,
											   root->aggtransinfos,
											   transno);

		/*
		 * 如果 transfn 或状态转移状态类型不相同，则无法共享状态。
		 */
		if (aggtransfn != pertrans->transfn_oid ||
			aggtranstype != pertrans->aggtranstype)
			continue;

		/*
		 * 如果存在序列化和反序列化函数，则它们必须匹配，因为我们无法为将序列化
		 * 或反序列化为不同格式的聚合共享状态转移状态。请记住，如果此 agg 节点
		 * 不需要它们，它们将为 InvalidOid。
		 */
		if (aggserialfn != pertrans->serialfn_oid ||
			aggdeserialfn != pertrans->deserialfn_oid)
			continue;

		/*
		 * 合并函数也必须匹配。我们只在部分聚合中关心合并函数，但现在在规划中
		 * 判断我们是否会执行部分聚合还为时过早，因此保守处理。
		 */
		if (aggcombinefn != pertrans->combinefn_oid)
			continue;

		/*
		 * 检查初始条件是否也匹配。
		 */
		if (initValueIsNull && pertrans->initValueIsNull)
			return transno;

		if (!initValueIsNull && !pertrans->initValueIsNull &&
			datumIsEqual(initValue, pertrans->initValue,
						 transtypeByVal, transtypeLen))
			return transno;
	}
	return -1;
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
 * get_agg_clause_costs
 * 	  处理 PlannerInfo 的 "aggtransinfos" 和 "agginfos" 列表，
 * 	  累加它们的代价信息。
 *
 * "aggsplit" 告知我们预期的部分聚合模式，这会影响代价估算。
 *
 * 注意：代价值是*累加*到 *costs 已有值之上的... 因此调用方负责在初始时
 * 将该结构体清零。
 *
 * 对于每个 AggTransInfo，我们根据 "aggsplit" 值使用 transfn 或 combinefn
 * 加上一次聚合状态转移的代价。我们还会计入任何 aggfilter 以及状态转移状态
 * 的任何序列化和反序列化代价，并估算状态转移状态所需的总空间（仿佛每个
 * 聚合的状态都并发存储在内存中一样，就像在 HashAgg 计划中那样）。
 *
 * 对于 "agginfos" 列表中的每个 AggInfo，我们加上运行最终函数和直接参数
 * （如果有）的代价。
 */
void
get_agg_clause_costs(PlannerInfo *root, AggSplit aggsplit, AggClauseCosts *costs)
{
	ListCell   *lc;

	foreach(lc, root->aggtransinfos)
	{
		AggTransInfo *transinfo = lfirst_node(AggTransInfo, lc);

		/*
		 * 将相应的组件函数执行代价添加到对应总计中。
		 */
		if (DO_AGGSPLIT_COMBINE(aggsplit))
		{
			/* 为合并先前已聚合的状态计费 */
			add_function_cost(root, transinfo->combinefn_oid, NULL,
							  &costs->transCost);
		}
		else
			add_function_cost(root, transinfo->transfn_oid, NULL,
							  &costs->transCost);
		if (DO_AGGSPLIT_DESERIALIZE(aggsplit) &&
			OidIsValid(transinfo->deserialfn_oid))
			add_function_cost(root, transinfo->deserialfn_oid, NULL,
							  &costs->transCost);
		if (DO_AGGSPLIT_SERIALIZE(aggsplit) &&
			OidIsValid(transinfo->serialfn_oid))
			add_function_cost(root, transinfo->serialfn_oid, NULL,
							  &costs->finalCost);

		/*
		 * 这些代价仅由初始聚合节点产生，因此我们不得在上层再次计入它们。
		 */
		if (!DO_AGGSPLIT_COMBINE(aggsplit))
		{
			/* 将输入表达式的代价添加到每输入行代价中 */
			QualCost	argcosts;

			cost_qual_eval_node(&argcosts, (Node *) transinfo->args, root);
			costs->transCost.startup += argcosts.startup;
			costs->transCost.per_tuple += argcosts.per_tuple;

			/*
			 * 将任何过滤器的代价添加到每输入行代价中。
			 *
			 * XXX 理想情况下，我们应该根据过滤器选择率降低输入表达式代价，但不清楚
			 * 是否值得费这个事。
			 */
			if (transinfo->aggfilter)
			{
				cost_qual_eval_node(&argcosts, (Node *) transinfo->aggfilter,
									root);
				costs->transCost.startup += argcosts.startup;
				costs->transCost.per_tuple += argcosts.per_tuple;
			}
		}

		/*
		 * 如果状态转移类型是按值传递，则不会增加哈希表所需的大小。如果是按引用
		 * 传递，则必须加上值本身的估算大小以及 palloc 开销。
		 */
		if (!transinfo->transtypeByVal)
		{
			int32		avgwidth;

			/* 如果聚合定义给出了平均宽度，则使用它 */
			if (transinfo->aggtransspace > 0)
				avgwidth = transinfo->aggtransspace;
			else if (transinfo->transfn_oid == F_ARRAY_APPEND)
			{
				/*
				 * 如果状态转移函数是 array_append()，它将使用扩展数组（expanded array）
				 * 作为 transvalue，这会占用至少 ALLOCSET_SMALL_INITSIZE，甚至可能更多。
				 * 在没有更好想法的情况下，使用该值作为估算值。
				 */
				avgwidth = ALLOCSET_SMALL_INITSIZE;
			}
			else
			{
				avgwidth = get_typavgwidth(transinfo->aggtranstype, transinfo->aggtranstypmod);
			}

			avgwidth = MAXALIGN(avgwidth);
			costs->transitionSpace += avgwidth + 2 * sizeof(void *);
		}
		else if (transinfo->aggtranstype == INTERNALOID)
		{
			/*
			 * INTERNAL 状态转移类型是一个特例：尽管 INTERNAL 是按值传递的，但它几乎
			 * 肯定被用作指向某个大型数据结构的指针。聚合定义可以提供大小的估算值。
			 * 如果未提供，则假定为 ALLOCSET_DEFAULT_INITSIZE；如果数据保存在私有
			 * 内存上下文中（例如 array_agg() 所做的那样），这是一个不错的猜测。
			 */
			if (transinfo->aggtransspace > 0)
				costs->transitionSpace += transinfo->aggtransspace;
			else
				costs->transitionSpace += ALLOCSET_DEFAULT_INITSIZE;
		}
	}

	foreach(lc, root->agginfos)
	{
		AggInfo    *agginfo = lfirst_node(AggInfo, lc);
		Aggref	   *aggref = linitial_node(Aggref, agginfo->aggrefs);

		/*
		 * 将相应的组件函数执行代价添加到对应总计中。
		 */
		if (!DO_AGGSPLIT_SKIPFINAL(aggsplit) &&
			OidIsValid(agginfo->finalfn_oid))
			add_function_cost(root, agginfo->finalfn_oid, NULL,
							  &costs->finalCost);

		/*
		 * 如果存在直接参数，将其求值代价视同 finalfn 的代价。
		 */
		if (aggref->aggdirectargs)
		{
			QualCost	argcosts;

			cost_qual_eval_node(&argcosts, (Node *) aggref->aggdirectargs,
								root);
			costs->finalCost.startup += argcosts.startup;
			costs->finalCost.per_tuple += argcosts.per_tuple;
		}
	}
}
