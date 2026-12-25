/*-------------------------------------------------------------------------
 *
 * nodeAgg.c
 * 	  处理聚合节点的例程。
 *
 * 	  ExecAgg 通常按以下步骤计算每个聚合函数：
 *
 * 		 transvalue = initcond
 * 		 foreach input_tuple do
 * 			transvalue = transfunc(transvalue, input_value(s))
 * 		 result = finalfunc(transvalue, direct_argument(s))
 *
 * 	  如果未提供 finalfunc，则结果就是 transvalue 的最终值。
 *
 * 	  也可以通过 "aggsplit" 模式选择其他行为，该模式用于支持部分聚合。
 * 	  可以选择以下行为：
 * 	  * 跳过执行 finalfunc，使得输出始终是最终的 transvalue 状态。
 * 	  * 用 combinefunc 替代 transfunc，使得（从子部分聚合步骤向上传递
 * 	  的）transvalue 状态被合并，而不是处理原始输入行。（下方关于
 * 	  transfunc 的说明在选用 combinefunc 时同样适用于 combinefunc。）
 * 	  * 对输出值应用 serializefunc（这仅在跳过 finalfunc 时有意义，因为
 * 	  serializefunc 作用于 transvalue 数据类型）。
 * 	  * 对输入值应用 deserializefunc（基于类似原因，这仅在使用 combinefunc
 * 	  时有意义）。
 * 	  规划器有责任以合理的方式将使用这些替代行为的 Agg 节点连接起来，
 * 	  将部分聚合的结果传递给预期接收它们的节点。
 *
 * 	  如果常规聚合调用指定了 DISTINCT 或 ORDER BY，我们会在执行上述过程
 * 	  之前对输入元组进行排序并去重（如果需要）。（不过，对于有序集聚合，
 * 	  我们不这样做；就本模块而言，它们的 "ORDER BY" 输入只是普通的聚合参数。）
 * 	  注意，这些情况下不支持部分聚合，因为我们无法保证输入的全局有序性
 * 	  或唯一性。
 *
 * 	  如果 transfunc 在 pg_proc 中被标记为 "strict" 且 initcond 为 NULL，
 * 	  则第一个非 NULL 的 input_value 会直接赋值给 transvalue，直到第二个
 * 	  非 NULL 的 input_value 才会调用 transfunc。在这种情况下，聚合的第一个
 * 	  输入类型和 transtype 必须相同！
 *
 * 	  如果 transfunc 被标记为 "strict"，则 NULL 的 input_value 会被跳过，
 * 	  并保留先前的 transvalue。如果 transfunc 不是 strict 的，则会为每个
 * 	  输入元组调用它，它必须自行处理 NULL initcond 或 NULL input_value。
 *
 * 	  如果 finalfunc 被标记为 "strict"，则在最终 transvalue 为 NULL 时不会
 * 	  调用它，而是自动生成一个 NULL 结果（当然，这只是 strict 函数的常规
 * 	  处理方式）。非 strict 的 finalfunc 可以自行决定在最终 transvalue 为
 * 	  NULL 时返回什么。
 *
 * 	  有序集聚合在另一个方面也受到特殊处理：我们会求值所有 "direct"（直接）
 * 	  参数，并将其与状态转移值一起传递给 finalfunc。
 *
 * 	  除了 transvalue 和任何 "direct" 参数之外，finalfunc 还可以有额外的
 * 	  参数，对应于聚合的输入参数。这些参数始终仅作为 NULL 传递。这些参数
 * 	  可能是解析多态聚合结果类型所必需的。
 *
 * 	  我们在一个临时的 econtext（aggstate->tmpcontext）中计算聚合输入表达式
 * 	  并运行状态转移函数。该上下文至少对每个输入元组重置一次，因此当
 * 	  transvalue 数据类型是按引用传递时，我们必须小心地将其复制到生命周期
 * 	  更长的内存上下文中，并释放先前的值以避免内存泄漏。我们将 transvalue
 * 	  存储在另一组 econtext（aggstate->aggcontexts，每个分组集一个，见下文）
 * 	  中；在 AGG_HASHED 模式下，这些上下文也用于哈希表结构。这些 econtext
 * 	  在分组边界处会被重新扫描（rescan），而不仅仅是重置，以便聚合状态转移
 * 	  函数能够通过 AggRegisterCallback 注册关闭回调。
 *
 * 	  节点的常规 econtext（aggstate->ss.ps.ps_ExprContext）用于运行最终函数
 * 	  并计算输出元组；该上下文可以对每个输出元组重置一次。
 *
 * 	  执行器的 AggState 节点在所有 transfunc 和 finalfunc 调用中作为 fmgr
 * 	  的 "context" 值传入。不建议状态转移函数直接查看 AggState 节点，但
 * 	  它们可以使用 AggCheckCallContext() 来验证自己是由 nodeAgg.c 调用的
 * 	  （而非作为普通 SQL 函数调用）。状态转移函数想了解这一点的主要原因是
 * 	  可以避免在每次调用时为定长的按引用传递状态转移值执行 palloc：它反而
 * 	  可以直接改写并返回其左输入。通常函数修改按引用传递的输入是完全禁止的，
 * 	  但在聚合场景下，我们知道左输入要么是初始状态转移值，要么是前一次函数
 * 	  调用的结果，无论哪种情况其值都无需保留。示例参见 int8inc()。注意，
 * 	  EEOP_AGG_PLAIN_TRANS 步骤在编写时会在返回先前状态转移值指针时避免
 * 	  数据拷贝步骤。当状态转移值是扩展对象（expanded object）时，也可以避免
 * 	  重复的数据拷贝：为此，状态转移函数必须注意返回一个位于 AggCheckCallContext()
 * 	  所返回内存上下文的子上下文中的扩展对象。此外，一些状态转移函数希望在
 * 	  名义上的状态转移值之外存储工作状态；它们可以使用 AggCheckCallContext()
 * 	  返回的内存上下文来做到这一点。
 *
 * 	  注意：AggCheckCallContext() 从 PostgreSQL 9.0 起可用。在更早的版本
 * 	  （回溯到 8.1）中 AggState 也作为上下文可用，但在 9.0 之前需要直接检查
 * 	  该节点才能使用它。
 *
 * 	  从 9.4 起，聚合状态转移函数还可以使用 AggGetAggref() 来获取其聚合调用
 * 	  对应的 Aggref 表达式节点。这主要用于有序集聚合，后者不支持作为窗口函数
 * 	  使用。（常规聚合函数若要使用此功能则需要一些回退逻辑，因为窗口函数没有
 * 	  Aggref 节点。）
 *
 * 	  分组集（Grouping sets）：
 *
 * 	  在结构上等价于 ROLLUP 子句的分组集列表（例如 (a,b,c)、(a,b)、(a)）
 * 	  可以在对有序数据的一次遍历中完成处理。做法是为每个正在并发处理的分组集
 * 	  维护一组独立的状态转移值；对每个输入元组我们更新全部这些值，在分组边界处
 * 	  重置那些分组值已发生变化的分组集的状态（从列表头部开始；分组集列表按
 * 	  最细粒度到最粗粒度的顺序排列）。
 *
 * 	  当使用更复杂的分组集时，我们将其拆分为多个 "阶段"（phase），每个阶段
 * 	  具有不同的排序顺序（阶段 0 除外，它保留给哈希使用）。在除最后一个阶段外
 * 	  的每个阶段中，输入元组会额外存储到一个按下一阶段排序顺序建键的 tuplesort
 * 	  中；在除第一个阶段外的每个阶段中，输入元组取自先前已排序的数据。（第一阶段
 * 	  的数据排序由规划器处理，因为它可能由下层节点直接满足。）
 *
 * 	  哈希可以与排序分组混合使用。为此，我们提供了 AGG_MIXED 策略，它在第一个
 * 	  排序阶段期间填充哈希表，并在完成所有排序阶段后切换为读取这些哈希表。
 * 	  我们也可以支持带有多个哈希表且完全不涉及排序的 AGG_HASHED。
 *
 * 	  从聚合状态转移函数和最终函数的角度来看，关于分组集的唯一问题是：
 * 	  聚合函数的单个调用点（flinfo）可能会被用于依次更新多个不同的状态转移值。
 * 	  因此，函数不得在 flinfo 中缓存逻辑上属于状态转移值一部分的任何内容
 * 	  （最重要的是状态转移值所在的内存上下文）。支持 API 函数
 * 	  （AggCheckCallContext、AggRegisterCallback）会感知当前正在为哪个分组集
 * 	  调用聚合函数。
 *
 * 	  计划结构：
 *
 * 	  我们从规划器拿到的是一个作为计划树正式组成部分的 "真正" Agg 节点，
 * 	  但它可选地通过 "chain" 字段在一侧挂接了额外的 Agg 节点列表。这是因为
 * 	  Agg 节点恰好是表达分组集所需全部数据的便捷表示形式。
 *
 * 	  在许多用途中，我们将这个 "真正" 节点视作链中的第一个节点。该链必须
 * 	  按哈希项位于排序/普通项之前的顺序排列；如果同时存在两种类型，真正节点
 * 	  会被标记为 AGG_MIXED（此时真正节点描述其中一个哈希分组，链中后续可选地
 * 	  跟随其他 AGG_HASHED 节点，再往后则是 AGG_SORTED 或（一个）AGG_PLAIN 节点）。
 * 	  如果真正节点被标记为 AGG_HASHED 或 AGG_SORTED，则链中的所有节点必须属于
 * 	  同一类型；如果是 AGG_PLAIN，则不能有链式挂接的节点。
 *
 * 	  我们将所有哈希节点收集到编号为 0 的单个 "阶段" 中，并为每个 AGG_SORTED
 * 	  或 AGG_PLAIN 节点创建一个排序阶段（编号为 1..n）。即使没有哈希节点，
 * 	  也会分配阶段 0，但在该情况下它保持未使用状态。
 *
 * 	  每个 AGG_HASHED 节点实际上只引用单个分组集，因为对于每个哈希分组我们都
 * 	  需要独立的 grpColIdx 和 numGroups 估算。AGG_SORTED 节点表示一个 "rollup"，
 * 	  即共享同一排序顺序的一组分组集。除第一个之外的每个 AGG_SORTED 节点都有
 * 	  一个关联的 Sort 节点，用于描述要使用的排序顺序；第一个排序节点从外层子树
 * 	  获取输入，规划器已经安排其提供有序数据。
 *
 * 	  内存与 ExprContext 使用：
 *
 * 	  因为我们在多个输入行之间累积聚合值，所以需要使用比简单输入/输出元组
 * 	  上下文更多的内存上下文。事实上，对于 rollup，我们需要为每个分组集配备
 * 	  一个独立的上下文，以便在分组边界处重置内层（更细粒度）的聚合，同时继续为
 * 	  外层（更粗粒度）的分组累积值。除此之外，我们可能还要同时填充多个哈希表；
 * 	  不过，所有哈希表只需要一个上下文。
 *
 * 	  因此我们创建了一个数组 aggcontexts，为将要处理的最大 rollup 中的每个
 * 	  分组集分配一个 ExprContext，并使用这些 ExprContext 的每元组内存上下文
 * 	  来存储聚合状态转移值。hashcontext 是为支持所有哈希表而创建的单个上下文。
 *
 * 	  溢出到磁盘（Spilling To Disk）：
 *
 * 	  执行哈希聚合时，如果哈希表内存超过限制（参见 hash_agg_check_limits()），
 * 	  我们就进入 "溢出模式"（spill mode）。在溢出模式下，我们仅为已在哈希表中的
 * 	  分组推进状态转移状态。对于需要创建新哈希表条目（并初始化新状态转移状态）的
 * 	  元组，我们改为将其溢出到磁盘以供稍后处理。元组以分区方式溢出，以便后续批次
 * 	  更小且更不容易超过 hash_mem（如果某个批次确实超过了 hash_mem，则必须递归
 * 	  溢出）。
 *
 * 	  溢出数据被写入逻辑磁带（logical tape）。与为每次溢出使用一个 BufFile 相比，
 * 	  逻辑磁带能更好地控制内存使用、磁盘空间以及文件数量。在算法开始时我们不知道
 * 	  需要多少条磁带（因为算法可能递归），因此在一开始分配一个磁带集，并按需创建
 * 	  单条磁带。在读取某条磁带时，logtape.c 会回收其磁盘空间。当一条磁带读取完毕后，
 * 	  它会被完全销毁。
 *
 * 	  当同时打开许多磁带时，磁带的缓冲区可能会占用大量内存。我们在读模式下一次
 * 	  只需要打开一条磁带（使用 BLCKSZ 整数倍大小的缓冲区）；但在写模式下，需要为
 * 	  每个分区打开一条磁带（每条都需要大小为 BLCKSZ 的缓冲区）。
 *
 * 	  注意，状态转移状态有可能一开始很小但随后变得非常大；例如在 ARRAY_AGG 的
 * 	  情况下。在这些情况下，仍有可能显著超过 hash_mem。我们通过估算可用内存能够
 * 	  容纳多少内容，并在消耗的内存量之外另行对分组数量施加限制，来尽量避免这种情况。
 *
 *    状态转移/合并函数调用：
 *
 *    出于性能原因，状态转移函数（包括合并函数）并非在使用表达式求值引擎计算完
 *    参数后由 nodeAgg.c 逐个调用。相反，ExecBuildAggTrans() 会构建一个大的表达式，
 *    同时完成参数求值和状态转移函数调用。这避免了重复使用表达式求值带来的性能问题、
 *    过滤表达式必须提前求值带来的复杂性，并允许将整个表达式 JIT 编译为一个原生函数。
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * IDENTIFICATION
 *	  src/backend/executor/nodeAgg.c
 *
 *-------------------------------------------------------------------------
 */

#include "postgres.h"

#include "access/htup_details.h"
#include "access/parallel.h"
#include "catalog/objectaccess.h"
#include "catalog/pg_aggregate.h"
#include "catalog/pg_proc.h"
#include "catalog/pg_type.h"
#include "common/hashfn.h"
#include "executor/execExpr.h"
#include "executor/executor.h"
#include "executor/instrument.h"
#include "executor/nodeAgg.h"
#include "lib/hyperloglog.h"
#include "miscadmin.h"
#include "nodes/nodeFuncs.h"
#include "optimizer/optimizer.h"
#include "parser/parse_agg.h"
#include "parser/parse_coerce.h"
#include "port/pg_bitutils.h"
#include "utils/acl.h"
#include "utils/builtins.h"
#include "utils/datum.h"
#include "utils/expandeddatum.h"
#include "utils/injection_point.h"
#include "utils/logtape.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"
#include "utils/memutils_memorychunk.h"
#include "utils/syscache.h"
#include "utils/tuplesort.h"

/*
 * 控制将 HashAgg 溢出到磁盘时创建多少个分区。
 *
 * HASHAGG_PARTITION_FACTOR 会乘以估算出的、使每个分区都能装入内存所需的
 * 分区数。该系数设为大于 1，是因为多几个分区的代价不高，而且这样能降低
 * 分区需要递归溢出的可能性。拥有更多更小分区的另一个好处是，由于内存缓存
 * 效应，小哈希表的性能可能优于大哈希表。
 *
 * 我们还指定了每次溢出的最小和最大分区数。分区过少可能意味着相同元组反复
 * 溢出导致大量浪费的 I/O；分区过多则会导致大量内存浪费在缓冲溢出文件上
 * （这些内存本可用于更大的哈希表）。
 */
#define HASHAGG_PARTITION_FACTOR 1.50
#define HASHAGG_MIN_PARTITIONS 4
#define HASHAGG_MAX_PARTITIONS 1024

/*
 * 从磁带读取时，缓冲区大小必须是 BLCKSZ 的整数倍。更大的值在同时从多条
 * 磁带读取时有帮助，但 HashAgg 中不会发生这种情况，因此我们简单使用 BLCKSZ。
 * 写入磁带时始终使用大小为 BLCKSZ 的缓冲区。
 */
#define HASHAGG_READ_BUFFER_SIZE BLCKSZ
#define HASHAGG_WRITE_BUFFER_SIZE BLCKSZ

/*
 * HyperLogLog 用于估算给定分区中溢出元组的基数。5 位对应约 32 字节的大小
 * 和大约 18% 的最坏情况误差。这足以在递归时选择合理的分区数。
 */
#define HASHAGG_HLL_BIT_WIDTH 5

/*
 * 假设 palloc 开销始终使用 sizeof(MemoryChunk) 字节。
 */
#define CHUNKHDRSZ sizeof(MemoryChunk)

/*
 * 表示单个哈希表的分区溢出数据。包含将元组路由到正确分区以及将溢出数据
 * 转换为新批次所需的信息。
 *
 * 高位用于分区选择（递归时，我们忽略在更早层级已用于分区选择的位）。
 */
typedef struct HashAggSpill
{
	int			npartitions;	/* 分区数量 */
	LogicalTape **partitions;	/* 溢出分区磁带 */
	int64	   *ntuples;		/* 每个分区中的元组数量 */
	uint32		mask;			/* 从哈希值查找分区的掩码 */
	int			shift;			/* 应用掩码后的右移位数 */
	hyperLogLogState *hll_card; /* 内容的基数估算 */
} HashAggSpill;

/*
 * 表示单趟哈希聚合（仅针对单个分组集）要完成的工作。
 *
 * 同时跟踪先前迭代已用于分区选择的哈希位，以便本批次可以使用新的位。
 * 如果所有位都已用完，则不再进行分区（任何溢出数据都将写入单个输出磁带）。
 */
typedef struct HashAggBatch
{
	int			setno;			/* 分组集 */
	int			used_bits;		/* 已使用的哈希位数 */
	LogicalTape *input_tape;	/* 输入分区磁带 */
	int64		input_tuples;	/* 本批次中的元组数量 */
	double		input_card;		/* 估算的分组基数 */
} HashAggBatch;

/* 用于查找被引用的列号 */
typedef struct FindColsContext
{
	bool		is_aggref;		/* 是否位于 aggref 之下 */
	Bitmapset  *aggregated;		/* aggref 下的列引用 */
	Bitmapset  *unaggregated;	/* 其他列引用 */
} FindColsContext;

static void select_current_set(AggState *aggstate, int setno, bool is_hash);
static void initialize_phase(AggState *aggstate, int newphase);
static TupleTableSlot *fetch_input_tuple(AggState *aggstate);
static void initialize_aggregates(AggState *aggstate,
								  AggStatePerGroup *pergroups,
								  int numReset);
static void advance_transition_function(AggState *aggstate,
										AggStatePerTrans pertrans,
										AggStatePerGroup pergroupstate);
static void advance_aggregates(AggState *aggstate);
static void process_ordered_aggregate_single(AggState *aggstate,
											 AggStatePerTrans pertrans,
											 AggStatePerGroup pergroupstate);
static void process_ordered_aggregate_multi(AggState *aggstate,
											AggStatePerTrans pertrans,
											AggStatePerGroup pergroupstate);
static void finalize_aggregate(AggState *aggstate,
							   AggStatePerAgg peragg,
							   AggStatePerGroup pergroupstate,
							   Datum *resultVal, bool *resultIsNull);
static void finalize_partialaggregate(AggState *aggstate,
									  AggStatePerAgg peragg,
									  AggStatePerGroup pergroupstate,
									  Datum *resultVal, bool *resultIsNull);
static inline void prepare_hash_slot(AggStatePerHash perhash,
									 TupleTableSlot *inputslot,
									 TupleTableSlot *hashslot);
static void prepare_projection_slot(AggState *aggstate,
									TupleTableSlot *slot,
									int currentSet);
static void finalize_aggregates(AggState *aggstate,
								AggStatePerAgg peraggs,
								AggStatePerGroup pergroup);
static TupleTableSlot *project_aggregates(AggState *aggstate);
static void find_cols(AggState *aggstate, Bitmapset **aggregated,
					  Bitmapset **unaggregated);
static bool find_cols_walker(Node *node, FindColsContext *context);
static void build_hash_tables(AggState *aggstate);
static void build_hash_table(AggState *aggstate, int setno, double nbuckets);
static void hashagg_recompile_expressions(AggState *aggstate, bool minslot,
										  bool nullcheck);
static void hash_create_memory(AggState *aggstate);
static double hash_choose_num_buckets(double hashentrysize,
									  double ngroups, Size memory);
static int	hash_choose_num_partitions(double input_groups,
									   double hashentrysize,
									   int used_bits,
									   int *log2_npartitions);
static void initialize_hash_entry(AggState *aggstate,
								  TupleHashTable hashtable,
								  TupleHashEntry entry);
static void lookup_hash_entries(AggState *aggstate);
static TupleTableSlot *agg_retrieve_direct(AggState *aggstate);
static void agg_fill_hash_table(AggState *aggstate);
static bool agg_refill_hash_table(AggState *aggstate);
static TupleTableSlot *agg_retrieve_hash_table(AggState *aggstate);
static TupleTableSlot *agg_retrieve_hash_table_in_memory(AggState *aggstate);
static void hash_agg_check_limits(AggState *aggstate);
static void hash_agg_enter_spill_mode(AggState *aggstate);
static void hash_agg_update_metrics(AggState *aggstate, bool from_tape,
									int npartitions);
static void hashagg_finish_initial_spills(AggState *aggstate);
static void hashagg_reset_spill_state(AggState *aggstate);
static HashAggBatch *hashagg_batch_new(LogicalTape *input_tape, int setno,
									   int64 input_tuples, double input_card,
									   int used_bits);
static MinimalTuple hashagg_batch_read(HashAggBatch *batch, uint32 *hashp);
static void hashagg_spill_init(HashAggSpill *spill, LogicalTapeSet *tapeset,
							   int used_bits, double input_groups,
							   double hashentrysize);
static Size hashagg_spill_tuple(AggState *aggstate, HashAggSpill *spill,
								TupleTableSlot *inputslot, uint32 hash);
static void hashagg_spill_finish(AggState *aggstate, HashAggSpill *spill,
								 int setno);
static Datum GetAggInitVal(Datum textInitVal, Oid transtype);
static void build_pertrans_for_aggref(AggStatePerTrans pertrans,
									  AggState *aggstate, EState *estate,
									  Aggref *aggref, Oid transfn_oid,
									  Oid aggtranstype, Oid aggserialfn,
									  Oid aggdeserialfn, Datum initValue,
									  bool initValueIsNull, Oid *inputTypes,
									  int numArguments);


/*
 * 选择当前分组集；会影响 current_set 和 curaggcontext。
 */
static void
select_current_set(AggState *aggstate, int setno, bool is_hash)
{
	/*
	 * 修改此处时，也要同步调整 ExecAggPlainTransByVal() 和
	 * ExecAggPlainTransByRef()。
	 */
	if (is_hash)
		aggstate->curaggcontext = aggstate->hashcontext;
	else
		aggstate->curaggcontext = aggstate->aggcontexts[setno];

	aggstate->current_set = setno;
}

/*
 * 切换到阶段 "newphase"，其值必须为 0 或 1（用于重置）或 current_phase + 1。
 * 相应地调换 tuplesort。
 *
 * 阶段 0 用于哈希，在 AGG_MIXED 情况下我们目前最后处理它，因此进入阶段 0 时，
 * 我们只需丢弃已打开的排序。
 */
static void
initialize_phase(AggState *aggstate, int newphase)
{
	Assert(newphase <= 1 || newphase == aggstate->current_phase + 1);

	/*
	 * 无论先前的状态如何，我们现在都已经用完正在使用的任何输入 tuplesort。
	 */
	if (aggstate->sort_in)
	{
		tuplesort_end(aggstate->sort_in);
		aggstate->sort_in = NULL;
	}

	if (newphase <= 1)
	{
		/*
		 * 丢弃任何现有的输出 tuplesort。
		 */
		if (aggstate->sort_out)
		{
			tuplesort_end(aggstate->sort_out);
			aggstate->sort_out = NULL;
		}
	}
	else
	{
		/*
		 * 旧的输出 tuplesort 成为新的输入 tuplesort，现在正是实际执行排序的时机。
		 */
		aggstate->sort_in = aggstate->sort_out;
		aggstate->sort_out = NULL;
		Assert(aggstate->sort_in);
		tuplesort_performsort(aggstate->sort_in);
	}

	/*
	 * 如果这不是最后一个阶段，我们需要为序列中的下一个阶段按合适顺序进行排序。
	 */
	if (newphase > 0 && newphase < aggstate->numphases - 1)
	{
		Sort	   *sortnode = aggstate->phases[newphase + 1].sortnode;
		PlanState  *outerNode = outerPlanState(aggstate);
		TupleDesc	tupDesc = ExecGetResultType(outerNode);

		aggstate->sort_out = tuplesort_begin_heap(tupDesc,
												  sortnode->numCols,
												  sortnode->sortColIdx,
												  sortnode->sortOperators,
												  sortnode->collations,
												  sortnode->nullsFirst,
												  work_mem,
												  NULL, TUPLESORT_NONE);
	}

	aggstate->current_phase = newphase;
	aggstate->phase = &aggstate->phases[newphase];
}

/*
 * 从外层计划（用于阶段 1）或从上一阶段填充的排序器中获取一个元组。
 * 如果存在下一阶段，则将其拷贝到下一阶段的排序器中。
 *
 * 调用者不能依赖返回槽中元组的内存在随后获取任何元组后仍然有效。
 */
static TupleTableSlot *
fetch_input_tuple(AggState *aggstate)
{
	TupleTableSlot *slot;

	if (aggstate->sort_in)
	{
		/* 确保在此处的任一路径中都检查中断 */
		CHECK_FOR_INTERRUPTS();
		if (!tuplesort_gettupleslot(aggstate->sort_in, true, false,
									aggstate->sort_slot, NULL))
			return NULL;
		slot = aggstate->sort_slot;
	}
	else
		slot = ExecProcNode(outerPlanState(aggstate));

	if (!TupIsNull(slot) && aggstate->sort_out)
		tuplesort_puttupleslot(aggstate->sort_out, slot);

	return slot;
}

/*
 * （重新）初始化单个聚合。
 *
 * 此函数只处理单个分组集，该分组集已设置在 aggstate->current_set 中。
 *
 * 调用时，CurrentMemoryContext 应当是每查询上下文。
 */
static void
initialize_aggregate(AggState *aggstate, AggStatePerTrans pertrans,
					 AggStatePerGroup pergroupstate)
{
	/*
	 * 为每个 DISTINCT/ORDER BY 聚合启动一次全新的排序操作。
	 */
	if (pertrans->aggsortrequired)
	{
		/*
		 * 在重新扫描的情况下，可能存在尚未完成的排序操作？如果是，则清理它。
		 */
		if (pertrans->sortstates[aggstate->current_set])
			tuplesort_end(pertrans->sortstates[aggstate->current_set]);


		/*
		 * 当只有一个输入列时，我们使用普通 Datum 排序器；否则对完整元组排序。
		 * （参见 process_ordered_aggregate_single 的注释。）
		 */
		if (pertrans->numInputs == 1)
		{
			Form_pg_attribute attr = TupleDescAttr(pertrans->sortdesc, 0);

			pertrans->sortstates[aggstate->current_set] =
				tuplesort_begin_datum(attr->atttypid,
									  pertrans->sortOperators[0],
									  pertrans->sortCollations[0],
									  pertrans->sortNullsFirst[0],
									  work_mem, NULL, TUPLESORT_NONE);
		}
		else
			pertrans->sortstates[aggstate->current_set] =
				tuplesort_begin_heap(pertrans->sortdesc,
									 pertrans->numSortCols,
									 pertrans->sortColIdx,
									 pertrans->sortOperators,
									 pertrans->sortCollations,
									 pertrans->sortNullsFirst,
									 work_mem, NULL, TUPLESORT_NONE);
	}

	/*
	 * 将 transValue（重新）设置为初始值。
	 *
	 * 注意，当初始值是按引用传递时，我们必须将其复制到 aggcontext 中，
	 * 因为稍后我们会 pfree 该 transValue。
	 */
	if (pertrans->initValueIsNull)
		pergroupstate->transValue = pertrans->initValue;
	else
	{
		MemoryContext oldContext;

		oldContext = MemoryContextSwitchTo(aggstate->curaggcontext->ecxt_per_tuple_memory);
		pergroupstate->transValue = datumCopy(pertrans->initValue,
											  pertrans->transtypeByVal,
											  pertrans->transtypeLen);
		MemoryContextSwitchTo(oldContext);
	}
	pergroupstate->transValueIsNull = pertrans->initValueIsNull;

	/*
	 * 如果 pg_aggregate 表中不存在状态转移状态的初始值，那么我们将让外层
	 * procNode 返回的第一个非 NULL 值成为初始值。（这对于 max() 和 min()
	 * 之类的聚合很有用。）noTransValue 标志表明我们仍需要这样做。
	 */
	pergroupstate->noTransValue = pertrans->initValueIsNull;
}

/*
 * 初始化一组新输入值的所有聚合状态转移状态。
 *
 * 如果有多个分组集，我们只初始化前 numReset 个分组集（分组集的排序方式
 * 使最细粒度、最常重置的分组集排在最前面）。为了方便起见，如果 numReset
 * 为 0，我们重新初始化所有分组集。
 *
 * 注意：这不能用于哈希聚合，因为对于哈希聚合，分组集编号必须从更上层指定。
 *
 * 调用时，CurrentMemoryContext 应当是每查询上下文。
 */
static void
initialize_aggregates(AggState *aggstate,
					  AggStatePerGroup *pergroups,
					  int numReset)
{
	int			transno;
	int			numGroupingSets = Max(aggstate->phase->numsets, 1);
	int			setno = 0;
	int			numTrans = aggstate->numtrans;
	AggStatePerTrans transstates = aggstate->pertrans;

	if (numReset == 0)
		numReset = numGroupingSets;

	for (setno = 0; setno < numReset; setno++)
	{
		AggStatePerGroup pergroup = pergroups[setno];

		select_current_set(aggstate, setno, false);

		for (transno = 0; transno < numTrans; transno++)
		{
			AggStatePerTrans pertrans = &transstates[transno];
			AggStatePerGroup pergroupstate = &pergroup[transno];

			initialize_aggregate(aggstate, pertrans, pergroupstate);
		}
	}
}

/*
 * 给定新的输入值，仅推进单个分组集（已设置在 aggstate->current_set 中）
 * 内一个聚合状态的状态转移函数
 *
 * 新值（及 null 标志）已预先加载到 pertrans->transfn_fcinfo 的参数位置 1
 * 及之后，因此我们无需再次复制它们来传递给状态转移函数。我们还预期
 * fcinfo 的静态字段已经初始化；这由 ExecInitAgg() 完成。
 *
 * 此函数在哪个内存上下文中调用无关紧要。
 */
static void
advance_transition_function(AggState *aggstate,
							AggStatePerTrans pertrans,
							AggStatePerGroup pergroupstate)
{
	FunctionCallInfo fcinfo = pertrans->transfn_fcinfo;
	MemoryContext oldContext;
	Datum		newVal;

	if (pertrans->transfn.fn_strict)
	{
		/*
		 * 对于 strict 的 transfn，当有 NULL 输入时什么也不发生；我们只是保留先前的
		 * transValue。
		 */
		int			numTransInputs = pertrans->numTransInputs;
		int			i;

		for (i = 1; i <= numTransInputs; i++)
		{
			if (fcinfo->args[i].isnull)
				return;
		}
		if (pergroupstate->noTransValue)
		{
			/*
			 * transValue 尚未初始化。这是第一个非 NULL 输入值。我们将其用作 transValue
			 * 的初始值。（我们已经检查过聚合的输入类型与其 transtype 二进制兼容，因此
			 * 此处直接拷贝是没问题的。）
			 *
			 * 如果是按引用传递，我们必须将该 datum 复制到 aggcontext 中。我们不需要 pfree
			 * 旧的 transValue，因为它是 NULL。
			 */
			oldContext = MemoryContextSwitchTo(aggstate->curaggcontext->ecxt_per_tuple_memory);
			pergroupstate->transValue = datumCopy(fcinfo->args[1].value,
												  pertrans->transtypeByVal,
												  pertrans->transtypeLen);
			pergroupstate->transValueIsNull = false;
			pergroupstate->noTransValue = false;
			MemoryContextSwitchTo(oldContext);
			return;
		}
		if (pergroupstate->transValueIsNull)
		{
			/*
			 * 不要用 NULL 输入调用 strict 函数。注意，尽管有上面的检查，仍有可能到达
			 * 此处——如果 transfn 是 strict 且在上一轮返回了 NULL。如果发生这种情况，
			 * 我们会将 NULL 一直传播到最后。
			 */
			return;
		}
	}

	/* 我们在每输入元组内存上下文中运行状态转移函数 */
	oldContext = MemoryContextSwitchTo(aggstate->tmpcontext->ecxt_per_tuple_memory);

	/* 设置 aggstate->curpertrans 以供 AggGetAggref() 使用 */
	aggstate->curpertrans = pertrans;

	/*
	 * 可以安全地调用状态转移函数了
	 */
	fcinfo->args[0].value = pergroupstate->transValue;
	fcinfo->args[0].isnull = pergroupstate->transValueIsNull;
	fcinfo->isnull = false;		/* 以防 transfn 没有设置该字段 */

	newVal = FunctionCallInvoke(fcinfo);

	aggstate->curpertrans = NULL;

	/*
	 * 如果是按引用传递的数据类型，必须将新值复制到 aggcontext 中并释放先前的
	 * transValue。但如果 transfn 返回的是指向其第一个输入的指针，则我们无需
	 * 做任何操作。
	 *
	 * 不考虑任一方是否为 NULL 而直接比较 newVal 与 pergroup->transValue 是安全的，
	 * 因为 ExecAggCopyTransValue 会小心确保在为 NULL 时将 transValue 设为 0。
	 * 否则，尽管 transValue 为 NULL，但其数值与 newValue 相同时，我们可能会
	 * 意外地没有重新指定其父上下文。这是一条略微热门的路径，因此不想改用另一个
	 * 分支来处理状态转移函数返回其（已修改）输入参数的常见情况。
	 */
	if (!pertrans->transtypeByVal &&
		DatumGetPointer(newVal) != DatumGetPointer(pergroupstate->transValue))
		newVal = ExecAggCopyTransValue(aggstate, pertrans,
									   newVal, fcinfo->isnull,
									   pergroupstate->transValue,
									   pergroupstate->transValueIsNull);

	pergroupstate->transValue = newVal;
	pergroupstate->transValueIsNull = fcinfo->isnull;

	MemoryContextSwitchTo(oldContext);
}

/*
 * 为一个输入元组推进每个聚合状态转移状态。输入元组已存储在
 * tmpcontext->ecxt_outertuple 中，以便 ExecEvalExpr 可以访问它。
 *
 * 我们需要处理两组状态转移状态：一组用于排序聚合，一组用于哈希聚合；
 * 我们在这里同时处理它们，以避免对输入进行多次求值。
 *
 * 调用时，CurrentMemoryContext 应当是每查询上下文。
 */
static void
advance_aggregates(AggState *aggstate)
{
	ExecEvalExprNoReturnSwitchContext(aggstate->phase->evaltrans,
									  aggstate->tmpcontext);
}

/*
 * 对仅有一个输入的 DISTINCT 或 ORDER BY 聚合运行状态转移函数。
 * 这在我们将所有输入值都放入排序对象之后调用。我们完成排序，按有序顺序
 * 读取这些值，并对每个值运行状态转移函数（视情况应用 DISTINCT）。
 *
 * 注意，在将值放入排序对象时已经检查了状态转移函数的严格性（strictness），
 * 因此这里不再检查；我们只应用标准的 SQL DISTINCT 逻辑。
 *
 * 出于性能原因，单输入情况与多输入情况分开处理：对于单个按值传递的输入，
 * 例如常见的 count(distinct id)，tuplesort_getdatum 代码路径要快约 300%。
 * （对于按引用传递的类型，加速幅度较小但仍然显著。）
 *
 * 此函数只处理单个分组集（已设置在 aggstate->current_set 中）。
 *
 * 调用时，CurrentMemoryContext 应当是每查询上下文。
 */
static void
process_ordered_aggregate_single(AggState *aggstate,
								 AggStatePerTrans pertrans,
								 AggStatePerGroup pergroupstate)
{
	Datum		oldVal = (Datum) 0;
	bool		oldIsNull = true;
	bool		haveOldVal = false;
	MemoryContext workcontext = aggstate->tmpcontext->ecxt_per_tuple_memory;
	MemoryContext oldContext;
	bool		isDistinct = (pertrans->numDistinctCols > 0);
	Datum		newAbbrevVal = (Datum) 0;
	Datum		oldAbbrevVal = (Datum) 0;
	FunctionCallInfo fcinfo = pertrans->transfn_fcinfo;
	Datum	   *newVal;
	bool	   *isNull;

	Assert(pertrans->numDistinctCols < 2);

	tuplesort_performsort(pertrans->sortstates[aggstate->current_set]);

	/* 将该列加载到参数 1 中（参数 0 将是状态转移值） */
	newVal = &fcinfo->args[1].value;
	isNull = &fcinfo->args[1].isnull;

	/*
	 * 注意：如果输入类型是按引用传递的，排序返回的 datum 是在每查询上下文中
	 * 新 palloc 的，因此我们必须在不再需要它们时小心 pfree。
	 */

	while (tuplesort_getdatum(pertrans->sortstates[aggstate->current_set],
							  true, false, newVal, isNull, &newAbbrevVal))
	{
		/*
		 * 清空并选择用于求值等值函数和状态转移函数的工作上下文。
		 */
		MemoryContextReset(workcontext);
		oldContext = MemoryContextSwitchTo(workcontext);

		/*
		 * 若处于 DISTINCT 模式，且与前一个值相同，则跳过该值。
		 */
		if (isDistinct &&
			haveOldVal &&
			((oldIsNull && *isNull) ||
			 (!oldIsNull && !*isNull &&
			  oldAbbrevVal == newAbbrevVal &&
			  DatumGetBool(FunctionCall2Coll(&pertrans->equalfnOne,
											 pertrans->aggCollation,
											 oldVal, *newVal)))))
		{
			MemoryContextSwitchTo(oldContext);
			continue;
		}
		else
		{
			advance_transition_function(aggstate, pertrans, pergroupstate);

			MemoryContextSwitchTo(oldContext);

			/*
			 * 丢弃旧值（如有），并记住新值以供后续等值检查使用。
			 */
			if (!pertrans->inputtypeByVal)
			{
				if (!oldIsNull)
					pfree(DatumGetPointer(oldVal));
				if (!*isNull)
					oldVal = datumCopy(*newVal, pertrans->inputtypeByVal,
									   pertrans->inputtypeLen);
			}
			else
				oldVal = *newVal;
			oldAbbrevVal = newAbbrevVal;
			oldIsNull = *isNull;
			haveOldVal = true;
		}
	}

	if (!oldIsNull && !pertrans->inputtypeByVal)
		pfree(DatumGetPointer(oldVal));

	tuplesort_end(pertrans->sortstates[aggstate->current_set]);
	pertrans->sortstates[aggstate->current_set] = NULL;
}

/*
 * 针对具有多个输入的 DISTINCT 或 ORDER BY 聚合运行状态转移函数。
 * 本函数在已将全部输入值写入排序对象后调用。我们完成排序，
 * 按排序顺序读出各个值，并对每个值运行状态转移函数（如适用，
 * 则应用 DISTINCT）。
 *
 * 本函数仅处理一个分组集（已在 aggstate->current_set 中设置）。
 *
 * 调用时，CurrentMemoryContext 应当是 per-query 上下文。
 */
static void
process_ordered_aggregate_multi(AggState *aggstate,
								AggStatePerTrans pertrans,
								AggStatePerGroup pergroupstate)
{
	ExprContext *tmpcontext = aggstate->tmpcontext;
	FunctionCallInfo fcinfo = pertrans->transfn_fcinfo;
	TupleTableSlot *slot1 = pertrans->sortslot;
	TupleTableSlot *slot2 = pertrans->uniqslot;
	int			numTransInputs = pertrans->numTransInputs;
	int			numDistinctCols = pertrans->numDistinctCols;
	Datum		newAbbrevVal = (Datum) 0;
	Datum		oldAbbrevVal = (Datum) 0;
	bool		haveOldValue = false;
	TupleTableSlot *save = aggstate->tmpcontext->ecxt_outertuple;
	int			i;

	tuplesort_performsort(pertrans->sortstates[aggstate->current_set]);

	ExecClearTuple(slot1);
	if (slot2)
		ExecClearTuple(slot2);

	while (tuplesort_gettupleslot(pertrans->sortstates[aggstate->current_set],
								  true, true, slot1, &newAbbrevVal))
	{
		CHECK_FOR_INTERRUPTS();

		tmpcontext->ecxt_outertuple = slot1;
		tmpcontext->ecxt_innertuple = slot2;

		if (numDistinctCols == 0 ||
			!haveOldValue ||
			newAbbrevVal != oldAbbrevVal ||
			!ExecQual(pertrans->equalfnMulti, tmpcontext))
		{
			/*
			 * 将前 numTransInputs 列提取为 Datum，以便传递给 transfn。
			 */
			slot_getsomeattrs(slot1, numTransInputs);

			/* 将值装入 fcinfo */
			/* 从 1 开始，因为第 0 个参数是状态转移值 */
			for (i = 0; i < numTransInputs; i++)
			{
				fcinfo->args[i + 1].value = slot1->tts_values[i];
				fcinfo->args[i + 1].isnull = slot1->tts_isnull[i];
			}

			advance_transition_function(aggstate, pertrans, pergroupstate);

			if (numDistinctCols > 0)
			{
				/* 交换槽指针以保留当前元组 */
				TupleTableSlot *tmpslot = slot2;

				slot2 = slot1;
				slot1 = tmpslot;
				/* 复用缩略键（abbreviated keys）以避免 ExecQual() 调用 */
				oldAbbrevVal = newAbbrevVal;
				haveOldValue = true;
			}
		}

		/* 每次重置上下文 */
		ResetExprContext(tmpcontext);

		ExecClearTuple(slot1);
	}

	if (slot2)
		ExecClearTuple(slot2);

	tuplesort_end(pertrans->sortstates[aggstate->current_set]);
	pertrans->sortstates[aggstate->current_set] = NULL;

	/* 恢复前一个槽，分组集可能正在使用它 */
	tmpcontext->ecxt_outertuple = save;
}

/*
 * 计算单个聚合的最终值。
 *
 * 本函数仅处理一个分组集（已在 aggstate->current_set 中设置）。
 *
 * finalfn 将在输出元组上下文中运行并返回结果；调用方的
 * CurrentMemoryContext 无关紧要。（但请注意，在某些情况下，
 * 例如没有 finalfn 时，结果可能是指向聚合状态转移值或其内部的
 * 指针。）
 *
 * finalfn 使用 transno 中设置的状态。该状态也可能正在被另一个
 * 聚合函数使用，因此这里绝不能执行破坏性操作。此外，聚合的最终值
 * 可能会在多处使用，因此不得返回可读写（R/W）的展开 Datum。
 */
static void
finalize_aggregate(AggState *aggstate,
				   AggStatePerAgg peragg,
				   AggStatePerGroup pergroupstate,
				   Datum *resultVal, bool *resultIsNull)
{
	LOCAL_FCINFO(fcinfo, FUNC_MAX_ARGS);
	bool		anynull = false;
	MemoryContext oldContext;
	int			i;
	ListCell   *lc;
	AggStatePerTrans pertrans = &aggstate->pertrans[peragg->transno];

	oldContext = MemoryContextSwitchTo(aggstate->ss.ps.ps_ExprContext->ecxt_per_tuple_memory);

	/*
	 * 求值所有直接参数（direct arguments）。即使没有 finalfn（无论如何
	 * 这种情况很少见），我们仍会这样做，以确保副作用按预期发生。
	 * 直接参数放在参数位置 1 及之后，位置 0 留给状态转移值。
	 */
	i = 1;
	foreach(lc, peragg->aggdirectargs)
	{
		ExprState  *expr = (ExprState *) lfirst(lc);

		fcinfo->args[i].value = ExecEvalExpr(expr,
											 aggstate->ss.ps.ps_ExprContext,
											 &fcinfo->args[i].isnull);
		anynull |= fcinfo->args[i].isnull;
		i++;
	}

	/*
	 * 如果提供了 finalfn，则应用聚合的 finalfn，否则返回 transValue。
	 */
	if (OidIsValid(peragg->finalfn_oid))
	{
		int			numFinalArgs = peragg->numFinalArgs;

		/* 为 AggGetAggref() 设置 aggstate->curperagg */
		aggstate->curperagg = peragg;

		InitFunctionCallInfoData(*fcinfo, &peragg->finalfn,
								 numFinalArgs,
								 pertrans->aggCollation,
								 (Node *) aggstate, NULL);

		/* 填入状态转移值 */
		fcinfo->args[0].value =
			MakeExpandedObjectReadOnly(pergroupstate->transValue,
									   pergroupstate->transValueIsNull,
									   pertrans->transtypeLen);
		fcinfo->args[0].isnull = pergroupstate->transValueIsNull;
		anynull |= pergroupstate->transValueIsNull;

		/* 将剩余的所有参数位置填充为空值 */
		for (; i < numFinalArgs; i++)
		{
			fcinfo->args[i].value = (Datum) 0;
			fcinfo->args[i].isnull = true;
			anynull = true;
		}

		if (fcinfo->flinfo->fn_strict && anynull)
		{
			/* 不要用 NULL 输入调用 strict 函数 */
			*resultVal = (Datum) 0;
			*resultIsNull = true;
		}
		else
		{
			Datum		result;

			result = FunctionCallInvoke(fcinfo);
			*resultIsNull = fcinfo->isnull;
			*resultVal = MakeExpandedObjectReadOnly(result,
													fcinfo->isnull,
													peragg->resulttypeLen);
		}
		aggstate->curperagg = NULL;
	}
	else
	{
		*resultVal =
			MakeExpandedObjectReadOnly(pergroupstate->transValue,
									   pergroupstate->transValueIsNull,
									   pertrans->transtypeLen);
		*resultIsNull = pergroupstate->transValueIsNull;
	}

	MemoryContextSwitchTo(oldContext);
}

/*
 * 计算单个部分聚合的输出值。
 *
 * 序列化函数将在输出元组上下文中运行并返回结果；调用方的
 * CurrentMemoryContext 无关紧要。
 */
static void
finalize_partialaggregate(AggState *aggstate,
						  AggStatePerAgg peragg,
						  AggStatePerGroup pergroupstate,
						  Datum *resultVal, bool *resultIsNull)
{
	AggStatePerTrans pertrans = &aggstate->pertrans[peragg->transno];
	MemoryContext oldContext;

	oldContext = MemoryContextSwitchTo(aggstate->ss.ps.ps_ExprContext->ecxt_per_tuple_memory);

	/*
	 * 如果必须在返回 transvalue 前将其序列化，则会设置 serialfn_oid
	 */
	if (OidIsValid(pertrans->serialfn_oid))
	{
		/* 不要用 NULL 输入调用 strict 序列化函数。 */
		if (pertrans->serialfn.fn_strict && pergroupstate->transValueIsNull)
		{
			*resultVal = (Datum) 0;
			*resultIsNull = true;
		}
		else
		{
			FunctionCallInfo fcinfo = pertrans->serialfn_fcinfo;
			Datum		result;

			fcinfo->args[0].value =
				MakeExpandedObjectReadOnly(pergroupstate->transValue,
										   pergroupstate->transValueIsNull,
										   pertrans->transtypeLen);
			fcinfo->args[0].isnull = pergroupstate->transValueIsNull;
			fcinfo->isnull = false;

			result = FunctionCallInvoke(fcinfo);
			*resultIsNull = fcinfo->isnull;
			*resultVal = MakeExpandedObjectReadOnly(result,
													fcinfo->isnull,
													peragg->resulttypeLen);
		}
	}
	else
	{
		*resultVal =
			MakeExpandedObjectReadOnly(pergroupstate->transValue,
									   pergroupstate->transValueIsNull,
									   pertrans->transtypeLen);
		*resultIsNull = pergroupstate->transValueIsNull;
	}

	MemoryContextSwitchTo(oldContext);
}

/*
 * 将构成分组键的属性提取到 hashslot 中。这是计算哈希值或执行查找
 * 所必需的。
 */
static inline void
prepare_hash_slot(AggStatePerHash perhash,
				  TupleTableSlot *inputslot,
				  TupleTableSlot *hashslot)
{
	int			i;

	/* 仅将所需列传入 hashslot */
	slot_getsomeattrs(inputslot, perhash->largestGrpColIdx);
	ExecClearTuple(hashslot);

	for (i = 0; i < perhash->numhashGrpCols; i++)
	{
		int			varNumber = perhash->hashGrpColIdxInput[i] - 1;

		hashslot->tts_values[i] = inputslot->tts_values[varNumber];
		hashslot->tts_isnull[i] = inputslot->tts_isnull[varNumber];
	}
	ExecStoreVirtualTuple(hashslot);
}

/*
 * 准备基于指定的代表元组槽和分组集执行最终化与投影。
 *
 * 在指定的元组槽中，将当前分组集语境下应视为 NULL 的所有属性强制
 * 置为 NULL。同时将当前分组位图暂存在 GroupingExpr 可访问的位置。
 *
 * 这依赖三个条件：
 *
 * 1) 不会有任何代码试图从该槽提取整个元组，只会在求值中引用它，
 * 而求值只会访问各个单独的属性。
 *
 * 2) 不需要将任何系统列置为 NULL。（如果分组子句引用了系统列，
 * 它实际上会在外层计划的 tlist 中投影出来。）
 *
 * 3) 在给定阶段内，某个属性一旦置为 NULL，我们就再也不需要恢复它的值。
 *
 * 以这种方式直接操作槽内部略显丑陋，但共识是替代方案更糟。
 */
static void
prepare_projection_slot(AggState *aggstate, TupleTableSlot *slot, int currentSet)
{
	if (aggstate->phase->grouped_cols)
	{
		Bitmapset  *grouped_cols = aggstate->phase->grouped_cols[currentSet];

		aggstate->grouped_cols = grouped_cols;

		if (TTS_EMPTY(slot))
		{
			/*
			 * 如果处理的是空输入元组（即未提供任何输入行的空分组集），
			 * 则强制所有值为 NULL。
			 */
			ExecStoreAllNullTuple(slot);
		}
		else if (aggstate->all_grouped_cols)
		{
			ListCell   *lc;

			/* all_grouped_cols 按降序排列 */
			slot_getsomeattrs(slot, linitial_int(aggstate->all_grouped_cols));

			foreach(lc, aggstate->all_grouped_cols)
			{
				int			attnum = lfirst_int(lc);

				if (!bms_is_member(attnum, grouped_cols))
					slot->tts_isnull[attnum - 1] = true;
			}
		}
	}
}

/*
 * 计算单个分组中所有聚合的最终值。
 *
 * 本函数一次只处理一个分组集，且必须已由调用方选定。调用方还负责
 * 调整传入的 pergroup 参数，使其指向当前分组集的 transvalues。
 *
 * 结果存放在输出 econtext 的 aggvalues/aggnulls 中。
 */
static void
finalize_aggregates(AggState *aggstate,
					AggStatePerAgg peraggs,
					AggStatePerGroup pergroup)
{
	ExprContext *econtext = aggstate->ss.ps.ps_ExprContext;
	Datum	   *aggvalues = econtext->ecxt_aggvalues;
	bool	   *aggnulls = econtext->ecxt_aggnulls;
	int			aggno;

	/*
	 * 如果存在 DISTINCT 和/或 ORDER BY 聚合，则对其输入排序并运行状态
	 * 转移函数。
	 */
	for (int transno = 0; transno < aggstate->numtrans; transno++)
	{
		AggStatePerTrans pertrans = &aggstate->pertrans[transno];
		AggStatePerGroup pergroupstate;

		pergroupstate = &pergroup[transno];

		if (pertrans->aggsortrequired)
		{
			Assert(aggstate->aggstrategy != AGG_HASHED &&
				   aggstate->aggstrategy != AGG_MIXED);

			if (pertrans->numInputs == 1)
				process_ordered_aggregate_single(aggstate,
												 pertrans,
												 pergroupstate);
			else
				process_ordered_aggregate_multi(aggstate,
												pertrans,
												pergroupstate);
		}
		else if (pertrans->numDistinctCols > 0 && pertrans->haslast)
		{
			pertrans->haslast = false;

			if (pertrans->numDistinctCols == 1)
			{
				if (!pertrans->inputtypeByVal && !pertrans->lastisnull)
					pfree(DatumGetPointer(pertrans->lastdatum));

				pertrans->lastisnull = false;
				pertrans->lastdatum = (Datum) 0;
			}
			else
				ExecClearTuple(pertrans->uniqslot);
		}
	}

	/*
	 * 运行最终函数。
	 */
	for (aggno = 0; aggno < aggstate->numaggs; aggno++)
	{
		AggStatePerAgg peragg = &peraggs[aggno];
		int			transno = peragg->transno;
		AggStatePerGroup pergroupstate;

		pergroupstate = &pergroup[transno];

		if (DO_AGGSPLIT_SKIPFINAL(aggstate->aggsplit))
			finalize_partialaggregate(aggstate, peragg, pergroupstate,
									  &aggvalues[aggno], &aggnulls[aggno]);
		else
			finalize_aggregate(aggstate, peragg, pergroupstate,
							   &aggvalues[aggno], &aggnulls[aggno]);
	}
}

/*
 * 投影单个分组的结果（其聚合已由 finalize_aggregates 计算完毕）。
 * 返回结果槽；如果没有可投影的行（被 qual 过滤掉），则返回 NULL。
 */
static TupleTableSlot *
project_aggregates(AggState *aggstate)
{
	ExprContext *econtext = aggstate->ss.ps.ps_ExprContext;

	/*
	 * 检查 qual（HAVING 子句）；如果该分组不匹配，则忽略它。
	 */
	if (ExecQual(aggstate->ss.ps.qual, econtext))
	{
		/*
		 * 使用聚合结果和代表输入元组构造并返回投影元组。
		 */
		return ExecProject(aggstate->ss.ps.ps_ProjInfo);
	}
	else
		InstrCountFiltered1(aggstate, 1);

	return NULL;
}

/*
 * 找出所需的输入元组列，并将其划分为聚合列集合与非聚合列集合。
 */
static void
find_cols(AggState *aggstate, Bitmapset **aggregated, Bitmapset **unaggregated)
{
	Agg		   *agg = (Agg *) aggstate->ss.ps.plan;
	FindColsContext context;

	context.is_aggref = false;
	context.aggregated = NULL;
	context.unaggregated = NULL;

	/* 检查 tlist 和 quals */
	(void) find_cols_walker((Node *) agg->plan.targetlist, &context);
	(void) find_cols_walker((Node *) agg->plan.qual, &context);

	/* 在某些情况下，分组列不会出现在 tlist 中 */
	for (int i = 0; i < agg->numCols; i++)
		context.unaggregated = bms_add_member(context.unaggregated,
											  agg->grpColIdx[i]);

	*aggregated = context.aggregated;
	*unaggregated = context.unaggregated;
}

static bool
find_cols_walker(Node *node, FindColsContext *context)
{
	if (node == NULL)
		return false;
	if (IsA(node, Var))
	{
		Var		   *var = (Var *) node;

		/* setrefs.c 应当已将 varno 设为 OUTER_VAR */
		Assert(var->varno == OUTER_VAR);
		Assert(var->varlevelsup == 0);
		if (context->is_aggref)
			context->aggregated = bms_add_member(context->aggregated,
												 var->varattno);
		else
			context->unaggregated = bms_add_member(context->unaggregated,
												   var->varattno);
		return false;
	}
	if (IsA(node, Aggref))
	{
		Assert(!context->is_aggref);
		context->is_aggref = true;
		expression_tree_walker(node, find_cols_walker, context);
		context->is_aggref = false;
		return false;
	}
	return expression_tree_walker(node, find_cols_walker, context);
}

/*
 * 将哈希表（重新）初始化为空。
 *
 * 要实现哈希聚合，我们需要一个哈希表，为每组不同的 GROUP BY 列值
 * 存储一个代表元组和一个 AggStatePerGroup 结构体数组。我们根据
 * GROUP BY 列计算哈希键。每个条目的每组数据在 initialize_hash_entry()
 * 中分配。
 *
 * 对于我们要执行哈希的每个分组集，都有一个独立的哈希表及关联的
 * perhash 数据结构。
 *
 * 哈希表的内容位于 aggstate 的 hash_tuplescxt 内存上下文中（所有
 * 哈希表共用这一个上下文，因为它们总是在同一时刻重置）。
 */
static void
build_hash_tables(AggState *aggstate)
{
	int			setno;

	for (setno = 0; setno < aggstate->num_hashes; ++setno)
	{
		AggStatePerHash perhash = &aggstate->perhash[setno];
		double		nbuckets;
		Size		memory;

		if (perhash->hashtable != NULL)
		{
			ResetTupleHashTable(perhash->hashtable);
			continue;
		}

		memory = aggstate->hash_mem_limit / aggstate->num_hashes;

		/* 为每个哈希表选择合理的桶数量 */
		nbuckets = hash_choose_num_buckets(aggstate->hashentrysize,
										   perhash->aggnode->numGroups,
										   memory);

#ifdef USE_INJECTION_POINTS
		if (IS_INJECTION_POINT_ATTACHED("hash-aggregate-oversize-table"))
		{
			nbuckets = memory / TupleHashEntrySize();
			INJECTION_POINT_CACHED("hash-aggregate-oversize-table", NULL);
		}
#endif

		build_hash_table(aggstate, setno, nbuckets);
	}

	aggstate->hash_ngroups_current = 0;
}

/*
 * 为当前分组集构建单个哈希表。
 */
static void
build_hash_table(AggState *aggstate, int setno, double nbuckets)
{
	AggStatePerHash perhash = &aggstate->perhash[setno];
	MemoryContext metacxt = aggstate->hash_metacxt;
	MemoryContext tuplescxt = aggstate->hash_tuplescxt;
	MemoryContext tmpcxt = aggstate->tmpcontext->ecxt_per_tuple_memory;
	Size		additionalsize;

	Assert(aggstate->aggstrategy == AGG_HASHED ||
		   aggstate->aggstrategy == AGG_MIXED);

	/*
	 * 用于确保哈希表初始分配不超过 hash_mem。注意，该估算不包含按引用
	 * 传递的状态转移值所占空间，也不包含每个分组的代表元组。
	 */
	additionalsize = aggstate->numtrans * sizeof(AggStatePerGroupData);

	perhash->hashtable = BuildTupleHashTable(&aggstate->ss.ps,
											 perhash->hashslot->tts_tupleDescriptor,
											 perhash->hashslot->tts_ops,
											 perhash->numCols,
											 perhash->hashGrpColIdxHash,
											 perhash->eqfuncoids,
											 perhash->hashfunctions,
											 perhash->aggnode->grpCollations,
											 nbuckets,
											 additionalsize,
											 metacxt,
											 tuplescxt,
											 tmpcxt,
											 DO_AGGSPLIT_SKIPFINAL(aggstate->aggsplit));
}

/*
 * 计算实际需要存入哈希表条目的列。来自子计划节点的输入元组将包含
 * 分组列、目标列表与 qual 中引用的其他列、用于计算聚合函数的列，
 * 以及可能完全不会用到的垃圾列（junk columns）。哈希表中只需存储
 * 前两类列，去掉其余列能使表条目显著变小。哈希表只包含相关列，
 * 并在 lookup_hash_entries() / agg_retrieve_hash_table() 中与常规
 * 输入描述符的格式相互打包/解包。
 *
 * 除分组列外，额外列来自两处：首先是不必单独参与分组的函数依赖列，
 * 其次是用于行标记（row-marks）的 ctid。
 *
 * 为消除重复，我们构建所需列的 bitmapset，再构建包含在哈希表中的
 * 列数组。如果传入的 grpColIdx 含重复项（这在半连接/DISTINCT 产生的
 * 边界情况下可能发生），则仍可能存在重复列；这些重复列并非总能移除，
 * 因为无法确定它们是否会使用相同的哈希函数。
 *
 * 注意，该数组会在 ExecReScanAgg 期间保留，因此我们在 per-query
 * 上下文中分配它（与哈希表本身不同）。
 */
static void
find_hash_columns(AggState *aggstate)
{
	Bitmapset  *base_colnos;
	Bitmapset  *aggregated_colnos;
	TupleDesc	scanDesc = aggstate->ss.ss_ScanTupleSlot->tts_tupleDescriptor;
	List	   *outerTlist = outerPlanState(aggstate)->plan->targetlist;
	int			numHashes = aggstate->num_hashes;
	EState	   *estate = aggstate->ss.ps.state;
	int			j;

	/* 找出 tlist 和 qual 中所需的 Var */
	find_cols(aggstate, &aggregated_colnos, &base_colnos);
	aggstate->colnos_needed = bms_union(base_colnos, aggregated_colnos);
	aggstate->max_colno_needed = 0;
	aggstate->all_cols_needed = true;

	for (int i = 0; i < scanDesc->natts; i++)
	{
		int			colno = i + 1;

		if (bms_is_member(colno, aggstate->colnos_needed))
			aggstate->max_colno_needed = colno;
		else
			aggstate->all_cols_needed = false;
	}

	for (j = 0; j < numHashes; ++j)
	{
		AggStatePerHash perhash = &aggstate->perhash[j];
		Bitmapset  *colnos = bms_copy(base_colnos);
		AttrNumber *grpColIdx = perhash->aggnode->grpColIdx;
		List	   *hashTlist = NIL;
		TupleDesc	hashDesc;
		int			maxCols;
		int			i;

		perhash->largestGrpColIdx = 0;

		/*
		 * 如果正在处理分组集，那么某些 Var 可能只是为了其他分组集而在
		 * tlist/qual 中被引用，但在做哈希时并不需要；也就是说，
		 * prepare_projection_slot 会将它们置为 NULL，因此没有必要存储它们。
		 * 使用 prepare_projection_slot 的逻辑来确定哪些列需要存储。
		 */
		if (aggstate->phases[0].grouped_cols)
		{
			Bitmapset  *grouped_cols = aggstate->phases[0].grouped_cols[j];
			ListCell   *lc;

			foreach(lc, aggstate->all_grouped_cols)
			{
				int			attnum = lfirst_int(lc);

				if (!bms_is_member(attnum, grouped_cols))
					colnos = bms_del_member(colnos, attnum);
			}
		}

		/*
		 * 计算最大输入列数，并考虑 grpColIdx 数组中可能存在的重复项；
		 * 在 HashAggregate 作为半连接或 DISTINCT 一部分生成的某些边界情况下，
		 * 可能出现重复列。
		 */
		maxCols = bms_num_members(colnos) + perhash->numCols;

		perhash->hashGrpColIdxInput =
			palloc(maxCols * sizeof(AttrNumber));
		perhash->hashGrpColIdxHash =
			palloc(perhash->numCols * sizeof(AttrNumber));

		/* 将所有分组列加入 colnos */
		for (i = 0; i < perhash->numCols; i++)
			colnos = bms_add_member(colnos, grpColIdx[i]);

		/*
		 * 首先为直接参与哈希的列构建映射。它们排在最前面，因为在计算哈希值
		 * 以及精确比较元组时会访问它们。我们也为 execGrouping 构建简单映射，
		 * 使其知道在输入中何处找到待哈希/待比较的列。
		 */
		for (i = 0; i < perhash->numCols; i++)
		{
			perhash->hashGrpColIdxInput[i] = grpColIdx[i];
			perhash->hashGrpColIdxHash[i] = i + 1;
			perhash->numhashGrpCols++;
			/* 删除已映射的列 */
			colnos = bms_del_member(colnos, grpColIdx[i]);
		}

		/* 并添加其余列 */
		i = -1;
		while ((i = bms_next_member(colnos, i)) >= 0)
		{
			perhash->hashGrpColIdxInput[perhash->numhashGrpCols] = i;
			perhash->numhashGrpCols++;
		}

		/* 并为哈希表构建元组描述符 */
		for (i = 0; i < perhash->numhashGrpCols; i++)
		{
			int			varNumber = perhash->hashGrpColIdxInput[i] - 1;

			hashTlist = lappend(hashTlist, list_nth(outerTlist, varNumber));
			perhash->largestGrpColIdx =
				Max(varNumber + 1, perhash->largestGrpColIdx);
		}

		hashDesc = ExecTypeFromTL(hashTlist);

		execTuplesHashPrepare(perhash->numCols,
							  perhash->aggnode->grpOperators,
							  &perhash->eqfuncoids,
							  &perhash->hashfunctions);
		perhash->hashslot =
			ExecAllocTableSlot(&estate->es_tupleTable, hashDesc,
							   &TTSOpsMinimalTuple, 0);

		list_free(hashTlist);
		bms_free(colnos);
	}

	bms_free(base_colnos);
}

/*
 * 估算每个哈希表条目的开销。
 */
Size
hash_agg_entry_size(int numTrans, Size tupleWidth, Size transitionSpace)
{
	Size		tupleChunkSize;
	Size		pergroupChunkSize;
	Size		transitionChunkSize;
	Size		tupleSize = (MAXALIGN(SizeofMinimalTupleHeader) +
							 tupleWidth);
	Size		pergroupSize = numTrans * sizeof(AggStatePerGroupData);

	/*
	 * 条目使用 Bump 分配器，因此块（chunk）大小与请求大小相同。
	 */
	tupleChunkSize = MAXALIGN(tupleSize);
	pergroupChunkSize = pergroupSize;

	/*
	 * 状态转移值使用 AllocSet，它带有块头（chunk header），并且也采用
	 * 2 的幂次大小分配。
	 */
	if (transitionSpace > 0)
		transitionChunkSize = CHUNKHDRSZ + pg_nextpower2_size_t(transitionSpace);
	else
		transitionChunkSize = 0;

	return
		TupleHashEntrySize() +
		tupleChunkSize +
		pergroupChunkSize +
		transitionChunkSize;
}

/*
 * hashagg_recompile_expressions()
 *
 * 识别正确的阶段，根据参数编译对应的表达式，然后将 phase->evalfunc
 * 设为该表达式。
 *
 * 根据哈希聚合是否已落盘、以及是从外层计划还是从磁带读取，需要不同
 * 版本的编译表达式。在落盘前，表达式从外层计划读取，不需要执行 NULL
 * 检查。HashAgg 开始落盘后，不再在哈希表中创建新分组，且
 * AggStatePerGroup 数组可能为 NULL；因此我们需要在表达式中加入空指针
 * 检查。随后，从磁带读取落盘数据时，我们将外层槽类型更改为固定的
 * 最小元组槽。
 *
 * 每次都重新编译会造成浪费，因此将编译后的表达式缓存在
 * AggStatePerPhase 中，并在适当时复用。
 */
static void
hashagg_recompile_expressions(AggState *aggstate, bool minslot, bool nullcheck)
{
	AggStatePerPhase phase;
	int			i = minslot ? 1 : 0;
	int			j = nullcheck ? 1 : 0;

	Assert(aggstate->aggstrategy == AGG_HASHED ||
		   aggstate->aggstrategy == AGG_MIXED);

	if (aggstate->aggstrategy == AGG_HASHED)
		phase = &aggstate->phases[0];
	else						/* AGG_MIXED */
		phase = &aggstate->phases[1];

	if (phase->evaltrans_cache[i][j] == NULL)
	{
		const TupleTableSlotOps *outerops = aggstate->ss.ps.outerops;
		bool		outerfixed = aggstate->ss.ps.outeropsfixed;
		bool		dohash = true;
		bool		dosort = false;

		/*
		 * 如果 minslot 为 true，表示正在处理落盘批次（在
		 * agg_refill_hash_table() 内），且不得推进已排序分组集。
		 */
		if (aggstate->aggstrategy == AGG_MIXED && !minslot)
			dosort = true;

		/* 编译表达式时临时更改 outerops */
		if (minslot)
		{
			aggstate->ss.ps.outerops = &TTSOpsMinimalTuple;
			aggstate->ss.ps.outeropsfixed = true;
		}

		phase->evaltrans_cache[i][j] = ExecBuildAggTrans(aggstate, phase,
														 dosort, dohash,
														 nullcheck);

		/* 恢复原值 */
		aggstate->ss.ps.outerops = outerops;
		aggstate->ss.ps.outeropsfixed = outerfixed;
	}

	phase->evaltrans = phase->evaltrans_cache[i][j];
}

/*
 * 设置触发落盘的限制，以避免超过 hash_mem。考虑预期要创建的分区数
 * （如果确实落盘）。
 *
 * 存在两个限制：内存限制以及 ngroups 限制。当我们预期状态转移值会
 * 显著大于初始值时，ngroups 限制变得很重要。
 */
void
hash_agg_set_limits(double hashentrysize, double input_groups, int used_bits,
					Size *mem_limit, uint64 *ngroups_limit,
					int *num_partitions)
{
	int			npartitions;
	Size		partition_mem;
	Size		hash_mem_limit = get_hash_memory_limit();

	/* 若预期不会落盘，则使用全部 hash_mem */
	if (input_groups * hashentrysize <= hash_mem_limit)
	{
		if (num_partitions != NULL)
			*num_partitions = 0;
		*mem_limit = hash_mem_limit;
		*ngroups_limit = hash_mem_limit / hashentrysize;
		return;
	}

	/*
	 * 计算落盘的预期内存需求，即需要同时打开的所有磁带所需的缓冲区大小。
	 * 然后从可用于存放哈希表的内存中减去该值。
	 */
	npartitions = hash_choose_num_partitions(input_groups,
											 hashentrysize,
											 used_bits,
											 NULL);
	if (num_partitions != NULL)
		*num_partitions = npartitions;

	partition_mem =
		HASHAGG_READ_BUFFER_SIZE +
		HASHAGG_WRITE_BUFFER_SIZE * npartitions;

	/*
	 * 不要将限制设在 hash_mem 的 3/4 以下。在那种情况下，分区数已处于
	 * 最小值，因此无论如何都不会大幅超出 work_mem。
	 */
	if (hash_mem_limit > 4 * partition_mem)
		*mem_limit = hash_mem_limit - partition_mem;
	else
		*mem_limit = hash_mem_limit * 0.75;

	if (*mem_limit > hashentrysize)
		*ngroups_limit = *mem_limit / hashentrysize;
	else
		*ngroups_limit = 1;
}

/*
 * hash_agg_check_limits
 *
 * 向哈希表添加新分组后，检查是否需要进入落盘模式（spill mode）。
 * 内存分配可能在未添加新分组时发生（例如状态转移状态大小增长），
 * 因此该检查并不完美。
 */
static void
hash_agg_check_limits(AggState *aggstate)
{
	uint64		ngroups = aggstate->hash_ngroups_current;
	Size		meta_mem = MemoryContextMemAllocated(aggstate->hash_metacxt,
													 true);
	Size		entry_mem = MemoryContextMemAllocated(aggstate->hash_tuplescxt,
													  true);
	Size		tval_mem = MemoryContextMemAllocated(aggstate->hashcontext->ecxt_per_tuple_memory,
													 true);
	Size		total_mem = meta_mem + entry_mem + tval_mem;
	bool		do_spill = false;

#ifdef USE_INJECTION_POINTS
	if (ngroups >= 1000)
	{
		if (IS_INJECTION_POINT_ATTACHED("hash-aggregate-spill-1000"))
		{
			do_spill = true;
			INJECTION_POINT_CACHED("hash-aggregate-spill-1000", NULL);
		}
	}
#endif

	/*
	 * 除非哈希表中至少有一个分组，否则不要落盘，以确保即便在边界情况下
	 * 也能取得进展。
	 */
	if (aggstate->hash_ngroups_current > 0 &&
		(total_mem > aggstate->hash_mem_limit ||
		 ngroups > aggstate->hash_ngroups_limit))
	{
		do_spill = true;
	}

	if (do_spill)
		hash_agg_enter_spill_mode(aggstate);
}

/*
 * 进入 "spill mode"（落盘模式），即不再向任何哈希表添加新分组。
 * 本应创建新分组的元组改为落盘保存，稍后再行处理。
 */
static void
hash_agg_enter_spill_mode(AggState *aggstate)
{
	INJECTION_POINT("hash-aggregate-enter-spill-mode", NULL);
	aggstate->hash_spill_mode = true;
	hashagg_recompile_expressions(aggstate, aggstate->table_filled, true);

	if (!aggstate->hash_ever_spilled)
	{
		Assert(aggstate->hash_tapeset == NULL);
		Assert(aggstate->hash_spills == NULL);

		aggstate->hash_ever_spilled = true;

		aggstate->hash_tapeset = LogicalTapeSetCreate(true, NULL, -1);

		aggstate->hash_spills = palloc_array(HashAggSpill, aggstate->num_hashes);

		for (int setno = 0; setno < aggstate->num_hashes; setno++)
		{
			AggStatePerHash perhash = &aggstate->perhash[setno];
			HashAggSpill *spill = &aggstate->hash_spills[setno];

			hashagg_spill_init(spill, aggstate->hash_tapeset, 0,
							   perhash->aggnode->numGroups,
							   aggstate->hashentrysize);
		}
	}
}

/*
 * 填充哈希表后更新度量指标。
 *
 * 如果从外层计划读取，from_tape 应为 false；如果从另一条磁带读取，
 * from_tape 应为 true。
 */
static void
hash_agg_update_metrics(AggState *aggstate, bool from_tape, int npartitions)
{
	Size		meta_mem;
	Size		entry_mem;
	Size		hashkey_mem;
	Size		buffer_mem;
	Size		total_mem;

	if (aggstate->aggstrategy != AGG_MIXED &&
		aggstate->aggstrategy != AGG_HASHED)
		return;

	/* 哈希表本身的内存 */
	meta_mem = MemoryContextMemAllocated(aggstate->hash_metacxt, true);

	/* 哈希条目的内存 */
	entry_mem = MemoryContextMemAllocated(aggstate->hash_tuplescxt, true);

	/* 按引用传递（byref）状态转移状态的内存 */
	hashkey_mem = MemoryContextMemAllocated(aggstate->hashcontext->ecxt_per_tuple_memory, true);

	/* 读/写磁带缓冲区的内存（如已落盘） */
	buffer_mem = npartitions * HASHAGG_WRITE_BUFFER_SIZE;
	if (from_tape)
		buffer_mem += HASHAGG_READ_BUFFER_SIZE;

	/* 更新峰值内存 */
	total_mem = meta_mem + entry_mem + hashkey_mem + buffer_mem;
	if (total_mem > aggstate->hash_mem_peak)
		aggstate->hash_mem_peak = total_mem;

	/* 更新磁盘使用量 */
	if (aggstate->hash_tapeset != NULL)
	{
		uint64		disk_used = LogicalTapeSetBlocks(aggstate->hash_tapeset) * (BLCKSZ / 1024);

		if (aggstate->hash_disk_used < disk_used)
			aggstate->hash_disk_used = disk_used;
	}

	/* 根据实际内容更新 hashentrysize 估算值 */
	if (aggstate->hash_ngroups_current > 0)
	{
		aggstate->hashentrysize =
			TupleHashEntrySize() +
			(hashkey_mem / (double) aggstate->hash_ngroups_current);
	}
}

/*
 * 创建用于哈希聚合的内存上下文。
 */
static void
hash_create_memory(AggState *aggstate)
{
	Size		maxBlockSize = ALLOCSET_DEFAULT_MAXSIZE;

	/*
	 * hashcontext 的每元组内存将用于按引用传递的状态转移值，并由
	 * AggCheckCallContext() 返回。
	 */
	aggstate->hashcontext = CreateWorkExprContext(aggstate->ss.ps.state);

	/*
	 * meta 上下文将用于 TupleHashEntryData 的桶数组（在分组集情况下为
	 * 多个数组）。随着哈希表增长，桶数组会翻倍并释放旧数组，因此适合使用
	 * AllocSet。对于大型桶数组，会走大块分配路径，因此不必担心因 2 的
	 * 幂次大小分配而浪费空间。
	 */
	aggstate->hash_metacxt = AllocSetContextCreate(aggstate->ss.ps.state->es_query_cxt,
												   "HashAgg meta context",
												   ALLOCSET_DEFAULT_SIZES);

	/*
	 * 哈希条目本身（包含分组键 firstTuple 以及 pergroup 数据）存储在
	 * table 上下文中。由于直到整个哈希表重置时才会释放条目，因此可以
	 * 使用 bump 分配器。bump 分配器分配更快，还能避免在块头或 2 的幂次
	 * 大小分配上浪费空间。
	 *
	 * 与 CreateWorkExprContext() 类似，对于较小的 work_mem 使用较小的
	 * 尺寸配置，以避免内存使用量大幅跃升。
	 */

	/*
	 * 与 CreateWorkExprContext() 类似，对于较小的 work_mem 使用较小的
	 * 尺寸配置，以避免内存使用量大幅跃升。
	 */
	maxBlockSize = pg_prevpower2_size_t(work_mem * (Size) 1024 / 16);

	/* 但不大于 ALLOCSET_DEFAULT_MAXSIZE */
	maxBlockSize = Min(maxBlockSize, ALLOCSET_DEFAULT_MAXSIZE);

	/* 且不小于 ALLOCSET_DEFAULT_INITSIZE */
	maxBlockSize = Max(maxBlockSize, ALLOCSET_DEFAULT_INITSIZE);

	aggstate->hash_tuplescxt = BumpContextCreate(aggstate->ss.ps.state->es_query_cxt,
												 "HashAgg hashed tuples",
												 ALLOCSET_DEFAULT_MINSIZE,
												 ALLOCSET_DEFAULT_INITSIZE,
												 maxBlockSize);

}

/*
 * 为初始哈希表大小选择合理的桶数量。
 */
static double
hash_choose_num_buckets(double hashentrysize, double ngroups, Size memory)
{
	double		max_nbuckets;
	double		nbuckets = ngroups;

	max_nbuckets = memory / hashentrysize;

	/*
	 * 低估优于高估。过多的桶会挤占分组键和状态转移值所需的空间。
	 */
	max_nbuckets /= 2;

	if (nbuckets > max_nbuckets)
		nbuckets = max_nbuckets;

	/*
	 * BuildTupleHashTable 会钳制任何明显荒谬的结果，因此这里不必过于
	 * 谨慎。
	 */
	return nbuckets;
}

/*
 * 确定落盘时要创建的分区数，该值始终是 2 的幂。如果
 * log2_npartitions 非 NULL，则将 *log2_npartitions 设为分区数的
 * log2()。
 */
static int
hash_choose_num_partitions(double input_groups, double hashentrysize,
						   int used_bits, int *log2_npartitions)
{
	Size		hash_mem_limit = get_hash_memory_limit();
	double		partition_limit;
	double		mem_wanted;
	double		dpartitions;
	int			npartitions;
	int			partition_bits;

	/*
	 * 避免创建过多分区，以免打开的分区文件所需内存超过 hash_mem 的 1/4。
	 */
	partition_limit =
		(hash_mem_limit * 0.25 - HASHAGG_READ_BUFFER_SIZE) /
		HASHAGG_WRITE_BUFFER_SIZE;

	mem_wanted = HASHAGG_PARTITION_FACTOR * input_groups * hashentrysize;

	/* 创建足够多的分区，使每个分区很可能能放入内存 */
	dpartitions = 1 + (mem_wanted / hash_mem_limit);

	if (dpartitions > partition_limit)
		dpartitions = partition_limit;

	if (dpartitions < HASHAGG_MIN_PARTITIONS)
		dpartitions = HASHAGG_MIN_PARTITIONS;
	if (dpartitions > HASHAGG_MAX_PARTITIONS)
		dpartitions = HASHAGG_MAX_PARTITIONS;

	/* HASHAGG_MAX_PARTITIONS 上限保证了该转换安全 */
	npartitions = (int) dpartitions;

	/* 计算 ceil(log2(npartitions)) */
	partition_bits = pg_ceil_log2_32(npartitions);

	/* 确保不会耗尽哈希位 */
	if (partition_bits + used_bits >= 32)
		partition_bits = 32 - used_bits;

	if (log2_npartitions != NULL)
		*log2_npartitions = partition_bits;

	/* 分区数将是 2 的幂 */
	npartitions = 1 << partition_bits;

	return npartitions;
}

/*
 * 初始化新创建的 TupleHashEntry。
 */
static void
initialize_hash_entry(AggState *aggstate, TupleHashTable hashtable,
					  TupleHashEntry entry)
{
	AggStatePerGroup pergroup;
	int			transno;

	aggstate->hash_ngroups_current++;
	hash_agg_check_limits(aggstate);

	/* 无需分配或初始化每组状态 */
	if (aggstate->numtrans == 0)
		return;

	pergroup = (AggStatePerGroup) TupleHashEntryGetAdditional(hashtable, entry);

	/*
	 * 为新的元组分组初始化聚合；lookup_hash_entries() 已选定对应的分组集。
	 */
	for (transno = 0; transno < aggstate->numtrans; transno++)
	{
		AggStatePerTrans pertrans = &aggstate->pertrans[transno];
		AggStatePerGroup pergroupstate = &pergroup[transno];

		initialize_aggregate(aggstate, pertrans, pergroupstate);
	}
}

/*
 * 在所有哈希分组集中查找当前元组的哈希条目。
 *
 * 如果处于 "spill mode"（落盘模式），某些条目可能会留为 NULL。同一
 * 元组在每个分组集中属于不同的分组，因此可能在某个分组集中匹配已在
 * 内存中的分组，而在另一个分组集中匹配不在内存中的分组。处于
 * "spill mode" 时，对于未命中内存中分组的每个分组集，该元组都会
 * 落盘保存。
 *
 * 注意：同一元组可能为多个不同分组集重复落盘。这看似浪费，实则是
 * 一种权衡：如果为多个分组集多次落盘该元组，就可以按每个分组集分别
 * 分区，从而让重新填充哈希表变得非常高效。
 */
static void
lookup_hash_entries(AggState *aggstate)
{
	AggStatePerGroup *pergroup = aggstate->hash_pergroup;
	TupleTableSlot *outerslot = aggstate->tmpcontext->ecxt_outertuple;
	int			setno;

	for (setno = 0; setno < aggstate->num_hashes; setno++)
	{
		AggStatePerHash perhash = &aggstate->perhash[setno];
		TupleHashTable hashtable = perhash->hashtable;
		TupleTableSlot *hashslot = perhash->hashslot;
		TupleHashEntry entry;
		uint32		hash;
		bool		isnew = false;
		bool	   *p_isnew;

		/* 如果哈希表已落盘，则不要创建新条目 */
		p_isnew = aggstate->hash_spill_mode ? NULL : &isnew;

		select_current_set(aggstate, setno, true);
		prepare_hash_slot(perhash,
						  outerslot,
						  hashslot);

		entry = LookupTupleHashEntry(hashtable, hashslot,
									 p_isnew, &hash);

		if (entry != NULL)
		{
			if (isnew)
				initialize_hash_entry(aggstate, hashtable, entry);
			pergroup[setno] = TupleHashEntryGetAdditional(hashtable, entry);
		}
		else
		{
			HashAggSpill *spill = &aggstate->hash_spills[setno];
			TupleTableSlot *slot = aggstate->tmpcontext->ecxt_outertuple;

			if (spill->partitions == NULL)
				hashagg_spill_init(spill, aggstate->hash_tapeset, 0,
								   perhash->aggnode->numGroups,
								   aggstate->hashentrysize);

			hashagg_spill_tuple(aggstate, spill, slot, hash);
			pergroup[setno] = NULL;
		}
	}
}

/*
 * ExecAgg -
 *
 * 	  ExecAgg 从外层子计划接收元组，并对目标列表或 qual 中出现的
 * 	  每个聚合函数调用（Aggref 节点）聚合其对应属性。参与聚合的元组
 * 	  数量取决于所选的是分组聚合还是普通聚合。在分组聚合中，我们为
 * 	  每个分组生成一行结果；在普通聚合中，整个查询只生成一行结果。
 * 	  无论哪种情况，每个聚合的值都存放在表达式上下文中，供
 * 	  ExecProject 求值结果元组时使用。
 */
static TupleTableSlot *
ExecAgg(PlanState *pstate)
{
	AggState   *node = castNode(AggState, pstate);
	TupleTableSlot *result = NULL;

	CHECK_FOR_INTERRUPTS();

	if (!node->agg_done)
	{
		/* 根据策略分派 */
		switch (node->phase->aggstrategy)
		{
			case AGG_HASHED:
				if (!node->table_filled)
					agg_fill_hash_table(node);
				pg_fallthrough;
			case AGG_MIXED:
				result = agg_retrieve_hash_table(node);
				break;
			case AGG_PLAIN:
			case AGG_SORTED:
				result = agg_retrieve_direct(node);
				break;
		}

		if (!TupIsNull(result))
			return result;
	}

	return NULL;
}

/*
 * 非哈希情况下的 ExecAgg
 */
static TupleTableSlot *
agg_retrieve_direct(AggState *aggstate)
{
	Agg		   *node = aggstate->phase->aggnode;
	ExprContext *econtext;
	ExprContext *tmpcontext;
	AggStatePerAgg peragg;
	AggStatePerGroup *pergroups;
	TupleTableSlot *outerslot;
	TupleTableSlot *firstSlot;
	TupleTableSlot *result;
	bool		hasGroupingSets = aggstate->phase->numsets > 0;
	int			numGroupingSets = Max(aggstate->phase->numsets, 1);
	int			currentSet;
	int			nextSetSize;
	int			numReset;
	int			i;

	/*
	 * 从节点获取状态信息
	 *
	 * econtext 是每输出元组表达式上下文
	 *
	 * tmpcontext 是每输入元组表达式上下文
	 */
	econtext = aggstate->ss.ps.ps_ExprContext;
	tmpcontext = aggstate->tmpcontext;

	peragg = aggstate->peragg;
	pergroups = aggstate->pergroups;
	firstSlot = aggstate->ss.ss_ScanTupleSlot;

	/*
	 * 我们循环获取分组，直到找到满足 aggstate->ss.ps.qual 的分组
	 *
	 * 对于分组集，我们维持一个不变量：aggstate->projected_set 要么是
	 * -1（初始调用），要么是我们刚完成处理的分组（已投影出一行或在 qual
	 * 中丢弃）在 gset_lengths 中的下标（从 0 开始）。
	 */
	while (!aggstate->agg_done)
	{
		/*
		 * 为每个分组清理每输出元组上下文，以及 aggcontext（其中包含旧分组
		 * 的任何按引用传递的 transvalues）。某些聚合函数在子上下文中保存
		 * 工作状态；这些子上下文现在会自动重置，无需我们做任何特殊处理。
		 *
		 * 我们使用 ReScanExprContext 而不只是 ResetExprContext，是因为我们
		 * 希望调用所有已注册的关闭回调。这样聚合函数就能确保已清理所有
		 * 非内存资源。
		 */
		ReScanExprContext(econtext);

		/*
		 * 确定在此边界处需要重置多少个分组集。
		 */
		if (aggstate->projected_set >= 0 &&
			aggstate->projected_set < numGroupingSets)
			numReset = aggstate->projected_set + 1;
		else
			numReset = numGroupingSets;

		/*
		 * numReset 在阶段边界处可能变化，但这没关系；我们希望重置当前阶段
		 * 使用的上下文，并在稍后（可能切换阶段后）为新阶段初始化正确数量的
		 * 聚合。
		 */

		for (i = 0; i < numReset; i++)
		{
			ReScanExprContext(aggstate->aggcontexts[i]);
		}

		/*
		 * 检查输入是否已结束且当前阶段没有更多分组需要投影；若是，则进入
		 * 下一阶段或标记为已完成。
		 */
		if (aggstate->input_done == true &&
			aggstate->projected_set >= (numGroupingSets - 1))
		{
			if (aggstate->current_phase < aggstate->numphases - 1)
			{
				initialize_phase(aggstate, aggstate->current_phase + 1);
				aggstate->input_done = false;
				aggstate->projected_set = -1;
				numGroupingSets = Max(aggstate->phase->numsets, 1);
				node = aggstate->phase->aggnode;
				numReset = numGroupingSets;
			}
			else if (aggstate->aggstrategy == AGG_MIXED)
			{
				/*
				 * 混合模式：我们已输出所有分组排序部分，且哈希表已填充完毕，因此
				 * 切换为输出哈希表中的内容。
				 */
				initialize_phase(aggstate, 0);
				aggstate->table_filled = true;
				ResetTupleHashIterator(aggstate->perhash[0].hashtable,
									   &aggstate->perhash[0].hashiter);
				select_current_set(aggstate, 0, true);
				return agg_retrieve_hash_table(aggstate);
			}
			else
			{
				aggstate->agg_done = true;
				break;
			}
		}

		/*
		 * 获取上一个已投影分组集之后的下一个分组集（如有）的列数。这就是
		 * 用于判断是否也已到达该分组集边界时所要比较的列数。
		 */
		if (aggstate->projected_set >= 0 &&
			aggstate->projected_set < (numGroupingSets - 1))
			nextSetSize = aggstate->phase->gset_lengths[aggstate->projected_set + 1];
		else
			nextSetSize = 0;

		/*----------
		 * 如果当前分组集存在子分组，则将其投影出来。
		 *
		 * 满足以下条件时，表示遇到了新分组：
		 * 	- 输入已耗尽，但尚未投影完所有分组集（已在上方检查）
		 * 或者
		 * 	  - 我们已投影出一行，且该行不属于最后一个分组集
		 * 	  并且
		 * 	  - 下一个分组集至少包含一个分组列（因为空分组集仅在输入耗尽后
		 * 	    才投影）
		 * 	  并且
		 * 	  - 上一行与待处理行在下一个分组集的分组列上不同
		 * ----------
		 */
		tmpcontext->ecxt_innertuple = econtext->ecxt_outertuple;
		if (aggstate->input_done ||
			(node->aggstrategy != AGG_PLAIN &&
			 aggstate->projected_set != -1 &&
			 aggstate->projected_set < (numGroupingSets - 1) &&
			 nextSetSize > 0 &&
			 !ExecQualAndReset(aggstate->phase->eqfunctions[nextSetSize - 1],
							   tmpcontext)))
		{
			aggstate->projected_set += 1;

			Assert(aggstate->projected_set < numGroupingSets);
			Assert(nextSetSize > 0 || aggstate->input_done);
		}
		else
		{
			/*
			 * 我们不再关心刚才投影的是哪个分组，下一次投影总是第一个（或唯一的）
			 * 分组集（除非证实输入为空）。
			 */
			aggstate->projected_set = 0;

			/*
			 * 如果我们还没有新分组的第一个元组，则从外层计划获取它。
			 */
			if (aggstate->grp_firstTuple == NULL)
			{
				outerslot = fetch_input_tuple(aggstate);
				if (!TupIsNull(outerslot))
				{
					/*
					 * 复制第一个输入元组；我们将在分组模式下用它进行比较和投影。
					 */
					aggstate->grp_firstTuple = ExecCopySlotHeapTuple(outerslot);
				}
				else
				{
					/* 外层计划根本没有产生任何元组 */
					if (hasGroupingSets)
					{
						/*
						 * 如果根本没有任何输入，则只有在存在大小为 0 的分组集时才需要投影行。
						 * 注意，这意味着不可能存在对未分组 Var 的引用，否则空输出槽会产生
						 * 问题。
						 *
						 * XXX：这已不再成立，我们目前在 finalize_aggregates() 中处理此情况。
						 */
						aggstate->input_done = true;

						while (aggstate->phase->gset_lengths[aggstate->projected_set] > 0)
						{
							aggstate->projected_set += 1;
							if (aggstate->projected_set >= numGroupingSets)
							{
								/*
								 * 这里不能设置 agg_done，因为即便输入为空，我们仍可能有更多阶段需要
								 * 执行。因此必须重启整个外层循环。
								 */
								break;
							}
						}

						if (aggstate->projected_set >= numGroupingSets)
							continue;
					}
					else
					{
						aggstate->agg_done = true;
						/* 如果是分组聚合，我们也不应产生任何元组 */
						if (node->aggstrategy != AGG_PLAIN)
							return NULL;
					}
				}
			}

			/*
			 * 为新的输入元组分组初始化工作状态。
			 */
			initialize_aggregates(aggstate, pergroups, numReset);

			if (aggstate->grp_firstTuple != NULL)
			{
				/*
				 * 将复制的第一个输入元组存入为其预留的元组表槽中。该元组将在从槽中
				 * 清除时被删除。
				 */
				ExecForceStoreHeapTuple(aggstate->grp_firstTuple,
										firstSlot, true);
				aggstate->grp_firstTuple = NULL;	/* 不要保留两个指针 */

				/* 为首次调用 advance_aggregates 做好准备 */
				tmpcontext->ecxt_outertuple = firstSlot;

				/*
				 * 处理每个外层计划元组，然后获取下一个，直到耗尽外层计划或跨越分组
				 * 边界。
				 */
				for (;;)
				{
					/*
					 * 仅在混合聚合的第 1 阶段，我们还需要同时在 advance_aggregates 中
					 * 更新哈希表。
					 */
					if (aggstate->aggstrategy == AGG_MIXED &&
						aggstate->current_phase == 1)
					{
						lookup_hash_entries(aggstate);
					}

					/* 推进聚合（或合并函数） */
					advance_aggregates(aggstate);

					/* 处理每个元组后重置每输入元组上下文 */
					ResetExprContext(tmpcontext);

					outerslot = fetch_input_tuple(aggstate);
					if (TupIsNull(outerslot))
					{
						/* 没有更多可用的外层计划元组 */

						/* 如果构建了哈希表，则收尾所有落盘操作 */
						if (aggstate->aggstrategy == AGG_MIXED &&
							aggstate->current_phase == 1)
							hashagg_finish_initial_spills(aggstate);

						if (hasGroupingSets)
						{
							aggstate->input_done = true;
							break;
						}
						else
						{
							aggstate->agg_done = true;
							break;
						}
					}
					/* 为下一次调用 advance_aggregates 做好准备 */
					tmpcontext->ecxt_outertuple = outerslot;

					/*
					 * 如果正在执行分组，则检查是否已跨越分组边界。
					 */
					if (node->aggstrategy != AGG_PLAIN && node->numCols > 0)
					{
						tmpcontext->ecxt_innertuple = firstSlot;
						if (!ExecQual(aggstate->phase->eqfunctions[node->numCols - 1],
									  tmpcontext))
						{
							aggstate->grp_firstTuple = ExecCopySlotHeapTuple(outerslot);
							break;
						}
					}
				}
			}

			/*
			 * 对于聚合直接参数、节点 qual 和 tlist 中任何对非聚合输入列的引用，
			 * 均使用代表输入元组。（如果未进行分组，且根本没有任何输入行，我们
			 * 会带着空的 firstSlot 来到这里……但既然未分组，就不可能存在对非聚合
			 * 输入列的引用，所以没有问题。）
			 */
			econtext->ecxt_outertuple = firstSlot;
		}

		Assert(aggstate->projected_set >= 0);

		currentSet = aggstate->projected_set;

		prepare_projection_slot(aggstate, econtext->ecxt_outertuple, currentSet);

		select_current_set(aggstate, currentSet, false);

		finalize_aggregates(aggstate,
							peragg,
							pergroups[currentSet]);

		/*
		 * 如果当前没有可投影的行，我们必须继续循环而不能返回 NULL，因为可能
		 * 还有更多分组。
		 */
		result = project_aggregates(aggstate);
		if (result)
			return result;
	}

	/* 没有更多分组 */
	return NULL;
}

/*
 * 哈希情况下的 ExecAgg：读取输入并构建哈希表
 */
static void
agg_fill_hash_table(AggState *aggstate)
{
	TupleTableSlot *outerslot;
	ExprContext *tmpcontext = aggstate->tmpcontext;

	/*
	 * 处理每个外层计划元组，然后获取下一个，直到耗尽外层计划。
	 */
	for (;;)
	{
		outerslot = fetch_input_tuple(aggstate);
		if (TupIsNull(outerslot))
			break;

		/* 为 lookup_hash_entries 和 advance_aggregates 做好准备 */
		tmpcontext->ecxt_outertuple = outerslot;

		/* 查找或构建哈希表条目 */
		lookup_hash_entries(aggstate);

		/* 推进聚合（或合并函数） */
		advance_aggregates(aggstate);

		/*
		 * 处理每个元组后重置每输入元组上下文，但注意哈希查找也会执行此操作
		 */
		ResetExprContext(aggstate->tmpcontext);
	}

	/* 收尾落盘操作（如有） */
	hashagg_finish_initial_spills(aggstate);

	aggstate->table_filled = true;
	/* 初始化以遍历第一个哈希表 */
	select_current_set(aggstate, 0, true);
	ResetTupleHashIterator(aggstate->perhash[0].hashtable,
						   &aggstate->perhash[0].hashiter);
}

/*
 * 如果在哈希聚合期间有任何数据落盘，则重置哈希表并重新处理一批落盘
 * 数据。重新处理一批后，哈希表将再次包含数据，可供
 * agg_retrieve_hash_table_in_memory() 消费。
 *
 * 仅应在所有内存中的哈希表条目均已最终化并发出后调用。
 *
 * 当输入已耗尽且没有更多工作要做时返回 false；否则返回 true。
 */
static bool
agg_refill_hash_table(AggState *aggstate)
{
	HashAggBatch *batch;
	AggStatePerHash perhash;
	HashAggSpill spill;
	LogicalTapeSet *tapeset = aggstate->hash_tapeset;
	bool		spill_initialized = false;

	if (aggstate->hash_batches == NIL)
		return false;

	/* hash_batches 是一个栈，栈顶项位于链表末尾 */
	batch = llast(aggstate->hash_batches);
	aggstate->hash_batches = list_delete_last(aggstate->hash_batches);

	hash_agg_set_limits(aggstate->hashentrysize, batch->input_card,
						batch->used_bits, &aggstate->hash_mem_limit,
						&aggstate->hash_ngroups_limit, NULL);

	/*
	 * 每个批次仅处理一个分组集；将其余项设为 NULL，以便
	 * advance_aggregates() 知道忽略它们。这里不改动已排序分组集的
	 * pergroups，因为稍后重新扫描时会用到它们。无论如何，重新编译后
	 * 也不会再求值已排序分组集的表达式。
	 */
	MemSet(aggstate->hash_pergroup, 0,
		   sizeof(AggStatePerGroup) * aggstate->num_hashes);

	/* 释放内存并重置哈希表 */
	ReScanExprContext(aggstate->hashcontext);
	for (int setno = 0; setno < aggstate->num_hashes; setno++)
		ResetTupleHashTable(aggstate->perhash[setno].hashtable);

	aggstate->hash_ngroups_current = 0;

	/*
	 * 在 AGG_MIXED 模式下，哈希聚合发生在第 1 阶段，输出发生在第 0 阶段。
	 * 因此，在处理批次时切换到第 1 阶段，批次完成后切回第 0 阶段。
	 */
	Assert(aggstate->current_phase == 0);
	if (aggstate->phase->aggstrategy == AGG_MIXED)
	{
		aggstate->current_phase = 1;
		aggstate->phase = &aggstate->phases[aggstate->current_phase];
	}

	select_current_set(aggstate, batch->setno, true);

	perhash = &aggstate->perhash[aggstate->current_set];

	/*
	 * 落盘元组总是作为 MinimalTuple 读回，可能与外层计划不同，因此重新
	 * 编译聚合表达式。
	 *
	 * 我们仍需要 NULL 检查，因为一次只处理一个分组集，其余分组集为 NULL。
	 */
	hashagg_recompile_expressions(aggstate, true, true);

	INJECTION_POINT("hash-aggregate-process-batch", NULL);
	for (;;)
	{
		TupleTableSlot *spillslot = aggstate->hash_spill_rslot;
		TupleTableSlot *hashslot = perhash->hashslot;
		TupleHashTable hashtable = perhash->hashtable;
		TupleHashEntry entry;
		MinimalTuple tuple;
		uint32		hash;
		bool		isnew = false;
		bool	   *p_isnew = aggstate->hash_spill_mode ? NULL : &isnew;

		CHECK_FOR_INTERRUPTS();

		tuple = hashagg_batch_read(batch, &hash);
		if (tuple == NULL)
			break;

		ExecStoreMinimalTuple(tuple, spillslot, true);
		aggstate->tmpcontext->ecxt_outertuple = spillslot;

		prepare_hash_slot(perhash,
						  aggstate->tmpcontext->ecxt_outertuple,
						  hashslot);
		entry = LookupTupleHashEntryHash(hashtable, hashslot,
										 p_isnew, hash);

		if (entry != NULL)
		{
			if (isnew)
				initialize_hash_entry(aggstate, hashtable, entry);
			aggstate->hash_pergroup[batch->setno] = TupleHashEntryGetAdditional(hashtable, entry);
			advance_aggregates(aggstate);
		}
		else
		{
			if (!spill_initialized)
			{
				/*
				 * 推迟落盘初始化直到确实需要时再执行，以免分配永远不会用到的磁带。
				 */
				spill_initialized = true;
				hashagg_spill_init(&spill, tapeset, batch->used_bits,
								   batch->input_card, aggstate->hashentrysize);
			}
			/* 没有内存容纳新分组，执行落盘 */
			hashagg_spill_tuple(aggstate, &spill, spillslot, hash);

			aggstate->hash_pergroup[batch->setno] = NULL;
		}

		/*
		 * 处理每个元组后重置每输入元组上下文，但注意哈希查找也会执行此操作
		 */
		ResetExprContext(aggstate->tmpcontext);
	}

	LogicalTapeClose(batch->input_tape);

	/* 切回第 0 阶段 */
	aggstate->current_phase = 0;
	aggstate->phase = &aggstate->phases[aggstate->current_phase];

	if (spill_initialized)
	{
		hashagg_spill_finish(aggstate, &spill, batch->setno);
		hash_agg_update_metrics(aggstate, true, spill.npartitions);
	}
	else
		hash_agg_update_metrics(aggstate, true, 0);

	aggstate->hash_spill_mode = false;

	/* 准备遍历第一个哈希表 */
	select_current_set(aggstate, batch->setno, true);
	ResetTupleHashIterator(aggstate->perhash[batch->setno].hashtable,
						   &aggstate->perhash[batch->setno].hashiter);

	pfree(batch);

	return true;
}

/*
 * 哈希情况下的 ExecAgg：从哈希表获取分组
 *
 * 耗尽内存中的元组后，还尝试用先前落盘的元组重新填充哈希表。只有当
 * 内存中和落盘的所有元组都耗尽后才返回 NULL。
 */
static TupleTableSlot *
agg_retrieve_hash_table(AggState *aggstate)
{
	TupleTableSlot *result = NULL;

	while (result == NULL)
	{
		result = agg_retrieve_hash_table_in_memory(aggstate);
		if (result == NULL)
		{
			if (!agg_refill_hash_table(aggstate))
			{
				aggstate->agg_done = true;
				break;
			}
		}
	}

	return result;
}

/*
 * 在不考虑任何落盘元组的情况下，从内存哈希表中获取分组。
 */
static TupleTableSlot *
agg_retrieve_hash_table_in_memory(AggState *aggstate)
{
	ExprContext *econtext;
	AggStatePerAgg peragg;
	AggStatePerGroup pergroup;
	TupleHashEntry entry;
	TupleTableSlot *firstSlot;
	TupleTableSlot *result;
	AggStatePerHash perhash;

	/*
	 * 从节点获取状态信息。
	 *
	 * econtext 是每输出元组表达式上下文。
	 */
	econtext = aggstate->ss.ps.ps_ExprContext;
	peragg = aggstate->peragg;
	firstSlot = aggstate->ss.ss_ScanTupleSlot;

	/*
	 * 注意，当我们在循环中切换分组集时，perhash（以及通过它访问的任何
	 * 内容）都可能发生变化。
	 */
	perhash = &aggstate->perhash[aggstate->current_set];

	/*
	 * 我们循环获取分组，直到找到满足 aggstate->ss.ps.qual 的分组
	 */
	for (;;)
	{
		TupleTableSlot *hashslot = perhash->hashslot;
		TupleHashTable hashtable = perhash->hashtable;
		int			i;

		CHECK_FOR_INTERRUPTS();

		/*
		 * 在哈希表中查找下一个条目
		 */
		entry = ScanTupleHashTable(hashtable, &perhash->hashiter);
		if (entry == NULL)
		{
			int			nextset = aggstate->current_set + 1;

			if (nextset < aggstate->num_hashes)
			{
				/*
				 * 切换到下一个分组集，重新初始化，然后重新开始循环。
				 */
				select_current_set(aggstate, nextset, true);

				perhash = &aggstate->perhash[aggstate->current_set];

				ResetTupleHashIterator(perhash->hashtable, &perhash->hashiter);

				continue;
			}
			else
			{
				return NULL;
			}
		}

		/*
		 * 为每个分组清理每输出元组上下文
		 *
		 * 这里刻意不使用 ReScanExprContext；如果任何聚合已注册关闭回调，
		 * 此时不得调用它们，因为我们可能尚未完成该聚合的处理。
		 */
		ResetExprContext(econtext);

		/*
		 * 将代表元组转换回具有正确列的元组。
		 */
		ExecStoreMinimalTuple(TupleHashEntryGetTuple(entry), hashslot, false);
		slot_getallattrs(hashslot);

		ExecClearTuple(firstSlot);
		memset(firstSlot->tts_isnull, true,
			   firstSlot->tts_tupleDescriptor->natts * sizeof(bool));

		for (i = 0; i < perhash->numhashGrpCols; i++)
		{
			int			varNumber = perhash->hashGrpColIdxInput[i] - 1;

			firstSlot->tts_values[varNumber] = hashslot->tts_values[i];
			firstSlot->tts_isnull[varNumber] = hashslot->tts_isnull[i];
		}
		ExecStoreVirtualTuple(firstSlot);

		pergroup = (AggStatePerGroup) TupleHashEntryGetAdditional(hashtable, entry);

		/*
		 * 对于 qual 和 tlist 中任何对非聚合输入列的引用，均使用代表输入元组。
		 */
		econtext->ecxt_outertuple = firstSlot;

		prepare_projection_slot(aggstate,
								econtext->ecxt_outertuple,
								aggstate->current_set);

		finalize_aggregates(aggstate, peragg, pergroup);

		result = project_aggregates(aggstate);
		if (result)
			return result;
	}

	/* 没有更多分组 */
	return NULL;
}

/*
 * hashagg_spill_init
 *
 * 在确定需要落盘后调用。选择要创建的分区数，并初始化这些分区。
 */
static void
hashagg_spill_init(HashAggSpill *spill, LogicalTapeSet *tapeset, int used_bits,
				   double input_groups, double hashentrysize)
{
	int			npartitions;
	int			partition_bits;

	npartitions = hash_choose_num_partitions(input_groups, hashentrysize,
											 used_bits, &partition_bits);

#ifdef USE_INJECTION_POINTS
	if (IS_INJECTION_POINT_ATTACHED("hash-aggregate-single-partition"))
	{
		npartitions = 1;
		partition_bits = 0;
		INJECTION_POINT_CACHED("hash-aggregate-single-partition", NULL);
	}
#endif

	spill->partitions = palloc0_array(LogicalTape *, npartitions);
	spill->ntuples = palloc0_array(int64, npartitions);
	spill->hll_card = palloc0_array(hyperLogLogState, npartitions);

	for (int i = 0; i < npartitions; i++)
		spill->partitions[i] = LogicalTapeCreate(tapeset);

	spill->shift = 32 - used_bits - partition_bits;
	if (spill->shift < 32)
		spill->mask = (npartitions - 1) << spill->shift;
	else
		spill->mask = 0;
	spill->npartitions = npartitions;

	for (int i = 0; i < npartitions; i++)
		initHyperLogLog(&spill->hll_card[i], HASHAGG_HLL_BIT_WIDTH);
}

/*
 * hashagg_spill_tuple
 *
 * 哈希表中已无空间容纳新分组。将其保存到合适的分区以备后用。
 */
static Size
hashagg_spill_tuple(AggState *aggstate, HashAggSpill *spill,
					TupleTableSlot *inputslot, uint32 hash)
{
	TupleTableSlot *spillslot;
	int			partition;
	MinimalTuple tuple;
	LogicalTape *tape;
	int			total_written = 0;
	bool		shouldFree;

	Assert(spill->partitions != NULL);

	/* 仅落盘我们实际需要的属性 */
	if (!aggstate->all_cols_needed)
	{
		spillslot = aggstate->hash_spill_wslot;
		slot_getsomeattrs(inputslot, aggstate->max_colno_needed);
		ExecClearTuple(spillslot);
		for (int i = 0; i < spillslot->tts_tupleDescriptor->natts; i++)
		{
			if (bms_is_member(i + 1, aggstate->colnos_needed))
			{
				spillslot->tts_values[i] = inputslot->tts_values[i];
				spillslot->tts_isnull[i] = inputslot->tts_isnull[i];
			}
			else
				spillslot->tts_isnull[i] = true;
		}
		ExecStoreVirtualTuple(spillslot);
	}
	else
		spillslot = inputslot;

	tuple = ExecFetchSlotMinimalTuple(spillslot, &shouldFree);

	if (spill->shift < 32)
		partition = (hash & spill->mask) >> spill->shift;
	else
		partition = 0;

	spill->ntuples[partition]++;

	/*
	 * 发往给定分区的所有哈希值都有若干公共位，这会导致 HLL 基数估算
	 * 不准。对哈希值再次哈希以获得更均匀的分布。
	 */
	addHyperLogLog(&spill->hll_card[partition], hash_bytes_uint32(hash));

	tape = spill->partitions[partition];

	LogicalTapeWrite(tape, &hash, sizeof(uint32));
	total_written += sizeof(uint32);

	LogicalTapeWrite(tape, tuple, tuple->t_len);
	total_written += tuple->t_len;

	if (shouldFree)
		pfree(tuple);

	return total_written;
}

/*
 * hashagg_batch_new
 *
 * 构造一个 HashAggBatch 项，表示待执行的一轮 HashAgg 迭代。
 */
static HashAggBatch *
hashagg_batch_new(LogicalTape *input_tape, int setno,
				  int64 input_tuples, double input_card, int used_bits)
{
	HashAggBatch *batch = palloc0_object(HashAggBatch);

	batch->setno = setno;
	batch->used_bits = used_bits;
	batch->input_tape = input_tape;
	batch->input_tuples = input_tuples;
	batch->input_card = input_card;

	return batch;
}

/*
 * hashagg_batch_read
 * 		从批次的磁带读取下一个元组。若没有更多元组则返回 NULL。
 */
static MinimalTuple
hashagg_batch_read(HashAggBatch *batch, uint32 *hashp)
{
	LogicalTape *tape = batch->input_tape;
	MinimalTuple tuple;
	uint32		t_len;
	size_t		nread;
	uint32		hash;

	nread = LogicalTapeRead(tape, &hash, sizeof(uint32));
	if (nread == 0)
		return NULL;
	if (nread != sizeof(uint32))
		ereport(ERROR,
				(errcode_for_file_access(),
				 errmsg_internal("unexpected EOF for tape %p: requested %zu bytes, read %zu bytes",
								 tape, sizeof(uint32), nread)));
	if (hashp != NULL)
		*hashp = hash;

	nread = LogicalTapeRead(tape, &t_len, sizeof(t_len));
	if (nread != sizeof(uint32))
		ereport(ERROR,
				(errcode_for_file_access(),
				 errmsg_internal("unexpected EOF for tape %p: requested %zu bytes, read %zu bytes",
								 tape, sizeof(uint32), nread)));

	tuple = (MinimalTuple) palloc(t_len);
	tuple->t_len = t_len;

	nread = LogicalTapeRead(tape,
							(char *) tuple + sizeof(uint32),
							t_len - sizeof(uint32));
	if (nread != t_len - sizeof(uint32))
		ereport(ERROR,
				(errcode_for_file_access(),
				 errmsg_internal("unexpected EOF for tape %p: requested %zu bytes, read %zu bytes",
								 tape, t_len - sizeof(uint32), nread)));

	return tuple;
}

/*
 * hashagg_finish_initial_spills
 *
 * 处理完一个 HashAggBatch 后，它可能已将元组落盘到磁盘。如果确实
 * 落盘，则将落盘分区转换为稍后必须执行的新批次。
 */
static void
hashagg_finish_initial_spills(AggState *aggstate)
{
	int			setno;
	int			total_npartitions = 0;

	if (aggstate->hash_spills != NULL)
	{
		for (setno = 0; setno < aggstate->num_hashes; setno++)
		{
			HashAggSpill *spill = &aggstate->hash_spills[setno];

			total_npartitions += spill->npartitions;
			hashagg_spill_finish(aggstate, spill, setno);
		}

		/*
		 * 我们不再处理来自外层计划的元组，而只处理落盘元组的批次。不再需要
		 * 初始落盘结构体。
		 */
		pfree(aggstate->hash_spills);
		aggstate->hash_spills = NULL;
	}

	hash_agg_update_metrics(aggstate, false, total_npartitions);
	aggstate->hash_spill_mode = false;
}

/*
 * hashagg_spill_finish
 *
 * 将落盘分区转换为新批次。
 */
static void
hashagg_spill_finish(AggState *aggstate, HashAggSpill *spill, int setno)
{
	int			i;
	int			used_bits = 32 - spill->shift;

	if (spill->npartitions == 0)
		return;					/* 未落盘 */

	for (i = 0; i < spill->npartitions; i++)
	{
		LogicalTape *tape = spill->partitions[i];
		HashAggBatch *new_batch;
		double		cardinality;

		/* 如果分区为空，则不创建新的工作批次 */
		if (spill->ntuples[i] == 0)
			continue;

		cardinality = estimateHyperLogLog(&spill->hll_card[i]);
		freeHyperLogLog(&spill->hll_card[i]);

		/* 重绕可在不使用时释放缓冲区 */
		LogicalTapeRewindForRead(tape, HASHAGG_READ_BUFFER_SIZE);

		new_batch = hashagg_batch_new(tape, setno,
									  spill->ntuples[i], cardinality,
									  used_bits);
		aggstate->hash_batches = lappend(aggstate->hash_batches, new_batch);
		aggstate->hash_batches_used++;
	}

	pfree(spill->ntuples);
	pfree(spill->hll_card);
	pfree(spill->partitions);
}

/*
 * 释放与已落盘 HashAgg 相关的资源。
 */
static void
hashagg_reset_spill_state(AggState *aggstate)
{
	/* 释放初始趟的落盘结构 */
	if (aggstate->hash_spills != NULL)
	{
		int			setno;

		for (setno = 0; setno < aggstate->num_hashes; setno++)
		{
			HashAggSpill *spill = &aggstate->hash_spills[setno];

			pfree(spill->ntuples);
			pfree(spill->partitions);
		}
		pfree(aggstate->hash_spills);
		aggstate->hash_spills = NULL;
	}

	/* 释放批次 */
	list_free_deep(aggstate->hash_batches);
	aggstate->hash_batches = NIL;

	/* 关闭磁带集 */
	if (aggstate->hash_tapeset != NULL)
	{
		LogicalTapeSetClose(aggstate->hash_tapeset);
		aggstate->hash_tapeset = NULL;
	}
}


/* -----------------
 * ExecInitAgg
 *
 * 	为规划器生成的 agg 节点创建运行时信息，并初始化其外层子树。
 *
 * -----------------
 */
AggState *
ExecInitAgg(Agg *node, EState *estate, int eflags)
{
	AggState   *aggstate;
	AggStatePerAgg peraggs;
	AggStatePerTrans pertransstates;
	AggStatePerGroup *pergroups;
	Plan	   *outerPlan;
	ExprContext *econtext;
	TupleDesc	scanDesc;
	int			max_aggno;
	int			max_transno;
	int			numaggrefs;
	int			numaggs;
	int			numtrans;
	int			phase;
	int			phaseidx;
	ListCell   *l;
	Bitmapset  *all_grouped_cols = NULL;
	int			numGroupingSets = 1;
	int			numPhases;
	int			numHashes;
	int			i = 0;
	int			j = 0;
	bool		use_hashing = (node->aggstrategy == AGG_HASHED ||
							   node->aggstrategy == AGG_MIXED);

	/* 检查不支持的标志 */
	Assert(!(eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_MARK)));

	/*
	 * 创建状态结构体
	 */
	aggstate = makeNode(AggState);
	aggstate->ss.ps.plan = (Plan *) node;
	aggstate->ss.ps.state = estate;
	aggstate->ss.ps.ExecProcNode = ExecAgg;

	aggstate->aggs = NIL;
	aggstate->numaggs = 0;
	aggstate->numtrans = 0;
	aggstate->aggstrategy = node->aggstrategy;
	aggstate->aggsplit = node->aggsplit;
	aggstate->maxsets = 0;
	aggstate->projected_set = -1;
	aggstate->current_set = 0;
	aggstate->peragg = NULL;
	aggstate->pertrans = NULL;
	aggstate->curperagg = NULL;
	aggstate->curpertrans = NULL;
	aggstate->input_done = false;
	aggstate->agg_done = false;
	aggstate->pergroups = NULL;
	aggstate->grp_firstTuple = NULL;
	aggstate->sort_in = NULL;
	aggstate->sort_out = NULL;

	/*
	 * phases[0] 始终存在，但在排序/普通模式下是占位哑元
	 */
	numPhases = (use_hashing ? 1 : 2);
	numHashes = (use_hashing ? 1 : 0);

	/*
	 * 计算任意阶段中的最大分组集数；这决定部分分配的大小。同时计算
	 * 阶段数，因为所有哈希/混合节点都只贡献单个阶段。
	 */
	if (node->groupingSets)
	{
		numGroupingSets = list_length(node->groupingSets);

		foreach(l, node->chain)
		{
			Agg		   *agg = lfirst(l);

			numGroupingSets = Max(numGroupingSets,
								  list_length(agg->groupingSets));

			/*
			 * 额外的 AGG_HASHED 聚合节点归入第 0 阶段，而其他所有聚合节点都会
			 * 额外增加一个阶段。
			 */
			if (agg->aggstrategy != AGG_HASHED)
				++numPhases;
			else
				++numHashes;
		}
	}

	aggstate->maxsets = numGroupingSets;
	aggstate->numphases = numPhases;

	aggstate->aggcontexts = palloc0_array(ExprContext *, numGroupingSets);

	/*
	 * 创建表达式上下文。我们需要三个或更多个：一个用于每输入元组处理，
	 * 一个用于每输出元组处理，一个用于所有哈希表，另外每个分组集各有
	 * 一个。各分组集的 ExprContext（aggcontexts）的每元组内存上下文
	 * 替代了此前专门用于存放状态转移值的独立内存上下文。我们这里取了点
	 * 巧，使用 ExecAssignExprContext() 来构建所有这些上下文。
	 *
	 * 注意：哪些内容存放在 aggcontexts 中、哪些存放在常规 per-query
	 * 内存上下文中，由一个简单的原则决定：我们希望在分组边界（非哈希时）
	 * 以及 ExecReScanAgg 中重置 aggcontext，以回收不再需要的空间。
	 */
	ExecAssignExprContext(estate, &aggstate->ss.ps);
	aggstate->tmpcontext = aggstate->ss.ps.ps_ExprContext;

	for (i = 0; i < numGroupingSets; ++i)
	{
		ExecAssignExprContext(estate, &aggstate->ss.ps);
		aggstate->aggcontexts[i] = aggstate->ss.ps.ps_ExprContext;
	}

	if (use_hashing)
		hash_create_memory(aggstate);

	ExecAssignExprContext(estate, &aggstate->ss.ps);

	/*
	 * 初始化子节点。
	 *
	 * 如果执行哈希聚合，则子计划无需高效处理 REWIND；参见
	 * ExecReScanAgg。
	 */
	if (node->aggstrategy == AGG_HASHED)
		eflags &= ~EXEC_FLAG_REWIND;
	outerPlan = outerPlan(node);
	outerPlanState(aggstate) = ExecInitNode(outerPlan, estate, eflags);

	/*
	 * 初始化源元组类型。
	 */
	aggstate->ss.ps.outerops =
		ExecGetResultSlotOps(outerPlanState(&aggstate->ss),
							 &aggstate->ss.ps.outeropsfixed);
	aggstate->ss.ps.outeropsset = true;

	ExecCreateScanSlotFromOuterPlan(estate, &aggstate->ss,
									aggstate->ss.ps.outerops);
	scanDesc = aggstate->ss.ss_ScanTupleSlot->tts_tupleDescriptor;

	/*
	 * 如果阶段数超过两个（含可能存在的哑元阶段 0），则输入将使用
	 * tuplesort 重新排序。为此需要一个槽。
	 */
	if (numPhases > 2)
	{
		aggstate->sort_slot = ExecInitExtraTupleSlot(estate, scanDesc,
													 &TTSOpsMinimalTuple);

		/*
		 * tuplesort 的输出和外层子节点的输出可能使用不同类型的槽。多数情况
		 * 下，子节点是 Sort，因而返回 TTSOpsMinimalTuple 类型的槽——但输入也
		 * 可能因索引而预排序，此时可能返回其他类型的槽。
		 *
		 * XXX：为提升效率，最好改为/额外针对各阶段生成具有相应 outerops*
		 * 设置的表达式——对于每组行数很多的聚合，解包（deforming）往往是
		 * 瓶颈。如果存在多个排序阶段，我们知道除第一个之外的所有阶段都使用
		 * TTSOpsMinimalTuple（经由 nodeAgg.c 内部 tuplesort）。
		 */
		if (aggstate->ss.ps.outeropsfixed &&
			aggstate->ss.ps.outerops != &TTSOpsMinimalTuple)
			aggstate->ss.ps.outeropsfixed = false;
	}

	/*
	 * 初始化结果类型、槽和投影。
	 */
	ExecInitResultTupleSlotTL(&aggstate->ss.ps, &TTSOpsVirtual);
	ExecAssignProjectionInfo(&aggstate->ss.ps, NULL);

	/*
	 * 初始化子表达式
	 *
	 * 我们预期解析器已检查过没有任何聚合在其参数中包含其他聚合调用（且为
	 * 保险起见，我们在初始化计划节点时再次验证）。这在 SQL 语义下毫无
	 * 意义，且规范明令禁止。正因如此，我们无需担心以何种顺序求值各聚合。
	 *
	 * 注意：execExpr.c 会替我们查找 Aggref 并将其添加到 aggstate->aggs。
	 * qual 中的 Aggref 在此处找到；目标列表中的 Aggref 在上方
	 * ExecAssignProjectionInfo 期间找到。
	 */
	aggstate->ss.ps.qual =
		ExecInitQual(node->plan.qual, (PlanState *) aggstate);

	/*
	 * 现在我们应该已找出目标列表和 quals 中的所有 Aggref。
	 */
	numaggrefs = list_length(aggstate->aggs);
	max_aggno = -1;
	max_transno = -1;
	foreach(l, aggstate->aggs)
	{
		Aggref	   *aggref = (Aggref *) lfirst(l);

		max_aggno = Max(max_aggno, aggref->aggno);
		max_transno = Max(max_transno, aggref->aggtransno);
	}
	aggstate->numaggs = numaggs = max_aggno + 1;
	aggstate->numtrans = numtrans = max_transno + 1;

	/*
	 * 为每个阶段准备分组集数据以及比较函数的 fmgr 查找数据。顺带累积
	 * all_grouped_cols。
	 */
	aggstate->phases = palloc0_array(AggStatePerPhaseData, numPhases);

	aggstate->num_hashes = numHashes;
	if (numHashes)
	{
		aggstate->perhash = palloc0_array(AggStatePerHashData, numHashes);
		aggstate->phases[0].numsets = 0;
		aggstate->phases[0].gset_lengths = palloc_array(int, numHashes);
		aggstate->phases[0].grouped_cols = palloc_array(Bitmapset *, numHashes);
	}

	phase = 0;
	for (phaseidx = 0; phaseidx <= list_length(node->chain); ++phaseidx)
	{
		Agg		   *aggnode;
		Sort	   *sortnode;

		if (phaseidx > 0)
		{
			aggnode = list_nth_node(Agg, node->chain, phaseidx - 1);
			sortnode = castNode(Sort, outerPlan(aggnode));
		}
		else
		{
			aggnode = node;
			sortnode = NULL;
		}

		Assert(phase <= 1 || sortnode);

		if (aggnode->aggstrategy == AGG_HASHED
			|| aggnode->aggstrategy == AGG_MIXED)
		{
			AggStatePerPhase phasedata = &aggstate->phases[0];
			AggStatePerHash perhash;
			Bitmapset  *cols = NULL;

			Assert(phase == 0);
			i = phasedata->numsets++;
			perhash = &aggstate->perhash[i];

			/* 在哈希情况下，第 0 阶段总是指向 "真实" 的 Agg 节点 */
			phasedata->aggnode = node;
			phasedata->aggstrategy = node->aggstrategy;

			/* 但表示此哈希的实际 Agg 节点保存在这里 */
			perhash->aggnode = aggnode;

			phasedata->gset_lengths[i] = perhash->numCols = aggnode->numCols;

			for (j = 0; j < aggnode->numCols; ++j)
				cols = bms_add_member(cols, aggnode->grpColIdx[j]);

			phasedata->grouped_cols[i] = cols;

			all_grouped_cols = bms_add_members(all_grouped_cols, cols);
			continue;
		}
		else
		{
			AggStatePerPhase phasedata = &aggstate->phases[++phase];
			int			num_sets;

			phasedata->numsets = num_sets = list_length(aggnode->groupingSets);

			if (num_sets)
			{
				phasedata->gset_lengths = palloc(num_sets * sizeof(int));
				phasedata->grouped_cols = palloc(num_sets * sizeof(Bitmapset *));

				i = 0;
				foreach(l, aggnode->groupingSets)
				{
					int			current_length = list_length(lfirst(l));
					Bitmapset  *cols = NULL;

					/* 规划器强制保证此处正确 */
					for (j = 0; j < current_length; ++j)
						cols = bms_add_member(cols, aggnode->grpColIdx[j]);

					phasedata->grouped_cols[i] = cols;
					phasedata->gset_lengths[i] = current_length;

					++i;
				}

				all_grouped_cols = bms_add_members(all_grouped_cols,
												   phasedata->grouped_cols[0]);
			}
			else
			{
				Assert(phaseidx == 0);

				phasedata->gset_lengths = NULL;
				phasedata->grouped_cols = NULL;
			}

			/*
			 * 如果正在分组，则为内层循环预先计算 fmgr 查找数据。
			 */
			if (aggnode->aggstrategy == AGG_SORTED)
			{
				/*
				 * 为每组需要比较的列子集构建独立的函数。
				 */
				phasedata->eqfunctions = palloc0_array(ExprState *, aggnode->numCols);

				/* 遍历每个分组集 */
				for (int k = 0; k < phasedata->numsets; k++)
				{
					int			length = phasedata->gset_lengths[k];

					/* 空分组集无需处理 */
					if (length == 0)
						continue;

					/* 如果已有此长度的函数，直接复用即可 */
					if (phasedata->eqfunctions[length - 1] != NULL)
						continue;

					phasedata->eqfunctions[length - 1] =
						execTuplesMatchPrepare(scanDesc,
											   length,
											   aggnode->grpColIdx,
											   aggnode->grpOperators,
											   aggnode->grpCollations,
											   (PlanState *) aggstate);
				}

				/* 以及所有分组列（除非已计算） */
				if (aggnode->numCols > 0 &&
					phasedata->eqfunctions[aggnode->numCols - 1] == NULL)
				{
					phasedata->eqfunctions[aggnode->numCols - 1] =
						execTuplesMatchPrepare(scanDesc,
											   aggnode->numCols,
											   aggnode->grpColIdx,
											   aggnode->grpOperators,
											   aggnode->grpCollations,
											   (PlanState *) aggstate);
				}
			}

			phasedata->aggnode = aggnode;
			phasedata->aggstrategy = aggnode->aggstrategy;
			phasedata->sortnode = sortnode;
		}
	}

	/*
	 * 将 all_grouped_cols 转换为降序列表。
	 */
	i = -1;
	while ((i = bms_next_member(all_grouped_cols, i)) >= 0)
		aggstate->all_grouped_cols = lcons_int(i, aggstate->all_grouped_cols);

	/*
	 * 在输出表达式上下文中设置聚合结果存储，并分配我私有的每聚合工作
	 * 存储空间
	 */
	econtext = aggstate->ss.ps.ps_ExprContext;
	econtext->ecxt_aggvalues = palloc0_array(Datum, numaggs);
	econtext->ecxt_aggnulls = palloc0_array(bool, numaggs);

	peraggs = palloc0_array(AggStatePerAggData, numaggs);
	pertransstates = palloc0_array(AggStatePerTransData, numtrans);

	aggstate->peragg = peraggs;
	aggstate->pertrans = pertransstates;


	aggstate->all_pergroups = palloc0_array(AggStatePerGroup, numGroupingSets + numHashes);
	pergroups = aggstate->all_pergroups;

	if (node->aggstrategy != AGG_HASHED)
	{
		for (i = 0; i < numGroupingSets; i++)
		{
			pergroups[i] = palloc0_array(AggStatePerGroupData, numaggs);
		}

		aggstate->pergroups = pergroups;
		pergroups += numGroupingSets;
	}

	/*
	 * 哈希只能出现在初始阶段。
	 */
	if (use_hashing)
	{
		Plan	   *outerplan = outerPlan(node);
		double		totalGroups = 0;

		aggstate->hash_spill_rslot = ExecInitExtraTupleSlot(estate, scanDesc,
															&TTSOpsMinimalTuple);
		aggstate->hash_spill_wslot = ExecInitExtraTupleSlot(estate, scanDesc,
															&TTSOpsVirtual);

		/* 这是指针数组，而非结构体数组 */
		aggstate->hash_pergroup = pergroups;

		aggstate->hashentrysize = hash_agg_entry_size(aggstate->numtrans,
													  outerplan->plan_width,
													  node->transitionSpace);

		/*
		 * 在设置限制和估算分区数时，将所有分组集一并考虑。存在多个分组集时
		 * 这可能不太准确，但应当仍较合理。
		 */
		for (int k = 0; k < aggstate->num_hashes; k++)
			totalGroups += aggstate->perhash[k].aggnode->numGroups;

		hash_agg_set_limits(aggstate->hashentrysize, totalGroups, 0,
							&aggstate->hash_mem_limit,
							&aggstate->hash_ngroups_limit,
							&aggstate->hash_planned_partitions);
		find_hash_columns(aggstate);

		/* 如果只是执行 EXPLAIN，则跳过大规模内存分配 */
		if (!(eflags & EXEC_FLAG_EXPLAIN_ONLY))
			build_hash_tables(aggstate);

		aggstate->table_filled = false;

		/* 初始化为 1，表示尚未落盘 */
		aggstate->hash_batches_used = 1;
	}

	/*
	 * 将当前与阶段相关的值初始化为初始阶段。对于所有使用排序的策略，
	 * 初始阶段为 1（第一趟排序；如果同时执行哈希，则第 0 阶段最后处理）；
	 * 但如果只执行哈希，那么就只有第 0 阶段。
	 */
	if (node->aggstrategy == AGG_HASHED)
	{
		aggstate->current_phase = 0;
		initialize_phase(aggstate, 0);
		select_current_set(aggstate, 0, true);
	}
	else
	{
		aggstate->current_phase = 1;
		initialize_phase(aggstate, 1);
		select_current_set(aggstate, 0, false);
	}

	/*
	 * 查找聚合函数信息，并初始化每聚合和每状态转移数据中不变的字段。
	 */
	foreach(l, aggstate->aggs)
	{
		Aggref	   *aggref = lfirst(l);
		AggStatePerAgg peragg;
		AggStatePerTrans pertrans;
		Oid			aggTransFnInputTypes[FUNC_MAX_ARGS];
		int			numAggTransFnArgs;
		int			numDirectArgs;
		HeapTuple	aggTuple;
		Form_pg_aggregate aggform;
		AclResult	aclresult;
		Oid			finalfn_oid;
		Oid			serialfn_oid,
					deserialfn_oid;
		Oid			aggOwner;
		Expr	   *finalfnexpr;
		Oid			aggtranstype;

		/* 规划器应当已将聚合分配到正确的层级 */
		Assert(aggref->agglevelsup == 0);
		/* ... 且拆分模式应当匹配 */
		Assert(aggref->aggsplit == aggstate->aggsplit);

		peragg = &peraggs[aggref->aggno];

		/* 检查是否已为该聚合初始化状态。 */
		if (peragg->aggref != NULL)
			continue;

		peragg->aggref = aggref;
		peragg->transno = aggref->aggtransno;

		/* 获取 pg_aggregate 行 */
		aggTuple = SearchSysCache1(AGGFNOID,
								   ObjectIdGetDatum(aggref->aggfnoid));
		if (!HeapTupleIsValid(aggTuple))
			elog(ERROR, "cache lookup failed for aggregate %u",
				 aggref->aggfnoid);
		aggform = (Form_pg_aggregate) GETSTRUCT(aggTuple);

		/* 检查调用聚合函数的权限 */
		aclresult = object_aclcheck(ProcedureRelationId, aggref->aggfnoid, GetUserId(),
									ACL_EXECUTE);
		if (aclresult != ACLCHECK_OK)
			aclcheck_error(aclresult, OBJECT_AGGREGATE,
						   get_func_name(aggref->aggfnoid));
		InvokeFunctionExecuteHook(aggref->aggfnoid);

		/* 规划器已在 Aggref 本身中记录状态转移类型 */
		aggtranstype = aggref->aggtranstype;
		Assert(OidIsValid(aggtranstype));

		/* 只有对聚合执行最终化时才需要最终函数 */
		if (DO_AGGSPLIT_SKIPFINAL(aggstate->aggsplit))
			peragg->finalfn_oid = finalfn_oid = InvalidOid;
		else
			peragg->finalfn_oid = finalfn_oid = aggform->aggfinalfn;

		serialfn_oid = InvalidOid;
		deserialfn_oid = InvalidOid;

		/*
		 * 检查是否需要序列化/反序列化。我们仅对状态转移类型为 INTERNAL 的
		 * 聚合执行此操作。
		 */
		if (aggtranstype == INTERNALOID)
		{
			/*
			 * 规划器只应在每个具有 INTERNAL 状态的聚合都有序列化函数时才生成
			 * 序列化聚合节点。在此进行验证。
			 */
			if (DO_AGGSPLIT_SERIALIZE(aggstate->aggsplit))
			{
				/* 序列化仅在不运行 finalfn 时有效 */
				Assert(DO_AGGSPLIT_SKIPFINAL(aggstate->aggsplit));

				if (!OidIsValid(aggform->aggserialfn))
					elog(ERROR, "serialfunc not provided for serialization aggregation");
				serialfn_oid = aggform->aggserialfn;
			}

			/* 反序列化函数同理 */
			if (DO_AGGSPLIT_DESERIALIZE(aggstate->aggsplit))
			{
				/* 反序列化仅在合并状态时有效 */
				Assert(DO_AGGSPLIT_COMBINE(aggstate->aggsplit));

				if (!OidIsValid(aggform->aggdeserialfn))
					elog(ERROR, "deserialfunc not provided for deserialization aggregation");
				deserialfn_oid = aggform->aggdeserialfn;
			}
		}

		/* 检查聚合所有者是否有权调用各组件函数 */
		{
			HeapTuple	procTuple;

			procTuple = SearchSysCache1(PROCOID,
										ObjectIdGetDatum(aggref->aggfnoid));
			if (!HeapTupleIsValid(procTuple))
				elog(ERROR, "cache lookup failed for function %u",
					 aggref->aggfnoid);
			aggOwner = ((Form_pg_proc) GETSTRUCT(procTuple))->proowner;
			ReleaseSysCache(procTuple);

			if (OidIsValid(finalfn_oid))
			{
				aclresult = object_aclcheck(ProcedureRelationId, finalfn_oid, aggOwner,
											ACL_EXECUTE);
				if (aclresult != ACLCHECK_OK)
					aclcheck_error(aclresult, OBJECT_FUNCTION,
								   get_func_name(finalfn_oid));
				InvokeFunctionExecuteHook(finalfn_oid);
			}
			if (OidIsValid(serialfn_oid))
			{
				aclresult = object_aclcheck(ProcedureRelationId, serialfn_oid, aggOwner,
											ACL_EXECUTE);
				if (aclresult != ACLCHECK_OK)
					aclcheck_error(aclresult, OBJECT_FUNCTION,
								   get_func_name(serialfn_oid));
				InvokeFunctionExecuteHook(serialfn_oid);
			}
			if (OidIsValid(deserialfn_oid))
			{
				aclresult = object_aclcheck(ProcedureRelationId, deserialfn_oid, aggOwner,
											ACL_EXECUTE);
				if (aclresult != ACLCHECK_OK)
					aclcheck_error(aclresult, OBJECT_FUNCTION,
								   get_func_name(deserialfn_oid));
				InvokeFunctionExecuteHook(deserialfn_oid);
			}
		}

		/*
		 * 获取聚合（名义）输入的实际数据类型。当聚合接受 ANY 或多态类型时，
		 * 这些类型可能与聚合声明的输入类型不同。
		 */
		numAggTransFnArgs = get_aggregate_argtypes(aggref,
												   aggTransFnInputTypes);

		/* 统计 "直接" 参数个数（如有） */
		numDirectArgs = list_length(aggref->aggdirectargs);

		/* 确定要传递给 finalfn 的参数个数 */
		if (aggform->aggfinalextra)
			peragg->numFinalArgs = numAggTransFnArgs + 1;
		else
			peragg->numFinalArgs = numDirectArgs + 1;

		/* 初始化所有直接参数表达式 */
		peragg->aggdirectargs = ExecInitExprList(aggref->aggdirectargs,
												 (PlanState *) aggstate);

		/*
		 * 如果 finalfn 存在且需要，则使用实际参数和结果类型构建其表达式树。
		 */
		if (OidIsValid(finalfn_oid))
		{
			build_aggregate_finalfn_expr(aggTransFnInputTypes,
										 peragg->numFinalArgs,
										 aggtranstype,
										 aggref->aggtype,
										 aggref->inputcollid,
										 finalfn_oid,
										 &finalfnexpr);
			fmgr_info(finalfn_oid, &peragg->finalfn);
			fmgr_info_set_expr((Node *) finalfnexpr, &peragg->finalfn);
		}

		/* 获取输出值数据类型的信息 */
		get_typlenbyval(aggref->aggtype,
						&peragg->resulttypeLen,
						&peragg->resulttypeByVal);

		/*
		 * 如果尚未构建，则构建用于调用状态转移函数的工作状态。
		 */
		pertrans = &pertransstates[aggref->aggtransno];
		if (pertrans->aggref == NULL)
		{
			Datum		textInitVal;
			Datum		initValue;
			bool		initValueIsNull;
			Oid			transfn_oid;

			/*
			 * 如果此聚合正在执行状态合并，则使用合并函数而非状态转移函数。
			 */
			if (DO_AGGSPLIT_COMBINE(aggstate->aggsplit))
			{
				transfn_oid = aggform->aggcombinefn;

				/* 如果未设置，说明规划器出错 */
				if (!OidIsValid(transfn_oid))
					elog(ERROR, "combinefn not set for aggregate function");
			}
			else
				transfn_oid = aggform->aggtransfn;

			aclresult = object_aclcheck(ProcedureRelationId, transfn_oid, aggOwner, ACL_EXECUTE);
			if (aclresult != ACLCHECK_OK)
				aclcheck_error(aclresult, OBJECT_FUNCTION,
							   get_func_name(transfn_oid));
			InvokeFunctionExecuteHook(transfn_oid);

			/*
			 * initval 可能为空值，因此不要尝试把它作为结构体字段访问。必须使用
			 * SysCacheGetAttr 稳妥地获取。
			 */
			textInitVal = SysCacheGetAttr(AGGFNOID, aggTuple,
										  Anum_pg_aggregate_agginitval,
										  &initValueIsNull);
			if (initValueIsNull)
				initValue = (Datum) 0;
			else
				initValue = GetAggInitVal(textInitVal, aggtranstype);

			if (DO_AGGSPLIT_COMBINE(aggstate->aggsplit))
			{
				Oid			combineFnInputTypes[] = {aggtranstype,
				aggtranstype};

				/*
				 * 合并时只有一个输入，即待合并的状态转移值。当前状态转移值不计入
				 * 此处。
				 */
				pertrans->numTransInputs = 1;

				/* aggcombinefn 始终有两个类型为 aggtranstype 的参数 */
				build_pertrans_for_aggref(pertrans, aggstate, estate,
										  aggref, transfn_oid, aggtranstype,
										  serialfn_oid, deserialfn_oid,
										  initValue, initValueIsNull,
										  combineFnInputTypes, 2);

				/*
				 * 确保用于合并 INTERNAL 状态的合并函数不是 strict 的。这应当已在
				 * CREATE AGGREGATE 期间检查过，但此后 strict 属性可能已更改。
				 */
				if (pertrans->transfn.fn_strict && aggtranstype == INTERNALOID)
					ereport(ERROR,
							(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
							 errmsg("combine function with transition type %s must not be declared STRICT",
									format_type_be(aggtranstype))));
			}
			else
			{
				/* 确定要传递给 transfn 的参数个数 */
				if (AGGKIND_IS_ORDERED_SET(aggref->aggkind))
					pertrans->numTransInputs = list_length(aggref->args);
				else
					pertrans->numTransInputs = numAggTransFnArgs;

				build_pertrans_for_aggref(pertrans, aggstate, estate,
										  aggref, transfn_oid, aggtranstype,
										  serialfn_oid, deserialfn_oid,
										  initValue, initValueIsNull,
										  aggTransFnInputTypes,
										  numAggTransFnArgs);

				/*
				 * 如果 transfn 是 strict 且 initval 为 NULL，则需确保输入类型与
				 * transtype 相同（或至少二进制兼容），以便安全地将第一个聚合输入值
				 * 用作初始 transValue。这应当已在定义聚合时检查过，但必须再次检查，
				 * 以防 transfn 的 strictness 属性已被更改。
				 */
				if (pertrans->transfn.fn_strict && pertrans->initValueIsNull)
				{
					if (numAggTransFnArgs <= numDirectArgs ||
						!IsBinaryCoercible(aggTransFnInputTypes[numDirectArgs],
										   aggtranstype))
						ereport(ERROR,
								(errcode(ERRCODE_INVALID_FUNCTION_DEFINITION),
								 errmsg("aggregate %u needs to have compatible input type and transition type",
										aggref->aggfnoid)));
				}
			}
		}
		else
			pertrans->aggshared = true;
		ReleaseSysCache(aggTuple);
	}

	/*
	 * 最后，检查我们在处理聚合参数表达式（不仅包括上面紧邻处理的常规
	 * 参数和 FILTER 表达式，还包括更早处理的任何直接参数）期间，是否
	 * 有更多聚合被添加到该节点上。如果是，说明存在嵌套聚合函数，这在
	 * 语义上毫无意义，因此报错。（解析器应当已捕获此问题，所以我们无需
	 * 费力给出详尽的错误消息；但无论如何这里还是做好防御。）
	 */
	if (numaggrefs != list_length(aggstate->aggs))
		ereport(ERROR,
				(errcode(ERRCODE_GROUPING_ERROR),
				 errmsg("aggregate function calls cannot be nested")));

	/*
	 * 构建一次性完成全部状态转移工作的表达式。我们为每个阶段分别构建，
	 * 因为不同阶段调用状态转移函数的次数可能不同。注意这同时适用于状态
	 * 转移函数与合并函数（尽管后者只会有一个阶段）。
	 */
	for (phaseidx = 0; phaseidx < aggstate->numphases; phaseidx++)
	{
		AggStatePerPhase phase = &aggstate->phases[phaseidx];
		bool		dohash = false;
		bool		dosort = false;

		/* 第 0 阶段不一定存在 */
		if (!phase->aggnode)
			continue;

		if (aggstate->aggstrategy == AGG_MIXED && phaseidx == 1)
		{
			/*
			 * 在混合聚合中，有且仅有第 1 阶段同时执行排序和聚合。
			 */
			dohash = true;
			dosort = true;
		}
		else if (aggstate->aggstrategy == AGG_MIXED && phaseidx == 0)
		{
			/*
			 * 无需为 AGG_MIXED 的第 0 阶段计算状态转移函数——哈希表的内容已在
			 * 第 1 阶段计算完毕。
			 */
			continue;
		}
		else if (phase->aggstrategy == AGG_PLAIN ||
				 phase->aggstrategy == AGG_SORTED)
		{
			dohash = false;
			dosort = true;
		}
		else if (phase->aggstrategy == AGG_HASHED)
		{
			dohash = true;
			dosort = false;
		}
		else
			Assert(false);

		phase->evaltrans = ExecBuildAggTrans(aggstate, phase, dosort, dohash,
											 false);

		/* 缓存不含 NULL 检查的外层槽编译表达式 */
		phase->evaltrans_cache[0][0] = phase->evaltrans;
	}

	return aggstate;
}

/*
 * 构建计算聚合状态值所需的状态。
 *
 * 本函数初始化 pertrans 中的所有字段。aggref 是要为其初始化状态的
 * 聚合。transfn_oid、aggtranstype 及其他参数虽然可以从 aggref 计算
 * 得到，但调用方已经算过了，因此不妨直接传入。
 *
 * transfn_oid 可以是 aggtransfn 或 aggcombinefn 的 Oid。
 */
static void
build_pertrans_for_aggref(AggStatePerTrans pertrans,
						  AggState *aggstate, EState *estate,
						  Aggref *aggref,
						  Oid transfn_oid, Oid aggtranstype,
						  Oid aggserialfn, Oid aggdeserialfn,
						  Datum initValue, bool initValueIsNull,
						  Oid *inputTypes, int numArguments)
{
	int			numGroupingSets = Max(aggstate->maxsets, 1);
	Expr	   *transfnexpr;
	int			numTransArgs;
	Expr	   *serialfnexpr = NULL;
	Expr	   *deserialfnexpr = NULL;
	ListCell   *lc;
	int			numInputs;
	int			numDirectArgs;
	List	   *sortlist;
	int			numSortCols;
	int			numDistinctCols;
	int			i;

	/* 开始填入 pertrans 数据 */
	pertrans->aggref = aggref;
	pertrans->aggshared = false;
	pertrans->aggCollation = aggref->inputcollid;
	pertrans->transfn_oid = transfn_oid;
	pertrans->serialfn_oid = aggserialfn;
	pertrans->deserialfn_oid = aggdeserialfn;
	pertrans->initValue = initValue;
	pertrans->initValueIsNull = initValueIsNull;

	/* 统计 "直接" 参数个数（如有） */
	numDirectArgs = list_length(aggref->aggdirectargs);

	/* 统计聚合输入列数 */
	pertrans->numInputs = numInputs = list_length(aggref->args);

	pertrans->aggtranstype = aggtranstype;

	/* 计入当前状态转移状态 */
	numTransArgs = pertrans->numTransInputs + 1;

	/*
	 * 建立调用 transfn 所需的基础设施。注意此处不需要 invtransfn。
	 */
	build_aggregate_transfn_expr(inputTypes,
								 numArguments,
								 numDirectArgs,
								 aggref->aggvariadic,
								 aggtranstype,
								 aggref->inputcollid,
								 transfn_oid,
								 InvalidOid,
								 &transfnexpr,
								 NULL);

	fmgr_info(transfn_oid, &pertrans->transfn);
	fmgr_info_set_expr((Node *) transfnexpr, &pertrans->transfn);

	pertrans->transfn_fcinfo =
		(FunctionCallInfo) palloc(SizeForFunctionCallInfo(numTransArgs));
	InitFunctionCallInfoData(*pertrans->transfn_fcinfo,
							 &pertrans->transfn,
							 numTransArgs,
							 pertrans->aggCollation,
							 (Node *) aggstate, NULL);

	/* 获取状态值数据类型的信息 */
	get_typlenbyval(aggtranstype,
					&pertrans->transtypeLen,
					&pertrans->transtypeByVal);

	if (OidIsValid(aggserialfn))
	{
		build_aggregate_serialfn_expr(aggserialfn,
									  &serialfnexpr);
		fmgr_info(aggserialfn, &pertrans->serialfn);
		fmgr_info_set_expr((Node *) serialfnexpr, &pertrans->serialfn);

		pertrans->serialfn_fcinfo =
			(FunctionCallInfo) palloc(SizeForFunctionCallInfo(1));
		InitFunctionCallInfoData(*pertrans->serialfn_fcinfo,
								 &pertrans->serialfn,
								 1,
								 InvalidOid,
								 (Node *) aggstate, NULL);
	}

	if (OidIsValid(aggdeserialfn))
	{
		build_aggregate_deserialfn_expr(aggdeserialfn,
										&deserialfnexpr);
		fmgr_info(aggdeserialfn, &pertrans->deserialfn);
		fmgr_info_set_expr((Node *) deserialfnexpr, &pertrans->deserialfn);

		pertrans->deserialfn_fcinfo =
			(FunctionCallInfo) palloc(SizeForFunctionCallInfo(2));
		InitFunctionCallInfoData(*pertrans->deserialfn_fcinfo,
								 &pertrans->deserialfn,
								 2,
								 InvalidOid,
								 (Node *) aggstate, NULL);
	}

	/*
	 * 如果对普通聚合执行 DISTINCT 或 ORDER BY，那么我们有一个
	 * SortGroupClause 节点列表；从中取出数据并存入数组。不过，对于有序
	 * 集聚合（ordered-set agg），我们忽略 ORDER BY，由该聚合的 transfn
	 * 和 finalfn 负责处理。
	 *
	 * 当规划器设置了 aggpresorted 标志时，聚合的输入已正确排序。对于
	 * ORDER BY 聚合，我们可以直接把它们当作普通聚合处理。对于预排序的
	 * DISTINCT 聚合，则必须增加一个额外步骤来移除连续重复输入。
	 *
	 * 注意，按构造方式，如果存在 DISTINCT 子句，则 ORDER BY 子句是它的
	 * 前缀（参见 transformDistinctClause）。
	 */
	if (AGGKIND_IS_ORDERED_SET(aggref->aggkind))
	{
		sortlist = NIL;
		numSortCols = numDistinctCols = 0;
		pertrans->aggsortrequired = false;
	}
	else if (aggref->aggpresorted && aggref->aggdistinct == NIL)
	{
		sortlist = NIL;
		numSortCols = numDistinctCols = 0;
		pertrans->aggsortrequired = false;
	}
	else if (aggref->aggdistinct)
	{
		sortlist = aggref->aggdistinct;
		numSortCols = numDistinctCols = list_length(sortlist);
		Assert(numSortCols >= list_length(aggref->aggorder));
		pertrans->aggsortrequired = !aggref->aggpresorted;
	}
	else
	{
		sortlist = aggref->aggorder;
		numSortCols = list_length(sortlist);
		numDistinctCols = 0;
		pertrans->aggsortrequired = (numSortCols > 0);
	}

	pertrans->numSortCols = numSortCols;
	pertrans->numDistinctCols = numDistinctCols;

	/*
	 * 如果需要排序或过滤，则创建一个与聚合的聚合输入（包含排序表达式）
	 * 相对应的元组描述符和槽。
	 */
	if (numSortCols > 0 || aggref->aggfilter)
	{
		pertrans->sortdesc = ExecTypeFromTL(aggref->args);
		pertrans->sortslot =
			ExecInitExtraTupleSlot(estate, pertrans->sortdesc,
								   &TTSOpsMinimalTuple);
	}

	if (numSortCols > 0)
	{
		/*
		 * 我们（尚）未在哈希聚合（HASHED）情况下实现 DISTINCT 或 ORDER BY
		 * 聚合
		 */
		Assert(aggstate->aggstrategy != AGG_HASHED && aggstate->aggstrategy != AGG_MIXED);

		/* 部分聚合不支持 ORDER BY 聚合 */
		Assert(!DO_AGGSPLIT_COMBINE(aggstate->aggsplit));

		/* 如果只有一个输入，我们需要它的 len/byval 信息。 */
		if (numInputs == 1)
		{
			get_typlenbyval(inputTypes[numDirectArgs],
							&pertrans->inputtypeLen,
							&pertrans->inputtypeByVal);
		}
		else if (numDistinctCols > 0)
		{
			/* 我们需要一个额外的槽来保存先前的值 */
			pertrans->uniqslot =
				ExecInitExtraTupleSlot(estate, pertrans->sortdesc,
									   &TTSOpsMinimalTuple);
		}

		/* 提取排序信息以供后用 */
		pertrans->sortColIdx =
			(AttrNumber *) palloc(numSortCols * sizeof(AttrNumber));
		pertrans->sortOperators =
			(Oid *) palloc(numSortCols * sizeof(Oid));
		pertrans->sortCollations =
			(Oid *) palloc(numSortCols * sizeof(Oid));
		pertrans->sortNullsFirst =
			(bool *) palloc(numSortCols * sizeof(bool));

		i = 0;
		foreach(lc, sortlist)
		{
			SortGroupClause *sortcl = (SortGroupClause *) lfirst(lc);
			TargetEntry *tle = get_sortgroupclause_tle(sortcl, aggref->args);

			/* 解析器应当已确保此条件 */
			Assert(OidIsValid(sortcl->sortop));

			pertrans->sortColIdx[i] = tle->resno;
			pertrans->sortOperators[i] = sortcl->sortop;
			pertrans->sortCollations[i] = exprCollation((Node *) tle->expr);
			pertrans->sortNullsFirst[i] = sortcl->nulls_first;
			i++;
		}
		Assert(i == numSortCols);
	}

	if (aggref->aggdistinct)
	{
		Oid		   *ops;

		Assert(numArguments > 0);
		Assert(list_length(aggref->aggdistinct) == numDistinctCols);

		ops = palloc(numDistinctCols * sizeof(Oid));

		i = 0;
		foreach(lc, aggref->aggdistinct)
			ops[i++] = ((SortGroupClause *) lfirst(lc))->eqop;

		/* 查找/构建必要的比较器 */
		if (numDistinctCols == 1)
			fmgr_info(get_opcode(ops[0]), &pertrans->equalfnOne);
		else
			pertrans->equalfnMulti =
				execTuplesMatchPrepare(pertrans->sortdesc,
									   numDistinctCols,
									   pertrans->sortColIdx,
									   ops,
									   pertrans->sortCollations,
									   &aggstate->ss.ps);
		pfree(ops);
	}

	pertrans->sortstates = palloc0_array(Tuplesortstate *, numGroupingSets);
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

void
ExecEndAgg(AggState *node)
{
	PlanState  *outerPlan;
	int			transno;
	int			numGroupingSets = Max(node->maxsets, 1);
	int			setno;

	/*
	 * 并行工作进程结束时，将其收集的统计信息复制回共享内存，以便主进程
	 * 读取并在 EXPLAIN ANALYZE 中报告。
	 */
	if (node->shared_info && IsParallelWorker())
	{
		AggregateInstrumentation *si;

		Assert(ParallelWorkerNumber < node->shared_info->num_workers);
		si = &node->shared_info->sinstrument[ParallelWorkerNumber];
		si->hash_batches_used = node->hash_batches_used;
		si->hash_disk_used = node->hash_disk_used;
		si->hash_mem_peak = node->hash_mem_peak;
	}

	/* 确保已关闭所有打开的 tuplesort */

	if (node->sort_in)
		tuplesort_end(node->sort_in);
	if (node->sort_out)
		tuplesort_end(node->sort_out);

	hashagg_reset_spill_state(node);

	/* 同时释放哈希表 */
	if (node->hash_metacxt != NULL)
	{
		MemoryContextDelete(node->hash_metacxt);
		node->hash_metacxt = NULL;
	}
	if (node->hash_tuplescxt != NULL)
	{
		MemoryContextDelete(node->hash_tuplescxt);
		node->hash_tuplescxt = NULL;
	}

	for (transno = 0; transno < node->numtrans; transno++)
	{
		AggStatePerTrans pertrans = &node->pertrans[transno];

		for (setno = 0; setno < numGroupingSets; setno++)
		{
			if (pertrans->sortstates[setno])
				tuplesort_end(pertrans->sortstates[setno]);
		}
	}

	/* 并确保已调用所有聚合关闭回调 */
	for (setno = 0; setno < numGroupingSets; setno++)
		ReScanExprContext(node->aggcontexts[setno]);
	if (node->hashcontext)
		ReScanExprContext(node->hashcontext);

	outerPlan = outerPlanState(node);
	ExecEndNode(outerPlan);
}

void
ExecReScanAgg(AggState *node)
{
	ExprContext *econtext = node->ss.ps.ps_ExprContext;
	PlanState  *outerPlan = outerPlanState(node);
	Agg		   *aggnode = (Agg *) node->ss.ps.plan;
	int			transno;
	int			numGroupingSets = Max(node->maxsets, 1);
	int			setno;

	node->agg_done = false;

	if (node->aggstrategy == AGG_HASHED)
	{
		/*
		 * 在哈希情况下，如果尚未构建哈希表，直接返回即可；尚无操作完成，故
		 * 无需撤销。如果子节点的 chgParam 非 NULL，则 ExecProcNode 会重新
		 * 扫描它，否则完全没有理由重新扫描。
		 */
		if (!node->table_filled)
			return;

		/*
		 * 如果我们确实已有哈希表，且从未落盘，同时子计划没有任何参数变更，
		 * 且我们自身的参数变更均不影响聚合函数的输入表达式，那么只需重新
		 * 扫描现有哈希表，无需重新构建。
		 */
		if (outerPlan->chgParam == NULL && !node->hash_ever_spilled &&
			!bms_overlap(node->ss.ps.chgParam, aggnode->aggParams))
		{
			ResetTupleHashIterator(node->perhash[0].hashtable,
								   &node->perhash[0].hashiter);
			select_current_set(node, 0, true);
			return;
		}
	}

	/* 确保已关闭所有打开的 tuplesort */
	for (transno = 0; transno < node->numtrans; transno++)
	{
		for (setno = 0; setno < numGroupingSets; setno++)
		{
			AggStatePerTrans pertrans = &node->pertrans[transno];

			if (pertrans->sortstates[setno])
			{
				tuplesort_end(pertrans->sortstates[setno]);
				pertrans->sortstates[setno] = NULL;
			}
		}
	}

	/*
	 * 这里无需对输出元组上下文执行 ReScanExprContext，ExecReScan 已经
	 * 执行过了。但我们确实需要重置各分组集的上下文，因为其中可能存放着
	 * transvalues。（使用 rescan 而非仅 reset，是因为 transfn 可能已注册
	 * 需要立即运行的回调。）AGG_HASHED 情况见下文。
	 */

	for (setno = 0; setno < numGroupingSets; setno++)
	{
		ReScanExprContext(node->aggcontexts[setno]);
	}

	/* 如果我们制作了分组首个元组的副本，则释放它 */
	if (node->grp_firstTuple != NULL)
	{
		heap_freetuple(node->grp_firstTuple);
		node->grp_firstTuple = NULL;
	}
	ExecClearTuple(node->ss.ss_ScanTupleSlot);

	/* 丢弃当前聚合值 */
	MemSet(econtext->ecxt_aggvalues, 0, sizeof(Datum) * node->numaggs);
	MemSet(econtext->ecxt_aggnulls, 0, sizeof(bool) * node->numaggs);

	/*
	 * 在 AGG_HASHED/MIXED 下，哈希表分配在 hashcontext 的子上下文中。
	 * 这过去是个问题，但现在重置上下文会自动一并删除其子上下文。
	 */
	if (node->aggstrategy == AGG_HASHED || node->aggstrategy == AGG_MIXED)
	{
		hashagg_reset_spill_state(node);

		node->hash_ever_spilled = false;
		node->hash_spill_mode = false;
		node->hash_ngroups_current = 0;

		ReScanExprContext(node->hashcontext);
		/* 重建空哈希表 */
		build_hash_tables(node);
		node->table_filled = false;
		/* 填充哈希表时会重置迭代器 */

		hashagg_recompile_expressions(node, false, false);
	}

	if (node->aggstrategy != AGG_HASHED)
	{
		/*
		 * 重置每组状态（特别是将 transvalues 标记为 NULL）
		 */
		for (setno = 0; setno < numGroupingSets; setno++)
		{
			MemSet(node->pergroups[setno], 0,
				   sizeof(AggStatePerGroupData) * node->numaggs);
		}

		/* 重置为第 1 阶段 */
		initialize_phase(node, 1);

		node->input_done = false;
		node->projected_set = -1;
	}

	if (outerPlan->chgParam == NULL)
		ExecReScan(outerPlan);
}


/***********************************************************************
 * 暴露给聚合函数的 API
 ***********************************************************************/


/*
 * AggCheckCallContext - 测试 SQL 函数是否正在作为聚合被调用
 *
 * 聚合的状态转移函数和/或最终函数可能希望验证自己是否正在作为聚合
 * 而被调用，而非作为普通 SQL 函数。它们应使用此函数完成检查。若正在
 * 作为聚合被调用，返回值非零；否则返回零。（具体的非零值为
 * AGG_CONTEXT_AGGREGATE 或 AGG_CONTEXT_WINDOW，未来可想见还可能出现
 * 更多值。）
 *
 * 如果 aggcontext 非 NULL，该函数还会在 *aggcontext 中存储聚合状态
 * 转移值所在的内存上下文标识。注意，同一聚合调用点（flinfo）可能会在
 * 不同上下文中的不同状态转移值之间交错调用，因此在 fn_extra 下缓存
 * aggcontext 是不妥当的。不过，将其缓存在 transvalue 本身中（针对
 * INTERNAL 类型的 transvalue）是妥当的。
 */
int
AggCheckCallContext(FunctionCallInfo fcinfo, MemoryContext *aggcontext)
{
	if (fcinfo->context && IsA(fcinfo->context, AggState))
	{
		if (aggcontext)
		{
			AggState   *aggstate = ((AggState *) fcinfo->context);
			ExprContext *cxt = aggstate->curaggcontext;

			*aggcontext = cxt->ecxt_per_tuple_memory;
		}
		return AGG_CONTEXT_AGGREGATE;
	}
	if (fcinfo->context && IsA(fcinfo->context, WindowAggState))
	{
		if (aggcontext)
			*aggcontext = ((WindowAggState *) fcinfo->context)->curaggcontext;
		return AGG_CONTEXT_WINDOW;
	}

	/* 这只是为了防止 "未初始化变量" 警告 */
	if (aggcontext)
		*aggcontext = NULL;
	return 0;
}

/*
 * AggGetAggref - 允许聚合支持函数获取其 Aggref
 *
 * 如果函数正在作为聚合支持函数被调用，则返回该聚合调用的 Aggref
 * 节点；否则返回 NULL。
 *
 * 共享相同输入和状态转移函数的多个聚合可能会合并为单个状态转移计算。
 * 如果状态转移函数调用 AggGetAggref，它将获得其所服务的某一个
 * Aggref。因此它绝不能关注 Aggref 中与最终函数相关的字段，因为这些
 * 字段是不确定的。但如果最终函数调用 AggGetAggref，则会得到精确结果。
 *
 * 注意，如果聚合被用作窗口函数，本函数将返回 NULL。在这种情况下，
 * 我们可以提供类似函数以返回相关的 WindowFunc 节点，但目前尚无需要。
 */
Aggref *
AggGetAggref(FunctionCallInfo fcinfo)
{
	if (fcinfo->context && IsA(fcinfo->context, AggState))
	{
		AggState   *aggstate = (AggState *) fcinfo->context;
		AggStatePerAgg curperagg;
		AggStatePerTrans curpertrans;

		/* 检查 curperagg（在最终函数中有效） */
		curperagg = aggstate->curperagg;

		if (curperagg)
			return curperagg->aggref;

		/* 检查 curpertrans（在状态转移函数中有效） */
		curpertrans = aggstate->curpertrans;

		if (curpertrans)
			return curpertrans->aggref;
	}
	return NULL;
}

/*
 * AggGetTempMemoryContext - 获取聚合的短期内存上下文
 *
 * 这在聚合最终函数中很有用；返回的上下文可供最终函数按需安全重置。
 * 这对状态转移函数没有用处，因为返回的上下文可能（我们不作保证）与
 * 调用状态转移函数时的上下文相同。
 *
 * 同上，目前这对作为窗口函数调用的聚合没有用处。
 */
MemoryContext
AggGetTempMemoryContext(FunctionCallInfo fcinfo)
{
	if (fcinfo->context && IsA(fcinfo->context, AggState))
	{
		AggState   *aggstate = (AggState *) fcinfo->context;

		return aggstate->tmpcontext->ecxt_per_tuple_memory;
	}
	return NULL;
}

/*
 * AggStateIsShared - 查明状态转移状态是否共享
 *
 * 如果函数正在作为聚合支持函数被调用，则在聚合的状态转移状态被多个
 * 聚合共享时返回 true，未共享时返回 false。
 *
 * 若未作为聚合支持函数被调用，则返回 true。这意在提供保守答案，即
 * "不，你最好不要随意修改你的输入"。特别是，当聚合被用作窗口函数时
 * 也会返回 true，在这种场景下修改状态转移状态是个糟糕的主意。未来
 * 我们或许希望细化窗口场景下的行为。
 */
bool
AggStateIsShared(FunctionCallInfo fcinfo)
{
	if (fcinfo->context && IsA(fcinfo->context, AggState))
	{
		AggState   *aggstate = (AggState *) fcinfo->context;
		AggStatePerAgg curperagg;
		AggStatePerTrans curpertrans;

		/* 检查 curperagg（在最终函数中有效） */
		curperagg = aggstate->curperagg;

		if (curperagg)
			return aggstate->pertrans[curperagg->transno].aggshared;

		/* 检查 curpertrans（在状态转移函数中有效） */
		curpertrans = aggstate->curpertrans;

		if (curpertrans)
			return curpertrans->aggshared;
	}
	return true;
}

/*
 * AggRegisterCallback - 为聚合注册清理回调
 *
 * 这有助于聚合注册关闭回调，从而确保非内存资源得到释放。该回调将在
 * 关联的 aggcontext（由 AggCheckCallContext 返回）重置之前触发，
 * 无论重置发生在分组之间还是由重新扫描查询引起。错误路径上不会调用
 * 该回调。典型用例是释放 aggcontext 中维护的 tuplestore 或 tuplesort，
 * 或释放聚合函数所创建槽持有的钉住（pin）。（在不再需要 finalfn 的
 * 结果之前不会调用该回调，因此 finalfn 可以安全地返回将由该回调释放
 * 的数据。）
 *
 * 同上，目前这对作为窗口函数调用的聚合没有用处。
 */
void
AggRegisterCallback(FunctionCallInfo fcinfo,
					ExprContextCallbackFunction func,
					Datum arg)
{
	if (fcinfo->context && IsA(fcinfo->context, AggState))
	{
		AggState   *aggstate = (AggState *) fcinfo->context;
		ExprContext *cxt = aggstate->curaggcontext;

		RegisterExprContextCallback(cxt, func, arg);

		return;
	}
	elog(ERROR, "aggregate function cannot register a callback in this context");
}


/* ----------------------------------------------------------------
 * 						并行查询支持
 * ----------------------------------------------------------------
 */

 /* ----------------------------------------------------------------
  * 		ExecAggEstimate
  *
  * 		估算传播聚合统计信息所需的空间。
  * ----------------------------------------------------------------
  */
void
ExecAggEstimate(AggState *node, ParallelContext *pcxt)
{
	Size		size;

	/* 如果未启用插桩或没有工作进程，则不需要此空间 */
	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = mul_size(pcxt->nworkers, sizeof(AggregateInstrumentation));
	size = add_size(size, offsetof(SharedAggInfo, sinstrument));
	shm_toc_estimate_chunk(&pcxt->estimator, size);
	shm_toc_estimate_keys(&pcxt->estimator, 1);
}

/* ----------------------------------------------------------------
 * 		ExecAggInitializeDSM
 *
 * 		初始化用于聚合统计信息的 DSM 空间。
 * ----------------------------------------------------------------
 */
void
ExecAggInitializeDSM(AggState *node, ParallelContext *pcxt)
{
	Size		size;

	/* 如果未启用插桩或没有工作进程，则不需要此空间 */
	if (!node->ss.ps.instrument || pcxt->nworkers == 0)
		return;

	size = offsetof(SharedAggInfo, sinstrument)
		+ pcxt->nworkers * sizeof(AggregateInstrumentation);
	node->shared_info = shm_toc_allocate(pcxt->toc, size);
	/* 确保所有未填充的槽都包含零 */
	memset(node->shared_info, 0, size);
	node->shared_info->num_workers = pcxt->nworkers;
	shm_toc_insert(pcxt->toc, node->ss.ps.plan->plan_node_id,
				   node->shared_info);
}

/* ----------------------------------------------------------------
 * 		ExecAggInitializeWorker
 *
 * 		将工作进程附加到聚合统计信息的 DSM 空间。
 * ----------------------------------------------------------------
 */
void
ExecAggInitializeWorker(AggState *node, ParallelWorkerContext *pwcxt)
{
	node->shared_info =
		shm_toc_lookup(pwcxt->toc, node->ss.ps.plan->plan_node_id, true);
}

/* ----------------------------------------------------------------
 * 		ExecAggRetrieveInstrumentation
 *
 * 		将聚合统计信息从 DSM 传输到私有内存。
 * ----------------------------------------------------------------
 */
void
ExecAggRetrieveInstrumentation(AggState *node)
{
	Size		size;
	SharedAggInfo *si;

	if (node->shared_info == NULL)
		return;

	size = offsetof(SharedAggInfo, sinstrument)
		+ node->shared_info->num_workers * sizeof(AggregateInstrumentation);
	si = palloc(size);
	memcpy(si, node->shared_info, size);
	node->shared_info = si;
}
