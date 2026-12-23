@@ portable

type offer = private { net : int; break_even : int }
(** Net saving over the forecast and the first profitable whole window. *)

val estimate :
  hits:int ->
  misses:int ->
  windows:int ->
  saving_per_hit:int ->
  extra_per_miss:int ->
  setup:int ->
  offer option
(** Price one candidate before emitting code. Supply observed eligible and
    failed entries in one recording window and a forecast of future windows. Use
    the same work unit for all prices, for example retired instructions.
    [saving_per_hit] already subtracts the guarded specialized path from the
    ordinary path. [extra_per_miss] includes the guard and fallback overhead
    above ordinary evaluation. [setup] covers marginal per-site work. Exclude
    any shared schedule and batch charges priced separately by
    [Batch.emit_selected]. Ties, invalid observations and arithmetic overflow
    decline. *)

val select : limit:int -> fixed:int -> offer option iarray -> int iarray option
(** Select at most [limit] profitable sites to cover [fixed] once per batch.
    Each offer consumes one site. Prefer larger net savings and break ties by
    input order. Return selected indices in input order or decline the batch
    before generation. Never sum beyond the remaining fixed cost. *)

val max_sites : int

type body = { operations : int; offer : offer }
(** One indivisible body. Its offer compares generated code to the same guarded
    plan interpreted on a hit. Include all body-specific generation costs once
    in [setup]. Only independent marginal costs may be added. *)

val select_bodies :
  budget:int -> fixed:int -> body option iarray -> int iarray option
(** Maximize total net saving within an operation budget, paying [fixed] once
    for the selected batch. Decline a tie with the fee. Among equal totals,
    prefer omitting the highest differing input index. Return indices in input
    order. A missing offer or oversized body is skipped. A nonpositive width,
    negative fee, budget outside [1 .. max_operations] or more than [max_sites]
    inputs declines the batch. No code is emitted here. *)

val max_operations : int
