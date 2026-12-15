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

(** Decide whether to retain an interpreted specialization after earlier
    versions have changed the traffic at a dispatch point. *)
module Residual : sig
  type policy = private {
    width : int;
    threshold : int;
    saving_per_hit : int;
    extra_per_miss : int;
    setup : int;
  }

  val price :
    width:int ->
    saving_per_hit:int ->
    extra_per_miss:int ->
    setup:int ->
    policy option
  (** Prepare once for a class of sites. Price one future window with
      [estimate], including observation and setup in the same work unit. The
      threshold is the smallest profitable hit count. Reject invalid prices, an
      unrepresentable counter or product, and an unprofitable full window. *)

  val forecast :
    policy -> starts:int -> reached:int -> credited:int -> offer option
  (** Optional screen before attaching any trial. Supply a full observation of
      comparable work with the same preceding rules and guards, including the
      tail that would have followed a local drop. Count each nonempty start,
      including restarts, once. [credited] counts direct completed savings
      across all [reached] dispatches. Never extrapolate from a censored trial.
      Use a fresh observation if the active set changes.

      Return the marginal offer for one more such run, suitable for [select].
      Withhold the hook on [None]. A positive offer permits local trials only.
      It carries no information about current operands. *)

  type t
  type ticket
  type decision = Observe | Keep | Drop

  val create : policy -> t
  (** One fresh tracker per site and active set of earlier versions. Discard on
      a change of that set, rollback, failure or end of scope. *)

  val enter : t -> ticket
  [@@zero_alloc]
  (** Reserve one opportunity before filtering or recursing. Include negative
      guards and dispatches where a prior observer prevents a trial. Work
      bypassed by an earlier specialization never enters. An incomplete window
      cannot accept. *)

  val decision : ticket -> decision
  [@@zero_alloc]
  (** On [Observe] run the guarded candidate where eligible. On [Keep] continue
      behind all guards. On [Drop] detach the candidate. The first entry after a
      losing window drops it. The first entry after two profitable windows keeps
      it. Both decisions are sticky. *)

  val credit : t -> ticket -> unit
  [@@zero_alloc]
  (** Credit the current ticket of this tracker only on a normally completed
      saving attributable to this candidate alone. A failed guard, fallback or
      resumed conversion earns nothing. Re-entry cancels the enclosing ticket.
      Repeated credits are ignored. *)

  (** Collect a sparse prior during one pass, even where a local trial drops the
      rule. Keep one stream per worker, rule and workload configuration. Store
      no terms. *)
  module Sample : sig
    type t
    type ticket

    val create : stride:int -> seed:int -> t option
    (** Select one dispatch per block of [stride] reached entries. Use a power
        of two up to [max_stride]. One observes every dispatch. Only the low
        bits of [seed] choose the initial offset. *)

    val max_stride : int

    val enter : t -> first:bool -> ticket
    [@@zero_alloc]
    (** Call before filtering every residual dispatch. Set [first] on the first
        dispatch of each inspection or restart. The initial entry always counts
        as a start. Keep the schedule across starts. *)

    val due : ticket -> bool [@@zero_alloc]

    val credit : t -> ticket -> unit
    [@@zero_alloc]
    (** Only credit a due ticket of this stream on a direct completed saving.
        Re-entry and duplicate returns cannot credit it again. *)

    type advice = Try of offer | Withhold | Undecided

    type report = private {
      starts : int;
      reached : int;
      probes : int;
      credited : int;
      low : int;
      high : int;
      advice : advice;
    }

    val review : policy -> t -> report
    (** Review a completed observation for the next comparable run. Discard on
        interruption, rollback or failure. [probes] includes misses and
        [credited] counts observed hits. [low] and [high] are two projections,
        not statistical bounds. Price the unfinished pair as all misses and all
        hits respectively. Require agreement after a full rotation and at least
        32 pairs, except for a census. On overflow, little evidence or
        disagreement, use the ordinary policy without a prior. [Try] only
        permits guarded local trials. *)

    (** Multiple indexed alternatives at one dispatch. A single event reaches a
        prefix of the slots and can credit at most one of them. *)
    module Shared : sig
      type t

      type ticket :
        value & immediate & immediate & immediate & immediate & immediate

      val create : slots:int -> stride:int -> seed:int -> t option
      (** Prepare one worker-local group of [1 .. max_sites] slots. Keep the
          assignment and ordering fixed throughout the recording. *)

      val enter : t -> first:bool -> slot:int -> ticket
      [@@zero_alloc]
      (** Once per dispatch, use the zero-based slot selected by the caller's
          index before running any recursive guard. Set [first] at each new
          phase. A miss counts for every slot. *)

      val skip : t -> first:bool -> unit
      [@@zero_alloc]
      (** Use instead of [enter] when the index rejects every alternative. Omit
          work removed before reaching the group. *)

      val due : ticket -> bool
      [@@zero_alloc]
      (** Probe when either the slot's own residual ordinal or the group ordinal
          is due. Execute at most once and credit each schedule only at its own
          positions. *)

      val finish : ticket -> last:int -> unit
      [@@zero_alloc]
      (** Call on every direct saving, even between probes. [last] is the last
          zero-based slot reached, at least the selected slot. Use the last slot
          of the group for a common population or the winning slot if success
          cuts off all later rules. Duplicate and reentrant returns are ignored.
          Fallback, failure and resumption earn nothing. *)

      val review_group : policy -> t -> report
      (** Price all alternatives as one indexed dispatch. Include the whole
          group's setup per start in the supplied policy. This is an alternative
          to selecting single slots. Never add both offers. *)

      val review : policy -> t -> slot:int -> report
      (** Same policy, lifecycle and projections as [Sample.review]. An
          inspection pays setup for a slot only if it reached it. *)
    end
  end
end
