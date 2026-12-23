@@ portable

(** Collect a sparse prior during one pass, even where a local trial drops the
    rule. Keep one stream per worker, rule and workload configuration. Store no
    terms. *)

type t
type ticket

val create : stride:int -> seed:int -> t option
(** Select one dispatch per block of [stride] reached entries. Use a power of
    two up to [max_stride]. One observes every dispatch. Only the low bits of
    [seed] choose the initial offset. *)

val max_stride : int

val enter : t -> first:bool -> ticket
[@@zero_alloc]
(** Call before filtering every residual dispatch. Set [first] on the first
    dispatch of each inspection or restart. The initial entry always counts as a
    start. Keep the schedule across starts. *)

val due : ticket -> bool [@@zero_alloc]

val credit : t -> ticket -> unit
[@@zero_alloc]
(** Only credit a due ticket of this stream on a direct completed saving.
    Re-entry and duplicate returns cannot credit it again. *)

type advice = Try of Admission.offer | Withhold | Undecided

type report = private {
  starts : int;
  reached : int;
  probes : int;
  credited : int;
  low : int;
  high : int;
  advice : advice;
}

val review : Residual.policy -> t -> report
(** Review a completed observation for the next comparable run. Discard on
    interruption, rollback or failure. [probes] includes misses and [credited]
    counts observed hits. [low] and [high] are two projections, not statistical
    bounds. Price the unfinished pair as all misses and all hits respectively.
    Require agreement after a full rotation and at least 32 pairs, except for a
    census. On overflow, little evidence or disagreement, use the ordinary
    policy without a prior. [Try] only permits guarded local trials. *)

(** Multiple indexed alternatives at one dispatch. A single event reaches a
    prefix of the slots and can credit at most one of them. *)
module Shared : sig
  type t

  type ticket :
    value & immediate & immediate & immediate & immediate & immediate

  val create : slots:int -> stride:int -> seed:int -> t option
  (** Prepare one worker-local group of [1 .. Admission.max_sites] slots. Keep
      the assignment and ordering fixed throughout the recording. *)

  val enter : t -> first:bool -> slot:int -> ticket
  [@@zero_alloc]
  (** Once per dispatch, use the zero-based slot selected by the caller's index
      before running any recursive guard. Set [first] at each new phase. A miss
      counts for every slot. *)

  val skip : t -> first:bool -> unit
  [@@zero_alloc]
  (** Use instead of [enter] when the index rejects every alternative. Omit work
      removed before reaching the group. *)

  val due : ticket -> bool
  [@@zero_alloc]
  (** Probe when either the slot's own residual ordinal or the group ordinal is
      due. Execute at most once and credit each schedule only at its own
      positions. *)

  val finish : ticket -> last:int -> unit
  [@@zero_alloc]
  (** Call on every direct saving, even between probes. [last] is the last
      zero-based slot reached, at least the selected slot. Use the last slot of
      the group for a common population or the winning slot if success cuts off
      all later rules. Duplicate and reentrant returns are ignored. Fallback,
      failure and resumption earn nothing. *)

  val review_group : Residual.policy -> t -> report
  (** Price all alternatives as one indexed dispatch. Include the whole group's
      setup per start in the supplied policy. This is an alternative to
      selecting single slots. Never add both offers. *)

  val review : Residual.policy -> t -> slot:int -> report
  (** Same policy, lifecycle and projections as [Residual_sample.review]. An
      inspection pays setup for a slot only if it reached it. *)
end
