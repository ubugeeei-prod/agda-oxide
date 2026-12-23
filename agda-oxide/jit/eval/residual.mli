@@ portable

(** Decide whether to retain an interpreted specialization after earlier
    versions have changed the traffic at a dispatch point. *)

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
    [Admission.estimate], including observation and setup in the same work unit.
    The threshold is the smallest profitable hit count. Reject invalid prices,
    an unrepresentable counter or product, and an unprofitable full window. *)

val forecast :
  policy -> starts:int -> reached:int -> credited:int -> Admission.offer option
(** Optional screen before attaching any trial. Supply a full observation of
    comparable work with the same preceding rules and guards, including the tail
    that would have followed a local drop. Count each nonempty start, including
    restarts, once. [credited] counts direct completed savings across all
    [reached] dispatches. Never extrapolate from a censored trial. Use a fresh
    observation if the active set changes.

    Return the marginal offer for one more such run, suitable for
    [Admission.select]. Withhold the hook on [None]. A positive offer permits
    local trials only. It carries no information about current operands. *)

type t
type ticket
type decision = Observe | Keep | Drop

val create : policy -> t
(** One fresh tracker per site and active set of earlier versions. Discard on a
    change of that set, rollback, failure or end of scope. *)

val enter : t -> ticket
[@@zero_alloc]
(** Reserve one opportunity before filtering or recursing. Include negative
    guards and dispatches where a prior observer prevents a trial. Work bypassed
    by an earlier specialization never enters. An incomplete window cannot
    accept. *)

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
