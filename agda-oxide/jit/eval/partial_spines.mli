@@ portable

type t
type evidence = Transient | Reusable

val create : Term.t -> t
(** A private table for a single read-only conversion inspection. Keep
    definitions, solutions and evaluation settings fixed. Discard on return,
    replay, rollback or cancellation. Slots are allocated on first admission.
    The table keeps both argument lists weakly. Losing either input turns that
    entry into a miss. *)

val check :
  t ->
  Term.t ->
  head:int ->
  level:int ->
  Term.spine ->
  Term.spine ->
  same:(Term.t -> int -> Term.spine -> Term.spine -> bool) @ local ->
  (unit -> #(bool * evidence)) @ local ->
  bool
(** Check the ordered arguments of two partial applications of the same
    definition. Enter only after excluding solving and any outstanding replay
    request. A miss runs the ordinary comparison once. Report [Reusable] only
    for a completed, read-only walk with no replay request or observable effect.
    Keep all ordinary mismatch handling and the current continuation.

    [same st budget xs ys] must establish structural agreement without solving,
    rewriting or forcing deferred operands. Charge at most [budget] steps per
    call. Decline on uncertainty. A hit needs the recorded fuel and depth
    margins and costs one step in addition to the graph checks. It propagates
    the translated peak to the evaluation scope. A driver tracking a separate
    peak must account for it before resuming the surrounding operation. *)

val clear : t -> unit
(** Drop all observations and their weak references. *)

val minimum_ticks : int
val probe_ticks : int
val capacity : int
val max_arguments : int
