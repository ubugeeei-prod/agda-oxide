@@ portable

type t

val create : Term.t -> t
(** One owner inside a single record-line scope with fixed globals and
    evaluator. Discard on scope exit, rollback or evaluator changes. *)

val run : t -> Term.t -> Term.value -> int or_null
(** Only for a live transport bound after solving has disabled the scope's
    shared bound table. The ordinary walk must start with an empty private
    table. Perform the ordinary observer invalidation before dispatch. A hit
    consumes the observed fuel. A miss preserves fuel and depth. Only the first
    live capture may use a structural guard. Rebuilt closures must stop at the
    same shared identity suffix as the observed walk. The private table must
    ignore at least the first two visits. *)

val observe :
  t -> Term.t -> Term.value -> walk:(unit -> #(int * int)) @ local -> int
(** Perform the ordinary walk once after a miss. The callback returns the result
    and a conservative absolute peak depth. Return [-1] for the peak on any
    stateful dependency, nested observation, suspended read, or uncertain bound.
    A valid observation must depend only on the inspected operands and fixed
    scope and solution state. Publish only after success. An exception
    propagates without a retry. *)

val capacity : int
val max_slots : int
val min_ticks : int
