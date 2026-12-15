@@ portable

type t
(** A path application observed while comparing two lambdas in one read-only
    inspection. Retain syntax witnesses only. Discard on exit, rollback or a
    change of the active set of earlier rules. *)

val observe :
  Term.t ->
  left:Term.closure ->
  opened:Term.value ->
  right:Term.value ->
  t or_null
(** After an ordinary comparison succeeds, try to prepare the left opening.
    [opened] and [right] are its two live results in order. No reduction,
    conversion result or measured cost is retained. *)

val run :
  t ->
  Term.t ->
  fresh:Term.value ->
  left:Term.closure ->
  right:Term.value ->
  Term.value or_null
(** The right side has already been instantiated. On [Null] instantiate the left
    once. On [This x] compare [x] with [right] as usual, even if [x] is blocked
    or its head has changed. An exception exits the opening. Never restart after
    a charge or an observation of a live operand. *)

val max_slots : int
(** Maximum captured prefix. Each of the two solved metas also takes the fresh
    point. All syntax walks stop at this bound plus a fixed wrapper. *)
