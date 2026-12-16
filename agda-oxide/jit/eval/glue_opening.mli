@@ portable

type t
(** A path application observed while comparing two lambdas in one read-only
    inspection. Retain syntax witnesses only. Discard on exit, rollback or a
    change of the active set of earlier rules. *)

val candidate : left:Term.closure -> right:Term.closure -> bool
[@@zero_alloc]
(** In the variable-head arm of the projected relation check, select a possible
    opening from syntax alone. Count each surviving visit before checking
    observers, opening the right or testing any plan. The result establishes
    neither a primitive identity nor a conversion. *)

val projected_candidate : Term.term -> bool
[@@zero_alloc]
(** Given the path argument from a [Glue.dispatch] miss, recognize
    [((r.1 x y).0) w] with variable operands. This fixed syntax test only
    selects a trial. Recheck the family, live receiver, eliminator and consumer
    before charging or evaluating the opening. *)

val observe :
  Term.t ->
  left:Term.closure ->
  opened:Term.value ->
  right:Term.value ->
  t or_null
(** After an ordinary comparison succeeds, try to prepare the left opening.
    [opened] and [right] are its two live results in order. No reduction,
    conversion result or measured cost is retained. *)

val open_right :
  t -> Term.t -> fresh:Term.value -> right:Term.closure -> Term.value or_null
(** Optional producer for [run]. Match the observed Glue head and a saturated
    right body with a rigid face [max (neg i) i]. Rebuild it with the current
    point, captures and base. On [Null] instantiate the right once. On [This y]
    keep [y] even if the left guards fail. Propagate resource exceptions. *)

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

type paths

val paths : unit -> paths
(** One optional pair of versions per inspection. Discard at the same boundaries
    as the opening. Retain syntax only. *)

val run_with_paths :
  paths or_null ->
  t ->
  Term.t ->
  fresh:Term.value ->
  left:Term.closure ->
  right:Term.value ->
  Term.value or_null
(** [Null] is [run]. With a profile, observe up to two partial path functions,
    one for identity and one for projection. The current binding values, both
    components and all variable bound searches stay live. *)

val max_slots : int
(** Maximum captured prefix. Each of the two solved metas also takes the fresh
    point. All syntax walks stop at this bound plus a fixed wrapper. *)
