@@ portable

type t
(** Three guarded openings in a single [Eval.with_record_lines] activation. A
    path in a variable gets one entry, other openings share two. The driver owns
    the activation exclusively. Clear or discard on both exits. The entry
    solution stamp and fixed globals follow [Eval.can_reuse_opening]. An
    activation cannot survive a rollback to another solution state. *)

val create : unit -> t
val clear : t -> unit

val run :
  t ->
  Term.t ->
  transport:int ->
  names:Term.kan_names ->
  size:int ->
  family:Term.value ->
  base:Term.value ->
  Term.value or_null
(** At zero extent, after forcing the face, selecting the family, missing the
    record cache and computing its fresh bound [size], try a previously observed
    Glue opening. Supply the current primitive ID and names. A hit completes
    transport for the current base. A miss changes no checker state. Resume the
    ordinary opening exactly once. *)

val dispatch :
  t ->
  Term.t ->
  transport:int ->
  names:Term.kan_names ->
  size:int ->
  family:Term.value ->
  base:Term.value ->
  #(Term.value or_null * Term.term or_null)
(** [run] with the path argument inspected during slot selection. Only a miss on
    a computed path can return [#(Null, This path)]. Use the original subterm to
    route this opening to another guard. It certifies neither the primitive nor
    the operands. On a hit return the result directly. Never call [run] and
    [dispatch] for the same opening. *)

val observe :
  ?peak_depth:(unit -> int) @ local ->
  t ->
  Term.t ->
  transport:int ->
  names:Term.kan_names ->
  size:int ->
  family:Term.value ->
  stable:(unit -> bool) @ local ->
  #(bool * Term.value)
(** Perform the ordinary opening at a miss. Return the installation flag and the
    actual line. Continue ordinary classification with that line. The driver
    must veto installation via [stable] if the opening consulted a stateful
    cache or produced an effect beyond fuel and balanced depth. When supplied,
    [peak_depth] must bound the maximum absolute depth reached during the
    opening, including nested evaluation. An underestimate is unsound. Without
    this witness a hit requires at least the original depth headroom. No failed
    opening installs a plan. *)

val endpoint_plans : t -> int
(** Number of resident observations with a specialized fibre proof. An applied
    record may also skip the left endpoint projections and transport dispatch.
    Individual calls still check depth and fuel. *)

val max_slots : int
val max_nodes : int
