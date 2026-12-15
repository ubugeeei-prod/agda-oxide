@@ portable

type t

val create : Term.t -> t
(** One owner per read-only inspection under a fixed set of earlier rules.
    Discard on exit, rollback, a change of globals or solutions, or a switch to
    another evaluator. *)

val apply :
  t ->
  Term.t ->
  level:int ->
  point:bool ->
  env:Term.operand list ->
  projected:Term.value ->
  observe:(Term.t -> int -> Term.value -> #(Term.term * int)) @ local ->
  #(Term.value * bool)
(** After opening the path, comparing the Glue prefix and selecting a projected
    face in the kernel, read it back at [level], evaluate in the current
    endpoint [env] and apply to erased evidence. Return the current image and
    whether a version supplied the quoted body. The caller still compares both
    images in the original mode.

    [observe] must perform ordinary [Eval.quote] once. Return the quotation and
    an absolute upper bound on the required depth, or [-1] to veto installation.
    Veto stateful reads, including bound searches, use of other speculative
    rules, and any dependency outside the immutable inputs and fixed inspection
    state. Never nest observers. An exception propagates without restarting the
    opening or publishing that read. *)

val max_nodes : int
(** Per body. There are four slots, indexed by endpoint and projection. *)
