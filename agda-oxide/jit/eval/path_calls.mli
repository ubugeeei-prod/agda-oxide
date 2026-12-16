@@ portable

type t

val create : unit -> t
(** One worker's callee selection for a fixed set of earlier rules. Only integer
    hints persist between openings. *)

val within : t -> Term.t -> (unit -> Term.value) @ local -> Term.value
(** Open one path during inspection. The evaluator, definitions, solutions and
    reduction settings must stay fixed until the callback exits. Do not nest
    activations of the same [t]. Both exits release the owner and all values.
    Discard the profile on rollback or a change of evaluator. *)

val dispatch :
  t ->
  Term.t ->
  callee:int ->
  body:Term.term ->
  env:Term.operand list ->
  observe:(unit -> #(Term.value * int)) @ local ->
  #(Term.value or_null * int)
(** At a case-tree body with no surplus arguments, supply the current callee,
    exact body and complete environment before its ordinary tick. The driver
    must exclude any other observer that requires these steps. A parent that
    already vetoed its own observation may remain vetoed. Preserve that state
    and merge the peak into the enclosing mark. [observe] performs that
    reduction once. Return its absolute peak depth, or [-1] for any dependency
    on mutable state, external effect, uncertain peak or change beyond balanced
    depth, its bound and fuel. Propagate a veto through all enclosing
    observations.

    [#(Null, -1)] leaves the call to the driver. [#(This v, -1)] finished the
    ordinary call. [#(This v, peak)] with [peak >= 0] reused a completed result
    and charged its fuel. Propagate [peak] into any enclosing measurement. Never
    restart a completed or failed reduction. *)

val capacity : int
val max_inputs : int

val minimum_ticks : int
(** General recording threshold. An application body may also qualify at one
    tick. A zero-cost observation never installs an entry. *)

val period : int
(** Sample on the first opening and then once every [period] openings. Only
    callees with actual hits qualify for the following openings. *)
