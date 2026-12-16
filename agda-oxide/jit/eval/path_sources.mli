@@ portable

type t

val create : Term.t -> t
(** One private TrustedEval inspection, covering multiple path openings. Keep
    the checker, definitions, primitive registrations, rewrites and solutions
    fixed. Discard the table on scope exit or rollback. *)

val fetch :
  t ->
  Term.t ->
  Term.term ->
  Term.operand list ->
  (unit -> #(Term.value * int)) @ local ->
  #(Term.value * int)
(** Evaluate the path expression at an interior path application. The point has
    already been forced. Always resume ordinary application at that point,
    including on a hit. The expression and environment are those the evaluator
    would pass to [Eval.eval].

    Applications may share across distinct saturated metavariables when their
    current solutions select the same outer slots. On installation, a simple
    forwarding body can narrow the read set further. The key retains the outer
    environment tail. Only matching uses the read mask. Keep the fixed
    inspection in [create] intact throughout lookup and observation, including
    the solution bodies of the callee's inputs.

    Only call at the selected outer source with no enclosing observer requiring
    its individual operations. The callback computes it once and supplies an
    absolute peak depth. Return [-1] for an uncertain peak, a suspended read, an
    effect, or any dependency outside the fixed inspection and inputs.
    Performance-only scratch may vary if it cannot change the value. Never
    publish incomplete work.

    [#(value, -1)] reports ordinary evaluation. A nonnegative second component
    is a translated peak to merge into the enclosing mark. A hit requires
    headroom for the recorded work and costs one tick. A miss delegates resource
    limits to the callback. An exception clears the table and propagates without
    a retry. *)

val clear : t -> unit
(** Drop both sets of completed sources. *)

val capacity : int
(** Slots per kind. A full table replaces the oldest installation. *)

val max_inputs : int
val minimum_ticks : int
