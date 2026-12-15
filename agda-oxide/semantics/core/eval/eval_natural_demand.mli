@@ portable

val candidate : Term.t -> Term.operand list -> bool
(** Whether a clause body has a wide argument and allows delayed operands. *)

val reduce :
  Eval_operands.engine ->
  Term.t ->
  Term.operand list ->
  Term.term ->
  Term.value or_null
(** Try a candidate application with no surplus arguments. Only a concrete
    natural can escape. On [Null], evaluate the original body normally. Both
    outcomes restore the entry depth and charge the work performed. *)
