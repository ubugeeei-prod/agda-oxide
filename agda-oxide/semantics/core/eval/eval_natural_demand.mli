@@ portable

val candidate : Term.t -> Term.operand list -> bool
(** Whether the clause has a wide or large natural and allows delayed operands. *)

val reduce :
  Eval_operands.engine ->
  Term.t ->
  Term.operand list ->
  Term.term ->
  Term.value or_null
(** Try a candidate application with no surplus arguments. Return a concrete
    natural or a nullary constructor from an indexed observation. On [Null],
    evaluate the original body normally. Both outcomes restore the entry depth
    and charge the work performed. *)
