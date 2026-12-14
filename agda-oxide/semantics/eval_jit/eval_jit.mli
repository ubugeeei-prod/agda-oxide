@@ portable

module Rules = Rules

type t
(** A compiled full application of a solved meta observed during checking. The
    worker owns the rule index. A prepared operation contains only its own
    witnesses and operands. It never retains the index or a call result. *)

val prepare :
  Rules.t ->
  Term.t ->
  meta:int ->
  observed:Term.value option ->
  arity:int ->
  t option
(** The input site must apply the meta to all variables of the environment in
    descending de Bruijn order. Only a closed solution with exactly this many
    available binders and a supported application can match. *)

val interpret : t -> Term.t -> Term.value list -> Term.value or_null
(** A miss leaves the state unchanged. A hit has the resource behavior of
    [Eval.eval_meta_slice] with an empty tail, including exhaustion. *)

val valid : t -> Term.t -> arity:int -> bool
[@@zero_alloc]
(** Batch guard. Supply the actual environment length. Recheck immediately
    before entry, with exclusive access to the checker until return. *)

val emit : t -> string
(** Emit one closed OxCaml function of checker, current environment and the
    associated immutable operand table. Embed it only behind [valid] at the
    original full-slice site. The caller owns compilation, code lifetime and the
    choice of trust policy. *)

val operands : t -> Term.term iarray
(** Pass this table to the function from [emit] for the same operation. *)
