@@ portable

val observe : Term.value list -> int iarray
(** Capture only bare rigid identifiers in de Bruijn order. Negative entries are
    unknown. Ignore environments longer than 32. Never retain the values. *)

type use = private { left : int; right : int; guard : int; first : bool }

val plan :
  hints:int iarray ->
  admit:(uses:int -> bool) @ local ->
  (int * int) option iarray ->
  use option iarray option
(** Plan one straight-line body of at most [Admission.max_sites] instructions
    with immutable input slots. Pass the ordered slot pair for each already
    resolved [Level_max], and [None] for other operations. Equal observed bare
    rigid IDs suggest a guard. Call [admit] once per such unordered pair with
    its number of uses. Admit all or none together, preserving fallback order.
    Invalid slots and rejected groups stay ordinary. Decline an oversized body
    before inspecting instructions or calling [admit]. *)

val holds : Term.value -> Term.value -> bool
[@@zero_alloc]
(** On success [Eval.level_maximum] returns its left input without consuming
    fuel or modifying the evaluator. Equal identifiers alone are insufficient. *)

val emit_guard : use -> string
(** Emit a boolean expression over the body's immutable [_aN] input bindings.
    Bind it once at [first], then test that binding for each [guard] use in the
    same activation. On a miss evaluate each original maximum at its original
    position. The enclosing compiler still guards definitions, solutions,
    nesting depth and the input layout. *)
