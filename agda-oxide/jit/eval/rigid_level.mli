@@ portable

val observe : Term.value list -> int iarray
(** Retain only bare rigid IDs from at most 32 input slots. Negative entries are
    unknown. A wider environment produces no hints. *)

type operation = Other | Maximum of int * int | Successor of int
type maximum = private { left : int; right : int; guard : int; first : bool }
type successor = private { slot : int; bind : bool }
type use = Ordinary | Fold of maximum | Shift of successor

val plan :
  hints:int iarray ->
  admit_maximum:(uses:int -> bool) @ local ->
  admit_successor:(uses:int -> bool) @ local ->
  operation iarray ->
  use iarray option
(** Supply resolved primitive instructions on immutable slots in straight-line
    execution order. Price each predicted maximum once per unordered pair and
    each predicted successor once per slot. Reject a whole group together.
    Invalid and unknown operands stay ordinary. Decline bodies longer than
    [Admission.max_sites] before consulting either callback. *)

val plan_maxima :
  hints:int iarray ->
  admit:(uses:int -> bool) @ local ->
  (int * int) option iarray ->
  maximum option iarray option
(** Specialized input and output format for [Rigid_maximum.plan]. Avoids
    materializing either mixed instruction array for maximum-only callers. *)

val holds : Term.value -> Term.value -> bool
[@@zero_alloc]
(** A successful maximum returns its original left operand without fuel. *)

val emit_guard : maximum -> string
(** Bind this boolean at [first] for the current activation. On a miss execute
    each maximum with its own nesting and original operand order. *)

val successor_atom : Term.value -> (Term.value * int) or_null
(** On a bare rigid, share only the shifted atom within this activation.
    Allocate a fresh singleton list and [Term.VLevel] per use. On [Null]
    evaluate the original instruction at each use. *)

val emit_binding : successor -> string
(** Bind the live atom at the first use. Subsequent uses emit no binding. *)

val emit_successor : successor -> fallback:string -> string
(** Emit a fresh level or execute the supplied ordinary expression, including
    its nesting. The enclosing compiler guards the primitive, solutions, depth
    and immutable [_aN] input layout throughout the body. *)
