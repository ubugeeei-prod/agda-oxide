@@ portable

val position : int -> (int * int) list @ local -> int or_null
[@@zero_alloc strict]

val mapped : int -> (int * int) list @ local -> bool [@@zero_alloc strict]
val projected_key : int -> int -> int
val nested_key : int -> int -> int -> int
val repeated : int
val frozen_key : int -> int
val full_context : int -> Term.spine -> bool [@@zero_alloc strict]

val refined_eta_source : Term.t -> int -> Term.operand list -> int or_null
(** The original slot of an eta pair with a nested first field refined to its
    earlier sibling, while the two other projections still survive. *)

val invert : Term.t -> Term.spine -> (int * (int * int) list) option @ local
(** The inverse is borrowed scratch, allocated in the caller's region. It cannot
    become part of the persistent term or metavariable store. *)

val free_variables : int -> Term.term -> int list

val rename :
  Term.t ->
  int ->
  int ->
  int ->
  (int * int) list @ local ->
  Term.value ->
  Term.term
(** In Cubical, a large sparse read can share completed subterms under the same
    binders. Reopening an identical lambda with an application body may rebuild
    up to eight bare variables at the same levels above a shared environment. A
    hit costs one step. The table belongs to this inverse and target alone. No
    table or borrowed mapping is retained by the solution. As in [rename_full],
    a large argument to a flexible Cubical family can raise [Exit] to wait. *)

val rename_pair :
  Term.t ->
  int ->
  int ->
  int ->
  (int * int) list @ local ->
  source:int ->
  constructor:int ->
  Term.value ->
  Term.term
(** Like [rename] when both relevant projections of the same eta pair appear in
    the inverse. The caller verifies the projection identities. *)

val rename_full : Term.t -> int -> int -> Term.value -> Term.term

exception Wait_for_head

val limited_image :
  Term.t -> int -> int -> Term.spine -> Term.value -> Term.term
(** Read a value into the body of a solution in a sparse pattern. Raise
    [Wait_for_head] once the body is large, and [Exit] or [Term.Mismatch] when
    there is no such body. *)

(** Rename in the full context. A projected Cubical call may keep a handler in
    scope without normalizing its body. The copy charges each visited node and
    retains no environment or metavariable references. Under an open Cubical
    family applied to a binary constructor, wait after 8192 expanded nodes. The
    caller retains the equation for retry. *)

type solution = { arity : int; body : Term.term @@ global }

val retained_call :
  Term.t ->
  int ->
  int ->
  Term.spine ->
  int ->
  Term.spine ->
  solution option @ local
(** Rename the arguments of a completed function in a sparse pattern. Keep
    scoped inner calls within one shared node bound. A miss leaves the original
    equation for ordinary conversion. *)

val rename_pattern :
  Term.t -> int -> int -> Term.spine -> Term.value -> solution option @ local
(** Rename a supported pattern. The inverse is reclaimed before this call
    returns. The returned term can be retained. *)

val refined_solution :
  fixed:bool ->
  Term.t ->
  int ->
  int ->
  Term.spine ->
  Term.value ->
  solution option @ local
(** Recover arguments in a refined eta record. With [fixed], allow a nullary
    constructor and keep only projections preceding it. Use this only on local
    indices or during retry, excluding written variables. Repeated bare slots
    are unavailable. A definition, a sealed family blocked on itself or a nested
    meta may use the identical refined argument as a whole. An escaping variable
    raises [Exit]. *)

val sibling_field :
  projection:(int -> (int * int) option) ->
  Term.t ->
  int ->
  int ->
  Term.spine ->
  Term.value ->
  solution option @ local
(** Invert an applied sibling of an eta projection during the final retry. As
    for [rename_pattern], escaping variables raise [Exit]. *)
