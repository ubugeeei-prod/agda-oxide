@@ portable

val shortcut :
  Term.t -> Term.global -> int -> Term.value list -> Term.value or_null
(** The single constructor of a checked call's result type, when the call has
    exactly its arguments, all of them closed, and every definition it can
    unfold has passed termination checking and is visible. [Null] leaves the
    call to ordinary evaluation. *)

val qualifies : Term.global -> bool
(** Whether the function's result type has a single constructor without fields
    and its group passed termination checking. *)

val record_checked : Term.t -> int -> unit
(** Record that a function's group passed termination checking. Call only after
    the check succeeded. *)

val single_result : Term.t -> Term.term -> Term.canonical
(** [Single_result] for a type ending in a datatype with one constructor without
    fields, after the arguments it counts; [Terminating] otherwise. *)

val closed : Term.t -> Term.value list -> bool
(** No variable, metavariable, function or stuck call occurs in the values,
    within a fixed budget. *)
