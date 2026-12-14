@@ portable

type t = private { ticks : int; entries : int }
(** Exact charge and an upper bound on nested depth, starting immediately before
    the right endpoint selection. *)

val prepare : Term.t -> Term.operand list -> Term.term -> t or_null
(** Called with at most eight inputs of a guarded Glue opening. A witness
    establishes that selecting the right branch, applying its fibre proof and
    projecting the centre returns the incoming transported value. Valid only
    under the enclosing plan's scope and solution guards. *)
