(** Agda's case split ([agda2-make-case]) on the one-line clause whose whole
    right-hand side is a goal. *)

val split :
  check:
    (start:int -> removed:int -> string -> (unit, string * int option) result)
  @ local ->
  Source.t ->
  Goals.goal ->
  string list ->
  (int * int * string, string) result
(** [split ~check source goal variables] replaces the clause by one clause per
    combination of the variables' constructors, each with the goal [?], or with
    no variables binds the goal type's explicit arguments. [check] checks the
    document with [removed] bytes at [start] replaced and names the offset of an
    error inside the replacement; a clause it rejects is dropped, as Agda omits
    impossible cases, and with none left the first variable becomes the absurd
    pattern [()]. The result is the byte range to replace and its text, or
    Agda's message. At most 64 clauses are written. *)
