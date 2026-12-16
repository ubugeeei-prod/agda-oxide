(** Agda's case split ([agda2-make-case]) on the clause whose right-hand side
    holds a goal. *)

val split :
  check:
    (start:int -> removed:int -> string -> (unit, string * int option) result)
  @ local ->
  Parse.t ->
  Goals.goal ->
  string list ->
  (int * int * string, string) result
(** [split ~check syntax goal variables] replaces the clause around the goal by
    one clause per combination of the variables' constructor patterns, each
    followed by the clause's right-hand side with every goal written [?], as
    Agda writes them: a field of the variable's own datatype is named after the
    variable, and names in scope are avoided. A variable bound only by the
    clause's ellipsis expands it. With no variables it binds the goal type's
    explicit arguments; a hidden variable the clause does not bind is brought
    into scope as [{x}] instead of split.

    [check] checks the document with [removed] bytes at [start] replaced and
    names the offset of an error inside the replacement. A clause it rejects is
    dropped, as Agda omits impossible cases, and with none left the first
    variable becomes the absurd pattern [()]. A clause is also dropped when the
    absurd pattern checks in place of one of its variables whose type may be
    empty, as Agda drops a clause with an empty telescope, unless every clause
    is. A [where] block stays after the last clause. The result is the byte
    range to replace and its text, or Agda's message. At most 64 clauses are
    written and 16 emptiness probes checked. *)
