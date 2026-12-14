val render : ?max_edits:int -> Lex.t -> string
(** Initial rules remove trailing ASCII spaces/tabs and add a final newline.
    Comments, literals, holes, indentation, and line-ending spelling are
    retained. Under [--html-syntax], the lines of markup are indented by its
    structure: the line of [html⟦]'s indentation plus two columns per enclosing
    level. Blanks around line breaks in markup text are trimmed, which JSX
    ignores, and splices keep their bytes. Already canonical input returns its
    original string. *)

type edit = private {
  token : int;  (** The token index, or the token count at the end of input. *)
  start : int;  (** The byte offset of the replaced range. *)
  removed : int;  (** The length of the replaced range in bytes. *)
  inserted : string;
}

val plan : ?max_edits:int -> Lex.t -> edit list
(** The edits [render] applies, in source order with disjoint ranges. *)

exception Invalid_source
(** The tokens contain a lexical error. *)

exception Resource_exhausted
(** The edits exceed [max_edits] or the output exceeds the maximum string
    length. *)
