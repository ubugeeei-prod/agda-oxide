(** The modules of the Dune test stanzas, and those that never run.

    Dune links a test from its root modules and what they refer to, directly or
    through other modules. A module that a stanza lists but no root reaches is
    left out without a warning, and its cases never run. *)

type source =
  | File of string  (** Its path from the workspace root. *)
  | Generated  (** Written by a rule of the same Dune file. *)

type t = {
  dune : string;  (** The Dune file whose directory the stanza belongs to. *)
  roots : string list;  (** The modules that [name] or [names] gives. *)
  modules : (string * source) list;  (** Those of [modules], in order. *)
}
(** A [test] or [tests] stanza. Module names are uncapitalized. *)

val read :
  read:(string -> string) ->
  files:string list ->
  string ->
  (t list, string) result
(** The test stanzas of one Dune file, with its static includes and [subdir]
    forms. [files] lists the workspace files, among which a module's source is
    found: in the stanza's directory, or below it when the Dune file has
    [(include_subdirs unqualified)]. A stanza that does not list its modules by
    name, or a module without a source, is an error. *)

val sources : t -> string list
(** The source files of the stanza's modules. *)

val unreached : references:(string -> string list) -> t -> string list
(** The modules that no root reaches, in the stanza's order. [references] gives
    the module names that a source file refers to, capitalized as in OCaml.
    Those of a generated module are unknown, so nothing is reached through it. *)

val check : references:(string -> string list) -> t list -> (int, string) result
(** Reject the stanzas with unreached modules, all of them in one message.
    Returns the number of modules otherwise. *)
