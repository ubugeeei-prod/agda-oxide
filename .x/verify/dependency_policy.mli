(** Workspace library declarations and Dune's resolved dependency report. *)

type t
(** Libraries whose declared dependencies passed the workspace policy. *)

val check_libraries :
  read:(string -> string) -> string list -> (t, string) result
(** Read each Dune file in order and check the library declarations against all
    discovered names. Private names are local to the declaring directory. *)

val check_report : t -> string -> (unit, string) result
(** Check the output of [dune describe external-lib-deps]. A malformed report or
    one without external dependency declarations fails. *)

val development_path : string -> bool
(** Whether a workspace-relative path belongs to a development component. The
    production I/O audit uses the same boundary. *)

val stanzas : read:(string -> string) -> string -> (Sexp.t list, string) result
(** The forms of one Dune file, with each static [include] replaced by the forms
    of the file it names. An include that leaves the directory or that includes
    another file is an error. *)
