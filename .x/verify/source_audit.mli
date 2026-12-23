(** Audits of single source files that the build runs as lint rules.

    Each operation reads the named files and raises [Rejected] with a
    [path:line:column: reason] message at the first violation. *)

val check_io_boundaries : string list -> unit
(** Parse each OCaml implementation or interface and reject a reference to
    channels, files, processes, the host, or ambient randomness, and a use of
    effects outside the effect handler [agda-oxide/bin/cli_io.ml]. Callers leave
    the executable root out of the list. In the retained state of the elaborator
    session, the language server, and the workspace, also reject a record field
    that stores a callback. *)

val check_imports : string -> unit
(** Reject a file-wide [open] or a local [let open … in] in an OCaml source, and
    an [open] without an explicit [using] list in an Agda source. A path ending
    in [.agda] is read as Agda; every other path as OCaml. *)

val references : string -> string list
(** The names of the modules outside an OCaml implementation that it refers to,
    in sorted order, as ocamldep reports them. *)

exception Rejected of string
(** The first violation the audit found. *)
