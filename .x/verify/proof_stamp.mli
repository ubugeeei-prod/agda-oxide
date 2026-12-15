(** The Agda checks of the colocated specifications and of the [lib/agda]
    library modules: how each is invoked, how the checks are grouped, and the
    stamps that let an unchanged check be reused.

    A proof result is reused only when every input its invocation can read is
    unchanged: the resolved checker, the argument vector, and each Agda source
    and library file under its include directories, the prelude included. The
    caller writes a stamp only after Agda exits 0, so failed, interrupted, and
    unfinished checks always run again. *)

type libraries = (Agda_library.t * Agda_library.t list) list
(** Each Agda library under [lib/agda] with its transitive dependencies, as
    [Agda_library.closure] resolves them. *)

val invocation : ?libraries:libraries -> agda:string -> string -> string list
(** The argument vector that checks one source. A specification is checked safe,
    without K, double-checked, and ignoring interfaces, with {!includes} as
    include directories. A module of one of [libraries] is checked
    double-checked and ignoring interfaces as part of its library, through
    {!libraries_file}, which resolves its dependencies. *)

val extra_includes : string -> string list
(** Sibling specification directories imported by a source. *)

val includes : ?libraries:libraries -> string -> string list
(** The directories one check can read: a library module's library and every
    library it depends on, or a specification's directory and sibling imports.
    Add the prelude when the workspace has one and the specification is not in
    it. *)

val libraries_file : string
(** The Agda libraries file that {!invocation} names for library modules,
    relative to the workspace root, where Agda runs. The caller writes it. *)

val groups : string list -> string list list
(** The sources of each group, in input order, largest group first. A
    directory's checks run serially because Agda can write its interfaces. The
    evaluator and unifier directories share one group. *)

(** {1 Stamps} *)

val cache : string
(** The directory of the stamp files, relative to the workspace root. *)

val checker : string -> (string, string) result
(** The resolved path of the Agda program, searched on [PATH] when it has no
    slash, and the digest of its executable. *)

val key : checker:string -> string list -> string list -> string
(** The stamp name for a checker, an argument vector without the program, and
    the inputs. *)

val observe : list:(string -> string list) -> string -> string list
(** An observation of the Agda sources and library files: for a directory, each
    one that [list] finds below it, followed by the digest of its bytes. Each
    directory is read once per observation. *)

val inputs :
  ?libraries:libraries -> (string -> string list) -> string -> string list
(** The inputs one check can read, from an observation, through {!includes}. *)

(** {1 The shared prelude} *)

val prelude : string
val prelude_source : string

val has_prelude : unit -> bool
(** Whether the workspace has the prelude library. A workspace without it still
    checks. *)
