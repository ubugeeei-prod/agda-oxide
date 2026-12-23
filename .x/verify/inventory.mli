(** The workspace files that verification inspects. Paths are relative to the
    workspace root, the current directory. *)

val files : string -> string list
(** Every file below a path, or the path itself when it is a file, in sorted
    path order. [.git], [_build], and [__pycache__] directories are skipped, and
    so is [.x/fixtures], whose pinned trees have their own checks. *)

val owned_fixtures : unit -> string list
(** The files below [.x/fixtures] outside its pinned trees and snapshots: the
    fixture harnesses, their Dune files and the owned examples. *)

val implementation_roots : string list
(** The directories that hold implementations: those of [lib], [agda-oxide], and
    [.x] that exist when the program starts. *)

val implementations : unit -> string list
(** Every implementation below {!implementation_roots}: an [.ml] file that is
    not a [_test.ml] file. Raises [Logged_command.Failed] when there is none. *)

val implementation : string -> bool
(** Whether a path names an implementation. *)

val tested : string -> bool
(** Whether an implementation has its [name_test.ml] or [name_test.sh] beside
    it. *)

val sorted_entries : string -> string list
(** The entries of a directory in sorted order. *)

val with_extension : string -> string -> string
(** [with_extension ".agda" "a/b.ml"] is ["a/b.agda"]. *)

val suffix : string -> string -> bool
(** [suffix extension path] holds when [path] ends with [extension]. *)
