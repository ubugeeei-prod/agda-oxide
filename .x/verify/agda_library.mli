(** The inventory of the Agda libraries under [lib/agda] and the checker
    arguments that follow from it.

    Each library is a directory [lib/agda/<library>] with one library file
    [<library>.agda-lib] that names it [ag2o-<library>], includes [.], keeps
    [--safe] in its flags and lists the libraries it depends on. A foreign
    library [lib/agda/ffi_<name>] is the exception: it omits [--safe], and no
    safe library may depend on it. Callers read the files; the operations here
    take their contents as values. *)

type t = private {
  directory : string;  (** [lib/agda/<library>]. *)
  file : string;  (** [lib/agda/<library>/<library>.agda-lib]. *)
  name : string;  (** [ag2o-<library>]. *)
  depends : string list;  (** Library names, in the file's order. *)
  foreign : bool;
      (** A foreign library, [lib/agda/ffi_<name>], holds trusted bindings and
          omits [--safe]. *)
}

val root : string
(** [lib/agda]. *)

val file_of : string -> string
(** The library file of a library directory. *)

val parse : directory:string -> string -> (t, string) result
(** Parse the contents of [file_of directory]. Rejects a malformed file, a name
    other than [ag2o-<basename directory>], an include other than [.], flags
    without [--safe] for a safe library, and flags with [--safe] for a foreign
    one. *)

val closure : t list -> ((t * t list) list, string) result
(** Each library with its transitive dependencies, dependencies before their
    dependents and each one once. Rejects duplicate names, unknown dependencies,
    cycles and a safe library that depends on a foreign one. The recursion depth
    is bounded by the number of libraries. *)

val libraries_file : t list -> string
(** An Agda libraries file that lists every library file, one per line, relative
    to the repository root. *)
