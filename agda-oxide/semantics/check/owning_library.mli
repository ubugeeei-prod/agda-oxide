@@ portable

(** The library file that owns a checked module, and the include directories
    that it and the libraries it depends on name.

    [ag2o check] and the language server resolve a module's library through this
    module, so a module has the same flags and imports in both. The rules follow
    [Agda/Interaction/Library.hs] of pinned Agda 2.8.0, as {!Agda_lib}
    describes; the caller performs the reads. *)

type files = {
  list_directory : string -> (Agda_lib.directory option, string) result;
      (** As {!Agda_lib.locate}'s [list]: [None] for a directory that cannot be
          listed for lack of permission or does not exist. *)
  read_library : string -> limit:int -> (Source.t, string) result;
      (** Read a library file within [limit] bytes. The error is the reason
          shown after Agda's "Failed to read library file". *)
  list_subdirectories : string -> (string list, string) result;
      (** The names of a directory's subdirectories, sorted, where the libraries
          that a library depends on may be. *)
}
(** The reads that resolving libraries performs. *)

type t
(** The directories and library files read for one check, so that the modules of
    one check share them. Owned by its calling domain. *)

val create : files -> t

val resolve : t -> module_name:string -> string -> Check.library * string list
(** The library that owns the module [module_name] in the file at the path, and
    the include directories of that library followed by those of the libraries
    it depends on, in order. A module that no library file owns has [No_library]
    and no include directories. An unreadable, unparsable, ambiguous or
    misplaced library file gives Agda's [Library_error]. Only the libraries in
    the directories beside the owner's are known as dependencies; a [depend]
    name that matches none of them is left to the caller's explicit include
    directories, as Agda may find it in its libraries file. *)

val library_byte_limit : int
(** The [limit] of every library file read: 1 MiB. *)
