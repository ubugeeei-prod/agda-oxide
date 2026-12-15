(** Typed external operations of the command driver. The CLI performs them as
    effects; the executable root installs [handle] with the real channels,
    files, and processes. *)

(** {1 Input} *)

type _ input =
  | Stdin : Source.t input
  | File : string -> Source.t input
  | Import : string -> Source.t option input
      (** [None] means only that the candidate file is absent. *)
  | Canonical_directory : string -> string option input
      (** Resolve a directory without listing it. Missing paths return [None]. *)
  | Directory : string -> Agda_lib.directory option input
      (** The canonical directory, its parent, and its library files, for
          finding the library that owns a module. The limit does not apply.
          [None] means that the directory cannot be listed for lack of
          permission or does not exist. *)
  | Subdirectories : string -> string list input
      (** The names of the directory's subdirectories, sorted, for finding the
          libraries that a library file depends on. At most [subdirectory_limit]
          are listed. A directory that cannot be listed has none. *)

val subdirectory_limit : int

type read_error =
  | Input_limit  (** The input has more bytes than [limit]. *)
  | Io_error of string

val read : 'a input -> limit:int -> ('a, read_error) result

type reader = {
  read : 'a. 'a input -> limit:int -> ('a, read_error) result @@ portable;
}

(** {1 Output and processes} *)

type stream = Stdout | Stderr

val write : stream -> string -> unit
val flush : stream -> unit
val stderr_is_terminal : unit -> bool
val use_binary_streams : unit -> unit

val serve_lsp : string list -> int
(** Serve the language server over standard streams with the given include
    directories, returning its exit status. *)

val link : output:string -> Lower.object_file -> (unit, string) result
(** Link a checked object into a host executable at [output]. *)

val write_files : (string * string) list -> (unit, string) result
(** Replace each named file with the given bytes, in order. A failure stops at
    the first file that could not be written. *)

type clean_error = Clean_limit | Clean_io of string

val clean : dry_run:bool -> (string list, clean_error) result
(** Select generated artifacts in the current directory. Return their names
    after deletion, or return the selection without deleting in a dry run. *)

type console = {
  write : stream -> string -> unit;
  flush : stream -> unit;
  stderr_is_terminal : unit -> bool;
  use_binary_streams : unit -> unit;
  serve_lsp : string list -> int;
  link : output:string -> Lower.object_file -> (unit, string) result;
  write_files : (string * string) list -> (unit, string) result;
  clean : dry_run:bool -> (string list, clean_error) result;
}

(** {1 Handling} *)

val handle : reader:reader -> console:console -> (unit -> 'a) -> 'a
(** Handle native CLI I/O on the calling domain. Parallel checks receive the
    portable reader directly. A backend exception is raised at the operation
    that performed it. *)
