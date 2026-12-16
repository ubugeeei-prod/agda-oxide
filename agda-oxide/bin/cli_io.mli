(** Typed external operations of the command driver. The CLI performs them as
    effects; the executable root installs [handle] with the real channels,
    files, and processes. *)

(** {1 Input} *)

(** What a path names. A file that the process may execute is [Executable_file]. *)
type entry =
  | Missing
  | Regular_file
  | Executable_file
  | Directory
  | Other_entry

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
  | Environment : string -> string option input
      (** A variable of the process environment. The limit does not apply. *)
  | Executable : string input
      (** The absolute path of the running executable, links resolved. *)
  | Entry : string -> entry input
      (** What a path names, following symbolic links. *)

val subdirectory_limit : int

type read_error =
  | Input_limit  (** The input has more bytes than [limit]. *)
  | Io_error of string

val read : 'a input -> limit:int -> ('a, read_error) result

type read = { read : 'a. 'a input -> limit:int -> ('a, read_error) result }
(** Any read operation: [read] on the calling domain, or a worker's portable
    reader called directly. *)

type reader = {
  read : 'a. 'a input -> limit:int -> ('a, read_error) result @@ portable;
}

val library_files : read -> Owning_library.files @@ portable
(** The reads that resolving a module's owning library performs, the same for
    [ag2o check] and [ag2o lsp]. A library file larger than the limit reads as
    "the file is larger than 1 MiB". *)

(** {1 Output and processes} *)

type stream = Stdout | Stderr

val write : stream -> string -> unit
val flush : stream -> unit
val stderr_is_terminal : unit -> bool
val use_binary_streams : unit -> unit

type lsp = {
  includes : string list;  (** Import directories, in order. *)
  use_libraries : bool;
      (** Resolve each module's owning [.agda-lib] file, as [ag2o check] does
          unless [--no-libraries] is given. *)
  infoview : bool;
      (** Start the infoview's loopback server once the editor is initialized,
          and open the page. *)
}

val serve_lsp : lsp -> int
(** Serve the language server over standard streams, returning its exit status. *)

val link : output:string -> Lower.object_file -> (unit, string) result
(** Link a checked object into a host executable at [output]. *)

val write_files : (string * string) list -> (unit, string) result
(** Replace each named file with the given bytes, in order. A failure stops at
    the first file that could not be written. *)

type clean_error = Clean_limit | Clean_io of string

val clean : dry_run:bool -> (string list, clean_error) result
(** Select generated artifacts in the current directory. Return their names
    after deletion, or return the selection without deleting in a dry run. *)

(** {1 Editor setup} *)

val make_directories : string -> (unit, string) result
(** Create a directory and its missing ancestors. An existing directory is
    success. *)

val remove_entry : string -> (unit, string) result
(** Remove a file, or a directory when it is empty. A missing path and a
    directory that still has entries are success. *)

type process = {
  program : string;  (** Found on the search path when it has no directory. *)
  arguments : string list;
  input : string;
  timeout : float;  (** Seconds before the process is killed. *)
  output_limit : int;  (** Bytes of combined output kept. *)
}

type process_status = Exited of int | Signaled of int | Timed_out
type process_output = { status : process_status; output : string }

val run_process : process -> (process_output, string) result
(** Run a program with the input on its standard input and collect its standard
    output and error. A program that cannot start is an error. *)

val suggestion_provider :
  (process -> (process_output, string) result) -> Suggest.provider
(** Run the opt-in suggestion provider a client configured with a process runner
    that keeps standard error apart: its standard output once it exits with
    status 0, and otherwise a message. *)

val exchange_lsp : process -> Json.t list -> (Json.t list, string) result
(** Run a language server with the messages framed as its input and decode the
    framed messages of its output. [input] is ignored. *)

type console = {
  write : stream -> string -> unit;
  flush : stream -> unit;
  stderr_is_terminal : unit -> bool;
  use_binary_streams : unit -> unit;
  serve_lsp : lsp -> int;
  link : output:string -> Lower.object_file -> (unit, string) result;
  write_files : (string * string) list -> (unit, string) result;
  clean : dry_run:bool -> (string list, clean_error) result;
  make_directories : string -> (unit, string) result;
  remove_entry : string -> (unit, string) result;
  run_process : process -> (process_output, string) result;
  exchange_lsp : process -> Json.t list -> (Json.t list, string) result;
}

(** {1 Handling} *)

val handle : reader:reader -> console:console -> (unit -> 'a) -> 'a
(** Handle native CLI I/O on the calling domain. Parallel checks receive the
    portable reader directly. A backend exception is raised at the operation
    that performed it. *)
