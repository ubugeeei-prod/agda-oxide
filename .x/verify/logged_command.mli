(** Commands that verification runs with retained logs. Each command gets the
    next [command_NNNN] base in the directory returned by {!log_directory}.
    Arguments never pass through a shell. *)

val run : ?expected:int -> string list -> string
(** Run the command with both streams in one log file and return the output when
    it exits with [expected], by default 0. Otherwise raise [Failed] naming the
    command, the expected status, the log, and an excerpt. *)

val run_stdout : string list -> string
(** Run the command for at most 300 s and 8 MiB per stream, keeping its streams
    in separate logs, and return its standard output only, so that progress
    messages on standard error never reach machine-readable output. Raise
    [Failed] unless it exits with 0. *)

val log_and_check : string list -> Exec.result -> unit
(** Keep both captured streams of a finished command in the next logs, and raise
    [Failed] with an excerpt unless it exited with 0. *)

val spawn_logged : string array -> int * string
(** Start the command with both streams in the next log file and return its
    process and the log path. The caller reaps it and calls {!command_output}. *)

val command_output :
  expected:int -> string list -> Unix.process_status -> string -> string
(** The output in a reaped command's log, or [Failed] as for {!run}. *)

val failed_with_logs :
  string list -> string -> stdout:string -> stderr:string -> 'a
(** Raise [Failed] naming the command, its log base, and an excerpt of its
    streams. *)

(** {1 Logs} *)

val log_directory : unit -> string
(** Reserve the current run's directory on first use. This is
    [.tools/check_logs/<pid>] if available, or a fresh sibling with a suffix
    when the PID has been reused. All log paths in this run use this directory. *)

val next_log_base : unit -> string
(** Create the log directory if needed and return the next log path without its
    extension. *)

val compact_output : unit -> bool
(** Whether [AGX_DEV_OUTPUT] asks for concise output, as [x --output compact]
    sets it. *)

val excerpt_limit : unit -> int
(** The byte limit of a failure excerpt: smaller for compact output. *)

(** {1 Failures and files} *)

exception Failed of string
(** A verification failure, reported as [check failed: <message>]. *)

val fail : string -> 'a
val read_file : string -> string

val make_directory : string -> unit
(** Create a directory and its missing ancestors with mode [0o755]. *)
