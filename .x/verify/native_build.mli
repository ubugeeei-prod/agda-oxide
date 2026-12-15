(** The native build and test run of a verification. *)

type verification =
  | Incremental
  | Full
  | Uncached
      (** Reuse Dune's results and the proof stamps, rerun every action, or also
          bypass Dune's shared cache and the stamps. *)

val native_build : mode:verification -> format:bool -> string list
(** The Dune invocation for native tests, forcing a rerun unless [mode] is
    [Incremental]. [format] also builds all workspace targets and runs the
    formatting, lint, and self-hosting checks. *)

val run_native : mode:verification -> Progress.t -> string list -> unit
(** Run the build in the foreground with live progress, for at most 90 minutes
    and 64 MiB of output per stream, keep its logs, and raise
    [Logged_command.Failed] unless it succeeds. *)

(** {1 In the background} *)

type background = {
  pid : int;
  arguments : string list;
  base : string;
      (** The log path without its [.stdout.log] or [.stderr.log]. *)
  started : float;
  mutable status : Unix.process_status option;
      (** Set by whoever reaps the process. *)
}
(** A native build that runs while the proofs are checked. Its streams go to
    retained logs that {!follow_native} replays. *)

val start_background : mode:verification -> string list -> background

val follow_native : ?foreground:bool -> Progress.t -> background -> unit
(** Replay what the build has written so far, then follow it until it exits,
    reporting the build's own elapsed time. [foreground] shows the test log
    directory when the phase starts. Raise [Logged_command.Failed] with its logs
    unless it succeeds, or when it times out or exceeds the output limit. *)

val stop_background : background -> unit
(** Interrupt the build so that Dune stops its own children, then reap it,
    killing it after ten seconds. A reaped build is left alone. *)

val background_failure : background -> 'a
(** Raise [Logged_command.Failed] with the build's logs and an excerpt. *)
