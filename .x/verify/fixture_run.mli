(** Ag2o runs of owned fixtures for the fixture tests. *)

val run : ag2o:string -> string list -> Exec.result
(** Run ag2o, resolved against the current directory, with the arguments. The
    run is bounded by [timeout] seconds and 1 MiB of captured output per stream. *)

val timeout : float
(** Sixty seconds, for runaway checks. *)

val plain_diagnostics : string list
(** The options for one-line, uncolored diagnostics. *)

val exit_code : Exec.result -> (int, string) result
(** The exit code of a finished run, or why it did not finish:
    ["timed out after 60 s"] or ["stopped by signal N"]. *)

val without_prefix : prefix:string -> string -> string
(** Remove every occurrence of [prefix], scanning left to right, such as the
    sandbox root before the fixture paths in diagnostics. An empty prefix leaves
    the text unchanged. *)
