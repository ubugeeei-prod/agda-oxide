(** [ag2o editor]: install, update, inspect and remove the editor integration,
    wired to the running [ag2o] executable. Every host operation goes through
    {!Cli_io}. *)

val usage : string

val run : string array -> int
(** Run the subcommand and options that follow [ag2o editor]. Raise [Arg.Bad]
    with the usage for a malformed request. The status is 0 on success, 1 when
    an editor could not be set up or the doctor found a problem, and 4 when a
    file or editor command failed. *)
