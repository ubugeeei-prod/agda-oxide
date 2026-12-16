(** The host as [ag2o editor] sees it: the environment, files, the search path
    and editor processes, all performed through {!Cli_io}. *)

val variable : string -> string option
val entry : string -> Cli_io.entry

val files : Editor_setup.Setup_plan.files
(** Configuration files of at most 16 MiB, and existence checks. *)

val search_path : Editor_setup.Host_paths.t -> string -> string option
(** The executable that a command name runs from [PATH]. On Windows the [.exe],
    [.cmd] and [.bat] forms are tried. *)

val found_commands :
  Editor_setup.Host_paths.t ->
  Editor_setup.Host_paths.editor ->
  (string * string) list
(** The editor's commands on the search path, with the executable each runs. *)

val detected :
  Editor_setup.Host_paths.t -> Editor_setup.Host_paths.editor -> bool
(** Whether the editor's command or its configuration directory exists. *)

val server_path :
  Editor_setup.Host_paths.t -> server:string option -> (string, string) result
(** The executable editors should run: [server] when given, otherwise the
    running executable. A link on the search path that resolves to the running
    executable is preferred, because a package manager keeps it stable across
    upgrades that move the executable. *)

val process : string -> string list -> timeout:float -> Cli_io.process
(** A process with no input and a 1 MiB output limit. *)

val apply : Editor_setup.Setup_plan.change list -> (unit, string) result
(** Apply the changes in order and stop at the first failure. A replaced file is
    first copied to its backup path, and every write creates the missing
    directories. *)
