(** What each editor needs so that it runs [ag2o lsp]: the files to install, the
    managed blocks and settings members to merge into user configuration, and
    the extensions to register. A recipe only describes targets; the plan
    compares them with the files that exist. *)

type target =
  | Owned of { path : string; contents : string }
      (** A bundled file that setup owns entirely and replaces on update. *)
  | Generated of { path : string; contents : string }
      (** An owned file whose contents setup writes for this host, shown by
          [--print]. *)
  | Block of { path : string; comment : string; body : string }
      (** A managed block in a user file with this line comment prefix. *)
  | Member of { path : string; keys : string list; value : string }
      (** A member of a JSON settings file; [value] is rendered JSON. *)
  | Extension of { command : string; package : string; id : string }
      (** Install the package file through an editor's command line. *)

type recipe = {
  targets : target list;
  notes : string list;  (** Next steps after a successful setup. *)
  warnings : string list;  (** Existing configuration that may interfere. *)
}

type error =
  | Not_bundled of string
      (** This build carries no assets for the editor; the reason says so. *)

val needs_assets : Host_paths.editor -> bool
(** Whether the editor can be set up only from bundled assets: an editor without
    a built-in language client needs its extension. *)

val recipe :
  Host_paths.t ->
  server:string ->
  assets:(string * string) list ->
  commands:string list ->
  exists:(string -> bool) ->
  read:(string -> string option) ->
  Host_paths.editor ->
  (recipe, error) result
(** [assets] are the editor's bundled files by path below its asset directory.
    [commands] are the editor executables found on the search path. [exists]
    tells whether a file or directory exists and [read] gives a file's current
    text, to choose among an editor's alternative configuration files and to
    detect interfering configuration. *)

(** {1 Literals} *)

val lua_string : string -> string
val elisp_string : string -> string

val toml_string : string -> string
(** Quote a path for the configuration language, escaping backslashes and quotes
    so that Windows paths survive. *)
