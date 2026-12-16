(** Compare an editor's recipe with the files that exist and decide every change
    that [ag2o editor setup], [update] and [uninstall] make. Planning reads
    through a callback and never writes, so a dry run shows exactly the changes
    that applying the plan performs. *)

type assets = { digest : string; files : (string * string) list }
(** The bundled editor files by path below [agda-oxide/editors], such as
    [neovim/plugin/agda.lua], and a digest of all of them. *)

type files = {
  read : string -> (string option, string) result;
      (** A file's bytes, [None] when it does not exist. *)
  exists : string -> bool;  (** Whether a file or directory exists. *)
}
(** The host files as planning sees them, for one call. *)

type change =
  | Write of {
      path : string;
      before : string option;
      after : string;
      backup : bool;
          (** Keep [before] at {!backup_path} before replacing the file. *)
    }
  | Delete of { path : string; before : string }
  | Prune of string  (** Remove the directory if it is empty. *)
  | Run of { command : string; arguments : string list }

type plan = {
  editor : Host_paths.editor;
  changes : change list;  (** In the order they must be applied. *)
  problems : string list;
      (** Reasons to refuse the whole plan. A plan with problems changes
          nothing. *)
  warnings : string list;
  notes : string list;
  snippets : (string * string) list;
      (** The configuration each target adds, by file, for [--print]. *)
}

val backup_path : string -> string

val setup :
  Host_paths.t ->
  server:string ->
  assets:assets ->
  commands:string list ->
  force:bool ->
  files ->
  Host_paths.editor ->
  plan
(** Install or update. Files and settings that the previous manifest records but
    the recipe no longer needs are removed. A file that exists, differs and was
    not installed by setup is a problem unless [force] holds, in which case it
    is backed up first. *)

val uninstall : Host_paths.t -> files -> Host_paths.editor -> plan
(** Undo what the manifest records: delete owned files, remove managed blocks
    and members, uninstall extensions and remove the manifest. *)

val installed :
  Host_paths.t ->
  files ->
  Host_paths.editor ->
  (Install_manifest.t option, string) result
(** The editor's manifest, if setup has run for it. *)

val editor_assets : assets -> Host_paths.editor -> (string * string) list
(** The files below the editor's asset directory, by relative path. *)

val bundled : assets -> Host_paths.editor -> bool
(** Whether this build can set the editor up. *)

val describe : ?shown:(string -> string) -> change -> string
(** One line: what the change does and to which path, as [shown] displays it. *)

val diff : before:string -> after:string -> string list
(** The changed lines of a file, as [-] and [+] lines between the unchanged
    lines they share at the start and at the end. *)
