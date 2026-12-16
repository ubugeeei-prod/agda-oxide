(** The record that [ag2o editor setup] keeps of what it installed for one
    editor, so that [update], [status] and [uninstall] touch exactly those
    files. The format is line-oriented text with tab-separated fields. *)

type entry =
  | File of string  (** A file that setup owns entirely. *)
  | Block of { path : string; comment : string }
      (** A managed block in a user file, with its line comment prefix. *)
  | Member of { path : string; keys : string list }
      (** A JSON member in a user settings file. *)
  | Extension of { command : string; id : string }
      (** An extension installed through an editor's command line. *)

type t = {
  editor : Host_paths.editor;
  assets : string;  (** The digest of the assets that were installed. *)
  server : string;  (** The [ag2o] executable the editor runs. *)
  entries : entry list;
}

val render : t -> string

val parse : string -> (t, string) result
(** Read a rendered manifest. Unknown entry kinds are rejected, so a manifest
    from a newer format is never half-understood. *)
