(** Document synchronization: open, full-text and ranged changes, close, and
    watched import files, with the diagnostics published for each new snapshot.

    A local file opened with the host's [files] is checked with its imports,
    which prefer open documents over the files on disk, and its recorded
    dependencies decide which open documents an edit re-checks. Any other
    document is checked on its own. Each operation returns the
    [publishDiagnostics] notifications to send, in order. Malformed requests
    raise [Wire.Request_error]. *)

type t

type files = Document_imports.files = {
  includes : string list @@ global;
  read : string -> limit:int -> (Source.t option, Check.import_error) result
  @@ global;
  libraries : Owning_library.files option @@ global;
}

val create : Workspace.t -> t

val workspace : t -> Workspace.t
(** The workspace that owns the synchronized documents. *)

(** {1 Notifications} *)

type open_request = { uri : string; version : int; source : Source.t }

val parse_open : (string * Json.t) list -> open_request
(** Read a [didOpen] text document item; only the [agda] language is accepted. *)

val did_open : t -> files option @ local -> open_request -> Json.t list
(** Open the document, check it, and re-check the open documents that read its
    path. *)

val did_change :
  ?defer:bool ->
  t ->
  files option @ local ->
  (string * Json.t) list ->
  Json.t list
(** Apply at most 4096 full-text or ranged changes, within 64 MiB of edit work,
    to a newer version. A file whose text changed is checked again with its
    dependents; an unchanged one republishes its last report. With [defer] the
    check waits for [check_deferred] or the next change of the document made
    without [defer], and nothing is published now: a burst of changes is checked
    once, at its last version. A change without [defer] first publishes the
    other deferred documents. A rejected update closes the document and raises
    [Rejected_update] with diagnostics to clear the closed document and refresh
    its dependents. *)

val check_deferred : t -> files option @ local -> Json.t list
(** Check the documents with deferred changes, in the order they first changed,
    as [did_change] without [defer] would have, and publish their diagnostics at
    their current versions. Every other operation expects no deferred check:
    check them first. *)

exception
  Rejected_update of { uri : string; error : exn; diagnostics : Json.t list }

val did_change_watched_files :
  t -> files option @ local -> (string * Json.t) list -> Json.t list
(** Re-check the open documents that read an Agda file changed on disk and not
    open, from at most 4096 events naming at most 128 KiB of URIs. A changed,
    created or deleted [.agda-lib] file re-checks every checked local document
    when [files.libraries] resolves libraries. *)

val did_close : t -> files option @ local -> Workspace.document -> Json.t list
(** Close the document, clear its diagnostics, and re-check the open documents
    that read its path. *)

(** {1 Analysis} *)

val resolutions :
  t -> files option @ local -> Workspace.document -> Check.navigation
(** What the current check of the document resolved: with its imports for a
    local file checked with the host's files, else the standalone check. *)

val navigation : t -> files option @ local -> Workspace.document -> Navigation.t

val prove :
  t ->
  files option @ local ->
  Workspace.document ->
  (Prove.t, Check.diagnostic) result
(** Proof search with the same imports as the document's check. *)

val with_imports :
  t ->
  files option @ local ->
  Workspace.document ->
  (library:Check.library -> path:string -> rewind:(unit -> Check.loader) -> 'a) ->
  'a
(** Run repeated checks of sources in the document's place with the same library
    and imports as its check. Each call of [rewind] returns the loader with its
    lookup and byte allowances restored, for one complete check. A document that
    is not a local file, or that does not parse, has no imports. *)

(** {1 Locations} *)

val uri_for_path : t -> string -> string option
(** The client's URI for an open file at the normalized import path, or the
    encoded file URI when the file is closed. *)

val file_path : string -> string option
(** As [Document_imports.file_path]. *)

val file_uri : string -> string option
(** As [Document_imports.file_uri]. *)

(** {1 Goals}

    An editor check leaves the document's goals open to print their types and
    contexts. It is never published as a check: the diagnostics above still
    report every goal as an error. *)

val goals : t -> files option @ local -> Workspace.document -> Goals.t
(** The goals of the document's current version, with the same imports as its
    check, computed once per source and check. *)

val previous_goals : t -> Workspace.document -> Goals.t option
(** The goals computed before the document's current ones, while it stays open,
    for showing how each goal changed. *)

val goals_of_source :
  ?probe:int ->
  t ->
  files option @ local ->
  Workspace.document ->
  Source.t ->
  (Goals.t, Check.diagnostic) result
(** The goals of another source in the document's place, such as the document
    with a goal filled, or the error that stops it from parsing. [probe] is as
    for [Goals.collect]. *)

val search :
  t ->
  files option @ local ->
  Workspace.document ->
  (Prove.t, Check.diagnostic) result
(** Proof search over the document in an editor check with the same imports: a
    goal it does not solve stays open, so the others are still searched. *)
