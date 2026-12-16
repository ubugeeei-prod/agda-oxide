(** The [ag2o/] extension of [interaction_protocol.md]: the goals of a document,
    the infoview at a position, and the notification that a document version was
    checked. Malformed requests raise [Wire.Request_error]. *)

type location = Navigation.site -> Json.t option
(** The LSP [Location] of a declaration site, if the client can open it. *)

val goals :
  location:location @ local ->
  ?handles:string ->
  ?previous:Goals.t ->
  Goals.t ->
  Workspace.document ->
  Json.t
(** The [ag2o/goals] result: every interaction point of the document's current
    version in source order, with the editor check's types and contexts. A goal
    whose number had another type in [previous] carries that type. Printed names
    carry spans, located through [location]. *)

val infoview :
  location:location @ local ->
  ?handles:string ->
  result:Goals.t ->
  navigation:(unit -> Navigation.t) @ local ->
  published:Json.t list ->
  Workspace.document ->
  (string * Json.t) list ->
  Json.t
(** The [ag2o/infoview] result at the request's position: the goal containing
    it, the type of the resolved name at the cursor, the [published] diagnostics
    whose range contains it, and messages placed in other files. *)

val published : Json.t -> (string * Json.t option * Json.t list) option
(** The URI, version, and diagnostics of a [publishDiagnostics] notification. *)

val did_check : Workspace.t -> Json.t list -> Json.t list
(** The messages, each versioned [publishDiagnostics] followed by its
    [ag2o/didCheck] notification with the document's goal count. *)

val goal_id : Goals.goal -> string

val display :
  location:location @ local -> ?handle:string -> Goals.display -> Json.t
(** A [Display] with a span per printed name: its UTF-16 range in the text, its
    kind, and its declaration. *)

val display_text : string -> Json.t
(** A [Display] of plain text. *)

val document_edit :
  Workspace.document -> start:int -> length:int -> string -> Json.t
(** A versioned [WorkspaceEdit] replacing a byte range of the document's current
    version. *)

val explore :
  resolve:(int -> int -> Goals.t * location) @ local ->
  (string * Json.t) list ->
  Json.t
(** The [ag2o/explore] result for [{ term, action }]: the display the action
    gives for the handle's term, with handles again. [resolve] maps the handle's
    document number and version to that version's goals; it raises
    [Workspace.Stale_version] for another version. With [handles], the goals and
    infoview displays carry handles that start with that prefix. *)
