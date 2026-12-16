(** The [ag2o/] extension in one language server session: its capabilities, its
    requests and commands, the edits waiting for the client, and the
    notifications that follow each published check. *)

type t

val create : unit -> t

val synthesis : t -> Synthesize.t
(** The checked hole fills of this session, for quick fixes and completion. *)

val capabilities : unit -> Json.t
(** [capabilities.experimental.ag2o]. *)

val commands : unit -> Json.t
(** The command names of [executeCommandProvider]. *)

val configure : t -> (string * Json.t) list -> unit
(** Read the client's capabilities: whether it applies edits and whether it
    declared the extension. *)

val configure_options : t -> Json.t option -> unit
(** Read the client's [initializationOptions]: the opt-in suggester's
    configuration under [ag2o.suggest]. *)

val configure_hints : t -> Json.t option -> unit
(** Read [ag2o.inlayHints] from [workspace/didChangeConfiguration] settings,
    which have the shape of [initializationOptions]. *)

val serves : string -> bool
(** Whether a request method belongs to the extension, including
    [workspace/executeCommand]. *)

val serve :
  ?provider:Suggest.provider @ local ->
  t ->
  Sync.t ->
  Sync.files option @ local ->
  Workspace.t ->
  method_:string ->
  id:Json.t ->
  Json_rpc.request ->
  Json.t list
(** Answer one request, or for an edit command ask the client to apply the edit;
    the answer then follows the client's reply. Malformed requests raise
    [Wire.Request_error]. *)

val response : t -> Json.t -> Json.t list option
(** The answer to the command waiting for this reply to [workspace/applyEdit],
    if the message is one; at most 16 commands wait. *)

val after_publish : t -> Workspace.t -> Json.t list -> Json.t list
(** Remember the diagnostics each message publishes, and for a client of the
    extension follow each versioned publication with [ag2o/didCheck]. *)

val standard_capabilities : unit -> (string * Json.t) list
(** The server capabilities of the standard requests the extension answers:
    references, rename, workspace symbols, inlay hints, and code lenses. *)
