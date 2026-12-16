(** The opt-in language-model suggester over the [ag2o/] protocol:
    [ag2o/suggest] proposes fills for a goal and [ag2o/explain] explains a goal
    or the diagnostics at a position. Both are off until the client configures
    [initializationOptions.ag2o.suggest]. The host runs the provider through a
    borrowed {!Suggest.provider}; this module only builds requests, parses
    replies, and checks every suggested term with [Fill.check_texts]. Only
    checked suggestions become fills; an explanation is returned as unverified
    prose. *)

type t

val create : unit -> t

val configure : t -> Json.t option -> unit
(** Read [initializationOptions] once, at initialization. A malformed [suggest]
    member leaves the suggester off and is reported by each request. *)

val enabled : t -> bool

val suggest_method : string
(** ["ag2o/suggest"]. *)

val explain_method : string
(** ["ag2o/explain"]. *)

val suggest :
  t ->
  provider:Suggest.provider option @ local ->
  Sync.t ->
  Sync.files option @ local ->
  Workspace.document ->
  (string * Json.t) list ->
  Json.t
(** Ask the provider for terms at the goal around [position] and return the
    checked ones as fills with their edits, the refused ones with the checker's
    reasons, and any explanation marked unverified. A disabled suggester, a host
    without a provider, and a failed provider raise [Wire.Request_error] with
    [-32803]; a position outside every goal raises it with [-32602]. *)

val explain :
  t ->
  provider:Suggest.provider option @ local ->
  Sync.t ->
  Sync.files option @ local ->
  published:Json.t list ->
  Workspace.document ->
  (string * Json.t) list ->
  Json.t
(** Ask the provider to explain the goal or the [published] diagnostics at
    [position]. The answer is [{ text; verified: false }]. *)
