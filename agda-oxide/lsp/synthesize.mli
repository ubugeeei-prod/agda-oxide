(** Checked hole fills over the [ag2o/] protocol: the [ag2o/fills] request, the
    [ag2o.auto] and [ag2o.solveOne] commands, quick fixes, and completion items
    inside a goal. Every fill offered is text whose whole edited document
    [Fill.run] checked, with the document's imports, or, when a later
    declaration fails as it did before the fill, whose document up to the end of
    the goal's declaration checked ([scope] ["declaration"]). Results are cached
    by document snapshot and goal, so repeated requests at a goal cost nothing. *)

type t

val create : unit -> t

val forget : t -> uri:string -> unit
(** Drop the cached fills of a closed document. *)

val goal_at : Workspace.document -> offset:int -> Fill.goal option
(** The goal containing a byte offset or ending at it. *)

val with_checker :
  Sync.t ->
  Sync.files option @ local ->
  Workspace.document ->
  (Fill.checker -> 'a) ->
  'a
(** Run with a checker of sources in the document's place, with its imports and
    the workspace's step budget. *)

val rejections : Fill.rejection list -> Json.t
(** The proposals the checker refused, each with its reason. *)

val fills_method : string
(** ["ag2o/fills"]. *)

val commands : string list
(** [ag2o.auto] fills the goal with the cheapest checked fill. [ag2o.solveOne]
    fills it only when the bounded search found exactly one checked fill. *)

val fills :
  t ->
  Sync.t ->
  Sync.files option @ local ->
  Workspace.document ->
  (string * Json.t) list ->
  Json.t
(** The [ag2o/fills] result at the request's [position]: the goal's range, its
    checked fills cheapest first with their edits and [scope] (["document"], or
    ["declaration"] with [laterError] and [laterErrorLine]), the rejected
    proposals with the checker's reasons, and whether a budget stopped the
    search. Outside every goal, no goal and no fills. *)

val execute :
  t ->
  Sync.t ->
  Sync.files option @ local ->
  Workspace.t ->
  string ->
  Json.t option ->
  Workspace.document * Commands.outcome
(** Run [ag2o.auto] or [ag2o.solveOne] on the goal named by the single argument
    object, as for {!Commands.execute}. Without a fill to apply, raise
    [Wire.Request_error] with [-32803]. *)

val code_actions :
  t ->
  Sync.t ->
  Sync.files option @ local ->
  Workspace.document ->
  (string * Json.t) list ->
  Json.t list
(** Quick fixes ["Fill goal with …"] for the goal the requested range touches,
    at most five. A request the client sent on its own ([triggerKind] 2) only
    reads the cache, so moving the cursor never starts a search. *)

val completion :
  t ->
  Sync.t ->
  Sync.files option @ local ->
  Workspace.document ->
  (string * Json.t) list ->
  Json.t
(** Completion items replacing the goal around the position with each checked
    fill, or [null] outside every goal. *)
