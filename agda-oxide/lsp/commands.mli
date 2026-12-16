(** Agda's interaction commands at a goal, executed through
    [workspace/executeCommand] as [interaction_protocol.md] specifies. Each
    command checks the document with the goal changed, in the same import
    context, and never changes the document itself. *)

val names : string list
(** The commands served, in the order they are advertised. *)

val edits : string list
(** The commands whose outcome is an edit. *)

type outcome =
  | Display of Goals.display  (** Text to show, such as a type. *)
  | Edit of { start : int; length : int; text : string }
      (** Replace the goal's byte range of the checked version. *)

val execute :
  Sync.t ->
  Sync.files option @ local ->
  Workspace.t ->
  string ->
  Json.t option ->
  Workspace.document * outcome
(** Run a command on the goal named by its single argument object. A version
    other than the document's current one raises [Workspace.Stale_version]; an
    unknown goal or malformed argument raises [Wire.Request_error] with
    [-32602]; a rejected expression or a goal the check did not reach raises it
    with [-32803] and the checker's message. *)
