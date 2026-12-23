(** Request fields and protocol values shared by every LSP handler.

    Readers raise [Request_error] with the JSON-RPC code of the failure, which
    the dispatcher turns into an error response. *)

exception Request_error of int * string
(** A JSON-RPC error code and its message. *)

(** {1 Reading requests} *)

val params : Json_rpc.request -> (string * Json.t) list
(** The parameter object of a request. *)

val document :
  Workspace.t ->
  (string * Json.t) list ->
  (string * Json.t) list * Workspace.document
(** The [textDocument] identifier object of the parameters and the open document
    it names. *)

val required : (string * Json.t) list -> string -> Json.t
(** A member of an object; a missing member is invalid. *)

val require_object : Json.t -> (string * Json.t) list
val text : Json.t -> string

val integer : Json.t -> int
(** An integer lexeme in the signed 32-bit range. *)

val position_offset : Workspace.document -> Json.t -> int
(** Resolve a UTF-16 position to a byte offset. Clamp columns past line ends,
    rejecting invalid lines and positions that split a surrogate pair. *)

val object_path :
  (string * Json.t) list -> string list -> (string * Json.t) list
(** The object reached by following member names, or no fields when a member is
    absent. *)

val invalid : string -> 'a
(** Raise invalid params, [-32602]. *)

val resource : unit -> 'a
(** Raise the exhausted request budget, [-32001]. *)

val failed : string -> 'a
(** Raise a failed request, [-32803], with its message cut as for
    {!bounded_text}. *)

val member_at : Json.t -> string list -> Json.t option
(** The value reached by following member names, if every one is present. *)

val command_target :
  Workspace.t -> Json.t option -> (string * Json.t) list * Workspace.document
(** The single argument object of a command and the open document it names. A
    closed document raises [Workspace.Closed_document]; a version other than its
    current one raises [Workspace.Stale_version]. *)

(** {1 Writing responses} *)

val object_ : (string * Json.t) list -> Json.t

val point : int -> int -> Json.t
(** A zero-based line and UTF-16 character position. *)

val range : Workspace.document -> int -> int -> Json.t
(** The range of [length] bytes from byte [start] of the document, in positions
    of the document's text. *)

val character_width : char -> int
(** The bytes of the UTF-8 character that starts with this byte. *)

val utf16_offsets : string -> int array
(** The UTF-16 offset of each byte offset of a text that starts a scalar, and of
    its end. *)

val text_edit :
  Workspace.document -> start:int -> length:int -> string -> Json.t
(** A [TextEdit] replacing [length] bytes from byte [start]. *)

val versioned_edits : Workspace.document -> Json.t list -> Json.t
(** A [TextDocumentEdit] of the document's current version. *)

val workspace_edit : Json.t list -> Json.t
(** A [WorkspaceEdit] of [versioned_edits]. *)

val diagnostic :
  Workspace.document ->
  severity:int ->
  start:int ->
  length:int ->
  string ->
  Json.t
(** A diagnostic over a byte range, with its message cut to 4 KiB without
    splitting a scalar. *)

val unplaced_error : string -> Json.t
(** An error placed at the start of the document because its range lies in
    another file or cannot be computed. *)

val publish : uri:string -> ?version:int -> Json.t list -> Json.t
(** The [textDocument/publishDiagnostics] notification. *)

val log : string -> Json.t
(** A [window/logMessage] error notification with its message cut as for
    {!diagnostic}. *)

val bounded_text : string -> string
(** A text cut to at most 4 KiB, never inside a UTF-8 scalar. *)
