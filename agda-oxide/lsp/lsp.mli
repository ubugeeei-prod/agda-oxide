type t
(** A serial LSP session over the shared workspace. Incremental synchronization,
    versioned diagnostics, document and range formatting, flat document symbols,
    and checked proof actions use the same cached syntax. Proof actions require
    negotiated support for code-action literals and versioned document edits. *)

type files = {
  includes : string list @@ global;
  read : string -> limit:int -> (Source.t option, Check.import_error) result
  @@ global;
  libraries : Owning_library.files option @@ global;
}
(** Import search for local documents: the [--include] directories in order, a
    reader for absolute candidate paths, and the reads that find each module's
    owning [.agda-lib] file, as [Document_imports.files] describes. *)

val create : ?workspace:Workspace.t -> unit -> t
(** A session that has not been initialized. Without [workspace], it owns a new
    one. *)

val run :
  ?files:files @ local ->
  ?provider:Suggest.provider @ local ->
  ?ready:(unit -> bool) @ local ->
  t ->
  next:(unit -> string option) @ local ->
  send:(string -> unit) @ local ->
  int
(** Run a session over complete JSON bodies. The caller supplies framing and
    I/O. EOF without an exit notification returns status 1. An already exited
    session returns its recorded status without calling either callback. The
    optional file reader is scoped to this run. Paths are absolute and [None]
    means only that the candidate is absent. [provider] runs the opt-in
    suggestion provider a client configures; without it, suggestion requests
    fail.

    [ready] tells whether [next] has input waiting. With it, the session reads
    waiting messages ahead (see {!Schedule}): a document change directly
    followed by another queued change is applied without a check, so a burst of
    typing is checked and published once, at its last version, and a request
    cancelled while it waited is answered with [RequestCancelled] (-32800).
    Every other message is handled after the deferred checks, in order. *)

(** {1 Single messages} *)

type step = { messages : Json.t list; exit_code : int option }
(** The messages to send, in order, and the exit status once the session has
    exited. *)

val receive :
  ?files:files @ local ->
  ?provider:Suggest.provider @ local ->
  ?defer:bool ->
  t ->
  string ->
  step
(** Handle one JSON body. Malformed or oversized JSON is answered with a
    protocol error. *)

val handle :
  ?files:files @ local ->
  ?provider:Suggest.provider @ local ->
  ?defer:bool ->
  t ->
  Json.t ->
  step
(** Handle one message with the host's file reader scoped to this call. Supply
    the same file view on initialization and subsequent calls to enable watched
    imports. An exited session returns its recorded status.

    A host that knows another [textDocument/didChange] is already waiting passes
    [defer] with a change: it is applied without a check, and the next message
    handled without [defer] first checks and publishes the deferred documents.
    [defer] has no effect on any other message. *)

val encode : Json.t -> string
(** Encode one outgoing message, substituting a protocol error when the original
    response exceeds the JSON rendering budget. *)
