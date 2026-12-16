(** The messages a serial session has read but not yet handled.

    A host that can tell whether more input is waiting reads it ahead into this
    queue. Consecutive document changes then share one check, at the last of
    their versions, and a request that the client cancels while it waits is
    answered without doing its work. Each message is still handled once, in the
    order it arrived. *)

type t

val create : ?max_messages:int -> ?max_bytes:int -> unit -> t
(** An empty queue holding at most [max_messages] bodies (1024 by default) of at
    most [max_bytes] in all (64 MiB by default). *)

val has_room : t -> bool
(** Whether another body can be read ahead. A full queue is handled before more
    input is read. *)

val is_empty : t -> bool

val push : t -> string -> unit
(** Queue one complete JSON body. A [$/cancelRequest] notification marks a
    queued request with its id as cancelled; it stays queued itself. A body that
    does not parse is kept for the session to reject in order. *)

type next =
  | Message of { body : string; value : Json.t option; defer : bool }
      (** The body, its JSON when it parses, and whether it is a
          [textDocument/didChange] notification directly followed by another
          one, whose check can wait for the later change. *)
  | Cancelled of Json.t
      (** A request cancelled before it was handled, by its id. *)

val pop : t -> next option
(** The oldest queued message. *)

val is_change : Json.t -> bool
(** Whether the message is a [textDocument/didChange] notification. *)

val is_change_body : string -> bool
(** Whether the body parses to a [textDocument/didChange] notification. *)

val cancelled_code : int
(** [RequestCancelled], -32800. *)
