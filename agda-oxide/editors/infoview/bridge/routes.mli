(** What the infoview's loopback server does with each request: serve the
    embedded page, open an authorized event stream, accept an authorized
    message, or refuse. Every request must name the server's own loopback
    address in [Host], and a browser's [Origin] and [Sec-Fetch-Site] must not be
    another site; the stream and messages also need the session's token. *)

type config = { port : int; token : string }

type t =
  | Respond of string  (** Send this complete response and close. *)
  | Events  (** Send [stream_head], then one event per message. *)
  | Message of { client : int; length : int }
      (** Read a body of [length] bytes from page [client], then send
          [accepted]. *)

val route : config -> Http.request -> t

val max_body : int
(** 1 MiB, the largest message a page may post. *)

val stream_head : string
val accepted : string

val refuse : int -> string
(** A plain response with the status: 408 for a slow client, 503 when the server
    is full, and so on. *)

val url : config -> string
(** [http://127.0.0.1:PORT/#token=TOKEN]: the page reads the token from the
    fragment, which browsers do not send to servers. *)

val content_security_policy : string
