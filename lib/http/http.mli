(** Bounded HTTP/1.1 messages for a local server: request heads, complete
    responses, and server-sent events. The caller owns the connection; this
    module only parses and renders bytes. *)

(** {1 Requests} *)

type request = {
  method_ : string;  (** As sent; methods are case-sensitive. *)
  path : string;  (** The target before [?], not decoded. *)
  query : string;  (** The target after [?], or [""]. *)
  headers : (string * string) list;
      (** Names in lowercase, values without surrounding blanks, in order. *)
}

type error =
  | Malformed of string  (** Not an HTTP/1.1 request head. *)
  | Too_large  (** The head exceeds [max_head_bytes] or [max_headers]. *)

val max_head_bytes : int
(** 8 KiB, including the blank line that ends the head. *)

val max_headers : int
(** 64 header fields. *)

val head_end : string -> int option
(** The length of the head at the start of the bytes, through the blank line
    that ends it, or [None] while it is incomplete. Bare LF line ends are
    accepted. *)

val parse_head : string -> (request, error) result
(** Parse one complete head, as [head_end] delimits it. Only [HTTP/1.1] and
    [HTTP/1.0] origin-form targets are accepted. Obsolete line folding, control
    characters and blanks in names are rejected. *)

val header : request -> string -> string option
(** The value of a header by its lowercase name. A repeated header has no single
    value and answers [None]. *)

val content_length : request -> (int, error) result
(** The body length: [0] without the header. A malformed or repeated length, or
    a [Transfer-Encoding], is [Malformed]. *)

val query_parameter : string -> string -> string option
(** The first value of a parameter in a query string, percent-decoded with [+]
    as a space. A malformed escape answers [None]. *)

(** {1 Responses} *)

val reason : int -> string
(** The reason phrase of a status code this server sends. *)

val response : status:int -> ?headers:(string * string) list -> string -> string
(** A complete response that closes the connection: status line, the given
    headers, [Content-Length], [Connection: close], and the body. Header names
    and values must not contain CR or LF; [Invalid_argument] otherwise. *)

val stream_head : ?headers:(string * string) list -> unit -> string
(** The head of a [200] [text/event-stream] response without a length. *)

val event : string -> string
(** One server-sent event carrying the data: each line of the data in its own
    [data:] field, then a blank line. CR, LF and CRLF all end a line, so a
    reader reassembles the data with LF line ends. *)

val comment : string -> string
(** A comment line that keeps a stream alive; readers ignore it. The text must
    not contain CR or LF. *)

(** {1 Secrets} *)

val equal_secret : string -> string -> bool
(** Compare a presented secret with the expected one in time that depends only
    on their lengths. *)
