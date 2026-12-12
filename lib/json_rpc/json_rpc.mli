(** {1 Framing} *)

val read_length : ?max_bytes:int -> (unit -> char) -> int option
(** Read only the header through the supplied byte reader, which raises
    [End_of_file] at EOF. Bound headers to 8 KiB / 32 fields and the advertised
    body to 16 MiB by default. Return [None] only at a clean frame boundary. *)

val frame_header : ?max_bytes:int -> int -> string
(** Format a CRLF header for a body length in bytes, subject to the body limit. *)

exception Framing_error of string
(** A malformed, truncated, or oversized header, or a body length over the
    limit. A stream cannot recover from a framing error. *)

(** {1 Messages} *)

type request = { id : Json.t option; method_ : string; params : Json.t option }
(** A request, or a notification when [id] is [None]. *)

val request : Json.t -> request
(** Decode one request object, retaining IDs exactly. Duplicate [jsonrpc], [id],
    [method] or [params] fields raise [Invalid_request]. The [jsonrpc] lookup
    enforces the [Json.object_member] field limit before checking the remaining
    fields. This does not dispatch batches or interpret responses. *)

exception Invalid_request
(** The value is not a JSON-RPC 2.0 request object. *)

val response : id:Json.t -> Json.t -> Json.t
(** A successful response carrying a result. *)

val error : id:Json.t -> code:int -> string -> Json.t
(** An error response with a code and message. *)

val call : id:Json.t -> method_:string -> Json.t -> Json.t
(** A request to the peer with structured parameters: an object or an array. *)

val notification : method_:string -> Json.t -> Json.t
(** A notification with structured parameters: an object or an array. *)
