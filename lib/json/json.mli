@@ portable

(** A JSON value. Number lexemes retain their exact spelling, including integers
    beyond the machine range. Object member order and duplicate names are
    preserved. *)
type t = private
  | Null
  | Bool of bool
  | Number of string
  | String of string
  | Array of t list
  | Object of (string * t) list

val parse : ?max_bytes:int -> ?max_nodes:int -> ?max_depth:int -> string -> t
(** Strict RFC 8259 syntax and UTF-8. Unpaired escaped surrogates are rejected.
    Raise [Error] for malformed input and [Resource_exhausted] past a limit. *)

val render : ?max_bytes:int -> ?max_nodes:int -> ?max_depth:int -> t -> string
(** Invalid UTF-8 strings are rejected. Input and output limits are independent.
    Raise [Error] for an invalid string and [Resource_exhausted] past a limit. *)

(** {1 Construction} *)

val null : t
val bool : bool -> t
val int : int -> t
val string : string -> t
val array : t list -> t
val object_ : (string * t) list -> t

(** {1 Inspection} *)

val member : ?max_fields:int -> t -> string -> t option
(** Reject duplicate occurrences of the requested, decoded name. Protocol
    consumers must not silently choose between conflicting field values. A value
    other than an object has no members. *)

val object_member : ?max_fields:int -> (string * t) list -> string -> t option
(** Apply the same lookup and bounds to fields already decoded as an object. *)

val integer : t -> int option
(** Only integer lexemes in the machine range are accepted; no rounding. *)

(** {1 Failures}

    Negative limits raise [Invalid_argument]. *)

type error = { offset : int; message : string }

exception Error of error
(** When parsing, [offset] is a zero-based byte offset in the input document.
    When rendering, it is the zero-based byte offset of the first malformed
    UTF-8 sequence in the offending key or string value, before escaping. *)

exception Resource_exhausted
(** A byte, value, depth, or field limit was reached. The input may be
    well-formed. *)

exception Duplicate_member of string
(** A looked-up name occurs more than once in the object. *)
