@@ portable

type t
type position = private #{ line : int; character : int }

exception Resource_exhausted

val create : ?max_bytes:int -> ?max_lines:int -> Source.t -> t
val lines : t -> int

val position : t -> offset:int -> position
[@@zero_alloc]
(** Zero-based lines and UTF-16 units. Byte offsets inside a scalar or line
    ending clamp to its preceding position. Invalid offsets raise
    Invalid_argument. *)

val byte_offset : t -> line:int -> character:int -> int
[@@zero_alloc]
(** Reject out-of-range positions and positions splitting a surrogate pair. *)

val byte_offset_clamped : t -> line:int -> character:int -> int
[@@zero_alloc]
(** Clamp a column past the end of a line. Reject invalid lines, negative
    columns, and positions splitting a surrogate pair. *)

val byte_offset_prefix :
  Source.t -> max_bytes:int -> line:int -> character:int -> int option
(** Resolve with the same rules as [byte_offset_clamped], inspecting only the
    first [max_bytes] bytes. Return [None] when more bytes are needed, including
    lookahead to decide the width of a scalar or of a line ending. *)
