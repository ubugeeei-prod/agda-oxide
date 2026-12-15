@@ portable

type decoded = private #{ scalar : int; width : int }
(** Malformed input returns scalar [-1] and consumes one byte. *)

val decode : string @ local -> offset:int -> decoded
[@@zero_alloc]
(** Decode one RFC 3629 scalar. Reject overlong encodings, surrogates, values
    above U+10FFFF, and truncated sequences. Invalid offsets raise
    Invalid_argument. *)

val decode_prefix : string @ local -> offset:int -> limit:int -> decoded
[@@zero_alloc]
(** Decode using only bytes before [limit]. A result with width zero needs more
    bytes to distinguish a scalar from malformed input. A lead that is already
    malformed or too long for the source still consumes one byte. Invalid
    offsets and limits raise Invalid_argument. *)

val is_space : int -> bool [@@zero_alloc]
val valid : string @ local -> bool [@@zero_alloc strict]

val valid_prefix_length : string @ local -> int
[@@zero_alloc strict]
(** Byte offset of the first malformed sequence, or the input length when every
    byte belongs to a valid scalar. *)

val prefix_length : string @ local -> limit:int -> int
[@@zero_alloc strict]
(** The longest prefix of at most [limit] bytes that does not end inside a
    scalar: the whole text when it fits, otherwise the limit moved back over
    continuation bytes. *)

val encode_into : bytes -> offset:int -> int -> int
[@@zero_alloc]
(** Write one validated scalar and return its byte width. Invalid scalars and
    insufficient ranges are rejected before changing output. *)
