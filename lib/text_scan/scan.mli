@@ portable

val scalar : string @ local -> char -> start:int -> length:int -> int
[@@zero_alloc]
(** Byte search primitives with identical half-open range semantics. Return the
    absolute index of the first match, or the range end on a miss. *)

val swar : string @ local -> char -> start:int -> length:int -> int
[@@zero_alloc]
(** Scan eight byte lanes per word, then locate the first exact match. *)

val either : string @ local -> char -> char -> start:int -> length:int -> int
[@@zero_alloc]
(** Find the first of two bytes with the same semantics as [swar]. *)

val printable_ascii :
  string @ local -> start:int -> stop:int -> first:char -> second:char -> int
[@@zero_alloc]
(** Return the first position outside printable ASCII or matching either
    delimiter, within [start, stop). Return [stop] when the range matches. *)

val contains : string @ local -> string -> bool
[@@zero_alloc]
(** [contains text fragment]: whether the bytes of [fragment] occur in [text].
    Every text contains the empty fragment. *)
