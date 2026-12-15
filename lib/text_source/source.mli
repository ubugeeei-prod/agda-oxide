@@ portable

type t : immutable_data
(** Immutable, byte-addressed source snapshots. No UTF-8 validity is assumed. *)

type error = Invalid_range | Too_large

val of_string : string -> t [@@zero_alloc strict]
val bytes : t -> string [@@zero_alloc strict]
val length : t -> int [@@zero_alloc strict]
val byte : t -> int -> char [@@zero_alloc]

val slice : t -> start:int -> length:int -> string option
(** Return a copied slice, or [None] for an invalid half-open byte range. *)

val equal_slice :
  t @ local -> start:int -> t @ local -> other_start:int -> length:int -> bool
[@@zero_alloc strict]
(** Compare borrowed byte ranges without copying or heap allocation. *)

val common_prefix :
  t @ local -> start:int -> t @ local -> other_start:int -> length:int -> int
[@@zero_alloc strict]
(** Count the leading bytes shared by two borrowed ranges, or return [-1] when
    either range is invalid. *)

val replace :
  t -> start:int -> removed:int -> inserted:string -> (t, error) result
(** Replace a byte range. Old snapshots remain valid. A no-op reuses its input.
    The initial flat representation copies O(source size) bytes for an edit. *)
