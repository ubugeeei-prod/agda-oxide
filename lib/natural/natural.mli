@@ portable

(** Arbitrary-precision naturals up to {!max_bytes} bytes. Each value owns an
    immutable canonical encoding, so equal numbers have equal representations
    and structural equality, hashing and copying agree with numeric equality.
    Arithmetic is exact within the bound and reports a result beyond it. *)

type t : immutable_data

val max_bytes : int
(** The largest magnitude has this many bytes: [2 ^ (8 * max_bytes) - 1].
    Schoolbook multiplication and division are quadratic in the byte length, so
    this bound also bounds their work. *)

val of_int : int -> t
(** Raises [Invalid_argument] for a negative input. *)

val to_int : t -> int option
(** [None] exactly when the value exceeds [max_int]. *)

val of_digits : radix:int -> string -> t option
(** Digits in radix 2 to 16, optionally separated by single underscores. Returns
    [None] for malformed input or a value beyond the bound. *)

val to_string : t -> string
(** Decimal digits without leading zeros. *)

val compare : t -> t -> int [@@zero_alloc strict]
val add : t -> t -> t option

val mul : t -> t -> t option
(** Addition and multiplication return [None] when the result exceeds the bound. *)

val sub : t -> t -> t
(** Subtraction saturates at zero. *)

val div_mod : t -> t -> (t * t) option
(** Returns [None] exactly for a zero divisor. *)

val of_word : high:int -> low:int -> t
(** Two unsigned 32-bit halves. Raises [Invalid_argument] outside that range. *)

val low_word : t -> int * int
(** The low 64 bits, as two unsigned 32-bit halves on 64-bit hosts. *)
