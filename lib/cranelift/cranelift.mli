@@ portable

(** A bounded command buffer for Cranelift's in-memory builder API. All values
    and function results currently have type I64. Builders have one owner. *)

type t
type func
type block
type value

type binary =
  | Add
  | Sub
  | Mul
  | And
  | Or
  | Xor
  | Unsigned_mul_high
  | Unsigned_div
      (** Total unsigned division. A zero divisor gives zero. A divisor other
          than a nonzero constant uses a longer sequence without a trap site. *)
  | Unsigned_rem
      (** Total unsigned remainder. A zero divisor returns the dividend. *)
  | Natural_div
      (** The quotient of a dividend below 2[{^62}] by a divisor from 1 to
          2[{^62}], computed from a floating estimate. Other operands give an
          unspecified word. No operand traps. *)
  | Natural_rem  (** The remainder for the same operands as [Natural_div]. *)

type comparison = Equal | Not_equal | Signed_less | Unsigned_less

exception Error of string
(** A builder limit was reached, an operand belongs to another function or
    module, an arity does not match, or the backend rejected the module. *)

val create : ?max_words:int -> unit -> t
(** A builder whose commands fit in [max_words] words, between 4 and the default
    of 1,000,000. *)

val declare : t -> parameters:int -> func
(** A function of 0 to 64 parameters. A builder holds at most 4096 functions. *)

val block : func -> parameters:int -> block * value array
(** A block and its 0 to 65 parameters. The first block of a function is its
    entry and its parameters match the function's arguments. A function holds at
    most 4096 blocks. *)

(** {1 Instructions}

    Each instruction appends to an unterminated block. [jump], [branch], and
    [return] terminate it. Every block must be terminated before compiling. *)

val iconst : block -> int -> value
val binary : block -> binary -> value -> value -> value

val compare : block -> comparison -> value -> value -> value
(** One when the comparison holds and zero otherwise. *)

val select : block -> value -> yes:value -> no:value -> value
(** Select [yes] for a nonzero condition and [no] for zero. Both operands are
    already defined in the function. *)

val load : block -> arena:value -> value -> value
(** The word at [offset] in the arena (decision 1338). [arena] must be the
    entry's second parameter. The bridge masks the offset to an aligned word
    inside the arena, so a load never leaves it, whatever the offset. *)

val store : block -> arena:value -> condition:value -> value -> value -> unit
(** [store block ~arena ~condition offset stored] writes [stored] at the masked
    [offset] when [condition] is nonzero and at the scratch word at offset 0
    otherwise. An arm that a branch-free split does not select therefore writes
    only the scratch word. *)

val call : block -> func -> value array -> value
val jump : block -> block -> value array -> unit

val branch : block -> value -> yes:block -> no:block -> unit
(** Continue at [yes] when the value is nonzero. Both targets take no
    parameters. *)

val return : block -> value -> unit

(** {1 Compilation}

    [object_code] and [dump] expect a zero-argument entry. *)

val object_code : t -> entry:func -> string
(** Compile the same module to a host object exporting [agx_entry]. The result
    is binary object data, never textual or serialized intermediate code. *)

val dump : t -> entry:func -> string
(** A human-readable CLIF dump of all verified functions for inspection and
    snapshot review. The pinned Cranelift writer controls formatting and retains
    the host calling convention. Use the in-memory builder for integrations and
    production compilation. Raises [Error] if verification fails or the output
    exceeds 1 MiB. *)

val unary_object : t -> entry:func -> string
(** Emit a host object exporting [agx_entry_nat] with one I64 input and one I64
    result. Apply the same command and control-flow limits as [unary]. *)

val unary_dump : t -> entry:func -> string
(** Return verified CLIF for the same unary module as [unary_object]. *)

val arena_object : t -> entry:func -> bytes:int -> string
(** Emit [int64_t agx_entry_data(int64_t n, uint8_t *arena)] for an entry with
    two parameters. The caller supplies an 8-byte aligned arena of [bytes]
    bytes, a power of two from 16 to 2[{^30}]. *)

val arena_dump : t -> entry:func -> bytes:int -> string
(** Verified CLIF for the same function as [arena_object]. *)

type unary : value mod contended portable

val unary : t -> entry:func -> unary option
(** Compile one call-free I64 to I64 function of at most 16,384 command words
    and 2,048 values. Accept a single block ending in return or a loop in this
    exact order.

    - Start jumps to the header with a local constant fuel of 1 to 4,096
      followed by any state arguments.
    - Header branches to the body or exit on
      [And keep (Not_equal fuel (iconst 0))], built in the header.
    - Body jumps to the header with [Sub fuel (iconst 1)], built in the body,
      followed by the updated state.
    - Exit returns one value or branches to two final blocks in order. Each
      final block returns one value. Only start and header take parameters.

    [None] means executable mapping is unavailable. Verification failures raise
    [Error]. *)

val invoke_unary : unary -> int -> int
[@@zero_alloc strict]
(** Pass a sign-extended machine integer and keep the low [Sys.int_size] result
    bits. The caller owns any range check required by its language. *)

type arena =
  (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t

val arena_unary : t -> entry:func -> bytes:int -> unary option
(** Map an arena entry of [bytes] bytes as for [unary]. Only [invoke_arena]
    calls it. *)

val invoke_arena : unary -> int -> arena -> int
[@@zero_alloc strict]
(** Call an arena entry with a caller-owned arena. Return −4 without running the
    code if the handle has no arena or the buffer is smaller than it. *)

val code_size : unary -> int
(** Size in bytes of the executable body, excluding page rounding. *)
