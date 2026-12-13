@@ portable

(** A bounded command buffer for Cranelift's in-memory builder API. All values
    and function results currently have type I64. Builders have one owner. *)

type t
type func
type block
type value
type binary = Add | Sub | Mul | And | Or | Xor | Unsigned_mul_high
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
(** A block and its 0 to 64 parameters. The first block of a function is its
    entry and receives the function's arguments. A function holds at most 4096
    blocks. *)

(** {1 Instructions}

    Each instruction appends to an unterminated block. [jump], [branch], and
    [return] terminate it. Every block must be terminated before compiling. *)

val iconst : block -> int -> value
val binary : block -> binary -> value -> value -> value

val compare : block -> comparison -> value -> value -> value
(** One when the comparison holds and zero otherwise. *)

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
    result. Apply the same single-block limits as [unary]. *)

val unary_dump : t -> entry:func -> string
(** Return verified CLIF for the same unary module as [unary_object]. *)

type unary : value mod contended portable

val unary : t -> entry:func -> unary option
(** Compile a single I64 to I64 leaf of at most 16,384 command words. The only
    block must end in return and contain no calls. [None] means executable
    mapping is unavailable. Invalid programs raise [Error]. *)

val invoke_unary : unary -> int -> int
[@@zero_alloc strict]
(** Pass a sign-extended machine integer and keep the low [Sys.int_size] result
    bits. The caller owns any range check required by its language. *)

val code_size : unary -> int
(** Size in bytes of the executable body, excluding page rounding. *)
