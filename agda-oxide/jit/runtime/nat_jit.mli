@@ portable

type t
(** One immutable unary program. The native mapping, when present, stays live
    for the lifetime of the handle. *)

type kind = Natural | Boolean

val kind : Check.t -> entry:int -> (kind, Scalar.error) result
(** Whether an explicit unary entry returns a natural or a Boolean. The
    signature and its endpoints may name transparent aliases. Every call and
    object for a [Nat → Bool] entry returns 0 for [false] and 1 for [true]. *)

val default_arena : int
(** The arena size of a run when the caller names none, 1 MiB. *)

val maximum_arena : int
(** The largest arena, 1 GiB. An arena is a power of two of at least 16 bytes. *)

(** {1 Front ends} *)

(** The plan a front end produces: registers, checked arithmetic, splits, arena
    cells and tail loops with their shared fuel. The portable evaluator and the
    Cranelift emitter run the same plan whichever front end built it. *)
module Plan : sig
  type operand = Input | Literal of int | Register of int

  (** [Plus] and [Times] are checked. [Minus] truncates at zero. [Difference],
      [Index_sum] and [Bounded_product] are unchecked and fit on the selected
      path. [Capped_product] saturates. [Quotient] and [Remainder] divide by the
      successor of their right operand. [Equal] and [Less] give 0 or 1. *)
  type arithmetic =
    | Plus
    | Minus
    | Difference
    | Index_sum
    | Times
    | Bounded_product
    | Capped_product
    | Bit_and
    | Quotient
    | Remainder
    | Equal
    | Less

  (** [Repeat] writes the next loop state above the current one and yields the
      repeat marker -1. [Split] runs [zero] when its test is 0. [Allocate]
      writes a cell with the header [tag] and returns its byte offset. [Load]
      reads word [index] of a cell, the header at 0. *)
  type instruction =
    | Binary of { dst : int; op : arithmetic; left : operand; right : operand }
    | Repeat of { dst : int; base : int; args : operand array }
    | Split of { dst : int; test : operand; zero : block; successor : block }
    | Allocate of { dst : int; tag : int; fields : operand array }
    | Load of { dst : int; cell : operand; index : int }

  and block = { steps : instruction array; output : operand }

  (** A loop runs when [setup] yields a nonzero word, with its state at [base].
      Its body repeats while it yields -1. The result, or 0 for an inactive
      loop, goes to the slot of [resume] before its code runs. *)
  type code =
    | Straight of block
    | Loop of {
        setup : block;
        base : int;
        initial : operand array;
        body : code;
        resume : (int * code) option;
      }

  type t = { slots : int; code : code; heap : bool }
  (** [heap] is set when the code allocates or loads. *)
end

type front_end = Check.t -> entry:int -> (Plan.t, Scalar.error) result
(** Lower a checked entry to a plan, as [Nat_erased.front_end] does from the
    erased IR. *)

val uses_arena :
  front_end:front_end -> Check.t -> entry:int -> (bool, Scalar.error) result
(** Whether the lowered program allocates, so its object takes an arena. *)

val prepare :
  front_end:front_end ->
  ?native:bool ->
  ?arena:int ->
  Check.t ->
  entry:int ->
  (t, Scalar.error) result
(** Lower a checked, explicit Nat → Nat or Nat → Bool function once through
    [front_end]. Use the portable evaluator if executable mappings are
    unavailable or [native] is false. Lowering and compilation failures are
    errors. *)

val call : t -> int -> (int, Scalar.error) result
(** Evaluate at a nonnegative runtime argument, in a fresh arena when the
    program allocates. Overflow on the selected path rejects the call, including
    overflow in a discarded argument. Exceeding 4,096 recursive steps in total
    per input returns [Scalar.Limit]. *)

val batch : t -> int array -> (int array, Scalar.error) result
(** Apply a prepared program to 1 to 4,096 natural inputs in order. Return fresh
    storage on success. Failure publishes no partial results. Keep the inputs
    unchanged during the call. *)

type object_file = { bytes : string; arena : int }

val object_file :
  front_end:front_end ->
  ?arena:int ->
  max_bytes:int ->
  Check.t ->
  entry:int ->
  (object_file, Scalar.error) result
(** Emit a host object and its arena requirement from one lowered plan. [arena]
    is the requested capacity for [agx_entry_data], or zero for [agx_entry_nat]. *)

val object_code :
  front_end:front_end ->
  ?arena:int ->
  max_bytes:int ->
  Check.t ->
  entry:int ->
  (string, Scalar.error) result
(** Emit the same computation as a host object without creating an executable
    mapping. [agx_entry_nat] takes one I64 and returns an I64. A program that
    allocates exports [agx_entry_data] instead, which also takes an 8-byte
    aligned arena of [arena] bytes. An invalid input or an overflowing
    intermediate on the selected path returns -1. Exceeding the recursion budget
    returns -2, and exhausting the arena returns -3. *)

val dump :
  front_end:front_end ->
  ?arena:int ->
  max_bytes:int ->
  Check.t ->
  entry:int ->
  (string, Scalar.error) result
(** Verify and render the unary object computation, including its input guard. *)

val code_size : t -> int
(** Native body bytes, or zero for the portable evaluator. *)
