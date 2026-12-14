@@ portable

type t
(** One immutable unary program. The native mapping, when present, stays live
    for the lifetime of the handle. *)

type kind = Natural | Boolean

val kind : Check.t -> entry:int -> (kind, Scalar.error) result
(** Whether an explicit unary entry returns a natural or a Boolean. Every call
    and object for a [Nat → Bool] entry returns 0 for [false] and 1 for [true]. *)

val default_arena : int
(** The arena size of a run when the caller names none, 1 MiB. *)

val maximum_arena : int
(** The largest arena, 1 GiB. An arena is a power of two of at least 16 bytes. *)

val uses_arena : Check.t -> entry:int -> (bool, Scalar.error) result
(** Whether the lowered program allocates, so its object takes an arena. *)

val prepare :
  ?native:bool -> ?arena:int -> Check.t -> entry:int -> (t, Scalar.error) result
(** Lower a checked, explicit Nat → Nat or Nat → Bool function once. Use the
    portable evaluator if executable mappings are unavailable or [native] is
    false. Closed unary definitions can supply a lambda or a partial
    application. Helpers accept up to 64 explicit natural arguments. A helper,
    including a recursive one, may also take explicit Booleans, return a Boolean
    and take irrelevant arguments. They are never read and loops do not carry
    them. Helpers may take small records, and loops carry their words. A
    non-recursive helper or a tail loop may return one. The checked [div-helper]
    and [mod-helper] builtins divide naturals, with at most eight runtime
    divisors. Exhaustive zero and successor cases share the visit limit across
    both arms. The entry may recurse on a structural predecessor or reach up to
    eight recursive helper applications across both arms of a split. Only
    selected calls spend fuel. Results can feed subsequent calls and arithmetic.
    A zero/successor recurrence may use its predecessor result in an expression.
    Each other argument must stay fixed, increase or decrease by the same step
    at every occurrence. The step can be a positive constant or another fixed
    argument, including zero. An increase checks the distance and terminal sum
    before evaluating the seed. A decrease stops at zero even if the total
    distance exceeds a machine word. With separate zero and one seeds, all other
    arguments must stay fixed. A step using only the older result takes floor(n
    / 2) steps from the seed selected by parity. A step using only the recent
    result starts at one for positive n. Using both results requires both seeds
    for n ≥ 2. The latter two forms take max(0, n − 1) steps. Seeds and the step
    may call earlier recursive helpers. Nested calls share the same eight call
    sites and runtime step limit. Loop state is limited to 63 arguments.
    Compilation failures are errors. *)

val call : t -> int -> (int, Scalar.error) result
(** Evaluate at a nonnegative runtime argument, in a fresh arena when the
    program allocates. Overflow on the selected path rejects the call, including
    overflow in a discarded argument. Exceeding 4,096 recursive steps in total
    per input returns [Scalar.Limit]. *)

val batch : t -> int array -> (int array, Scalar.error) result
(** Apply a prepared program to 1 to 4,096 natural inputs in order. Return fresh
    storage on success. Failure publishes no partial results. Keep the inputs
    unchanged during the call. *)

val object_code :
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
  ?arena:int ->
  max_bytes:int ->
  Check.t ->
  entry:int ->
  (string, Scalar.error) result
(** Verify and render the unary object computation, including its input guard. *)

val code_size : t -> int
(** Native body bytes, or zero for the portable evaluator. *)
