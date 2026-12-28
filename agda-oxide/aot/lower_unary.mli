@@ portable

type object_file = { bytes : string; arena : int }

val object_file :
  front_end:Nat_jit.front_end ->
  ?arena:int ->
  max_bytes:int ->
  Check.t ->
  entry:int ->
  (object_file, Scalar.error) result
(** Emit a host object and its arena requirement from one lowered plan. [arena]
    is the requested capacity for [agx_entry_data], or zero for [agx_entry_nat]. *)

val object_code :
  front_end:Nat_jit.front_end ->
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
  front_end:Nat_jit.front_end ->
  ?arena:int ->
  max_bytes:int ->
  Check.t ->
  entry:int ->
  (string, Scalar.error) result
(** Verify and render the unary object computation, including its input guard. *)
