@@ portable

type t
(** One immutable unary program. The native mapping, when present, stays live
    for the lifetime of the handle. *)

val prepare : ?native:bool -> Check.t -> entry:int -> (t, Scalar.error) result
(** Lower a checked, explicit Nat → Nat function once. Use the portable
    evaluator if executable mappings are unavailable or [native] is false.
    Helpers accept up to 64 explicit natural arguments. Exhaustive zero and
    successor cases share the visit limit across both arms. Compilation failures
    are errors. *)

val call : t -> int -> (int, Scalar.error) result
(** Evaluate at a nonnegative runtime argument. Overflow on the selected path
    rejects the call, including overflow in a discarded argument. *)

val code_size : t -> int
(** Native body bytes, or zero for the portable evaluator. *)
