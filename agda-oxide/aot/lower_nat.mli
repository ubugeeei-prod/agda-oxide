@@ portable

type t
(** A checked, loop-free native computation of a bounded natural. *)

type error =
  | Unsupported of string
  | Out_of_range
  | Resource_limit
  | Backend_error of string

val lower : Check.t -> entry:int -> (t, error) result
(** Lower a closed builtin Nat definition, including arithmetic and saturated
    calls to earlier first-order Nat functions. Calls specialize exhaustive
    zero/successor splits on known operands. Across a chain of self calls, the
    tuple must decrease lexicographically or one fixed argument must always
    decrease. Every emitted intermediate must fit in [0, max_int]. Admission and
    specialization each allow 256 visits. The builder holds at most 8,192 words. *)

val object_code : t -> (string, error) result
(** Emit a verified host object exporting the zero-argument I64 [agx_entry]. *)

val dump : t -> (string, error) result
(** Produce a human-readable CLIF dump using the pinned Cranelift writer. *)
