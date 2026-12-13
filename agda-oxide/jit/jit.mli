@@ portable

type value = Bool of bool | Nat of int

val run : Check.t -> entry:int -> (value, Scalar.error) result
(** Return the exact scalar of a closed, checked entry. Natural functions share
    the AOT admission, decreasing-call and specialization limits. Both arms of
    every selector must be admissible. *)

type residual =
  | Constant of value
  | Select of { if_false : value; if_true : value }

type vector

val nonempty_vector : int iarray -> vector option
(** Validate the entire nonempty input and keep its head and length. *)

val nonempty_vector_of_string : string -> vector option
(** Read comma-separated decimal naturals with the same element bounds. *)

val specialize :
  ?vector:vector ->
  Check.t ->
  entry:int ->
  argument:bool option ->
  (residual, Scalar.error) result
(** Reduce a unary Boolean function at a known or symbolic index. The result may
    belong to a checked Boolean-indexed family of Nat and Bool. With a vector,
    specialize an admitted projection at its nonempty input. *)

val interpret : residual -> bool -> value [@@zero_alloc strict]

type session
type compiled

val session : Check.t -> session

val prepare :
  ?vector:vector -> session -> entry:int -> (compiled, Scalar.error) result
(** Cache up to sixteen entries per checked revision. Eviction preserves
    previously returned handles. Vector entries bind the checked projections to
    the supplied head and length. *)

val call : compiled -> bool -> value
[@@zero_alloc strict]
(** Return the checked result for this index, retaining its scalar tag. *)

val origin : compiled -> Check.t * int
(** The checked snapshot and declaration that this handle pins. *)
