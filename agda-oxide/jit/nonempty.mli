@@ portable

type t

val of_naturals : int iarray -> t option

val of_decimal_list : string -> t option
(** Check every element and retain the head and length of the nonempty input. *)

type plan

val compile : Check.t -> entry:int -> plan
(** Check both result leaves and the successor-indexed constructor layout.
    Raises [Scalar.Refused] for unsupported terms or exhausted visits. *)

val select : plan -> t -> bool -> int
