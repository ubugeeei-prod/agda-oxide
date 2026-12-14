@@ portable

type t
(** A lowered, loop-free computation with a zero-argument entry. *)

type result_kind = Bool_result | Nat_result | Nat_function | Bool_function

type object_file = { bytes : string; result_kind : result_kind; arena : int }
(** [arena] is the byte size of the arena the entry takes, or 0 when it exports
    [agx_entry_nat] or [agx_entry]. *)

type error = Scalar.error =
  | Unsupported_entry of string
  | Limit of string
  | Backend_error of string

val lower : Check.t -> entry:int -> (t, error) result
(** Admit a checked entry through the bounded Bool or Nat lowering. *)

val dump : t -> (string, error) result
(** Verify the same computation and return a human-readable CLIF dump. *)

val object_code : max_bytes:int -> t -> (string, error) result
(** Emit a verified host object that exports [agx_entry], a function with no
    arguments and an I64 result. Booleans return zero or one. *)

val object_file : max_bytes:int -> t -> (object_file, error) result
(** Emit the same object together with the kind of its result. *)
