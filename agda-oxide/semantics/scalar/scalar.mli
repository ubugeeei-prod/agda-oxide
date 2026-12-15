@@ portable

type kind = Bool_result | Nat_result

type error =
  | Unsupported_entry of string
  | Limit of string
  | Backend_error of string

val kind : Check.t -> entry:int -> (kind, error) result
val visit_limit : error
val out_of_range : error

type refusal = Unsupported of string | Resource_limit

exception Refused of refusal

val definition : Check.t -> int -> Term.term * Term.definition @ shared
val earlier : owner:int -> int -> unit
val unsupported : string -> 'a

type natural = private { datatype : int; zero : int; suc : int }
type boolean = private { datatype : int; false_ : int; true_ : int }

val natural_layout : Check.t -> int -> natural
val boolean_layout : Check.t -> int -> boolean

type arithmetic = Plus | Minus | Times

val explicit : Term.binder -> bool

val arithmetic : Check.t -> int -> int -> arithmetic
(** The checked builtin for the given natural datatype and callee. *)

val natural_function :
  Check.t -> datatype:int -> arity:int -> int -> Term.tree @ shared
(** A checked function with one to 64 explicit relevant arguments and a result
    all of the given natural datatype. The caller validates the datatype with
    [natural_layout] and admits the case tree separately. *)

val natural_body : Check.t -> int -> int * Term.term @ shared
(** A closed body with its result type id. The caller checks this id against the
    admitted natural datatype. *)

module type Code = sig @@ portable
  type t
  type value

  val literal : t -> int -> value
  val binary : t -> arithmetic -> magnitude:int -> value -> value -> value
  val branch : t -> value -> yes:(unit -> value) -> no:(unit -> value) -> value
end

(** Interpret the checked, closed scalar subset. Both branches must be visited
    exactly once, yes before no, to preserve admission and work accounting.
    [magnitude] is the exact, representable result of a natural operation. *)
module Make (Code : Code) : sig @@ portable
  val boolean : Code.t -> Check.t -> entry:int -> Code.value

  val boolean_function :
    Code.t -> Check.t -> entry:int -> Code.value -> Code.value

  val indexed_function :
    Code.t -> Check.t -> entry:int -> (kind * Code.value) * (kind * Code.value)
  (** Return the result at each Boolean index. A [Bool → Nat] entry with a
      single admitted body shares its lowered value and charges its visit cost
      twice. When both arms return the same checked Nat type, repeated operands
      can reuse a closed declaration with its full original visit cost. *)

  val natural : Code.t -> Check.t -> entry:int -> Code.value

  type natural_value = #{ code : Code.value; magnitude : int }

  val natural_with_calls :
    call:
      (Code.t ->
      Code.value array ->
      (Code.t -> Code.value array -> natural_value) ->
      natural_value) ->
    Code.t ->
    Check.t ->
    entry:int ->
    Code.value
  (** Admit a closed first-order natural program and specialize each call.
      [call caller operands emit] invokes [emit] once with the callee state and
      matching parameter slots, preserving the exact result magnitude. *)
end
