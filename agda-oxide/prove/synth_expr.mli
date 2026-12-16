(** Candidate fills in source form, and their rendering as Agda text.

    A proof search builds these instead of core terms: the editor inserts text,
    and the checker decides whether that text is a proof. Rendering never
    decides correctness. *)

type visibility = Explicit | Implicit | Instance

type t =
  | Name of string  (** A local variable, definition, or constructor. *)
  | Apply of t * t list  (** A head and its visible arguments, in order. *)
  | Lambda of visibility * string * t
  | Absurd_lambda of visibility  (** [λ ()] for an empty domain. *)
  | Record of (string * t) list  (** [record { f = e ; … }]. *)
  | Natural of int  (** A literal of the [NATURAL] builtin type. *)

val size : t -> int
(** The number of nodes, the first tie breaker of the ranking. *)

exception Too_long

val render : ?limit:int -> t -> string
(** Agda text for the expression, parenthesizing arguments that are not atoms.
    Consecutive lambdas share one [λ]. Raises [Too_long] past [limit] bytes (64
    KiB by default). *)

val atomic : t -> bool
(** Whether the rendered text needs no parentheses as an argument. *)
