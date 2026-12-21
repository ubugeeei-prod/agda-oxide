@@ portable

(** Size-change termination analysis, as Agda 2.8.0 decides it
    ([Agda.Termination.Order], [CallMatrix], [CallGraph], and [Termination]).

    A call is described by a matrix that relates each argument of the callee to
    each parameter of the caller. The closure of the calls under composition
    keeps, for each pair of functions, only the least informative matrices. A
    set of functions terminates when every self-call in it that is idempotent,
    in the sense that repeating it is not worse, strictly decreases some
    argument in its own position. The library knows nothing about terms: the
    caller supplies the comparisons. *)

type order : immediate
(** Agda's [Order]: unknown, or a decrease by a number of constructors, which is
    an increase when it is negative, and which may be usable as evidence of
    termination. Depths saturate at ±16383. *)

val unknown : order
val le : order

val lt : order
(** A usable decrease by one. *)

val decrease : usable:bool -> int -> order
[@@zero_alloc]
(** Agda's raw [Decr u k], without a cutoff. *)

val decr : cutoff:int -> usable:bool -> int -> order
[@@zero_alloc]
(** Agda's smart constructor [decr]: below [-cutoff] is unknown, and above
    [cutoff + 1] becomes [cutoff + 1]. *)

val increase : int -> order -> order
[@@zero_alloc]
(** Agda's raw [increase]: the depth falls by the amount. *)

val set_usable : bool -> order -> order [@@zero_alloc]

val depth : order -> int option
(** [None] for unknown. *)

val usable : order -> bool [@@zero_alloc]

val compose_order : cutoff:int -> order -> order -> order
[@@zero_alloc]
(** Agda's [.*.]: follow one comparison, then another. *)

val best : order -> order -> order
[@@zero_alloc]
(** Agda's [maxO]: the more informative of two comparisons. When neither is
    preferred, the first is kept. *)

val worst : order -> order -> order
[@@zero_alloc]
(** Agda's [minO]: the less informative of two comparisons. *)

val not_worse : order -> order -> bool [@@zero_alloc]
(** Agda's [notWorse]. *)

val decreasing : order -> bool [@@zero_alloc]
(** A usable strict decrease. *)

type matrix
(** Immutable. Rows are the callee's arguments, columns the caller's parameters. *)

exception Resource_exhausted

val matrix : rows:int -> columns:int -> (int -> int -> order) -> matrix

val matrix_rows :
  rows:int ->
  columns:int ->
  (int -> (int -> order -> unit) @ local -> unit) @ local ->
  matrix
(** Emit the known cells of each row in strictly increasing column order. An
    out-of-range or repeated column raises [Invalid_argument]. *)

val uses_dense_rows : rows:int -> columns:int -> bool
(** Whether enumerating all cells is suitable for the given dimensions. *)

val rows : matrix -> int
val columns : matrix -> int

val get : matrix -> int -> int -> order
[@@zero_alloc]
(** [unknown] outside the matrix, so calls with missing arguments are safe. *)

val compose : cutoff:int -> first:matrix -> second:matrix -> matrix
(** The call [second] made from the callee of [first]: the callee of [second]
    related to the caller of [first]. Each cell takes the [best] of the
    compositions through the middle parameters in increasing order. *)

val equal : matrix -> matrix -> bool

val not_worse_matrix : matrix -> matrix -> bool
(** Agda's [notWorse] on matrices of the same dimensions, cell by cell. *)

type comparison = Less | Less_equal | Equal | Greater_equal | Greater | Any

val compare_information : matrix -> matrix -> comparison
(** Agda's partial order on call matrices: [Less] when the first is less
    informative. Matrices of different dimensions are [Any]. *)

val idempotent : cutoff:int -> matrix -> bool
(** Agda's [idempotent]: composing the call with itself is not worse. *)

val decreases : matrix -> bool
(** Some argument is a usable strict decrease of the parameter in its own
    position. *)

type t
(** A call graph under construction. Single owner. *)

val create : ?cutoff:int -> ?max_edges:int -> ?max_compositions:int -> unit -> t
(** [cutoff] is Agda's [--termination-depth] less one (default 0). The closure
    can grow exponentially in the arity; [max_edges] (default 20,000) bounds the
    calls it ever keeps, and [max_compositions] (default 1,000,000) the
    compositions it makes. The calls of a graph should be those inside one
    strongly connected component, as Agda checks each by itself. *)

val add : t -> caller:int -> callee:int -> matrix -> unit
(** Record a call. A matrix that is not less informative than one already
    recorded for the same pair is ignored, and one that is less informative
    replaces those it is below. Raises [Resource_exhausted] at the edge limit. *)

val edges : t -> int
(** The calls recorded so far, including those replaced since. *)

val strict_cycles : first:int -> spend:(int -> unit) -> t -> bool
(** Sufficient proof for every closed call to have a usable strict decrease.
    Search for one argument per function from index [first] onwards. Calls
    outside the bounded search or missing an argument can return [false], in
    which case use [check]. Charge the visited entries via [spend]. The call
    graph and its closure budgets are unchanged. *)

val check : t -> int option
(** Close the graph as Agda's [complete] does, composing the recorded calls with
    those found so far until a round finds nothing new, and return the least
    function that has an idempotent self-call without a decreasing argument, or
    [None] when every function terminates by this criterion. May raise
    [Resource_exhausted]. *)
