@@ portable

(** Mixfix operator names and precedence-climbing resolution.

    An operator name such as [if_then_else_] alternates holes, written [_], and
    name parts. This library splits such names and resolves a flat sequence of
    atoms into applications. It knows nothing about the atoms themselves. *)

type associativity = Left | Right | Non
type fixity = { associativity : associativity; level : float }

type notation = private {
  name : string;
  parts : string array;
      (** Name parts in order. A single space marks an implicit boundary between
          two atomic holes. *)
  adjacent : bool array;
      (** Empty for ordinary operators. Otherwise [adjacent.(i)] marks a part
          that immediately follows the preceding part. *)
  binder_before : bool array;
      (** Empty for ordinary names. Otherwise each part marks whether its
          preceding hole binds a single token. *)
  leading : bool;  (** The name begins with a hole. *)
  trailing : bool;  (** The name ends with a hole. *)
  fixity : fixity;
}

exception Resource_exhausted

val default_fixity : fixity
(** Non-associative at level 20, tighter than every declared level in use. *)

val notation : string -> fixity -> notation option
(** A single space separates consecutive parts with no intervening hole. Between
    inner holes, a space instead separates single atoms, so [bind_ _in_] takes
    two atoms before [in] and an expression after it. Return [None] for a name
    without a hole, for the lone [_], for adjacent holes, or for empty parts
    separated by spaces. *)

val with_binding_holes : notation -> int list -> notation
(** Give the indices of the inner holes that read a single binding token. Count
    holes from zero in source order, including any leading hole. *)

val holes : notation -> int
(** The number of arguments the operator takes. *)

type side =
  | Before
  | After
  | Within of int
      (** Which hole of an operator is left open: its first, its last, or the
          hole of that index, counted from zero. *)

type 'atom token =
  | Atom of 'atom
  | Part of 'atom * string * notation list
      (** A name part with its spelling and the operators it may belong to. *)
  | Qualified_part of 'atom * string * notation list
      (** A first part resolved in a namespace. Plain following parts are
          recognized by their spellings. *)
  | Qualified_opening of 'atom * string * notation list
      (** A qualified first part with its leading operand left open. *)
  | Opening of side * 'atom * string * notation list
      (** A name part written with the hole on one side of it left open, as [_+]
          ([Before]) and [+_] ([After]): the first part of the operators for
          [Before], the last for [After]. *)
  | Joined of 'atom * string list * notation list
      (** Two or more consecutive name parts written as one token with the holes
          between them left open, as [,_]] of [[_,_]] and [[_≈_]] of
          [_[_≈_]]: the pieces of the token between its underscores in order,
          and the operators in which the parts follow each other. An empty
          piece at either end, as in [∼⟨_⟩_] of [_∼⟨_⟩_], leaves the outer
          hole on that side open as well. *)

val all_delimiters_required :
  step:(unit -> unit) -> ('atom token * bool) array -> bool
(** The true flags mark parts that may instead be atoms. Return true when fixed
    heads require every available tail and no optional head exists. *)

val forced_binding_heads :
  step:(unit -> unit) -> ('atom token * bool) array -> 'atom list
(** Optional starter tokens required by fixed tails of binding notations. The
    caller checks that each binding argument denotes a single name. *)

type 'atom tree =
  | Leaf of 'atom
  | Apply of 'atom tree * 'atom tree list
  | Operator of string * 'atom * 'atom tree list
      (** The operator's name, the atom of its first part, and one argument per
          hole in order. *)
  | Section of side * string * 'atom * 'atom tree list
      (** An operator with one hole left open, the atom of its first part and
          the arguments of the other holes in order. *)
  | Section_ends of string * 'atom * 'atom * 'atom tree list
      (** An operator with its first and last holes open, the atoms of both
          opening tokens in order, and the arguments of the middle holes. *)
  | Section_holes of string * 'atom * int list * 'atom tree list
      (** An operator with two or more holes open, the atom of its first part,
          the indices of those holes in ascending order, and the arguments of
          the other holes in order. *)
  | Section_operand of 'atom * int
      (** An inserted operand, with its origin and binder level. The resolver
          produces sections with open holes for the caller to fill. *)

val resolve : ?max_steps:int -> 'atom token array -> ('atom tree, int) result
(** Parse the whole sequence by the grammar of Danielsson and Norell. At a
    precedence level an expression is one of three forms, where an operand is an
    expression of a strictly higher level or an application: a non-associative
    operator between two operands; operands joined to the right by
    right-associative operators, behind any number of prefix operators; or an
    operand followed by left-associative operators with their operands and by
    postfix operators. Prefix and postfix operators belong to those forms
    whatever associativity they declare, and a section is the prefix or postfix
    operator that remains when an outer hole is left open. Inner holes accept
    any expression; operators without outer holes are atoms of applications. A
    [Joined] token is read as its parts with one operand between each pair, and
    the operator that takes those operands becomes a section [Within] that hole
    or, with several holes open, a [Section_holes]. Candidates that share a
    first part are tried longest first. If a delimiter also starts a nested
    operator and the initial parse fails, retry with the nested operator reading
    enabled.

    [Error position] is the furthest token at which no parse could continue.
    Backtracking is bounded by [max_steps] (default one million); exceeding it
    raises [Resource_exhausted]. *)
