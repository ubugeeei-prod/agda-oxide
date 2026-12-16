(** The interaction points of a source as an editor shows them: each goal's type
    and context, printed after an editor check that leaves goals open.

    An editor check is not a check of the source. A source with goals still
    fails [Check.run], and nothing here reports one as checked. *)

(** What a printed name stands for. *)
type role =
  | Name of Navigation.kind  (** A definition, constructor, or field. *)
  | Bound  (** A variable of the context or of a binder in the term. *)
  | Goal of int  (** Another goal, printed [?n] by its number. *)
  | Metavariable  (** A metavariable that is not a goal. *)
  | Sort  (** A universe, such as [Set₁]. *)
  | Literal

type span = {
  first : int;  (** Byte offsets into the display's text, [last] exclusive. *)
  last : int;
  role : role;
  site : Navigation.site option;  (** Where a checked source declares it. *)
}
(** A printed atom. A display's spans are sorted and disjoint. *)

type display = { text : string; spans : span list }
(** A printed term with its names. Hidden and instance arguments are omitted as
    Agda omits them. *)

val plain : string -> display
(** Text without spans. *)

val concat : display list -> display
(** Displays one after another, with their spans moved along. *)

type entry = {
  name : string;  (** ["_"] for an anonymous variable. *)
  type_ : display;
  value : display option;
      (** The definition of a let-bound or refined entry. *)
  hidden : bool;  (** The name cannot be written at the goal. *)
  constructors : (string * string list) list option;
      (** For a variable of an inductive datatype, its constructors with the
          names of their explicit fields, as a case split writes them. *)
}
(** One variable of a goal's context. *)

type goal = {
  number : int;  (** The goal's position among the source's goals, from 0. *)
  start : int;  (** The byte range of [?] or [{! … !}]. *)
  length : int;
  contents : string option;
      (** The text between [{!] and [!}], trimmed, when it is not empty. *)
  reached : bool;  (** Whether the editor check reached the goal. *)
  type_ : display;  (** The expected type; ["?"] when not reached. *)
  context : entry list;  (** Outermost first; empty when not reached. *)
  intro : (string, string) result;
      (** What Agda's refine introduces at an empty goal: a lambda for a
          function type, the constructor of a datatype that has one applied to a
          goal per explicit field, or record syntax for a record. Otherwise the
          reason none applies. *)
  arguments : string list;
      (** Fresh names for the goal type's leading explicit arguments, which a
          case split with nothing to split binds. *)
}

type probed = {
  probe_type : display;  (** The type the expression was checked against. *)
  normal_form : display;  (** Its elaborated term, evaluated and read back. *)
}

type t = {
  goals : goal list;  (** Every interaction point, in source order. *)
  failure : Check.diagnostic option;
      (** The error that stopped the editor check, if any. Goals after it may be
          unreached. *)
  probe : probed option;  (** The probed expression, if the check reached it. *)
}

val collect :
  ?max_goals:int ->
  ?max_output:int ->
  ?probe:int ->
  check:
    (Elab.interaction ->
    (Check.navigation -> unit) ->
    (Check.t, Check.diagnostic) result)
  @ local ->
  Parse.t ->
  t
(** Run [check] once with hooks that record each goal it reaches and the
    parenthesized expression whose [(] starts at the byte offset [probe], then
    print them with every metavariable solution the check found. A check that
    passes the second argument to [Check.from_syntax ~navigate] gives printed
    names their declaration sites and kinds. Printing has its own step allowance
    and restores the checker's counters. At most [max_goals] goals (1024) are
    listed and at most [max_output] bytes (4 MiB) of types are printed; a type
    past the budget is shown as ["…"]. A check that raises propagates. *)

val holes : Parse.t -> (int * int) list
(** The byte ranges of the source's interaction points, in source order. *)

val goal_at : t -> offset:int -> goal option
(** The goal whose range contains a byte offset, either end included. *)
