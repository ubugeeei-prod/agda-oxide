(** The interaction points of a source as an editor shows them: each goal's type
    and context, printed after an editor check that leaves goals open.

    An editor check is not a check of the source. A source with goals still
    fails [Check.run], and nothing here reports one as checked. *)

(** What a printed name stands for. *)
type role = Goal_display.role =
  | Name of Navigation.kind  (** A definition, constructor, or field. *)
  | Bound  (** A variable of the context or of a binder in the term. *)
  | Goal of int  (** Another goal, printed [?n] by its number. *)
  | Metavariable  (** A metavariable that is not a goal. *)
  | Sort  (** A universe, such as [Set₁]. *)
  | Literal

type span = Goal_display.span = {
  first : int;  (** Byte offsets into the display's text, [last] exclusive. *)
  last : int;
  role : role;
  site : Navigation.site option;  (** Where a checked source declares it. *)
}
(** A printed atom. A display's spans are sorted and disjoint. *)

type display = Goal_display.display = { text : string; spans : span list }
(** A printed term with its names. Hidden and instance arguments are omitted as
    Agda omits them. *)

val plain : string -> display
(** Text without spans. *)

val concat : display list -> display
(** Displays one after another, with their spans moved along. *)

type field = Forms.field = {
  field_name : string;  (** The binder's name, ["x"] when anonymous. *)
  recursive : bool;
      (** Its type is the split variable's datatype: Agda names it after the
          variable. *)
  may_be_empty : bool;
      (** Its type is an indexed or empty datatype, which a check can show
          empty. *)
  shadows : bool;  (** A name in scope at the goal is spelled the same. *)
}
(** An explicit field of a constructor pattern. *)

type form = Forms.form =
  | Applied  (** [c x y], parenthesized as an argument. *)
  | Record_syntax  (** [record { a = a ; b = b }]. *)

type split = Forms.split = {
  constructor : string;
  form : form;
  fields : field list;
}
(** One constructor pattern of a split variable. *)

type entry = {
  slot : int;
      (** The entry's position in the goal's context, outermost first, as
          [Entry_type] and [Entry_value] name it. *)
  name : string;  (** ["_"] for an anonymous variable. *)
  type_ : display;
  value : display option;
      (** The definition of a let-bound or refined entry. *)
  hidden : bool;  (** The name cannot be written at the goal. *)
  constructors : split list option;
      (** For a variable of a datatype or record, its constructor patterns as a
          case split writes them. *)
  may_be_empty : bool;
      (** Its type is an indexed or empty datatype, so a split of another
          variable can leave it without values. *)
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
  boundary : display list;
      (** The Cubical faces the goal must agree with, as [i = i0 ⊢ y]. *)
}

type probed = {
  probe_type : display;  (** The type the expression was checked against. *)
  normal_form : display;  (** Its elaborated term, evaluated and read back. *)
}

type explorer
(** The goals of an editor check and how it names what it prints. It keeps the
    check's state alive: keep it only for the current goals. *)

type t = {
  goals : goal list;  (** Every interaction point, in source order. *)
  failure : Check.diagnostic option;
      (** The error that stopped the editor check, if any. Goals after it may be
          unreached. *)
  probe : probed option;  (** The probed expression, if the check reached it. *)
  explorer : explorer option;
      (** The editor check kept for exploring printed terms, if any. *)
}

(** {1 Exploring printed terms} *)

type part = Goal_explore.part =
  | Goal_type
  | Entry_type of int  (** The type of a context entry, outermost first. *)
  | Entry_value of int  (** The value of a let-bound context entry. *)

type action = Goal_explore.action =
  | Normalise  (** The normal form. *)
  | Implicit  (** Shown with hidden arguments in braces. *)
  | Unfold  (** A definition's value. *)
  | Type  (** The type of a name, a context variable or a goal. *)

type step = Goal_explore.step =
  | Atom of int  (** The term of the display's [n]th span. *)
  | Act of action

val explore : t -> goal:int -> part -> step list -> (display, string) result
(** Print a part of a goal after the steps: each [Atom n] selects the term the
    [n]th span of the current display prints, each [Act] changes it. Printing
    and evaluation have their own step allowance; at most 32 steps. *)

val without_explorer : t -> t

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
