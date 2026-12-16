(** The interaction points of a source as an editor shows them: each goal's type
    and context, printed after an editor check that leaves goals open.

    An editor check is not a check of the source. A source with goals still
    fails [Check.run], and nothing here reports one as checked. *)

type entry = {
  name : string;  (** ["_"] for an anonymous variable. *)
  type_ : string;
  value : string option;  (** The definition of a let-bound or refined entry. *)
  hidden : bool;  (** The name cannot be written at the goal. *)
}
(** One variable of a goal's context. *)

type goal = {
  number : int;  (** The goal's position among the source's goals, from 0. *)
  start : int;  (** The byte range of [?] or [{! … !}]. *)
  length : int;
  contents : string option;
      (** The text between [{!] and [!}], trimmed, when it is not empty. *)
  reached : bool;  (** Whether the editor check reached the goal. *)
  type_ : string;  (** The expected type; ["?"] when not reached. *)
  context : entry list;  (** Outermost first; empty when not reached. *)
}

type t = {
  goals : goal list;  (** Every interaction point, in source order. *)
  failure : Check.diagnostic option;
      (** The error that stopped the editor check, if any. Goals after it may be
          unreached. *)
}

type interact = Elab.goal -> Parse.expr -> int -> unit
(** The hook an editor check passes to [Check.from_syntax ~interact]. *)

val collect :
  ?max_goals:int ->
  ?max_output:int ->
  check:(interact -> (Check.t, Check.diagnostic) result) @ local ->
  Parse.t ->
  t
(** Run [check] once with a hook recording each goal it reaches, then print the
    goals with every metavariable solution the check found. Printing has its own
    step allowance and restores the checker's counters. At most [max_goals]
    goals (1024) are listed and at most [max_output] bytes (4 MiB) of types are
    printed; a type past the budget is shown as ["…"]. A check that raises
    propagates. *)

val holes : Parse.t -> (int * int) list
(** The byte ranges of the source's interaction points, in source order. *)

val goal_at : t -> offset:int -> goal option
(** The goal whose range contains a byte offset, either end included. *)
