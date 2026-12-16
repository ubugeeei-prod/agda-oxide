(** Checked fills for one interaction point of a document.

    [run] searches at the goal with [Synth], then splices each candidate's text
    into the source and checks the whole document again. Only a candidate whose
    edited document the checker accepts is returned. The other goals of the
    document stand for distinct opaque constants of their types during both
    checks, as Agda's interaction metavariables do: a fill can use neither their
    values nor their equality to anything else.

    No fill found is not a proof that the goal is uninhabited. *)

type goal = {
  token : int;  (** The goal's token in the source's scan. *)
  start : int;  (** Byte range of the whole [?] or [{! … !}]. *)
  length : int;
}

val goals : Lex.t -> goal list
(** Every interaction point, in source order. *)

val goal_at : Lex.t -> offset:int -> goal option
(** The interaction point containing [offset] or ending at it. *)

(** What a fill's check covered. *)
type scope =
  | Document  (** The whole edited document checks. *)
  | Declaration of Check.diagnostic
      (** The document has an error after the goal's declaration, which it had
          before the fill: the same message at the same place. The document up
          to the end of the declaration, with the fill, checks whole; nothing
          after it was checked. The diagnostic is the error. *)

type fill = {
  replacement : string;
      (** Text replacing the goal's byte range, parenthesized where the goal is
          an argument. *)
  expression : string;  (** The candidate without added parentheses. *)
  cost : int;  (** The search's cost; fills come cheapest first. *)
  scope : scope;
}

type rejection = {
  candidate : string;  (** The proposal's text. *)
  reason : string;  (** The checker's message for the edited document. *)
}

type t = {
  goal : goal;
  fills : fill list;  (** Checked fills, in the search's ranking. *)
  proposed : int;  (** Candidates the search proposed. *)
  rejected : rejection list;  (** Proposals the checker refused, in order. *)
  search_steps : int;
  exhausted : bool;
      (** The search or the recheck budget ran out before every candidate within
          the bounds was decided. *)
}

type checker =
  solve:(Elab.goal -> Parse.expr -> Term.term option) ->
  Source.t ->
  (Check.t, Check.diagnostic) result
(** One complete check of a source, such as [Check.run] with the document's
    loader, library, and budget. It is called once for the search and once for
    each candidate. *)

val checker :
  ?library:Check.library ->
  ?max_steps:int ->
  ?path:string ->
  ?load:Check.loader ->
  unit ->
  checker
(** [Check.run] with these arguments. *)

val run :
  ?limits:Synth.limits ->
  ?max_rechecks:int ->
  ?interrupt:(unit -> bool) ->
  ?path:string ->
  check:checker ->
  Source.t ->
  offset:int ->
  (t, Check.diagnostic) result
(** Fill the goal at [offset]. Names written in the goal, as in [{! ∨-e ⊥-e !}],
    are hints for the search, as for Agda's auto; its options such as [-c] are
    not. At most [max_rechecks] candidates (8 by default) are checked; the rest
    count as neither checked nor rejected and set [exhausted]. A source that
    does not scan, an offset outside every goal, and a check that stops before
    reaching the goal are errors. *)

val hints : Lex.t -> goal -> string list
(** The names written in a goal's [{! … !}], without Agda's auto options [-c],
    [-l], [-m], [-u], [-t TIME] and [-s N]. A goal [?] has none. *)

val check_texts :
  ?max_rechecks:int ->
  ?path:string ->
  check:checker ->
  Source.t ->
  offset:int ->
  string list ->
  (t, Check.diagnostic) result
(** Check proposals from elsewhere, such as a language model, exactly as [run]
    checks the search's: each text in the goal's place, parenthesized unless it
    is one word, already enclosed, or the goal stands alone, with the other
    goals opaque. Fills keep the given order and have cost 0. *)

val opaque_goal : Elab.goal -> Term.term
(** A new opaque constant of the goal's type, closed over and applied to the
    goal's context. The checker accepts it where the goal is, and it is equal
    only to itself. *)
