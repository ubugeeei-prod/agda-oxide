(** Type-directed proof search at one interaction point.

    The search refines the goal with local variables, constructors of the goal's
    datatype, record constructors, definitions in scope whose result type has
    the goal's head, function introduction, and absurd lambdas. It follows
    Agda's Mimer: each component has a cost, and the search deepens a cost bound
    until it has enough candidates or runs out of steps. Unification with fresh
    metavariables prunes components; each attempt is rolled back.

    A candidate is a proposal only. The search never decides that it is a proof:
    [Fill] checks every candidate's text again before an editor may offer it. *)

type limits = {
  max_cost : int;  (** The largest total cost of a candidate. *)
  max_candidates : int;  (** Stop once this many distinct texts are found. *)
  max_steps : int;  (** Search steps, each a goal or a component attempt. *)
  max_heads : int;  (** Definitions tried for one subgoal. *)
}

val default_limits : limits
(** Cost 100, 8 candidates, 100,000 steps, and 256 definitions per subgoal. *)

type candidate = {
  expr : Synth_expr.t;
  text : string;  (** [Synth_expr.render expr]. *)
  cost : int;
  settled : bool;
      (** Every equation the candidate postponed was solved again at the end.
          One still waiting ranks the candidate after the settled ones; one that
          turned false refuted it. *)
}

type outcome = {
  candidates : candidate list;
      (** Distinct texts, settled ones first, then by increasing cost, size and
          text. *)
  steps : int;  (** Search steps spent. *)
  exhausted : bool;
      (** The step budget, the kernel's budget, or [interrupt] stopped the
          search before every bound was explored. *)
}

val search :
  ?limits:limits ->
  ?interrupt:(unit -> bool) ->
  ?recursive:string list ->
  ?smaller:string list ->
  ?hints:string list ->
  Elab.goal ->
  outcome
(** Search at a goal the elaborator reached. The goal's checker state is changed
    only inside rolled-back trials, but the kernel steps spent are not returned:
    run the search in a check that is abandoned afterwards. [interrupt] is
    polled every 64 steps.

    A call of a definition named in [recursive] (the definitions around the
    goal), or of one whose clauses are still being checked, is recursive. As in
    Mimer, it is proposed only when one of its arguments, after unification, is
    a variable named in [smaller]: one the clause's patterns bind under a
    constructor, resolved at the goal. Such a call costs 8 instead of 10. The
    termination checker still decides it. A definition named in [hints], as
    Agda's auto hints, costs no more than one whose result has the goal's head.
    Negative limits raise [Invalid_argument]. *)
