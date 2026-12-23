(* What a split of a variable gives for each constructor of its datatype. *)

let unify_indices, unify_telescope =
  Index_unification.(unify_indices, unify_telescope)

type outcome =
  | Excluded
  | Undecided of string
  | Refined of Session.ctx * Term.value
      (** The context after unification and the constructor applied to its fresh
          fields. *)

(* Parameters and indices can change the level, but the sort keeps its kind. *)
let datatype_sort_is e data matches =
  let rec sort level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (_, _, closure) ->
        sort (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VSort sort -> matches sort
    | _ -> false
  in
  sort 0 (Term.global e.core data).Term.type_value

(* A type whose values are split. *)
type scrutinee = {
  e : Session.state;
  outer : Session.ctx;
  flexible : int;  (** The first slot that the indices can determine. *)
  data : int;
  info : Term.datatype;
  parameters : Term.value list;
  indices : Term.value list;
  strict : bool;
      (** Agda's envSplitOnStrict permits deleting reflexive equations only
          while unifying the indices of this strict datatype. *)
}

let unify_target { e; outer; flexible; data; parameters; strict; _ } ctx
    equations =
  let outcome =
    (* An unindexed constructor needs no equation telescope. *)
    match equations with
    | [] -> Session.Unified ctx
    | _ ->
        unify_telescope ~fresh:outer.level ~strict e ctx ~flexible data
          parameters equations
  in
  match outcome with
  | Session.Needs_generalization _ -> (
      match
        Index_symbolic.dependent_equations e ctx data parameters equations
      with
      | None -> outcome
      | Some remaining -> (
          match unify_indices ~strict e ctx ~flexible remaining with
          | Session.Unified _ as solved -> solved
          | _ -> outcome))
  | _ -> outcome

(* Any variable in scope may be determined by the indices, also one
   bound around this definition: the definition is a function of those
   as well. *)
let case_of ({ e; outer; info; parameters; indices; _ } as scrutinee)
    constructor =
  let fields = (Session.constructor_of e constructor).Term.fields in
  let ctx, values, type_ =
    Index_constructors.open_constructor e outer constructor parameters
  in
  let targets =
    match Eval.force e.core type_ with
    | Term.VDef (_, spine) ->
        Context.drop info.parameters (Session.arguments_of_spine e spine)
    | _ -> raise (Term.Internal "constructor target")
  in
  let outcome =
    match unify_target scrutinee ctx (List.combine indices targets) with
    | Session.Impossible -> Excluded
    | Session.Stuck reason | Session.Needs_generalization reason ->
        Undecided reason
    | Session.Unified ctx ->
        let value =
          List.fold_left (Eval.apply e.core)
            (Eval.eval e.core [] (Term.Con constructor))
            (Eval.rev_values e.core values [])
        in
        Refined (ctx, Session.refresh e ctx value)
  in
  (constructor, fields, outcome)

(* What a split of a value of [type_] would give for each constructor of
   its datatype: [None] when it is not a defined datatype. This only
   unifies indices; it has no effect on the state. *)
let with_cases (e : Session.state) (outer : Session.ctx) ~flexible type_
    (visit @ local) =
  match Eval.force e.core type_ with
  | Term.VDef (data, _) when Session.Ids.mem e.session.higher_inductive data ->
      None
  | Term.VDef (data, spine) -> (
      match Session.datatype_of e data with
      | Some info when info.Term.defined ->
          let arguments = Session.arguments_of_spine e spine in
          let parameters = Context.take info.parameters arguments in
          let indices = Context.drop info.parameters arguments in
          let strict =
            info.indices > 0
            && Options.two_level e.options
            && datatype_sort_is e data (function
                 | Term.VStrict _ | Term.VStrict_omega _ -> true
                 | _ -> false)
          in
          let scrutinee =
            { e; outer; flexible; data; info; parameters; indices; strict }
          in
          Some (visit data (case_of scrutinee) info.constructors)
      | _ -> None)
  | _ -> None

let cases_of_type e outer ~flexible type_ =
  with_cases e outer ~flexible type_ @@ fun data case constructors ->
  (data, Array.map case constructors)

(* [IsOne i0] is empty: [i0] is never [i1]. Only that literal endpoint
   counts, since the algebra of the interval is not Boolean. *)
let is_one_empty (e : Session.state) type_ =
  match Eval.force e.core type_ with
  | Term.VDef (id, [ Term.EApp face ]) when Session.builtin e "ISONE" = Some id
    -> (
      let face = Eval.force_operand e.core face in
      match Eval.force e.core face with
      | Term.VDef (endpoint, []) -> Session.builtin e "IZERO" = Some endpoint
      | _ -> false)
  | _ -> false

let constructor_cases e (p : Session.problem) variable =
  cases_of_type e p.ctx ~flexible:0 (Context.slot_type p.ctx variable)
