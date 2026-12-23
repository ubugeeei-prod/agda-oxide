(* The holes that a reversible trial makes without the tactic naming them. A
   trial that is rolled back may leave them open. *)

module Values = Reflection_values

(* An unknown domain makes a fresh pair of its universe and itself. An
   untyped lambda traversed under extendContext can leave both unused. Track
   only that exact pair. The trial checkpoint covers reused indices. *)
let context_entry (r : Tc_run.t) ctx text argument =
  let core = r.e.core in
  let first = Term.meta_count core in
  let binder, domain = Reflection_queries.context_entry r ctx text argument in
  let is_unknown () =
    match Values.view r argument with
    | Term.VCon (_, [ _; type_ ]) -> (
        match Values.view r (Values.operand r type_) with
        | Term.VCon (tag, []) -> tag = r.kit.unknown
        | _ -> false)
    | _ -> false
  in
  (match domain with
  | Term.VFlex (id, _)
    when !(r.catching) > 0
         && id = first + 1
         && Term.meta_count core = first + 2
         && is_unknown () ->
      r.local_domains :=
        Session.Generated.add id (Tc_run.Domain first) !(r.local_domains)
  | _ -> ());
  (binder, domain)

(* A fresh hole is applied to the local variables, oldest first. *)
let rec all_variables core index = function
  | [] -> index = -1
  | Term.Var variable :: rest when index = variable ->
      Term.tick core;
      all_variables core (index - 1) rest
  | _ -> false

(* [inferType unknown] asks for the type of a fresh, unused expression.
   Its type is itself a hole with the original context as its spine.
   Keep the same pair of typed obligations as for an unknown domain. *)
let inferred_unknown (r : Tc_run.t) (ctx : Session.ctx) term =
  let e = r.e in
  let core = e.core in
  let first = Term.meta_count core in
  let domain, sort = Reflected_terms.type_of r ctx term in
  let explicit (binder : Term.binder) =
    binder.visibility = Term.Explicit && not binder.erased
  in
  let outermost = ctx.level - 1 in
  let every_variable_numbered () =
    ctx.level = 0
    || Numbered_variables.variable r ctx outermost = Some outermost
  in
  match Term.spine_view [] domain with
  | Term.Meta id, arguments
    when id = first + 1
         && Term.meta_count core = first + 2
         && all_variables core outermost arguments
         && List.for_all explicit ctx.binders
         && every_variable_numbered () ->
      r.local_domains :=
        Session.Generated.add id (Tc_run.Domain first) !(r.local_domains);
      r.holes :=
        Session.Generated.add id (domain, Term.VSort sort, ctx, None) !(r.holes);
      Session.eval e ctx (Reflection_holes.trial_hole r ctx domain)
  | _ ->
      Session.unsupported e r.token "the local context of an inferred type hole"

(* A trial may start by asking for [checkType unknown unknown] and then
   check the term as an argument. The exact fresh domain must have been
   solved to a datatype before its unused term can be discarded. *)
let unused_argument (r : Tc_run.t) first =
  let core = r.e.core in
  let is_complete (scope : Session.ctx) type_ =
    match Eval.force core type_ with
    | Term.VDef (id, _) as value ->
        id >= 0
        && Option.is_some (Session.datatype_of r.e id)
        && not
             (Instances.exists_meta
                (fun _ -> true)
                (Eval.quote core scope.level value))
    | _ -> false
  in
  match Session.Generated.find_opt (first + 1) !(r.holes) with
  | Some (_, (Term.VFlex (id, _) as type_), scope, None)
    when id = first && Tc_run.at_origin r scope && Term.meta_solved core id
         && (not (Term.meta_solved core (id + 1)))
         && is_complete scope type_ ->
      Some type_
  | _ -> None

(* A datatype without rewrite rules that takes [arity] arguments. *)
let is_datatype e id arity =
  id >= 0
  && Term.rewrite_rules_for e.Session.core id = []
  &&
  match Session.datatype_of e id with
  | Some { parameters; indices; defined = true; record = false; _ } ->
      parameters + indices = arity
  | _ -> false

(* Whether an argument is a hole that [accepts], or a constructor of at most
   one such argument. *)
let rec hole_pattern e (ctx : Session.ctx) accepts term =
  let core = e.Session.core in
  Term.tick core;
  match Term.spine_view [] term with
  | Term.Meta id, arguments ->
      all_variables core (ctx.level - 1) arguments && accepts id
  | Term.Con id, arguments when id >= 0 && Term.rewrite_rules_for core id = []
    -> (
      let info = Session.constructor_of e id in
      is_datatype e info.datatype 0
      &&
      match arguments with
      | [] -> info.fields = 0
      | [ argument ] -> info.fields = 1 && hole_pattern e ctx accepts argument
      | _ -> false)
  | _ -> false

(* Record each obligation of the metavariables between [first] and [limit],
   the newest first in [obligations], or none if one of them is not an index
   of the trial's own. *)
let record_indices (r : Tc_run.t) (ctx : Session.ctx) ~first ~limit obligations
    =
  let e = r.e in
  let core = e.core in
  let rec record holes index = function
    | _ when index = first -> r.local_domains := holes
    | (goal : Session.obligation) :: rest
      when goal.obligation_ctx.env == ctx.env
           && goal.obligation_token = r.token
           && (not goal.obligation_irrelevant)
           && not goal.obligation_binder -> (
        Term.tick core;
        match (goal.obligation_meta, Eval.force core goal.obligation_type) with
        | Term.VFlex (id, _), Term.VDef (datatype, [])
          when index = id && is_datatype e datatype 0 ->
            let hole = Tc_run.Index (first, limit, goal) in
            record (Session.Generated.add id hole holes) (index - 1) rest
        | _ -> ())
    | _ -> ()
  in
  record !(r.local_domains) (limit - 1) obligations

(* A compatibility test can unify two applications of the same datatype
   by identifying fresh arguments. Only record the holes if both sides
   reduce to the same constructor pattern over those very holes. *)
let index_alias (r : Tc_run.t) (ctx : Session.ctx) first left right =
  let e = r.e in
  let core = e.core in
  let limit = Term.meta_count core in
  let patterns id accepts arguments =
    match Quotation.member_arguments e ctx r.kit id arguments with
    | Some arguments -> List.for_all (hole_pattern e ctx accepts) arguments
    | None -> false
  in
  (* The two sides together name every hole of the trial once, in order. *)
  let names_every_hole id left right =
    let next = ref (first + 1) in
    let ordered meta =
      let expected = !next in
      incr next;
      meta = expected
    in
    patterns id ordered left
    && !next > first + 1
    && !next < limit && patterns id ordered right && !next = limit
  in
  let normal term = Eval.quote core ctx.level (Session.eval e ctx term) in
  let open_hole meta =
    meta > first && meta < limit && not (Term.meta_solved core meta)
  in
  let agree id =
    let left = normal left in
    match Term.spine_view [] left with
    | Term.Def head, arguments ->
        head = id
        && patterns id open_hole arguments
        && Term.equal_terms left (normal right)
    | _ -> false
  in
  if
    r.handled && (not r.strict) && Tc_run.unrestricted r
    && limit >= first + 3
    && Term.meta_solved core first
    && core.postponed = []
  then
    match (Term.spine_view [] left, Term.spine_view [] right) with
    | (Term.Def id, left), (Term.Def other, right)
      when id = other
           && is_datatype e id (List.length left)
           && List.compare_lengths left right = 0
           && names_every_hole id left right
           && agree id ->
        record_indices r ctx ~first ~limit e.obligations
    | _ -> ()
