module Terms = Generalized_terms
module Dependencies = Generalized_dependencies

(* If the result of [f] at a fresh binder agrees with the result
   at an outer variable [x], the inferred codomain is constant.
   Only drop the final argument of an unsolved type family with an
   outer application at [x]. Retry the original equation afterwards. *)
let constant_codomain (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) m endpoint =
  let st = e.core in
  let witness (o : Session.obligation) =
    Term.tick st;
    o.obligation_ctx.level = ctx.level
    &&
    match Eval.force st o.obligation_meta with
    | Term.VFlex (h, Term.EApp a :: rest)
      when h = m && Terms.applies_context st ctx.level rest -> (
        match
          ( Eval.force st (Eval.force_operand st a),
            Eval.force st o.obligation_type )
        with
        | Term.VFlex (id, args), Term.VSort (Term.VUniverse _) ->
            id = endpoint && Terms.applies_context st ctx.level args
        | _ -> false)
    | _ -> false
  in
  if
    List.exists
      (fun (_, x, _) ->
        Term.tick st;
        match Eval.force st x with
        | Term.VFlex (id, _) -> id = endpoint
        | _ -> false)
      g.instances
    && List.exists witness e.obligations
  then (
    let rec keep n @ local =
      Term.tick st;
      if n = 0 then exclave_ [ false ] else exclave_ true :: keep (n - 1)
    in
    Unify.narrow st m (ctx.level + 1) (keep ctx.level) (fun x -> x);
    Term.meta_solved st m)
  else false

(* The metavariable that a value applies to exactly the outer variables. *)
let outer_meta core (ctx : Session.ctx) value =
  match Eval.force core value with
  | Term.VFlex (meta, spine) when Terms.applies_context core ctx.level spine ->
      Some meta
  | _ -> None

let kept_type (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) meta =
  if meta < g.mark || not e.core.metas.(meta).kept then None
  else
    match Session.Ids.find_opt e.session.kept_types meta with
    | Some { kept_level; kept_type = type_; _ } when kept_level = ctx.level ->
        Some (Eval.force e.core type_)
    | _ -> None

(* Whether [level] is the universe of the carrier of [endpoint], applied to
   [endpoint] itself. *)
let is_level_cycle (e : Session.state) (ctx : Session.ctx) g level endpoint =
  let core = e.core in
  let at_endpoint = function
    | Term.VFlex (found, Term.EApp argument :: rest)
      when found = level && Terms.applies_context core ctx.level rest ->
        outer_meta core ctx (Eval.force_operand core argument) = Some endpoint
    | _ -> false
  in
  match kept_type e ctx g endpoint with
  | Some (Term.VFlex (carrier, spine))
    when Terms.applies_context core ctx.level spine -> (
      match kept_type e ctx g carrier with
      | Some (Term.VSort (Term.VUniverse universe)) ->
          at_endpoint (Eval.force core universe)
      | _ -> false)
  | _ -> false

(* A solved dependency may stand for a written variable, but two
   different written variables must still be independent. *)
let rec distinct core ctx seen = function
  | [] -> true
  | (_, value, _) :: rest -> (
      Term.tick core;
      match outer_meta core ctx value with
      | Some meta when not (Unify.contains core meta seen) ->
          distinct core ctx (meta :: seen) rest
      | _ -> false)

(* Move a level made under the fresh binder out of it. *)
let restrict_level (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) level =
  List.exists
    (fun obligation ->
      Term.tick e.core;
      match obligation.Session.obligation_meta with
      | Term.VFlex (found, spine)
        when found = level
             && obligation.obligation_ctx.level = ctx.level + 1
             && Terms.applies_context e.core (ctx.level + 1) spine ->
          Option.is_some (Dependencies.open_level e ctx g.mark obligation)
      | _ -> false)
    e.obligations

(* Drop the last argument of [meta], which is applied to the fresh variable
   [x] in one place and to the outer [y] in another. *)
let restrict (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) meta x y =
  let core = e.core in
  match (Eval.force core x, outer_meta core ctx y) with
  | Term.VRigid (slot, []), Some endpoint
    when slot >= ctx.level && distinct core ctx [] g.instances ->
      constant_codomain e ctx g meta endpoint
      || (is_level_cycle e ctx g meta endpoint && restrict_level e ctx g meta)
  | _ -> false

let restrict_equation (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) (equation : Term.postponed) =
  let core = e.core in
  Term.tick core;
  (not equation.guarded)
  &&
  match (Eval.force core equation.left, Eval.force core equation.right) with
  | Term.VFlex (m, Term.EApp x :: xs), Term.VFlex (n, Term.EApp y :: ys)
    when m = n && m >= g.mark
         && Term.meta_birth core m >= g.mark
         && (not (core.metas.(m).kept || Term.meta_frozen core m))
         && (not (Unify.contains core m core.preserved_meta_scopes))
         && Terms.applies_context core ctx.level xs
         && Terms.applies_context core ctx.level ys ->
      let x = Eval.force_operand core x in
      let y = Eval.force_operand core y in
      restrict e ctx g m x y || restrict e ctx g m y x
  | _ -> false

(* A pending [?F Γ z = ?F Γ x] can force independence from
   the fresh [z] in a level cycle or an inferred codomain. *)
let resolve (e : Session.state) ctx (g : Session.generalization) =
  let core = e.core in
  if
    g.created <> []
    && Term.postponed core <> []
    && core.operand_capture = None
    && not (Eval.rewriting_active core)
  then
    let changed =
      List.fold_left
        (fun changed equation -> restrict_equation e ctx g equation || changed)
        false (Term.postponed core)
    in
    if changed then
      Metas.finish_declaration ~defer:true e (Term.meta_count core)
