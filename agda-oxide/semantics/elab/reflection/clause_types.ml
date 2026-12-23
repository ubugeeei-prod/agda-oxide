(* The types that a clause under construction gives to its variables and to
   the hole of its body, as the signature or an annotation wrote them. *)

(* Whether the run's first hole is the goal [target] itself. *)
let is_first_goal (r : Tc_run.t) (ctx : Session.ctx) target =
  match Session.Generated.min_binding_opt !(r.holes) with
  | Some (_, (_, goal, scope, _)) -> scope.env == ctx.env && goal == target
  | None -> false

(* Whether the first [count] variables stand for themselves in [env]. *)
let rec only_variables core count = function
  | [] -> count = 0
  | cell :: rest -> (
      Term.tick core;
      match Eval.force_operand core cell with
      | Term.VRigid (level, []) when level = count - 1 ->
          only_variables core level rest
      | _ -> false)

(* The closed signature may have unfolded an alias. A split can also
   rebuild the environment spine. Use the saved annotation only at
   its original level, with the entire prefix still made of variables. *)
let parameter_domain (r : Tc_run.t) ctx slot (inner : Session.ctx) value sort =
  let e = r.e in
  let core = e.core in
  let saved_source (cell, (saved : Term.closure)) =
    Term.tick core;
    match cell with
    | { Term.operand_raw = Term.VRigid (level, []) } :: prefix
      when level = slot && prefix == saved.env
           && only_variables core slot prefix
           && only_variables core slot inner.env
           && Unify.convertible core slot
                (Session.eval e inner saved.body)
                value ->
        Some saved.body
    | _ -> None
  in
  let reflect body =
    Quotation.when_supported (fun () ->
        Option.bind (Quotation.macro_source e r.token slot inner.env body)
          (fun source -> Quotation.reflect_tc_term e inner r.kit source sort))
  in
  if
    Tc_run.unrestricted r && Tc_run.at_origin r ctx && Tc_run.plain_numbering r
    && (not r.speculating)
    && (not (Eval.rewriting_active core))
    && e.instance_obligations = []
  then Option.bind (List.find_map saved_source e.parameter_domains) reflect
  else None

let is_unsolved_hole (r : Tc_run.t) (ctx : Session.ctx) checked meta =
  match Session.Generated.min_binding_opt !(r.holes) with
  | Some (first, (hole, _, scope, _)) ->
      first = meta && hole == checked && scope.env == ctx.env
      && (not (Term.meta_solved r.e.core meta))
      && r.e.operand_goal = None
  | None -> false

(* An operator's token need not begin the clause. Only the root of the
   resolved application can use the checked result of that clause. *)
let is_operator_goal (r : Tc_run.t) (ctx : Session.ctx) (p : Session.problem)
    checked meta =
  let e = r.e in
  let is_target () =
    match Session.Generated.min_binding_opt !(r.holes) with
    | Some (_, (_, target, _, _)) ->
        Unify.convertible e.core ctx.level target p.target
    | None -> false
  in
  match p.rows with
  | [ { rhs = { node = { body = Some body; _ }; _ }; _ } ]
    when is_unsolved_hole r ctx checked meta
         && e.active_copatterns = [] && is_target () -> (
      match body.form with
      | Parse.Raw_app _ -> (
          match Operators.tree_of e ctx body with
          | Mixfix.Operator (_, origin, _) -> origin.first = r.token
          | _ -> false)
      | _ -> false)
  | _ -> false

(* The result of a clause that has only its signature's own variables, when
   the tactic is the whole body. *)
let flexible_result (r : Tc_run.t) (ctx : Session.ctx) (p : Session.problem)
    checked meta signature value sort =
  let core = r.e.core in
  let apply source =
    Option.bind (Written_equalities.solved r ctx source value) (fun source ->
        Reflection_definitions.applied_field ~reduce:false r ctx source value
          sort)
  in
  match p.rows with
  | [ { rhs = { node = { body = Some body; _ }; _ }; _ } ]
    when is_unsolved_hole r ctx checked meta && body.first = r.token ->
      Option.bind
        (Quotation.signature_in_context core ctx ctx.level signature)
        apply
  | _ -> None

(* The result of a clause whose body has an operator at its root. *)
let operator_result (r : Tc_run.t) (ctx : Session.ctx) signature value sort =
  let core = r.e.core in
  match Quotation.signature_in_context core ctx ctx.level signature with
  | Some source -> (
      match Term.spine_view [] source with
      | Term.Def _, _ -> Written_equalities.reflect r ctx source value sort
      | _ -> None)
  | None -> None

(* An equality that the signature gives to the variable [index]. *)
let variable_equality (r : Tc_run.t) (ctx : Session.ctx) index signature value
    sort =
  let slot = ctx.level - 1 - index in
  match Quotation.signature_in_context r.e.core ctx slot signature with
  | Some (Term.Pi (_, domain, _)) ->
      Written_equalities.written r ctx domain value sort
  | _ -> None

(* Keep both the application at the checked result and the dependent
   endpoints of an equality parameter. Require the same unsplit clause
   and verify conversion in the original environment. *)
let written (r : Tc_run.t) (ctx : Session.ctx) checked value sort =
  let e = r.e in
  let core = e.core in
  match e.clause_source with
  | This p
    when p.owner >= 0 && p.boundaries = [] && p.ctx.env == ctx.env
         && Tc_run.at_origin r ctx && Tc_run.unrestricted r
         && Tc_run.plain_numbering r && (not r.speculating)
         && e.instance_obligations = []
         && (not (Eval.rewriting_active core))
         && Argument_goals.direct_slots p -> (
      let signature = (Term.global core p.owner).type_ in
      match Term.spine_view [] checked with
      | Term.Meta meta, _ when p.flexible > 0 ->
          flexible_result r ctx p checked meta signature value sort
      | Term.Meta meta, _ when is_operator_goal r ctx p checked meta ->
          operator_result r ctx signature value sort
      | Term.Var index, []
        when p.flexible = 0 && index >= 0 && index < ctx.level
             && Quotation.variable_slot core ctx.level ctx.env index ->
          variable_equality r ctx index signature value sort
      | _ -> None)
  | _ -> None

let clause_type r ctx checked value sort =
  match Clause_goals.recover r ctx checked value sort with
  | Some _ as result -> result
  | None -> written r ctx checked value sort
