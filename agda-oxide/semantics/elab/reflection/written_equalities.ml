(* An equality whose endpoints keep the syntax that they were written with,
   although they may compute to the same value. *)

module Values = Reflection_values

(* The definition that a module's copy of [id] applies to its arguments. *)
let copied_member (r : Tc_run.t) id =
  let e = r.e in
  let core = e.core in
  let member = Session.copied_from e.session id in
  let copy = Term.global core id in
  match copy.definition with
  | Term.Function { tree = Some (Term.Body body); builtin = None; _ }
    when member >= 0 && member < id && (not copy.sealed)
         && not (Session.Ids.mem e.session.field_names id) -> (
      match Term.spine_view [] body with
      | Term.Def target, _ :: _ when target = member ->
          Quotation.when_supported (fun () ->
              Quotation.macro_source e r.token 0 [] body)
      | _ -> None)
  | _ -> None

(* Rechecking an equality for reduce exposes applications of module
   members with their fixed arguments. Ordinary quotation still sees
   the name of the copy. *)
let expand_copies (r : Tc_run.t) (ctx : Session.ctx) term =
  let core = r.e.core in
  let apply fn argument =
    Term.tick core;
    Term.App (fn, argument)
  in
  let expand head arguments =
    match head with
    | Term.Def id when id >= 0 ->
        Option.map
          (fun member -> List.fold_left apply member arguments)
          (copied_member r id)
    | _ -> None
  in
  match Term.spine_view [] term with
  | Term.Def id, [ _; _; _; _ ]
    when Session.builtin r.e "EQUALITY" = Some id
         && Tc_run.unrestricted r && Tc_run.at_origin r ctx && r.inserted = []
         && r.clause = None
         && not (Eval.rewriting_active core) ->
      Quotation.map_variables ~expand core
        (fun bound index -> Term.var (bound + index))
        term
  | _ -> term

let is_constructed term =
  match Term.spine_view [] term with Term.Con _, _ -> true | _ -> false

(* Weak head reduction preserves the checked endpoints of an equality.
   Their visible arguments can have syntax even if the two implicit
   arguments contain stand-ins. Never read those back as syntax. *)
let reduced (r : Tc_run.t) (ctx : Session.ctx) source term value =
  let e = r.e and kit = r.kit in
  let core = e.core in
  let visible_endpoints () =
    match Values.view r source with
    | Term.VCon (tag, [ _; arguments ]) when tag = kit.def -> (
        match Values.items r (Values.operand r arguments) with
        | [ _; _; left; right ] ->
            Reflection_queries.can_reflect r left
            && Reflection_queries.can_reflect r right
        | _ -> false)
    | _ -> false
  in
  let shown id level carrier left right =
    let endpoint term =
      Quotation.reflect_tc_term ~operand:true e ctx kit term (lazy carrier)
    in
    match (endpoint left, endpoint right) with
    | Some left, Some right ->
        let implicit =
          Withheld_arguments.arguments r ctx (Term.global core id).type_value
            [ level; carrier ]
        in
        let field = Quotation.arg kit (Term.explicit "_") in
        let name = Term.Lit (Term.Name (Term.Defined_name id)) in
        let arguments =
          Quotation.list kit (implicit @ [ field left; field right ])
        in
        Some
          (Session.eval e ctx (Quotation.construct kit.def [ name; arguments ]))
    | _ -> None
  in
  match Term.spine_view [] term with
  | Term.Def id, [ _; _; left; right ]
    when Session.builtin e "EQUALITY" = Some id
         && is_constructed left && is_constructed right
         && Tc_run.at_origin r ctx && Tc_run.unrestricted r
         && Tc_run.plain_numbering r
         && not (Eval.rewriting_active core) -> (
      match Eval.force core value with
      | Term.VDef
          ( head,
            [ Term.EApp _; Term.EApp _; Term.EApp carrier; Term.EApp level ] )
        when head = id && visible_endpoints () ->
          let level = Eval.force_operand core level in
          let carrier = Eval.force_operand core carrier in
          shown id level carrier left right
      | _ -> None)
  | _ -> None

(* The syntax [source] with its solutions, if it still stands for [value]. *)
let solved (r : Tc_run.t) (ctx : Session.ctx) source value =
  let core = r.e.core in
  let source = Unify.instantiate_solved core ctx.level source in
  if Unify.convertible core ctx.level (Session.eval r.e ctx source) value then
    Some source
  else None

let reflect (r : Tc_run.t) ctx source value sort =
  Option.bind (solved r ctx source value) (fun source ->
      Quotation.reflect_tc_term r.e ctx r.kit source sort)

let written (r : Tc_run.t) ctx domain value sort =
  match Term.spine_view [] domain with
  | Term.Def id, [ _; _; _; _ ] when Session.builtin r.e "EQUALITY" = Some id ->
      reflect r ctx domain value sort
  | _ -> None

(* A direct proof name has no operand substitutions. Retain the
   signatures of its endpoints even if they compute to the same value. *)
let of_proof (r : Tc_run.t) (ctx : Session.ctx) id signature value sort =
  if
    id >= 0
    && id < r.e.core.scope.completed_globals
    && Tc_run.unrestricted r && Tc_run.plain_numbering r && (not r.speculating)
    && Tc_run.at_origin r ctx
    && (not (Eval.rewriting_active r.e.core))
    && Reflected_terms.free_parameters r ctx id = 0
  then written r ctx signature value sort
  else None
