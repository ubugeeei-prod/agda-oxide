module Values = Reflection_values
module Queries = Reflection_queries

let direct_goal (r : Tc_run.t) (ctx : Session.ctx) target =
  match Session.Generated.min_binding_opt !(r.holes) with
  | Some (_, (_, goal, scope, _)) -> scope.env == ctx.env && goal == target
  | None -> false

(* The closed signature may have unfolded an alias. A split can also
   rebuild the environment spine. Use the saved annotation only at
   its original level, with the entire prefix still made of variables. *)
let parameter_domain (r : Tc_run.t) (ctx : Session.ctx) slot
    (inner : Session.ctx) value sort =
  let e = r.e in
  let core = e.core in
  let rec rigid n = function
    | [] -> n = 0
    | cell :: rest -> (
        Term.tick core;
        match Eval.force_operand core cell with
        | Term.VRigid (level, []) when level = n - 1 -> rigid level rest
        | _ -> false)
  in
  let source (cell, (saved : Term.closure)) =
    Term.tick core;
    match cell with
    | { Term.operand_raw = Term.VRigid (level, []) } :: prefix
      when level = slot && prefix == saved.env && rigid slot prefix
           && rigid slot inner.env
           && Unify.convertible core slot
                (Session.eval e inner saved.body)
                value ->
        Some saved.body
    | _ -> None
  in
  if
    (not (Tc_run.unrestricted r))
    || (not (Tc_run.at_origin r ctx))
    || r.kit.order <> None || r.inserted <> [] || r.clause <> None
    || r.speculating || Eval.rewriting_active core
    || e.instance_obligations <> []
  then None
  else
    Option.bind (List.find_map source e.parameter_domains) (fun body ->
        Quotation.when_supported (fun () ->
            Option.bind (Quotation.macro_source e r.token slot inner.env body)
              (fun term -> Quotation.reflect_tc_term e inner r.kit term sort)))

(* Rechecking an equality for reduce exposes applications of module
   members with their fixed arguments. Ordinary quotation still sees
   the name of the copy. *)
let equality_copies (r : Tc_run.t) (ctx : Session.ctx) term =
  let e = r.e in
  let core = e.core in
  let expand head args =
    match head with
    | Term.Def id when id >= 0 && Session.copied_from e.session id >= 0 -> (
        let member = Session.copied_from e.session id in
        let copy = Term.global core id in
        match copy.definition with
        | Term.Function { tree = Some (Term.Body body); builtin = None; _ }
          when member < id && (not copy.sealed)
               && not (Session.Ids.mem e.session.field_names id) -> (
            match Term.spine_view [] body with
            | Term.Def target, _ :: _ when target = member ->
                let prefix =
                  Quotation.when_supported (fun () ->
                      Quotation.macro_source e r.token 0 [] body)
                in
                Option.map
                  (fun term ->
                    List.fold_left
                      (fun f x ->
                        Term.tick core;
                        Term.App (f, x))
                      term args)
                  prefix
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match Term.spine_view [] term with
  | Term.Def id, [ _; _; _; _ ]
    when Session.builtin e "EQUALITY" = Some id
         && Tc_run.unrestricted r && Tc_run.at_origin r ctx && r.inserted = []
         && r.clause = None
         && not (Eval.rewriting_active core) ->
      Quotation.map_variables ~expand core (fun n i -> Term.var (n + i)) term
  | _ -> term

let pending_type (e : Session.state) (ctx : Session.ctx) id value =
  let core = e.core in
  let matching (o : Session.obligation) =
    Term.tick core;
    match o.obligation_meta with
    | Term.VFlex (m, _)
      when m = id
           && o.obligation_ctx.env == ctx.env
           && Term.equal_terms
                (Session.quote e ctx value)
                (Session.quote e ctx o.obligation_meta) ->
        Some (Eval.force core o.obligation_type)
    | _ -> None
  in
  List.find_map matching e.obligations

(* A freshly supplied family can still be waiting for unification.
   Split just its last application from the captured context. *)
let applied_sort (r : Tc_run.t) (ctx : Session.ctx) id index prefix =
  let core = r.e.core in
  if not (Tc_run.at_origin r ctx) then None
  else
    match pending_type r.e ctx id (Term.VFlex (id, prefix)) with
    | Some (Term.VPi (binder, _, body))
      when binder.visibility = Term.Explicit
           && not (binder.irrelevant || binder.erased) -> (
        match
          Eval.force core
            (Eval.instantiate core body (Eval.force_operand core index))
        with
        | Term.VSort (Term.VUniverse _) as sort -> Some sort
        | _ -> None)
    | _ -> None

(* The pending obligation can describe the carrier itself rather than
   a family applied to one more argument. Keep the exact context spine. *)
let pending_sort (r : Tc_run.t) (ctx : Session.ctx) id spine =
  if not (Tc_run.at_origin r ctx) then None
  else
    match pending_type r.e ctx id (Term.VFlex (id, spine)) with
    | Some (Term.VSort (Term.VUniverse _) as sort) -> Some sort
    | _ -> (
        match spine with
        | Term.EApp index :: prefix -> applied_sort r ctx id index prefix
        | _ -> None)

(* A checked family can range over a carrier whose type is recorded
   by a pending obligation. Use its sort only for that exact application
   in its original context. Leave the obligation for the solver. *)
let component_sort (r : Tc_run.t) (ctx : Session.ctx) value =
  let e = r.e and core = r.e.core in
  let fallback () = Queries.sort_of r ctx value in
  match Eval.force core value with
  | Term.VFlex (id, spine) -> (
      match pending_sort r ctx id spine with
      | Some sort -> sort
      | None -> fallback ())
  | Term.VPi (_, domain, body) when Tc_run.at_origin r ctx -> (
      match
        ( Eval.force core domain,
          Eval.force core
            (Eval.instantiate core body (Term.VRigid (ctx.level, []))) )
      with
      | (Term.VFlex (id, _) as carrier), Term.VSort (Term.VUniverse level)
        when not (Term.free_in 0 (Eval.quote core (ctx.level + 1) level)) -> (
          match pending_type e ctx id carrier with
          | Some (Term.VSort (Term.VUniverse _ as sort)) ->
              Term.VSort
                (Unify.pi_sort core ctx.level sort
                   (Term.VUniverse (Eval.level_successor core level)))
          | _ -> fallback ())
      | _ -> fallback ())
  | _ -> fallback ()

(* A helper can lose the syntax of a product even with a known domain.
   A telescope can bind a family over a pending carrier and then use
   that family at a pending index. Keep each component in its scope. *)
let open_product (r : Tc_run.t) (ctx : Session.ctx) source value =
  let e = r.e and kit = r.kit in
  let core = e.core in
  match source with
  | Term.VDef (id, [ Term.EApp key ])
    when id = Term.erased && Tc_run.unrestricted r && Tc_run.plain_numbering r
         && not (r.speculating || Eval.rewriting_active core) -> (
      match (Eval.force_operand core key, Eval.force core value) with
      | Term.VLit (Term.Metavariable index), Term.VPi (binder, input, body)
        when binder.visibility = Term.Explicit
             && not (binder.irrelevant || binder.erased) -> (
          let scoped = function
            | Tc_run.Original_context -> Tc_run.at_origin r ctx
            | Tc_run.Product_component _ as origin ->
                Reflection_holes.check_scope r ctx origin;
                true
            | _ -> false
          in
          let available domain =
            (not (Instances.exists_meta (fun _ -> true) domain))
            ||
            match Eval.force core input with
            | Term.VFlex (id, spine) ->
                Option.is_some (pending_sort r ctx id spine)
            | Term.VPi (b, _, _) ->
                b.visibility = Term.Explicit && not (b.irrelevant || b.erased)
            | Term.VRigid (slot, [ Term.EApp x ])
              when slot >= 0 && slot < ctx.level
                   && Quotation.variable_slot core ctx.level ctx.env
                        (ctx.level - 1 - slot) -> (
                match Eval.force_operand core x with
                | Term.VFlex _ -> true
                | _ -> false)
            | _ -> false
          in
          match Hashtbl.find_opt r.stand_ins index with
          | Some (Term.Pi (b, domain, _), _, level, origin)
            when level = ctx.level && scoped origin && b.name = binder.name
                 && b.visibility = binder.visibility
                 && (not (b.irrelevant || b.erased))
                 && available domain ->
              let scope = Session.bind e ctx binder.name binder input in
              let result =
                Eval.instantiate core body (Term.VRigid (level, []))
              in
              let opaque scope value =
                let sort = lazy (component_sort r scope value) in
                Session.quote e scope
                  (Tc_run.withhold_as (Tc_run.Product_component scope) r scope
                     value sort)
              in
              let domain = Quotation.arg kit binder (opaque ctx input) in
              let codomain =
                Quotation.abstraction kit binder (opaque scope result)
              in
              Some
                (Session.eval e ctx
                   (Quotation.construct kit.pi [ domain; codomain ]))
          | _ -> None)
      | _ -> None)
  | _ -> None

(* Weak head reduction preserves the checked endpoints of an equality.
   Their visible arguments can have syntax even if the two implicit
   arguments contain stand-ins. Never read those back as syntax. *)
let reduced_equality (r : Tc_run.t) (ctx : Session.ctx) source term value =
  let e = r.e and kit = r.kit in
  let constructor x =
    match Term.spine_view [] x with Term.Con _, _ -> true | _ -> false
  in
  match Term.spine_view [] term with
  | Term.Def id, [ _; _; x; y ]
    when Session.builtin e "EQUALITY" = Some id
         && constructor x && constructor y && Tc_run.at_origin r ctx
         && Tc_run.unrestricted r && Tc_run.plain_numbering r
         && not (Eval.rewriting_active e.core) -> (
      match (Values.view r source, Eval.force e.core value) with
      | ( Term.VCon (tag, [ _; fields ]),
          Term.VDef
            (head, [ Term.EApp _; Term.EApp _; Term.EApp ty; Term.EApp lvl ]) )
        when tag = kit.def && head = id -> (
          match Values.items r (Eval.force_operand e.core fields) with
          | [ _; _; a; b ]
            when Queries.can_reflect r a && Queries.can_reflect r b -> (
              let level = Eval.force_operand e.core lvl in
              let carrier = Eval.force_operand e.core ty in
              let endpoint t =
                Quotation.reflect_tc_term ~operand:true e ctx kit t
                  (lazy carrier)
              in
              match (endpoint x, endpoint y) with
              | Some x, Some y ->
                  let prefix =
                    Reflected_clauses.opaque_arguments r ctx
                      (Term.global e.core id).type_value [ level; carrier ]
                  in
                  let field = Quotation.arg kit (Term.explicit "_") in
                  let args =
                    Quotation.list kit (prefix @ [ field x; field y ])
                  in
                  let name = Term.Lit (Term.Name (Term.Defined_name id)) in
                  Some
                    (Session.eval e ctx
                       (Quotation.construct kit.def [ name; args ]))
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None

(* Agda's [checkType] of an unknown term: a new hole. *)
let checked_hole (r : Tc_run.t) (ctx : Session.ctx) type_ =
  let e = r.e in
  let domain, source =
    match Values.view r type_ with
    | Term.VCon (ty, []) when ty = r.kit.unknown ->
        (* The descriptor can live in Setω. Infer it from use. *)
        (Session.eval e ctx (Session.fresh_meta e ctx), None)
    | _ ->
        let domain = fst (Reflected_terms.type_of r ctx type_) in
        let source = Reflection_holes.checked_source r ctx domain in
        (Session.eval e ctx domain, source)
  in
  Reflection_holes.local_hole r ctx
    (Metas.typed_meta e ctx r.token domain)
    domain source

(* A checked global without arguments keeps its name in the result of
   checkType. Evaluating it first can turn a record builder into a large
   constructor with no trace of the source definition. *)
let check_type (r : Tc_run.t) (ctx : Session.ctx) term expected =
  let e = r.e in
  if Tc_run.restricts_functions r then Excluded_definitions.refuse r;
  let normalising = !(r.normalising) && Queries.can_reflect r term in
  let first = Term.meta_count e.core in
  let type_ =
    Session.eval e ctx (fst (Reflected_terms.type_of r ctx expected))
  in
  let trial =
    if not r.speculating then None
    else
      match Values.view r term with
      | Term.VCon (id, [ _; _ ])
        when Some id = Session.builtin e "AGDATERMEXTLAM" ->
          Split_inquiries.check r ctx first term type_
      | _ -> None
  in
  match trial with
  | Some value -> value
  | None -> (
      let checked = Reflected_terms.unreflect r ctx term type_ in
      let result =
        match checked with
        | Term.Def id
          when id >= 0
               && id < e.core.scope.completed_globals
               && (not !(r.normalising)) && Tc_run.unrestricted r
               && r.kit.order = None
               && (not (Eval.rewriting_active e.core))
               && Reflected_terms.free_parameters r ctx id = 0 ->
            Quotation.reflect_tc_term e ctx r.kit checked (lazy type_)
        | _ -> None
      in
      match result with
      | Some source -> Session.eval e ctx source
      | None ->
          Queries.quote_value r ctx ~normalising
            (Session.eval e ctx checked)
            (lazy type_))

let equality (r : Tc_run.t) (ctx : Session.ctx) domain value sort =
  let e = r.e in
  match Term.spine_view [] domain with
  | Term.Def id, [ _; _; _; _ ] when Session.builtin e "EQUALITY" = Some id ->
      let source = Unify.instantiate_solved e.core ctx.level domain in
      if Unify.convertible e.core ctx.level (Session.eval e ctx source) value
      then Quotation.reflect_tc_term e ctx r.kit source sort
      else None
  | _ -> None

(* A direct proof name has no operand substitutions. Retain the
   signatures of its endpoints even if they compute to the same value. *)
let global_equality (r : Tc_run.t) (ctx : Session.ctx) id signature value sort =
  if
    id >= 0
    && id < r.e.core.scope.completed_globals
    && Tc_run.unrestricted r && Tc_run.plain_numbering r && (not r.speculating)
    && Tc_run.at_origin r ctx
    && (not (Eval.rewriting_active r.e.core))
    && Reflected_terms.free_parameters r ctx id = 0
  then equality r ctx signature value sort
  else None

(* An operator's token need not begin the clause. Only the root of the
   resolved application can use the checked result of that clause. *)
let operator_goal (r : Tc_run.t) (ctx : Session.ctx) (p : Session.problem)
    checked m =
  let e = r.e in
  match (p.rows, Session.Generated.min_binding_opt !(r.holes)) with
  | [ row ], Some (first, (hole, target, scope, _))
    when first = m && hole == checked
         && (not (Term.meta_solved e.core m))
         && scope.env == ctx.env && e.operand_goal = None
         && e.active_copatterns = []
         && Unify.convertible e.core ctx.level target p.target -> (
      match row.rhs.node.body with
      | Some ({ form = Parse.Raw_app _; _ } as expr) -> (
          match Operators.tree_of e ctx expr with
          | Mixfix.Operator (_, origin, _) -> origin.first = r.token
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Keep both the application at the checked result and the dependent
   endpoints of an equality parameter. Require the same unsplit clause
   and verify conversion in the original environment. *)
let written (r : Tc_run.t) (ctx : Session.ctx) term value sort =
  let e = r.e in
  let core = e.core in
  let reflect source =
    let source = Unify.instantiate_solved core ctx.level source in
    if Unify.convertible core ctx.level (Session.eval e ctx source) value then
      Quotation.reflect_tc_term e ctx r.kit source sort
    else None
  in
  match e.clause_source with
  | This p
    when p.owner >= 0 && p.boundaries = [] && p.ctx.env == ctx.env
         && Tc_run.at_origin r ctx && Tc_run.unrestricted r
         && Tc_run.plain_numbering r && (not r.speculating)
         && e.instance_obligations = []
         && (not (Eval.rewriting_active core))
         && Reflected_clauses.direct_slots p -> (
      let signature = (Term.global core p.owner).type_ in
      match Term.spine_view [] term with
      | Term.Meta m, _ when p.flexible > 0 -> (
          match (p.rows, Session.Generated.min_binding_opt !(r.holes)) with
          | [ row ], Some (first, (hole, _, scope, _))
            when m = first && hole == term && scope.env == ctx.env
                 && (not (Term.meta_solved core m))
                 && e.operand_goal = None
                 && Option.fold ~none:false
                      ~some:(fun (expr : Parse.expr) -> expr.first = r.token)
                      row.rhs.node.body ->
              Option.bind
                (Quotation.signature_in_context core ctx ctx.level signature)
                (fun source ->
                  let source = Unify.instantiate_solved core ctx.level source in
                  if
                    Unify.convertible core ctx.level
                      (Session.eval e ctx source)
                      value
                  then
                    Reflection_definitions.applied_field ~reduce:false r ctx
                      source value sort
                  else None)
          | _ -> None)
      | Term.Meta m, _ when operator_goal r ctx p term m -> (
          match Quotation.signature_in_context core ctx ctx.level signature with
          | Some source -> (
              match Term.spine_view [] source with
              | Term.Def _, _ -> reflect source
              | _ -> None)
          | _ -> None)
      | Term.Var index, []
        when p.flexible = 0 && index >= 0 && index < ctx.level
             && Quotation.variable_slot core ctx.level ctx.env index -> (
          let slot = ctx.level - 1 - index in
          match Quotation.signature_in_context core ctx slot signature with
          | Some (Term.Pi (_, domain, _)) -> equality r ctx domain value sort
          | _ -> None)
      | _ -> None)
  | _ -> None

let clause_type r ctx checked value sort =
  match Clause_goals.recover r ctx checked value sort with
  | Some _ as result -> result
  | None -> written r ctx checked value sort
