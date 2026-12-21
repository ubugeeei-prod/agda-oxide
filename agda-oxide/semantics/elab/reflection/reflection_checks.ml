module Values = Reflection_values
module Queries = Reflection_queries

(* A checked global without arguments keeps its name in the result of
   checkType. Evaluating it first can turn a record builder into a large
   constructor with no trace of the source definition. *)
let check_type (r : Values.run) (ctx : Session.ctx) term expected =
  let e = r.e in
  if Values.restricts_functions r then Reflection_declarations.restricted r;
  let normalising = !(r.normalising) && Queries.can_reflect r term in
  let type_ =
    Session.eval e ctx (fst (Reflected_terms.type_of r ctx expected))
  in
  let checked = Reflected_terms.unreflect r ctx term type_ in
  let result =
    match checked with
    | Term.Def id
      when id >= 0
           && id < e.core.scope.completed_globals
           && (not !(r.normalising))
           && r.excluded = Values.No_exclusions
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
        (lazy type_)

let equality (r : Values.run) (ctx : Session.ctx) domain value sort =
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
let global_equality (r : Values.run) (ctx : Session.ctx) id signature value sort
    =
  if
    id >= 0
    && id < r.e.core.scope.completed_globals
    && r.excluded = Values.No_exclusions
    && r.kit.order = None && r.clause = None && r.inserted = []
    && (not r.speculating) && r.origin.env == ctx.env
    && (not (Eval.rewriting_active r.e.core))
    && Reflected_terms.free_parameters r ctx id = 0
  then equality r ctx signature value sort
  else None

(* An operator's token need not begin the clause. Only the root of the
   resolved application can use the checked result of that clause. *)
let operator_goal (r : Values.run) (ctx : Session.ctx) (p : Session.problem)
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
let written (r : Values.run) (ctx : Session.ctx) term value sort =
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
    when p.owner >= 0 && p.flexible = 0 && p.boundaries = []
         && p.ctx.env == ctx.env && r.origin.env == ctx.env
         && r.excluded = Values.No_exclusions
         && r.kit.order = None && r.clause = None && r.inserted = []
         && (not r.speculating)
         && e.instance_obligations = []
         && (not (Eval.rewriting_active core))
         && Reflected_clauses.direct_slots p -> (
      let signature = (Term.global core p.owner).type_ in
      match Term.spine_view [] term with
      | Term.Meta m, _ when operator_goal r ctx p term m -> (
          match Quotation.signature_in_context core ctx ctx.level signature with
          | Some source -> (
              match Term.spine_view [] source with
              | Term.Def _, _ -> reflect source
              | _ -> None)
          | _ -> None)
      | Term.Var index, []
        when index >= 0 && index < ctx.level
             && Quotation.variable_slot core ctx.level ctx.env index -> (
          let slot = ctx.level - 1 - index in
          match Quotation.signature_in_context core ctx slot signature with
          | Some (Term.Pi (_, domain, _)) -> equality r ctx domain value sort
          | _ -> None)
      | _ -> None)
  | _ -> None

let clause_type r ctx checked value sort =
  match Queries.clause_type r ctx checked value sort with
  | Some _ as result -> result
  | None -> written r ctx checked value sort
