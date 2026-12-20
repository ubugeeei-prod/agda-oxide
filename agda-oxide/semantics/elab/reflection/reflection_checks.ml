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
