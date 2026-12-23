(* Agda's [checkType]: elaborate a reflected term against a type, and show the
   checked term again. *)

module Values = Reflection_values
module Queries = Reflection_queries

(* An unknown term is a new hole. *)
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

(* The branches of a pattern lambda that a trial only inspects. *)
let split_inquiry (r : Tc_run.t) ctx first term type_ =
  if not r.speculating then None
  else
    match Values.view r term with
    | Term.VCon (id, [ _; _ ])
      when Some id = Session.builtin r.e "AGDATERMEXTLAM" ->
        Split_inquiries.check r ctx first term type_
    | _ -> None

(* A checked global without arguments keeps its name in the result of
   checkType. Evaluating it first can turn a record builder into a large
   constructor with no trace of the source definition. *)
let global_name (r : Tc_run.t) ctx checked type_ =
  let core = r.e.core in
  match checked with
  | Term.Def id
    when id >= 0
         && id < core.scope.completed_globals
         && (not !(r.normalising)) && Tc_run.unrestricted r
         && r.kit.order = None
         && (not (Eval.rewriting_active core))
         && Reflected_terms.free_parameters r ctx id = 0 ->
      Quotation.reflect_tc_term r.e ctx r.kit checked (lazy type_)
  | _ -> None

let check_type (r : Tc_run.t) (ctx : Session.ctx) term expected =
  let e = r.e in
  if Tc_run.restricts_functions r then Excluded_definitions.refuse r;
  let normalising = !(r.normalising) && Queries.can_reflect r term in
  let first = Term.meta_count e.core in
  let type_ =
    Session.eval e ctx (fst (Reflected_terms.type_of r ctx expected))
  in
  match split_inquiry r ctx first term type_ with
  | Some value -> value
  | None -> (
      let checked = Reflected_terms.unreflect r ctx term type_ in
      match global_name r ctx checked type_ with
      | Some source -> Session.eval e ctx source
      | None ->
          Queries.quote_value r ctx ~normalising
            (Session.eval e ctx checked)
            (lazy type_))
