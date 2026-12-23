(* Agda's [getInstances] for a closed goal at a datatype. Hidden arguments of
   a candidate are compared in a reversible trial. *)

module Values = Reflection_values

let refuse (r : Tc_run.t) =
  Session.unsupported r.e r.token "getInstances outside a closed global search"

(* The unsolved hole [meta] of this run, with its type. *)
let queried_goal (r : Tc_run.t) (ctx : Session.ctx) meta =
  match Values.view r meta with
  | Term.VLit (Term.Metavariable id) -> (
      match Session.Generated.find_opt id !(r.holes) with
      | Some (_, goal, scope, _)
        when scope.env == ctx.env && not (Term.meta_solved r.e.core id) ->
          r.queried := (id, None);
          goal
      | _ -> refuse r)
  | _ -> refuse r

let datatype_head (r : Tc_run.t) (ctx : Session.ctx) goal =
  let e = r.e in
  let quoted = Eval.quote e.core ctx.level goal in
  if
    Term.free_in_prefix ctx.level quoted
    || Instances.exists_meta (fun _ -> true) quoted
  then refuse r;
  match Eval.force e.core goal with
  | Term.VDef (id, _) when Option.is_some (Session.datatype_of e id) ->
      Instances.Head_def id
  | _ -> refuse r

(* The global instance that [candidate] names, if it fits [goal]. *)
let matching (r : Tc_run.t) (ctx : Session.ctx) goal
    (candidate : Instances.instance_candidate) =
  let e = r.e in
  Term.tick e.core;
  let instance =
    match (candidate.candidate_term, candidate.candidate_global) with
    | Term.Def id, Some global
      when id = global
           && not (Session.erased_reference e candidate.candidate_term) ->
        id
    | _ -> refuse r
  in
  let trial =
    match Eval.force e.core candidate.candidate_type with
    | Term.VDef _ ->
        Unify.probe_equate e.core ctx.level candidate.candidate_type goal
    | Term.VPi _
      when candidate.candidate_parameters = 0
           && not (Options.backtracking_instance_search e.options) ->
        fst (Instances.check ~bound:true e ctx candidate goal)
    | _ -> refuse r
  in
  match trial with
  | Unify.Fits -> Some instance
  | Unify.Different -> None
  | Unify.Waits -> refuse r

(* Quote the original definition, without any trial arguments. Multiple
   matches still require Agda's specialization order. *)
let instances (r : Tc_run.t) (ctx : Session.ctx) meta =
  let e = r.e in
  let goal = queried_goal r ctx meta in
  let head = datatype_head r ctx goal in
  let candidates =
    match Instances.collect e ctx ~relevant:true head with
    | Some candidates -> candidates
    | None -> refuse r
  in
  let terms =
    match List.filter_map (matching r ctx goal) candidates with
    | [] -> []
    | [ id ] ->
        r.queried := (fst !(r.queried), Some id);
        let name = Term.Lit (Term.Name (Term.Defined_name id)) in
        [ Quotation.construct r.kit.def [ name; Term.Con r.kit.nil ] ]
    | _ -> refuse r
  in
  Session.eval e ctx (Quotation.list r.kit terms)
