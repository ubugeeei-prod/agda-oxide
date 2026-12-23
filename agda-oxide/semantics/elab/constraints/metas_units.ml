(* Pruning replaces a metavariable with one that uses fewer variables.
   Its type can become known later. Limit the candidate record before
   inspecting the types of any fields in the smaller context. *)
let pruned_record e original found type_ ~max_fields =
  Term.meta_birth e.Session.core found = original
  && (not (Session.Ids.mem e.session.kept_types original))
  &&
  match Eval.force e.core type_ with
  | Term.VDef (data, _) -> (
      match Session.datatype_of e data with
      | Some
          {
            Term.record = true;
            Term.defined = true;
            Term.eta = true;
            Term.constructors = [| id |];
            _;
          } ->
          (Session.constructor_of e id).Term.fields <= max_fields
      | _ -> false)
  | _ -> false

let pruned_unit e original found type_ =
  pruned_record e original found type_ ~max_fields:0

(* Only the original all-application spine can use the closed inhabitant
   of a unit or its wrapper without inverting a captured pair. *)
let solve_unit (e : Session.state) meta (info : Term.datatype)
    (o : Session.obligation) =
  let st = e.core in
  let rec arguments n captured = function
    | Term.EApp { Term.operand_raw = Term.VCon (id, [ _; _ ]) } :: rest ->
        Term.tick st;
        let data = (Term.constructor_info st id).Term.datatype in
        arguments (n + 1) (captured || Term.eta_record st data) rest
    | Term.EApp _ :: rest ->
        Term.tick st;
        arguments (n + 1) captured rest
    | [] when captured -> (
        match
          Unify.singleton_term st o.obligation_ctx.level o.obligation_type
        with
        | Some ((Term.Con _ | Term.App (Term.Con _, Term.Con _)) as body) ->
            Unify.install st meta n body
        | _ -> false)
    | _ -> false
  in
  match o.obligation_meta with
  | Term.VFlex (id, spine)
    when id = meta
         && Array.length info.projections <= 1
         && (not (Term.meta_solved st meta))
         && st.operand_capture = None
         && (not st.scope.reading_line)
         && not (Eval.rewriting_active st) ->
      arguments 0 false spine
  | _ -> false

(* Pruning under a lambda can leave its body as a fresh hole with
   the original birth. A fieldless eta record and a wrapper of one
   both have closed constructor terms. Do not synthesize erased
   placeholders or introduce field obligations in the smaller scope. *)
let solve_pruned_body e ctx original found value expected =
  original >= 0 && original <> found
  && (not (Term.meta_frozen e.Session.core found))
  && pruned_record e original found expected ~max_fields:1
  &&
  match Unify.singleton_term e.core ctx.Context.level expected with
  | Some ((Term.Con _ | Term.App (Term.Con _, Term.Con _)) as term) ->
      Unify.try_equate e.core ctx.level value (Session.eval e ctx term)
  | _ -> false
