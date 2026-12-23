(* [reduce] when only one definition may be unfolded, and it is a record field
   whose argument was written as a constructor application. *)

module Values = Reflection_values

type reduction = Projected of Term.value | Exclude of Tc_run.exclusions

(* The term that [reduce term] reduces. *)
let source (r : Tc_run.t) computation =
  let refuse () = Excluded_definitions.refuse r in
  match Eval.force r.e.core computation with
  | Term.VDef (operation, spine)
    when List.assoc_opt operation r.operations = Some "AGDATCMREDUCE" -> (
      match Values.arguments r spine with
      | [ term ] when Reflection_queries.can_reflect r term -> term
      | _ -> refuse ())
  | _ -> refuse ()

(* The record of the field [id], and its position there. *)
let original_field (r : Tc_run.t) id =
  let core = r.e.core in
  let refuse () = Excluded_definitions.refuse r in
  match
    ( Session.Ids.find_opt r.e.session.fields id,
      (Term.global core id).projection_status )
  with
  | Some (record, position), Term.Projection_at _
    when Term.rewrite_rules_for core id = [] ->
      let info = Term.datatype_info core record in
      if
        info.projections.(position) <> id
        || Term.irrelevant_field info position
        || (Term.global core record).sealed
      then refuse ();
      (info, position)
  | _ -> refuse ()

(* The argument at [position] of a [receiver] written with the constructor,
   if it is a bare definition. *)
let written_field (r : Tc_run.t) (info : Term.datatype) position id receiver =
  let core = r.e.core in
  let refuse () = Excluded_definitions.refuse r in
  match Term.spine_view [] receiver with
  | Term.Con constructor, fields
    when constructor = info.constructors.(0)
         && List.length fields = Array.length info.projections
         && Term.rewrite_rules_for core constructor = [] -> (
      match List.nth fields position with
      | Term.Def other as field
        when other >= 0 && other <> id && Term.rewrite_rules_for core other = []
        ->
          field
      | _ -> refuse ())
  | _ -> refuse ()

(* A singleton allow-list permits beta reduction of an original record
   projection. Check the entire reflected application before selecting
   the field, including parameters and the other constructor arguments.
   Leave a different bare definition at the head of the result. *)
let select (r : Tc_run.t) (ctx : Session.ctx) computation id =
  let e = r.e in
  let refuse () = Excluded_definitions.refuse r in
  let info, position = original_field r id in
  let term = source r computation in
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  let checked = Reflected_terms.unreflect ~infer:true r ctx term type_ in
  let checked = Unify.instantiate_solved e.core ctx.level checked in
  let receiver =
    match Term.spine_view [] checked with
    | Term.Def head, arguments
      when head = id && List.length arguments = info.parameters + 1 ->
        List.nth arguments info.parameters
    | _ -> refuse ()
  in
  let field = written_field r info position id receiver in
  match Quotation.reflect_tc_term e ctx r.kit field (lazy type_) with
  | Some shown -> Session.eval e ctx shown
  | None -> refuse ()

(* What [onlyReduceDefs] and [dontReduceDefs] mean for [computation]. *)
let reduce (r : Tc_run.t) ctx options computation =
  let refuse () = Excluded_definitions.refuse r in
  match Values.view r options with
  | Term.VCon (pair, [ flag; names ])
    when pair = Values.sigma_pair r
         && Reflection_queries.boolean r (Values.operand r flag) -> (
      if (not (Tc_run.unrestricted r)) || !(r.normalising) then refuse ();
      match Values.view r (Values.operand r names) with
      | Term.VCon (cons, [ item; tail ]) when cons = r.kit.cons -> (
          match Values.view r (Values.operand r tail) with
          | Term.VCon (nil, []) when nil = r.kit.nil ->
              let id = Values.name r (Values.operand r item) in
              Projected (select r ctx computation id)
          | _ -> refuse ())
      | _ -> refuse ())
  | _ -> Exclude (Excluded_definitions.read r options)
