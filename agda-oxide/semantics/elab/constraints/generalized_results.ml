module Terms = Generalized_terms
module Written = Generalized_written

(* What a constructor's result may still determine: the signature, its
   context and the variables made for it. *)
type scope = {
  e : Session.state;
  ctx : Session.ctx;
  g : Session.generalization;
}

let dependency { e; g; _ } meta =
  List.exists
    (fun (other, _, _) ->
      Term.tick e.core;
      other = meta)
    g.created
  && not (Written.is_written e g meta)

(* A record parameter may have expanded to a constructor before
   generalization. Its fields can include both inherited indices and
   ordinary implicits. Do not solve the fields of a written variable. *)
let inferred_record ({ e; ctx; g } as scope) level head value =
  let core = e.core in
  match Session.datatype_of e (Session.constructor_of e head).Term.datatype with
  | Some { Term.record = true; eta = true; defined = true; _ } ->
      let fields = Terms.open_metas e (Eval.quote core level value) in
      let is_field meta = Unify.contains core meta fields in
      let written (_, variable, _) =
        Term.tick core;
        match Eval.force core variable with
        | Term.VFlex (meta, _) -> is_field meta
        | Term.VCon _ as record ->
            List.exists is_field
              (Terms.open_metas e (Session.quote e ctx record))
        | _ -> false
      in
      List.exists (dependency scope) fields
      && not (List.exists written g.instances)
  | _ -> false

(* An implicit result parameter may have been created under a local
   binder and then weakened under more fields. Its original arguments
   are still variables, with gaps for inaccessible binders. *)
let weakened { e; ctx; _ } spine =
  let is_variable = function
    | Term.EApp { operand_raw = Term.VRigid (_, []); _ } ->
        Term.tick e.core;
        true
    | _ -> false
  in
  List.compare_length_with spine ctx.level > 0
  && List.for_all is_variable (Eval.observed_spine e.core spine)

(* Even without local fields an omitted parameter can block a family
   such as [T (allowed ?v)]. Fix it before the index in a generalized
   witness [p : T _] becomes a separate rigid field. *)
let fresh_parameter ({ e; ctx; g } as scope) meta spine =
  Term.postponed e.core <> []
  && Term.meta_birth e.core meta >= g.mark
  && (Terms.applies_context e.core ctx.level spine || weakened scope spine)
  && not (Written.is_written e g meta)

let is_inferred scope level argument =
  match Eval.force scope.e.core argument with
  | Term.VFlex (meta, spine) ->
      dependency scope meta || fresh_parameter scope meta spine
  | Term.VCon (head, _) as record -> inferred_record scope level head record
  | _ -> false

(* Equate the inferred parameters of the result with those declared. *)
let rec constrain_result ({ e; ctx; _ } as scope) id level value =
  let core = e.core in
  Term.tick core;
  match Eval.force core value with
  | Term.VPi (_, _, body) ->
      constrain_result scope id (level + 1)
        (Eval.instantiate core body (Term.VRigid (level, [])))
  | Term.VDef (target, spine) when target = id ->
      List.iteri
        (fun slot argument ->
          if slot < ctx.level && is_inferred scope level argument then
            ignore
              (Unify.try_equate core level argument
                 (Context.slot_value core ctx slot)))
        (Session.arguments_of_spine e spine)
  | _ -> ()

(* A constructor result can determine a dependency of a variable's type.
   In [c : D A] with [A : Set ℓ], the omitted parameter of [D] fixes
   [A.ℓ] before it becomes a separate field. A variable written in the
   signature stays rigid here, including when solved to a dependency.
   The complete result check still runs after generalization. *)
let constrain_constructor (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) id term =
  (* Each named instance contributed one entry. Only dependencies can
     have contributed any more. *)
  if ctx.level > 0 && List.compare_lengths g.created g.instances > 0 then
    constrain_result { e; ctx; g } id ctx.level (Session.eval e ctx term)

(* Overloaded points and untyped endpoint fields can both leave the
   carrier of a path constructor open. Use the declared parameters to
   constrain a fresh carrier. Datatypes still checks the full
   result, endpoints and positivity after generalization. *)
let constrain_path_carrier e (ctx : Session.ctx) g first id term =
  let rec result level value =
    Term.tick e.Session.core;
    match Eval.force e.core value with
    | Term.VPi (_, _, closure) ->
        result (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | other -> (
        match Session.path_type e other with
        | None -> ()
        | Some (_, family, _, _) -> (
            match
              Eval.force e.core
                (Eval.apply e.core family (Term.VRigid (level, [])))
            with
            | Term.VFlex (meta, _) as carrier
              when meta >= first && not (Written.is_written e g meta) ->
                let target =
                  Term.VDef (id, List.map (fun cell -> Term.EApp cell) ctx.env)
                in
                ignore (Unify.try_equate e.core (level + 1) carrier target)
            | nested when Option.is_some (Session.path_type e nested) ->
                (* An overloaded line inside a square waits for the
                   innermost path's carrier, under both coordinates. *)
                result (level + 1) nested
            | _ -> ()))
  in
  match Session.datatype_of e id with
  | Some info when info.Term.indices = 0 && info.parameters = ctx.level ->
      result ctx.level (Session.eval e ctx term)
  | _ -> ()
