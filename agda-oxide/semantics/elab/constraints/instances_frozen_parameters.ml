(* In a telescope of plain written levels there are no inferred
   dependencies to distinguish from the written parameters. *)
let rec written_levels e levels instances =
  match (levels, instances) with
  | [], [] -> true
  | ( (id, _, Term.VDef (head, [])) :: levels,
      (_, Term.VFlex (written, _), _) :: instances ) ->
      Term.tick e.Session.core;
      head = Term.level_type && id = written
      && (not (Term.meta_solved e.core id))
      && written_levels e levels instances
  | _ -> false

let freeze_parameters (e : Session.state) (g : Session.generalization) protect =
  let core = e.core in
  match List.fold_left protect [] g.instances with
  | [] -> false
  | exception Exit -> false
  | ids ->
      (* Do not specialize an unrelated open parameter. *)
      let ready (id, _, type_) =
        Term.tick core;
        Term.meta_solved core id
        ||
        match type_ with
        | Term.VDef (head, []) when head = Term.level_type -> true
        | _ ->
            List.exists
              (fun written ->
                Term.tick core;
                id = written)
              ids
      in
      List.for_all ready g.created
      &&
      (List.iter (Term.freeze_meta core) ids;
       true)

(* A written type, family or binary relation has no instance fields.
   Protect both the variable and its result level. A level introduced
   for the inferred domain of a family may still depend on an earlier
   projection, so leave it for ordinary generalization. *)
let family_parameters (e : Session.state) (g : Session.generalization) =
  let core = e.core in
  let protect acc (_, variable, type_) =
    Term.tick core;
    let rec result slot ty =
      match Eval.force core ty with
      | Term.VPi ({ visibility = Term.Explicit; _ }, _, body) when slot < 2 ->
          result (slot + 1)
            (Eval.instantiate core body (Term.VRigid (slot, [])))
      | other -> other
    in
    let type_ = result 0 type_ in
    match (variable, type_) with
    | Term.VFlex (id, []), Term.VSort (Term.VUniverse (Term.VFlex (level, [])))
      when (not (Term.meta_solved core id || Term.meta_solved core level))
           && List.exists
                (fun (candidate, _, ty) ->
                  Term.tick core;
                  candidate = level
                  &&
                  match ty with
                  | Term.VDef (head, []) -> head = Term.level_type
                  | _ -> false)
                g.created ->
        id :: level :: acc
    | _ -> raise_notrace Exit
  in
  freeze_parameters e g protect

let non_eta_record e = function
  | Term.VDef (head, _) when head >= 0 -> (
      match Session.datatype_of e head with
      | Some { defined = true; record = true; eta = false; _ } -> true
      | _ -> false)
  | _ -> false

let written_record (e : Session.state) (g : Session.generalization) id =
  List.exists
    (fun (_, value, ty) ->
      Term.tick e.core;
      match value with
      | Term.VFlex (m, []) when m = id ->
          non_eta_record e (Eval.force e.core ty)
      | _ -> false)
    g.instances

(* A non-eta record contributes no local instance fields. A parameter
   whose type is a direct projection of such a record is abstract too.
   Keep written parameters rigid during action lookup, leaving inferred
   universe parameters available to the remaining signature. *)
let record_parameters (e : Session.state) (g : Session.generalization) =
  let core = e.core in
  let protect ids (_, value, ty) =
    Term.tick core;
    match value with
    | Term.VFlex (id, []) when not (Term.meta_solved core id) -> (
        match Eval.force core ty with
        | Term.VFlex (m, [ Term.EProj _ ]) when written_record e g m ->
            id :: ids
        | ty when non_eta_record e ty -> id :: ids
        | _ -> raise_notrace Exit)
    | _ -> raise_notrace Exit
  in
  freeze_parameters e g protect

let frozen_levels (e : Session.state) =
  match e.generalizing with
  | Some ({ created = _ :: _; _ } as g) ->
      written_levels e g.created g.instances
      && List.for_all (fun (id, _, _) -> Term.meta_frozen e.core id) g.created
  | _ -> false

let frozen_field (e : Session.state) meta elims =
  Term.meta_frozen e.core meta
  && (not (Eval.rewriting_active e.core))
  &&
  match e.generalizing with
  | Some g when g.outer.level = 0 && e.field_record = None ->
      let rec projected = function
        | Term.EApp _ :: rest ->
            Term.tick e.core;
            projected rest
        | [ Term.EProj _ ] -> true
        | _ -> false
      in
      projected elims && written_record e g meta
  | _ -> false

let freeze (e : Session.state) ~projection (g : Session.generalization) =
  if written_levels e g.created g.instances then (
    List.iter (fun (id, _, _) -> Term.freeze_meta e.core id) g.created;
    true)
  else
    g.outer.level = 0
    && Options.cubical e.options <> `None
    &&
    if projection then family_parameters e g
    else
      e.field_record = None
      && Term.postponed e.core = []
      && (not (Eval.rewriting_active e.core))
      && record_parameters e g
