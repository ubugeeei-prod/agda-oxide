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

(* A written type or unary family cannot contribute instance fields.
   Protect both the variable and its result level. A level introduced
   for the inferred domain of a family may still depend on an earlier
   projection, so leave it for ordinary generalization. *)
let family_parameters (e : Session.state) (g : Session.generalization) =
  let core = e.core in
  let protect acc (_, variable, type_) =
    Term.tick core;
    let type_ =
      match Eval.force core type_ with
      | Term.VPi ({ visibility = Term.Explicit; _ }, _, body) ->
          Eval.instantiate core body (Term.VRigid (0, []))
      | other -> other
    in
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
  match List.fold_left protect [] g.instances with
  | [] -> false
  | exception Exit -> false
  | ids ->
      (* An open carrier of a family is a separate parameter. Searching
         early could specialize it to a different written type. *)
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

let freeze (e : Session.state) ~projection (g : Session.generalization) =
  if written_levels e g.created g.instances then (
    List.iter (fun (id, _, _) -> Term.freeze_meta e.core id) g.created;
    true)
  else
    projection && g.outer.level = 0
    && Options.cubical e.options <> `None
    && family_parameters e g
