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

(* In a chain of instances, an earlier choice can leave a level
   variable inside a join. The following premises determine it. *)
let open_family st level = function
  | Term.EApp operand -> (
      match Eval.force st (Eval.force_operand st operand) with
      | Term.VFlex (m, args) ->
          List.compare_length_with args level > 0 && not (Term.meta_frozen st m)
      | Term.VLevel (_, (_ :: _ :: _ as atoms)) ->
          List.exists
            (fun (atom, _) ->
              Term.tick st;
              match Eval.force st atom with
              | Term.VFlex (m, []) -> not (Term.meta_frozen st m)
              | _ -> false)
            atoms
      | Term.VSort (Term.VUniverse u) -> (
          match Eval.force st u with
          | Term.VFlex (m, args) when not (Term.meta_frozen st m) ->
              List.compare_length_with args level < 0
          | _ -> false)
      | _ -> false)
  | Term.EProj _ -> false

(* A function carrier reveals its domain and codomain even when its sort
   exposes only the join of their levels. Use only known small sorts of
   rigid arguments to constrain the candidate's fresh levels. A cumulative
   universe would give a bound instead of an equality. *)
let infer_carrier_level e ctx (argument, level) =
  Term.tick e.Session.core;
  let carrier = Eval.force e.core (Session.eval e ctx argument) in
  let rigid =
    match carrier with
    | Term.VPi ({ visibility = Term.Explicit; _ }, domain, body) -> (
        (* The element of a pointwise notation can itself be a
           predicate. Its sort includes both the domain and Set. *)
        match Eval.force e.core domain with
        | Term.VRigid (_, []) -> (
            match
              Eval.force e.core
                (Eval.instantiate e.core body
                   (Term.VRigid (ctx.Context.level, [])))
            with
            | Term.VSort (Term.VUniverse _) -> true
            | _ -> false)
        | _ -> false)
    | Term.VRigid (_, []) | Term.VSort (Term.VUniverse _) | Term.VFlex (_, [])
      ->
        true
    | Term.VDef (id, _) when id >= 0 -> (
        (* A datatype application can itself live at a join, as in
           [(A ⊎ B) → Set ℓ]. Read its instantiated result sort. *)
        match (Term.global e.core id).definition with
        | Term.Datatype { defined = true; _ } -> true
        | _ -> false)
    | _ -> false
  in
  if rigid then
    match Session.type_of e ctx carrier with
    | Some (Term.VSort (Term.VUniverse actual)) ->
        Unify.equate e.core ctx.level level actual
    | _ -> ()

(* A closed datatype can fix its level before any candidate trial. *)
let infer_class_level e ctx target =
  let st = e.Session.core in
  let constrain level carrier =
    match Eval.force st (Eval.force_operand st level) with
    | Term.VFlex (meta, _) as level when not (Term.meta_frozen st meta) -> (
        match Eval.force st (Eval.force_operand st carrier) with
        | Term.VDef (id, []) when id >= 0 -> (
            match Term.global st id with
            | {
             definition = Term.Datatype _;
             type_value =
               Term.VSort (Term.VUniverse (Term.VLevel (_, []) as actual));
             _;
            } ->
                ignore (Unify.try_equate st ctx.Context.level level actual)
            | _ -> ())
        | _ -> ())
    | _ -> ()
  in
  match target with
  | Term.VDef (head, [ Term.EApp carrier; Term.EApp level ])
    when head >= 0 && st.postponed <> [] && st.operand_capture = None
         && Options.cubical e.options <> `None
         && not (Options.cumulativity e.options || Eval.rewriting_active st)
    -> (
      match (Term.global st head).type_ with
      | Term.Pi
          (_, Term.Def l, Term.Pi (_, Term.Sort (Term.Universe (Term.Var 0)), _))
        when l = Term.level_type ->
          constrain level carrier
      | _ -> ())
  | _ -> ()
