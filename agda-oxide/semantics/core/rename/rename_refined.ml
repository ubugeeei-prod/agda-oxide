(* Recover the untouched projections of one eta record. A repeated
   variable can be present in the context and as an explicit argument,
   but there is no unique parameter for it in the solution. *)
let invert ~fixed st spine = exclave_
  let fields (initial @ local) slot constructor values = exclave_
    let data = (Term.constructor_info st constructor).Term.datatype in
    let info = Term.datatype_info st data in
    let count = Array.length info.Term.projections in
    let rec check (map @ local) owner changed index = function
      | [] when index = -1 && changed && owner >= 0 ->
          exclave_ Some ((Rename_inverse.record_key slot, constructor) :: map)
      | field :: rest when index >= 0 && not (Term.irrelevant_field info index)
        -> (
          Term.tick st;
          match Eval.force st (Eval.force_operand st field) with
          | Term.VRigid (x, [ Term.EProj (i, id) ])
            when (owner < 0 || x = owner)
                 && i = index
                 && info.projections.(i) = id
                 && not (Rename_inverse.mapped x map) ->
              exclave_
              check
                (( Rename_inverse.projected_key x i,
                   Rename_inverse.field_position slot i )
                :: map)
                x changed (index - 1) rest
          | Term.VCon (id, [])
            when fixed && (not changed) && index > 0 && id >= 0
                 && id < Term.global_count st
                 && (Term.constructor_info st id).fields = 0 ->
              (* Later fields can depend on the fixed constructor. *)
              exclave_
              check initial owner true (index - 1) rest
          | Term.VBlocked (_, _, reason)
            when (not changed) && reason = Term.rigid ->
              exclave_ check map owner true (index - 1) rest
          | _ -> None)
      | _ -> None
    in
    if
      count > 1
      && count < Rename_inverse.field_limit
      && info.defined && Term.eta_record st data
    then check initial (-1) false (count - 1) values
    else None
  in
  let arity = List.length spine in
  let rec go (map @ local) (found @ local) slot args = exclave_
    match args with
    | [] -> (
        match found with
        | Some (at, record) -> Some (arity, map, at, record)
        | None -> None)
    | Term.EApp arg :: rest -> (
        Term.tick st;
        match Eval.force st (Eval.force_operand st arg) with
        | Term.VRigid (x, []) when not (Rename_inverse.projected x map) ->
            let at =
              if Rename_inverse.mapped x map then Rename_inverse.repeated
              else slot
            in
            go ((x, at) :: map) found (slot - 1) rest
        | Term.VCon (id, values) as record
          when match found with None -> true | Some _ -> false -> (
            match fields map slot id values with
            | Some map -> go map (Some (slot, record)) (slot - 1) rest
            | None -> None)
        | _ -> None)
    | _ -> None
  in
  if st.Term.operand_capture <> None || Eval.rewriting_active st then None
  else go [] None (arity - 1) spine
