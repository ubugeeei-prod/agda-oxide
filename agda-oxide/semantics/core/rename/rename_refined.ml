module Inverse = Rename_inverse

(* A sealed family can retain its argument without exposing any clauses.
   A blocked match on another function does not have this property. *)
let family st = function
  | Term.VDef _ -> true
  | Term.VBlocked (id, _, blocker)
    when id >= 0 && id < Term.global_count st && blocker = Term.undefined id
    -> (
      match Term.global st id with
      | {
       sealed = true;
       definition = Function { tree = None; builtin = None; _ };
       _;
      } ->
          true
      | _ -> false)
  | _ -> false

(* Extend [initial] with the untouched projections of one variable that the
   fields of [constructor] at [slot] are, last field first. A field can be a
   constant only when it is fixed, or waits on a rigid match. *)
let untouched_fields ~fixed st (initial @ local) slot constructor values
    = exclave_
  let data = (Term.constructor_info st constructor).Term.datatype in
  let info = Term.datatype_info st data in
  let count = Array.length info.Term.projections in
  let rec check (map @ local) owner changed index = function
    | [] when index = -1 && changed && owner >= 0 ->
        exclave_ Some ((Inverse.record_key slot, constructor) :: map)
    | field :: rest when index >= 0 && not (Term.irrelevant_field info index)
      -> (
        Term.tick st;
        match Eval.force st (Eval.force_operand st field) with
        | Term.VRigid (x, [ Term.EProj (i, id) ])
          when (owner < 0 || x = owner)
               && i = index
               && info.projections.(i) = id
               && not (Inverse.mapped x map) ->
            exclave_
            check
              ((Inverse.projected_key x i, Inverse.field_position slot i) :: map)
              x changed (index - 1) rest
        | Term.VCon (id, [])
          when fixed && (not changed) && index > 0 && id >= 0
               && id < Term.global_count st
               && (Term.constructor_info st id).fields = 0 ->
            (* Later fields can depend on the fixed constructor. *)
            exclave_
            check initial owner true (index - 1) rest
        | Term.VBlocked (_, _, reason) when (not changed) && reason = Term.rigid
          ->
            exclave_ check map owner true (index - 1) rest
        | _ -> None)
    | _ -> None
  in
  if
    count > 1
    && count < Inverse.field_limit
    && info.defined && Term.eta_record st data
  then check initial (-1) false (count - 1) values
  else None

(* Invert a spine of variables and one eta record with a refined field. A
   repeated variable can be present in the context and as an explicit argument,
   but there is no unique parameter for it in the solution. *)
let invert ~fixed st spine = exclave_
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
        | Term.VRigid (x, []) when not (Inverse.projected x map) ->
            let at = if Inverse.mapped x map then Inverse.repeated else slot in
            go ((x, at) :: map) found (slot - 1) rest
        | Term.VCon (id, values) as record
          when match found with None -> true | Some _ -> false -> (
            match untouched_fields ~fixed st map slot id values with
            | Some map -> go map (Some (slot, record)) (slot - 1) rest
            | None -> None)
        | _ -> None)
    | _ -> None
  in
  if st.Term.operand_capture <> None || Eval.rewriting_active st then None
  else go [] None (arity - 1) spine
