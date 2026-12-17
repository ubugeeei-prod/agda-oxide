(* Observation of a call that a unique-mode session retains. Decision 1353
   routes every structural match on an operand through [observed]. A
   retained call is observed as its reduct, so such a match sees the value
   it saw before calls were retained. [force] is the evaluator's. *)

let[@inline] glued st = function
  | Term.VCall _ | Term.VPending _ -> st.Term.call_inference = Term.Unique
  | _ -> false

let observed force st value = if glued st value then force st value else value

let observed_spine force st spine =
  let glued_cell = function
    | Term.EApp { Term.operand_raw } -> glued st operand_raw
    | Term.EProj _ -> false
  in
  if not (List.exists glued_cell spine) then spine
  else
    List.map
      (function
        | Term.EApp { Term.operand_raw } ->
            Term.EApp { Term.operand_raw = observed force st operand_raw }
        | elim -> elim)
      spine

let observed_fields force st fields =
  if not (List.exists (fun { Term.operand_raw } -> glued st operand_raw) fields)
  then fields
  else
    List.map
      (fun { Term.operand_raw } ->
        { Term.operand_raw = observed force st operand_raw })
      fields
