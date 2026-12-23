(* The numbers that a metaprogram gives to the variables of a context. *)

type search = Found of int | Passed of int

(* Among the first [limit] positions of [ctx]: the position of the variable
   numbered [index], or how many are numbered. Agda numbers the variables of
   the context only, and not the hidden lambdas that unquoting a lambda
   inserted. *)
let search (r : Tc_run.t) (ctx : Session.ctx) ~limit index =
  let rec find remaining position count = function
    | value :: rest when position < limit -> (
        match Eval.force_operand r.e.core value with
        | Term.VRigid (slot, [])
          when slot = ctx.level - 1 - position && not (List.mem slot r.inserted)
          ->
            if remaining = 0 then Found position
            else find (remaining - 1) (position + 1) (count + 1) rest
        | _ -> find remaining (position + 1) count rest)
    | _ -> Passed count
  in
  find index 0 0 ctx.env

(* The index in [ctx] of the variable that Agda numbers [index]. In a
   generated clause, the variables bound in its term come first, then those
   of its telescope, then those of the definition's context. *)
let variable (r : Tc_run.t) (ctx : Session.ctx) index =
  let bound_first ~limit outer =
    match search r ctx ~limit index with
    | Found position -> Some position
    | Passed count -> outer (index - count)
  in
  let at_level level = ctx.level - 1 - level in
  match (r.clause, r.kit.order) with
  | None, None -> bound_first ~limit:ctx.level (fun _ -> None)
  | None, Some order ->
      let limit = ctx.level - Array.length order.ranks in
      if limit < 0 then None
      else
        bound_first ~limit (fun index ->
            let rank = order.prefix - 1 - index in
            if rank < 0 then None else Some (at_level order.slots.(rank)))
  | Some { slots; base; outer }, None ->
      bound_first ~limit:(ctx.level - base) (fun index ->
          let telescope = Array.length slots in
          if index < telescope then Option.map at_level slots.(index)
          else
            Option.map
              (fun position -> ctx.level - outer.level + position)
              (Quotation.agx_index r.e.core outer.level outer.env
                 (index - telescope)))
  | Some _, Some _ -> None

(* [entry slot binder type_] for each numbered variable, newest first. *)
let context_entries (r : Tc_run.t) (ctx : Session.ctx) entry =
  let rec entries slot binders telescope env =
    match (binders, telescope, env) with
    | binder :: binders, type_ :: telescope, value :: env -> (
        let rest () = entries (slot - 1) binders telescope env in
        match Eval.force_operand r.e.core value with
        | Term.VRigid (found, []) when found = slot ->
            entry slot binder type_ :: rest ()
        | _ -> rest ())
    | _ -> []
  in
  match r.kit.order with
  | None -> entries (ctx.level - 1) ctx.binders ctx.telescope ctx.env
  | Some order ->
      if not (Tc_run.at_origin r ctx) then
        Session.unsupported r.e r.token "extending a reordered context";
      Array.fold_left
        (fun rest slot ->
          let index = ctx.level - 1 - slot in
          entry slot (List.nth ctx.binders index) (List.nth ctx.telescope index)
          :: rest)
        [] order.slots
