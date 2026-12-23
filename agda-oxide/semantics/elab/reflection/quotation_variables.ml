(* Agda's context holds variables only. agx also gives a slot to a value
   that a clause defines, such as an argument that a constructor pattern
   takes apart; such a slot evaluates to its value. A slot is a variable
   when it evaluates to itself. *)
let variable_slot core level env index =
  match Eval.force_operand core (List.nth env index) with
  | Term.VRigid (slot, []) -> slot = level - 1 - index
  | _ -> false

(* The de Bruijn index among variables only, as Agda counts it, of the
   variable at index [index]. *)
let agda_index core level env index =
  let rec count found position = function
    | _ when position = index -> found
    | value :: rest ->
        let value = Eval.force_operand core value in
        let found =
          match value with
          | Term.VRigid (slot, []) when slot = level - 1 - position -> found + 1
          | _ -> found
        in
        count found (position + 1) rest
    | [] -> raise (Term.Internal "a variable outside its context")
  in
  count 0 0 env

(* The variables that each surviving binder depends on: how many it waits
   for, and the binders that wait for it. [reorders] says that one of them
   depends on a later variable. *)
type dependencies = {
  live : bool array;
  pending : int array;
  users : int list array;
  reorders : bool;
}

let dependencies e (ctx : Session.ctx) =
  let core = e.Session.core and n = ctx.level in
  let live =
    Array.init n (fun slot -> variable_slot core n ctx.env (n - 1 - slot))
  in
  let pending = Array.make n 0 and users = Array.make n [] in
  let reorders = ref false in
  let visit slot =
    let domain = Lazy.force (List.nth ctx.telescope (n - 1 - slot)) in
    let value = Session.eval e (Context.truncate ctx slot) domain in
    let seen = Array.make n false in
    Context.iter_free_levels n
      (fun used ->
        Term.tick core;
        if not seen.(used) then (
          seen.(used) <- true;
          if used > slot then reorders := true;
          pending.(slot) <- pending.(slot) + 1;
          users.(used) <- slot :: users.(used)))
      (Eval.quote core n value)
  in
  Array.iteri
    (fun slot present ->
      Term.tick core;
      if present then visit slot)
    live;
  { live; pending; users; reorders = !reorders }

(* The live slots so that each follows what it depends on, or nothing when
   some wait for each other. The earliest ready binder comes first, including
   independent variables between the refined hypothesis and its new
   dependency. *)
let ordered core { live; pending; users; _ } =
  let n = Array.length live in
  let ranks = Array.make n (-1) in
  let count =
    Array.fold_left (fun sum live -> if live then sum + 1 else sum) 0 live
  in
  let exception Unavailable in
  let rec ready slot =
    Term.tick core;
    if slot = n then raise Unavailable
    else if live.(slot) && ranks.(slot) < 0 && pending.(slot) = 0 then slot
    else ready (slot + 1)
  in
  let next rank =
    let slot = ready 0 in
    ranks.(slot) <- rank;
    List.iter (fun user -> pending.(user) <- pending.(user) - 1) users.(slot);
    slot
  in
  try
    Some { Quotation_kit.slots = Array.init count next; ranks; prefix = count }
  with Unavailable -> None

(* A split may refine an early variable with a later one. Visit the
   dependencies of each surviving binder before numbering that binder.
   Use the same permutation for goals, context entries and solutions. *)
let context_order e (ctx : Session.ctx) =
  if ctx.level > 256 || List.for_all Fun.id ctx.bound then None
  else
    let dependencies = dependencies e ctx in
    if dependencies.reorders then ordered e.Session.core dependencies else None

(* The index that the reflected term gives the variable at [index]. *)
let reflected_index ({ e; kit; level; env; _ } : Quotation_kit.scope) index =
  match kit.order with
  | Some { ranks; prefix; _ } when level - 1 - index < Array.length ranks ->
      let width = Array.length ranks in
      let rank = ranks.(level - 1 - index) in
      if level < width || rank < 0 || rank >= prefix then
        Session.unsupported e kit.token
          "a variable outside the reflected telescope";
      level - width + prefix - rank - 1
  | _ -> agda_index e.Session.core level env index

(* The index of the variable that Agda numbers [index], if there is one. *)
let agx_index core level env index =
  let rec find remaining position = function
    | [] -> None
    | value :: rest -> (
        let value = Eval.force_operand core value in
        match value with
        | Term.VRigid (slot, []) when slot = level - 1 - position ->
            if remaining = 0 then Some position
            else find (remaining - 1) (position + 1) rest
        | _ -> find remaining (position + 1) rest)
  in
  find index 0 env
