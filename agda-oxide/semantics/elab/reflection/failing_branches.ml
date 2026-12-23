(* Failing a branch of [catchTC] as soon as one of its postponed equations
   cannot hold. *)

(* A sealed function is a neutral head here. Its own clauses cannot become
   available to this trial. Preserve genuine missing clauses and indirect
   blockers. *)
let neutral_head core value =
  match Eval.force core value with
  | Term.VBlocked (id, spine, blocker)
    when blocker = Term.undefined id && (Term.global core id).sealed ->
      Term.VDef (id, spine)
  | value -> value

(* The levels of a spine of bare variables. *)
let bare_variables core spine =
  let rec collect levels = function
    | [] -> Some levels
    | Term.EApp { Term.operand_raw = Term.VRigid (level, []) } :: rest ->
        Term.tick core;
        collect (level :: levels) rest
    | _ -> None
  in
  collect [] (Eval.observed_spine core spine)

(* Whether [value] needs a variable that the metavariable [flex] does not
   see. Only a spine of bare variables gives an exact scope. *)
let escapes core level flex value =
  match Eval.force core flex with
  | Term.VFlex (_, spine) -> (
      match bare_variables core spine with
      | Some levels ->
          Unify.rigid_outside core level levels (neutral_head core value)
      | None -> false)
  | _ -> false

(* A constructor candidate can require a constant family to depend on a
   fresh binder. Fail that candidate before recursing on its arguments. *)
let settle core =
  Unify.wake core;
  let impossible (equation : Term.postponed) =
    (not (Unify.waits_on_guard core equation))
    && (escapes core equation.level equation.left equation.right
       || escapes core equation.level equation.right equation.left)
  in
  if List.exists impossible core.postponed then raise Term.Mismatch
