(* Asking whether a tactic would block on the relation it is applied to,
   without running it for good. *)

module Values = Reflection_values
module Queries = Reflection_queries

(* The answer of a probe. *)
exception Answer of bool

(* The tactic does something that the probe does not follow. *)
let give_up () = raise (Answer false)

(* A tactic that is applied to a reflected [hole] of type [type_], which is
   [target], a metavariable applied to an opaque spine, shown as [goal]. The
   probe makes metavariables from [first] on. *)
type probe = {
  r : Tc_run.t;
  ctx : Session.ctx;
  hole : Term.value;
  goal : Term.value;
  type_ : Term.value;
  target : int;
  first : int;
}

(* A hole of the probe that the tactic uses as an endpoint of a path. *)
let endpoint { r; first; _ } value =
  match Eval.force r.e.core value with
  | Term.VFlex (meta, _)
    when meta >= first && Session.Generated.mem meta !(r.holes) ->
      meta
  | _ -> give_up ()

(* Unify the goal with a reflected path between two such holes. *)
let unified_path ({ r; ctx; type_; _ } as probe) path =
  let e = r.e in
  let checked, _ = Reflected_terms.type_of r ctx path in
  let value = Session.eval e ctx checked in
  match Session.path_type e value with
  | Some (_, _, left, right) ->
      let right = endpoint probe right in
      let left = endpoint probe left in
      Unify.equate e.core ctx.level type_ value;
      [ left; right ]
  | None -> give_up ()

(* The functions in [stack] wait for the result of the computation. *)
let rec run ({ r; ctx; hole; goal; _ } as probe) ~fuel ~normalising endpoints
    stack computation =
  let core = r.e.core in
  if fuel = 0 then give_up ();
  let step = run probe ~fuel:(fuel - 1) in
  let return endpoints value =
    match stack with
    | [] -> give_up ()
    | next :: rest ->
        step ~normalising endpoints rest (Eval.apply core next value)
  in
  let unit = Term.VCon (r.unit, []) in
  let is_unknown term =
    match Values.view r term with
    | Term.VCon (id, []) -> id = r.kit.unknown
    | _ -> false
  in
  match Values.operation r computation with
  | Some "AGDATCMWITHNORMALISATION", [ _; _; flag; body ] when stack = [] ->
      step ~normalising:(Queries.boolean r flag) endpoints [] body
  | Some "AGDATCMWITHREDUCEDEFS", [ _; _; options; body ]
    when stack = [] && not normalising -> (
      match Excluded_definitions.read r options with
      | Functions ids when Restricted_clauses.arithmetic r.e ids ->
          step ~normalising endpoints [] body
      | _ -> give_up ())
  | Some "AGDATCMBIND", [ _; _; _; _; action; next ] ->
      step ~normalising endpoints (next :: stack) action
  | Some "AGDATCMRETURN", [ _; _; value ] -> return endpoints value
  | Some "AGDATCMINFERTYPE", [ term ] when term == hole -> return endpoints goal
  | Some "AGDATCMREDUCE", [ term ] when term == goal -> return endpoints goal
  | Some "AGDATCMCHECKTYPE", [ term; domain ]
    when (not normalising) && is_unknown term ->
      return endpoints (Reflection_checks.checked_hole r ctx domain)
  | Some "AGDATCMDEBUGPRINT", [ key; level; parts ] ->
      Tc_messages.debug_print r ctx key level parts;
      return endpoints unit
  | Some "AGDATCMUNIFY", [ term; path ] when term == goal && endpoints = [] ->
      return (unified_path probe path) unit
  | Some "AGDATCMBLOCK", [ _; _; blocker ] -> (
      match Values.blocker_meta r blocker with
      | Some meta ->
          let relevant = meta = probe.target || List.mem meta endpoints in
          raise (Answer (relevant && not (Term.meta_solved core meta)))
      | None -> give_up ())
  | _ -> give_up ()

(* The operations that a probe follows. *)
let step_limit = 64

(* Ask only whether a tactic blocks on this applied relation or on a
   fresh endpoint of a path it unifies with it. Keep the argument spine
   opaque. A tactic that inspects the spine must take the normal route.
   No solution or newly created hole can leave this trial. *)
let blocks_on_relation (r : Tc_run.t) (ctx : Session.ctx) tactic hole type_
    target =
  let e = r.e in
  let core = e.core in
  let first = Term.meta_count core in
  let within, restore = Tc_run.checkpoint r in
  let probe () =
    let hole = Reflection_holes.reflect_hole r ctx hole type_ in
    let meta = Term.Lit (Term.Metavariable target) in
    let goal =
      Session.eval e ctx
        (Quotation.construct r.kit.meta [ meta; Term.Def Term.erased ])
    in
    Eval.apply_tactic core ctx.env tactic hole
    |> run
         { r; ctx; hole; goal; type_; target; first }
         ~fuel:step_limit ~normalising:false [] []
  in
  Fun.protect ~finally:restore (fun () ->
      match Unify.undo_on_error core (fun () -> within probe) with
      | () -> false
      | exception Answer answer -> answer
      | exception (Term.Mismatch | Tc_run.Failed _) -> false)
