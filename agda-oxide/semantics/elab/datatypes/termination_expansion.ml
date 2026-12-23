module Group = Termination_group
module Terms = Termination_terms
module Reachability = Termination_reachability
module Visited = Shared_visits

let variable level = { Term.operand_raw = Term.VRigid (level, []) }

(* The environment of [size] plain variables. *)
let rec identity size =
  if size = 0 then [] else variable (size - 1) :: identity (size - 1)

(* Whether a definition can introduce a call: one that can inline, or one of
   the group. The matrix only records calls inside the current component.
   Components already checked cannot return to this one. A record's projected
   fields can belong to different components, so check all leaves. *)
let may_introduce_call (e : Session.state) (group : Group.t) ~first_member id =
  let is_pending leaf =
    match Hashtbl.find_opt group.components.component leaf with
    | Some root -> not (Group.is_confirmed group root)
    | None -> true
  in
  id >= first_member
  && (Session.Ids.mem e.session.inline id
     || Terms.group_member id group.functions
        && List.exists is_pending (Group.leaves group id))

(* The metavariable [term] as the term that solved it, over [size] plain
   variables, or null when no call can hide there. Read back the full syntax
   on any possible hit, including a flexible head. A negative result is local
   to this inspection. *)
let expand_meta (e : Session.state) group ~first_member size env term =
  let core = e.core in
  let is_cubical = core.faces.path >= 0 in
  let can_probe =
    (is_cubical || core.call_inference = Term.Lossy)
    && core.operand_capture = None
    && not (Eval.rewriting_active core)
  in
  (* Keep both probes within one limit on an ordinary retained call. Any
     possible hit or incomplete scan still gets full quotation. *)
  let mode =
    if can_probe && not is_cubical then Reachability.retained_scan ()
    else Reachability.Shape
  in
  if
    Reachability.earlier_application core first_member env term
    || can_probe
       && not (Reachability.may_reach_member ~mode core first_member env term)
  then Null
  else
    let value = Eval.eval core env term in
    let mode = if is_cubical then Reachability.Clause else mode in
    if
      can_probe
      && not
           (Reachability.readback_calls ~mode core first_member
              (may_introduce_call e group ~first_member)
              size value)
    then Null
    else This (Eval.quote core size value)

(* Whether an expansion still waits for a metavariable, and if not whether it
   is large enough to share the visits of its applications. *)
let expansion_size core term =
  let seen = Visited.create () in
  (* A failed check stops the entire traversal, so every hit available to a
     later sibling has already been shown to be meta-free. *)
  let rec meta_free = function
    | Term.Meta _ -> false
    | Term.App (fn, argument) as term ->
        Visited.visit core seen term ~hit:true (fun () ->
            meta_free fn && meta_free argument)
        [@nontail]
    | Term.Lam (_, body) -> meta_free body
    | Term.Pi (_, domain, body) -> meta_free domain && meta_free body
    | Term.Proj (record, _, _) -> meta_free record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        meta_free level
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        true
  in
  if not (meta_free term) then `Pending
  else if Array.length seen.entries = 0 then `Small
  else `Large

(* The term with its solved metavariables, such as inferred types, replaced by
   their solutions, over [size] plain variables. *)
let rec instantiate core size env term =
  let continue = instantiate core size env in
  let under_binder body =
    instantiate core (size + 1) (variable size :: env) body
  in
  match term with
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      term
  | Term.Meta _ | Term.App _ -> (
      match (fst (Term.spine_view [] term), term) with
      | Term.Meta meta, _ when Term.meta_solved core meta ->
          Eval.quote core size (Eval.eval core env term)
      | _, Term.App (fn, argument) -> Term.App (continue fn, continue argument)
      | _ -> term)
  | Term.Lam (binder, body) -> Term.Lam (binder, under_binder body)
  | Term.Pi (binder, domain, body) ->
      Term.Pi
        ( Term.map_binder_terms continue binder,
          continue domain,
          under_binder body )
  | Term.Proj (record, field, projection) ->
      Term.Proj (continue record, field, projection)
  | Term.Sort (Term.Universe level) ->
      Term.Sort (Term.Universe (continue level))
  | Term.Sort (Term.Proposition level) ->
      Term.Sort (Term.Proposition (continue level))
  | Term.Sort (Term.Strict level) -> Term.Sort (Term.Strict (continue level))
