(* Agda's piSort' distinguishes rigid occurrences from those in a
   metavariable's arguments. A maximum containing the bound level as
   an atom cannot be strengthened, even if another atom is still open. *)
let has_bound_summand core (ctx : Context.t) level =
  match Eval.force core level with
  | Term.VLevel (_, atoms) ->
      List.exists
        (fun (atom, _) ->
          Term.tick core;
          match atom with
          | Term.VRigid (slot, []) -> slot = ctx.level
          | _ -> false)
        atoms
  | _ -> false

(* The outer level replaces the codomain's. When that is the level
   of a sort left to be inferred, so is the outer one. *)
let inherit_open_sort e level outer =
  match (Eval.force e.Session.core level, outer) with
  | Term.VFlex (meta, _), Term.VFlex (replacement, _)
    when Sizes.is_open_sort e meta ->
      Session.Ids.replace e.session.open_sorts replacement ()
  | _ -> ()

(* The whole join is equated with the outer level. The result still shows
   its rigid summands, such as the successor of an outer level, which
   enclosing binders may need to reach Setω. *)
let join_rigid_summands core level outer =
  let is_rigid (atom, _) =
    match atom with Term.VFlex _ -> false | _ -> true
  in
  match Eval.force core level with
  | Term.VLevel (constant, atoms) when List.exists is_rigid atoms ->
      Eval.level_maximum core
        (Term.VLevel (constant, List.filter is_rigid atoms))
        outer
  | _ -> outer

(* What remains a metavariable of the codomain's level mentions the bound
   variable only because metavariables are applied to every variable in
   scope; it is equated with one that cannot mention it. *)
let strengthen_codomain e ctx codomain level =
  let core = e.Session.core in
  let outer = Metas_creation.fresh_universe_level e ctx in
  inherit_open_sort e level outer;
  let result = join_rigid_summands core level outer in
  let depth = Term.depth core in
  match Unify.equate core (ctx.level + 1) level outer with
  | () -> (
      match codomain with
      | Term.VProposition _ -> Term.VProposition result
      | _ -> Term.VUniverse result)
  | exception Term.Mismatch ->
      Term.restore_depth core depth;
      codomain

(* The sort of a function type. A codomain level that still has a
   metavariable is first given the chance to be known: a binder written
   without a type has usually been determined by the codomain already, and
   only the obligation that fixes its universe is outstanding. *)
let used_function_sort e ctx domain codomain =
  let core = e.Session.core in
  if Session.open_codomain_level e ctx codomain then Metas_solutions.settle e;
  let codomain =
    match codomain with
    | (Term.VUniverse level | Term.VProposition level)
      when Session.open_codomain_level e ctx codomain
           && not (has_bound_summand core ctx level) ->
        strengthen_codomain e ctx codomain level
    | codomain -> codomain
  in
  Unify.pi_sort core ctx.level domain codomain

let function_sort_error e ctx domain codomain =
  Printf.sprintf "funSort %s %s is not a valid sort"
    (Session.show e ctx (Term.VSort domain))
    (Session.show e ctx (Term.VSort codomain))

(* The sort of a signature is unused. Its level can depend on any argument,
   including the index of a type family. Leave that level unconstrained. *)
let function_sort e ctx token domain codomain =
  if e.Session.sorts_unused && not e.core.level_universe then Term.VOmega 0
  else
    try
      if e.sorts_unused then
        Unify.pi_sort e.core ctx.Context.level domain codomain
      else used_function_sort e ctx domain codomain
    with Term.Invalid_function_sort ->
      Session.fail e token (function_sort_error e ctx domain codomain)
