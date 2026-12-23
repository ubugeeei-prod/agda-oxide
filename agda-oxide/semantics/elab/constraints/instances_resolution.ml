module Candidates = Instances_candidates
module Frozen = Instances_frozen_parameters
module Search = Instances_search

(* Repeat the search where it was asked for, and carry back what it records. *)
let instance_origin e obligation =
  {
    e with
    Session.path = obligation.Session.instance_path;
    Session.tokens = obligation.instance_tokens;
    Session.scope = obligation.instance_scope;
    Session.sections = obligation.instance_sections;
    Session.scoped_instances = obligation.instance_scoped;
    Session.erasing = obligation.instance_erasing;
    Session.compile_time = obligation.instance_compile_time;
  }

let run_obligation attempt e ~final obligation =
  let origin = instance_origin e obligation in
  let solved = attempt origin ~final obligation in
  e.Session.obligations <- origin.Session.obligations;
  e.instance_obligations <- origin.instance_obligations;
  solved

let attempt_now e ~final goal =
  Search.search_obligation ~record_from:max_int e ~final goal

let resolve_obligation e ~final obligation =
  run_obligation (Search.attempt ~record_from:max_int) e ~final obligation

(* Search only for the instance blocking the next binder.
   Later operands can still constrain the other goals. *)
let find_instance e blocker =
  List.find_opt
    (fun goal ->
      Term.tick e.Session.core;
      Metas.instance_meta goal = blocker)
    e.instance_obligations

let try_instance e blocker accepts =
  match find_instance e blocker with
  | Some goal when goal.Session.instance_relevant && accepts goal ->
      if resolve_obligation e ~final:false goal then (
        e.instance_obligations <-
          List.filter (( != ) goal) e.instance_obligations;
        `Resolved)
      else `Waiting
  | _ -> `Other

let try_blocker e blocker = try_instance e blocker (fun _ -> true)
let resolve_blocker e blocker = try_blocker e blocker = `Resolved

(* Retry candidate collection when an earlier projection exposes
   the fields of a local, including those inside dependent pairs. *)
let resolve_candidate (e : Session.state) meta accepts =
  match try_instance e meta accepts with
  | `Waiting -> (
      match find_instance e meta with
      | Some goal
        when Candidates.resolve_earlier ~resolve:(resolve_blocker e) e goal ->
          try_blocker e meta
      | _ -> `Waiting)
  | result -> result

let awaits_generalization = Search.awaits_generalization

let is_waiting goal =
  goal.Session.instance_relevant && not goal.instance_deferred

let is_open (e : Session.state) mark meta =
  meta >= mark && not (Term.meta_solved e.core meta)

(* Search now for a goal of the signature that began at [mark]. *)
let resolve_waiting e mark meta =
  match find_instance e meta with
  | Some goal when is_waiting goal && is_open e mark meta ->
      run_obligation attempt_now e ~final:false goal
      && Term.meta_solved e.Session.core meta
  | _ -> false

(* Whether [outer] is the context of [inner], or one that encloses it. *)
let encloses core (outer : Session.ctx) (inner : Session.ctx) =
  outer.level <= inner.level
  &&
  let distance = inner.level - outer.level in
  Term.charge core distance;
  Context.drop distance inner.types == outer.types
  && Context.drop distance inner.env == outer.env

(* The projected index may itself depend on a later notation,
   as in [Σ (Π A B) (λ f → C (f x))]. With the written levels
   frozen, visit only waiting goals that use these levels and
   share an enclosing scope. Retry the original equations once.
   Leave all witnesses pending for the final comparison. *)
let resolve_enclosing (e : Session.state) mark meta goal =
  let retry progress candidate =
    Term.tick e.core;
    let id = Metas.instance_meta candidate in
    id <> meta && is_waiting candidate && is_open e mark id
    && encloses e.core candidate.Session.instance_ctx goal.Session.instance_ctx
    && awaits_generalization e candidate
    && run_obligation attempt_now e ~final:false candidate
    || progress
  in
  Term.postponed e.core <> []
  && List.fold_left retry false (List.rev e.instance_obligations)
  &&
  (Metas.retry_equations e;
   resolve_waiting e mark meta)

let level_projection ?(projection = false) (e : Session.state) meta =
  let earlier_awaits goal =
    Candidates.resolve_earlier e goal ~resolve:(fun id ->
        match find_instance e id with
        | Some prior -> awaits_generalization e prior
        | None -> false)
  in
  match (e.generalizing, find_instance e meta) with
  | ( Some
        ({ created = _ :: _; mark; annotated_variables = []; owner = ""; _ } as
         scope),
      Some goal )
    when meta >= mark && is_waiting goal
         && (awaits_generalization e goal
            || Term.postponed e.core <> []
            || ((not projection) && earlier_awaits goal))
         && Frozen.freeze e ~projection scope ->
      (* Keep these levels rigid through postponed equations. Keep the
         obligation too, so the ordinary search must agree once all
         generalized variables and their instance fields are in scope. *)
      let resolve = resolve_waiting e mark in
      resolve meta
      || (Candidates.resolve_earlier ~resolve e goal && resolve meta)
      || resolve_enclosing e mark meta goal
  | _ -> false

(* An inner quantifier can determine the outer carrier. *)
let resolve_inner (e : Session.state) meta = function
  | Term.EApp argument :: Term.EProj _ :: _ -> (
      match Eval.force e.core (Eval.force_operand e.core argument) with
      | Term.VFlex (inner, elims)
        when inner > meta
             && Candidates.projected e elims
             && resolve_candidate e inner (fun _ -> true) = `Resolved ->
          Metas.retry_equations e;
          Term.meta_solved e.core meta || resolve_blocker e meta
      | _ -> false)
  | _ -> false

let resolve_projection (e : Session.state) meta spine =
  e.instance_obligations <> []
  && Candidates.projected e spine
  &&
  match resolve_candidate e meta (fun _ -> true) with
  | `Resolved -> true
  | `Waiting ->
      level_projection ~projection:true e meta || resolve_inner e meta spine
  | `Other -> false

(* The domain of the next binder can distinguish witnesses which
   agree on the constructor selecting that binder. Keep the instance
   pending so its evidence is still required after checking the operand. *)
let common_index ~after_projection e obligation index =
  let e = instance_origin e obligation in
  let ctx = obligation.Session.instance_ctx
  and goal = obligation.instance_goal in
  match (Eval.force e.core goal, index) with
  | Term.VDef (head, _), Term.VFlex (meta, elims)
    when (not (Candidates.projected e elims))
         && (not obligation.instance_deferred)
         && ((not (awaits_generalization e obligation))
            || (after_projection && Frozen.frozen_levels e))
         && not (Options.backtracking_instance_search e.options) -> (
      let candidates () = Instances_sources.index_candidates e ctx head in
      match candidates () with
      | Some candidates ->
          Instances_trials.common_constructor e ctx goal index candidates
      | None
        when Options.cubical e.options <> `None && Term.postponed e.core <> []
        ->
          (* After solving a bind instance the payload equation may
             determine the instance fields of the continuation binder. *)
          let solved = Term.solved_count e.core in
          Metas.retry_equations e;
          Term.meta_solved e.core meta
          || Term.solved_count e.core <> solved
             && Option.fold ~none:false
                  ~some:(Instances_trials.common_constructor e ctx goal index)
                  (candidates ())
      | None -> false)
  | _ -> false

(* The argument of the goal that is the metavariable [blocker]. *)
let index_argument (e : Session.state) blocker goal =
  let is_blocker = function
    | Term.EApp argument -> (
        Term.tick e.core;
        match Eval.force e.core (Eval.force_operand e.core argument) with
        | Term.VFlex (meta, _) as index when meta = blocker -> Some index
        | _ -> None)
    | Term.EProj _ -> None
  in
  match Eval.force e.core goal.Session.instance_goal with
  | Term.VDef (_, spine) -> List.find_map is_blocker spine
  | _ -> None

let has_common_index ?(after_projection = false) e blocker meta =
  match find_instance e meta with
  | Some goal when goal.instance_relevant ->
      Option.fold ~none:false
        ~some:(common_index ~after_projection e goal)
        (index_argument e blocker goal)
  | _ -> false

(* Search for the instance [meta] when its goal takes the index [blocker]. *)
let resolve_evidence ~prefer_common (e : Session.state) blocker meta =
  let resolved =
    (prefer_common && has_common_index e blocker meta)
    ||
    match
      resolve_candidate e meta (fun goal ->
          Option.is_some (index_argument e blocker goal))
    with
    | `Resolved -> true
    | `Other -> false
    | `Waiting ->
        has_common_index e blocker meta
        ||
        let solved = Term.solved_count e.core in
        level_projection e meta
        || Term.solved_count e.core <> solved
           && has_common_index ~after_projection:true e blocker meta
  in
  resolved && Term.meta_solved e.core blocker

(* Only try goals that directly take the blocking index. A projected
   argument can reveal a common index under frozen written levels. *)
let resolve_index ?(prefer_common = false) (e : Session.state) term blocker =
  let rec evidence = function
    | Term.App (fn, _) ->
        Term.tick e.core;
        evidence fn
    | Term.Meta meta -> resolve_evidence ~prefer_common e blocker meta
    | _ -> false
  in
  let rec find = function
    | Term.App (fn, argument) ->
        Term.tick e.core;
        evidence argument || find fn
    | _ -> false
  in
  e.instance_obligations <> [] && find term
