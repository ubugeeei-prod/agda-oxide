include Instances_candidates
include Instances_trials

type outcome = Found of Term.term | Waiting of string

exception Depth_exhausted of string

(* A candidate as Agda lists it among those left. *)
let candidate_name e ctx candidate =
  Session.show_term e ctx candidate.candidate_term

(* Type-directed equality can use proof irrelevance under a field or a
   function. As in Agda's [pureEqualTermB], test it without committing
   assignments. Wait for a common goal type that needs no trial solutions. *)
let same_witness e ctx ~settled goal left right =
  let core = e.Session.core and level = ctx.Context.level in
  Unify.convertible core level left right
  || settled
     && (not (exists_meta (fun _ -> true) (Eval.quote core level goal)))
     && Unify.trial ~commit:false core (fun () ->
            let solved = Term.solved_count core in
            Unify.equate_argument core
              ~variable_type:(stack_ fun variable ->
                Context.slot_type ctx variable)
              level goal left right;
            if Term.solved_count core <> solved then raise Term.Mismatch)
        = Unify.Fits

let rec search ?(bound = false) e ctx token ~depth ~relevant goal =
  Term.tick e.Session.core;
  match Eval.force e.core goal with
  | Term.VPi (binder, domain, closure) when hidden binder -> (
      let inner = Session.bind e ctx binder.Term.name binder domain in
      let goal =
        Eval.instantiate e.core closure (Term.VRigid (ctx.Context.level, []))
      in
      match search ~bound e inner token ~depth ~relevant goal with
      | Found body -> Found (Term.Lam (binder, body))
      | waiting -> waiting)
  | target -> (
      match class_of e ctx.level target with
      | None -> (
          match target with
          | Term.VFlex _ | Term.VBlocked _ ->
              Waiting
                (Session.show e ctx target ^ " (its type is not yet known)")
          | _ ->
              Session.fail e token
                ("instance search needs a goal whose type is a datatype, \
                  record, postulate, or variable, not "
               ^ Session.show e ctx target))
      | Some _
        when Options.backtracking_instance_search e.options
             && non_rigid_argument e target ->
          Waiting (Session.show e ctx target ^ " (an argument is not yet known)")
      | Some head -> (
          infer_class_level e ctx target;
          match collect e ctx ~relevant head with
          | None ->
              Waiting
                (Session.show e ctx target
               ^ " (the type of a candidate is not yet known)")
          | Some candidates ->
              choose ~bound e ctx token ~depth ~relevant target candidates))

(* [bound]: the goal's generalizable variables are bound now. They are
   frozen metavariables, so a comparison that waits on one is a mismatch, as
   it is in Agda against the bound variable. *)
and choose ?(bound = false) e ctx token ~depth ~relevant goal candidates =
  (* A later goal may fix an applied family or an outer result level.
     Nested goals can also contain fresh variables from a candidate. *)
  let bound =
    bound
    &&
    if depth = 0 then
      match goal with
      | Term.VDef (_, args) ->
          not (List.exists (open_family e.Session.core ctx.Context.level) args)
      | _ -> true
    else
      not
        (exists_meta
           (fun meta -> not (Term.meta_frozen e.Session.core meta))
           (Eval.quote e.core ctx.Context.level goal))
  in
  if depth + 1 > Options.instance_search_depth e.options then
    raise
      (Depth_exhausted
         (Printf.sprintf "instance search depth exhausted (limit %d) for %s"
            (Options.instance_search_depth e.options)
            (Session.show e ctx goal)));
  (* With --backtracking-instance-search, a candidate is kept only if each of
     its instance arguments has a solution or may still get one. A failed
     search for one is a mismatch; an exhausted depth is not. *)
  let arguments instances =
    List.iter
      (fun ((binder : Term.binder), domain, argument) ->
        match
          Session.erased_position e binder.erased (fun () ->
              search ~bound e ctx token ~depth:(depth + 1)
                ~relevant:(relevant && not binder.irrelevant)
                domain)
        with
        | Found term ->
            if not binder.irrelevant then
              Unify.equate e.core ctx.level argument (Session.eval e ctx term)
        | Waiting _ -> ()
        | exception Session.Error _ -> raise Term.Mismatch)
      instances
  in
  let backtracking = Options.backtracking_instance_search e.options in
  let blocked = pending_blockers e in
  let retry = e.core.postponed <> [] && List.exists incoherent candidates in
  let check candidate =
    if not backtracking then check ~retry ~bound ~blocked e ctx candidate goal
    else
      (* What the searches for arguments record is undone with the trial. *)
      let obligations = e.obligations and instances = e.instance_obligations in
      Fun.protect
        (fun () -> check ~bound ~arguments ~blocked e ctx candidate goal)
        ~finally:(fun () ->
          e.obligations <- obligations;
          e.instance_obligations <- instances)
  in
  let solutions = ref [] in
  let checked =
    List.filter_map
      (fun candidate ->
        match check candidate with
        | (Unify.Different, _ | Unify.Waits, _) when bound -> None
        | Unify.Different, _ -> None
        | trial, solution ->
            solutions := (candidate, solution) :: !solutions;
            Some (candidate, trial))
      candidates
  in
  (* The same global reached through two scopes is one candidate. *)
  let rec distinct = function
    | [] -> []
    | ((c, _) as first) :: rest ->
        first
        :: distinct
             (List.filter
                (fun (other, _) ->
                  c.candidate_global = None
                  || other.candidate_global <> c.candidate_global)
                rest)
  in
  let checked = distinct checked in
  let settled = List.for_all (fun (_, trial) -> trial = Unify.Fits) checked in
  let remaining = List.map fst checked in
  (* Agda's checkCandidateForMeta permits overlap when no blocker occurs
     in the goal. With a meta-free goal this holds even if a candidate's
     private arguments still wait. Commit must still check the winner. *)
  let overlap =
    settled
    || List.compare_length_with remaining 1 > 0
       && List.exists (fun c -> overlapping c || overlappable c) remaining
       && not (exists_meta (fun _ -> true) (Eval.quote e.core ctx.level goal))
  in
  let survivors = resolve_overlap e ctx ~settled:overlap remaining in
  (* Agda's [dropSameCandidates]: candidates after the first that give the
     same solution, or are incoherent, are dropped while they last. *)
  let survivors =
    match survivors with
    | first :: rest when relevant -> (
        match List.assq first !solutions with
        | Some solution ->
            let value = Session.eval e ctx solution in
            let rec drop = function
              | other :: rest
                when incoherent other
                     ||
                     match List.assq other !solutions with
                     | Some other ->
                         (* A trial's specialized field types disappear
                            on rollback. Keep distinct methods until the
                            class arguments are known, while identical
                            applied terms can still compare directly. *)
                         ((not (non_rigid_argument e goal))
                         || Term.equal_terms solution other)
                         && same_witness e ctx ~settled goal value
                              (Session.eval e ctx other)
                     | None -> false ->
                  drop rest
              | rest -> rest
            in
            first :: drop rest
        | None -> survivors)
    | _ -> survivors
  in
  match survivors with
  | [] ->
      Session.fail e token
        (Printf.sprintf "No instance of type %s was found in scope."
           (Session.show e ctx goal))
  | candidate :: _ when (not relevant) || List.length survivors = 1 ->
      (* Any candidate serves an irrelevant goal; one that fits outright is
         taken before one whose comparison waits, as on a frozen
         generalizable variable that Agda would already have bound. *)
      let candidate =
        if relevant then candidate
        else
          match
            List.find_opt
              (fun c ->
                List.exists
                  (fun (other, trial) -> other == c && trial = Unify.Fits)
                  checked)
              survivors
          with
          | Some fits -> fits
          | None -> candidate
      in
      Found (commit e ctx token ~bound ~depth candidate goal)
  | _ ->
      Waiting
        (Printf.sprintf "%s; candidates %s" (Session.show e ctx goal)
           (String.concat ", " (List.map (candidate_name e ctx) survivors)))

and commit e ctx token ~bound ~depth candidate goal =
  (* Erased declarations still participate in ambiguity resolution. *)
  if
    e.Session.compile_time = 0
    && Session.erased_reference e candidate.candidate_term
  then
    Session.fail e token
      (Printf.sprintf
         "[MetaErasedSolution] Cannot use %s as a run-time instance because it \
          uses an erased definition"
         (candidate_name e ctx candidate));
  Term.set_origin e.core token;
  let term, result, instances =
    instantiate e ctx ~fresh:(argument_meta e ctx token) candidate
  in
  Session.unify e ctx token result goal;
  List.iter
    (fun ((binder : Term.binder), domain, argument) ->
      let meta =
        if binder.irrelevant then
          Session.eval e ctx (Context.fresh_meta e.core ctx)
        else argument
      in
      Session.erased_position e binder.erased (fun () ->
          require ~bound e ctx token ~depth:(depth + 1)
            ~relevant:(not binder.irrelevant) meta domain))
    instances;
  term

(* Solve the metavariable [meta] of type [goal] by instance search now, or
   record the search to be repeated. *)
and require ?(bound = false) ?(deferred = false) e ctx token ~depth ~relevant
    meta goal =
  let obligation =
    {
      Session.instance_ctx = ctx;
      Session.instance_token = token;
      Session.instance_meta = meta;
      Session.instance_goal = goal;
      (* In an irrelevant position the goal is irrelevant too. *)
      Session.instance_relevant = relevant && e.Session.erasing = 0;
      Session.instance_depth = depth;
      Session.instance_path = e.path;
      Session.instance_tokens = e.tokens;
      Session.instance_scope = e.scope;
      Session.instance_sections = e.sections;
      Session.instance_scoped = e.scoped_instances;
      Session.instance_erasing = e.erasing;
      Session.instance_compile_time = e.compile_time;
      Session.instance_reason = "";
      (* A child of a generalized search can run immediately. If it has
         to wait, remember the same treatment of frozen variables. *)
      Session.instance_deferred = deferred || bound;
    }
  in
  if
    deferred || e.instance_postponing > 0
    || not (attempt e ~final:false obligation)
  then e.instance_obligations <- obligation :: e.instance_obligations

and attempt ?(record_from = max_int) e ~final obligation =
  if
    (not final)
    && ((obligation.Session.instance_deferred && e.Session.generalizing <> None)
       || awaits_generalization e obligation)
  then (
    obligation.instance_reason <- "generalization is not finished";
    false)
  else search_obligation ~record_from e ~final obligation

(* Agda searches only once the generalizable variables of a signature are
   bound: a goal that mentions one waits, so that no candidate can solve
   it, as [eqNat] would solve [x.A := Nat] for [Eq x.A]. *)
and awaits_generalization e obligation =
  match e.Session.generalizing with
  | None -> false
  | Some { Session.created = []; _ } -> false
  | Some { Session.created; _ } ->
      let ctx = obligation.Session.instance_ctx in
      let generalizable meta =
        List.exists (fun (variable, _, _) -> variable = meta) created
      in
      exists_meta generalizable
        (Eval.quote e.core ctx.Context.level obligation.instance_goal)

(* [term] over the variables a metavariable made in [ctx] is applied to,
   the bound slots, with how many there are. A defined slot stands for its
   value, which mentions only earlier slots. *)
and over_bound (e : Session.state) ctx term =
  let bound = Array.of_list (List.rev ctx.Context.bound) in
  let position = Array.make (ctx.level + 1) 0 in
  Array.iteri
    (fun level b ->
      position.(level + 1) <- (position.(level) + if b then 1 else 0))
    bound;
  let count = position.(ctx.level) in
  (* [outer] binders stand between the place of [term] and the context. *)
  let rec go outer depth term =
    Term.tick e.core;
    match term with
    | Term.Var index when index < depth -> term
    | Term.Var index ->
        let level = ctx.level - 1 - (index - depth) in
        if bound.(level) then
          Term.Var (outer + depth + count - 1 - position.(level))
        else
          go (outer + depth) 0
            (Eval.quote e.core ctx.level
               (Eval.force_operand e.core (List.nth ctx.env (index - depth))))
    | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
    | Term.Lam (binder, body) -> Term.Lam (binder, go outer (depth + 1) body)
    | Term.Pi (binder, domain, body) ->
        Term.Pi
          ( Term.map_binder_terms (go outer depth) binder,
            go outer depth domain,
            go outer (depth + 1) body )
    | Term.App (fn, argument) ->
        Term.App (go outer depth fn, go outer depth argument)
    | Term.Proj (record, field, projection) ->
        Term.Proj (go outer depth record, field, projection)
    | Term.Sort (Term.Universe level) ->
        Term.Sort (Term.Universe (go outer depth level))
    | Term.Sort (Term.Proposition level) ->
        Term.Sort (Term.Proposition (go outer depth level))
    | Term.Sort (Term.Strict level) ->
        Term.Sort (Term.Strict (go outer depth level))
  in
  (count, go 0 0 term)

and search_obligation ~record_from e ~final obligation =
  let ctx = obligation.Session.instance_ctx in
  (* Agda's findInstance compares even a solved meta with the witness,
     including irrelevant goals. Proofs of propositions are equal. *)
  let unsolved () =
    match
      ( Eval.force e.Session.core obligation.instance_meta,
        obligation.instance_meta )
    with
    | Term.VFlex (found, _), Term.VFlex (original, _) -> found = original
    | _ -> false
  in
  match
    search ~bound:obligation.instance_deferred e ctx obligation.instance_token
      ~depth:obligation.instance_depth ~relevant:obligation.instance_relevant
      obligation.instance_goal
  with
  | exception Depth_exhausted message ->
      Session.fail e obligation.instance_token message
  | Found term ->
      let assigned = unsolved () in
      if assigned || not (Session.proposition e ctx obligation.instance_goal)
      then (
        Term.set_origin e.core obligation.instance_token;
        let found = Session.eval e ctx term in
        match
          Unify.equate e.core ctx.Context.level obligation.instance_meta found
        with
        | () -> ()
        | exception Term.Mismatch ->
            Session.fail e obligation.instance_token
              (Printf.sprintf "%s != %s of type %s"
                 (Session.show e ctx obligation.instance_meta)
                 (Session.show e ctx found)
                 (Session.show e ctx obligation.instance_goal)));
      (* Only a checkpoint that retracts new evidence may record inside a trial. *)
      (match obligation.instance_meta with
      | Term.VFlex (meta, _)
        when assigned
             && (meta >= record_from || Option.is_none e.core.solution_trail) ->
          Session.Ids.replace e.session.instance_terms meta
            (over_bound e ctx term)
      | _ -> ());
      true
  | Waiting reason ->
      if final then
        Session.fail e obligation.instance_token
          ("Failed to solve the following constraints: Resolve instance \
            argument of type " ^ reason)
      else (
        obligation.instance_reason <- reason;
        false)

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
  search_obligation ~record_from:max_int e ~final goal

let resolve_obligation e ~final obligation =
  run_obligation (attempt ~record_from:max_int) e ~final obligation

(* An intermediate result type can compute its next binder from a field
   of an instance, for example an overloaded numeral used as an index.
   Search only for that blocker. Other operands can still constrain the
   remaining goals before the enclosing application finishes. *)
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

(* In nested dependent pairs, a local variable's type can itself be
   projected from earlier evidence. Candidate collection must inspect
   such variables for instance fields. Visit the original context once,
   oldest first, and retry only if one of those projections can reduce. *)
let resolve_candidate (e : Session.state) meta accepts =
  match try_instance e meta accepts with
  | `Waiting -> (
      match find_instance e meta with
      | Some goal when resolve_earlier ~resolve:(resolve_blocker e) e goal ->
          try_blocker e meta
      | _ -> `Waiting)
  | result -> result

let level_projection ?(projection = false) (e : Session.state) meta =
  match (e.generalizing, find_instance e meta) with
  | ( Some
        ({ created = _ :: _; mark; annotated_variables = []; owner = ""; _ } as
         scope),
      Some goal )
    when meta >= mark && goal.instance_relevant
         && (not goal.instance_deferred)
         && (awaits_generalization e goal || Term.postponed e.core <> [])
         && Instances_levels.freeze e ~projection scope ->
      (* Keep these levels rigid through postponed equations. Keep the
         obligation too, so the ordinary search must agree once all
         generalized variables and their instance fields are in scope. *)
      let resolve id =
        match find_instance e id with
        | Some candidate
          when id >= mark && candidate.instance_relevant
               && (not candidate.instance_deferred)
               && not (Term.meta_solved e.core id) ->
            run_obligation attempt_now e ~final:false candidate
            && Term.meta_solved e.core id
        | _ -> false
      in
      resolve meta
      || (resolve_earlier ~resolve e goal && resolve meta)
      (* The projected index may itself depend on a later notation,
         as in [Σ (Π A B) (λ f → C (f x))]. With the written levels
         frozen, visit only waiting goals that use these levels and
         share an enclosing scope. Retry the original equations once.
         Leave all witnesses pending for the final comparison. *)
      || Term.postponed e.core <> []
         &&
         let retry progress candidate =
           Term.tick e.core;
           let id = Metas.instance_meta candidate in
           id <> meta && id >= mark && candidate.instance_relevant
           && (not candidate.instance_deferred)
           && (not (Term.meta_solved e.core id))
           && candidate.instance_ctx.level <= goal.instance_ctx.level
           && (let distance =
                 goal.instance_ctx.level - candidate.instance_ctx.level
               in
               Term.charge e.core distance;
               Context.drop distance goal.instance_ctx.types
               == candidate.instance_ctx.types
               && Context.drop distance goal.instance_ctx.env
                  == candidate.instance_ctx.env)
           && awaits_generalization e candidate
           && run_obligation attempt_now e ~final:false candidate
           || progress
         in
         List.fold_left retry false (List.rev e.instance_obligations)
         &&
         (Metas.retry_equations e;
          resolve meta)
  | _ -> false

let resolve_projection (e : Session.state) meta spine =
  e.instance_obligations <> []
  && projected e spine
  &&
  match resolve_candidate e meta (fun _ -> true) with
  | `Resolved -> true
  | `Waiting -> (
      level_projection ~projection:true e meta
      ||
      (* An inner quantifier can determine the outer carrier. *)
      match spine with
      | Term.EApp arg :: Term.EProj _ :: _ -> (
          match Eval.force e.core (Eval.force_operand e.core arg) with
          | Term.VFlex (inner, elims)
            when inner > meta && projected e elims
                 && resolve_candidate e inner (fun _ -> true) = `Resolved ->
              Metas.retry_equations e;
              Term.meta_solved e.core meta || resolve_blocker e meta
          | _ -> false)
      | _ -> false)
  | `Other -> false

(* The domain of the next binder can distinguish witnesses which
   agree on the constructor selecting that binder. Keep the instance
   pending so its evidence is still required after checking the operand. *)
let common_index e obligation index =
  let e = instance_origin e obligation in
  let ctx = obligation.Session.instance_ctx
  and goal = obligation.instance_goal in
  match (Eval.force e.core goal, index) with
  | Term.VDef (head, _), Term.VFlex (_, elims)
    when (not (projected e elims))
         && (not obligation.instance_deferred)
         && (not (awaits_generalization e obligation))
         && not (Options.backtracking_instance_search e.options) -> (
      match collect e ctx ~relevant:true (Head_def head) with
      | Some candidates -> common_constructor e ctx goal index candidates
      | None -> false)
  | _ -> false

(* A pending instance in this application can determine a rigid index of
   the result family, including which binder the result exposes. Only try
   goals whose class directly takes that index as an argument. *)
let resolve_index ?(prefer_common = false) (e : Session.state) term blocker =
  let find_index goal =
    match Eval.force e.core goal.Session.instance_goal with
    | Term.VDef (_, spine) ->
        List.find_map
          (function
            | Term.EApp arg -> (
                Term.tick e.core;
                match Eval.force e.core (Eval.force_operand e.core arg) with
                | Term.VFlex (meta, _) as index when meta = blocker ->
                    Some index
                | _ -> None)
            | Term.EProj _ -> None)
          spine
    | _ -> None
  in
  let shared id =
    match find_instance e id with
    | Some goal when goal.instance_relevant ->
        Option.fold ~none:false ~some:(common_index e goal) (find_index goal)
    | _ -> false
  in
  let rec evidence = function
    | Term.App (fn, _) ->
        Term.tick e.core;
        evidence fn
    | Term.Meta id when prefer_common && shared id ->
        Term.meta_solved e.core blocker
    | Term.Meta id ->
        (match
           resolve_candidate e id (fun goal -> Option.is_some (find_index goal))
         with
        | `Resolved -> true
        | `Other -> false
        | `Waiting -> shared id || level_projection e id)
        && Term.meta_solved e.core blocker
    | _ -> false
  in
  let rec find = function
    | Term.App (fn, arg) ->
        Term.tick e.core;
        evidence arg || find fn
    | _ -> false
  in
  e.instance_obligations <> [] && find term

(* The metavariable of an irrelevant instance argument, which stands under
   [Term.erased] in the application. Conversion can solve it from a checked
   witness, as Agda's [compareIrrelevant] assigns an irrelevant
   metavariable, and the search then compares what it finds with that
   solution. *)
let irrelevant_evidence e ctx token =
  Term.set_origin e.Session.core token;
  let id = Term.meta_count e.core in
  let meta = Context.fresh_meta e.core ctx in
  Term.mark_irrelevant_goal e.core id;
  meta

(* Inside a signature that is being generalized, an irrelevant goal waits
   until the generalizable variables are bound, as Agda's
   [computeGeneralization] runs under [postponeInstanceConstraints]: until
   then a candidate for [NonZero m] would fit [NonZero ?n] by unifying the
   two variables. *)
let resolve ?meta e ctx token ~irrelevant domain =
  let meta =
    match meta with
    | Some meta -> meta
    | None when irrelevant -> irrelevant_evidence e ctx token
    | None ->
        Term.set_origin e.Session.core token;
        Context.fresh_meta e.core ctx
  in
  Term.set_origin e.core token;
  require e ctx token ~depth:0 ~relevant:(not irrelevant)
    ~deferred:(irrelevant && e.generalizing <> None)
    (Session.eval e ctx meta) domain;
  meta

(* Capture the binder's quantity when creating the obligation. A deferred
   search restores this mode even after the application has been checked. *)
let resolve_binder ?meta e ctx token (binder : Term.binder) domain =
  Session.erased_position e binder.erased (fun () ->
      resolve ?meta e ctx token ~irrelevant:binder.irrelevant domain)

(* Check an application with instance search postponed, then search for the
   instances it asked for, as Agda's [postponeInstanceConstraints] does. *)
let postponing (e : Session.state) run =
  e.instance_postponing <- e.instance_postponing + 1;
  let result =
    Fun.protect run ~finally:(fun () ->
        e.instance_postponing <- e.instance_postponing - 1)
  in
  if e.instance_postponing = 0 then
    while Metas.settle_instances e do
      ()
    done;
  result
