include Metas_checked_fields
include Metas_readback
include Metas_pending_motives
include Metas_creation
include Metas_families
include Metas_units
include Metas_rigid_solutions
include Metas_checks
include Metas_conformance
include Metas_records
include Metas_solutions
include Metas_function_sorts
include Metas_refinement
module Dependencies = Metas_dependencies
module ErasureVisits = Metas_erasure_visits
module LevelTrials = Metas_level_trials

(* In an editor check, an equation about an open goal, such as the
   boundary [g i0 = y] of a goal [g] under a path lambda, can never be
   solved: the goal's metavariable is frozen. It waits instead of stopping
   the check, so later goals are reached. Such a check is never reported
   as a check of the source. *)
let waits_on_goal (e : Session.state) (equation : Term.postponed) =
  match e.Session.hooks.interact with
  | None -> false
  | Some interaction ->
      let frozen value =
        match Eval.force e.core value with
        | Term.VFlex (meta, _) -> Term.meta_frozen e.core meta
        | _ -> false
        | exception (Term.Internal _ | Term.Resource_exhausted _) -> false
      in
      let waits = frozen equation.Term.left || frozen equation.right in
      if waits then interaction.waiting equation;
      waits

(* A definition in a completed group cannot acquire a reference to a
   subsequently created meta. A surrounding module can still be waiting
   for its own parameters. Inspect a bounded prefix and keep the older
   boundary on any uncertainty. *)
let settled_parameters st deferred =
  let rec settled fuel = function
    | [] -> true
    | (owner, first, limit) :: rest ->
        owner < 0 && fuel > 0
        && limit - first < fuel
        && parameters (fuel - 1) first limit rest
  and parameters fuel i limit rest =
    if i = limit then settled fuel rest
    else (
      Term.tick st;
      (Term.meta_solved st i || Term.meta_frozen st i)
      && parameters (fuel - 1) (i + 1) limit rest)
  in
  settled 32 deferred

let remember_completed_group (e : Session.state) =
  let st = e.core in
  if
    e.positivity_start = Term.global_count st
    && e.group = [] && e.pending = [] && e.headers = [] && e.nesting = 0
    && e.positivity_hold = 0 && e.cumulative_mutual = None
    && e.quoted_patterns = None && st.solution_trail = None && st.postponed = []
    && settled_parameters st e.deferred
  then (
    st.scope.completed_globals <- Term.global_count st;
    st.scope.completed_metas <- Term.meta_count st)

(* For a partially applied constructor the discriminating meta belongs
   to the result. Open each domain with a fresh rigid variable so a trial
   can inspect that result without committing a constructor choice. *)
let constructor_result e (obligation : Session.constructor_obligation) =
  let rec target level explicit type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, _, closure) ->
        Term.tick e.core;
        target (level + 1)
          (if binder.visibility = Term.Explicit then explicit + 1 else explicit)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | head -> (explicit, head)
  in
  target obligation.constructor_ctx.level 0 obligation.constructor_type

let constructor_target e obligation = snd (constructor_result e obligation)

let settle_constructors e =
  match e.Session.constructor_obligations with
  | [] -> false
  | pending ->
      let progressed = ref false in
      e.constructor_obligations <- [];
      let waiting =
        List.filter
          (fun obligation ->
            let resolved = e.hooks.resolve_constructor e obligation in
            if resolved then progressed := true;
            not resolved)
          pending
      in
      e.constructor_obligations <- e.constructor_obligations @ waiting;
      !progressed

let retry_equations e =
  match Unify.retry e.Session.core with
  | Some equation ->
      let names = Context.generic_names equation.Term.level in
      Session.fail e equation.origin
        (Printf.sprintf "%s !=< %s"
           (Session.render_term e names
              (Eval.quote e.core equation.level equation.left))
           (Session.render_term e names
              (Eval.quote e.core equation.level equation.right)))
  | None -> ()

(* Expanding a record can expose the carrier of a path as a fresh meta.
   An earlier equation on the projection can now determine that carrier.
   Retry it before comparing the endpoints, which need the carrier for eta. *)
let expand_projected e ctx left right =
  let expanded = Metas_records.expand_projected e ctx left right in
  (if expanded && Term.postponed e.core <> [] && e.core.faces.path >= 0 then
     match Eval.force e.core right with
     | Term.VDef (id, _) when id = e.core.faces.path -> retry_equations e
     | _ -> ());
  expanded

(* Oldest first, so that an instance found earlier can inform a later one. *)
let settle_instance_pass e =
  match e.Session.instance_obligations with
  | [] -> false
  | pending ->
      let progressed = ref false in
      e.instance_obligations <- [];
      let waiting =
        List.filter
          (fun obligation ->
            let solved = e.hooks.resolve_instance e ~final:false obligation in
            if solved then (
              progressed := true;
              (* After generalization, an earlier notation can expose
                 the record that owns the next goal's two projections.
                 Retry those equations before testing its candidates.
                 The newest goal already ends the pass. *)
              if
                obligation != List.hd pending
                && obligation.instance_deferred
                && Term.postponed e.core <> []
                && Options.cubical e.options <> `None
              then retry_equations e);
            not solved)
          (List.rev pending)
      in
      e.instance_obligations <- e.instance_obligations @ List.rev waiting;
      !progressed

let instance_meta (obligation : Session.instance_obligation) =
  match obligation.instance_meta with
  | Term.VFlex (meta, _) -> meta
  | _ -> raise (Term.Internal "instance obligation without a metavariable")

(* Report the first instance due now that its search still cannot settle. *)
let finish_instances e due =
  let pending = List.rev e.Session.instance_obligations in
  List.iter
    (fun obligation ->
      if due (instance_meta obligation) then
        if e.hooks.resolve_instance e ~final:true obligation then
          e.instance_obligations <-
            List.filter
              (fun other -> other != obligation)
              e.instance_obligations)
    pending

let ambiguous_constructor e obligation =
  match obligation.Session.constructor_operands with
  | Session.Postponed_lambda _
    when match Eval.force e.Session.core obligation.constructor_type with
         | Term.VFlex _ -> true
         | _ -> false ->
      (* No use fixed even that the lambda is a function. Agda leaves its
         check postponed and reports the constraint. *)
      Session.fail e obligation.constructor_token "unsolved constraint"
  | Session.Postponed_lambda _ ->
      (* Nothing settled its type: check it as it stands, which reports
         what it cannot match on. *)
      e.constructor_obligations <-
        List.filter (fun other -> other != obligation) e.constructor_obligations;
      e.hooks.force_lambda e obligation
  | Session.Postponed_record { record_base = Some _; _ } ->
      Session.fail e obligation.constructor_token
        "unsolved constraint: the type of the record to update is unknown"
  | Session.Postponed_record _ ->
      Session.fail e obligation.constructor_token
        "ambiguous record expression: the fields match multiple records"
  | Session.Postponed_projection _ ->
      let token = obligation.constructor_token in
      Session.fail e token
        (Printf.sprintf
           "cannot resolve the overloaded projection %s: the type of its \
            principal argument is not yet known"
           (Session.text e token))
  | Session.Bare_constructor _ | Session.Written_constructor _ ->
      Session.fail e obligation.constructor_token
        "ambiguous constructor: the expected type is not yet known"

(* When checking a saved variable type, the constructor tokens only belong
   to that source. Settle its choices before returning to the caller's file. *)
let rec finish_constructor_scope e =
  match e.Session.constructor_obligations with
  | [] -> ()
  | obligation :: _ ->
      settle e;
      if settle_constructors e then finish_constructor_scope e
      else (
        ambiguous_constructor e obligation;
        finish_constructor_scope e)

(* A projection can request the dual of an unknown relation before a
   second instance determines the relation as an ordinary path. Replay
   the pending type equations before specializing the dependent path
   family in the next pass. Declaration settlement already retries after
   every pass, including the last one. *)
let settle_instances e =
  let progressed = settle_instance_pass e in
  if
    progressed
    && e.Session.instance_obligations <> []
    && Term.postponed e.core <> []
    && Options.cubical e.options <> `None
  then retry_equations e;
  progressed

(* A function with one clause and no match unfolds the same way whatever
   its arguments are. *)
let abbreviation st id =
  let rec body = function
    | Term.Bind rest -> body rest
    | Term.Body _ -> true
    | _ -> false
  in
  match (Term.global st id).Term.definition with
  | Term.Function { tree = Some tree; builtin = None; _ } -> body tree
  | _ -> false

(* Before expanding two calls to the same function, in both types or at
   matching path endpoints, give pending instances a chance to make their
   arguments agree. Otherwise comparing a numeral with its computed value
   can unfold the entire result. A type that matches on its arguments can
   reduce further once they are known, which changes how later arguments
   are inferred, so leave those to the usual order. Inspect the outer
   spines only. Subtyping still checks both sides.

   An endpoint of an equality datatype can also be a record that is already
   built, against a call whose image is the same record. Its fields still
   contain the pending instance. Without it the two sides differ inside a
   large proof. *)
let settle_call_instances (e : Session.state) ~original inferred expected =
  let st = e.core in
  let same_call a b =
    match (a.Term.operand_raw, b.Term.operand_raw) with
    | Term.VCall (i, _, _), Term.VCall (j, _, _) -> i = j
    | _ -> false
  in
  let built_call a b =
    match (a.Term.operand_raw, b.Term.operand_raw) with
    | Term.VCon (_, _ :: _), Term.VCall _ | Term.VCall _, Term.VCon (_, _ :: _)
      ->
        true
    | _ -> same_call a b
  in
  let equality id =
    match Session.datatype_of e id with
    | Some
        {
          record = false;
          defined = true;
          indices = 1 | 2;
          constructors = [| _ |];
          _;
        } ->
        true
    | _ -> false
  in
  if
    e.instance_obligations <> []
    && st.call_inference = Term.Lossy
    && st.solution_trail = None && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then
    let due =
      match inferred with
      | Term.VDef (id, Term.EApp y :: Term.EApp x :: _)
        when st.faces.path < 0 && equality id -> (
          match Eval.force st expected with
          | Term.VDef (other, Term.EApp y' :: Term.EApp x' :: _) ->
              id = other && (built_call x x' || built_call y y')
          | _ -> false)
      | Term.VDef (id, [ Term.EApp y; Term.EApp x; Term.EApp _; Term.EApp _ ])
        when id = st.faces.path -> (
          match Eval.force st expected with
          | Term.VDef
              (other, [ Term.EApp y'; Term.EApp x'; Term.EApp _; Term.EApp _ ])
            ->
              id = other && (same_call x x' || same_call y y')
          | _ -> false)
      | _ -> (
          match (original, expected) with
          | Term.VCall (i, _, _), Term.VCall (j, _, _) ->
              st.faces.path >= 0 && i = j && i >= 0 && abbreviation st i
          | _ -> false)
    in
    if due then ignore (settle_instances e)

let settle_section_levels = Metas_section_levels.settle

let settle_pending ~defer e =
  let rec settle_and_retry () =
    settle e;
    let solved = Term.solved_count e.Session.core in
    let resolved = settle_constructors e in
    let found = settle_instance_pass e in
    retry_equations e;
    if
      resolved || found
      || Term.solved_count e.core <> solved
      || settle_section_levels e.core
      || defer
         && e.core.call_inference = Term.Unique
         && Term.postponed e.core <> []
         && Metas_function_clause.projected_pair e
      || (not defer)
         && Term.postponed e.core <> []
         && Unify.try_stuck_family
              ~projection:(Session.Ids.find_opt e.session.fields)
              e.core
    then settle_and_retry ()
  in
  settle_and_retry ()

(* A join is not injective. Only after ordinary inference is exhausted
   may lossy mode try pairing the operands of two level maxima in order.
   In particular the two levels of a Sigma can each be the whole maximum.
   Roll back both assignments if either one blocks, and check the original
   equation without solving before keeping the pair. *)
let try_level_equation ?(also = []) ~complete core first (eq : Term.postponed) =
  Term.tick core;
  let available id =
    Term.meta_birth core id >= first
    && not (Term.meta_frozen core id || Term.meta_solved core id)
  in
  let pair holes variables =
    match (holes, variables) with
    | ( Term.VLevel
          (0, [ ((Term.VFlex (m, _) as x), 0); ((Term.VFlex (n, _) as y), 0) ]),
        Term.VLevel
          ( 0,
            [ ((Term.VRigid (_, []) as a), 0); ((Term.VRigid (_, []) as b), 0) ]
          ) )
      when m <> n && available m && available n ->
        Unify.trial ~commit:true core (fun () ->
            Unify.resume core eq (fun () ->
                Unify.equate core eq.level x a;
                Unify.equate core eq.level y b;
                if
                  not
                    (Term.meta_solved core m && Term.meta_solved core n
                    && Unify.convertible core eq.level eq.left eq.right)
                then raise Term.Mismatch))
        = Unify.Fits
    | _ -> false
  in
  complete
  && core.call_inference = Term.Lossy
  && (not eq.guarded)
  && (pair eq.left eq.right || pair eq.right eq.left)
  || Metas_universes.try_sections ~also ~complete core first eq

(* Cumulativity leaves the universe of an implicit argument underconstrained.
   Default only level metas whose remaining constraints permit zero. A level
   that still occurs in the type of an open term meta must wait for that
   term, which can supply a higher lower bound. *)
let default_levels e first due =
  let core = e.Session.core in
  let can_default id =
    due (Term.meta_birth core id)
    && Unify.level_can_default core id
    && not
         (List.exists
            (fun obligation ->
              Term.tick core;
              match Eval.force core obligation.Session.obligation_meta with
              | Term.VFlex _ ->
                  Eval.readback_has_meta core obligation.obligation_ctx.level
                    (( = ) id) obligation.obligation_type
              | _ -> false)
            e.obligations)
  in
  for id = first to Term.meta_count core - 1 do
    Term.tick core;
    let arity = Unify.default_level_arity core id in
    if arity >= 0 && can_default id then Unify.default_level core id arity
  done;
  List.iter
    (fun obligation ->
      match
        ( Eval.force core obligation.Session.obligation_type,
          Eval.force core obligation.obligation_meta )
      with
      | Term.VDef (level, []), Term.VFlex (id, spine)
        when level = Term.level_type && can_default id
             && List.for_all (function Term.EApp _ -> true | _ -> false) spine
        ->
          Unify.default_level core id (List.length spine)
      | _ -> ())
    e.obligations

(* Check the oldest due lambda first. Its solution may settle the rest. *)
let rec force_lambdas ~defer (e : Session.state) due =
  let pending o =
    match o.Session.constructor_operands with
    | Session.Postponed_lambda _ -> due o
    | Session.Postponed_record _ | Session.Postponed_projection _
    | Session.Bare_constructor _ | Session.Written_constructor _ ->
        false
  in
  match List.find_opt pending (List.rev e.constructor_obligations) with
  | Some obligation ->
      ambiguous_constructor e obligation;
      settle_pending ~defer e;
      force_lambdas ~defer e due
  | None -> ()

(* Give the levels that cumulativity leaves open their least values. *)
let rec settle_default_levels ~defer (e : Session.state) first in_range =
  let solved = Term.solved_count e.core in
  default_levels e first in_range;
  if Term.solved_count e.core <> solved then (
    settle_pending ~defer e;
    settle_default_levels ~defer e first in_range)

let settle_level_equations ~also ~complete (e : Session.state) mark =
  if
    Term.postponed e.core <> []
    && (e.core.call_inference = Term.Lossy
       || (e.core.call_inference = Term.Unique && e.core.faces.path < 0))
    && e.core.operand_capture = None
    && (not (Eval.rewriting_active e.core))
    && (complete
       || e.nesting = 0
          && Option.is_none e.generalizing
          && e.quoted_patterns = None
          && settled_parameters e.core e.deferred)
  then
    while
      List.exists
        (try_level_equation ~also ~complete e.core mark)
        (Term.postponed e.core)
    do
      settle_pending ~defer:false e
    done

(* Whether an equation of a complete group can still wait, for the clauses of
   the definition [wait_for] or for the levels of a cumulative group. *)
let can_wait ~wait_for (e : Session.state) (equation : Term.postponed) =
  let rec blocked = function
    (* Lossy unification retains the original call around the
       blocked value. Only the same pending definition can wait. *)
    | Term.VCall (_, _, value) when Option.is_some wait_for ->
        Term.tick e.core;
        blocked value
    | Term.VBlocked (_, _, blocker) -> (
        match wait_for with
        | Some id -> blocker = Term.undefined id
        | None -> false)
    | _ -> false
  in
  Term.tick e.core;
  ((not equation.guarded) && (blocked equation.left || blocked equation.right))
  || Option.is_some e.cumulative_mutual
     && Unify.is_level_equation e.core equation

(* Nothing that follows can solve what a complete group leaves open. *)
let finish_group ~wait_for (e : Session.state) =
  (* A solution awaiting its quantity check may have a blocked head
     whose clauses are still to come. Keep such checks until the group
     can no longer learn anything from a following declaration. *)
  e.obligations <- List.filter needs_erasure_check e.obligations;
  if e.pending = [] then (
    List.iter (finish_solution_erasure e) (List.rev e.obligations);
    e.obligations <- []);
  (match !(e.size_constraints) with
  | c :: _ -> Sizes.cannot_solve e c "unsolved"
  | [] -> ());
  match Term.postponed e.core with
  | [] -> ()
  | equation :: _ as pending ->
      if
        not
          (List.for_all
             (fun equation ->
               can_wait ~wait_for e equation || waits_on_goal e equation)
             pending)
      then Session.fail e equation.origin "unsolved constraint"

(* Size metavariables are solved once the declaration is checked;
   outside a local block, those left unconstrained become ∞. *)
let settle_sizes (e : Session.state) mark =
  if !(e.size_constraints) <> [] || Sizes.active e then (
    Sizes.solve
      ~due:(fun meta -> meta >= mark)
      e
      ~default:(e.nesting = 0 && e.deferred = []);
    settle_pending ~defer:false e)

(* Require every metavariable created since [mark], or in the ranges [also]
   that an earlier signature left open, to be solved. *)
let require_solutions ~wait_for ~also ~owner (e : Session.state) mark in_range =
  (* A signature's final search can use generalizable variables after
     ordinary search has held them back. *)
  let generalizing = Option.is_some e.generalizing in
  (* A pattern lambda can finish during a signature or quoteTerm.
     Keep the enclosing obligations until their owner finishes. *)
  let complete =
    e.nesting = 0 && e.deferred = [] && e.quoted_patterns = None
    && not generalizing
  in
  let finish_search () =
    if e.instance_obligations <> [] then (
      finish_instances e (fun meta -> complete || in_range meta);
      settle_pending ~defer:false e)
  in
  if generalizing then finish_search ();
  let is_due obligation = in_range obligation.Session.constructor_meta in
  force_lambdas ~defer:false e is_due;
  (* Forcing a nested lambda can expose a pending motive. The enclosing
     body checks its range. A prior signature must still finish here. *)
  let owner_waits =
    owner >= 0 && e.nesting > 0 && also = [] && pending_motive e owner
  in
  if not owner_waits then (
    (* The body of a postponed lambda can fix the class parameters of an
       earlier instance argument. Report unresolved goals after its check. *)
    if not generalizing then finish_search ();
    List.iter
      (fun obligation ->
        if is_due obligation then ambiguous_constructor e obligation)
      e.constructor_obligations;
    settle_level_equations ~also ~complete e mark;
    List.iter (fun (first, limit) -> unsolved e first limit) also;
    unsolved e mark (Term.meta_count e.core);
    Sizes.retry_domain_checks e ~complete:(complete && e.pending = []);
    if complete then finish_group ~wait_for e)

(* Finish a declaration: settle type obligations, retry postponed equations,
   and require every metavariable created since [mark] to be solved. With
   [defer], unsolved ones are left for the definition that follows a
   signature; the caller must check them then. *)
let finish_declaration ?wait_for ?(defer = false) ?(also = []) ?(owner = -1)
    (e : Session.state) mark =
  let in_range meta =
    meta >= mark
    || List.exists (fun (first, limit) -> meta >= first && meta < limit) also
  in
  settle_pending ~defer e;
  if Options.cumulativity e.options && Option.is_none e.cumulative_mutual then
    settle_default_levels ~defer e
      (List.fold_left (fun first (other, _) -> min first other) mark also)
      in_range;
  if not defer then (
    settle_sizes e mark;
    require_solutions ~wait_for ~also ~owner e mark in_range)
