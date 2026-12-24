module Arguments = Instances_arguments
module Blockers = Instances_blockers
module Candidates = Instances_candidates
module Levels = Instances_levels
module Ranking = Instances_ranking
module Trials = Instances_trials
module Witness = Instances_witness

type outcome = Found of Term.term | Waiting of string

exception Depth_exhausted of string

(* Where a goal is searched for. *)
type position = {
  e : Session.state;
  ctx : Session.ctx;
  token : int;
  (* The goal's generalizable variables are bound now. They are
     frozen metavariables, so a comparison that waits on one is a mismatch,
     as it is in Agda against the bound variable. *)
  bound : bool;
  (* How many instance arguments enclose this one. *)
  depth : int;
  relevant : bool;
}

(* A candidate as Agda lists it among those left. *)
let candidate_name { e; ctx; _ } candidate =
  Session.show_term e ctx candidate.Candidates.candidate_term

(* A later goal may fix an applied family or an outer result level.
   Nested goals can also contain fresh variables from a candidate. *)
let is_bound_goal { e; ctx; bound; depth; _ } goal =
  let core = e.core in
  bound
  &&
  if depth = 0 then
    match goal with
    | Term.VDef (_, args) ->
        not (List.exists (Levels.open_family core ctx.Context.level) args)
    | _ -> true
  else
    not
      (Witness.exists_meta
         (fun meta -> not (Term.meta_frozen core meta))
         (Eval.quote core ctx.Context.level goal))

let check_depth { e; ctx; depth; _ } goal =
  let limit = Options.instance_search_depth e.options in
  if depth + 1 > limit then
    raise
      (Depth_exhausted
         (Printf.sprintf "instance search depth exhausted (limit %d) for %s"
            limit (Session.show e ctx goal)))

(* The same global reached through two scopes is one candidate. *)
let rec distinct = function
  | [] -> []
  | ((candidate, _) as first) :: rest ->
      let is_other (other, _) =
        candidate.Candidates.candidate_global = None
        || other.Candidates.candidate_global <> candidate.candidate_global
      in
      first :: distinct (List.filter is_other rest)

(* Agda's [dropSameCandidates]: candidates after the first that give the
   same solution, or are incoherent, are dropped while they last. *)
let drop_same { e; ctx; relevant; _ } goal ~settled ~flexible solutions
    survivors =
  match survivors with
  | first :: (_ :: _ as rest) when relevant -> (
      match List.assq first solutions with
      | Some solution ->
          let agrees = Witness.agrees e ctx ~settled ~flexible goal solution in
          let is_same other =
            Candidates.incoherent other
            ||
            match List.assq other solutions with
            | Some other -> agrees other
            | None -> false
          in
          let rec drop = function
            | other :: rest when is_same other -> drop rest
            | rest -> rest
          in
          first :: drop rest
      | None -> survivors)
  | _ -> survivors

(* Any candidate serves an irrelevant goal; one that fits outright is
   taken before one whose comparison waits, as on a frozen
   generalizable variable that Agda would already have bound. *)
let any_candidate checked first survivors =
  let fits candidate =
    List.exists
      (fun (other, trial) -> other == candidate && trial = Unify.Fits)
      checked
  in
  Option.value (List.find_opt fits survivors) ~default:first

let refuse_erased ({ e; token; _ } as position) candidate =
  (* Erased declarations still participate in ambiguity resolution. *)
  if
    e.compile_time = 0
    && Session.erased_reference e candidate.Candidates.candidate_term
  then
    Session.fail e token
      (Printf.sprintf
         "[MetaErasedSolution] Cannot use %s as a run-time instance because it \
          uses an erased definition"
         (candidate_name position candidate))

(* The search for the metavariable [meta] of type [goal], to be repeated
   from where it is asked for. *)
let obligation_at { e; ctx; token; bound; depth; relevant } ~deferred meta goal
    =
  {
    Session.instance_ctx = ctx;
    Session.instance_token = token;
    Session.instance_meta = meta;
    Session.instance_goal = goal;
    (* In an irrelevant position the goal is irrelevant too. *)
    Session.instance_relevant = relevant && e.erasing = 0;
    Session.instance_depth = depth;
    Session.instance_path = e.path;
    Session.instance_tokens = e.tokens;
    Session.instance_scope = e.scope;
    Session.instance_sections = e.sections;
    Session.instance_scoped = e.scoped_instances;
    Session.instance_erasing = e.erasing;
    Session.instance_compile_time = e.compile_time;
    Session.instance_reason = "";
    Session.instance_found = None;
    (* A child of a generalized search can run immediately. If it has
       to wait, remember the same treatment of frozen variables. *)
    Session.instance_deferred = deferred || bound;
  }

(* Agda searches only once the generalizable variables of a signature are
   bound: a goal that mentions one waits, so that no candidate can solve
   it, as [eqNat] would solve [x.A := Nat] for [Eq x.A]. *)
let awaits_generalization e obligation =
  match e.Session.generalizing with
  | None | Some { Session.created = []; _ } -> false
  | Some { Session.created; _ } ->
      let ctx = obligation.Session.instance_ctx in
      let generalizable meta =
        List.exists (fun (variable, _, _) -> variable = meta) created
      in
      Witness.exists_meta generalizable
        (Eval.quote e.core ctx.Context.level obligation.instance_goal)

let rec search position goal =
  let { e; ctx; _ } = position in
  Term.tick e.core;
  match Eval.force e.core goal with
  | Term.VPi (binder, domain, closure) when Candidates.hidden binder -> (
      let inner = Session.bind e ctx binder.Term.name binder domain in
      let goal =
        Eval.instantiate e.core closure (Term.VRigid (ctx.Context.level, []))
      in
      match search { position with ctx = inner } goal with
      | Found body -> Found (Term.Lam (binder, body))
      | waiting -> waiting)
  | target -> search_class position target

and search_class position target =
  let { e; ctx; token; relevant; _ } = position in
  let wait reason = Waiting (Session.show e ctx target ^ reason) in
  match Candidates.class_of e ctx.Context.level target with
  | None -> (
      match target with
      | Term.VFlex _ | Term.VBlocked _ -> wait " (its type is not yet known)"
      | _ ->
          Session.fail e token
            ("instance search needs a goal whose type is a datatype, record, \
              postulate, or variable, not " ^ Session.show e ctx target))
  | Some _
    when Options.backtracking_instance_search e.options
         && Arguments.non_rigid_argument e target ->
      wait " (an argument is not yet known)"
  | Some head -> (
      Levels.infer_class_level e ctx target;
      match Instances_sources.collect e ctx ~relevant head with
      | None -> wait " (the type of a candidate is not yet known)"
      | Some candidates -> choose position target candidates)

(* With --backtracking-instance-search, a candidate is kept only if each of
   its instance arguments has a solution or may still get one. A failed
   search for one is a mismatch; an exhausted depth is not. *)
and search_arguments position instances =
  let { e; ctx; depth; relevant; _ } = position in
  List.iter
    (fun ((binder : Term.binder), domain, argument) ->
      let position =
        {
          position with
          ctx = Context.argument_scope binder ctx;
          depth = depth + 1;
          relevant = relevant && not binder.irrelevant;
        }
      in
      match
        Session.erased_position e binder.erased (fun () ->
            search position domain)
      with
      | Found term ->
          if not binder.irrelevant then
            Unify.equate e.core ctx.Context.level argument
              (Session.eval e ctx term)
      | Waiting _ -> ()
      | exception Session.Error _ -> raise Term.Mismatch)
    instances

(* The test that every candidate for the goal is put to, and whether the goal
   leaves an argument of its class open. *)
and comparison_for position goal candidates =
  let { e; ctx; bound; relevant; _ } = position in
  let backtracking = Options.backtracking_instance_search e.options in
  let retry =
    e.core.postponed <> [] && List.exists Candidates.incoherent candidates
  in
  let independent =
    Witness.overlap_goal e ctx goal candidates ~retry ~bound ~backtracking
  in
  let multiple = List.compare_length_with candidates 1 > 0 in
  let capture = relevant && multiple in
  let specialize = multiple && Arguments.non_rigid_argument e goal in
  let rankable = Ranking.track_carrier_joins e ~backtracking candidates in
  let how =
    if backtracking then
      {
        (Trials.comparison ()) with
        Trials.capture;
        bound;
        arguments = search_arguments position;
      }
    else
      {
        (Trials.comparison ()) with
        Trials.capture;
        retry;
        bound;
        specialize;
        rankable;
        independent;
      }
  in
  (how, specialize)

and select position goal candidates =
  let { e; ctx; _ } = position in
  let position = { position with bound = is_bound_goal position goal } in
  let bound = position.bound in
  check_depth position goal;
  let blocked = Blockers.pending_blockers e in
  let how, flexible = comparison_for position goal candidates in
  let check candidate =
    if not (Options.backtracking_instance_search e.options) then
      Trials.check ~blocked how e ctx candidate goal
    else
      (* What the searches for arguments record is undone with the trial. *)
      let obligations = e.obligations and instances = e.instance_obligations in
      Fun.protect
        (fun () -> Trials.check ~blocked how e ctx candidate goal)
        ~finally:(fun () ->
          e.obligations <- obligations;
          e.instance_obligations <- instances)
  in
  let solutions = ref [] in
  let keep candidate =
    match check candidate with
    | Unify.Different, _ -> None
    | Unify.Waits, _ when bound -> None
    | trial, solution ->
        solutions := (candidate, solution) :: !solutions;
        Some (candidate, trial)
  in
  let checked = distinct (List.filter_map keep candidates) in
  let settled = List.for_all (fun (_, trial) -> trial = Unify.Fits) checked in
  let remaining = List.map fst checked in
  let overlap =
    settled
    || Ranking.permits_ranking e Candidates.incoherent how.rankable goal
         remaining
    || Witness.permits_overlap e.core ctx.Context.level goal remaining
         how.independent
  in
  let survivors =
    Instances_specificity.resolve_overlap e ctx ~settled:overlap remaining
    |> drop_same position goal ~settled ~flexible !solutions
  in
  #(bound, checked, survivors)

and choose position goal candidates =
  let { e; ctx; token; relevant; _ } = position in
  let #(bound, checked, survivors) = select position goal candidates in
  match survivors with
  | [] ->
      Session.fail e token
        (Printf.sprintf "No instance of type %s was found in scope."
           (Session.show e ctx goal))
  | first :: _ when (not relevant) || List.length survivors = 1 ->
      let candidate =
        if relevant then first else any_candidate checked first survivors
      in
      Found (commit { position with bound } candidate goal)
  | _ ->
      Waiting
        (Printf.sprintf "%s; candidates %s" (Session.show e ctx goal)
           (String.concat ", " (List.map (candidate_name position) survivors)))

and commit position candidate goal =
  let { e; ctx; token; bound; depth; _ } = position in
  refuse_erased position candidate;
  Term.set_origin e.core token;
  let term, instances =
    Arguments.commit_arguments e ctx token ~bound candidate goal
  in
  List.iter
    (fun ((binder : Term.binder), domain, argument) ->
      let meta =
        if binder.irrelevant then
          Session.eval e ctx (Context.fresh_meta e.core ctx)
        else argument
      in
      let position =
        {
          position with
          ctx = Context.argument_scope binder ctx;
          depth = depth + 1;
          relevant = not binder.irrelevant;
        }
      in
      Session.erased_position e binder.erased (fun () ->
          require position ~deferred:false meta domain))
    instances;
  term

(* Solve the metavariable [meta] of type [goal] by instance search now, or
   record the search to be repeated. *)
and require position ~deferred meta goal =
  let e = position.e in
  let obligation = obligation_at position ~deferred meta goal in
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

and search_obligation ~record_from e ~final obligation =
  let position =
    {
      e;
      ctx = obligation.Session.instance_ctx;
      token = obligation.instance_token;
      bound = obligation.instance_deferred;
      depth = obligation.instance_depth;
      relevant = obligation.instance_relevant;
    }
  in
  let find () =
    match obligation.instance_found with
    | Some term -> Found term
    | None -> search position obligation.instance_goal
  in
  match find () with
  | exception Depth_exhausted message ->
      Session.fail e obligation.instance_token message
  | Found term when (not final) && Witness.awaits_definition e obligation term
    ->
      obligation.instance_found <- Some term;
      obligation.instance_reason <- " (a function has no definition yet)";
      false
  | Found term ->
      accept ~record_from e obligation term;
      true
  | Waiting reason ->
      if final then
        Session.fail e obligation.instance_token
          ("Failed to solve the following constraints: Resolve instance \
            argument of type " ^ reason)
      else (
        obligation.instance_reason <- reason;
        false)

(* Agda's findInstance compares even a solved meta with the witness,
   including irrelevant goals. Proofs of propositions are equal. *)
and accept ~record_from e obligation term =
  let ctx = obligation.Session.instance_ctx in
  let is_open =
    match
      ( Eval.force e.Session.core obligation.instance_meta,
        obligation.instance_meta )
    with
    | Term.VFlex (found, _), Term.VFlex (original, _) -> found = original
    | _ -> false
  in
  if is_open || not (Session.proposition e ctx obligation.instance_goal) then (
    Term.set_origin e.core obligation.instance_token;
    Witness.equate e obligation term);
  (* Only a checkpoint that retracts new evidence may record inside a trial. *)
  match obligation.instance_meta with
  | Term.VFlex (meta, _)
    when is_open && (meta >= record_from || Option.is_none e.core.solution_trail)
    ->
      Session.Ids.replace e.session.instance_terms meta
        (Instances_bound_slots.over_bound e ctx term)
  | _ -> ()
