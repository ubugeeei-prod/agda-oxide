let instantiate, hidden = Instances_candidates.(instantiate, hidden)
let raw_meta e ctx _ _ = Context.fresh_meta e.Session.core ctx

(* An instance argument is solved by search, never by eta expansion, so it is
   no obligation of the ordinary kind. *)
let argument_meta e ctx token (binder : Core.binder) domain =
  if binder.Core.visibility = Core.Instance then
    Context.fresh_meta e.Session.core ctx
  else Metas.typed_meta e ctx token domain

(* Whether a metavariable of [term] satisfies [p]. *)
let rec exists_meta p = function
  | Core.Meta meta -> p meta
  | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      false
  | Core.Lam (_, body) -> exists_meta p body
  | Core.Pi (_, domain, body) -> exists_meta p domain || exists_meta p body
  | Core.App (fn, argument) -> exists_meta p fn || exists_meta p argument
  | Core.Proj (record, _, _) -> exists_meta p record
  | Core.Sort (Core.Universe level | Core.Proposition level | Core.Strict level)
    ->
      exists_meta p level

let mentions_fresh first term = exists_meta (fun meta -> meta >= first) term

(* The postponed equations, each with the metavariables it waits on. *)
let blockers e =
  List.map
    (fun (equation : Core.postponed) ->
      Core.tick e.Session.core;
      let found = ref [] in
      let note meta =
        if not (List.mem meta !found) then found := meta :: !found;
        false
      in
      let side value =
        ignore (exists_meta note (Core.quote e.core equation.Core.level value))
      in
      side equation.left;
      side equation.right;
      (equation, !found))
    (Core.postponed e.core)

(* A constant instance such as [fn {{p}} {{q}} = trust] has no
   dependencies in its witness. Compare that constructor even when the
   premises are pending. Committing the chosen candidate still requires
   every premise. Never reduce through a split or inspect an open field. *)
let constant_witness e term =
  let rec body count = function
    | Core.Body (Core.Con id as witness)
      when count = 0
           && (Core.constructor_info e.Session.core id).Core.fields = 0
           && Core.rewrite_rules_for e.core id = [] ->
        Some witness
    | Core.Bind tree when count > 0 ->
        Core.tick e.core;
        body (count - 1) tree
    | _ -> None
  in
  let rec head count = function
    | Core.App (fn, _) ->
        Core.tick e.core;
        head (count + 1) fn
    | Core.Def id when id >= 0 -> (
        match Core.global e.core id with
        | {
         Core.definition =
           Core.Function { Core.tree = Some tree; Core.builtin = None; _ };
         Core.sealed = false;
         _;
        }
          when Core.rewrite_rules_for e.core id = [] ->
            body count tree
        | _ -> None)
    | _ -> None
  in
  head 0 term

(* A failed candidate or one that only solves its own fresh parameters
   cannot wake an earlier equation. Discover dependencies only on the first
   assignment to an older meta, after rolling back to the original state.
   Keep eager readback when forcing can record operands or apply rewrites. *)
exception Need_blockers

let pending_blockers e =
  if Core.postponed e.Session.core = [] then ref (Some [])
  else if e.core.operand_capture <> None || Core.rewriting_active e.core then
    ref (Some (blockers e))
  else ref None

(* Compare a candidate with the goal, undoing every change. A candidate that
   fits also returns the solution it would give, unless that still mentions a
   metavariable the comparison made. *)
let check ?(arguments = fun _ -> ()) ?blocked e ctx candidate goal =
  let blocked = match blocked with Some b -> b | None -> pending_blockers e in
  let first = Core.meta_count e.Session.core in
  let solution = ref None in
  let attempt () =
    Core.trial ~commit:false e.core (fun () ->
        let term, result, instances =
          instantiate e ctx ~fresh:(raw_meta e ctx) candidate
        in
        Core.equate e.core ctx.Context.level result goal;
        (* As upstream's [checkCandidateForMeta], an equation postponed
           before the search may now fail and rule the candidate out. Only
           an equation that waited on a metavariable the comparison solved
           is woken: another one may still be decided otherwise later. *)
        (match !blocked with
        | Some [] -> ()
        | Some blocked ->
            let awake equation =
              match List.assq_opt equation blocked with
              | Some metas -> List.exists (Core.meta_solved e.core) metas
              | None -> false
            in
            Core.wake ~awake e.core
        | None ->
            let older (id, _) =
              Core.tick e.core;
              id < first
            in
            if List.exists older (Option.get e.core.solution_trail) then
              raise Need_blockers);
        arguments instances;
        (* Inspect the applied candidate before normalizing. A record
           body can hide a fresh dependency under a field. Only a direct
           constant constructor supplies a witness in that case. *)
        let rec open_meta meta =
          meta >= first
          && exists_meta
               (fun inner -> inner = meta || open_meta inner)
               (Core.quote e.core ctx.level
                  (Session.eval e ctx (Core.Meta meta)))
        in
        if not (exists_meta open_meta term) then
          solution :=
            Some (Core.quote e.core ctx.level (Session.eval e ctx term))
        else solution := constant_witness e term)
  in
  let trial =
    try attempt ()
    with Need_blockers ->
      blocked := Some (blockers e);
      attempt ()
  in
  (trial, !solution)

let fits e ctx candidate goal = fst (check e ctx candidate goal)

(* [specific] is strictly more specific than [general] when, with the hidden
   variables of [specific] fixed, [general] can be instantiated to it. *)
let specialises e ctx specific general =
  let rec peel ctx type_ =
    Core.tick e.Session.core;
    match Core.force e.core type_ with
    | Core.VPi (binder, domain, closure) when hidden binder ->
        peel
          (Session.bind e ctx binder.Core.name binder domain)
          (Core.instantiate e.core closure
             (Core.VRigid (ctx.Context.level, [])))
    | type_ -> (ctx, type_)
  in
  let inner, target = peel ctx specific.Instances_candidates.candidate_type in
  fits e inner general target <> Core.Different

let overlapping c =
  match c.Instances_candidates.candidate_overlap with
  | Some (Session.Overlapping | Session.Overlaps | Session.Incoherent) -> true
  | _ -> false

let overlappable c =
  match c.Instances_candidates.candidate_overlap with
  | Some (Session.Overlappable | Session.Overlaps | Session.Incoherent) -> true
  | _ -> false

let incoherent c =
  c.Instances_candidates.candidate_overlap = Some Session.Incoherent

let overlaps e ctx newer older =
  (overlapping newer || overlappable older)
  && specialises e ctx newer older
  && not (specialises e ctx older newer)

(* The insertion of Agda's [resolveInstanceOverlap] for any overlap
   relation: drop every candidate that a strictly more specific one
   overlaps, keeping overlapping candidates that lost as guards against
   later ones. [OverlapInsertion.resolve] in instances.agda transcribes it,
   and instances_test.ml compares the two on every small relation. *)
let insert_overlapping ~overlaps ~overlapping ~tick candidates =
  let rec insert_new (survivors, guards) newer = function
    | [] -> ([ newer ], guards)
    | older :: olds as old_items ->
        if overlaps newer older then
          let items, guards = insert_new (survivors, guards) newer olds in
          if (not (overlapping newer)) && overlapping older then (items, guards)
          else (items, older :: guards)
        else if overlaps older newer then
          if overlapping older || not (overlapping newer) then
            (old_items, guards)
          else
            ( List.filter (fun item -> not (overlaps newer item)) old_items,
              newer :: guards )
        else
          let items, guards = insert_new (survivors, guards) newer olds in
          (older :: items, guards)
  in
  let insert newer (survivors, guards) =
    tick ();
    if List.exists (fun guard -> overlaps guard newer) guards then
      (survivors, guards)
    else insert_new (survivors, guards) newer survivors
  in
  fst (List.fold_right insert candidates ([], []))

(* Agda's [resolveInstanceOverlap]. Incoherent candidates sink below the
   coherent survivors. *)
let resolve_overlap e ctx ~settled candidates =
  match candidates with
  | first :: _ when List.for_all incoherent candidates -> [ first ]
  | first :: _
    when List.for_all
           (fun c ->
             c.Instances_candidates.candidate_overlap
             = Some Session.Field_overlap)
           candidates ->
      [ first ]
  | _
    when List.for_all
           (fun c -> c.Instances_candidates.candidate_overlap = None)
           candidates
         || not settled ->
      candidates
  | _ ->
      let survivors =
        insert_overlapping ~overlaps:(overlaps e ctx) ~overlapping
          ~tick:(fun () -> Core.tick e.Session.core)
          candidates
      in
      let global c = c.Instances_candidates.candidate_global <> None in
      let sunk, coherent = List.partition incoherent survivors in
      if List.for_all global sunk then
        match coherent with [ c ] -> [ c ] | _ -> coherent @ sunk
      else survivors
