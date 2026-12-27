(* Whether a metavariable of [term] satisfies [p]. *)
let rec exists_meta p = function
  | Term.Meta meta -> p meta
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false
  | Term.Lam (_, body) -> exists_meta p body
  | Term.Pi (_, domain, body) -> exists_meta p domain || exists_meta p body
  | Term.App (fn, argument) -> exists_meta p fn || exists_meta p argument
  | Term.Proj (record, _, _) -> exists_meta p record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      exists_meta p level

let mentions_fresh first term = exists_meta (fun meta -> meta >= first) term

(* A bare definition from a completed group cannot mention the younger
   goal or any of its local variables. Keep that name under the pattern
   binders instead of normalizing every field of a record. *)
let fresh_closed st id meta spine =
  id >= 0
  && id < st.Term.scope.completed_globals
  && Term.meta_birth st meta >= st.scope.completed_metas
  && (not (Term.meta_frozen st meta || Term.meta_solved st meta))
  && st.operand_capture = None
  && (not st.scope.reading_line)
  && (not (Eval.rewriting_active st))
  && List.compare_length_with spine 32 <= 0

let install_closed st target term =
  match (target, term) with
  | Term.VFlex (meta, spine), Term.Def id when fresh_closed st id meta spine
    -> (
      match Unify.argument_heads st [] 0 true spine with
      | Unify.Variables (arity, _, true) ->
          Term.tick st;
          Unify.install st meta arity term
      | _ -> false)
  | _ -> false

let equate (e : Session.state) (obligation : Session.instance_obligation) term =
  let ctx = obligation.instance_ctx in
  let found = Session.eval e ctx term in
  (* Keep ordinary small records in the same normal form for HIR.
     A wide dictionary or a function under a data constructor can
     expand to a large tree during readback. *)
  let wide_or_branching = function
    | Term.VCon (_, fields) ->
        List.compare_length_with fields 8 > 0
        || List.exists
             (function
               | {
                   Term.operand_raw =
                     Term.VCon (_, [ { operand_raw = Term.VLam _ } ]);
                 } ->
                   true
               | _ -> false)
             fields
    | _ -> false
  in
  (* A completed nullary call can still be suspended. Expose the head
     for the size check, keeping the original name for installation. *)
  let result =
    match (term, found, obligation.instance_meta) with
    | Term.Def head, Term.VCall (id, [], value), Term.VFlex (meta, spine)
      when head = id && e.core.faces.path < 0
           && fresh_closed e.core id meta spine ->
        Eval.force e.core value
    | _ -> found
  in
  if
    not
      (wide_or_branching result
      && install_closed e.core obligation.instance_meta term)
  then
    match
      Unify.equate e.core ctx.Context.level obligation.instance_meta found
    with
    | () -> ()
    | exception Term.Mismatch ->
        Session.fail e obligation.instance_token
          (Printf.sprintf "%s != %s of type %s"
             (Session.show e ctx obligation.instance_meta)
             (Session.show e ctx found)
             (Session.show e ctx obligation.instance_goal))

(* Whether the witness computes only once a declared function has its
   clauses, while unification has already solved the goal with something
   else. Agda blocks this comparison on the definition. *)
let awaits_definition (e : Session.state)
    (obligation : Session.instance_obligation) term =
  let core = e.core and ctx = obligation.instance_ctx in
  let is_unwritten id =
    let global = Term.global core id in
    (not global.Term.sealed)
    &&
    match global.definition with
    | Term.Function { tree = None; builtin = None; _ } -> true
    | _ -> false
  in
  match Eval.force core obligation.instance_meta with
  | Term.VFlex _ -> false
  | solution -> (
      let found = Session.eval e ctx term in
      match Eval.force core found with
      | Term.VBlocked (_, _, blocker) when Term.is_undefined blocker ->
          is_unwritten (Term.undefined_function blocker)
          && not (Unify.convertible core ctx.Context.level solution found)
      | _ -> false)

(* Snapshot the goal before candidate assignments. A trial can expose
   dependencies of another application through an earlier equation. *)
type overlap_goal = { ids : int list; mutable independent : bool }

let overlap_goal (e : Session.state) ctx goal candidates ~retry ~bound
    ~backtracking =
  let st = e.core in
  let ids = ref [] in
  let note id =
    Term.tick st;
    if not (List.mem id !ids) then ids := id :: !ids;
    List.length !ids > 16
  in
  if
    (not retry) || bound || backtracking
    || List.compare_length_with candidates 1 <= 0
    || st.operand_capture <> None || Eval.rewriting_active st
    || Options.cubical e.options = `None
    || Eval.readback_has_meta st ctx.Context.level note goal
  then None
  else Some { ids = !ids; independent = true }

let restrict_overlap st before = function
  | None | Some { independent = false; _ } -> ()
  | Some overlap ->
      let mentions id =
        Term.tick st;
        List.mem id overlap.ids
      in
      let rec independent pending =
        pending == before
        ||
        match pending with
        | [] -> false
        | (q : Term.postponed) :: tail ->
            Term.tick st;
            (not q.guarded)
            && (not
                  (Eval.readback_has_meta st q.level mentions q.left
                  || Eval.readback_has_meta st q.level mentions q.right))
            && independent tail
      in
      if not (independent st.Term.postponed) then overlap.independent <- false

(* Agda's checkCandidateForMeta permits overlap when none of the
   trial blockers occurs in the goal. The winner is checked on commit. *)
let permits_overlap st level goal remaining = function
  | Some { independent = true; _ } -> true
  | _ ->
      let overlapping, overlappable =
        Instances_candidates.(overlapping, overlappable)
      in
      List.compare_length_with remaining 1 > 0
      && List.exists (fun c -> overlapping c || overlappable c) remaining
      && not (exists_meta (fun _ -> true) (Eval.quote st level goal))

(* Check the entire older prefix before pruning a call. A completed
   definition cannot acquire a later meta, and a frozen parameter cannot
   wake an equation during an instance trial. Every meta of the settled
   prefix is solved or frozen. *)
let stable_prefix (core : Term.t) =
  let count = core.scope.completed_metas in
  let rec scan i =
    i >= count
    ||
    (if i land 63 = 0 then Term.tick core;
     (Term.meta_solved core i || Term.meta_frozen core i) && scan (i + 1))
  in
  count <= Term.meta_count core
  && count <= 1 lsl 20
  && scan (Metas.Dependencies.settle core count)

(* Consult only the arguments of a completed call when none of them can
   reach an open meta or a later definition. Otherwise read the actual
   result, since an unused argument need not block the equation. *)
let waking_blockers ?limit core stable level note value =
  let before = core.Term.scope.completed_globals in
  let remaining =
    ref
      (match limit with
      | Some n -> n
      | None -> if core.call_inference = Term.Lossy then 32_768 else 4096)
  in
  let pending = Eval.Readback.Calls (fun id -> id >= before) in
  let rec visit query level value =
    if !remaining = 0 then true
    else (
      decr remaining;
      if !remaining land 63 = 0 then Term.tick core;
      match value with
      | Term.VCall (id, args, _)
        when id >= 0 && id < before && Lazy.force stable
             && not
                  (Eval.readback_occurs core pending (visit pending) level
                     (Term.VDef (id, args))) ->
          false
      | _ -> Eval.readback_occurs core query (visit query) level value)
  in
  not (visit (Eval.Readback.Pending note) level value)

(* A solved argument of an open application can hide a large proof.
   Read actual dependencies first. If the bounded walk stops, certify
   that the argument cannot add another live blocker, then visit the
   other arguments normally. *)
let covered core found value =
  let pending id = not (Term.meta_frozen core id || List.mem id !found) in
  List.compare_length_with !found 32 <= 0
  && Metas.Dependencies.closed ~observed:true core pending value

(* Whether the metavariables found so far are all that [value] can reach. The
   rest of a large normal form then adds none. *)
let found_all core found value =
  let known id = List.mem id !found in
  not (Value_graph.may_hold_meta ~known core value)

let projected_blockers core stable level note found value =
  match value with
  | Term.VCall (id, Term.EApp { operand_raw = Term.VBlocked _ } :: _, _)
    when core.Term.call_inference = Term.Lossy
         && core.retain_calls
         && (not core.scope.reading_endpoint)
         && id >= 0
         && id < core.scope.completed_globals
         && !found <> [] ->
      covered core found value
  | Term.VFlex (m, Term.EApp { operand_raw = Term.VFlex (n, _) as arg } :: rest)
    when core.Term.call_inference = Term.Lossy
         && core.retain_calls
         && (not core.scope.reading_endpoint)
         && (not (Term.meta_solved core m))
         && Term.meta_solved core n ->
      (waking_blockers ~limit:524_288 core stable level note arg
      || covered core found arg)
      &&
      (ignore (Eval.readback_has_meta core level note (Term.VFlex (m, rest)));
       true)
  | _ -> false

(* The postponed equations, each with the metavariables it waits on. *)
let equation_blockers ?(waking = false) core =
  let compact =
    waking && core.Term.faces.path < 0
    && (not core.scope.reading_line)
    && (core.call_inference = Term.Unique || core.call_inference = Term.Lossy)
    && core.solution_trail = None
    && core.scope.completed_globals > 0
  in
  let stable = lazy (stable_prefix core) in
  List.map
    (fun (equation : Term.postponed) ->
      Term.tick core;
      let found = ref [] in
      let note meta =
        if not (List.mem meta !found) then found := meta :: !found;
        false
      in
      let side value =
        (* Visit every dependency, even after the first hit. Keep the
           original forcing order when observing operands or rewriting. *)
        if core.operand_capture <> None || Eval.rewriting_active core then
          ignore (exists_meta note (Eval.quote core equation.level value))
        else if
          not
            (compact
            && (waking_blockers core stable equation.level note value
               || projected_blockers core stable equation.level note found value
               || found_all core found value))
        then ignore (Eval.readback_has_meta core equation.level note value)
      in
      side equation.left;
      side equation.right;
      (equation, !found))
    (Term.postponed core)

(* A constant instance such as [fn {{p}} {{q}} = trust] has no
   dependencies in its witness. Compare that constructor even when the
   premises are pending. Committing the chosen candidate still requires
   every premise. Never reduce through a split or inspect an open field. *)
let constant_witness e term =
  let rec body count = function
    | Term.Body (Term.Con id as witness)
      when count = 0
           && (Term.constructor_info e.Session.core id).Term.fields = 0
           && Term.rewrite_rules_for e.core id = [] ->
        Some witness
    | Term.Bind tree when count > 0 ->
        Term.tick e.core;
        body (count - 1) tree
    | _ -> None
  in
  let rec head count = function
    | Term.App (fn, _) ->
        Term.tick e.core;
        head (count + 1) fn
    | Term.Def id when id >= 0 -> (
        match Term.global e.core id with
        | {
         Term.definition =
           Term.Function { Term.tree = Some tree; Term.builtin = None; _ };
         Term.sealed = false;
         _;
        }
          when Term.rewrite_rules_for e.core id = [] ->
            body count tree
        | _ -> None)
    | _ -> None
  in
  head 0 term

(* Snapshot the inferred class only for constructor witnesses. No trial
   metavariable can survive the rollback, even in the method types. *)
let snapshot e ctx goal body =
  let rec constructed = function
    | Term.App (fn, _) ->
        Term.tick e.Session.core;
        constructed fn
    | Term.Con _ -> true
    | _ -> false
  in
  if not (constructed body) then None
  else
    let target = Eval.quote e.core ctx.Context.level goal in
    if exists_meta (fun _ -> true) target then None else Some target

let capture e ctx ~specialize ~first term goal =
  (* Inspect the applied candidate before normalizing. A record
     body can hide a fresh dependency under a field. Only a direct
     constant constructor supplies a witness in that case. *)
  let rec open_meta meta =
    meta >= first
    && exists_meta
         (fun inner -> inner = meta || open_meta inner)
         (Eval.quote e.Session.core ctx.Context.level
            (Session.eval e ctx (Term.Meta meta)))
  in
  let witness =
    if not (exists_meta open_meta term) then
      Some (Eval.quote e.core ctx.level (Session.eval e ctx term))
    else constant_witness e term
  in
  (* Only an instantiated candidate has a trial-specific family.
     A fixed instance cannot supply the missing class arguments
     for comparing unrelated overloaded methods. *)
  Option.map
    (fun body ->
      ( body,
        if specialize && mentions_fresh first term then snapshot e ctx goal body
        else None ))
    witness

(* Type-directed equality can use proof irrelevance under a field or a
   function. As in Agda's [pureEqualTermB], test it without committing
   assignments. *)
let agrees e ctx ~settled ~flexible goal (solution, target) =
  let core = e.Session.core and level = ctx.Context.level in
  let left = Session.eval e ctx solution in
  let pure check =
    Unify.trial ~commit:false core (fun () ->
        let solved = Term.solved_count core in
        check ();
        if Term.solved_count core <> solved then raise Term.Mismatch)
    = Unify.Fits
  in
  let equal goal right =
    Unify.convertible core level left right
    || settled
       && (not (exists_meta (fun _ -> true) (Eval.quote core level goal)))
       && pure (fun () ->
              Unify.equate_argument core
                ~variable_type:(stack_ fun variable ->
                  Context.slot_type ctx variable)
                level goal left right [@nontail])
  in
  fun (other, type_) ->
    if (not flexible) || Term.equal_terms solution other then
      equal goal (Session.eval e ctx other)
    else
      (* Two record literals can compute the same methods after the trials
         fix an open family. Compare them only at a common, meta-free type. *)
      match (target, type_) with
      | Some a, Some b ->
          let common = Session.eval e ctx a in
          pure (fun () ->
              Unify.equate_types core
                ~variable_type:(stack_ fun variable ->
                  Context.slot_type ctx variable)
                level common (Session.eval e ctx b) [@nontail])
          && equal common (Session.eval e ctx other)
      | _ -> false
