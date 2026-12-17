let instantiate, hidden, overlapping, overlappable, incoherent =
  Instances_candidates.
    (instantiate, hidden, overlapping, overlappable, incoherent)

(* Defer backtracking on an unknown argument to avoid searching recursively
   for a type that has no known head. A constructor fixes the head even if
   some fields are open. Comparing a candidate may determine those fields,
   including through an instance argument of its own. Levels and frozen
   generalizable variables do not block the search. *)
let non_rigid_argument (e : Session.state) goal =
  let rec within value =
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VFlex (meta, spine) ->
        (not (Term.meta_frozen e.core meta)) || elims spine
    | Term.VDef (head, spine) ->
        (* Eliminations are stored newest first. A dependent domain can
           only be instantiated with the preceding arguments in order. *)
        let ordered =
          match spine with
          | [] | [ _ ] -> spine
          | _ ->
              List.fold_left
                (fun acc elim ->
                  Term.tick e.core;
                  elim :: acc)
                [] spine
        in
        arguments (Term.global e.core head).Term.type_value ordered
    | Term.VRigid (_, spine) -> elims spine
    | Term.VCon _ -> false
    | _ -> false
  and elims spine =
    List.exists
      (function
        | Term.EApp value ->
            let value = Eval.force_operand e.core value in
            within value
        | Term.EProj _ -> false)
      spine
  and arguments type_ spine =
    match (spine, Eval.force e.core type_) with
    | Term.EApp value :: rest, Term.VPi (_, domain, closure) ->
        let value = Eval.force_operand e.core value in
        let level =
          match Eval.force e.core domain with
          | Term.VDef (id, []) -> id = Term.level_type
          | _ -> false
        in
        ((not level) && within value)
        || arguments (Eval.instantiate e.core closure value) rest
    | _ -> elims spine
  in
  within goal

(* An instance argument is solved by search, never by eta expansion, so it is
   no obligation of the ordinary kind. *)
let argument_meta e ctx token (binder : Term.binder) domain =
  if binder.visibility = Term.Instance then
    Context.fresh_meta e.Session.core ctx
  else if binder.erased then
    Session.erased_position e true (fun () ->
        Metas.typed_meta e ctx token domain)
  else Metas.typed_meta e ctx token domain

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

(* The postponed equations, each with the metavariables it waits on. *)
let equation_blockers e =
  List.map
    (fun (equation : Term.postponed) ->
      Term.tick e.Session.core;
      let found = ref [] in
      let note meta =
        if not (List.mem meta !found) then found := meta :: !found;
        false
      in
      let side value =
        ignore (exists_meta note (Eval.quote e.core equation.level value))
      in
      side equation.left;
      side equation.right;
      (equation, !found))
    (Term.postponed e.core)

type blocked = {
  equations : (Term.postponed * int list) list;
  constructors : (int * Session.constructor_obligation) list;
}

let direct_overload (obligation : Session.constructor_obligation) =
  List.compare_length_with obligation.constructor_candidates 1 > 0
  &&
  match obligation.constructor_operands with
  | Session.Bare_constructor _
  | Session.Written_constructor { head = Session.Direct_constructor _; _ } ->
      true
  | _ -> false

let can_compare_constructor_heads e =
  e.Session.core.operand_capture = None && not (Eval.rewriting_active e.core)

(* An overloaded constructor waits for the head of its expected type.
   A trial that fixes that head to a different datatype cannot satisfy it.
   Inspect the head without checking operands or recording a selection. *)
let constructor_blockers e =
  if not (can_compare_constructor_heads e) then []
  else
    List.filter_map
      (fun (obligation : Session.constructor_obligation) ->
        Term.tick e.core;
        if direct_overload obligation then
          match Eval.force e.core obligation.constructor_type with
          | Term.VFlex (meta, _) -> Some (meta, obligation)
          | _ -> None
        else None)
      e.constructor_obligations

let blockers e =
  { equations = equation_blockers e; constructors = constructor_blockers e }

let reject_wrong_constructor_heads e constructors =
  List.iter
    (fun (meta, (obligation : Session.constructor_obligation)) ->
      Term.tick e.Session.core;
      if Term.meta_solved e.core meta then
        match Eval.force e.core obligation.constructor_type with
        | Term.VDef (data, _) when data >= 0 -> (
            match (Term.global e.core data).Term.definition with
            (* A rigid primitive or postulate cannot own a data constructor.
               A computed head can still become a datatype. *)
            | Term.Axiom | Term.Primitive (Term.Text_type _) ->
                raise Term.Mismatch
            | Term.Datatype _ ->
                let owns id =
                  Term.tick e.core;
                  (Session.constructor_of e id).Term.datatype = data
                in
                let candidates =
                  match obligation.constructor_operands with
                  | Session.Written_constructor { trial_candidates; _ } ->
                      trial_candidates
                  | _ -> obligation.constructor_candidates
                in
                if not (List.exists owns candidates) then raise Term.Mismatch
            | _ -> ())
        (* A type parameter cannot own a constructor. The signature's
           designated frozen metavariables stand for type parameters too. *)
        | Term.VRigid (level, [])
          when level >= 0 && level < obligation.constructor_ctx.level ->
            raise Term.Mismatch
        | Term.VFlex (meta, _) when Instances_candidates.rigid_blocker e meta ->
            raise Term.Mismatch
        | _ -> ())
    constructors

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

(* A failed candidate or one that only solves its own fresh parameters
   cannot wake an earlier equation. Discover dependencies only on the first
   assignment to an older meta, after rolling back to the original state.
   Keep eager readback when forcing can record operands or apply rewrites. *)
exception Need_blockers

let pending_blockers e =
  let needs_constructors () =
    e.Session.constructor_obligations <> []
    && can_compare_constructor_heads e
    && List.exists
         (fun obligation ->
           Term.tick e.core;
           direct_overload obligation)
         e.constructor_obligations
  in
  if Term.postponed e.Session.core = [] && not (needs_constructors ()) then
    ref (Some { equations = []; constructors = [] })
  else if e.core.operand_capture <> None || Eval.rewriting_active e.core then
    ref (Some (blockers e))
  else ref None

let index_variable st = function
  | Term.EApp arg -> (
      Term.tick st;
      match Eval.force st (Eval.force_operand st arg) with
      | Term.VRigid (v, []) -> Some v
      | _ -> None)
  | Term.EProj _ -> None

(* If [M xs i] is a datatype in the trial but [M xs a] must have a
   rigid local head, substituting [a] for the fresh [i] is impossible.
   The same holds with the two heads exchanged. *)
let reject_incompatible_family e level before meta args ~local_head =
  let st = e.Session.core in
  let variable = index_variable st in
  let rec same_outer xs ys =
    match (xs, ys) with
    | [], [] -> true
    | x :: xs, y :: ys -> (
        match (variable x, variable y) with
        | Some a, Some b when a = b && a >= 0 && a < level -> same_outer xs ys
        | _ -> false)
    | _ -> false
  in
  let clashes = function
    | Term.VRigid (v, _) -> (not local_head) && v >= 0 && v < level
    | Term.VDef (id, _) when local_head && id >= 0 -> (
        match Session.datatype_of e id with
        | Some { defined = true; _ } -> true
        | _ -> false)
    | _ -> false
  in
  let check xs left right =
    match Eval.force st left with
    | Term.VFlex (id, arg :: ys)
      when id = meta && clashes (Eval.force st right) && same_outer xs ys -> (
        match variable arg with
        | Some a when a >= 0 && a < level -> raise Term.Mismatch
        | _ -> ())
    | _ -> ()
  in
  match args with
  | index :: xs when variable index = Some level ->
      let depth = if local_head then level else level + 1 in
      List.iter
        (fun (q : Term.postponed) ->
          Term.tick st;
          if q.level = depth && not q.guarded then (
            check xs q.left q.right;
            check xs q.right q.left))
        before
  | _ -> ()

(* A candidate parameter introduced outside a family cannot depend on
   the family's index. Reject only a direct escape through a relevant
   final argument of a rigid datatype. An applied metavariable, a record
   index admitting eta or a reducible family may still compare equal. *)
let reject_escaping_index e level first before =
  let st = e.Session.core in
  let outer x =
    match index_variable st x with Some v -> v < level | None -> false
  in
  let rec relevant n = function
    | Term.Pi (_, _, body) when n > 0 ->
        Term.tick st;
        relevant (n - 1) body
    | Term.Pi (binder, Term.Def domain, Term.Sort (Term.Universe _)) -> (
        (not (binder.irrelevant || binder.erased))
        &&
        match (Term.global st domain).definition with
        | Term.Datatype { defined = true; record = false; _ } -> (
            match (Term.global st domain).type_ with
            | Term.Sort (Term.Universe _) -> true
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let check depth left right =
    match (Eval.force st left, Eval.force st right) with
    | Term.VFlex (meta, args), Term.VDef (id, _)
      when meta < first
           && depth = level + 1
           && before <> [] && st.operand_capture = None -> (
        match Session.datatype_of e id with
        | Some { defined = true; _ } ->
            reject_incompatible_family e level before meta args
              ~local_head:false
        | _ -> ())
    | Term.VFlex (meta, args), Term.VRigid (v, _)
      when meta < first && v >= 0 && v < level
           && depth = level + 1
           && before <> [] && st.operand_capture = None ->
        reject_incompatible_family e level before meta args ~local_head:true
    | Term.VFlex (meta, args), Term.VDef (id, Term.EApp last :: rest)
      when meta >= first && List.for_all outer args -> (
        match Eval.force st (Eval.force_operand st last) with
        | Term.VRigid (v, []) when v >= level -> (
            match Session.datatype_of e id with
            | Some { defined = true; _ }
              when relevant (List.length rest) (Term.global st id).type_ ->
                raise Term.Mismatch
            | _ -> ())
        | _ -> ())
    | _ -> ()
  in
  let rec inspect equations =
    if equations != before then
      match equations with
      | [] -> ()
      | (q : Term.postponed) :: rest ->
          Term.tick st;
          if q.level > level && not q.guarded then (
            check q.level q.left q.right;
            check q.level q.right q.left);
          inspect rest
  in
  if not (Eval.rewriting_active st) then inspect st.postponed

(* A function carrier reveals its domain and codomain even when its sort
   exposes only the join of their levels. Use only known small sorts of
   rigid arguments to constrain the candidate's fresh levels. A cumulative
   universe would give a bound instead of an equality. *)
let infer_carrier_level e ctx (argument, level) =
  Term.tick e.Session.core;
  match Eval.force e.core (Session.eval e ctx argument) with
  | (Term.VRigid (_, []) | Term.VSort (Term.VUniverse _) | Term.VFlex (_, []))
    as carrier -> (
      match Session.type_of e ctx carrier with
      | Some (Term.VSort (Term.VUniverse actual)) ->
          Unify.equate e.core ctx.level level actual
      | _ -> ())
  | _ -> ()

(* The initial level join of a class can wait for the parameters of
   a later argument. Once those parameters have been solved, retry only
   this candidate's equations. When generalization has already bound
   the goal, an unresolved trial would be discarded by [choose]. *)
let settle_bound_trial st before =
  let[@tail_mod_cons] rec added equations =
    if equations == before then []
    else
      match equations with
      | q :: rest ->
          Term.tick st;
          q :: added rest
      | [] -> raise Term.Mismatch
  in
  if before <> [] then st.Term.postponed <- added st.postponed;
  match Unify.retry st with
  | None when st.postponed = [] -> st.postponed <- before
  | _ -> raise Term.Mismatch

(* Waking older equations can make a trial's own constraints reflexive.
   Retry them in isolation. Mark the trial settled only if replay needs
   no further assignments, preserving overlap blockers on failure. *)
let discard_settled st before =
  let solved = st.Term.solved and count = st.meta_count in
  try
    Unify.undo_on_error st (fun () ->
        settle_bound_trial st before;
        if st.solved <> solved || st.meta_count <> count then
          raise Term.Mismatch)
  with Term.Mismatch -> ()

(* Agda's instance discrimination tree gives sorts and function
   spaces distinct rigid keys. Consult those keys before retrying
   every argument of an incompatible class telescope. Registered
   candidates retain the value of an irrelevant argument under the
   erasure wrapper, even though conversion skips it. *)
let carrier_conflict st left right =
  let head arg =
    let value =
      match arg.Term.operand_raw with
      | Term.VDef (id, [ Term.EApp inner ]) when id = Term.erased ->
          inner.operand_raw
      | value -> value
    in
    match value with
    | Term.VFlex (id, _) when Term.meta_solved st id -> Eval.force st value
    | _ -> value
  in
  let data id =
    let entry = Term.global st id in
    (not entry.sealed)
    &&
    match entry.definition with
    | Term.Datatype { defined = true; _ } -> true
    | _ -> false
  in
  let rec universe type_ rest =
    Term.tick st;
    match (type_, rest) with
    | Term.Pi (_, Term.Sort _, _), [] -> true
    | Term.Pi (_, _, body), Term.EApp _ :: rest -> universe body rest
    | _ -> false
  in
  (* [splitTermKey] can recognize the head of a local in the goal
     even under projections. On the candidate side use only bare
     locals. An instance parameter remains flexible in the trial. *)
  let incompatible a b =
    match (head a, head b) with
    | Term.VSort _, (Term.VPi _ | Term.VRigid _)
    | (Term.VPi _ | Term.VRigid (_, [])), Term.VSort _
    | Term.VPi _, Term.VRigid _
    | Term.VRigid (_, []), Term.VPi _ ->
        true
    | (Term.VSort _ | Term.VPi _), Term.VDef (id, _)
    | Term.VDef (id, _), (Term.VSort _ | Term.VPi _) ->
        data id
    | Term.VPi (a, _, _), Term.VPi (b, _, _) -> a.visibility <> b.visibility
    | _ -> false
  in
  let rec conflict id left right =
    match (left, right) with
    | Term.EApp a :: xs, Term.EApp b :: ys ->
        Term.tick st;
        if incompatible a b then
          data id && universe (Term.global st id).type_ xs
        else conflict id xs ys
    | _ -> false
  in
  match (left, right) with
  | Term.VDef (id, xs), Term.VDef (other, ys) when id = other ->
      conflict id xs ys
  | _ -> false

(* Compare a candidate with the goal, undoing every change. A candidate that
   fits also returns the solution it would give, unless that still mentions a
   metavariable the comparison made. *)
let check ?(retry = false) ?(lookup = true) ?(bound = false)
    ?(arguments = fun _ -> ()) ?blocked e ctx candidate goal =
  let blocked = match blocked with Some b -> b | None -> pending_blockers e in
  let first = Term.meta_count e.Session.core in
  let solution = ref None in
  let attempt () =
    Unify.trial ~commit:false e.core (fun () ->
        let levels = ref [] in
        let fresh binder domain =
          let argument = Context.fresh_meta e.core ctx in
          (if bound && binder.Term.visibility = Term.Implicit then
             match domain with
             | Term.VSort (Term.VUniverse (Term.VFlex (meta, _) as level))
               when meta >= first ->
                 levels := (argument, level) :: !levels
             | _ -> ());
          argument
        in
        let term, result, instances = instantiate e ctx ~fresh candidate in
        let before = e.core.postponed and solved = e.core.solved in
        if
          lookup
          && candidate.candidate_global <> None
          && e.core.operand_capture = None
          && (not (Eval.rewriting_active e.core))
          && carrier_conflict e.core result goal
        then raise Term.Mismatch;
        (* Match the same checked types as [Session.unify] on commit.
           A pointwise definition of a relation may need the class
           telescope to compare it with a partial application by eta. *)
        Unify.equate_types e.core
          ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
          ctx.Context.level result goal;
        if e.core.postponed != before then
          reject_escaping_index e ctx.level first before;
        if bound && e.core.solved <> solved then (
          if !levels <> [] && not (Options.cumulativity e.options) then
            List.iter (infer_carrier_level e ctx) !levels;
          if e.core.postponed != before then settle_bound_trial e.core before);
        (* As upstream's [checkCandidateForMeta], an equation postponed
           before the search may now fail and rule the candidate out. Only
           an equation that waited on a metavariable the comparison solved
           is woken: another one may still be decided otherwise later. *)
        (match !blocked with
        | Some { equations = []; constructors = [] } -> ()
        | Some blocked ->
            if blocked.equations <> [] then (
              let awake equation =
                match List.assq_opt equation blocked.equations with
                | Some metas -> List.exists (Term.meta_solved e.core) metas
                | None -> false
              in
              let prior = e.core.solved in
              Unify.wake ~awake e.core;
              if
                retry && e.core.solved <> prior && e.core.postponed != before
                && (not bound)
                && Options.cubical e.options <> `None
              then discard_settled e.core before);
            reject_wrong_constructor_heads e blocked.constructors
        | None ->
            let older (id, _) =
              Term.tick e.core;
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
               (Eval.quote e.core ctx.level
                  (Session.eval e ctx (Term.Meta meta)))
        in
        if not (exists_meta open_meta term) then
          solution :=
            Some (Eval.quote e.core ctx.level (Session.eval e ctx term))
        else solution := constant_witness e term)
  in
  let trial =
    try attempt ()
    with Need_blockers ->
      blocked := Some (blockers e);
      attempt ()
  in
  (trial, !solution)

(* Keep only a closed nullary constructor shared by all fitting trials.
   A waiting candidate could still disagree. No witness or fresh metavariable
   can escape a rollback via the constructor identifier. *)
let common_constructor (e : Session.state) ctx goal index candidates =
  let blocked = pending_blockers e and common = ref None in
  let agrees candidate =
    let observed = ref None in
    let arguments _ =
      match Eval.force e.core index with
      | Term.VCon (id, []) -> observed := Some id
      | _ -> ()
    in
    match fst (check ~blocked ~arguments e ctx candidate goal) with
    | Unify.Different -> true
    | Unify.Waits -> false
    | Unify.Fits -> (
        match (!observed, !common) with
        | None, _ -> false
        | Some _, None ->
            common := !observed;
            true
        | Some id, Some first -> first = id)
  in
  List.for_all agrees candidates
  &&
  match !common with
  | Some id -> Unify.try_equate e.core ctx.level index (Term.VCon (id, []))
  | None -> false

let fits e ctx candidate goal = fst (check ~lookup:false e ctx candidate goal)

(* [specific] is strictly more specific than [general] when, with the hidden
   variables of [specific] fixed, [general] can be instantiated to it. *)
let specialises e ctx (specific : Instances_candidates.instance_candidate)
    general =
  let rec peel ctx type_ =
    Term.tick e.Session.core;
    match Eval.force e.core type_ with
    | Term.VPi (binder, domain, closure) when hidden binder ->
        peel
          (Session.bind e ctx binder.Term.name binder domain)
          (Eval.instantiate e.core closure
             (Term.VRigid (ctx.Context.level, [])))
    | type_ -> (ctx, type_)
  in
  let inner, target = peel ctx specific.candidate_type in
  fits e inner general target <> Unify.Different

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
  let module Candidates = Instances_candidates in
  match candidates with
  | first :: _ when List.for_all incoherent candidates -> [ first ]
  | first :: _
    when List.for_all
           (fun (c : Candidates.instance_candidate) ->
             c.candidate_overlap = Some Session.Field_overlap)
           candidates ->
      [ first ]
  | _
    when List.for_all
           (fun (c : Candidates.instance_candidate) ->
             c.candidate_overlap = None)
           candidates
         || not settled ->
      candidates
  | _ ->
      let survivors =
        insert_overlapping ~overlaps:(overlaps e ctx) ~overlapping
          ~tick:(fun () -> Term.tick e.Session.core)
          candidates
      in
      let global (c : Candidates.instance_candidate) =
        c.candidate_global <> None
      in
      let sunk, coherent = List.partition incoherent survivors in
      if List.for_all global sunk then
        match coherent with [ c ] -> [ c ] | _ -> coherent @ sunk
      else survivors
