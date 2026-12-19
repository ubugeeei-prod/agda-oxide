module Levels = Instances_levels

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

let commit_arguments e ctx token ~bound candidate goal =
  let records = ref [] and fresh = argument_meta e ctx token in
  let fresh = Levels.track ~bound records fresh in
  let tactics = ref [] in
  let term, result, instances = instantiate ~tactics e ctx ~fresh candidate in
  let before = e.Session.core.postponed in
  Session.unify e ctx token result goal;
  Levels.complete_records e ctx before !records (Session.unify e ctx token);
  (* Only the chosen instance owns tactic effects. Its result can fix
     arguments captured by the omitted binder's tactic. *)
  List.iter
    (fun ((binder : Term.binder), env, action, hole, domain) ->
      Metas.refuse_tactic_binder e token binder;
      if Option.is_some e.core.solution_trail then
        Session.unsupported e token "an instance tactic in a speculative search";
      Term.enter e.core;
      Session.erased_position e binder.erased (fun () ->
          e.hooks.run_tactic e ctx token
            (Eval.eval e.core env action)
            hole domain);
      e.core.depth <- e.core.depth - 1)
    (List.rev !tactics);
  (term, instances)

let exists_meta, mentions_fresh = Instances_witness.(exists_meta, mentions_fresh)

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
          match Metas.constructor_target e obligation with
          | Term.VFlex (meta, _) -> Some (meta, obligation)
          | _ -> None
        else None)
      e.constructor_obligations

let blockers e =
  { equations = equation_blockers e; constructors = constructor_blockers e }

let reject_wrong_constructor_heads = Instances_constructors.reject_incompatible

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

(* A trial that forces [M xs i] to have a datatype head at a fresh
   index [i] also fixes that head at any [M xs a] with the same outer
   variables. Compare older equations in the original context as well
   as under one binder. A local head can still reduce after substitution,
   so keep its comparison restricted to variable indices. *)
let reject_incompatible_family e level before meta args ~datatype =
  let st = e.Session.core in
  let local_head = Option.is_none datatype in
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
    | Term.VDef (id, _) when id >= 0 && (not local_head) && datatype <> Some id
      -> (
        match (Term.global st id).definition with
        | Term.Datatype { defined = true; _ } | Term.Axiom -> true
        | _ -> false)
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
        match arg with
        | Term.EApp _ when not local_head -> raise Term.Mismatch
        | _ -> (
            match variable arg with
            | Some a when a >= 0 && a < level -> raise Term.Mismatch
            | _ -> ()))
    | _ -> ()
  in
  match args with
  | index :: xs when variable index = Some level ->
      List.iter
        (fun (q : Term.postponed) ->
          Term.tick st;
          if
            (q.level = level || ((not local_head) && q.level = level + 1))
            && not q.guarded
          then (
            check xs q.left q.right;
            check xs q.right q.left))
        before
  | _ -> ()

(* A candidate parameter introduced outside a family cannot depend on
   the family's index. Check a relevant final datatype argument or
   [B x] for an abstract family [B : A → Set u] with A itself abstract.
   The fresh x can sit under other binders, e.g. a path interval.
   A record index admitting eta or a reducible family may still agree. *)
let reject_escaping_index e ctx first before =
  let st = e.Session.core in
  let level = ctx.Context.level in
  let outer x =
    match index_variable st x with Some v -> v < level | None -> false
  in
  let universe v =
    match Eval.force st v with
    | Term.VSort (Term.VUniverse _) -> true
    | _ -> false
  in
  let abstract v =
    match Eval.force st v with
    | Term.VRigid (id, []) when id >= 0 && id < level ->
        universe (Context.slot_type ctx id)
    | _ -> false
  in
  let depends_on_index depth family arg =
    match index_variable st arg with
    | Some v when v >= level && v < depth -> (
        match Eval.force st (Context.slot_type ctx family) with
        | Term.VPi (binder, domain, body) ->
            (not (binder.erased || binder.irrelevant))
            && abstract domain
            && universe (Eval.instantiate st body (Term.VRigid (v, [])))
        | _ -> false)
    | _ -> false
  in
  let check depth left right =
    match (Eval.force st left, Eval.force st right) with
    | Term.VFlex (meta, args), Term.VRigid (family, [ arg ])
      when meta >= first && family >= 0 && family < level
           && st.operand_capture = None && List.for_all outer args
           && depends_on_index depth family arg ->
        raise Term.Mismatch
    | Term.VFlex (meta, args), Term.VDef (id, _)
      when meta < first
           && depth = level + 1
           && before <> [] && st.operand_capture = None -> (
        match Session.datatype_of e id with
        | Some { defined = true; _ } ->
            reject_incompatible_family e level before meta args
              ~datatype:(Some id)
        | _ -> ())
    | Term.VFlex (meta, args), Term.VRigid (v, _)
      when meta < first && v >= 0 && v < level
           && depth = level + 1
           && before <> [] && st.operand_capture = None ->
        reject_incompatible_family e level before meta args ~datatype:None
    | Term.VFlex (meta, args), (Term.VDef _ as data)
      when meta >= first && st.operand_capture = None && List.for_all outer args
           && Options.cubical e.options <> `None
           && Instances_constructors.rigid_index e ~level ~depth data ->
        raise Term.Mismatch
    | Term.VFlex (meta, args), Term.VDef (id, Term.EApp last :: rest)
      when meta >= first && List.for_all outer args -> (
        match Eval.force st (Eval.force_operand st last) with
        | Term.VRigid (v, []) when v >= level -> (
            match Session.datatype_of e id with
            | Some { defined = true; _ }
              when Instances_constructors.relevant st (List.length rest)
                     (Term.global st id).type_ ->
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

let infer_carrier_level = Levels.infer_carrier_level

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

let track_carrier_joins (e : Session.state) ~backtracking candidates =
  let general c =
    Term.tick e.core;
    overlappable c
  in
  if
    backtracking
    || List.compare_length_with candidates 1 <= 0
    || Options.cubical e.options = `None
    || not (List.exists general candidates)
  then None
  else Some (ref true)

(* Compare a candidate with the goal, undoing every change. A candidate that
   fits also returns the solution it would give, unless that still mentions a
   metavariable the comparison made. *)
let check ?rankable ?(retry = false) ?(lookup = true) ?(bound = false)
    ?(specialize = false) ?(arguments = fun _ -> ()) ?blocked e ctx candidate
    goal =
  let blocked = match blocked with Some b -> b | None -> pending_blockers e in
  let first = Term.meta_count e.Session.core in
  let solution = ref None in
  let attempt () =
    Unify.trial ~commit:false e.core (fun () ->
        let levels = ref [] and records = ref [] in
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
        let fresh = Levels.track ~bound records fresh in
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
          reject_escaping_index e ctx first before;
        Levels.complete_records e ctx before !records
          (Unify.equate e.core ctx.level);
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
        (* A carrier level can already be reflexive after matching the
           family itself, without waking any older equations. *)
        (match e.core.postponed with
        | q :: tail
          when tail == before && (not q.guarded) && Option.is_some rankable -> (
            match (Eval.force e.core q.left, Eval.force e.core q.right) with
            | Term.VRigid (i, []), Term.VRigid (j, [])
              when i = j && overlapping candidate ->
                discard_settled e.core before
            | Term.VLevel _, Term.VLevel _ when q.level = ctx.level ->
                discard_settled e.core before
            | _ -> ())
        | _ -> ());
        (match rankable with
        | Some ok when !ok && e.core.postponed != before ->
            ok := Levels.carrier_join e ~first ctx.level before result goal
        | _ -> ());
        solution := Instances_witness.capture e ctx ~specialize ~first term goal)
  in
  let trial =
    try attempt ()
    with Need_blockers ->
      blocked := Some (blockers e);
      attempt ()
  in
  (trial, !solution)

(* A comparison can fix the index before another class argument blocks.
   Require every surviving trial to expose the same nullary constructor.
   Only its identifier survives rollback, never the evidence itself. *)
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
    | Unify.Waits | Unify.Fits -> (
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
  | first :: rest when List.for_all incoherent candidates ->
      (* Agda enumerates global names by their module-local identifiers.
         Preserve local evidence and the existing order on ties. *)
      let earlier (a : Candidates.instance_candidate)
          (b : Candidates.instance_candidate) =
        Term.tick e.Session.core;
        match
          ( a.candidate_global,
            b.candidate_global,
            a.candidate_overlap,
            b.candidate_overlap )
        with
        | ( Some _,
            Some _,
            Some (Session.Incoherent i),
            Some (Session.Incoherent j) )
          when j < i ->
            b
        | _ -> a
      in
      [ List.fold_left earlier first rest ]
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
