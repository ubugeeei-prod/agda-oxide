module Faces = Unify_faces
module Flexible = Unify_flexible
module Injectivity = Unify_injectivity
module Interval = Unify_interval
module Metavariables = Unify_metavariables
module PathLines = Unify_path_lines
module Paths = Unify_paths
module ProjectedSystems = Unify_projected_systems
module Sorts = Unify_sorts
module Spines = Unify_spines
module Trials = Unify_trials
module Variance = Unify_variance

(* Prune repeated variables before eta adds an erased argument. *)
let eta_argument st (mode @ local) level (binder : Term.binder) other rhs =
  if not binder.irrelevant then Term.VRigid (level, [])
  else (
    (match other with
    | Term.VFlex (meta, spine)
      when st.Term.faces.path < 0 && Spines.can_solve mode ->
        Metavariables.prune st level meta spine rhs
    | _ -> ());
    Term.VDef (Term.erased, []))

let open_predecessor st = function
  | Term.VFlex (meta, spine)
    when (not (Term.meta_solved st meta))
         && List.for_all
              (function
                | Term.EApp { operand_raw = Term.VRigid (_, []); _ } ->
                    Term.tick st;
                    true
                | _ -> false)
              spine ->
      meta
  | _ -> -1

let remember_predecessor st meta =
  if meta >= 0 && Term.meta_solved st meta then
    st.metas.(meta).syntax <- Term.Literal_predecessor

let[@inline] relevant_argument (binder : Term.binder) =
  binder.visibility = Term.Explicit && not (binder.irrelevant || binder.erased)

let[@inline] ordinary_evaluation st =
  st.Term.operand_capture = None && not (Eval.rewriting_active st)

(* Ask for permission to solve last. The request marks an inspection as
   dependent on its mode. *)
let[@inline] can_assign_path st (mode @ local) id =
  st.Term.faces.path >= 0
  && Spines.path_application st id
  && Spines.can_solve mode

let is_flexible st value =
  match Eval.force st value with Term.VFlex _ -> true | _ -> false

let is_composition st id =
  match (Term.global st id).Term.definition with
  | Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)) -> true
  | _ -> false

(* An unknown path applied to the newest variable, in a family of paths
   or explicit functions. *)
let unknown_path_at_newest_point st level blocked =
  match Eval.observed_spine st blocked with
  | [
   Term.EApp { Term.operand_raw = Term.VRigid (point, []) };
   Term.EApp path;
   _;
   _;
   Term.EApp family;
   _;
  ]
    when point = level - 1 -> (
      let path = Eval.force_operand st path in
      let family = Eval.force_operand st family in
      match Eval.force st path with
      | Term.VFlex _ -> (
          match
            Eval.force st (Eval.apply st family (Term.VRigid (point, [])))
          with
          | Term.VDef
              (head, [ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ]) ->
              head = st.Term.faces.path && st.call_inference = Term.Unique
          | Term.VPi (binder, _, _) -> relevant_argument binder
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Reuse a comparison of the same two bodies during an inspection. *)
let unify_lambdas engine st (mode @ local) level a left b right =
  match mode with
  | Spines.Inspect _ when Spines.same_projected_relation st left right -> ()
  | Spines.Inspect p when st.Term.fuel <= p.after && Eval.can_reuse_opening st
    ->
      let start = st.fuel in
      if
        Array.length p.lambdas = 0
        || not (Spines.seen_lambda st p.lambdas level a left b right)
      then (
        (* Pay for an unsuccessful graph comparison with at least
           as much ordinary work before the next probe. *)
        let before = st.fuel in
        p.after <- before - (start - before);
        Spines.unify_lambdas engine st mode level a left b right;
        let cost = before - st.fuel in
        if cost >= 192 then (
          if Array.length p.lambdas = 0 then
            p.lambdas <-
              Array.make (Spines.lambda_buckets * Spines.lambda_ways) Null;
          Spines.save_lambda st p.lambdas level a left b right cost))
  | _ -> Spines.unify_lambdas engine st mode level a left b right

(* One side waits for a metavariable. Solve it by injectivity, or keep
   the equation. *)
let invert_or_postpone (engine : Spines.engine) st (mode @ local) level id spine
    blocker other left right =
  if
    not
      (Spines.can_solve mode
      && (Injectivity.invert_successor_sum engine st level id spine other
         || Injectivity.use_injectivity engine st level id spine blocker other)
      )
  then engine.postpone st mode level left right

let unify_split_composition engine st (mode @ local) level fn argument prefix
    composition base result =
  let argument = Eval.force_operand st argument in
  let base = Eval.force_operand st base in
  let transport =
    match Eval.force st base with
    | Term.VDef (id, _) -> id
    | Term.VCon _ when st.Term.faces.transport >= 0 -> st.faces.transport
    | _ -> raise Term.Mismatch
  in
  ProjectedSystems.compare_split_comp engine st mode level fn prefix argument
    composition transport result

(* When a definition applies an unknown path to the reversed
   coordinate, keep both endpoints of the opposing neutral path.
   An ordinary application would lose them when the solution
   is checked at the two faces. *)
let apply_neutral st (mode @ local) fn arguments neutral ~applied fresh =
  match Eval.force st applied with
  | Term.VBlocked (op, Term.EApp point :: _, _)
    when let point = Eval.force_operand st point in
         op = st.Term.faces.path_elim
         && Spines.can_solve mode
         &&
         match Eval.interval_view st (Eval.force st point) with
         | Eval.Interval_complement _ -> true
         | _ -> false -> (
      match Spines.applied_type st (Term.global st fn) arguments with
      | Term.VDef
          (head, [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp l ])
        when head = st.faces.path ->
          let y = Eval.force_operand st y in
          let x = Eval.force_operand st x in
          let family = Eval.force_operand st family in
          let l = Eval.force_operand st l in
          Eval.apply_global st op [ l; family; x; y; neutral; fresh ]
      | _ -> Eval.apply st neutral fresh)
  | _ -> Eval.apply st neutral fresh

(* A solved alias can hide a smaller pattern. Expose one solution before
   forcing a deferred proof, preserving the order of a read-only comparison. *)
let pending_pattern engine st (mode @ local) level left right =
  match (left, right) with
  | (Term.VCall (id, args, Term.VPending p) as call), (Term.VFlex _ as hole)
  | (Term.VFlex _ as hole), (Term.VCall (id, args, Term.VPending p) as call)
    when st.Term.call_inference = Term.Unique
         && st.faces.path < 0
         && st.scope.flexible_scrutinee = Null
         && st.retain_calls && id >= 0
         && id < st.scope.completed_globals
         && p.callee = id && p.arguments == args
         && List.compare_length_with args 5 >= 0
         && List.compare_length_with args 32 <= 0
         && (not (st.scope.reading_line || st.scope.reading_endpoint))
         && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && not (Term.global st id).sealed -> (
      Term.tick st;
      match Eval.expose_solution st hole with
      | Term.VFlex (meta, spine) ->
          Spines.can_solve mode
          && Metavariables.assign_pending st level meta spine id args
      | Term.VCall (other, _, _) as image when id = other -> (
          let a, b = if call == left then (call, image) else (image, call) in
          Unify_calls.same_call st a b
          || Unify_calls.inspected_call engine st mode level a b
          ||
          match mode with
          | Spines.Read ->
              Spines.congruent engine st (Spines.inspect st) level a b
              [@nontail]
          | _ -> Spines.congruent engine st mode level a b)
      | _ -> false)
  | _ -> false

let rec unify (engine : Spines.engine) st (mode @ local) level left right =
  (* A failed trial restores its assignments. Reuse the exposed solutions
     for ordinary forcing only. Postpone the original equation. *)
  let #(equal, x, y) =
    if
      Unify_calls.same_call st left right
      || pending_pattern engine st mode level left right
      || Unify_pair_solutions.name_fields st
           (fun () -> Spines.can_solve mode)
           level left right
      || Unify_calls.inspected_call engine st mode level left right
      || Spines.congruent engine st mode level left right
    then #(true, left, right)
    else if st.call_inference <> Term.Unique && mode = Spines.Solve then
      Unify_calls.compare Injectivity.compare_calls engine st level
        (Eval.resolve_call st left)
        (Eval.resolve_call st right)
    else #(false, left, right)
  in
  if not equal then (
    Term.tick st;
    Term.enter st;
    (match (Paths.force_record st x, Paths.force_record st y) with
    (* Direct comparison can use current solutions. The keys for completed
       lambda reads still require solution-independent captures. *)
    | Term.VLam (a, l), Term.VLam (b, r)
      when a == b
           && (Unify_bodies.copied_closure st l r
              || (Unify_bodies.candidate st l r && Spines.same_captures st l r)
              ) ->
        ()
    | Term.VLam (a, l), Term.VLam (b, r) ->
        unify_lambdas engine st mode level a l b r
    | Term.VLam _, Term.VDef (id, spine)
      when ProjectedSystems.partial_element st id spine ->
        ProjectedSystems.unify_on_faces engine st mode level id spine left
    | Term.VDef (id, spine), Term.VLam _
      when ProjectedSystems.partial_element st id spine ->
        ProjectedSystems.unify_on_faces engine st mode level id spine right
    (* Solve the whole line while the point is still newest. Path
       assignment checks both faces and rolls back a blocked candidate. *)
    | Term.VBlocked (id, blocked, _), (Term.VLam (binder, _) as rhs)
    | (Term.VLam (binder, _) as rhs), Term.VBlocked (id, blocked, _)
      when relevant_argument binder && can_assign_path st mode id
           && ordinary_evaluation st
           && unknown_path_at_newest_point st level blocked
           && PathLines.assign_path ~unify:engine.unify st level blocked rhs ->
        ()
    | (Term.VLam (binder, closure) as rhs), other ->
        let fresh = eta_argument st mode level binder other rhs in
        unify engine st mode (level + 1)
          (Eval.instantiate st closure fresh)
          (Eval.apply st other fresh)
    | other, (Term.VLam (binder, closure) as rhs) ->
        let fresh = eta_argument st mode level binder other rhs in
        unify engine st mode (level + 1)
          (Eval.apply st other fresh)
          (Eval.instantiate st closure fresh)
    | Term.VPi (a, domain, left), Term.VPi (b, domain', right) ->
        unify_functions engine st mode level a domain left b domain' right
    | Term.VSort left, Term.VSort right ->
        Sorts.unify_sort engine st mode level left right
    | (Term.VLevel _ as left), right | left, (Term.VLevel _ as right) ->
        Sorts.unify_level engine st mode level left right
    | Term.VLit left, Term.VLit right ->
        if not (Term.equal_literals left right) then raise Term.Mismatch
    | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
        Term.VCon (constructor, [ argument ]) )
      when constructor = st.nat_suc ->
        unify_predecessor engine st mode level number argument
          ~literal_left:true
    | ( Term.VCon (constructor, [ argument ]),
        Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) )
      when constructor = st.nat_suc ->
        unify_predecessor engine st mode level number argument
          ~literal_left:false
    | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
        Term.VCon (constructor, []) )
    | ( Term.VCon (constructor, []),
        Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) )
      when constructor = st.nat_zero ->
        if not (Term.natural_zero number) then raise Term.Mismatch
    | Term.VCon (s, [ x ]), Term.VCon (t, [ y ]) when s = st.nat_suc && t = s ->
        let x = Eval.force_operand st x in
        let y = Eval.force_operand st y in
        let #(x, y) = Injectivity.cancel_offsets st x y in
        unify engine st mode level x y
    | Term.VCon (left, left_fields), Term.VCon (right, right_fields) ->
        if left <> right then raise Term.Mismatch;
        engine.unify_values st mode level left_fields right_fields
    | Term.VRigid (left, left_spine), Term.VRigid (right, right_spine) ->
        if left <> right then raise Term.Mismatch;
        engine.unify_spine st mode level left_spine right_spine
    | Term.VFlex (left_meta, left_spine), Term.VFlex (right_meta, right_spine)
      ->
        unify_flexible engine st mode level
          #{ Flexible.meta = left_meta; spine = left_spine; value = left }
          #{ Flexible.meta = right_meta; spine = right_spine; value = right }
    (* A frozen generalized variable is rigid. Compare fields without
       solving the parameter or assigning through a projection. *)
    | (Term.VFlex (meta, _) as parameter), Term.VCon (constructor, fields)
      when Spines.can_solve mode && st.metas.(meta).Term.frozen
           && st.metas.(meta).Term.kept
           && Term.eta_record st
                (Term.constructor_info st constructor).Term.datatype ->
        Spines.unify_eta engine st mode level constructor fields parameter false
    | Term.VCon (constructor, fields), (Term.VFlex (meta, _) as parameter)
      when Spines.can_solve mode && st.metas.(meta).Term.frozen
           && st.metas.(meta).Term.kept
           && Term.eta_record st
                (Term.constructor_info st constructor).Term.datatype ->
        Spines.unify_eta engine st mode level constructor fields parameter true
    | Term.VFlex (meta, spine), other ->
        if not (Spines.can_solve mode) then raise Term.Mismatch;
        if not (Unify_calls.assign_record st level meta spine y other) then
          Metavariables.solve engine st level meta spine other left right
    | other, Term.VFlex (meta, spine) ->
        if not (Spines.can_solve mode) then raise Term.Mismatch;
        if not (Unify_calls.assign_record st level meta spine x other) then
          Metavariables.solve engine st level meta spine other left right
    | left, right
      when Interval.interval_expression st left
           || Interval.interval_expression st right ->
        Interval.unify_interval engine st mode level left right
    (* Try the whole line before record eta. Literal points, like
       constructors, must satisfy both faces of the proposed solution. *)
    | Term.VBlocked (id, blocked, _), ((Term.VCon _ | Term.VLit _) as rhs)
      when can_assign_path st mode id
           && PathLines.assign_point ~unify:engine.unify st level blocked y rhs
      ->
        ()
    | ((Term.VCon _ | Term.VLit _) as rhs), Term.VBlocked (id, blocked, _)
      when can_assign_path st mode id
           && PathLines.assign_point ~unify:engine.unify st level blocked x rhs
      ->
        ()
    | Term.VCon (constructor, fields), other
      when Term.eta_record st
             (Term.constructor_info st constructor).Term.datatype ->
        Spines.unify_eta engine st mode level constructor fields other true
    | other, Term.VCon (constructor, fields)
      when Term.eta_record st
             (Term.constructor_info st constructor).Term.datatype ->
        Spines.unify_eta engine st mode level constructor fields other false
    | Term.VBlocked (a, xs, x), Term.VBlocked (b, ys, y)
      when x = y && Term.is_undefined x && st.faces.path >= 0
           && st.faces.path_elim >= 0
           && Spines.path_application st st.faces.path_elim
           && (a = st.faces.path_elim
               && Faces.sealed_path_eta engine mode st level xs b ys x
              || b = st.faces.path_elim
                 && Faces.sealed_path_eta engine mode st level ys a xs y) ->
        ()
    (* A path can be the constant line at a call stuck on a variable,
       or the image of a path whose recursive clauses are still pending. *)
    | Term.VBlocked (id, blocked, _), (Term.VBlocked (_, _, blocker) as rhs)
      when can_assign_path st mode id
           && PathLines.assign_blocked_path ~unify:engine.unify st level blocked
                blocker right rhs ->
        ()
    | (Term.VBlocked (_, _, blocker) as rhs), Term.VBlocked (id, blocked, _)
      when can_assign_path st mode id
           && PathLines.assign_blocked_path ~unify:engine.unify st level blocked
                blocker left rhs ->
        ()
    (* Agda's [bothAbsurd]. Function comparison already compares the
       domains and applies the two helpers to a fresh variable. Only
       calls stuck on checked absurd clauses can ignore their spines. *)
    | Term.VBlocked (a, _, x), Term.VBlocked (b, _, y)
      when x = Term.rigid && y = Term.rigid && Spines.checked_absurd st a
           && Spines.checked_absurd st b ->
        ()
    | ( Term.VBlocked (left_id, left_spine, left_blocker),
        Term.VBlocked (right_id, right_spine, right_blocker) )
      when left_id = right_id ->
        unify_stuck_calls engine st mode level left_id left_spine left_blocker
          right_spine right_blocker left right
    | ( Term.VBlocked (id, blocked, _),
        ((Term.VDef _ | Term.VRigid _ | Term.VPi _) as rhs) )
    | ( ((Term.VDef _ | Term.VRigid _ | Term.VPi _) as rhs),
        Term.VBlocked (id, blocked, _) )
      when Spines.path_application st id
           && Spines.can_solve mode
           && PathLines.assign_path ~unify:engine.unify st level blocked rhs ->
        ()
    | Term.VBlocked (id, spine, m), Term.VDef (fn, args)
    | Term.VDef (fn, args), Term.VBlocked (id, spine, m)
      when m >= 0 && Term.meta_frozen st m && id >= 0 && fn >= 0
           && Paths.awaits_argument st id
           && Paths.awaits_argument st fn
           && ordinary_evaluation st && Spines.can_solve mode
           && Injectivity.frozen_eta engine st level left right id spine fn args
      ->
        ()
    | Term.VBlocked (id, spine, blocker), other
      when Variance.settled st blocker <> Term.rigid ->
        invert_or_postpone engine st mode level id spine blocker other left
          right
    | other, Term.VBlocked (id, spine, blocker)
      when Variance.settled st blocker <> Term.rigid ->
        invert_or_postpone engine st mode level id spine blocker other left
          right
    | ( Term.VBlocked (fn, Term.EApp arg :: prefix, blocker),
        Term.VDef (comp, (Term.EApp base :: _ as result)) )
    | ( Term.VDef (comp, (Term.EApp base :: _ as result)),
        Term.VBlocked (fn, Term.EApp arg :: prefix, blocker) )
      when blocker = Term.rigid && st.faces.path >= 0 && is_composition st comp
           && ordinary_evaluation st ->
        unify_split_composition engine st mode level fn arg prefix comp base
          result
    | Term.VDef (id, spine), ((Term.VRigid _ | Term.VDef _) as other)
      when st.faces.path >= 0
           && ProjectedSystems.glue_eta engine st mode level id spine other ->
        ()
    | ((Term.VRigid _ | Term.VDef _) as other), Term.VDef (id, spine)
      when st.faces.path >= 0
           && ProjectedSystems.glue_eta engine st mode level id spine other ->
        ()
    | Term.VDef (i, []), Term.VDef (s, (_ :: _ as args))
    | Term.VDef (s, (_ :: _ as args)), Term.VDef (i, [])
      when i >= 0 && i = st.size_inf && Spines.infinite_size st s args ->
        ()
    | Term.VDef (left, left_spine), Term.VDef (right, right_spine) ->
        unify_definitions engine st mode level left left_spine right right_spine
    | Term.VDef (id, spine), (Term.VCon _ as constructor)
    | (Term.VCon _ as constructor), Term.VDef (id, spine)
      when id >= 0 && Paths.awaits_argument st id ->
        Paths.unify_constructor_function engine st mode level id spine
          constructor
    | Term.VDef (id, _), (Term.VRigid _ | Term.VBlocked _)
    | (Term.VRigid _ | Term.VBlocked _), Term.VDef (id, _)
      when Paths.awaits_argument st id ->
        unify_neutral_function engine st mode level left right
    | Term.VDef (id, spine), _ when ProjectedSystems.partial_element st id spine
      ->
        ProjectedSystems.unify_on_faces engine st mode level id spine right
    | _, Term.VDef (id, spine) when ProjectedSystems.partial_element st id spine
      ->
        ProjectedSystems.unify_on_faces engine st mode level id spine left
    | Term.VDef (id, spine), other when Spines.path_application st id ->
        unify engine st mode level (Paths.path_unfold st spine) other
    | other, Term.VDef (id, spine) when Spines.path_application st id ->
        unify engine st mode level other (Paths.path_unfold st spine)
    | _ -> raise Term.Mismatch);
    st.depth <- st.depth - 1)

and unify_functions engine st (mode @ local) level (left_binder : Term.binder)
    left_domain (left : Term.closure) (right_binder : Term.binder) right_domain
    (right : Term.closure) =
  if
    left_binder.visibility <> right_binder.visibility
    || left_binder.irrelevant <> right_binder.irrelevant
    || left_binder.erased <> right_binder.erased
    || left_binder.flat <> right_binder.flat
  then raise Term.Mismatch;
  unify engine st mode level left_domain right_domain;
  let fresh = Term.VRigid (level, []) in
  let pending = st.postponed in
  unify engine st mode (level + 1)
    (Eval.instantiate st left fresh)
    (Eval.instantiate st right fresh);
  if
    st.postponed != pending && left.body == right.body
    && relevant_argument left_binder
    && st.faces.path >= 0 && ordinary_evaluation st && Spines.can_solve mode
  then
    Paths.recover_function_line ~unify:engine.unify st level pending left.env
      right.env

(* Compare a successor with the predecessor of a literal. *)
and unify_predecessor engine st (mode @ local) level number argument
    ~literal_left =
  let argument = Eval.force_operand st argument in
  let meta = open_predecessor st argument in
  let predecessor = Injectivity.literal_predecessor st number argument in
  if literal_left then unify engine st mode level predecessor argument
  else unify engine st mode level argument predecessor;
  remember_predecessor st meta

and unify_flexible engine st (mode @ local) level left right =
  if left.#meta = right.#meta then (
    if Term.meta_frozen st left.#meta then
      engine.unify_spine st mode level left.#spine right.#spine
    else if not (engine.same_spine st level left.#spine right.#spine) then
      engine.postpone st mode level left.#value right.#value)
  else if not (Spines.can_solve mode) then raise Term.Mismatch
  else if not (Flexible.assign_either st level left right) then (
    Flexible.prune_stuck_argument engine st level left right;
    Flexible.prune_stuck_argument engine st level right left;
    (* Retry after dropping arguments so that [?P Γ x = ?B Γ]
       can solve the family before a later use fixes [?B Γ] to
       [?P Γ y]. Each restriction shortens an ordinary spine. *)
    let before = st.solved in
    Flexible.narrow_to_shared st left right;
    if st.solved <> before then
      unify engine st Spines.Solve level left.#value right.#value
    else engine.postpone st Spines.Solve level left.#value right.#value)

(* Two calls of the same function, each stuck on its own blocker. *)
and unify_stuck_calls engine st (mode @ local) level id left_spine left_blocker
    right_spine right_blocker left right =
  (* Missing clauses are neutral, even in a nested argument such
     as [fresh ?x (fromList rs)] while defining [fromList]. *)
  let left_fixed = Variance.fixed_for_spine st left_blocker
  and right_fixed = Variance.fixed_for_spine st right_blocker in
  if (left_fixed && right_fixed) || Variance.empty_eliminator st id then (
    let compared_as_images =
      left_blocker = Term.rigid && right_blocker = Term.rigid
      && (st.faces.hcomp >= 0
          && ProjectedSystems.same_split_images engine st mode level id
               left_spine right_spine
         || Unify_calls.blocked_call engine st mode level id left right)
    in
    if not compared_as_images then
      engine.unify_stuck_spines st mode level id left_spine right_spine)
  else
    (* One side waits for a metavariable, the other is stuck for
       good. Upstream [useInjectivity] compares the arguments when no
       clause can return the same head, and otherwise inverts. *)
    let inverted =
      Spines.can_solve mode
      &&
      if right_fixed then
        Injectivity.use_injectivity engine st level id left_spine left_blocker
          right
      else
        left_fixed
        && Injectivity.use_injectivity engine st level id right_spine
             right_blocker left
    in
    if
      (not inverted)
      && (left_fixed <> right_fixed
          && Spines.blocked_read st left_spine right_spine
         || not (engine.same_spine st level left_spine right_spine))
    then engine.postpone st mode level left right

and unify_definitions engine st (mode @ local) level left left_spine right
    right_spine =
  if left <> right then
    if Spines.path_application st left || Spines.path_application st right then
      Paths.unify_path ~unify:engine.unify st mode level left left_spine right
        right_spine
    else
      Injectivity.unify_partial_functions engine st mode level left left_spine
        right right_spine
  else if ProjectedSystems.partial_element st left left_spine then
    ProjectedSystems.unify_on_faces engine st mode level left left_spine
      (Term.VDef (right, right_spine))
  else if left = Term.erased then
    Metavariables.reuse_erased_evidence st mode level left_spine right_spine
  else if Paths.awaits_argument st left then (
    if not (engine.compare_partial_spine st mode level left_spine right_spine)
    then
      (* Apply both sides before comparing partial functions by eta. *)
      let fresh = Term.VRigid (level, []) in
      unify engine st mode (level + 1)
        (Eval.apply st (Term.VDef (left, left_spine)) fresh)
        (Eval.apply st (Term.VDef (right, right_spine)) fresh))
  else unify_arguments engine st mode level left left_spine right_spine

(* Two saturated applications of the same definition. *)
and unify_arguments engine st (mode @ local) level id left_spine right_spine =
  match (Term.global st id).Term.definition with
  | Term.Datatype _ when Spines.projected_family st mode left_spine right_spine
    ->
      ()
  | Term.Primitive (Term.Kan (Term.Transport, _))
    when st.faces.path >= 0 && ordinary_evaluation st ->
      Unify_transport.compare engine st mode level 0 left_spine right_spine
  | Term.Primitive Term.Path_apply -> (
      (* Eta can represent [p @ i @ j] as [(p @ i) j]. Expose the
         shorter spine's outer path application to align the two. *)
      match List.compare_lengths left_spine right_spine with
      | 0 -> engine.unify_spine st mode level left_spine right_spine
      | n when n < 0 ->
          unify engine st mode level
            (Paths.path_unfold st left_spine)
            (Term.VDef (id, right_spine))
      | _ ->
          unify engine st mode level
            (Term.VDef (id, left_spine))
            (Paths.path_unfold st right_spine))
  | Term.Primitive (Term.Kan (Term.Homogeneous_composition, names))
    when ordinary_evaluation st ->
      ProjectedSystems.unify_composition engine st mode level
        names.Term.endpoints left_spine right_spine
  | Term.Primitive (Term.Kan ((Term.Glue _ | Term.Unglue _), _))
    when (match mode with Spines.Solve -> true | _ -> false)
         && Trials.trial ~commit:true st (fun () ->
                engine.unify_spine st Spines.Solve level left_spine right_spine)
            = Trials.Fits ->
      ()
  | Term.Primitive (Term.Kan (Term.Glue _, names)) ->
      unify_glue_elements engine st mode level names.endpoints left_spine
        right_spine
  | Term.Primitive (Term.Kan (Term.Unglue _, names)) -> (
      match (left_spine, right_spine) with
      | ( Term.EApp x :: ([ _; _; _; _; _; _ ] as prefix),
          Term.EApp y :: ([ _; _; _; _; _; _ ] as prefix') ) ->
          let x = Eval.force_operand st x in
          let y = Eval.force_operand st y in
          ProjectedSystems.unify_glue engine st mode level names.endpoints
            prefix prefix';
          unify engine st mode level x y
      | _ -> engine.unify_spine st mode level left_spine right_spine)
  | Term.Primitive (Term.Kan (Term.Glue_type _, names)) ->
      ProjectedSystems.unify_glue engine st mode level names.endpoints
        left_spine right_spine
  | _ -> engine.unify_spine st mode level left_spine right_spine

(* The first six arguments are exactly the Glue type. Only
   the section lives on its face. Check the image everywhere. *)
and unify_glue_elements engine st (mode @ local) level endpoints left_spine
    right_spine =
  match (left_spine, right_spine) with
  | ( Term.EApp image
      :: Term.EApp side
      :: (Term.EApp _ :: Term.EApp _ :: Term.EApp face :: [ _; _; _ ] as prefix),
      Term.EApp image' :: Term.EApp side' :: ([ _; _; _; _; _; _ ] as prefix') )
    ->
      let image = Eval.force_operand st image in
      let side = Eval.force_operand st side in
      let face = Eval.force_operand st face in
      let image' = Eval.force_operand st image' in
      let side' = Eval.force_operand st side' in
      ProjectedSystems.unify_glue engine st mode level endpoints prefix prefix';
      let whole =
        Spines.can_solve mode && (is_flexible st side || is_flexible st side')
      in
      (match if whole then None else ProjectedSystems.face_maps st face with
      | None -> unify engine st mode level side side'
      | Some maps ->
          Faces.compare_faces st endpoints level maps side side' (fun _ l r ->
              unify engine st mode level l r));
      unify engine st mode level image image'
  | _ -> engine.unify_spine st mode level left_spine right_spine

(* A checked function stays a [VDef] only while it lacks arguments,
   so both sides are functions: compare them by eta. *)
and unify_neutral_function engine st (mode @ local) level left right =
  let fresh = Term.VRigid (level, []) in
  match (left, right) with
  | Term.VDef (fn, arguments), Term.VRigid _ ->
      let applied = Eval.apply st left fresh in
      unify engine st mode (level + 1) applied
        (apply_neutral st mode fn arguments right ~applied fresh)
  | Term.VRigid _, Term.VDef (fn, arguments) ->
      let applied = Eval.apply st right fresh in
      unify engine st mode (level + 1)
        (apply_neutral st mode fn arguments left ~applied fresh)
        applied
  | _ ->
      unify engine st mode (level + 1) (Eval.apply st left fresh)
        (Eval.apply st right fresh)
