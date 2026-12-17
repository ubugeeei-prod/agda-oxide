module Faces = Unify_faces
module Injectivity = Unify_injectivity
module Interval = Unify_interval
module Metavariables = Unify_metavariables
module Paths = Unify_paths
module ProjectedSystems = Unify_projected_systems
module Sorts = Unify_sorts
module Spines = Unify_spines
module Trials = Unify_trials
module Variance = Unify_variance

(* Path eta inserts an ordinary application on one side of the
   comparison. A sealed path stays blocked in both representations.
   Check the declared family and both endpoints without opening it. *)
let sealed_path_eta (engine : Spines.engine) st level line fn spine blocker =
  match (line, spine) with
  | ( Term.EApp i :: Term.EApp path :: ([ _; _; _; _ ] as faces),
      Term.EApp j :: prefix )
    when blocker = Term.undefined fn
         && Metavariables.sealed_blocker st fn blocker -> (
      match
        ( Paths.force_path_operand st i,
          Paths.force_path_operand st j,
          Paths.force_path_operand st path )
      with
      | ( Term.VRigid (x, []),
          Term.VRigid (y, []),
          Term.VBlocked (head, args, reason) )
        when x = level - 1
             && y = x && head = fn && reason = blocker
             && engine.same_spine st level args prefix -> (
          match Spines.applied_type st (Term.global st fn) prefix with
          | Term.VDef (p, actual) when p = st.faces.path ->
              engine.same_spine st level actual faces
          | _ -> false
          | exception Term.Mismatch -> false)
      | _ -> false)
  | _ -> false

let rec unify (engine : Spines.engine) st (mode @ local) level left right =
  (* A failed trial restores its assignments. Reuse the exposed solutions
     for ordinary forcing only. Postpone the original equation. *)
  let #(equal, x, y) =
    if
      Unify_calls.same_call st left right
      || Spines.congruent engine st mode level left right
    then #(true, left, right)
    else if st.call_inference <> Term.Unique && mode = Spines.Solve then
      Injectivity.compare_calls engine st level left right
    else #(false, left, right)
  in
  if not equal then (
    Term.tick st;
    Term.enter st;
    (match (Paths.force_record st x, Paths.force_record st y) with
    (* Structural equality of the raw captures survives a solution change.
       Keep evaluated openings and completed reads tied to their solutions. *)
    | Term.VLam (a, l), Term.VLam (b, r)
      when a == b && l.Term.body == r.Term.body
           && st.fuel <= st.scope.capture_after
           && st.scope.opening_at >= 0 && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           && Spines.same_captures st l r ->
        ()
    | Term.VLam (a, l), Term.VLam (b, r) -> (
        match mode with
        | Spines.Inspect _ when Spines.same_projected_relation st l r -> ()
        | Spines.Inspect p when st.fuel <= p.after && Eval.can_reuse_opening st
          ->
            let start = st.fuel in
            if
              Array.length p.lambdas = 0
              || not (Spines.seen_lambda st p.lambdas level a l b r)
            then (
              (* Pay for an unsuccessful graph comparison with at least
                 as much ordinary work before the next probe. *)
              let before = st.fuel in
              p.after <- before - (start - before);
              Spines.unify_lambdas engine st mode level a l b r;
              let cost = before - st.fuel in
              if cost >= 192 then (
                if Array.length p.lambdas = 0 then
                  p.lambdas <-
                    Array.make (Spines.lambda_buckets * Spines.lambda_ways) Null;
                Spines.save_lambda st p.lambdas level a l b r cost))
        | _ -> Spines.unify_lambdas engine st mode level a l b r)
    | Term.VLam _, Term.VDef (id, spine)
      when ProjectedSystems.partial_element st id spine ->
        ProjectedSystems.unify_on_faces engine st mode level id spine left
    | Term.VDef (id, spine), Term.VLam _
      when ProjectedSystems.partial_element st id spine ->
        ProjectedSystems.unify_on_faces engine st mode level id spine right
    (* Extending the context for function eta would put a fresh argument
       after the interval. A path-valued line likewise loses the original
       six arguments of path application when eta adds a coordinate.
       Solve the whole line while the point is still newest.
       Assignment checks both faces and rolls back a blocked candidate. *)
    | Term.VBlocked (id, blocked, _), (Term.VLam (binder, _) as rhs)
    | (Term.VLam (binder, _) as rhs), Term.VBlocked (id, blocked, _)
      when binder.Term.visibility = Term.Explicit
           && (not (binder.irrelevant || binder.erased))
           && st.faces.path >= 0
           && Spines.path_application st id
           && Spines.can_solve mode && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           && (match Eval.observed_spine st blocked with
              | [
               Term.EApp { Term.operand_raw = Term.VRigid (i, []) };
               Term.EApp path;
               _;
               _;
               Term.EApp family;
               _;
              ]
                when i = level - 1 -> (
                  let path = Eval.force_operand st path in
                  let family = Eval.force_operand st family in
                  match Eval.force st path with
                  | Term.VFlex _ -> (
                      match
                        Eval.force st
                          (Eval.apply st family (Term.VRigid (i, [])))
                      with
                      | Term.VDef
                          ( p,
                            [
                              Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _;
                            ] )
                        when p = st.faces.path
                             && st.call_inference = Term.Unique ->
                          true
                      | Term.VPi (b, _, _) ->
                          b.Term.visibility = Term.Explicit
                          && not (b.irrelevant || b.erased)
                      | _ -> false)
                  | _ -> false)
              | _ -> false)
           && Paths.assign_path ~unify:engine.unify st level blocked rhs ->
        ()
    | Term.VLam (binder, closure), other ->
        (* Eta must supply the same erased argument as an explicit call
           to the neutral function would receive. *)
        let fresh =
          if binder.Term.irrelevant then Term.VDef (Term.erased, [])
          else Term.VRigid (level, [])
        in
        unify engine st mode (level + 1)
          (Eval.instantiate st closure fresh)
          (Eval.apply st other fresh)
    | other, Term.VLam (binder, closure) ->
        let fresh =
          if binder.Term.irrelevant then Term.VDef (Term.erased, [])
          else Term.VRigid (level, [])
        in
        unify engine st mode (level + 1)
          (Eval.apply st other fresh)
          (Eval.instantiate st closure fresh)
    | ( Term.VPi (left_binder, left_domain, left),
        Term.VPi (right_binder, right_domain, right) ) ->
        if
          left_binder.Term.visibility <> right_binder.Term.visibility
          || left_binder.irrelevant <> right_binder.irrelevant
          || left_binder.erased <> right_binder.erased
        then raise Term.Mismatch;
        unify engine st mode level left_domain right_domain;
        let fresh = Term.VRigid (level, []) in
        let pending = st.postponed in
        unify engine st mode (level + 1)
          (Eval.instantiate st left fresh)
          (Eval.instantiate st right fresh);
        if
          st.postponed != pending
          && left.Term.body == right.Term.body
          && left_binder.visibility = Term.Explicit
          && (not (left_binder.irrelevant || left_binder.erased))
          && st.faces.path >= 0 && st.operand_capture = None
          && (not (Eval.rewriting_active st))
          && Spines.can_solve mode
        then
          Paths.recover_function_line ~unify:engine.unify st level pending
            left.env right.env
    | Term.VSort left, Term.VSort right ->
        Sorts.unify_sort engine st mode level left right
    | (Term.VLevel _ as left), right | left, (Term.VLevel _ as right) ->
        Sorts.unify_level engine st mode level left right
    | Term.VLit left, Term.VLit right ->
        if not (Term.equal_literals left right) then raise Term.Mismatch
    | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
        Term.VCon (constructor, [ argument ]) )
      when constructor = st.nat_suc ->
        let argument = Eval.force_operand st argument in
        unify engine st mode level
          (Injectivity.literal_predecessor st number argument)
          argument
    | ( Term.VCon (constructor, [ argument ]),
        Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) )
      when constructor = st.nat_suc ->
        let argument = Eval.force_operand st argument in
        unify engine st mode level argument
          (Injectivity.literal_predecessor st number argument)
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
        if left_meta = right_meta then (
          if Term.meta_frozen st left_meta then
            engine.unify_spine st mode level left_spine right_spine
          else if not (engine.same_spine st level left_spine right_spine) then
            engine.postpone st mode level left right)
        else if not (Spines.can_solve mode) then raise Term.Mismatch
        else if
          (* Either side may be the one whose scope contains the other; a
             metavariable that is kept is tried last, and of two that are
             kept the older. *)
          not
            (if
               st.metas.(left_meta).Term.kept
               && ((not st.metas.(right_meta).Term.kept)
                  || right_meta > left_meta)
               (* A sealed local signature must solve its own holes before
                  checking the body. Prefer an existing outer unknown as the
                  representative, leaving its enclosing check responsible. *)
               || left_meta < st.signature_mark
                  && right_meta >= st.signature_mark
                  && not st.metas.(right_meta).Term.kept
             then
               Metavariables.assign st level right_meta right_spine
                 (Eval.force st left)
               || Metavariables.assign st level left_meta left_spine
                    (Eval.force st right)
             else
               Metavariables.assign st level left_meta left_spine
                 (Eval.force st right)
               || Metavariables.assign st level right_meta right_spine
                    (Eval.force st left))
        then (
          (* [?F Γ (f Γ z) = ?A Γ]. A clause call permanently stuck on z
             cannot lose it. Prune the offending argument before later
             instantiations replace z with matchable constructors. *)
          let restrict meta spine prefix other =
            match spine with
            | Term.EApp arg :: rest
              when (not st.metas.(meta).Term.kept)
                   && not st.metas.(meta).Term.frozen -> (
                let arg = Eval.force_operand st arg in
                match Eval.observed st (Eval.force st arg) with
                | Term.VBlocked
                    ( fn,
                      Term.EApp { Term.operand_raw = Term.VRigid (z, []) }
                      :: args,
                      blocker )
                  when blocker = Term.rigid
                       && Metavariables.clause_neutral st fn
                       && (not (Eval.rewriting_active st))
                       && z < Variance.max_polarity_arguments
                       && Rename.full_context z (Eval.observed_spine st rest)
                       && Variance.nonvariant_arguments st fn land (1 lsl z) = 0
                       && engine.same_spine st level rest args
                       && engine.same_spine st level rest prefix ->
                    Metavariables.prune_neutral_arguments st level meta spine
                      other
                | _ -> ())
            | _ -> ()
          in
          restrict left_meta left_spine right_spine right;
          restrict right_meta right_spine left_spine left;
          (* Distinct heads applied to linear variable spines can only
             agree through their shared variables. Restrict ordinary
             holes on either side, leaving generalized families intact.
             Retry after dropping arguments so that [?P Γ x = ?B Γ]
             can solve the family before a later use fixes [?B Γ] to
             [?P Γ y]. Each restriction shortens an ordinary spine. *)
          let before = st.solved in
          let writable m =
            (not st.metas.(m).Term.frozen)
            && not (Metavariables.contains st m st.preserved_meta_scopes)
          in
          let ordinary m = not st.metas.(m).Term.kept in
          (if
             (ordinary left_meta || ordinary right_meta)
             && writable left_meta && writable right_meta
             && st.operand_capture = None
             && not (Eval.rewriting_active st)
           then
             match
               ( Metavariables.argument_heads st [] 0 true left_spine,
                 Metavariables.argument_heads st [] 0 true right_spine )
             with
             | Variables (l, xs, true), Variables (r, ys, true) ->
                 if ordinary left_meta then
                   Metavariables.narrow st left_meta l xs (stack_ fun x ->
                       Metavariables.contains st x ys);
                 if ordinary right_meta then
                   Metavariables.narrow st right_meta r ys (stack_ fun y ->
                       Metavariables.contains st y xs)
                   [@nontail]
             | _ -> ());
          if st.solved <> before then
            unify engine st Spines.Solve level left right
          else engine.postpone st Spines.Solve level left right)
    (* A frozen generalized variable is rigid. Compare a record with
       it field by field, as for an ordinary variable, without solving
       the parameter or assigning through a projection. *)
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
        Metavariables.solve engine st level meta spine other left right
    | other, Term.VFlex (meta, spine) ->
        if not (Spines.can_solve mode) then raise Term.Mismatch;
        Metavariables.solve engine st level meta spine other left right
    | left, right
      when Interval.interval_expression st left
           || Interval.interval_expression st right ->
        Interval.unify_interval engine st mode level left right
    (* Try the whole line before record eta. Literal points, like
       constructors, must satisfy both faces of the proposed solution. *)
    | Term.VBlocked (id, blocked, _), ((Term.VCon _ | Term.VLit _) as rhs)
    | ((Term.VCon _ | Term.VLit _) as rhs), Term.VBlocked (id, blocked, _)
      when st.faces.path >= 0
           && Spines.path_application st id
           && Spines.can_solve mode
           && Paths.assign_path ~unify:engine.unify st level blocked rhs ->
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
               && sealed_path_eta engine st level xs b ys x
              || b = st.faces.path_elim
                 && sealed_path_eta engine st level ys a xs y) ->
        ()
    (* A path can be the constant line at a call stuck on a variable,
       or the image of a path whose recursive clauses are still pending. *)
    | Term.VBlocked (id, blocked, _), (Term.VBlocked (_, _, blocker) as rhs)
      when st.faces.path >= 0
           && Spines.path_application st id
           && Spines.can_solve mode
           && Paths.assign_blocked_path ~unify:engine.unify st level blocked
                blocker right rhs ->
        ()
    | (Term.VBlocked (_, _, blocker) as rhs), Term.VBlocked (id, blocked, _)
      when st.faces.path >= 0
           && Spines.path_application st id
           && Spines.can_solve mode
           && Paths.assign_blocked_path ~unify:engine.unify st level blocked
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
        (* A function declared ahead of its clauses is neutral until they
           arrive. Upstream does not block on missing clauses, so it
           compares two calls stuck on them by their arguments, also when
           the clauses are another function's, as [fresh ?x (fromList rs)]
           while [fromList] is being defined. *)
        let left_fixed = Variance.fixed_for_spine st left_blocker
        and right_fixed = Variance.fixed_for_spine st right_blocker in
        if (left_fixed && right_fixed) || Variance.empty_eliminator st left_id
        then (
          if
            not
              (st.faces.hcomp >= 0 && left_blocker = Term.rigid
             && right_blocker = Term.rigid
              && ProjectedSystems.same_split_images engine st mode level left_id
                   left_spine right_spine)
          then
            engine.unify_stuck_spines st mode level left_id left_spine
              right_spine)
        else if
          (* One side waits for a metavariable, the other is stuck for
             good. Upstream [useInjectivity] compares the arguments when no
             clause can return the same head, and otherwise inverts. *)
          Spines.can_solve mode
          &&
          if right_fixed then
            Injectivity.use_injectivity engine st level left_id left_spine
              left_blocker right
          else if left_fixed then
            Injectivity.use_injectivity engine st level left_id right_spine
              right_blocker left
          else false
        then ()
        else if
          left_fixed <> right_fixed
          && Spines.blocked_read st left_spine right_spine
          || not (engine.same_spine st level left_spine right_spine)
        then engine.postpone st mode level left right
    | ( Term.VBlocked (id, blocked, _),
        ((Term.VDef _ | Term.VRigid _ | Term.VPi _) as rhs) )
    | ( ((Term.VDef _ | Term.VRigid _ | Term.VPi _) as rhs),
        Term.VBlocked (id, blocked, _) )
      when Spines.path_application st id
           && Spines.can_solve mode
           && Paths.assign_path ~unify:engine.unify st level blocked rhs ->
        ()
    | Term.VBlocked (id, spine, m), Term.VDef (fn, args)
    | Term.VDef (fn, args), Term.VBlocked (id, spine, m)
      when m >= 0 && Term.meta_frozen st m && id >= 0 && fn >= 0
           && Paths.awaits_argument st id
           && Paths.awaits_argument st fn
           && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           && Spines.can_solve mode
           && Injectivity.frozen_eta engine st level left right id spine fn args
      ->
        ()
    | Term.VBlocked (id, spine, blocker), other
      when Variance.settled st blocker <> Term.rigid ->
        if
          not
            (Spines.can_solve mode
            && (Injectivity.invert_successor_sum engine st level id spine other
               || Injectivity.use_injectivity engine st level id spine blocker
                    other))
        then engine.postpone st mode level left right
    | other, Term.VBlocked (id, spine, blocker)
      when Variance.settled st blocker <> Term.rigid ->
        if
          not
            (Spines.can_solve mode
            && (Injectivity.invert_successor_sum engine st level id spine other
               || Injectivity.use_injectivity engine st level id spine blocker
                    other))
        then engine.postpone st mode level left right
    | ( Term.VBlocked (fn, Term.EApp arg :: prefix, blocker),
        Term.VDef (comp, (Term.EApp base :: _ as result)) )
    | ( Term.VDef (comp, (Term.EApp base :: _ as result)),
        Term.VBlocked (fn, Term.EApp arg :: prefix, blocker) )
      when blocker = Term.rigid && st.faces.path >= 0
           && (match (Term.global st comp).Term.definition with
              | Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)) ->
                  true
              | _ -> false)
           && st.operand_capture = None
           && not (Eval.rewriting_active st) ->
        let arg = Eval.force_operand st arg in
        let base = Eval.force_operand st base in
        let transport =
          match base with
          | Term.VDef (id, _) -> id
          | Term.VCon _ when st.faces.transport >= 0 -> st.faces.transport
          | _ -> raise Term.Mismatch
        in
        ProjectedSystems.compare_split_comp engine st mode level fn prefix arg
          comp transport result
    | Term.VDef (id, spine), ((Term.VRigid _ | Term.VDef _) as other)
      when st.faces.path >= 0
           && ProjectedSystems.glue_eta engine st mode level id spine other ->
        ()
    | ((Term.VRigid _ | Term.VDef _) as other), Term.VDef (id, spine)
      when st.faces.path >= 0
           && ProjectedSystems.glue_eta engine st mode level id spine other ->
        ()
    | Term.VDef (left, left_spine), Term.VDef (right, right_spine) ->
        if left <> right then
          if Spines.path_application st left || Spines.path_application st right
          then
            Paths.unify_path ~unify:engine.unify st mode level left left_spine
              right right_spine
          else
            Injectivity.unify_partial_functions engine st mode level left
              left_spine right right_spine
        else if ProjectedSystems.partial_element st left left_spine then
          ProjectedSystems.unify_on_faces engine st mode level left left_spine
            (Term.VDef (right, right_spine))
        else if left <> Term.erased && Paths.awaits_argument st left then
          if engine.compare_partial_spine st mode level left_spine right_spine
          then ()
          else
            (* Upstream compares terms of a function type by eta, so a
               partial application unfolds once both sides are applied; its
               arguments are not compared one by one. *)
            let fresh = Term.VRigid (level, []) in
            unify engine st mode (level + 1)
              (Eval.apply st (Term.VDef (left, left_spine)) fresh)
              (Eval.apply st (Term.VDef (right, right_spine)) fresh)
        else if left <> Term.erased then
          match (Term.global st left).Term.definition with
          | Term.Datatype _
            when Spines.projected_family st mode left_spine right_spine ->
              ()
          | Term.Primitive (Term.Kan (Term.Transport, _))
            when st.faces.path >= 0 && st.operand_capture = None
                 && not (Eval.rewriting_active st) ->
              Spines.unify_transport engine st mode level 0 left_spine
                right_spine
          | Term.Primitive Term.Path_apply -> (
              (* Eta can represent [p @ i @ j] as [(p @ i) j]. Expose the
                 shorter spine's outer path application to align the two. *)
              match List.compare_lengths left_spine right_spine with
              | 0 -> engine.unify_spine st mode level left_spine right_spine
              | n when n < 0 ->
                  unify engine st mode level
                    (Paths.path_unfold st left_spine)
                    (Term.VDef (right, right_spine))
              | _ ->
                  unify engine st mode level
                    (Term.VDef (left, left_spine))
                    (Paths.path_unfold st right_spine))
          | Term.Primitive (Term.Kan (Term.Homogeneous_composition, names))
            when st.operand_capture = None && not (Eval.rewriting_active st) ->
              ProjectedSystems.unify_composition engine st mode level
                names.Term.endpoints left_spine right_spine
          | Term.Primitive (Term.Kan ((Term.Glue _ | Term.Unglue _), _))
            when (match mode with Spines.Solve -> true | _ -> false)
                 && Trials.trial ~commit:true st (fun () ->
                        engine.unify_spine st Spines.Solve level left_spine
                          right_spine)
                    = Trials.Fits ->
              ()
          | Term.Primitive (Term.Kan (Term.Glue _, names)) -> (
              (* The first six arguments are exactly the Glue type. Only
                 the section lives on its face. Check the image everywhere. *)
              match (left_spine, right_spine) with
              | ( Term.EApp image
                  :: Term.EApp side
                  :: (Term.EApp _ :: Term.EApp _
                      :: Term.EApp face
                      :: [ _; _; _ ] as prefix),
                  Term.EApp other
                  :: Term.EApp side'
                  :: ([ _; _; _; _; _; _ ] as prefix') ) ->
                  let image = Eval.force_operand st image in
                  let side = Eval.force_operand st side in
                  let face = Eval.force_operand st face in
                  let other = Eval.force_operand st other in
                  let side' = Eval.force_operand st side' in
                  ProjectedSystems.unify_glue engine st mode level
                    names.Term.endpoints prefix prefix';
                  let flexible value =
                    match Eval.force st value with
                    | Term.VFlex _ -> true
                    | _ -> false
                  in
                  let whole =
                    Spines.can_solve mode && (flexible side || flexible side')
                  in
                  (match
                     if whole then None else ProjectedSystems.face_maps st face
                   with
                  | None -> unify engine st mode level side side'
                  | Some maps ->
                      Faces.compare_faces st names.endpoints level maps side
                        side' (fun _ l r -> unify engine st mode level l r));
                  unify engine st mode level image other
              | _ -> engine.unify_spine st mode level left_spine right_spine)
          | Term.Primitive (Term.Kan (Term.Unglue _, names)) -> (
              match (left_spine, right_spine) with
              | ( Term.EApp x :: ([ _; _; _; _; _; _ ] as prefix),
                  Term.EApp y :: ([ _; _; _; _; _; _ ] as prefix') ) ->
                  let x = Eval.force_operand st x in
                  let y = Eval.force_operand st y in
                  ProjectedSystems.unify_glue engine st mode level
                    names.Term.endpoints prefix prefix';
                  unify engine st mode level x y
              | _ -> engine.unify_spine st mode level left_spine right_spine)
          | Term.Primitive (Term.Kan (Term.Glue_type _, names)) ->
              ProjectedSystems.unify_glue engine st mode level
                names.Term.endpoints left_spine right_spine
          | _ -> engine.unify_spine st mode level left_spine right_spine
        else
          Metavariables.reuse_erased_evidence st mode level left_spine
            right_spine
    | Term.VDef (id, spine), (Term.VCon _ as constructor)
    | (Term.VCon _ as constructor), Term.VDef (id, spine)
      when id >= 0 && Paths.awaits_argument st id ->
        Paths.unify_constructor_function engine st mode level id spine
          constructor
    | Term.VDef (id, _), (Term.VRigid _ | Term.VBlocked _)
    | (Term.VRigid _ | Term.VBlocked _), Term.VDef (id, _)
      when Paths.awaits_argument st id -> (
        (* A checked function stays a [VDef] only while it lacks arguments,
           so both sides are functions: compare them by eta. *)
        let fresh = Term.VRigid (level, []) in
        (* When a definition applies an unknown path to the reversed
           coordinate, keep both endpoints of the opposing neutral path.
           An ordinary application would lose them when the solution
           is checked at the two faces. *)
        let at_neutral fn args neutral applied =
          match Eval.force st applied with
          | Term.VBlocked (op, Term.EApp point :: _, _)
            when let point = Eval.force_operand st point in
                 op = st.faces.path_elim && Spines.can_solve mode
                 &&
                 match Eval.interval_view st (Eval.force st point) with
                 | Eval.Interval_complement _ -> true
                 | _ -> false -> (
              match Spines.applied_type st (Term.global st fn) args with
              | Term.VDef
                  ( p,
                    [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp l ]
                  )
                when p = st.faces.path ->
                  let y = Eval.force_operand st y in
                  let x = Eval.force_operand st x in
                  let family = Eval.force_operand st family in
                  let l = Eval.force_operand st l in
                  Eval.apply_global st op [ l; family; x; y; neutral; fresh ]
              | _ -> Eval.apply st neutral fresh)
          | _ -> Eval.apply st neutral fresh
        in
        match (left, right) with
        | Term.VDef (fn, args), Term.VRigid _ ->
            let body = Eval.apply st left fresh in
            unify engine st mode (level + 1) body
              (at_neutral fn args right body)
        | Term.VRigid _, Term.VDef (fn, args) ->
            let body = Eval.apply st right fresh in
            unify engine st mode (level + 1) (at_neutral fn args left body) body
        | _ ->
            unify engine st mode (level + 1) (Eval.apply st left fresh)
              (Eval.apply st right fresh))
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
