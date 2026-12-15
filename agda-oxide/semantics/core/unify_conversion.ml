let rec unify engine st (mode @ local) level left right =
  if
    left != right
    && (not (Unify_spines.same_field_transport engine st level left right))
    && not
         (st.Term.call_inference <> Term.Unique
         && mode = Unify_spines.Solve
         && Unify_injectivity.lossy_compare engine st level left right)
  then (
    Term.tick st;
    Term.enter st;
    (match
       (Unify_paths.force_record st left, Unify_paths.force_record st right)
     with
    (* Structural equality of the raw captures survives a solution change.
       Keep evaluated openings and completed reads tied to their solutions. *)
    | Term.VLam (a, l), Term.VLam (b, r)
      when a == b && l.Term.body == r.Term.body
           && st.fuel <= st.scope.capture_after
           && st.scope.opening_at >= 0 && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           && Unify_spines.same_captures st l r ->
        ()
    | Term.VLam (a, l), Term.VLam (b, r) -> (
        match mode with
        | Unify_spines.Inspect _
          when Unify_spines.same_projected_relation st l r ->
            ()
        | Unify_spines.Inspect p
          when st.fuel <= p.after && Eval.can_reuse_opening st ->
            let start = st.fuel in
            if
              Array.length p.lambdas = 0
              || not (Unify_spines.seen_lambda st p.lambdas level a l b r)
            then (
              (* Pay for an unsuccessful graph comparison with at least
                 as much ordinary work before the next probe. *)
              let before = st.fuel in
              p.after <- before - (start - before);
              Unify_spines.unify_lambdas engine st mode level a l b r;
              let cost = before - st.fuel in
              if cost >= 192 then (
                if Array.length p.lambdas = 0 then
                  p.lambdas <-
                    Array.make
                      (Unify_spines.lambda_buckets * Unify_spines.lambda_ways)
                      Null;
                Unify_spines.save_lambda st p.lambdas level a l b r cost))
        | _ -> Unify_spines.unify_lambdas engine st mode level a l b r)
    | Term.VLam _, Term.VDef (id, spine)
      when Unify_projected_systems.partial_element st id spine ->
        Unify_projected_systems.unify_on_faces engine st mode level id spine
          left
    | Term.VDef (id, spine), Term.VLam _
      when Unify_projected_systems.partial_element st id spine ->
        Unify_projected_systems.unify_on_faces engine st mode level id spine
          right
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
           && Unify_spines.path_application st id
           && Unify_spines.can_solve mode
           && st.operand_capture = None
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
           && Unify_paths.assign_path ~unify:engine.Unify_spines.unify st level
                blocked rhs ->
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
          && Unify_spines.can_solve mode
        then
          Unify_paths.recover_function_line ~unify:engine.Unify_spines.unify st
            level pending left.env right.env
    | Term.VSort left, Term.VSort right ->
        Unify_sorts.unify_sort engine st mode level left right
    | (Term.VLevel _ as left), right | left, (Term.VLevel _ as right) ->
        Unify_sorts.unify_level engine st mode level left right
    | Term.VLit left, Term.VLit right ->
        if not (Term.equal_literals left right) then raise Term.Mismatch
    | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
        Term.VCon (constructor, [ argument ]) )
      when constructor = st.nat_suc ->
        let argument = Eval.force_operand st argument in
        unify engine st mode level
          (Unify_injectivity.literal_predecessor st number argument)
          argument
    | ( Term.VCon (constructor, [ argument ]),
        Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) )
      when constructor = st.nat_suc ->
        let argument = Eval.force_operand st argument in
        unify engine st mode level argument
          (Unify_injectivity.literal_predecessor st number argument)
    | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
        Term.VCon (constructor, []) )
    | ( Term.VCon (constructor, []),
        Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) )
      when constructor = st.nat_zero ->
        if not (Term.natural_zero number) then raise Term.Mismatch
    | Term.VCon (s, [ x ]), Term.VCon (t, [ y ]) when s = st.nat_suc && t = s ->
        let x = Eval.force_operand st x in
        let y = Eval.force_operand st y in
        let #(x, y) = Unify_injectivity.cancel_offsets st x y in
        unify engine st mode level x y
    | Term.VCon (left, left_fields), Term.VCon (right, right_fields) ->
        if left <> right then raise Term.Mismatch;
        engine.Unify_spines.unify_values st mode level left_fields right_fields
    | Term.VRigid (left, left_spine), Term.VRigid (right, right_spine) ->
        if left <> right then raise Term.Mismatch;
        engine.Unify_spines.unify_spine st mode level left_spine right_spine
    | Term.VFlex (left_meta, left_spine), Term.VFlex (right_meta, right_spine)
      ->
        if left_meta = right_meta then (
          if Term.meta_frozen st left_meta then
            engine.Unify_spines.unify_spine st mode level left_spine right_spine
          else if
            not (engine.Unify_spines.same_spine st level left_spine right_spine)
          then engine.Unify_spines.postpone st mode level left right)
        else if not (Unify_spines.can_solve mode) then raise Term.Mismatch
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
               Unify_metavariables.assign st level right_meta right_spine
                 (Eval.force st left)
               || Unify_metavariables.assign st level left_meta left_spine
                    (Eval.force st right)
             else
               Unify_metavariables.assign st level left_meta left_spine
                 (Eval.force st right)
               || Unify_metavariables.assign st level right_meta right_spine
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
                       && Unify_metavariables.clause_neutral st fn
                       && (not (Eval.rewriting_active st))
                       && z < Unify_variance.max_polarity_arguments
                       && Rename.full_context z (Eval.observed_spine st rest)
                       && Unify_variance.nonvariant_arguments st fn
                          land (1 lsl z)
                          = 0
                       && engine.Unify_spines.same_spine st level rest args
                       && engine.Unify_spines.same_spine st level rest prefix ->
                    Unify_metavariables.prune_neutral_arguments st level meta
                      spine other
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
            && not (Unify_metavariables.contains st m st.preserved_meta_scopes)
          in
          let ordinary m = not st.metas.(m).Term.kept in
          (if
             (ordinary left_meta || ordinary right_meta)
             && writable left_meta && writable right_meta
             && st.operand_capture = None
             && not (Eval.rewriting_active st)
           then
             match
               ( Unify_metavariables.argument_heads st [] 0 true left_spine,
                 Unify_metavariables.argument_heads st [] 0 true right_spine )
             with
             | Variables (l, xs, true), Variables (r, ys, true) ->
                 if ordinary left_meta then
                   Unify_metavariables.narrow st left_meta l xs (stack_ fun x ->
                       Unify_metavariables.contains st x ys);
                 if ordinary right_meta then
                   Unify_metavariables.narrow st right_meta r ys
                     (stack_ fun y -> Unify_metavariables.contains st y xs)
                   [@nontail]
             | _ -> ());
          if st.solved <> before then
            unify engine st Unify_spines.Solve level left right
          else
            engine.Unify_spines.postpone st Unify_spines.Solve level left right)
    (* A frozen generalized variable is rigid. Compare a record with
       it field by field, as for an ordinary variable, without solving
       the parameter or assigning through a projection. *)
    | (Term.VFlex (meta, _) as parameter), Term.VCon (constructor, fields)
      when Unify_spines.can_solve mode
           && st.metas.(meta).Term.frozen && st.metas.(meta).Term.kept
           && Term.eta_record st
                (Term.constructor_info st constructor).Term.datatype ->
        Unify_spines.unify_eta engine st mode level constructor fields parameter
          false
    | Term.VCon (constructor, fields), (Term.VFlex (meta, _) as parameter)
      when Unify_spines.can_solve mode
           && st.metas.(meta).Term.frozen && st.metas.(meta).Term.kept
           && Term.eta_record st
                (Term.constructor_info st constructor).Term.datatype ->
        Unify_spines.unify_eta engine st mode level constructor fields parameter
          true
    | Term.VFlex (meta, spine), other ->
        if not (Unify_spines.can_solve mode) then raise Term.Mismatch;
        Unify_metavariables.solve engine st level meta spine other left right
    | other, Term.VFlex (meta, spine) ->
        if not (Unify_spines.can_solve mode) then raise Term.Mismatch;
        Unify_metavariables.solve engine st level meta spine other left right
    | left, right
      when Unify_interval.interval_expression st left
           || Unify_interval.interval_expression st right ->
        Unify_interval.unify_interval engine st mode level left right
    (* Unify_spines.Solve a whole path before record eta splits its fields.
       Point constructors also determine lines, including constant
       edges of a cube. The trial must discharge both endpoints. *)
    | Term.VBlocked (id, blocked, _), (Term.VCon _ as rhs)
    | (Term.VCon _ as rhs), Term.VBlocked (id, blocked, _)
      when st.faces.path >= 0
           && Unify_spines.path_application st id
           && Unify_spines.can_solve mode
           && Unify_paths.assign_path ~unify:engine.Unify_spines.unify st level
                blocked rhs ->
        ()
    | Term.VCon (constructor, fields), other
      when Term.eta_record st
             (Term.constructor_info st constructor).Term.datatype ->
        Unify_spines.unify_eta engine st mode level constructor fields other
          true
    | other, Term.VCon (constructor, fields)
      when Term.eta_record st
             (Term.constructor_info st constructor).Term.datatype ->
        Unify_spines.unify_eta engine st mode level constructor fields other
          false
    (* A path can be the constant line at a call stuck on a variable,
       or the image of a path whose recursive clauses are still pending. *)
    | Term.VBlocked (id, blocked, _), (Term.VBlocked (_, _, blocker) as rhs)
      when st.faces.path >= 0
           && Unify_spines.path_application st id
           && Unify_spines.can_solve mode
           && Unify_paths.assign_blocked_path ~unify:engine.Unify_spines.unify
                st level blocked blocker right rhs ->
        ()
    | (Term.VBlocked (_, _, blocker) as rhs), Term.VBlocked (id, blocked, _)
      when st.faces.path >= 0
           && Unify_spines.path_application st id
           && Unify_spines.can_solve mode
           && Unify_paths.assign_blocked_path ~unify:engine.Unify_spines.unify
                st level blocked blocker left rhs ->
        ()
    (* Agda's [bothAbsurd]. Function comparison already compares the
       domains and applies the two helpers to a fresh variable. Only
       calls stuck on checked absurd clauses can ignore their spines. *)
    | Term.VBlocked (a, _, x), Term.VBlocked (b, _, y)
      when x = Term.rigid && y = Term.rigid
           && Unify_spines.checked_absurd st a
           && Unify_spines.checked_absurd st b ->
        ()
    | ( Term.VBlocked (left_id, left_spine, left_blocker),
        Term.VBlocked (right_id, right_spine, right_blocker) )
      when left_id = right_id ->
        (* A function declared ahead of its clauses is neutral until they
           arrive. Upstream does not block on missing clauses, so it
           compares two calls stuck on them by their arguments, also when
           the clauses are another function's, as [fresh ?x (fromList rs)]
           while [fromList] is being defined. *)
        let left_fixed = Unify_variance.fixed_for_spine st left_blocker
        and right_fixed = Unify_variance.fixed_for_spine st right_blocker in
        if left_fixed && right_fixed then (
          if
            not
              (st.faces.hcomp >= 0 && left_blocker = Term.rigid
             && right_blocker = Term.rigid
              && Unify_projected_systems.same_split_images engine st mode level
                   left_id left_spine right_spine)
          then
            engine.Unify_spines.unify_stuck_spines st mode level left_id
              left_spine right_spine)
        else if
          (* One side waits for a metavariable, the other is stuck for
             good. Upstream [useInjectivity] compares the arguments when no
             clause can return the same head, and otherwise inverts. *)
          Unify_spines.can_solve mode
          &&
          if right_fixed then
            Unify_injectivity.use_injectivity engine st level left_id left_spine
              left_blocker right
          else if left_fixed then
            Unify_injectivity.use_injectivity engine st level left_id
              right_spine right_blocker left
          else false
        then ()
        else if
          left_fixed <> right_fixed
          && Unify_spines.blocked_read st left_spine right_spine
          || not
               (engine.Unify_spines.same_spine st level left_spine right_spine)
        then engine.Unify_spines.postpone st mode level left right
    | ( Term.VBlocked (id, blocked, _),
        ((Term.VDef _ | Term.VRigid _ | Term.VPi _) as rhs) )
    | ( ((Term.VDef _ | Term.VRigid _ | Term.VPi _) as rhs),
        Term.VBlocked (id, blocked, _) )
      when Unify_spines.path_application st id
           && Unify_spines.can_solve mode
           && Unify_paths.assign_path ~unify:engine.Unify_spines.unify st level
                blocked rhs ->
        ()
    | Term.VBlocked (id, spine, blocker), other
      when Unify_variance.settled st blocker <> Term.rigid ->
        if
          not
            (Unify_spines.can_solve mode
            && (Unify_injectivity.invert_successor_sum engine st level id spine
                  other
               || Unify_injectivity.use_injectivity engine st level id spine
                    blocker other))
        then engine.Unify_spines.postpone st mode level left right
    | other, Term.VBlocked (id, spine, blocker)
      when Unify_variance.settled st blocker <> Term.rigid ->
        if
          not
            (Unify_spines.can_solve mode
            && (Unify_injectivity.invert_successor_sum engine st level id spine
                  other
               || Unify_injectivity.use_injectivity engine st level id spine
                    blocker other))
        then engine.Unify_spines.postpone st mode level left right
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
        Unify_projected_systems.compare_split_comp engine st mode level fn
          prefix arg comp transport result
    | Term.VDef (id, spine), ((Term.VRigid _ | Term.VDef _) as other)
      when st.faces.path >= 0
           && Unify_projected_systems.glue_eta engine st mode level id spine
                other ->
        ()
    | ((Term.VRigid _ | Term.VDef _) as other), Term.VDef (id, spine)
      when st.faces.path >= 0
           && Unify_projected_systems.glue_eta engine st mode level id spine
                other ->
        ()
    | Term.VDef (left, left_spine), Term.VDef (right, right_spine) ->
        if left <> right then
          if
            Unify_spines.path_application st left
            || Unify_spines.path_application st right
          then
            Unify_paths.unify_path ~unify:engine.Unify_spines.unify st mode
              level left left_spine right right_spine
          else
            Unify_injectivity.unify_partial_functions engine st mode level left
              left_spine right right_spine
        else if Unify_projected_systems.partial_element st left left_spine then
          Unify_projected_systems.unify_on_faces engine st mode level left
            left_spine
            (Term.VDef (right, right_spine))
        else if left <> Term.erased && Unify_paths.awaits_argument st left then
          if
            engine.Unify_spines.compare_partial_spine st mode level left_spine
              right_spine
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
            when Unify_spines.projected_family st mode left_spine right_spine ->
              ()
          | Term.Primitive (Term.Kan (Term.Transport, _))
            when st.faces.path >= 0 && st.operand_capture = None
                 && not (Eval.rewriting_active st) ->
              Unify_spines.unify_transport engine st mode level 0 left_spine
                right_spine
          | Term.Primitive Term.Path_apply -> (
              (* Eta can represent [p @ i @ j] as [(p @ i) j]. Expose the
                 shorter spine's outer path application to align the two. *)
              match List.compare_lengths left_spine right_spine with
              | 0 ->
                  engine.Unify_spines.unify_spine st mode level left_spine
                    right_spine
              | n when n < 0 ->
                  unify engine st mode level
                    (Unify_paths.path_unfold st left_spine)
                    (Term.VDef (right, right_spine))
              | _ ->
                  unify engine st mode level
                    (Term.VDef (left, left_spine))
                    (Unify_paths.path_unfold st right_spine))
          | Term.Primitive (Term.Kan (Term.Homogeneous_composition, names))
            when st.operand_capture = None && not (Eval.rewriting_active st) ->
              Unify_projected_systems.unify_composition engine st mode level
                names.Term.endpoints left_spine right_spine
          | Term.Primitive (Term.Kan ((Term.Glue _ | Term.Unglue _), _))
            when (match mode with Unify_spines.Solve -> true | _ -> false)
                 && Unify_trials.trial ~commit:true st (fun () ->
                        engine.Unify_spines.unify_spine st Unify_spines.Solve
                          level left_spine right_spine)
                    = Unify_trials.Fits ->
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
                  Unify_projected_systems.unify_glue engine st mode level
                    names.Term.endpoints prefix prefix';
                  let flexible value =
                    match Eval.force st value with
                    | Term.VFlex _ -> true
                    | _ -> false
                  in
                  let whole =
                    Unify_spines.can_solve mode
                    && (flexible side || flexible side')
                  in
                  (match
                     if whole then None
                     else Unify_projected_systems.face_maps st face
                   with
                  | None -> unify engine st mode level side side'
                  | Some maps ->
                      Unify_faces.compare_faces st names.endpoints level maps
                        side side' (fun _ l r -> unify engine st mode level l r));
                  unify engine st mode level image other
              | _ ->
                  engine.Unify_spines.unify_spine st mode level left_spine
                    right_spine)
          | Term.Primitive (Term.Kan (Term.Unglue _, names)) -> (
              match (left_spine, right_spine) with
              | ( Term.EApp x :: ([ _; _; _; _; _; _ ] as prefix),
                  Term.EApp y :: ([ _; _; _; _; _; _ ] as prefix') ) ->
                  let x = Eval.force_operand st x in
                  let y = Eval.force_operand st y in
                  Unify_projected_systems.unify_glue engine st mode level
                    names.Term.endpoints prefix prefix';
                  unify engine st mode level x y
              | _ ->
                  engine.Unify_spines.unify_spine st mode level left_spine
                    right_spine)
          | Term.Primitive (Term.Kan (Term.Glue_type _, names)) ->
              Unify_projected_systems.unify_glue engine st mode level
                names.Term.endpoints left_spine right_spine
          | _ ->
              engine.Unify_spines.unify_spine st mode level left_spine
                right_spine
        else
          Unify_metavariables.reuse_erased_evidence st mode level left_spine
            right_spine
    | Term.VDef (id, spine), (Term.VCon _ as constructor)
    | (Term.VCon _ as constructor), Term.VDef (id, spine)
      when id >= 0 && Unify_paths.awaits_argument st id ->
        Unify_paths.unify_constructor_function engine st mode level id spine
          constructor
    | Term.VDef (id, _), (Term.VRigid _ | Term.VBlocked _)
    | (Term.VRigid _ | Term.VBlocked _), Term.VDef (id, _)
      when Unify_paths.awaits_argument st id -> (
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
                 op = st.faces.path_elim
                 && Unify_spines.can_solve mode
                 &&
                 match Eval.interval_view st (Eval.force st point) with
                 | Eval.Interval_complement _ -> true
                 | _ -> false -> (
              match Unify_spines.applied_type st (Term.global st fn) args with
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
    | Term.VDef (id, spine), _
      when Unify_projected_systems.partial_element st id spine ->
        Unify_projected_systems.unify_on_faces engine st mode level id spine
          right
    | _, Term.VDef (id, spine)
      when Unify_projected_systems.partial_element st id spine ->
        Unify_projected_systems.unify_on_faces engine st mode level id spine
          left
    | Term.VDef (id, spine), other when Unify_spines.path_application st id ->
        unify engine st mode level (Unify_paths.path_unfold st spine) other
    | other, Term.VDef (id, spine) when Unify_spines.path_application st id ->
        unify engine st mode level other (Unify_paths.path_unfold st spine)
    | _ -> raise Term.Mismatch);
    st.depth <- st.depth - 1)

(* Compare the unreduced application before ordinary conversion. Any
   delay or disagreement, including in the final read-only check of the
   images, restores all assignments before falling back. *)
