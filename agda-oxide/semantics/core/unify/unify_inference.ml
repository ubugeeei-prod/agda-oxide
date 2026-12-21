module Metavariables = Unify_metavariables

(* After eta-expanding a record variable, a use of a sibling field does
   not mention this field. A bare occurrence still uses the whole record. *)
let rec uses_field child index field = function
  | Term.Var other -> index = other
  | Term.Proj (Term.Proj (Term.Var source, parent, _), other, _)
    when source = index && parent = field -> (
      match child with None -> true | Some nested -> nested = other)
  | Term.Proj (Term.Var source, other, _) when source = index -> field = other
  | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> false
  | Term.Lam (_, body) -> uses_field child (index + 1) field body
  | Term.Pi (binder, domain, body) ->
      Term.binder_uses (uses_field child index field) binder
      || uses_field child index field domain
      || uses_field child (index + 1) field body
  | Term.App (fn, argument) ->
      uses_field child index field fn || uses_field child index field argument
  | Term.Proj (record, _, _) -> uses_field child index field record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      uses_field child index field level
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false

(* Once the ordinary equations have settled, try the remaining family
   equations by intersecting variable spines or inverting an eta record. *)
let try_stuck_family ~same ?(projection = fun _ -> None) st =
  let relevant field id =
    match projection id with
    | Some (data, index) when index = field && Term.eta_record st data ->
        let info = Term.datatype_info st data in
        info.Term.defined
        && field < Array.length info.projections
        && info.projections.(field) = id
        && not (Array.exists Fun.id info.irrelevant)
    | _ -> false
  in
  (* A binary motive may receive [p.snd.snd] and [q.snd.snd] while the
     result uses [p.fst], [q.fst] or [q.snd.fst]. Ordinary pruning can
     already have removed one unused record and its projection. Check
     both eta expansions, keeping the whole records in the pattern. *)
  let prune_nested level meta argument rest value =
    match Eval.force st argument with
    | Term.VRigid
        (source, [ Term.EProj (child, nested); Term.EProj (field, id) ])
      when relevant field id && relevant child nested -> (
        let drop other count rest =
          match Metavariables.argument_heads st [] 0 true rest with
          | Metavariables.Variables (arity, variables, true)
            when Metavariables.contains st source variables
                 && Metavariables.contains st other variables ->
              let body = Eval.quote st level value in
              let absent slot =
                not (uses_field (Some child) (level - 1 - slot) field body)
              in
              if absent source && (count = 1 || absent other) then (
                let solved = st.solved in
                let rec keep n = exclave_
                  if n > 0 then true :: keep (n - 1)
                  else if count = 1 then [ false ]
                  else [ false; false ]
                in
                Metavariables.narrow st meta (arity + count) (keep arity)
                  (fun x -> x);
                st.solved <> solved)
              else false
          | _ -> false
        in
        match rest with
        | Term.EApp arg :: tail -> (
            let arg = Eval.force_operand st arg in
            match Eval.force st arg with
            | Term.VRigid
                (other, [ Term.EProj (j, nested'); Term.EProj (i, id') ])
              when source <> other && field = i && child = j && nested = nested'
                   && id = id' ->
                drop other 2 tail
            | _ -> drop source 1 rest)
        | _ -> false)
    | _ -> false
  in
  (* Check which projected variable disappears after eta expansion. *)
  let prune_field level meta spine source value =
    (* In [?m p F (snd p) = F (fst p)] the record belongs to the
       final argument, not to the rigid head of the result. *)
    let #(source, bare) =
      match (spine, value) with
      | Term.EApp argument :: _, Term.VRigid (_, [ Term.EApp _ ]) -> (
          let argument = Eval.force_operand st argument in
          match Eval.force st argument with
          | Term.VRigid (record, [ Term.EProj _ ]) -> #(record, true)
          | _ -> #(source, false))
      | _, Term.VDef _ -> #(source, true)
      | _ -> #(source, false)
    in
    let rec absent = function
      | [ Term.EProj (field, id) ] ->
          relevant field id
          && not
               (uses_field None
                  (level - 1 - source)
                  field
                  (Eval.quote st level value))
      | [ Term.EProj (child, nested); Term.EProj (field, id) ]
        when relevant field id && relevant child nested ->
          (* In [?m g (g.snd.inv b) = g.snd.op a a], expanding the outer
             pair alone leaves [snd] on both sides. Expand its record too.
             A use of the whole [g.snd] still mentions [inv]. *)
          not
            (uses_field (Some child)
               (level - 1 - source)
               field
               (Eval.quote st level value))
      | _ :: rest ->
          Term.tick st;
          absent rest
      | [] -> false
    in
    let rec collect arity (keep @ local) whole projected spine @ local =
      match spine with
      | [] -> if whole && projected then exclave_ Some (arity, keep) else None
      | Term.EApp argument :: rest -> (
          let argument = Eval.force_operand st argument in
          Term.tick st;
          match Eval.force st argument with
          | Term.VRigid (variable, []) ->
              exclave_
              collect (arity + 1) (true :: keep)
                (whole || variable = source)
                projected rest
          | Term.VRigid (variable, ([ Term.EProj _ ] as field))
            when bare && arity = 0 && variable = source && absent field ->
              exclave_ collect (arity + 1) (false :: keep) whole true rest
          | Term.VRigid (variable, Term.EApp _ :: rest_of_field)
            when (not projected) && variable = source && absent rest_of_field ->
              exclave_ collect (arity + 1) (false :: keep) whole true rest
          | _ -> None)
      | Term.EProj _ :: _ -> None
    in
    match collect 0 [] false false spine with
    | None -> false
    | Some (arity, keep) ->
        let solved = st.solved in
        Metavariables.narrow st meta arity keep (fun keep -> keep);
        st.solved <> solved
  in
  let rec field_variables = function
    | [] -> Some []
    | field :: rest -> (
        let field = Eval.force_operand st field in
        Term.tick st;
        match (Eval.force st field, field_variables rest) with
        (* A projection in an eta record also uses its receiver. Exclude
           that receiver from the inverse just like a bare field variable. *)
        | Term.VRigid (variable, spine), Some variables
          when List.for_all
                 (function
                   | Term.EProj (field, id) ->
                       Term.tick st;
                       relevant field id
                   | Term.EApp _ -> false)
                 spine ->
            Some (variable :: variables)
        | _ -> None)
  in
  let invertible_record constructor =
    let info = Term.constructor_info st constructor in
    Term.eta_record st info.Term.datatype
    && not
         (Array.exists Fun.id
            (Term.datatype_info st info.datatype).Term.irrelevant)
  in
  (* In [?m p (f .op (x .a) , g .op (x .b)) = p .a] neither
     component of the eta pair can supply a projection of [p].
     Invert the unique bare [p] if the remaining variables and all
     the observations in that pair are independent of it. Likewise,
     in [?m p q p.snd q.snd = p.fst] neither second field supplies
     the first. Require sibling fields of the same relevant eta record. *)
  let project_input meta spine source field id =
    let observation value =
      Term.tick st;
      match Eval.force st value with
      | Term.VRigid (r, [ Term.EApp arg; Term.EProj _ ]) when r <> source -> (
          let arg = Eval.force_operand st arg in
          match Eval.force st arg with
          | Term.VRigid (s, [ Term.EProj _ ]) -> s <> source
          | _ -> false)
      | _ -> false
    in
    let rec collect info slot at seen = function
      | [] ->
          seen && at >= 0
          && Metavariables.install st meta slot
               (Term.Proj (Term.Var at, field, id))
      | Term.EProj _ :: _ -> false
      | Term.EApp arg :: rest -> (
          let arg = Eval.force_operand st arg in
          Term.tick st;
          match Eval.force st arg with
          | Term.VRigid (r, []) when r <> source ->
              collect info (slot + 1) at seen rest
          | Term.VRigid (_, []) when at < 0 ->
              collect info (slot + 1) slot seen rest
          | Term.VRigid (_, [ Term.EProj (other, projection) ])
            when other <> field
                 && other < Array.length info.Term.projections
                 && info.projections.(other) = projection
                 && not (Term.irrelevant_field info other) ->
              collect info (slot + 1) at true rest
          | Term.VCon (c, fs)
            when (not seen) && invertible_record c && fs <> []
                 && List.compare_length_with fs
                      (Term.constructor_info st c).Term.fields
                    = 0
                 && List.for_all
                      (fun field ->
                        let field = Eval.force_operand st field in
                        observation field)
                      fs ->
              collect info (slot + 1) at true rest
          | _ -> false)
    in
    match projection id with
    | Some (data, index) when index = field && Term.eta_record st data ->
        let info = Term.datatype_info st data in
        info.Term.defined
        && field < Array.length info.projections
        && info.projections.(field) = id
        && (not (Term.irrelevant_field info field))
        && collect info 0 (-1) false spine
    | _ -> false
  in
  let eta_pair first = Unify_rigid_patterns.eta_pair projection st first in
  let force op = Eval.force st (Eval.force_operand st op) in
  let same_arg a b =
    Term.tick st;
    match (a, b) with
    | Term.EApp a, Term.EApp b -> (
        match (force a, force b) with
        | Term.VRigid (x, []), Term.VRigid (y, []) -> x = y
        | _ -> false)
    | _ -> false
  in
  (* A narrowed head can leave just the equations [fst (?f Γ) = x]
     and [snd (?f Γ) = y]. Use the pair only when both observations are
     on the same variable spine. If both right sides project the same
     fields of a single variable, record eta recovers that variable.
     Ordinary assignment checks scope in either case. *)
  let complete_pair level meta args first x =
    match eta_pair first with
    | None -> false
    | Some info ->
        let sibling left right =
          match (Eval.force st left, Eval.force st right) with
          | Term.VFlex (other, Term.EProj (1, second) :: rest), y
            when other = meta
                 && second = info.Term.projections.(1)
                 && List.equal same_arg args rest -> (
              match (x, y) with
              | _
                when Unify_rigid_patterns.paired_fields st level first second x
                       y ->
                  Metavariables.assign st level meta args
                    (Term.VCon
                       ( info.constructors.(0),
                         [ { Term.operand_raw = y }; { Term.operand_raw = x } ]
                       ))
              | ( Term.VRigid (a, [ Term.EProj (0, p) ]),
                  Term.VRigid (b, [ Term.EProj (1, q) ]) )
                when a = b && p = first && q = second ->
                  Metavariables.assign st level meta args (Term.VRigid (a, []))
              | _ -> false)
          | _ -> false
        in
        List.exists
          (fun (p : Term.postponed) ->
            Term.tick st;
            p.Term.level = level
            && (not (Metavariables.waits_on_guard st p))
            && (sibling p.left p.right || sibling p.right p.left))
          st.postponed
  in
  (* In [?B Γ (a , x) = A] or [?B Γ (a , x) z = A], the solution
     can depend on a unique parameter of Γ independent of the fields
     and of any trailing variable. Keep the original positions in Γ. *)
  let independent level meta value ~extra constructor fields args =
    if
      (not (invertible_record constructor))
      || List.compare_length_with fields
           (Term.constructor_info st constructor).Term.fields
         <> 0
    then false
    else
      match field_variables fields with
      | None -> false
      | Some variables -> (
          match Rename.invert st args with
          | None -> false
          | Some (arity, map) ->
              let rec remove_fields (map @ local) = exclave_
                match map with
                | [] -> []
                | (key, _) :: rest when List.mem key variables ->
                    remove_fields rest
                | entry :: rest -> entry :: remove_fields rest
              in
              let width = arity + extra in
              Metavariables.install st meta width
                (Rename.rename st meta width level (remove_fields map) value))
  in
  (* A pair eliminator can leave [?B Γ (fst (f Γ)) (snd (f Γ)) z = T]
     while [f] is being defined. Both projections contain a variable of
     Γ absent from T. Without this pruning witness the motive is ambiguous.
     Before committing, check it against the other equation from the
     eliminator's body, where the two fields are independent variables. *)
  let projected_call same level meta spine value =
    let confirms same body args left right =
      match Eval.force st left with
      | Term.VFlex
          (id, (Term.EApp _ :: Term.EApp y :: Term.EApp x :: prefix as spine))
        when id = meta && List.equal same_arg args prefix -> (
          match (force x, force y) with
          | Term.VRigid (a, []), Term.VRigid (b, [])
            when a = level - 1 && b = level ->
              let env =
                List.map
                  (function Term.EApp op -> op | Term.EProj _ -> raise Exit)
                  spine
              in
              same st (level + 1) (Eval.eval st env body) right
          | _ -> false)
      | _ -> false
    in
    match spine with
    | Term.EApp z :: Term.EApp y :: Term.EApp x :: args -> (
        match (force z, force x, force y) with
        | ( Term.VRigid (fresh, []),
            Term.VBlocked (f, Term.EProj (0, p) :: xs, i),
            Term.VBlocked (g, Term.EProj (1, q) :: ys, j) )
          when fresh = level - 1
               && f >= 0 && f = g && i = j
               && i = Term.undefined f
               && st.operand_capture = None
               && (not
                     (Metavariables.contains st meta st.preserved_meta_scopes))
               && Metavariables.clause_neutral st f
               && (not (Eval.rewriting_active st))
               && List.equal same_arg args xs
               && List.equal same_arg args ys -> (
            match
              (eta_pair p, Metavariables.argument_heads st [] 0 true args)
            with
            | Some info, Metavariables.Variables (_, variables, true)
              when info.Term.projections.(1) = q
                   && not (Metavariables.contains st fresh variables) -> (
                match Rename.invert st args with
                | None -> false
                | Some (arity, map) ->
                    let width = arity + 3 in
                    let map = stack_ ((fresh, width - 1) :: map) in
                    let body = Rename.rename st meta width level map value in
                    let used = Rename.free_variables width body in
                    Metavariables.contains st (width - 1) used
                    && List.compare_length_with used arity <= 0
                    && (let rec has_companion same = function
                          | [] -> false
                          | (eq : Term.postponed) :: rest ->
                              Term.tick st;
                              eq.level = level + 1
                              && (not (Metavariables.waits_on_guard st eq))
                              && (confirms same body args eq.left eq.right
                                 || confirms same body args eq.right eq.left)
                              || has_companion same rest
                        in
                        has_companion same st.postponed)
                    && Metavariables.install st meta width body)
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  (* Look through one retained call per projection. Invert the original
     spine so every argument must still be distinct and in scope. *)
  let observed arg =
    match arg.Term.operand_raw with Term.VCall (_, _, v) -> v | v -> v
  in
  let bare a = function Term.VRigid (x, []) -> x = a | _ -> false in
  (* The wrapper can also carry the source alongside a second field. *)
  let wrapped a = function
    | Term.VCon (_, [ x; y ]) -> bare a x.operand_raw || bare a y.operand_raw
    | v -> bare a v
  in
  let allows_trailing = function
    | Term.VDef _ | Term.VRigid (_, Term.EApp _ :: _) | Term.VPi _ -> true
    | _ -> false
  in
  let can_rebuild a = function
    | Term.VRigid (source, []) -> source = a
    | Term.VRigid (_, Term.EApp _ :: _) | Term.VPi _ -> true
    | Term.VCon (outer, [ arg ]) ->
        wrapped a arg.operand_raw
        && (Term.constructor_info st outer).Term.fields = 1
    | Term.VBlocked (_, Term.EApp _ :: _, k) when k = Term.rigid -> true
    | Term.VBlocked (_, Term.EProj _ :: _, _) -> true
    | Term.VDef (id, _) -> id <> Term.erased
    | _ -> false
  in
  let rec reconstruct_pair level meta spine value = function
    | Term.EApp { Term.operand_raw = Term.VRigid (_, []) } :: rest
      when allows_trailing value ->
        Term.tick st;
        reconstruct_pair level meta spine value rest
    | Term.EApp x :: Term.EApp y :: _ -> (
        match (observed x, observed y) with
        | ( Term.VRigid (a, [ Term.EProj (i, p) ]),
            Term.VRigid (b, [ Term.EProj (j, q) ]) )
          when a = b && can_rebuild a value ->
            let expand fst snd =
              match eta_pair fst with
              | Some info when info.Term.projections.(1) = snd -> (
                  match Rename.invert st spine with
                  | Some (arity, map) ->
                      let body =
                        Rename.rename_pair st meta arity level map ~source:a
                          ~constructor:info.constructors.(0) value
                      in
                      Metavariables.install st meta arity body
                  | None -> false)
              | _ -> false
            in
            if i = 1 && j = 0 then expand q p else i = 0 && j = 1 && expand p q
        | _ -> false)
    | _ -> false
  in
  (* In [?g Γ (pair (p x) (q x)) = x] the argument stores both
     projections in one record. Expand x by eta, in declaration order,
     then let ordinary pattern inversion project the packed argument.
     Its inverse must still account for the entire spine. *)
  let unpack_pair level meta spine source constructor first second =
    let expand p q =
      match eta_pair p with
      | Some info when info.Term.projections.(1) = q ->
          let field index id =
            Term.VRigid (source, [ Term.EProj (index, id) ])
          in
          Metavariables.assign st level meta spine
            (Term.VCon
               ( info.constructors.(0),
                 [
                   { Term.operand_raw = field 1 q };
                   { Term.operand_raw = field 0 p };
                 ] ))
      | _ -> false
    in
    (Term.constructor_info st constructor).Term.fields = 2
    && invertible_record constructor
    &&
    match (Eval.force st first, Eval.force st second) with
    | ( Term.VRigid (a, [ Term.EProj (i, p) ]),
        Term.VRigid (b, [ Term.EProj (j, q) ]) )
      when a = source && b = source ->
        if i = 0 && j = 1 then expand p q else i = 1 && j = 0 && expand q p
    | _ -> false
  in
  let rec applied_receiver = function
    | Term.EApp _ :: rest ->
        Term.tick st;
        applied_receiver rest
    | Term.EProj _ :: Term.EApp _ :: _ -> true
    | _ -> false
  in
  let candidate same level meta spine value =
    if st.metas.(meta).Term.kept || st.metas.(meta).Term.frozen then false
    else
      let spine = Eval.observed_spine st spine in
      let value = Eval.observed st value in
      match (spine, value) with
      | ( Term.EProj (0, first) :: args,
          (Term.VRigid (_, ([] | [ Term.EProj (0, _) ])) as x) ) ->
          complete_pair level meta args first x
      | _ when reconstruct_pair level meta spine value spine -> true
      (* A branch fixes one field. Give the enclosing application a chance
         to determine its own arguments before using that local equality. *)
      | ( _,
          ( Term.VLevel (_, [])
          | Term.VDef _ | Term.VCon _ | Term.VBlocked _
          | Term.VRigid
              (_, ([] | [ Term.EProj _ ] | [ Term.EProj _; Term.EApp _ ])) ) )
        when (match value with
             | Term.VBlocked (_, _, reason) -> reason = Term.rigid
             | _ -> true)
             &&
             match
               Rename.refined_solution ~fixed:true st meta level spine value
             with
             | Some { arity; body } -> Metavariables.install st meta arity body
             | None -> false ->
          true
      | _, Term.VCon (wrapper, [ arg ])
        when match
               Unify_rigid_patterns.nested_pair projection st level spine
                 wrapper arg
             with
             | Some expanded ->
                 Metavariables.assign st level meta spine expanded
             | None -> false ->
          true
      | ( Term.EApp
            { Term.operand_raw = Term.VCon (constructor, [ second; first ]) }
          :: _,
          Term.VRigid (source, []) )
        when let second = Eval.force_operand st second in
             let first = Eval.force_operand st first in
             unpack_pair level meta spine source constructor first second ->
          true
      | ( Term.EApp arg :: rest,
          ( Term.VDef _ | Term.VCon _ | Term.VBlocked _ | Term.VRigid _
          | Term.VPi _ ) )
        when let arg = Eval.force_operand st arg in
             prune_nested level meta arg rest value ->
          true
      | _, Term.VBlocked (_, _, blocker) when blocker = Term.rigid ->
          projected_call same level meta spine value
      | _, Term.VRigid (source, (_ :: _ as elims)) -> (
          (match elims with
          | Term.EApp _ :: _ ->
              (* [?F Γ (?x Γ)] shares Γ for pruning rigid arguments on
                 the right. Assignment still needs the original spine. *)
              (match spine with
              | Term.EApp arg :: rest
                when Rename.full_context (level - 1) rest
                     && applied_receiver elims -> (
                  match force arg with
                  | Term.VFlex (other, args)
                    when other <> meta
                         && Rename.full_context (level - 1)
                              (Eval.observed_spine st args) ->
                      Metavariables.restrict_datatype_arguments ~projection
                        ~shared_scope:true st level meta rest value
                  | _ -> false)
              | _ -> false)
              || Metavariables.restrict_datatype_arguments ~projection st level
                   meta spine value
          | _ -> false)
          || (match
                Rename.sibling_field ~projection st meta level spine value
              with
             | Some { arity; body } -> Metavariables.install st meta arity body
             | None -> false)
          || prune_field level meta spine source value
          ||
          match elims with
          | [ Term.EProj (field, id) ] ->
              project_input meta spine source field id
          | _ -> false)
      (* Ordinary solving already follows rigid type constructors, but
         only this retry knows which of their arguments are applications
         of a record projection under a sum or function type. *)
      | _, (Term.VDef (_, _ :: _) | Term.VPi _)
        when Metavariables.restrict_datatype_arguments ~projection st level meta
               spine value ->
          true
      | ( Term.EApp argument :: rest,
          (Term.VDef _ | Term.VPi _ | Term.VRigid (_, [])) ) -> (
          let argument = Eval.force_operand st argument in
          match (Eval.force st argument, value) with
          | ( Term.VRigid (source, [ Term.EProj _ ]),
              Term.VDef (id, [ _; _; _; _ ]) )
            when id = st.faces.path ->
              prune_field level meta spine source value
          (* A single-field eta projection can supply its whole record. *)
          | ( (Term.VRigid (source, [ Term.EProj (0, id) ]) as field),
              Term.VRigid (variable, []) )
            when source = variable -> (
              match projection id with
              | Some (data, 0) when Term.eta_record st data ->
                  let info = Term.datatype_info st data in
                  info.Term.defined
                  && Array.length info.projections = 1
                  && info.projections.(0) = id
                  && (not (Term.irrelevant_field info 0))
                  && Metavariables.assign st level meta spine
                       (Term.VCon
                          ( info.constructors.(0),
                            [ { Term.operand_raw = field } ] ))
              | _ -> false)
          | Term.VCon (constructor, fields), result
            when match result with
                 | Term.VRigid (_, []) -> true
                 | Term.VDef (data, []) when data = Term.level_zero -> true
                 | Term.VDef (data, _) when data <> Term.erased -> (
                     match (Term.global st data).Term.definition with
                     | Term.Datatype _ -> true
                     | _ -> false)
                 | _ -> false ->
              independent level meta value ~extra:1 constructor fields rest
          | Term.VRigid (last, []), Term.VRigid (source, []) when last <> source
            -> (
              match rest with
              | Term.EApp record :: args -> (
                  let record = Eval.force_operand st record in
                  match Eval.force st record with
                  | Term.VCon (constructor, (_ :: _ as fields)) ->
                      independent level meta value ~extra:2 constructor fields
                        args
                  | _ -> false)
              | _ -> false)
          | Term.VRigid (source, [ Term.EProj (field, _) ]), Term.VPi _
            when field < 4096
                 && List.exists
                      (function
                        | Term.EApp
                            { Term.operand_raw = Term.VRigid (whole, []) } ->
                            whole = source
                        | _ -> false)
                      rest -> (
              (* Prefer the explicit field argument when the result can be
                 renamed without referring to the whole record. *)
              match Rename.invert st rest with
              | None -> false
              | Some (arity, map) ->
                  let rec remove_record (map @ local) = exclave_
                    match map with
                    | [] -> []
                    | (key, _) :: rest when key = source -> remove_record rest
                    | entry :: rest -> entry :: remove_record rest
                  in
                  let map =
                    stack_
                      ((Rename.projected_key source field, arity)
                      :: remove_record map)
                  in
                  Metavariables.install st meta (arity + 1)
                    (Rename.rename st meta (arity + 1) level map value))
          | _ -> false)
      | _ -> false
  in
  let rec search same = function
    | [] -> false
    | equation :: rest when Metavariables.waits_on_guard st equation ->
        Term.tick st;
        search same rest
    | equation :: rest ->
        Term.tick st;
        let depth = st.depth in
        let solved =
          try
            match
              (Eval.force st equation.Term.left, Eval.force st equation.right)
            with
            | Term.VFlex (meta, left), Term.VFlex (other, right)
              when meta = other ->
                Unify_intersection.intersect st equation.level meta left right
            | Term.VFlex (meta, spine), value | value, Term.VFlex (meta, spine)
              ->
                candidate same equation.level meta spine value
            | _ -> false
          with Exit | Term.Mismatch ->
            st.depth <- depth;
            false
        in
        solved || search same rest
  in
  search same st.postponed [@nontail]
