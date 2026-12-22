(* A projection in the hole's own spine stops neutral pruning. With
   rewriting disabled, a constructor argument cannot become neutral
   either. Test raw operands before reading back the proposed solution. *)
let rec blocks_pruning st = function
  | [] -> false
  | (Term.EProj _ | Term.EApp { Term.operand_raw = Term.VCon _ }) :: _ -> true
  | _ :: rest ->
      Term.tick st;
      blocks_pruning st rest

(* Recover the neutral prefix of [λ x y → F i x y] for pruning. The
   spine is reversed. Require each fresh variable exactly in its final
   argument position, with only older variables in the retained prefix. *)
let eta_prefix st level value =
  let rec older = function
    | [] -> true
    | Term.EApp operand :: rest -> (
        Term.tick st;
        match Eval.force st (Eval.force_operand st operand) with
        | Term.VRigid (slot, []) when slot < level -> older rest
        | _ -> false)
    | Term.EProj _ :: _ -> false
  in
  let rec projected = function
    | Term.EProj _ :: _ -> true
    | Term.EApp _ :: rest ->
        Term.tick st;
        projected rest
    | [] -> false
  in
  let rec drop scope spine =
    if scope = level then Some spine
    else
      match spine with
      | Term.EApp operand :: rest -> (
          Term.tick st;
          match Eval.force st (Eval.force_operand st operand) with
          | Term.VRigid (slot, []) when slot = scope - 1 -> drop slot rest
          | _ -> None)
      | _ -> None
  in
  let rec peel scope = function
    | Term.VLam (binder, body) when not (binder.irrelevant || binder.erased) ->
        Term.tick st;
        let result = Eval.instantiate st body (Term.VRigid (scope, [])) in
        peel (scope + 1) (Eval.force st result)
    (* In [fun x -> (r args).f i x], the receiver or i may use x.
       Inspect the whole prefix before moving it outside the lambda. *)
    | Term.VRigid (head, spine) when head < level -> (
        match drop scope spine with
        | Some rest when projected rest ->
            let prefix = Term.VRigid (head, rest) in
            if Term.free_in_prefix (scope - level) (Eval.quote st scope prefix)
            then value
            else prefix
        | _ -> value)
    | Term.VDef (head, spine) -> (
        match drop scope spine with
        | Some rest when older rest -> Term.VDef (head, rest)
        | _ -> value)
    | Term.VBlocked (head, spine, blocker) when blocker = Term.rigid -> (
        match drop scope spine with
        | Some rest when older rest -> (
            let arguments =
              List.rev_map
                (function
                  | Term.EApp operand -> Eval.force_operand st operand
                  | Term.EProj _ -> assert false)
                rest
            in
            match Eval.force st (Eval.apply_global st head arguments) with
            | Term.VBlocked (id, _, reason) as prefix
              when head = id && reason = Term.rigid ->
                prefix
            | _ -> value)
        | _ -> value)
    | _ -> value
  in
  peel level value

(* [(r i).relation._≈_] has a rigid receiver. Do not descend into
   that receiver when restricting the arguments of the outer family. *)
let projected_receiver st lookup = function
  | [ Term.EProj (field, id); Term.EApp index ] -> (
      match lookup id with
      | Some (data, position) when position = field -> (
          match Term.global st data with
          | { Term.definition = Term.Datatype info; sealed = false; _ }
            when info.record && info.defined && field >= 0
                 && field < Array.length info.projections
                 && info.projections.(field) = id
                 && (not (Term.irrelevant_field info field))
                 && not (Term.global st id).sealed -> (
              Term.tick st;
              match Eval.force st (Eval.force_operand st index) with
              | Term.VRigid (_, []) -> true
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A rewrite rule can discard an argument whose metavariable would
   otherwise need pruning. A clash of opaque heads on a unary path
   survives every instantiation. Keep all other cases conservative. *)
let rigid_application st head spine =
  let opaque id =
    id >= 0
    && (Term.global st id).Term.definition = Term.Axiom
    && Term.rewrite_rules_for st id = []
  in
  let rec clash patterns spine =
    Term.tick st;
    match (patterns, spine) with
    | [ Term.Rewrite_application (expected, nested) ], [ Term.EApp operand ]
      when opaque expected -> (
        match Eval.force st (Eval.force_operand st operand) with
        | Term.VDef (actual, arguments) when opaque actual ->
            actual <> expected || clash nested arguments
        | _ -> false)
    | _ -> false
  in
  List.for_all
    (fun rule -> clash rule.Term.patterns spine)
    (Term.rewrite_rules_for st head)

(* In a sealed signature a saturated type former cannot discard an
   argument while we infer an outer domain. Only follow its own blocker.
   A call waiting on a different function may reduce after the match. *)
let sealed_family st id arguments blocker =
  id >= 0
  && blocker = Term.undefined id
  && id < st.Term.scope.completed_globals
  && st.operand_capture = None
  && (not (Eval.rewriting_active st))
  &&
  match Term.global st id with
  | {
   sealed = true;
   definition = Term.Function { tree = None; builtin = None; _ };
   type_;
   _;
  } ->
      let rec relevant fuel args term =
        Term.tick st;
        match (args, term) with
        | [], Term.Sort (Term.Universe _) -> true
        | Term.EApp _ :: rest, Term.Pi (binder, _, body)
          when fuel > 0 && not (binder.irrelevant || binder.erased) ->
            relevant (fuel - 1) rest body
        | _ -> false
      in
      arguments <> [] && relevant 32 arguments type_
  | _ -> false

(* After pruning, [?F B g (g i) = B (g i)] still mentions the fresh
   variable [i], unavailable to the solution. Pass the entire neutral
   application through the last parameter. The carrier map may itself
   be the first projection of a captured pair. *)
let at_image st level meta spine value (install @ local) =
  match (spine, value) with
  | ( [ Term.EApp x; Term.EApp b; Term.EApp a ],
      Term.VRigid (family, [ Term.EApp y ]) )
    when st.Term.faces.path < 0 && st.operand_capture = None
         && st.preserved_meta_scopes = []
         && not (st.metas.(meta).kept || Eval.rewriting_active st) -> (
      let force arg = Eval.force st (Eval.force_operand st arg) in
      match (force a, force b, force x, force y) with
      | ( Term.VRigid (first, []),
          Term.VRigid (second, []),
          Term.VRigid (g, Term.EApp i :: left),
          Term.VRigid (h, Term.EApp j :: right) )
        when first >= 0 && second >= 0 && first <> second && g = h
             && ((family = first && g = second)
                || (family = second && g = first))
             &&
             match (left, right) with
             | [], [] -> true
             | [ Term.EProj (0, p) ], [ Term.EProj (0, q) ] -> p = q
             | _ -> false -> (
          match (force i, force j) with
          | Term.VRigid (u, []), Term.VRigid (v, [])
            when u = v && u > max first second && u < level ->
              let slot = if family = first then 2 else 1 in
              install st meta 3 (Term.App (Term.Var slot, Term.Var 0))
          | _ -> false)
      | _ -> false)
  | _ -> false

(* The split can inspect the field before postponed equations run
   again. Visit only the new head produced by the pruning just done. *)
let after_prune st level meta spine value fresh (install @ local) =
  match value with
  | Term.VRigid (_, [ Term.EApp _ ])
    when Term.meta_count st > fresh
         && Term.meta_solved st meta
         && not st.Term.metas.(meta).kept -> (
      match Eval.force st (Term.VFlex (meta, spine)) with
      | Term.VFlex (next, args)
        when next = fresh
             && Term.meta_birth st next = Term.meta_birth st meta
             && not (Term.meta_frozen st next) ->
          ignore (at_image st level next args value install)
      | _ -> ())
  | _ -> ()

let rigid_constructor st id =
  let info = Term.datatype_info st (Term.constructor_info st id).datatype in
  (not info.record) && Term.rewrite_rules_for st id = []

(* A neutral argument can contain an index that occurs in a partially
   applied map but vanishes when we compare its images at a fresh point.
   Inspect only a visible clause with one binder left and no split. *)
let pruning_image st level meta value =
  let rec one_argument tree args =
    Term.tick st;
    match (tree, args) with
    | Term.Bind (Term.Body _), [] -> true
    | Term.Bind tree, Term.EApp _ :: rest -> one_argument tree rest
    | _ -> false
  in
  let visible_map id args =
    match Term.global st id with
    | {
     sealed = false;
     definition = Term.Function { tree = Some tree; builtin = None; _ };
     _;
    } ->
        one_argument tree args
    | _ -> false
  in
  match value with
  | Term.VDef (id, args)
    when id >= 0
         && (not (Term.meta_solved st meta))
         && (not st.Term.metas.(meta).frozen)
         && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && visible_map id args -> (
      let point = Term.VRigid (level, []) in
      match Eval.force st (Eval.apply st value point) with
      | Term.VBlocked (_, _, blocker) as image when blocker = Term.rigid ->
          Some (point, image)
      | _ -> None)
  | _ -> None

(* A solution is closed. If its actual arguments and the rest of
   the spine are all variables already used by the retained constructor
   field, none of them can be outside that support. Leave the equation
   to conversion without normalizing the proof inside the solution. *)
let covered_input ~contains (st : Term.t) level spine value =
  match (spine, value) with
  | ( Term.EApp { Term.operand_raw = Term.VFlex (id, (_ :: _ as args)) } :: rest,
      Term.VCon
        (_, [ { Term.operand_raw = Term.VCall (fn, _, Term.VPending _) } ]) )
    when fn >= 0
         && fn < st.Term.scope.completed_globals
         && st.call_inference = Term.Unique
         && st.retain_calls && st.faces.path < 0
         && (not (st.scope.reading_line || st.scope.reading_endpoint))
         && Term.meta_solved st id ->
      let mentioned =
        Rename.free_variables level (Eval.quote_let st level value)
      in
      let rec covered = function
        | [] -> true
        | Term.EApp { Term.operand_raw = Term.VRigid (x, []) } :: xs ->
            Term.tick st;
            contains st x mentioned && covered xs
        | _ -> false
      in
      covered args && covered rest
  | _ -> false

let needs_pruning ~contains st level spine value =
  st.Term.operand_capture <> None
  || Eval.rewriting_active st
  || not
       (blocks_pruning st spine || covered_input ~contains st level spine value)

(* An equation [?F Γ (q x) (q y) = f (?s Γ x y)] can duplicate the
   arguments of a postulate throughout a solved proof. Keep completed
   names when reading the support of the right-hand side. This can only
   keep additional arguments, never justify dropping a new one. *)
let pruning_variables st level spine value =
  let quote =
    match (spine, value) with
    (* A retained map can occur both as a non-variable input and
       as the last index of the target. Keep its original arguments
       when computing support, even if its body drops some of them. *)
    | ( Term.EApp { operand_raw = Term.VCall (i, _ :: _, _) } :: _,
        Term.VDef
          ( r,
            [
              Term.EApp { operand_raw = Term.VCall (j, _ :: _, _) };
              Term.EApp _;
              Term.EApp _;
              Term.EApp _;
            ] ) )
      when i = j && i >= 0
           && i < st.Term.scope.completed_globals
           && r >= 0
           && r < st.scope.completed_globals
           && st.call_inference = Term.Lossy
           && st.faces.path < 0 && st.retain_calls
           && (not (st.scope.reading_line || st.scope.reading_endpoint))
           && st.operand_capture = None
           && (not (Eval.rewriting_active st))
           &&
           match (Term.global st r).definition with
           | Term.Datatype { indices = 2; defined = true; record = false; _ } ->
               true
           | _ -> false ->
        Eval.quote_signature
    | ( Term.EApp { Term.operand_raw = Term.VCall (i, _ :: _, Term.VDef (a, _)) }
        :: Term.EApp
             { Term.operand_raw = Term.VCall (j, _ :: _, Term.VDef (b, _)) }
        :: _,
        Term.VRigid
          (_, [ Term.EApp { Term.operand_raw = Term.VFlex (id, _ :: _) } ]) )
      when i = j && i >= 0
           && i < st.Term.scope.completed_globals
           && a = b && a >= 0
           && (Term.global st a).definition = Term.Axiom
           && st.call_inference = Term.Unique
           && st.faces.path < 0
           && (not (st.scope.reading_line || st.scope.reading_endpoint))
           && Term.meta_solved st id ->
        Eval.quote_let
    | _ -> Eval.quote
  in
  Rename.free_variables level (quote st level value)

(* In [?F Γ (g x) = (u Γ (g x) , v Γ (g x))], expanding the
   arguments to both maps can duplicate a complete proof. Check that
   each field is applied to the very same rigid image. *)
let mapped_pair spine fields =
  let at g x = function
    | Term.EApp
        {
          Term.operand_raw =
            Term.VRigid
              (f, [ Term.EApp { Term.operand_raw = Term.VRigid (y, []) } ]);
        }
      :: _ ->
        f = g && x = y
    | _ -> false
  in
  match (spine, fields) with
  | ( Term.EApp
        {
          Term.operand_raw =
            Term.VRigid
              (g, [ Term.EApp { Term.operand_raw = Term.VRigid (x, []) } ]);
        }
      :: _,
      [
        { Term.operand_raw = Term.VCall (_, left, Term.VDef _) };
        { Term.operand_raw = Term.VCall (_, right, Term.VCon (_, _ :: _)) };
      ] ) ->
      at g x left && at g x right
  | _ -> false

(* A projected function can supply both fields to a blocked proof.
   Retain its completed arguments under the same opaque blocker. *)
let rigid_quote st spine value =
  match value with
  (* A retained call can expose the same rigid head as another
     argument. Keep completed names in the support of the rigid
     result before deciding which of those inputs to drop. *)
  | Term.VRigid (_, _ :: _)
    when st.Term.call_inference = Term.Unique
         && st.faces.path < 0 && st.retain_calls
         && (not (st.scope.reading_line || st.scope.reading_endpoint))
         &&
         match spine with
         | Term.EApp
             { Term.operand_raw = Term.VCall (id, _ :: _, Term.VRigid _) }
           :: _ ->
             id >= 0 && id < st.scope.completed_globals
         | _ -> false ->
      Eval.quote_let
  | Term.VPi _
    when st.Term.call_inference = Term.Lossy
         && st.faces.path < 0 && st.operand_capture = None
         && not (Eval.rewriting_active st) ->
      Eval.quote_signature
  | Term.VCon (id, ([ _; _ ] as fields))
    when Term.eta_record st (Term.constructor_info st id).datatype ->
      if
        st.Term.call_inference = Term.Unique
        && st.faces.path < 0
        && (not (st.scope.reading_line || st.scope.reading_endpoint))
        && mapped_pair spine fields
      then Eval.quote_let
      else Eval.quote_signature
  (* A completed call may itself project a function from an opaque
     record. Read the supplied arguments when the same projection
     remains blocked after application to the rigid spine head. *)
  | Term.VBlocked
      ( projection,
        Term.EApp { Term.operand_raw = Term.VRigid (i, [ Term.EApp _ ]) }
        :: Term.EApp
             {
               Term.operand_raw =
                 Term.VCall (id, _ :: _, Term.VBlocked (inner, _, blocker));
             }
        :: _,
        outer )
    when projection = inner && blocker = outer && Term.is_undefined outer
         && st.Term.call_inference = Term.Unique
         && st.faces.path < 0 && st.retain_calls
         && (not (st.scope.reading_line || st.scope.reading_endpoint))
         && id >= 0
         && id < st.scope.completed_globals
         && projection >= 0
         && projection < st.scope.completed_globals
         && (Term.global st projection).projection_status
            = Term.Projection_candidate
         &&
         match spine with
         | Term.EApp { Term.operand_raw = Term.VRigid (j, [ Term.EApp _ ]) }
           :: _ ->
             i = j
         | _ -> false ->
      Eval.quote_let
  | Term.VBlocked
      ( _,
        Term.EApp { Term.operand_raw = Term.VCall (_, _, Term.VRigid _) }
        :: Term.EApp { Term.operand_raw = Term.VBlocked (_, _, inner) }
        :: _,
        outer )
    when inner = outer && Term.is_undefined outer
         && st.Term.call_inference = Term.Unique
         && st.faces.path < 0
         && not (st.scope.reading_line || st.scope.reading_endpoint) ->
      let rec fields = function
        | Term.EApp { Term.operand_raw = Term.VRigid (_, []) } :: rest ->
            Term.tick st;
            fields rest
        | Term.EApp
            {
              Term.operand_raw =
                Term.VRigid (i, [ Term.EProj (1, _); Term.EApp x ]);
            }
          :: Term.EApp
               {
                 Term.operand_raw =
                   Term.VRigid (j, [ Term.EProj (0, _); Term.EApp y ]);
               }
          :: _
          when i = j -> (
            match (x.Term.operand_raw, y.Term.operand_raw) with
            | Term.VRigid (a, []), Term.VRigid (b, []) when a = b ->
                Eval.quote_let
            | _ -> Eval.quote)
        | _ -> Eval.quote
      in
      fields spine
  | _ -> Eval.quote

(* Keep the parameters of the calls in a pair while the application is not
   a pattern. If dropping the inputs that the expanded pair does not use
   makes it a pattern, drop them and let the equation solve. *)
let pruned_support ~contains st level spine value =
  let support quote = Rename.free_variables level (quote st level value) in
  let retained = support (rigid_quote st spine value) in
  let rec pattern support seen = function
    | [] -> true
    | Term.EApp argument :: rest -> (
        Term.tick st;
        match Eval.force st (Eval.force_operand st argument) with
        | Term.VRigid (x, eliminations) ->
            if contains st x support then
              eliminations = []
              && (not (contains st x seen))
              && pattern support (x :: seen) rest
            else pattern support seen rest
        | _ -> false)
    | Term.EProj _ :: _ -> false
  in
  match value with
  | Term.VCon (_, [ _; _ ])
    when st.Term.call_inference = Term.Lossy && not (pattern retained [] spine)
    ->
      let expanded = support Eval.quote in
      if pattern expanded [] spine then expanded else retained
  | _ -> retained

(* A rigid call that splits an eta pair retains its argument. If the
   first field is already in scope, the dependency on an extra local
   can only come from the second field. Follow a nested pair under the
   same conditions, retaining the ordinary occurs and assignment checks. *)
let rigid_pair ~projected st value id fields (allowed @ local) =
  let rec relevant skip ty =
    Term.tick st;
    match ty with
    | Term.Pi (_, _, body) when skip > 0 -> relevant (skip - 1) body
    | Term.Pi (a, _, Term.Pi (b, _, _)) ->
        not (a.irrelevant || a.erased || b.irrelevant || b.erased)
    | _ -> false
  in
  let visible head =
    match Term.global st head with
    | {
     Term.sealed = false;
     definition = Term.Function { tree = Some _; builtin = None; _ };
     type_ = Term.Pi (b, _, Term.Def result);
     _;
    }
      when result >= 0 -> (
        (not (b.irrelevant || b.erased))
        &&
        match Term.global st result with
        | { Term.sealed = false; definition = Term.Datatype data; _ } ->
            data.defined && not data.record
        | _ -> false)
    | _ -> false
  in
  let force arg = Eval.force st (Eval.force_operand st arg) in
  (* The projection lookup in [restrict_datatype_arguments] identifies
     the field. Require both its remaining arguments to be relevant and
     its result to be a universe, even when the record has eta. *)
  let family id =
    let rec telescope fuel = function
      | Term.Pi (a, _, Term.Pi (b, _, Term.Sort (Term.Universe _))) ->
          not (a.irrelevant || a.erased || b.irrelevant || b.erased)
      | Term.Pi (_, _, body) when fuel > 0 ->
          Term.tick st;
          telescope (fuel - 1) body
      | _ -> false
    in
    let field = Term.global st id in
    (not field.sealed) && telescope 32 field.type_
  in
  let retained = function
    | Term.VBlocked (head, [ Term.EApp operand ], blocker)
      when blocker = Term.rigid && head >= 0 && visible head ->
        Some operand
    | Term.VRigid (head, [ Term.EApp operand; Term.EApp _; Term.EProj (_, p) ])
      when projected && allowed head && st.Term.faces.path < 0 && family p ->
        Some operand
    | _ -> None
  in
  match (retained value, fields) with
  | Some operand, [ second; first ]
    when st.Term.operand_capture = None && not (Eval.rewriting_active st) -> (
      let constructor = Term.constructor_info st id in
      let info = Term.datatype_info st constructor.datatype in
      info.defined && info.record && info.eta && info.indices = 0
      && info.parameters = constructor.parameters
      && constructor.fields = 2
      && Array.length info.projections = 2
      && Array.length info.constructors = 1
      && info.constructors.(0) = id
      && (not (Term.irrelevant_field info 0 || Term.irrelevant_field info 1))
      && (not
            ((Term.global st id).sealed
           || (Term.global st constructor.datatype).sealed))
      && Term.rewrite_rules_for st id = []
      && relevant constructor.parameters (Term.global st id).type_
      && (match force operand with
         | Term.VCon (root, [ _; _ ]) -> root = id
         | _ -> false)
      && (match force first with
         | Term.VRigid (slot, []) -> allowed slot
         | Term.VLit (Term.Nat _) | Term.VCon (_, []) -> true
         | _ -> false)
      &&
      match force second with
      | Term.VFlex _ -> true
      | Term.VCon (nested, [ _; _ ]) -> nested = id
      | _ -> false)
  | _ -> false

let eta_pair projection st first =
  match projection first with
  | Some (data, 0) when Term.eta_record st data ->
      let info = Term.datatype_info st data in
      if
        info.Term.defined
        && Array.length info.projections = 2
        && info.projections.(0) = first
        && not (Term.irrelevant_field info 0 || Term.irrelevant_field info 1)
      then Some info
      else None
  | _ -> None

(* If one side of an eta pair is copied, the other can be extended
   by a constructor over the original sibling. Require an ordinary
   indexed extension with rigid indices and a fully applied payload.
   Assignment still inverts the complete spine and both equations retry. *)
let paired_fields st level first second x y =
  let force op = Eval.force st (Eval.force_operand st op) in
  let plain op =
    match force op with
    | Term.VRigid (i, []) -> i >= 0 && i < level
    | _ -> false
  in
  let visible id fields =
    let ctor = Term.constructor_info st id in
    let rec check skip fields ty =
      Term.tick st;
      match (ty, fields) with
      | _, [] -> true
      | Term.Pi (_, _, body), _ when skip > 0 -> check (skip - 1) fields body
      | Term.Pi (b, _, body), _ :: rest ->
          (not (b.erased || b.irrelevant)) && check 0 rest body
      | _ -> false
    in
    ctor.parameters <= 32 && ctor.fields <= 8
    && List.compare_length_with fields ctor.fields = 0
    && (not (Term.global st id).Term.sealed)
    && (not (Term.global st ctor.datatype).Term.sealed)
    && (Term.datatype_info st ctor.datatype).defined && rigid_constructor st id
    && check ctor.parameters fields (Term.global st id).type_
  in
  match (x, y) with
  | Term.VRigid (_, []), Term.VRigid (_, []) -> true
  | ( Term.VRigid (source, [ Term.EProj (0, p) ]),
      Term.VCon (id, ([ payload; receiver; index ] as fields)) )
    when source >= 0 && source < level && p = first
         && st.Term.operand_capture = None
         && (not (Eval.rewriting_active st))
         && visible id fields -> (
      match (force receiver, force payload) with
      | Term.VRigid (slot, [ Term.EProj (1, q) ]), Term.VCon (nested, args)
        when source = slot && q = second && args <> [] ->
          plain index && visible nested args && List.for_all plain args
      | _ -> false)
  | _ -> false

(* [?m p.fst p.snd.fst p.snd.snd = wrap p]. Rebuild just the
   receiver of this unary constructor. The ordinary pattern inverse
   must account for the entire spine, including any earlier arguments. *)
let nested_pair projection st level spine wrapper arg =
  match (spine, arg.Term.operand_raw) with
  | ( Term.EApp last :: Term.EApp middle :: Term.EApp first :: _,
      Term.VRigid (x, []) )
    when x >= 0 && x < level
         && st.Term.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      match (first.operand_raw, middle.operand_raw, last.operand_raw) with
      | ( Term.VRigid (a, [ Term.EProj (0, fst) ]),
          Term.VRigid (b, [ Term.EProj (0, inner); Term.EProj (1, snd) ]),
          Term.VRigid (c, [ Term.EProj (1, other); Term.EProj (1, tail) ]) )
        when a = x && b = x && c = x && snd = tail
             && (Term.constructor_info st wrapper).fields = 1 -> (
          match (eta_pair projection st fst, eta_pair projection st inner) with
          | Some outer, Some nested
            when outer.projections.(1) = snd && nested.projections.(1) = other
            ->
              let make info a b =
                {
                  Term.operand_raw =
                    Term.VCon (info.Term.constructors.(0), [ b; a ]);
                }
              in
              let expanded = make outer first (make nested middle last) in
              Some (Term.VCon (wrapper, [ expanded ]))
          | _ -> None)
      | _ -> None)
  | _ -> None
