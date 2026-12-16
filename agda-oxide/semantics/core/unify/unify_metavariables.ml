module Spines = Unify_spines
module Variance = Unify_variance

let set_solution st meta value =
  let cell = st.Term.metas.(meta) in
  (match st.solution_trail with
  | None -> ()
  | Some trail -> st.solution_trail <- Some ((meta, cell.Term.solution) :: trail));
  cell.solution <- Some value;
  st.solved <- st.solved + 1

let rec contains st variable (heads @ local) =
  match heads with
  | [] -> false
  | head :: rest ->
      Term.tick st;
      head = variable || contains st variable rest

type argument_heads =
  | Variables of int * int list * bool
  | Rigidly_blocked_argument
  | Unsupported_argument

(* Prepending the heads puts the outermost argument first. *)
let rec argument_heads st (heads @ local) arity pattern spine @ local =
  match spine with
  | [] -> exclave_ Variables (arity, heads, pattern)
  | Term.EApp argument :: rest -> (
      let argument = Eval.force_operand st argument in
      Term.tick st;
      match Eval.force st argument with
      | Term.VRigid (variable, eliminations) ->
          let pattern =
            pattern && eliminations = [] && not (contains st variable heads)
          in
          exclave_
          argument_heads st (variable :: heads) (arity + 1) pattern rest
      | Term.VBlocked (_, _, blocker) when blocker = Term.rigid ->
          Rigidly_blocked_argument
      | _ -> Unsupported_argument)
  | Term.EProj _ :: _ -> Unsupported_argument

(* One binder for every lambda of a solution: solutions are retained. *)
let solution_binder = Term.explicit "x"

let install st meta domain body =
  let rec wrap count term =
    if count = 0 then term
    else wrap (count - 1) (Term.Lam (solution_binder, term))
  in
  set_solution st meta (Eval.eval st [] (wrap domain body));
  true

(* A generalizable variable is an explicit parameter of the eventual
   signature. Return its unique occurrence in an otherwise non-pattern
   spine. Once frozen, the result may select fields of that parameter.
   Rebuild the reversed projections from the slot outward. An application
   would need a separate scope check for its argument. *)
let project_kept_argument st meta spine = function
  | Term.VFlex (parameter, projections)
    when parameter < meta && st.Term.metas.(parameter).Term.kept
         && (projections = [] || st.metas.(parameter).Term.frozen)
         && not st.metas.(meta).Term.kept ->
      let rec select slot = function
        | [] -> Term.Var slot
        | Term.EApp _ :: _ -> raise Exit
        | Term.EProj (field, projection) :: rest ->
            Term.tick st;
            Term.enter st;
            let record = select slot rest in
            st.depth <- st.depth - 1;
            Term.Proj (record, field, projection)
      in
      let rec find arity position = function
        | [] -> (
            match position with
            | Null -> false
            | This slot -> install st meta arity (select slot projections))
        | Term.EApp { Term.operand_raw = Term.VFlex (argument, []) } :: rest
          when argument = parameter -> (
            Term.tick st;
            match position with
            | Null -> find (arity + 1) (This arity) rest
            | This _ -> false)
        | Term.EApp _ :: rest ->
            Term.tick st;
            find (arity + 1) position rest
        | Term.EProj _ :: _ -> false
      in
      find 0 Null (Eval.observed_spine st spine)
  | _ -> false

(* On a fresh interval i, [F Γ (~ i) = A] determines a constant line
   when A depends only on the prefix Γ. Leave i out of the inverse,
   including in the level, family and endpoints of a path type. *)
let constant_reversed_line st level meta spine value =
  let eligible = function
    | Term.VRigid (_, []) -> true
    | Term.VDef (p, [ _; _; _; _ ]) -> p >= 0 && p = st.Term.faces.path
    | _ -> false
  in
  match spine with
  | Term.EApp argument :: rest
    when eligible value
         && (not st.Term.metas.(meta).kept)
         && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      match Eval.force st (Eval.force_operand st argument) with
      | Term.VDef (neg, [ Term.EApp point ])
        when neg >= 0 && neg < st.global_count -> (
          let prefix = Eval.observed_spine st rest in
          match
            ( st.globals.(neg).definition,
              Eval.force st (Eval.force_operand st point),
              prefix )
          with
          | ( Term.Primitive (Term.Interval_negation _),
              Term.VRigid (i, []),
              Term.EApp { operand_raw = Term.VRigid (last, []) } :: _ )
            when i = level - 1 && last < i && last >= 0 ->
              Term.charge st (last + 1);
              if not (Rename.full_context (last + 1) prefix) then false
              else
                let rec identity k @ local =
                  if k < 0 then [] else exclave_ (k, k) :: identity (k - 1)
                in
                install st meta (last + 2)
                  (Rename.rename st meta (last + 2) level (identity last) value)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Solve [meta spine := value] when the spine is a pattern and the value stays
   within the metavariable's scope. *)
let assign st level meta spine value =
  if st.Term.metas.(meta).Term.frozen then false
  else
    let depth = st.depth in
    try
      if Rename.full_context level (Eval.observed_spine st spine) then
        let body =
          match Eval.quote_full_solution st meta level value with
          | This body -> body
          | Null -> Rename.rename_full st meta level value
        in
        install st meta level body
      else
        match Rename.rename_pattern st meta level spine value with
        | None ->
            project_kept_argument st meta spine value
            || constant_reversed_line st level meta spine value
        | Some { Rename.arity; Rename.body } -> install st meta arity body
    with Exit ->
      st.depth <- depth;
      false

let narrow :
    'a.
    Term.t ->
    int ->
    int ->
    'a list @ local ->
    ('a @ local -> bool) @ local ->
    unit =
 fun st meta arity arguments keep ->
  let rec drops (arguments @ local) =
    match arguments with
    | [] -> false
    | argument :: rest -> (not (keep argument)) || drops rest
  in
  if (not (contains st meta st.Term.preserved_meta_scopes)) && drops arguments
  then (
    let origin = st.origin in
    st.origin <- st.metas.(meta).Term.origin;
    let original = st.metas.(meta) in
    let restricted = Term.fresh_meta_born st original.Term.birth in
    (if original.default_level_arity >= 0 then
       let rec retained count (arguments @ local) =
         match arguments with
         | [] -> count
         | argument :: rest ->
             retained (if keep argument then count + 1 else count) rest
       in
       Term.mark_default_level st restricted (retained 0 arguments));
    (* The new head still represents the same evidence obligation.
       Assignment must use only the arguments retained below. *)
    if st.metas.(meta).Term.irrelevant_goal then
      Term.mark_irrelevant_goal st restricted;
    st.origin <- origin;
    let rec apply body index (arguments @ local) =
      match arguments with
      | [] -> body
      | argument :: rest ->
          let body =
            if keep argument then Term.App (body, Term.Var index) else body
          in
          apply body (index - 1) rest
    in
    let body = apply (Term.Meta restricted) (arity - 1) arguments in
    ignore (install st meta arity body))

(* A neutral argument cannot be inspected by pattern matching: a call to
   clauses stuck for good, a postulate or datatype application, a function
   type, or a sort. It may be dropped if a variable absent from the
   right-hand side occurs definitely rigidly in it. Abort pruning on a
   matchable argument, as upstream [prune] and [hasBadRigid] do. Only an
   application of clauses counts as finally stuck: upstream binds the
   natural number builtins such as [_+_] as primitives, and a stuck
   primitive is treated as matchable. *)
let clause_neutral st head =
  match (Term.global st head).Term.definition with
  | Term.Function { Term.builtin = None; _ } -> true
  | _ -> false

(* A type [D (E (?A Γ x))] with rigid datatypes [D] and [E] cannot agree
   with [?T Γ] until its flexible argument no longer needs [x]. Follow
   rigid datatypes, postulates, variables, function types, sorts, level
   maxima, non-record constructors and open lambdas inside them. A clause
   application blocked on a rigid variable stays neutral. The same holds
   for addition and multiplication stuck on a variable: the literal fast
   path needs two numerals. A pending match or rewrite can still discard
   arguments. Upstream prunes
   the same metavariables in its occurs check, so [?B Γ = Set (?l Γ A)]
   makes [?l] independent of [A],
   and [?T Γ = ?A Γ x → C] makes [?A] independent of [x]. *)
let restrict_datatype_arguments ?projection st level meta spine value =
  (* Only applications outside the projection are rigid arguments.
     A projection can discard an argument of the record producer. *)
  (* A projected family on a rigid variable also has a rigid head
     without record eta. Only follow its own relevant arguments, after
     the record parameters and receiver, all the way to the universe.
     No reconstruction or comparison of the record is required. *)
  let applied_family data parameters id count =
    let rec telescope skip remaining term =
      Term.tick st;
      match term with
      | Term.Pi (_, _, body) when skip > 0 ->
          telescope (skip - 1) remaining body
      | Term.Pi (binder, _, body)
        when remaining > 0 && not (binder.Term.irrelevant || binder.erased) ->
          telescope 0 (remaining - 1) body
      | Term.Sort (Term.Universe _) -> skip = 0 && remaining = 0
      | _ -> false
    in
    count > 0
    && (not (Eval.rewriting_active st))
    && (not (Term.global st data).Term.sealed)
    && (not (Term.global st id).Term.sealed)
    && telescope (parameters + 1) count (Term.global st id).Term.type_
  in
  let rec rigid_arguments count = function
    | [] -> true
    | Term.EApp _ :: rest -> rigid_arguments (count + 1) rest
    | [ Term.EProj (field, id) ] -> (
        match projection with
        | None -> false
        | Some lookup -> (
            match lookup id with
            | Some (data, index) when field = index -> (
                match (Term.global st data).Term.definition with
                | Term.Datatype
                    ({ Term.record = true; Term.defined = true; _ } as info) ->
                    field >= 0
                    && field < Array.length info.Term.projections
                    && info.projections.(field) = id
                    && (not (Term.irrelevant_field info field))
                    && (info.eta || applied_family data info.parameters id count)
                | _ -> false)
            | _ -> false))
    | Term.EProj _ :: _ -> false
  in
  let rigid_head id =
    match (Term.global st id).Term.definition with
    | Term.Datatype _ -> true
    (* A rewrite rule can erase an argument once its pattern matches. *)
    | Term.Axiom -> Term.rewrite_rules_for st id = []
    | _ -> false
  in
  let rigid_constructor id =
    let info =
      Term.datatype_info st (Term.constructor_info st id).Term.datatype
    in
    (not info.Term.record) && Term.rewrite_rules_for st id = []
  in
  let neutral id arguments blocker =
    blocker = Term.rigid
    && (clause_neutral st id
       ||
       match ((Term.global st id).Term.definition, arguments) with
       | ( Term.Function
             { Term.builtin = Some (Term.Nat_plus | Term.Nat_times); _ },
           [ Term.EApp _; Term.EApp left ] ) -> (
           let left = Eval.force_operand st left in
           match Eval.force st left with
           | Term.VRigid (_, []) -> true
           | _ -> false)
       | _ -> false)
    && Term.rewrite_rules_for st id = []
    && List.for_all
         (function Term.EApp _ -> true | Term.EProj _ -> false)
         arguments
    && Variance.nonvariant_arguments st id = 0
  in
  let rigid_type =
    match value with
    | Term.VDef (id, arguments) ->
        rigid_head id
        && List.for_all
             (function Term.EApp _ -> true | Term.EProj _ -> false)
             arguments
    | Term.VCon (id, _ :: _) -> rigid_constructor id
    | Term.VBlocked (id, arguments, blocker) -> neutral id arguments blocker
    | Term.VRigid (_, Term.EApp _ :: _) -> true
    (* The sort of [λ i → A i → Set _] compares [?p Γ] directly
       with [a ⊔ lsuc (?l Γ i)]. The level [a] is already in Γ.
       Drop just the last binder from [?l], leaving the endpoints
       to determine its value. Avoid pruning arbitrary level bounds. *)
    | Term.VLevel (0, [ (x, a); (y, b) ]) -> (
        match (Eval.force st x, a, Eval.force st y, b) with
        | Term.VRigid (local, []), 0, Term.VFlex (other, args), 1
        | Term.VFlex (other, args), 1, Term.VRigid (local, []), 0 ->
            other <> meta
            && Rename.full_context level (Eval.observed_spine st args)
            && Rename.full_context (level - 1) (Eval.observed_spine st spine)
            && local < level - 1
        | Term.VRigid (local, []), 1, Term.VFlex (other, args), 1
        | Term.VFlex (other, args), 1, Term.VRigid (local, []), 1 ->
            (* [?p Γ = lsuc (a ⊔ ?b Γ i)] also fixes a single universe.
               Generalization can move [i] past earlier arguments. Removing
               exactly that slot must recover the complete outer context. *)
            let rec extended size = function
              | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest ->
                  Term.tick st;
                  if i = level - 1 then Rename.full_context size rest
                  else size > 0 && i = size - 1 && extended (size - 1) rest
              | _ -> false
            in
            other <> meta
            && local < level - 1
            && Rename.full_context (level - 1) (Eval.observed_spine st spine)
            && extended (level - 1) (Eval.observed_spine st args)
        | _ -> false)
    | Term.VSort (Term.VUniverse _ | Term.VProposition _ | Term.VStrict _)
    | Term.VPi _ ->
        true
    | _ -> false
  in
  if
    (not rigid_type) || st.Term.metas.(meta).Term.frozen
    || Rename.full_context level (Eval.observed_spine st spine)
  then false
  else
    match argument_heads st [] 0 true spine with
    | Variables (_, allowed, true) ->
        let solved = st.solved in
        let rec restrict scope (allowed @ local) argument =
          Term.tick st;
          Term.enter st;
          (match Eval.force st argument with
          | Term.VFlex (other, spine)
            when other <> meta && not st.metas.(other).Term.frozen -> (
              match argument_heads st [] 0 true spine with
              | Variables (arity, heads, true) ->
                  narrow st other arity heads (stack_ fun head ->
                      contains st head allowed)
              | _ -> ())
          | Term.VDef (id, arguments) ->
              if rigid_head id then restrict_arguments scope allowed arguments
          | Term.VCon (id, fields) when rigid_constructor id ->
              restrict_fields scope allowed fields
          | Term.VBlocked (id, arguments, blocker) ->
              if neutral id arguments blocker then
                restrict_arguments scope allowed arguments
          | Term.VRigid (head, (Term.EApp _ :: _ as arguments)) ->
              (* [?g f x = f x (?z f x y)] forces [?z] to ignore [y]. *)
              if contains st head allowed && rigid_arguments 0 arguments then
                restrict_arguments scope allowed arguments
          | Term.VSort
              ( Term.VUniverse inner
              | Term.VProposition inner
              | Term.VStrict inner ) ->
              restrict scope allowed inner
          | Term.VLevel (_, atoms) -> restrict_atoms scope allowed atoms
          | Term.VLam (_, body) ->
              restrict (scope + 1)
                (stack_ (scope :: allowed))
                (Eval.instantiate st body (Term.VRigid (scope, [])))
          | Term.VPi (_, domain, body) ->
              restrict scope allowed domain;
              restrict (scope + 1)
                (stack_ (scope :: allowed))
                (Eval.instantiate st body (Term.VRigid (scope, [])))
          | _ -> ());
          st.depth <- st.depth - 1
        and restrict_fields scope (allowed @ local) = function
          | [] -> ()
          | field :: rest ->
              restrict scope allowed (Eval.force_operand st field);
              restrict_fields scope allowed rest
        and restrict_arguments scope (allowed @ local) = function
          | [] -> ()
          | Term.EApp argument :: rest ->
              let argument = Eval.force_operand st argument in
              restrict scope allowed argument;
              restrict_arguments scope allowed rest
          | Term.EProj _ :: _ -> ()
        and restrict_atoms scope (allowed @ local) = function
          | [] -> ()
          | (atom, _) :: rest ->
              restrict scope allowed atom;
              restrict_atoms scope allowed rest
        in
        restrict level allowed value;
        st.solved <> solved
    | _ -> false

let waits_on_guard st (equation : Term.postponed) =
  equation.Term.guarded
  && match Eval.force st equation.left with Term.VFlex _ -> true | _ -> false

let rec solve (engine : Spines.engine) st level meta spine value left right =
  if
    (not (assign st level meta spine value))
    && not
         (restrict_datatype_arguments st level meta spine value
         && assign st level meta spine value)
  then (
    prune st level meta spine value;
    engine.postpone st Spines.Solve level left right)

(* If every argument is headed by a rigid variable, a solution cannot
   inspect one with a pattern match. Drop arguments whose head is absent
   from the right-hand side. With [?g f y y = f y] and
   [?g f y (to x) = f (to x)], the latter drops the second argument; the
   former then becomes a pattern and solves the restricted metavariable. *)
and prune st level meta spine value =
  if not st.Term.metas.(meta).Term.frozen then
    match argument_heads st [] 0 true spine with
    | Variables (arity, arguments, false) ->
        let mentioned =
          Rename.free_variables level (Eval.quote st level value)
        in
        narrow st meta arity arguments (stack_ fun head ->
            contains st head mentioned)
        [@nontail]
    | Rigidly_blocked_argument | Unsupported_argument -> (
        (* The outermost projection makes the neutral argument collector
           stop before its first argument. No variable in the right-hand
           side can change that result. Leave the equation for retry. *)
        match spine with
        | Term.EProj _ :: _
          when st.operand_capture = None && not (Eval.rewriting_active st) ->
            ()
        | _ -> prune_neutral_arguments st level meta spine value)
    | Variables _ -> ()

(* Postulates and datatypes are neutral at every arity. *)
and type_former st head =
  match (Term.global st head).Term.definition with
  | Term.Axiom | Term.Datatype _ -> true
  | _ -> false

and rigid_outside st level mentioned value =
  (* Whether a variable outside the result occurs definitely rigidly.
     Bound variables of lambdas and function types never count. Arguments
     of a call blocked on a metavariable or on missing clauses may still
     disappear. An irrelevant argument is equal to every other value of
     its type, so its variables are not definitely rigid either. Upstream
     calls this [rigidVarsNotContainedIn]. *)
  let rec forbidden scope value =
    Term.tick st;
    Term.enter st;
    let found =
      match Eval.force st value with
      | Term.VCall _ | Term.VField_transport _ -> assert false
      | Term.VRigid (head, spine) ->
          (head < level && not (contains st head mentioned))
          || forbidden_spine scope spine
      | Term.VDef (head, _) when head = Term.erased -> false
      | Term.VDef (_, spine) -> forbidden_spine scope spine
      | Term.VBlocked (head, spine, blocker) ->
          (blocker = Term.rigid || sealed_blocker st head blocker)
          && forbidden_spine scope spine
      | Term.VCon (_, fields) ->
          List.exists
            (fun field ->
              let field = Eval.force_operand st field in
              forbidden scope field)
            fields
      | Term.VLam (_, body) -> under scope body
      | Term.VPi (_, domain, body) -> forbidden scope domain || under scope body
      | Term.VSort
          ( Term.VUniverse sort_level
          | Term.VProposition sort_level
          | Term.VStrict sort_level ) ->
          forbidden scope sort_level
      | Term.VLevel (_, atoms) ->
          List.exists (fun (atom, _) -> forbidden scope atom) atoms
      | Term.VSort
          ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
          | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
            )
      | Term.VLit _ | Term.VFlex _ ->
          false
    in
    st.Term.depth <- st.depth - 1;
    found
  and under scope body =
    forbidden (scope + 1) (Eval.instantiate st body (Term.VRigid (scope, [])))
  and forbidden_spine scope = function
    | [] -> false
    | Term.EApp argument :: rest ->
        let argument = Eval.force_operand st argument in
        forbidden scope argument || forbidden_spine scope rest
    | Term.EProj _ :: rest -> forbidden_spine scope rest
  in
  (* A neutral head contributes only its arguments. *)
  match value with
  | Term.VDef (head, spine) when head <> Term.erased ->
      forbidden_spine level spine
  | Term.VBlocked (head, spine, blocker)
    when blocker = Term.rigid || sealed_blocker st head blocker ->
      forbidden_spine level spine
  | _ -> forbidden level value

(* A clause can be stuck on a sealed call in its scrutinee. Follow
   the blocker recorded by evaluation, including under another such
   call. An ordinary forward declaration can still acquire clauses. *)
and sealed_blocker st head blocker =
  Term.is_undefined blocker && head >= 0
  && st.Term.operand_capture = None
  && (not (Eval.rewriting_active st))
  && clause_neutral st head
  &&
  let g = Term.global st (Term.undefined_function blocker) in
  g.Term.sealed
  &&
  match g.definition with
  | Term.Function { tree = None; builtin = None; _ } -> true
  | _ -> false

and prune_neutral_arguments st level meta spine value =
  let mentioned = Rename.free_variables level (Eval.quote st level value) in
  let rec collect (arguments @ local) arity spine @ local =
    match spine with
    | [] -> exclave_ Some (arity, arguments)
    | Term.EApp argument :: rest -> (
        let argument = Eval.force_operand st argument in
        Term.tick st;
        let argument =
          match Eval.force st argument with
          | Term.VDef (id, spine) as applied when Spines.path_application st id
            ->
              (* An interval application and subsequent projections
                 preserve the head of a path variable. For a blocked
                 call keep the actual interval argument. Never prune
                 through a matchable path constructor. *)
              let rec neutral = function
                | Term.EProj _ :: rest ->
                    Term.tick st;
                    neutral rest
                | [ Term.EApp point; Term.EApp path; _; _; _; _ ] as base -> (
                    let point = Eval.force_operand st point in
                    let path = Eval.force_operand st path in
                    match Eval.force st path with
                    | Term.VRigid _ as path -> path
                    | Term.VBlocked _ as path when base == spine ->
                        Eval.apply st path point
                    | _ -> applied)
                | _ -> applied
              in
              neutral spine
          | value -> value
        in
        let keep =
          match argument with
          | Term.VBlocked (id, eliminations, blocker)
            when blocker < Term.rigid && Spines.path_application st id ->
              let rec result = function
                | Term.EProj _ :: rest ->
                    Term.tick st;
                    result rest
                | [ Term.EApp point; Term.EApp path; _; _; _; _ ] -> (
                    let point = Eval.force_operand st point in
                    let path = Eval.force_operand st path in
                    (* A recursive or abstract path is neutral while its
                       clauses are unavailable. Reversing the interval
                       preserves the same rigid variable. The definition
                       may discard its ordinary arguments. *)
                    match Eval.force st path with
                    | Term.VBlocked (fn, _, wait)
                      when wait = blocker
                           && Term.undefined_function wait = fn
                           && clause_neutral st fn -> (
                        let point = Eval.force st point in
                        let coordinate =
                          match Eval.interval_view st point with
                          | Eval.Interval_complement inner ->
                              Eval.force st inner
                          | _ -> point
                        in
                        match coordinate with
                        | Term.VRigid (i, []) -> This (contains st i mentioned)
                        | _ -> Null)
                    | _ -> Null)
                | _ -> Null
              in
              result eliminations
          | Term.VRigid (head, _) -> This (contains st head mentioned)
          | Term.VBlocked (head, _, blocker)
            when (blocker = Term.rigid && clause_neutral st head)
                 || sealed_blocker st head blocker ->
              This (not (rigid_outside st level mentioned argument))
          | Term.VDef (head, _) when head <> Term.erased && type_former st head
            ->
              This (not (rigid_outside st level mentioned argument))
          | Term.VPi _ | Term.VSort _ ->
              This (not (rigid_outside st level mentioned argument))
          | _ -> Null
        in
        match keep with
        | This keep -> exclave_ collect (keep :: arguments) (arity + 1) rest
        | Null -> None)
    | Term.EProj _ :: _ -> None
  in
  match collect [] 0 spine with
  | None -> ()
  | Some (arity, arguments) ->
      narrow st meta arity arguments (fun keep -> keep) [@nontail]

(* The erased applications agree regardless of their witnesses. During
   elaboration, a checked witness can solve an underscore whose scope admits
   it. A failed assignment adds no equation. Bare proof tokens have no
   witnesses, so they cannot require the enclosing inspection to replay. *)
let reuse_erased_evidence st (mode @ local) level left right =
  let rec evidence value =
    match Eval.force st value with
    | Term.VDef (id, [ Term.EApp inner ]) when id = Term.erased ->
        let inner = Eval.force_operand st inner in
        Term.tick st;
        evidence inner
    | other -> other
  in
  match (left, right) with
  | [ Term.EApp left ], [ Term.EApp right ] when Spines.can_solve mode ->
      let left = Eval.force_operand st left in
      let right = Eval.force_operand st right in
      let left = evidence left and right = evidence right in
      let reuse proof = function
        | Term.VFlex (meta, spine)
          when st.Term.metas.(meta).Term.irrelevant_goal -> (
            match proof with
            | Term.VDef (id, _) when id = Term.erased -> false
            | _ -> (
                (* As upstream's [compareIrrelevant], a failed assignment,
                   such as [_m := _m] once the witnesses agree, falls back
                   without an error. *)
                let depth = st.depth in
                try assign st level meta spine proof
                with Term.Mismatch ->
                  st.depth <- depth;
                  false))
        | _ -> false
      in
      if not (reuse right left) then ignore (reuse left right)
  | _ -> ()
