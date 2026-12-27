module RigidSupport = Unify_rigid_support
module Solutions = Unify_solutions
module Spines = Unify_spines
module Variance = Unify_variance

let contains, clause_neutral = RigidSupport.(contains, clause_neutral)

let set_solution st meta value =
  Term.unsettle_meta st meta;
  let cell = st.Term.metas.(meta) in
  (match st.solution_trail with
  | None -> ()
  | Some trail -> st.solution_trail <- Some ((meta, cell.Term.solution) :: trail));
  cell.solution <- Some value;
  st.solved <- st.solved + 1

type argument_heads =
  | Variables of int * int list * bool
  | Rigidly_blocked_argument
  | Unsupported_argument

let rec argument_heads st (heads @ local) arity pattern spine @ local =
  match spine with
  | [] -> exclave_ Variables (arity, heads, pattern)
  | Term.EApp argument :: rest -> (
      let argument = Eval.force_operand st argument in
      Term.tick st;
      match Eval.force st argument with
      | Term.VRigid (_, [ Term.EApp _; Term.EApp _; Term.EProj _ ])
      | Term.VRigid (_, Term.EApp _ :: Term.EProj _ :: Term.EApp _ :: _) ->
          Unsupported_argument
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

let solution_binder = Term.explicit "x"

let install st meta domain body =
  let rec wrap count term =
    if count = 0 then term
    else wrap (count - 1) (Term.Lam (solution_binder, term))
  in
  set_solution st meta (Eval.eval st [] (wrap domain body));
  true

(* Find the unique parameter in a non-pattern spine. Once frozen,
   rebuild projections from its slot. Applications need a scope check. *)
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
   including in arguments of a rigid head or components of a path type. *)
let constant_reversed_line st level meta spine value =
  let eligible = function
    | Term.VRigid _ -> true
    | Term.VDef (id, []) when id >= 0 && id < st.Term.global_count -> (
        match st.globals.(id).definition with
        | Term.Datatype { defined = true; parameters = 0; indices = 0; _ } ->
            true
        | _ -> false)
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
          let point = Eval.force st (Eval.force_operand st point) in
          match (st.globals.(neg).definition, point) with
          | Term.Primitive (Term.Interval_negation _), Term.VRigid (i, [])
            when i = level - 1 ->
              let prefix = Eval.observed_spine st rest in
              let arity = List.length prefix + 1 in
              let rec inverse bound slot (map @ local) = function
                | [] ->
                    install st meta arity
                      (Rename.rename st meta arity level map value)
                | Term.EApp { operand_raw = Term.VRigid (x, []) } :: xs
                  when x >= 0 && x < bound ->
                    Term.tick st;
                    exclave_ inverse x (slot - 1) ((x, slot) :: map) xs
                | _ -> false
              in
              prefix <> [] && (inverse i (arity - 2) [] prefix [@nontail])
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Solve a pattern of distinct variables with a deferred call by its name.
   [install] receives the number of variables and the renamed call. *)
let assign_named st level meta spine id arguments (install @ local) =
  let rec variables = function
    | [] -> true
    | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest ->
        i >= 0 && i < level && variables rest
    | _ -> false
  in
  Term.meta_birth st meta >= st.Term.scope.completed_metas
  && (not
        (st.metas.(meta).kept || Term.meta_frozen st meta
       || Term.meta_solved st meta))
  && variables spine
  &&
  match Rename.retained_call st meta level spine id arguments with
  | Some { arity; body } -> install arity body
  | None -> false

(* A sparse pattern discards variables, so the name can be much smaller than
   the image. When the spine covers the whole context the pattern discards
   nothing. The name would then only lose the image that the call shares, and
   every use would compute it again. Decision 3856. *)
let assign_pending st level meta spine id arguments =
  spine <> []
  && List.compare_length_with spine 32 <= 0
  && List.compare_length_with spine level < 0
  && assign_named st level meta spine id arguments (fun arity body ->
         install st meta arity body)

(* Give an open hole the call that a tactic built for it. Comparing them first
   would compute the call. A closed solution keeps one shared result.
   [false] leaves the equation to the caller. *)
let assign_call st level hole call =
  match (Eval.expose_solution st hole, call) with
  | Term.VFlex (meta, spine), Term.VCall (id, arguments, Term.VPending _)
    when List.compare_length_with spine 256 <= 0 ->
      Term.tick st;
      assign_named st level meta spine id arguments (fun arity body ->
          st.metas.(meta).syntax <- Term.Named_proof;
          if arity > 0 then install st meta arity body
          else (
            set_solution st meta (Eval.delay_call st [] body);
            true))
  | _ -> false

(* Solve a pattern only within the metavariable's scope. *)
let assign st level meta spine value =
  if st.Term.metas.(meta).Term.frozen then false
  else
    let depth = st.depth in
    try
      if Rename.full_context level (Eval.observed_spine st spine) then
        install st meta level (Solutions.full_body st meta level value)
      else
        match Rename.rename_pattern st meta level spine value with
        | None ->
            project_kept_argument st meta spine value
            || constant_reversed_line st level meta spine value
        | Some { Rename.arity; Rename.body } -> install st meta arity body
    with Exit ->
      st.depth <- depth;
      false

(* The completed definition that a call applies. A call of a local definition
   leads there through its images. *)
let rec completed_call st images value =
  let completed id = id >= 0 && id < st.Term.scope.completed_globals in
  Term.tick st;
  match value with
  | Term.VCall (id, arguments, _) when completed id -> Some (id, arguments)
  | Term.VPending { callee; arguments; _ } when completed callee ->
      Some (callee, arguments)
  | Term.VCall (_, _, image) when images > 0 ->
      completed_call st (images - 1) image
  | Term.VPending _ when images > 0 ->
      completed_call st (images - 1) (Eval.call_image st value)
  | _ -> None

(* Writing out the image of a call can take far longer than anything else in
   the declaration. Stop after [image_steps] and keep the name of a call on
   either side of the equation. Decision 3878. *)
let image_steps = 1 lsl 20

let assign_or_name st level meta spine value left right =
  let assign () = assign st level meta spine value in
  let named = function
    | Term.VCall _ as call -> (
        match completed_call st 16 call with
        | Some (id, arguments) ->
            assign_named st level meta spine id arguments (fun arity body ->
                install st meta arity body)
        | None -> false)
    | _ -> false
  in
  match Term.attempt st ~steps:image_steps assign with
  | Some assigned -> assigned
  | None -> named left || named right || assign ()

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
    (* Keep the evidence obligation on the restricted head. *)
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

(* During the occurs check [?T Γ = D (E (?A Γ x))] makes [?A]
   independent of [x]. Follow only rigid positions. A pending match
   or rewrite can discard arguments. Addition and multiplication
   require two numerals, so a variable keeps these calls neutral. *)
let restrict_datatype_arguments ?projection ?(shared_scope = false)
    ?(projected = false) st level meta spine value =
  (* Follow only relevant applications outside the projection. A record
     producer can discard its own arguments. *)
  let applied_family data parameters id count =
    let rec telescope skip remaining term =
      Term.tick st;
      match term with
      | Term.Pi (_, _, body) when skip > 0 ->
          telescope (skip - 1) remaining body
      | Term.Pi (binder, _, body)
        when remaining > 0 && not (binder.Term.irrelevant || binder.erased) ->
          telescope 0 (remaining - 1) body
      | Term.App (Term.Var _, Term.Var _) when shared_scope ->
          skip = 0 && remaining = 0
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
    | Term.EProj (field, id) :: receiver -> (
        match projection with
        | None -> false
        | Some lookup -> (
            match lookup id with
            | Some (data, index) when field = index -> (
                match (Term.global st data).Term.definition with
                | Term.Datatype
                    ({ Term.record = true; Term.defined = true; _ } as info)
                  -> (
                    field >= 0
                    && field < Array.length info.Term.projections
                    && info.projections.(field) = id
                    && (not (Term.irrelevant_field info field))
                    &&
                    if shared_scope then
                      match argument_heads st [] 0 true receiver with
                      | Variables (_, _ :: _, true) ->
                          applied_family data info.parameters id count
                      | _ -> false
                    else
                      match receiver with
                      | [] ->
                          info.eta
                          || applied_family data info.parameters id count
                      | _ ->
                          Unify_rigid_patterns.projected_receiver st lookup
                            receiver
                          && applied_family data info.parameters id count)
                | _ -> false)
            | _ -> false))
  in
  let rigid_head id arguments =
    match (Term.global st id).Term.definition with
    | Term.Datatype _ -> true
    (* A rewrite rule can erase an argument once its pattern matches. *)
    | Term.Axiom -> Unify_rigid_patterns.rigid_application st id arguments
    | _ -> false
  in
  let rigid_constructor = Unify_rigid_patterns.rigid_constructor in
  let neutral id arguments blocker =
    (blocker = Term.rigid
    || Unify_rigid_patterns.sealed_family st id arguments blocker)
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
        rigid_head id arguments
        && List.for_all
             (function Term.EApp _ -> true | Term.EProj _ -> false)
             arguments
    | Term.VCon (id, _ :: _) -> rigid_constructor st id
    | Term.VBlocked (id, arguments, blocker) -> neutral id arguments blocker
    | Term.VRigid (_, Term.EApp _ :: _) -> true
    (* [?p Γ = lsuc (?l Γ i)] drops only i. A rigid outer
       summand is also allowed. Endpoints still determine ?l. *)
    | Term.VLevel (0, [ (Term.VFlex (other, args), 1) ]) ->
        other <> meta && level > 0
        && Rename.full_context level (Eval.observed_spine st args)
        && Rename.full_context (level - 1) (Eval.observed_spine st spine)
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
            (* Generalization can reorder the extended context. *)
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
              if rigid_head id arguments then
                restrict_arguments scope allowed arguments
          | Term.VCon (id, fields)
            when rigid_constructor st id
                 || Unify_rigid_patterns.rigid_pair ~projected st value id
                      fields (fun i -> contains st i allowed) ->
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
    (not (assign_or_name st level meta spine value left right))
    && not
         (restrict_datatype_arguments st level meta spine value
         && assign st level meta spine value)
  then (
    let fresh = Term.meta_count st in
    prune st level meta spine value;
    Unify_rigid_patterns.after_prune st level meta spine value fresh install;
    match Unify_rigid_patterns.pruning_image st level meta value with
    | Some (point, image) ->
        let hole = Eval.apply st (Term.VFlex (meta, spine)) point in
        engine.unify st Spines.Solve (level + 1) hole image
    | None -> engine.postpone st Spines.Solve level left right)

(* Inspect the full argument in [(f y).field x] and [f.field y x]. *)
and prune st level meta spine value =
  if not st.Term.metas.(meta).Term.frozen then
    match argument_heads st [] 0 true spine with
    | Variables (arity, arguments, false) ->
        let mentioned =
          Unify_rigid_patterns.pruned_support ~contains st level spine value
        in
        narrow st meta arity arguments (stack_ fun head ->
            contains st head mentioned)
        [@nontail]
    | Rigidly_blocked_argument | Unsupported_argument ->
        if Unify_rigid_patterns.needs_pruning ~contains st level spine value
        then prune_neutral_arguments st level meta spine value
    | Variables _ -> ()

and prune_neutral_arguments st level meta spine value =
  let mentioned = RigidSupport.pruning_variables st level spine value in
  let rec collect (arguments @ local) arity spine @ local =
    match spine with
    | [] -> exclave_ Some (arity, arguments)
    | Term.EApp argument :: rest -> (
        let argument = Eval.force_operand st argument in
        Term.tick st;
        let raw = argument in
        let argument =
          match Eval.force st argument with
          | Term.VDef (id, spine) as applied when Spines.path_application st id
            ->
              (* Keep a path variable's head, or the actual interval
                 argument for a blocked call. Never prune a constructor. *)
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
          | Term.VLam _ as fn -> Variance.eta_prefix st level fn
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
          | Term.VRigid (_, [ Term.EApp _; Term.EApp _; Term.EProj _ ])
          | Term.VRigid (_, Term.EApp _ :: Term.EProj _ :: Term.EApp _ :: _) ->
              This
                (RigidSupport.within st level mentioned raw
                || not (RigidSupport.prunable st level mentioned argument))
          | Term.VRigid (head, _) -> This (contains st head mentioned)
          | Term.VBlocked (head, _, blocker)
            when (blocker = Term.rigid && clause_neutral st head)
                 || RigidSupport.sealed_blocker st head blocker ->
              This
                (RigidSupport.within st level mentioned raw
                || not (RigidSupport.prunable st level mentioned argument))
          | Term.VDef (head, _)
            when head <> Term.erased && RigidSupport.type_former st head ->
              This
                (RigidSupport.within st level mentioned raw
                || not (RigidSupport.prunable st level mentioned argument))
          | Term.VPi _ | Term.VSort _ ->
              This
                (RigidSupport.within st level mentioned raw
                || not (RigidSupport.prunable st level mentioned argument))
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
