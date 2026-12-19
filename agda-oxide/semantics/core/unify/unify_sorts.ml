module Injectivity = Unify_injectivity
module Metavariables = Unify_metavariables
module Spines = Unify_spines

let unify_sort (engine : Spines.engine) st (mode @ local) level left right =
  match (left, right) with
  | Term.VUniverse left, Term.VUniverse right
  | Term.VProposition left, Term.VProposition right ->
      engine.unify st mode level left right
  | Term.VOmega left, Term.VOmega right
  | Term.VStrict_omega left, Term.VStrict_omega right
  | Term.VProposition_omega left, Term.VProposition_omega right ->
      if left <> right && not st.Term.omega_in_omega then raise Term.Mismatch
  | Term.VStrict left, Term.VStrict right ->
      engine.unify st mode level left right
  | Term.VInterval_universe, Term.VInterval_universe
  | Term.VLevel_universe, Term.VLevel_universe
  | Term.VSize_universe, Term.VSize_universe ->
      ()
  | _ -> raise Term.Mismatch

(* A projected level can take a maximum such as [a ⊔ b]. Compare
   small flat maxima as sets of shifted rigid variables. Do not
   recurse into applications or solve any metas in this comparison. *)
let same_variables st xs ys =
  let subset left right =
    List.for_all
      (fun (atom, offset) ->
        Term.tick st;
        match Eval.force st atom with
        | Term.VRigid (i, []) ->
            List.exists
              (fun (other, shift) ->
                Term.tick st;
                offset = shift
                &&
                match Eval.force st other with
                | Term.VRigid (j, []) -> i = j
                | _ -> false)
              right
        | _ -> false)
      left
  in
  List.compare_length_with xs 8 <= 0
  && List.compare_length_with ys 8 <= 0
  && subset xs ys && subset ys xs

let rec settled_operands st left right =
  match (left, right) with
  | [], [] -> true
  | a :: left, b :: right -> (
      Term.tick st;
      match (a, b) with
      | Term.EApp a, Term.EApp b -> (
          let a = Eval.force_operand st a in
          let b = Eval.force_operand st b in
          match (Eval.force st a, Eval.force st b) with
          | Term.VRigid (x, []), Term.VRigid (y, [])
          | Term.VLevel (x, []), Term.VLevel (y, []) ->
              x = y && settled_operands st left right
          | Term.VLevel (x, xs), Term.VLevel (y, ys) ->
              x = y && same_variables st xs ys && settled_operands st left right
          | _ -> false)
      | Term.EProj (field, projection), Term.EProj (other, id) ->
          field = other && projection = id && settled_operands st left right
      | _ -> false)
  | _ -> false

(* A rigid level function can retain duplicate copies in its maximum
   after its arguments settle. Require each operand to be the same
   variable or settled maximum and every projection to match before
   treating the copies as one. *)
let settled_level_atoms st _level atom other =
  Term.tick st;
  match (atom, other) with
  | Term.VRigid (id, args), Term.VRigid (other, spine) ->
      id = other && settled_operands st args spine
  | _ -> false

let rec contains_atom related st level atom offset = function
  | [] -> false
  | (other, other_offset) :: rest ->
      (offset = other_offset && related st level atom other)
      || contains_atom related st level atom offset rest

let rec level_atoms_include related st level others = function
  | [] -> true
  | (atom, offset) :: rest ->
      contains_atom related st level atom offset others
      && level_atoms_include related st level others rest

(* Atoms are deduplicated only syntactically, so two atoms of one side can be
   convertible ([f x] and [f tt] by record eta). Equal counts with a one-sided
   inclusion would then let [f x ⊔ f tt] equal [f tt ⊔ c]; each side's atoms
   must be found among the other's. *)
let level_equal (engine : Spines.engine) st level (left_constant, left_atoms)
    (right_constant, right_atoms) =
  left_constant = right_constant
  &&
  if List.compare_lengths left_atoms right_atoms = 0 then
    level_atoms_include engine.same st level right_atoms left_atoms
    && level_atoms_include engine.same st level left_atoms right_atoms
  else
    (* Bound the number of candidates on the shorter side. *)
    st.Term.operand_capture = None
    && (not (Eval.rewriting_active st))
    && (List.compare_length_with left_atoms 8 <= 0
       || List.compare_length_with right_atoms 8 <= 0)
    && level_atoms_include settled_level_atoms st level right_atoms left_atoms
    && level_atoms_include settled_level_atoms st level left_atoms right_atoms

let rec unify_level (engine : Spines.engine) st (mode @ local) level left right
    =
  let left_view = Eval.level_view st left in
  let right_view = Eval.level_view st right in
  if not (level_equal engine st level left_view right_view) then
    let rec has_meta = function
      | Term.Meta _ -> true
      | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
        ->
          false
      | Term.Lam (_, body) | Term.Proj (body, _, _) -> has_meta body
      | Term.Pi (_, left, right) | Term.App (left, right) ->
          has_meta left || has_meta right
      | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body)
        ->
          has_meta body
    in
    (* A call stuck on a variable can still change once a metavariable among
       its arguments is solved, so the equation waits for that. *)
    let flexible (atom, _) =
      match Eval.force st atom with
      | Term.VFlex _ -> true
      | Term.VBlocked (_, _, blocker) when blocker <> Term.rigid -> true
      | Term.VBlocked _ as stuck -> has_meta (Eval.quote st level stuck)
      | _ -> false
    in
    (* The head of [β ?i ?j] stays rigid, but other constraints can
       settle its operands. Retain the whole shifted maximum for retry.
       Such an application cannot itself be assigned zero by [all_zero]. *)
    let has_flexible (_, atoms) =
      List.exists
        (function
          | (Term.VRigid (_, _ :: _) as atom), _
            when st.Term.operand_capture = None
                 && not (Eval.rewriting_active st) ->
              Term.tick st;
              Eval.readback_has_meta st level
                (fun id -> not (Term.meta_frozen st id))
                atom
          | atom -> flexible atom)
        atoms
    in
    (* [meta + offset = other] has the solution [other - offset] when every
       component of the other level is at least [offset]. *)
    let subtract (constant, atoms) offset =
      if
        List.for_all (fun (_, existing) -> existing >= offset) atoms
        && (constant >= offset || (constant = 0 && atoms <> []))
      then
        Some
          (Eval.level_make
             (max 0 (constant - offset))
             (List.map
                (fun (atom, existing) -> (atom, existing - offset))
                atoms))
      else None
    in
    (* [?a = ?a ⊔ b] only bounds [b] by [?a]; it waits instead of failing
       the occurs check. [?a = suc ?a ⊔ b] still fails it. *)
    let among meta offset (_, atoms) =
      List.exists
        (fun (atom, other_offset) ->
          Term.tick st;
          other_offset <= offset
          &&
          match Eval.force st atom with
          | Term.VFlex (other, _) -> other = meta
          | _ -> false)
        atoms
    in
    let assign (constant, atoms) other =
      match atoms with
      | [ (atom, offset) ] when constant = 0 || constant <= offset -> (
          match Eval.force st atom with
          | Term.VFlex (meta, _) when among meta offset other -> false
          | Term.VFlex (meta, spine) -> (
              match subtract other offset with
              | Some value ->
                  Metavariables.solve engine st level meta spine value left
                    right;
                  true
              | None -> false)
          | _ -> false)
      | _ -> false
    in
    (* In [max(?m + k, i + a, ...) = target], discard a rigid component
       only when the target contains the same variable at a strictly
       greater offset. Equal offsets could mask a smaller solution.
       Reuse [assign] to subtract k from every target component. *)
    let raised_maximum (constant, atoms) ((_, targets) as target) =
      let raised i a =
        List.exists
          (fun (atom, b) ->
            Term.tick st;
            match atom with Term.VRigid (j, []) -> i = j && a < b | _ -> false)
          targets
      in
      let rec remaining meta = function
        | [] -> (
            match meta with
            | Some entry -> assign (0, [ entry ]) target
            | None -> false)
        | ((Term.VFlex _, _) as entry) :: rest when Option.is_none meta ->
            remaining (Some entry) rest
        | (Term.VRigid (i, []), a) :: rest when raised i a ->
            remaining meta rest
        | _ -> false
      in
      constant = 0
      && List.compare_length_with atoms 2 >= 0
      && List.for_all
           (function Term.VRigid (_, []), _ -> true | _ -> false)
           targets
      && remaining None atoms
    in
    let all_zero (constant, atoms) =
      constant = 0
      && List.for_all (fun (_, offset) -> offset = 0) atoms
      && List.for_all flexible atoms
    in
    (* Each atom of a maximum that is zero is zero. A single atom that is a
       blocked call is the whole side, so comparing it with zero again
       would come back here: it is inverted as other blocked calls are, or
       the equation waits. *)
    let zero_atoms = function
      | [ (atom, _) ] -> (
          match Eval.force st atom with
          | Term.VBlocked (id, spine, blocker) ->
              if
                not
                  (Injectivity.use_injectivity engine st level id spine blocker
                     Term.zero_level)
              then engine.postpone st Spines.Solve level left right
          | _ -> engine.unify st Spines.Solve level atom Term.zero_level)
      | atoms ->
          List.iter
            (fun (atom, _) ->
              engine.unify st Spines.Solve level atom Term.zero_level)
            atoms
    in
    if not (Spines.can_solve mode) then raise Term.Mismatch
    else if absorb_level_maximum engine st level left right then ()
    else if assign left_view right_view then ()
    else if assign right_view left_view then ()
    else if raised_maximum left_view right_view then ()
    else if raised_maximum right_view left_view then ()
    else if right_view = (0, []) && all_zero left_view then
      zero_atoms (snd left_view)
    else if left_view = (0, []) && all_zero right_view then
      zero_atoms (snd right_view)
    else if has_flexible left_view || has_flexible right_view then
      engine.postpone st mode level left right
    else raise Term.Mismatch

(* [a = a ⊔ b] constrains [b] without choosing it. The reciprocal
   equation [b = a ⊔ b] makes [a = b] necessary. For a local variable
   and an applied meta, require that variable in the same variable
   spine on both bounds, even when extra binders surround one of them. *)
and absorb_level_maximum (engine : Spines.engine) st level left right =
  (* Check syntax only. Pending applications need not yet be reducible. *)
  let same a b =
    match (Eval.observed st a, Eval.observed st b) with
    | Term.VRigid (x, []), Term.VRigid (y, []) -> x = y
    | ( Term.VLevel (0, [ (Term.VRigid (x, []), 1) ]),
        Term.VLevel (0, [ (Term.VRigid (y, []), 1) ]) ) ->
        x = y
    | Term.VFlex (x, xs), Term.VFlex (y, ys) when x = y ->
        List.equal
          (fun x y ->
            Term.tick st;
            match (x, y) with
            | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) },
                Term.EApp { Term.operand_raw = Term.VRigid (j, []) } ) ->
                i = j
            | ( Term.EApp { Term.operand_raw = Term.VFlex (i, []) },
                Term.EApp { Term.operand_raw = Term.VFlex (j, []) } ) ->
                i = j && Term.meta_frozen st i
            | _ -> false)
          xs ys
    | _ -> false
  in
  let supported a b =
    match (Eval.observed st a, Eval.observed st b) with
    | Term.VFlex (x, []), Term.VFlex (y, (_ :: _ as args))
    | Term.VFlex (y, (_ :: _ as args)), Term.VFlex (x, [])
      when x < y && Term.meta_frozen st x && st.Term.metas.(x).Term.kept
           && not st.metas.(y).Term.kept ->
        (* Rescoping prepends generalized parameters to the reversed
           spine. Require distinct frozen parameters followed by ordinary
           binders, and the level itself in the parameter prefix. *)
        let rec variables limit = function
          | [] -> true
          | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
            when i >= 0 && i < limit ->
              Term.tick st;
              variables i rest
          | _ -> false
        in
        let rec parameters limit found = function
          | Term.EApp { Term.operand_raw = Term.VFlex (i, []) } :: rest
            when i < limit && Term.meta_frozen st i && st.metas.(i).Term.kept ->
              Term.tick st;
              parameters i (found || i = x) rest
          | rest -> found && variables level rest
        in
        parameters y false args
    | Term.VFlex (x, xs), Term.VFlex (y, ys) ->
        (* Two applied metas can share a level when their arguments
           name the same distinct slots in binder order. *)
        let rec aligned limit xs ys =
          match (xs, ys) with
          | [], [] -> true
          | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: xs,
              Term.EApp { Term.operand_raw = Term.VRigid (j, []) } :: ys ) ->
              Term.tick st;
              i = j && i >= 0 && i < limit && aligned i xs ys
          | _ -> false
        in
        x <> y && aligned level xs ys
    | Term.VRigid (x, []), Term.VFlex (_, args)
    | Term.VFlex (_, args), Term.VRigid (x, [])
    | Term.VLevel (0, [ (Term.VRigid (x, []), 1) ]), Term.VFlex (_, args)
    | Term.VFlex (_, args), Term.VLevel (0, [ (Term.VRigid (x, []), 1) ]) ->
        (* Generalization can append earlier slots after written binders.
           Keep the ordered walk cheap and check the whole permutation
           for duplicates only when it encounters an inversion. *)
        let rec absent y = function
          | [] -> true
          | Term.EApp { Term.operand_raw = Term.VRigid (z, []) } :: tail ->
              Term.tick st;
              y <> z && absent y tail
          | _ -> false
        in
        let rec permuted found = function
          | [] -> found
          | Term.EApp { Term.operand_raw = Term.VRigid (y, []) } :: rest
            when y >= 0 && y < level ->
              Term.tick st;
              absent y rest && permuted (found || x = y) rest
          | _ -> false
        in
        let rec binds limit found = function
          | [] -> found
          | Term.EApp { Term.operand_raw = Term.VRigid (y, []) } :: rest
            when y >= 0 && y < limit ->
              Term.tick st;
              binds y (found || x = y) rest
          | Term.EApp { Term.operand_raw = Term.VRigid (y, []) } :: _
            when y > limit && y < level ->
              permuted false args
          | _ -> false
        in
        binds level false args
    | _ -> false
  in
  (* Preserve the successor as part of the bound. Both equations must
     contain the same maximum, including the offset on the same slot. *)
  let bounds = function
    | Term.VLevel (0, [ (a, 0); (b, 0) ]) -> Some (a, b)
    | Term.VLevel
        (0, [ ((Term.VFlex _ as m), 0); ((Term.VRigid (_, []), 1) as atom) ])
    | Term.VLevel
        (0, [ ((Term.VRigid (_, []), 1) as atom); ((Term.VFlex _ as m), 0) ]) ->
        Some (m, Term.VLevel (0, [ atom ]))
    | _ -> None
  in
  (* Two different atoms equal to the same three-way maximum must
     coincide. Keep the third atom in the delayed equation. *)
  let triple single a b c =
    let rec find remaining = function
      | _ when remaining = 0 -> false
      | [] -> false
      | (eq : Term.postponed) :: rest ->
          Term.tick st;
          let candidate other = function
            | Term.VLevel (0, [ (x, 0); (y, 0); (z, 0) ])
              when same x a && same y b && same z c
                   && (same other a || same other b || same other c)
                   && (not (same single other))
                   && supported single other ->
                engine.unify st Spines.Solve level single other;
                true
            | _ -> false
          in
          (not eq.Term.guarded)
          && (candidate eq.left eq.right || candidate eq.right eq.left)
          || find (remaining - 1) rest
    in
    find 32 st.postponed
  in
  (* A common local level can itself be one of the bounds. The two
     metas still need matching spines or access to that local slot. *)
  let triple_atoms a b c =
    match (a, b, c) with
    | Term.VFlex _, Term.VFlex _, (Term.VFlex _ | Term.VRigid (_, []))
    | Term.VFlex _, Term.VRigid (_, []), Term.VFlex _
    | Term.VRigid (_, []), Term.VFlex _, Term.VFlex _ ->
        true
    | _ -> false
  in
  let meet single maximum =
    match maximum with
    | Term.VLevel (0, [ (a, 0); (b, 0); (c, 0) ])
      when triple_atoms a b c
           && (same single a || same single b || same single c) ->
        if not (triple single a b c) then
          engine.postpone st Spines.Solve level left right;
        true
    | _ -> (
        match bounds maximum with
        | Some (a, b) when supported a b && (same single a || same single b) ->
            let bound = if same single a then b else a in
            let opposite other maximum =
              match bounds maximum with
              | Some (x, y) ->
                  same other bound
                  && ((same x a && same y b) || (same x b && same y a))
              | None -> false
            in
            let rec pending remaining = function
              | _ when remaining = 0 -> false
              | [] -> false
              | equation :: rest ->
                  Term.tick st;
                  (not equation.Term.guarded)
                  && (opposite equation.left equation.right
                     || opposite equation.right equation.left)
                  || pending (remaining - 1) rest
            in
            if pending 32 st.postponed then
              engine.unify st Spines.Solve level single bound
            else engine.postpone st Spines.Solve level left right;
            true
        | _ -> false)
  in
  (* A bound may itself be the join of two local levels. Require
     the same three atoms on both maxima and the same application of
     the unknown. Either equation can be the first one encountered. *)
  let split = function
    | Term.VLevel (0, [ (a, 0); (b, 0); (c, 0) ]) -> (
        match (a, b, c) with
        | ( (Term.VFlex _ as m),
            (Term.VRigid (_, []) as x),
            (Term.VRigid (_, []) as y) )
        | ( (Term.VRigid (_, []) as x),
            (Term.VFlex _ as m),
            (Term.VRigid (_, []) as y) )
        | ( (Term.VRigid (_, []) as x),
            (Term.VRigid (_, []) as y),
            (Term.VFlex _ as m) ) ->
            Some (m, x, y)
        | _ -> None)
    | _ -> None
  in
  let joined side maximum =
    match split maximum with
    | Some (m, x, y) when supported m x && supported m y ->
        let pair a b = (same a x && same b y) || (same a y && same b x) in
        let rigid = function
          | Term.VLevel (0, [ (a, 0); (b, 0) ]) -> pair a b
          | _ -> false
        in
        let opposite other total =
          match split total with
          | Some (n, a, b) when same m n && pair a b ->
              (same m side && rigid other) || (rigid side && same m other)
          | _ -> false
        in
        let rec find fuel = function
          | _ when fuel = 0 -> false
          | [] -> false
          | (q : Term.postponed) :: rest ->
              Term.tick st;
              (not q.guarded)
              && (opposite q.left q.right || opposite q.right q.left)
              || find (fuel - 1) rest
        in
        if find 32 st.postponed then (
          engine.unify st Spines.Solve level m
            (Term.VLevel (0, [ (x, 0); (y, 0) ]));
          true)
        else false
    | _ -> false
  in
  match (left, right) with
  | (Term.VFlex _ | Term.VLevel (0, [ _; _ ])), Term.VLevel (0, [ _; _; _ ])
    when joined left right ->
      true
  | Term.VLevel (0, [ _; _; _ ]), (Term.VFlex _ | Term.VLevel (0, [ _; _ ]))
    when joined right left ->
      true
  | ( ( Term.VFlex _
      | Term.VRigid (_, [])
      | Term.VLevel (0, [ (Term.VRigid (_, []), 1) ]) ),
      _ ) ->
      meet left right
  | ( _,
      ( Term.VFlex _
      | Term.VRigid (_, [])
      | Term.VLevel (0, [ (Term.VRigid (_, []), 1) ]) ) ) ->
      meet right left
  | _ -> false
