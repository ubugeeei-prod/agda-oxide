module Spines = Unify_spines

(* A bound of a maximum is a variable, its successor or a metavariable
   applied to variables. Compare its syntax only: pending applications need
   not yet be reducible. *)
let same_bound st a b =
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

(* Whether a spine is variables below [limit] in binder order, last first. *)
let rec ordered_variables st limit = function
  | [] -> true
  | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
    when i >= 0 && i < limit ->
      Term.tick st;
      ordered_variables st i rest
  | _ -> false

(* Rescoping prepends generalized parameters to the reversed
   spine. Require distinct frozen parameters followed by ordinary
   binders, and the level [x] itself in the parameter prefix. *)
let rec rescoped_parameters st level x limit found = function
  | Term.EApp { Term.operand_raw = Term.VFlex (i, []) } :: rest
    when i < limit && Term.meta_frozen st i && st.Term.metas.(i).Term.kept ->
      Term.tick st;
      rescoped_parameters st level x i (found || i = x) rest
  | rest -> found && ordered_variables st level rest

(* Two applied metas can share a level when their arguments
   name the same distinct slots in binder order. *)
let rec aligned st limit xs ys =
  match (xs, ys) with
  | [], [] -> true
  | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: xs,
      Term.EApp { Term.operand_raw = Term.VRigid (j, []) } :: ys ) ->
      Term.tick st;
      i = j && i >= 0 && i < limit && aligned st i xs ys
  | _ -> false

(* Whether a spine is distinct variables, [x] among them. *)
let rec permutation_with st level x found = function
  | [] -> found
  | Term.EApp { Term.operand_raw = Term.VRigid (y, []) } :: rest
    when y >= 0 && y < level ->
      let rec absent = function
        | [] -> true
        | Term.EApp { Term.operand_raw = Term.VRigid (z, []) } :: tail ->
            Term.tick st;
            y <> z && absent tail
        | _ -> false
      in
      Term.tick st;
      absent rest && permutation_with st level x (found || x = y) rest
  | _ -> false

(* Whether the variable [x] is one of the arguments [args]. Generalization
   can append earlier slots after written binders. Keep the ordered walk
   cheap and check the whole permutation for duplicates only when it
   encounters an inversion. *)
let binds_variable st level x args =
  let rec ordered limit found = function
    | [] -> found
    | Term.EApp { Term.operand_raw = Term.VRigid (y, []) } :: rest
      when y >= 0 && y < limit ->
        Term.tick st;
        ordered y (found || x = y) rest
    | Term.EApp { Term.operand_raw = Term.VRigid (y, []) } :: _
      when y > limit && y < level ->
        permutation_with st level x false args
    | _ -> false
  in
  ordered level false args

(* Whether one of two bounds can be solved to be the other. *)
let supported st level a b =
  match (Eval.observed st a, Eval.observed st b) with
  | Term.VFlex (x, []), Term.VFlex (y, (_ :: _ as args))
  | Term.VFlex (y, (_ :: _ as args)), Term.VFlex (x, [])
    when x < y && Term.meta_frozen st x && st.Term.metas.(x).Term.kept
         && not st.metas.(y).Term.kept ->
      rescoped_parameters st level x y false args
  | Term.VFlex (x, xs), Term.VFlex (y, ys) -> x <> y && aligned st level xs ys
  | Term.VRigid (x, []), Term.VFlex (_, args)
  | Term.VFlex (_, args), Term.VRigid (x, [])
  | Term.VLevel (0, [ (Term.VRigid (x, []), 1) ]), Term.VFlex (_, args)
  | Term.VFlex (_, args), Term.VLevel (0, [ (Term.VRigid (x, []), 1) ]) ->
      binds_variable st level x args
  | _ -> false

(* The two bounds of a maximum. Preserve the successor as part of the bound.
   Both equations must contain the same maximum, including the offset on the
   same slot. *)
let bounds = function
  | Term.VLevel (0, [ (a, 0); (b, 0) ]) -> Some (a, b)
  | Term.VLevel
      (0, [ ((Term.VFlex _ as m), 0); ((Term.VRigid (_, []), 1) as atom) ])
  | Term.VLevel
      (0, [ ((Term.VRigid (_, []), 1) as atom); ((Term.VFlex _ as m), 0) ]) ->
      Some (m, Term.VLevel (0, [ atom ]))
  | _ -> None

(* Whether one of the first 32 postponed equations satisfies [matches] on its
   sides, in either order. *)
let find_postponed st (matches @ local) =
  let rec find remaining = function
    | _ when remaining = 0 -> false
    | [] -> false
    | (equation : Term.postponed) :: rest ->
        Term.tick st;
        (not equation.guarded)
        && (matches equation.left equation.right
           || matches equation.right equation.left)
        || find (remaining - 1) rest
  in
  find 32 st.Term.postponed [@nontail]

(* A common local level can itself be one of the bounds. The two
   metas still need matching spines or access to that local slot. *)
let triple_atoms a b c =
  match (a, b, c) with
  | Term.VFlex _, Term.VFlex _, (Term.VFlex _ | Term.VRigid (_, []))
  | Term.VFlex _, Term.VRigid (_, []), Term.VFlex _
  | Term.VRigid (_, []), Term.VFlex _, Term.VFlex _ ->
      true
  | _ -> false

(* Two different atoms equal to the same three-way maximum must
   coincide. Keep the third atom in the delayed equation. *)
let equate_in_triple (engine : Spines.engine) st level single a b c =
  let same = same_bound st in
  find_postponed st (fun other -> function
    | Term.VLevel (0, [ (x, 0); (y, 0); (z, 0) ])
      when same x a && same y b && same z c
           && (same other a || same other b || same other c)
           && (not (same single other))
           && supported st level single other ->
        engine.unify st Spines.Solve level single other;
        true
    | _ -> false)
  [@nontail]

(* Whether the equation of the other bound [bound] with the same maximum of
   [a] and [b] is waiting. *)
let reciprocal st a b bound =
  let same = same_bound st in
  find_postponed st (fun other maximum ->
      match bounds maximum with
      | Some (x, y) ->
          same other bound && ((same x a && same y b) || (same x b && same y a))
      | None -> false)
  [@nontail]

(* [a = a ⊔ b] constrains [b] without choosing it. The reciprocal
   equation [b = a ⊔ b] makes [a = b] necessary. For a local variable
   and an applied meta, require that variable in the same variable
   spine on both bounds, even when extra binders surround one of them. *)
let absorb_level_maximum (engine : Spines.engine) st level left right =
  let same = same_bound st in
  let absorb single = function
    | Term.VLevel (0, [ (a, 0); (b, 0); (c, 0) ])
      when triple_atoms a b c
           && (same single a || same single b || same single c) ->
        if not (equate_in_triple engine st level single a b c) then
          engine.postpone st Spines.Solve level left right;
        true
    | maximum -> (
        match bounds maximum with
        | Some (a, b)
          when supported st level a b && (same single a || same single b) ->
            let bound = if same single a then b else a in
            if reciprocal st a b bound then
              engine.unify st Spines.Solve level single bound
            else engine.postpone st Spines.Solve level left right;
            true
        | _ -> false)
  in
  match (left, right) with
  | ( ( Term.VFlex _
      | Term.VRigid (_, [])
      | Term.VLevel (0, [ (Term.VRigid (_, []), 1) ]) ),
      _ ) ->
      absorb left right
  | ( _,
      ( Term.VFlex _
      | Term.VRigid (_, [])
      | Term.VLevel (0, [ (Term.VRigid (_, []), 1) ]) ) ) ->
      absorb right left
  | _ -> false
