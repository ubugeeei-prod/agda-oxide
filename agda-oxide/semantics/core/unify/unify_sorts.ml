module Injectivity = Unify_injectivity
module Metavariables = Unify_metavariables
module Spines = Unify_spines

let absorb_level_maximum = Unify_level_bounds.absorb_level_maximum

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

let rec mentions_meta = function
  | Term.Meta _ -> true
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false
  | Term.Lam (_, body) | Term.Proj (body, _, _) -> mentions_meta body
  | Term.Pi (_, left, right) | Term.App (left, right) ->
      mentions_meta left || mentions_meta right
  | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body) ->
      mentions_meta body

(* [meta + offset = level] has the solution [level - offset] when every
   component of the level is at least [offset]. *)
let lower_level (constant, atoms) offset =
  if
    List.for_all (fun (_, existing) -> existing >= offset) atoms
    && (constant >= offset || (constant = 0 && atoms <> []))
  then
    Some
      (Eval.level_make
         (max 0 (constant - offset))
         (List.map (fun (atom, existing) -> (atom, existing - offset)) atoms))
  else None

(* A call stuck on a variable can still change once a metavariable among
   its arguments is solved, so an equation with one waits for that. *)
let flexible_atom st level (atom, _) =
  match Eval.force st atom with
  | Term.VFlex _ -> true
  | Term.VBlocked (_, _, blocker) when blocker <> Term.rigid -> true
  | Term.VBlocked _ as stuck -> mentions_meta (Eval.quote st level stuck)
  | _ -> false

(* The head of [β ?i ?j] stays rigid, but other constraints can
   settle its operands. Retain the whole shifted maximum for retry.
   Such an application cannot itself be assigned zero by [all_zero]. *)
let has_flexible st level (_, atoms) =
  List.exists
    (function
      | (Term.VRigid (_, _ :: _) as atom), _
        when st.Term.operand_capture = None && not (Eval.rewriting_active st) ->
          Term.tick st;
          Eval.readback_has_meta st level
            (fun id -> not (Term.meta_frozen st id))
            atom
      | atom -> flexible_atom st level atom)
    atoms

(* [?a = ?a ⊔ b] only bounds [b] by [?a]; it waits instead of failing
   the occurs check. [?a = suc ?a ⊔ b] still fails it. *)
let among st meta offset atoms =
  List.exists
    (fun (atom, other_offset) ->
      Term.tick st;
      other_offset <= offset
      &&
      match Eval.force st atom with
      | Term.VFlex (other, _) -> other = meta
      | _ -> false)
    atoms

(* Solve the metavariable of a side with a single atom by the level [other].
   [left] and [right] are the sides of the equation. *)
let assign_level engine st level left right (constant, atoms)
    ((target, rest) as other) =
  match atoms with
  (* In [max(c, ?m + k) = n] with [c < n], only the shifted
     meta can supply the closed target. Equality leaves slack. *)
  | [ (atom, offset) ]
    when constant <= offset || (rest = [] && constant < target) -> (
      match Eval.force st atom with
      | Term.VFlex (meta, _) when among st meta offset rest -> false
      | Term.VFlex (meta, spine) -> (
          match lower_level other offset with
          | Some value ->
              Metavariables.solve engine st level meta spine value left right;
              true
          | None -> false)
      | _ -> false)
  | _ -> false

(* In [max(?m + k, i + a, ...) = target], discard a rigid component
   only when the target contains the same variable at a strictly
   greater offset. Equal offsets could mask a smaller solution.
   Reuse [assign_level] to subtract k from every target component. *)
let assign_raised engine st level left right (constant, atoms)
    ((_, targets) as target) =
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
        | Some entry ->
            assign_level engine st level left right (0, [ entry ]) target
        | None -> false)
    | ((Term.VFlex _, _) as entry) :: rest when Option.is_none meta ->
        remaining (Some entry) rest
    | (Term.VRigid (i, []), a) :: rest when raised i a -> remaining meta rest
    | _ -> false
  in
  constant = 0
  && List.compare_length_with atoms 2 >= 0
  && List.for_all
       (function Term.VRigid (_, []), _ -> true | _ -> false)
       targets
  && remaining None atoms

let all_zero st level (constant, atoms) =
  constant = 0
  && List.for_all (fun (_, offset) -> offset = 0) atoms
  && List.for_all (flexible_atom st level) atoms

(* Each atom of a maximum that is zero is zero. A single atom that is a
   blocked call is the whole side, so comparing it with zero again
   would come back here: it is inverted as other blocked calls are, or
   the equation waits. *)
let equate_with_zero (engine : Spines.engine) st level left right = function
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

let unify_level (engine : Spines.engine) st (mode @ local) level left right =
  let left_view = Eval.level_view st left in
  let right_view = Eval.level_view st right in
  if not (level_equal engine st level left_view right_view) then
    let assign = assign_level engine st level left right
    and assign_raised = assign_raised engine st level left right
    and equate_with_zero (_, atoms) =
      equate_with_zero engine st level left right atoms
    in
    if not (Spines.can_solve mode) then raise Term.Mismatch
    else if absorb_level_maximum engine st level left right then ()
    else if assign left_view right_view then ()
    else if assign right_view left_view then ()
    else if assign_raised left_view right_view then ()
    else if assign_raised right_view left_view then ()
    else if right_view = (0, []) && all_zero st level left_view then
      equate_with_zero left_view
    else if left_view = (0, []) && all_zero st level right_view then
      equate_with_zero right_view
    else if has_flexible st level left_view || has_flexible st level right_view
    then engine.postpone st mode level left right
    else raise Term.Mismatch
