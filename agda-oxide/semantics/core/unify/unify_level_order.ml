module Metavariables = Unify_metavariables
module Trials = Unify_trials

let level_leq ~convertible st level left right =
  convertible st level (Eval.level_maximum st left right) right

(* An inequality [a ≤ ?b] can be solved without fixing [?b] to its smallest
   value. The remaining part of its level can still be solved by an equality
   or another lower bound. The assignment uses the existing scope check. *)
let constrain_level_leq ~convertible ~equate st level left right =
  let maximum = Eval.level_maximum st left right in
  if not (convertible st level maximum right) then
    let constant, atoms = Eval.level_view st right in
    let flexible, rigid =
      List.partition (function Term.VFlex _, _ -> true | _ -> false) atoms
    in
    let slack =
      match flexible with
      | [ (Term.VFlex (meta, spine), 0) ]
        when (not (Term.meta_frozen st meta || st.Term.metas.(meta).kept))
             && List.for_all (function Term.EApp _ -> true | _ -> false) spine
             && ((constant = 0 && rigid = [])
                ||
                let pending id = not (Term.meta_frozen st id) in
                not
                  (Eval.readback_has_meta st level pending left
                  || Eval.readback_has_meta st level pending
                       (Eval.level_make constant rigid))) ->
          let arity = List.length spine in
          Trials.trial ~commit:true st (fun () ->
              let lower = st.Term.metas.(meta).birth in
              let tail =
                Term.fresh_meta_born ~default_level_arity:arity st lower
              in
              let bound =
                Eval.level_maximum st left (Term.VFlex (tail, spine))
              in
              if not (Metavariables.assign st level meta spine bound) then
                raise Term.Mismatch)
      | _ -> Trials.Different
    in
    if slack <> Trials.Fits then equate st level maximum right

(* Upstream's [leqSort]. The strict universes are above the fibrant ones
   at the same level, and [IUniv] is below the strict universes only.
   [Prop ℓ ≤ Set ℓ] and [Propω ≤ Setω], but no Set is below [Propω]. *)
let compare_sorts ~omega_in_omega levels left right =
  match (left, right) with
  | (Term.VUniverse left | Term.VProposition left), Term.VUniverse right ->
      levels left right
  | Term.VProposition left, Term.VProposition right -> levels left right
  | ( (Term.VUniverse left | Term.VProposition left | Term.VStrict left),
      Term.VStrict right ) ->
      levels left right
  | (Term.VOmega left | Term.VProposition_omega left), Term.VOmega right
  | Term.VProposition_omega left, Term.VProposition_omega right ->
      left <= right || omega_in_omega
  | ( (Term.VOmega left | Term.VStrict_omega left | Term.VProposition_omega left),
      Term.VStrict_omega right ) ->
      left <= right || omega_in_omega
  | (Term.VUniverse _ | Term.VProposition _), Term.VOmega _
  | Term.VProposition _, Term.VProposition_omega _ ->
      true
  | ( (Term.VUniverse _ | Term.VProposition _ | Term.VStrict _),
      Term.VStrict_omega _ ) ->
      true
  | ( Term.VInterval_universe,
      (Term.VInterval_universe | Term.VStrict _ | Term.VStrict_omega _) ) ->
      true
  | Term.VLevel_universe, Term.VLevel_universe -> true
  (* [SizeUniv] is related to no other sort. *)
  | Term.VSize_universe, Term.VSize_universe -> true
  | _ -> false

let sort_leq ~convertible st level left right =
  compare_sorts ~omega_in_omega:st.Term.omega_in_omega
    (level_leq ~convertible st level)
    left right

let constrain_sort_leq ~convertible ~equate st level left right =
  if
    not
      (compare_sorts ~omega_in_omega:st.Term.omega_in_omega
         (fun left right ->
           constrain_level_leq ~convertible ~equate st level left right;
           true)
         left right)
  then raise Term.Mismatch

(* An equation encoding a level inequality is [a ⊔ b = b]. A missing
   level mentioned only on the maximum side has zero as a solution of
   that bound. Other kinds of pending constraints can determine it. *)
let level_can_default ~convertible st id =
  let upper_bound level lower upper =
    let is_level = function Term.VLevel _ -> true | _ -> false in
    (not (Eval.readback_has_meta st level (( = ) id) upper))
    && is_level (Eval.force st lower)
    && level_leq ~convertible st level upper lower
  in
  (not
     (Term.meta_frozen st id || Term.meta_solved st id
    || st.Term.metas.(id).kept))
  && List.for_all
       (fun (constraint_ : Term.postponed) ->
         Term.tick st;
         let { Term.level; left; right; guarded; _ } = constraint_ in
         let mentions = Eval.readback_has_meta st level (( = ) id) in
         (not (mentions left || mentions right))
         || (not guarded)
            && (upper_bound level left right || upper_bound level right left))
       st.postponed

let default_level_arity st id = st.Term.metas.(id).default_level_arity

let default_level st id arity =
  ignore (Metavariables.install st id arity (Term.Def Term.level_zero))

let is_level_equation st (equation : Term.postponed) =
  let level value =
    match Eval.force st value with
    | Term.VLevel _ -> true
    | Term.VFlex (id, _) -> default_level_arity st id >= 0
    | _ -> false
  in
  (not equation.guarded) && (level equation.left || level equation.right)

(* The solving steps of upstream's [leqLevel], applied before a universe
   check. A comparison [a ≤ b] is split and shifted down as upstream does:
   a maximum below a single component compares each of its components,
   and a common offset is subtracted from both sides. A component below
   [0] must be [0], so a metavariable there is solved, unless [open_sort]
   holds of it: such a level stands for an unknown sort, upstream's sort
   metavariable, whose universe check waits. The comparison itself is
   still decided by [level_leq], which this never weakens: every step
   only assigns a metavariable a value the order forces. *)
let rec solve_level_leq ~try_equate ~open_sort st level left right =
  Term.tick st;
  let ((left_constant, left_atoms) as left_view) = Eval.level_view st left in
  let ((_, right_atoms) as right_view) = Eval.level_view st right in
  (* Upstream's [levelMaxView]: a closed component appears only when it is
     positive or the level has no atoms. *)
  let components (constant, atoms) =
    List.length atoms + if constant > 0 || atoms = [] then 1 else 0
  in
  let lower_bound (constant, atoms) =
    List.fold_left (fun bound (_, offset) -> max bound offset) constant atoms
  in
  (* Upstream's [levelPlusView]: the offset every component shares. *)
  let shared (constant, atoms) =
    match atoms with
    | [] -> constant
    | _ ->
        let least =
          List.fold_left
            (fun least (_, offset) -> min least offset)
            max_int atoms
        in
        if constant > 0 then min constant least else least
  in
  let neutral (atom, _) =
    match Eval.force st atom with Term.VRigid _ -> true | _ -> false
  in
  match (left_view, right_view) with
  | (0, []), _ -> ()
  | _, (0, []) ->
      List.iter
        (fun (atom, offset) ->
          let open_atom =
            match Eval.force st atom with
            | Term.VFlex (meta, _) -> open_sort meta
            | _ -> false
          in
          if offset = 0 && not open_atom then
            ignore (try_equate st level atom Term.zero_level))
        left_atoms
  | (_, []), _ when left_constant <= lower_bound right_view -> ()
  | _
    when List.for_all neutral right_atoms
         && lower_bound left_view > lower_bound right_view ->
      ()
  | _ when components left_view > 1 && components right_view = 1 ->
      if left_constant > 0 then
        solve_level_leq ~try_equate ~open_sort st level
          (Term.VLevel (left_constant, []))
          right;
      List.iter
        (fun (atom, offset) ->
          solve_level_leq ~try_equate ~open_sort st level
            (Eval.level_shift st atom offset)
            right)
        left_atoms
  | _ ->
      let shift = min (shared left_view) (shared right_view) in
      if shift > 0 then
        let lower (constant, atoms) =
          Eval.level_make
            (max 0 (constant - shift))
            (List.map (fun (atom, offset) -> (atom, offset - shift)) atoms)
        in
        solve_level_leq ~try_equate ~open_sort st level (lower left_view)
          (lower right_view)

(* Solve what [sort_leq] would require of the levels of two sorts. *)
let solve_sort_leq ~try_equate ~open_sort st level left right =
  let (_ : bool) =
    compare_sorts ~omega_in_omega:st.Term.omega_in_omega
      (fun left right ->
        solve_level_leq ~try_equate ~open_sort st level left right;
        true)
      left right
  in
  ()

let[@zero_alloc strict] outer_level_atom level (value @ local) =
  match value with
  | Term.VRigid (slot, []) -> slot < level
  | Term.VFlex (_, []) -> true
  | _ -> false

let[@zero_alloc strict] rec outer_level_atoms level (atoms @ local) =
  match atoms with
  | [] -> true
  | (atom, _) :: rest ->
      outer_level_atom level atom && outer_level_atoms level rest

let eval_strengthened st level term =
  let rec environment count =
    if count < 0 then []
    else
      { Term.operand_raw = Term.VRigid (count, []) } :: environment (count - 1)
  in
  Eval.eval st
    ({ Term.operand_raw = Term.zero_level } :: environment (level - 1))
    term

let strengthen_level st level value =
  eval_strengthened st level (Eval.quote st (level + 1) value)

let strengthen_codomain_level st level value =
  let value = Eval.force st value in
  let independent =
    match value with
    | Term.VLevel (_, atoms) -> outer_level_atoms level atoms
    | atom -> outer_level_atom level atom
  in
  (* Absolute levels of bare outer variables survive removing the
     innermost binder. Their maximum already belongs to the outer scope. *)
  if independent then Some value
  else
    let term = Eval.quote st (level + 1) value in
    if Term.free_in 0 term then None else Some (eval_strengthened st level term)

(* The sort of a function type whose codomain sort lives under the bound
   variable. A codomain level that depends on that variable has no finite
   level, so the function type lives in Setω, or Propω for a family of
   propositions. As upstream's [funUniv], the kind is the codomain's. *)
let rec pi_sort st level domain codomain =
  let strict = function
    | Term.VStrict _ | Term.VStrict_omega _ -> true
    | _ -> false
  in
  let omega = function
    | Term.VOmega index
    | Term.VStrict_omega index
    | Term.VProposition_omega index ->
        index
    | _ -> 0
  in
  (* As [funUniv], a function type has the kind of its codomain's sort
     unless either side is strict. *)
  let omega_sort index =
    if strict domain || strict codomain then Term.VStrict_omega index
    else
      match codomain with
      | Term.VProposition _ | Term.VProposition_omega _ ->
          Term.VProposition_omega index
      | _ -> Term.VOmega index
  in
  match (domain, codomain) with
  (* A function from sizes has the sort of its codomain, and a function
     from a small sort into sizes is a size function. *)
  | ( Term.VSize_universe,
      (Term.VUniverse _ | Term.VProposition _ | Term.VStrict _) ) ->
      pi_sort st level (Term.VUniverse Term.zero_level) codomain
  | Term.VSize_universe, codomain -> codomain
  | ( ( Term.VUniverse _ | Term.VProposition _ | Term.VStrict _
      | Term.VInterval_universe | Term.VLevel_universe ),
      Term.VSize_universe ) ->
      Term.VSize_universe
  | ( ( Term.VOmega index
      | Term.VStrict_omega index
      | Term.VProposition_omega index ),
      Term.VSize_universe ) ->
      omega_sort index
  (* Upstream's [funSort]: [IUniv] behaves like [SSet], except that
     functions from the interval into a universe stay in that universe. *)
  | Term.VInterval_universe, Term.VInterval_universe ->
      Term.VStrict Term.zero_level
  | ( Term.VInterval_universe,
      (Term.VUniverse right | Term.VProposition right | Term.VStrict right) )
    -> (
      match strengthen_codomain_level st level right with
      | Some right -> (
          match codomain with
          | Term.VUniverse _ -> Term.VUniverse right
          | Term.VProposition _ -> Term.VProposition right
          | _ -> Term.VStrict right)
      | None -> Term.VStrict_omega 0)
  | ( Term.VInterval_universe,
      ( Term.VOmega index
      | Term.VStrict_omega index
      | Term.VProposition_omega index ) )
  | ( ( Term.VOmega index
      | Term.VStrict_omega index
      | Term.VProposition_omega index ),
      Term.VInterval_universe ) ->
      Term.VStrict_omega index
  | ( (Term.VUniverse left | Term.VProposition left | Term.VStrict left),
      Term.VInterval_universe ) ->
      Term.VStrict left
  | (Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _), _
  | _, (Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _) ->
      omega_sort (max (omega domain) (omega codomain))
  (* Among small sorts, only LevelUniv can quantify into LevelUniv.
     Quantifying over LevelUniv into an ordinary universe yields an omega. *)
  | Term.VLevel_universe, Term.VLevel_universe -> Term.VLevel_universe
  | _, Term.VLevel_universe | Term.VLevel_universe, Term.VInterval_universe ->
      raise Term.Invalid_function_sort
  | ( Term.VLevel_universe,
      (Term.VUniverse _ | Term.VProposition _ | Term.VStrict _) ) ->
      omega_sort 0
  | ( (Term.VUniverse left | Term.VProposition left | Term.VStrict left),
      (Term.VUniverse right | Term.VProposition right | Term.VStrict right) )
    -> (
      match strengthen_codomain_level st level right with
      | Some right -> (
          let level = Eval.level_maximum st left right in
          if strict domain || strict codomain then Term.VStrict level
          else
            match codomain with
            | Term.VProposition _ -> Term.VProposition level
            | _ -> Term.VUniverse level)
      | None -> omega_sort 0)

let successor_sort st = function
  | Term.VUniverse level | Term.VProposition level ->
      Term.VUniverse (Eval.level_successor st level)
  | Term.VOmega level | Term.VProposition_omega level -> Term.VOmega (level + 1)
  | Term.VStrict level -> Term.VStrict (Eval.level_successor st level)
  | Term.VStrict_omega level -> Term.VStrict_omega (level + 1)
  | Term.VInterval_universe -> Term.VStrict (Term.VLevel (1, []))
  | Term.VLevel_universe -> Term.VUniverse (Term.VLevel (1, []))
  | Term.VSize_universe -> Term.VOmega 0

(* A binary record builder may receive the same solved universe
   twice where another call receives the two components of its join.
   Do not compare the images until the open level settles. The caller
   must queue the complete equation, including both value arguments. *)
let repeated_join same st left right xs ys =
  match (left, right, xs, ys) with
  | ( (Term.VFlex (m, _) as total),
      ((Term.VFlex _ | Term.VRigid (_, [])) as atom),
      Term.EApp { operand_raw = Term.VFlex (n, _) as repeated } :: prefix,
      Term.EApp { operand_raw = Term.VLevel (0, [ (_, 0); (_, 0) ]) as pair }
      :: other )
    when Term.meta_solved st m && Term.meta_solved st n && same st prefix other
    ->
      let joined = Eval.force st total in
      let waiting =
        match (joined, atom) with
        | ( Term.VLevel
              (0, [ (Term.VFlex _, 0); (Term.VFlex _, 0); (Term.VFlex _, 0) ]),
            Term.VFlex (id, _) ) ->
            not (Term.meta_solved st id)
        | ( Term.VLevel
              (0, [ (Term.VFlex (id, _), 0); (Term.VRigid (i, []), 0) ]),
            Term.VRigid (j, []) )
        | ( Term.VLevel
              (0, [ (Term.VRigid (i, []), 0); (Term.VFlex (id, _), 0) ]),
            Term.VRigid (j, []) ) ->
            i = j && not (Term.meta_solved st id)
        | _ -> false
      in
      waiting
      && same st
           (Term.spine_of [ joined; joined ])
           (Term.spine_of
              [ Eval.force st repeated; Eval.level_maximum st pair atom ])
  | _ -> false

(* A section of a binary record builder can leave its second universe
   applied to an entire record. Wait for the independent section
   constraint instead of traversing every proof in the result. *)
let section_level same st op a b l r xs ys =
  match (a, b, l, r, xs, ys) with
  | ( Term.EApp { operand_raw = Term.VCall (f, _, _) },
      Term.EApp { operand_raw = Term.VCall (g, _, _) },
      Term.VFlex (alias, args),
      Term.VRigid (slot, []),
      Term.EApp level :: prefix,
      Term.EApp target :: other )
    when f = g && Term.meta_solved st alias && same st prefix other && f >= 0
         && f < st.Term.scope.completed_globals -> (
      match Eval.force st l with
      | Term.VFlex
          ( m,
            Term.EApp { operand_raw = Term.VCall (id, _, Term.VCon _) } :: outer
          )
        when id = op && (not (Term.meta_solved st m)) && same st outer args -> (
          match (Eval.force st level.operand_raw, target.operand_raw) with
          | Term.VRigid (i, []), Term.VRigid (j, []) -> i = j && j = slot
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A type and its predicate can both repeat a universe join already
   delayed by their enclosing record. Keep each original application
   until that same equation can be retried. Never infer the inputs
   from a possibly non-injective image. *)
let pending_parameters st level left right =
  match (left, right) with
  | ( Term.VCall (i, [ Term.EApp a; Term.EApp b ], _),
      Term.VCall (j, [ Term.EApp x; Term.EApp y ], _) )
    when i = j && i >= 0
         && i < st.Term.scope.completed_globals
         && st.call_inference = Term.Lossy
         && st.solution_trail = None && st.postponed <> [] && st.faces.path < 0
         && st.operand_capture = None && st.retain_calls
         && not (Eval.rewriting_active st) ->
      let flexible = function
        | Term.VLevel (0, [ (Term.VFlex (m, _), 0); (Term.VFlex (n, _), 0) ]) ->
            not (Term.meta_solved st m || Term.meta_solved st n)
        | _ -> false
      in
      let p = a.operand_raw and q = x.operand_raw in
      let same = Unify_spines.matching_equations st 64 p q in
      let rec waiting room = function
        | (eq : Term.postponed) :: rest when room > 0 ->
            Term.tick st;
            ((not eq.guarded) && eq.level = level && same eq.left eq.right)
            || waiting (room - 1) rest
        | _ -> false
      in
      let rigid = function
        | Term.VLevel (0, [ (Term.VRigid (_, []), 0); (Term.VRigid (_, []), 0) ])
          ->
            true
        | _ -> false
      in
      ((flexible p && rigid q) || (flexible q && rigid p))
      && same b.operand_raw y.operand_raw
      && waiting 4 st.postponed
  | _ -> false

(* A binary operation can copy a universe through an entire record.
   When a solved alias exposes the same application except for i vs
   i ⊔ ?m, wait for the level. Retry the original equation, since the
   operation need not be injective in that argument. *)
let waits_on_join same st x y =
  let bound a b =
    match (a, b) with
    | ( Term.VRigid (i, []),
        Term.VLevel (0, [ (Term.VRigid (j, []), 0); (Term.VFlex (m, _), 0) ]) )
    | ( Term.VRigid (i, []),
        Term.VLevel (0, [ (Term.VFlex (m, _), 0); (Term.VRigid (j, []), 0) ]) )
      ->
        i = j && not (Term.meta_solved st m)
    | _ -> false
  in
  match (x, y) with
  | ( Term.VCall (i, a :: b :: Term.EApp c :: xs, Term.VCon (p, _)),
      Term.VCall (j, u :: v :: Term.EApp w :: ys, Term.VCon (q, _)) )
    when i = j && p = q && p >= 0
         && p < st.Term.scope.completed_globals
         && i >= 0
         && i < st.Term.scope.completed_globals
         && st.call_inference = Term.Lossy
         && st.faces.path < 0 && st.operand_capture = None && st.retain_calls
         && (not (Eval.rewriting_active st))
         && Term.eta_record st (Term.constructor_info st p).datatype ->
      let l = c.operand_raw and r = w.operand_raw in
      let repeated = repeated_join same st in
      section_level same st i a u l r xs ys
      || section_level same st i u a r l ys xs
      || st.Term.solution_trail = None
         && (((bound l r || bound r l) && same st (a :: b :: xs) (u :: v :: ys))
            || repeated l r xs ys || repeated r l ys xs)
  | _ -> false

(* The first field of a dependent pair can fix a section argument
   while leaving its universe join open. Check that field before the
   dependent proof. Once the section is shared, retry the entire
   equation when the level settles. No injectivity is assumed. *)
let compare_section_pair same (engine : Unify_spines.engine) st level left right
    x y =
  let section l r xs ys =
    match (l, r, xs, ys) with
    | ( Term.VFlex (m, args),
        Term.VFlex
          ( n,
            Term.EApp
              { operand_raw = Term.VCon _ | Term.VCall (_, _, Term.VCon _) }
            :: outer ),
        Term.EApp { operand_raw = Term.VLevel (0, [ (_, 0); (_, 0) ]) }
        :: prefix,
        Term.EApp { operand_raw = Term.VRigid (_, []) } :: other )
      when m <> n
           && (not (Term.meta_solved st n))
           && same st args outer && same st prefix other -> (
        if not (Term.meta_solved st m) then `Open
        else
          match Eval.force st l with
          | Term.VFlex (id, _) when id = n -> `Shared
          | _ -> `Other)
    | _ -> `Other
  in
  match (x, y) with
  | ( Term.VCall
        (i, _ :: _ :: Term.EApp a :: xs, Term.VCon (p, [ proof; carrier ])),
      Term.VCall
        (j, _ :: _ :: Term.EApp u :: ys, Term.VCon (q, [ other; first ])) )
    when i = j && p = q && p >= 0
         && p < st.Term.scope.completed_globals
         && i >= 0
         && i < st.scope.completed_globals
         && st.call_inference = Term.Lossy
         && st.faces.path < 0 && st.operand_capture = None && st.retain_calls
         && (not (Eval.rewriting_active st))
         && Term.eta_record st (Term.constructor_info st p).datatype -> (
      let l = a.operand_raw and r = u.operand_raw in
      let state () =
        match section l r xs ys with
        | `Other -> section r l ys xs
        | status -> status
      in
      let defer () = engine.postpone st Solve level left right in
      match state () with
      | `Other -> false
      | `Shared ->
          defer ();
          true
      | `Open ->
          Term.tick st;
          Term.enter st;
          let pending = st.postponed in
          let field a b =
            engine.unify st Solve level (Eval.force_operand st a)
              (Eval.force_operand st b)
          in
          field carrier first;
          if st.postponed != pending && state () = `Shared then defer ()
          else field proof other;
          st.depth <- st.depth - 1;
          true)
  | _ -> false
