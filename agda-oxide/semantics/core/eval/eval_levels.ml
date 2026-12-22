module Operands = Eval_operands
module Readback = Eval_readback

let rec eval_sort (engine : Operands.engine) st env = function
  | Term.Universe level -> Term.VUniverse (engine.eval st env level)
  | Term.Proposition level -> Term.VProposition (engine.eval st env level)
  | Term.Omega level -> Term.VOmega level
  | Term.Strict level -> Term.VStrict (engine.eval st env level)
  | Term.Strict_omega level -> Term.VStrict_omega level
  | Term.Proposition_omega level -> Term.VProposition_omega level
  | Term.Interval_universe -> Term.VInterval_universe
  | Term.Level_universe ->
      if st.Term.level_universe then Term.VLevel_universe
      else Term.VUniverse Term.zero_level
  | Term.Size_universe -> Term.VSize_universe

and level_view (engine : Operands.engine) st value =
  let #(constant, atoms) = level_parts engine st value in
  (constant, atoms)

and level_parts (engine : Operands.engine) st value =
  match engine.force st value with
  | Term.VLevel (constant, atoms) -> #(constant, atoms)
  | atom -> #(0, [ (atom, 0) ])

and level_make constant atoms =
  let constant =
    if
      constant <= 0 || List.exists (fun (_, offset) -> offset >= constant) atoms
    then 0
    else constant
  in
  match atoms with
  | [ (atom, 0) ] when constant = 0 -> atom
  | _ -> Term.VLevel (constant, atoms)

and level_shift (engine : Operands.engine) st value offset =
  if offset = 0 then value
  else
    match engine.force st value with
    | Term.VLevel (constant, atoms) ->
        level_make (constant + offset)
          (List.map (fun (atom, existing) -> (atom, existing + offset)) atoms)
    (* The shifted atom already dominates the shifted zero constant. *)
    | atom -> Term.VLevel (0, [ (atom, offset) ])

and level_successor (engine : Operands.engine) st value =
  level_shift engine st value 1

and level_maximum (engine : Operands.engine) st left right =
  let #(left_constant, left_atoms) = level_parts engine st left in
  let #(right_constant, right_atoms) = level_parts engine st right in
  let rec insert atoms atom offset =
    match atoms with
    | [] -> [ (atom, offset) ]
    | ((other, existing) as entry) :: rest ->
        if same_atom engine st atom other then
          if existing >= offset then atoms else (other, offset) :: rest
        else
          let inserted = insert rest atom offset in
          if inserted == rest then atoms else entry :: inserted
  in
  let merged () =
    List.fold_left
      (fun atoms (atom, offset) -> insert atoms atom offset)
      left_atoms right_atoms
  in
  let atoms =
    match (left_atoms, right_atoms) with
    | [], atoms | atoms, [] -> atoms
    | [ ((atom, _) as entry) ], _ ->
        (* Function sorts commonly add one domain level to the codomain's
           maximum. When it is new, keep the entire codomain tail. *)
        if
          List.exists
            (fun (other, _) -> same_atom engine st atom other)
            right_atoms
        then merged ()
        else entry :: right_atoms
    | _ -> merged ()
  in
  level_make (max left_constant right_constant) atoms

(* The views have already forced their atoms. Bare variable heads have
   the same normal form exactly when their tag and identifier agree. *)
and same_atom (engine : Operands.engine) st left right =
  left == right
  ||
  match (left, right) with
  | Term.VRigid (left, []), Term.VRigid (right, [])
  | Term.VFlex (left, []), Term.VFlex (right, []) ->
      Term.tick st;
      left = right
  | (Term.VRigid (_, []) | Term.VFlex (_, [])), (Term.VRigid _ | Term.VFlex _)
  | (Term.VRigid _ | Term.VFlex _), (Term.VRigid (_, []) | Term.VFlex (_, []))
    ->
      Term.tick st;
      false
  | Term.VRigid (x, _), Term.VRigid (y, _) when x <> y ->
      Term.tick st;
      false
  | Term.VFlex (x, _), Term.VFlex (y, _)
    when x <> y && not (Term.meta_solved st x || Term.meta_solved st y) ->
      Term.tick st;
      false
  | (Term.VFlex (x, _), Term.VRigid _ | Term.VRigid _, Term.VFlex (x, _))
    when not (Term.meta_solved st x) ->
      Term.tick st;
      false
  | _ ->
      Term.equal_terms
        (Readback.quote engine st Term.unknown_level left)
        (Readback.quote engine st Term.unknown_level right)

(* Whether [id]'s type ends in [Level]: level arithmetic reads levels
   directly, so a call computing one is not deferred. *)
let returns_level st id =
  let rec codomain = function
    | Term.Pi (_, _, body) -> codomain body
    | Term.Def head -> head = Term.level_type
    | _ -> false
  in
  codomain st.Term.globals.(id).Term.type_
