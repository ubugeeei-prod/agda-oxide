module Spines = Unify_spines

(* Keep products factored until a complete clause is ready. Appending a
   list at each meet or join copies the same prefix quadratically on a
   left-associated input. The two stacks below also keep the traversal off
   the call stack. Preserve left-major product order, duplicate clauses,
   and both polarities of a variable. Only face assignment drops conflicts. *)
module Interval_form = struct
  type formula =
    | Zero
    | One
    | Atom of (Term.value * bool)
    | Product of formula * formula
    | Sum of formula * formula

  type pending =
    | Done
    | Left of Term.value * bool * bool * pending
    | Right of formula * bool * pending

  let clauses st root =
    let rec visit term rest rev length choices acc =
      Term.tick st;
      match term with
      | Zero -> resume choices acc
      | One -> next rest rev length choices acc
      | Atom literal -> next rest (literal :: rev) (length + 1) choices acc
      | Product (a, b) -> visit a (b :: rest) rev length choices acc
      | Sum (a, b) ->
          visit a rest rev length ((b, rest, rev, length) :: choices) acc
    and next rest rev length choices acc =
      match rest with
      | t :: rest -> visit t rest rev length choices acc
      | [] ->
          Term.charge st length;
          resume choices (List.rev rev :: acc)
    and resume choices acc =
      match choices with
      | [] -> List.rev acc
      | (t, rest, rev, length) :: choices -> visit t rest rev length choices acc
    in
    visit root [] [] 0 [] []

  let form st value =
    let rec read value positive pending =
      Term.tick st;
      let value = Eval.force st value in
      match Eval.interval_view st value with
      | Eval.Interval_endpoint endpoint ->
          finish
            (if endpoint = Term.Interval_one = positive then One else Zero)
            pending
      | Eval.Interval_complement inner -> read inner (not positive) pending
      | Eval.Interval_meet (left, right) ->
          read right positive (Left (left, positive, positive, pending))
      | Eval.Interval_join (left, right) ->
          read right positive (Left (left, positive, not positive, pending))
      | Eval.Interval_atom -> (
          let literal = (value, positive) in
          match pending with
          | Done -> [ [ literal ] ]
          | _ -> finish (Atom literal) pending)
    and finish term = function
      | Done -> (
          match term with
          | Zero -> []
          | One -> [ [] ]
          | Atom literal -> [ [ literal ] ]
          | Product (Atom a, Atom b) ->
              Term.charge st 2;
              [ [ a; b ] ]
          | Sum (Atom a, Atom b) -> [ [ a ]; [ b ] ]
          | _ -> clauses st term)
      | Left (left, positive, product, rest) ->
          read left positive (Right (term, product, rest))
      | Right (right, product, rest) ->
          let combined =
            match (term, right) with
            | Zero, x | x, Zero -> if product then Zero else x
            | (One, x | x, One) when product -> x
            | _ -> if product then Product (term, right) else Sum (term, right)
          in
          finish combined rest
    in
    read value true Done
end

let interval_form = Interval_form.form

(* Keep the order of first occurrences, even on sparse levels. A short
   clause needs no index. Otherwise use at most one byte per literal and
   a balanced tree for variables outside this range. *)
module Face_slots = Map.MakePortable (Int)

let face_assignment st (inspect @ local) clause =
  let module Slots = Face_slots in
  let add map i positive previous =
    match previous with
    | Some b when b <> positive -> None
    | Some _ -> Some map
    | None -> Some ((i, positive) :: map)
  in
  let rec walk (lookup @ local) map = function
    | [] -> Some map
    | (atom, positive) :: rest -> (
        match inspect atom with
        | Term.VRigid (i, []) -> (
            match add map i positive (lookup map i positive) with
            | None -> None
            | Some map -> walk lookup map rest)
        | _ -> walk lookup map rest)
  in
  if List.compare_length_with clause 8 < 0 then
    walk (fun map i _ -> List.assoc_opt i map) [] clause [@nontail]
  else
    let dense = Bytes.make (min 65536 (List.length clause)) '\000' in
    let sparse = ref (Slots.of_list []) in
    let lookup _ i positive =
      Term.tick st;
      if i >= 0 && i < Bytes.length dense then
        match Bytes.get dense i with
        | '\000' ->
            Bytes.set dense i (if positive then '\002' else '\001');
            None
        | c -> Some (c = '\002')
      else
        match Slots.find_opt i !sparse with
        | Some _ as old -> old
        | None ->
            sparse := Slots.add i positive !sparse;
            None
    in
    walk lookup [] clause [@nontail]

(* For a large rigid DNF, attach each right clause to one of its least
   frequent signed variables. A matching left clause must contain that
   pivot. Stamps make the remaining literal tests constant time. No
   complement law or consistency check applies to De Morgan equality. *)
module Rigid_clauses = struct
  type literal = {
    mutable count : int;
    mutable seen : int;
    mutable clauses : literal list list;
  }

  let large form =
    List.compare_length_with form 8 >= 0
    || List.exists (fun c -> List.compare_length_with c 8 >= 0) form

  let below st level left right =
    let module Slots = Face_slots in
    let exception General in
    let exception Top in
    let fresh () = { count = 0; seen = 0; clauses = [] } in
    let missing = fresh () in
    let width =
      List.fold_left
        (fun count c ->
          Term.tick st;
          min 65536 (count + List.length c))
        0 right
    in
    let size = min width (max 0 level) in
    let dense = Array.make (2 * size) missing in
    let sparse = ref (Slots.of_list []) in
    let slot create = function
      | Term.VRigid (i, []), p -> (
          Term.tick st;
          if i >= 0 && i < size then (
            let key = (2 * i) + Bool.to_int p in
            if create && dense.(key) == missing then dense.(key) <- fresh ();
            dense.(key))
          else
            match Slots.find_opt i !sparse with
            | Some (yes, no) -> if p then yes else no
            | None when create ->
                let yes = fresh () and no = fresh () in
                sparse := Slots.add i (yes, no) !sparse;
                if p then yes else no
            | None -> missing)
      | _ -> raise General
    in
    let register atom =
      let x = slot true atom in
      x.count <- x.count + 1;
      x
    in
    let attach = function
      | [] -> raise Top
      | first :: rest as clause ->
          let pivot =
            List.fold_left
              (fun x y -> if x.count <= y.count then x else y)
              first rest
          in
          pivot.clauses <- clause :: pivot.clauses
    in
    let covers stamp clause =
      let mark pivots atom =
        let x = slot false atom in
        if x == missing || x.seen = stamp then pivots
        else (
          x.seen <- stamp;
          if x.clauses = [] then pivots else x.clauses :: pivots)
      in
      let pivots = List.fold_left mark [] clause in
      List.exists
        (List.exists
           (List.for_all (fun x ->
                Term.tick st;
                x.seen = stamp)))
        pivots
    in
    let rec all stamp = function
      | [] -> true
      | clause :: rest ->
          Term.tick st;
          covers stamp clause && all (stamp + 1) rest
    in
    try
      right |> List.map (List.map register) |> List.iter attach;
      Some (all 1 left)
    with
    | General -> None
    | Top -> Some true
end

let same_interval_term st level left right =
  Term.tick st;
  Term.equal_terms (Eval.quote st level left) (Eval.quote st level right)

let interval_blocked st value =
  match Eval.force st value with
  | Term.VFlex _ -> true
  | Term.VBlocked (_, _, blocker) -> blocker <> Term.rigid
  | _ -> false

(* The assignments of endpoints to variables that make an interval value
   [i1]: one for each conjunction of its normal form whose variables are
   consistent. As in upstream's [forallFaceMaps], an atom that is no
   variable stays an assumption of its conjunction and assigns nothing.
   [None] when an atom waits for a metavariable. *)
let face_maps st value =
  let form = interval_form st value in
  if List.exists (List.exists (fun (atom, _) -> interval_blocked st atom)) form
  then None
  else
    Some (List.filter_map (fun clause -> face_assignment st Fun.id clause) form)

let interval_expression st value =
  match Eval.interval_view st value with
  | Eval.Interval_atom -> false
  | _ -> true

let interval_canonical form =
  List.for_all
    (List.for_all (fun (atom, _) ->
         match atom with Term.VRigid (_, []) -> true | _ -> false))
    form

(* Upstream's [compareInterval]. Two interval expressions are equal when
   each is below the other in the free De Morgan algebra over their atoms,
   which holds when every conjunction of one disjunctive normal form is below
   a conjunction of the other. An expression that waits for a metavariable is
   compared as it stands, and otherwise waits. Unequal forms of bare
   variables differ for good; with other atoms they wait, as upstream. *)
let rec unify_interval (engine : Spines.engine) st (mode @ local) level left
    right =
  (* The only nullary interval expressions are endpoints. Two copies of
     the same endpoint have identical normal forms and no blockers. *)
  if
    match (left, right) with
    | Term.VDef (i, []), Term.VDef (j, []) -> i = j
    | _ -> false
  then ()
  else if interval_blocked st left || interval_blocked st right then (
    if not (same_interval_term st level left right) then
      engine.postpone st mode level left right)
  else
    let left_form = interval_form st left
    and right_form = interval_form st right in
    if
      not
        (interval_below engine st level left_form right_form
        && interval_below engine st level right_form left_form)
    then
      if interval_canonical left_form && interval_canonical right_form then
        raise Term.Mismatch
      else engine.postpone st mode level left right

(* [left ≤ right]: every conjunction on the left is below some conjunction on
   the right, that is, contains all of its literals. *)
and interval_below engine st level left right =
  let module Rigid = Rigid_clauses in
  if
    Rigid.large left && Rigid.large right
    && st.Term.operand_capture = None
    && not (Eval.rewriting_active st)
  then
    match Rigid.below st level left right with
    | Some result -> result
    | None -> general_below engine st level left right
  else general_below engine st level left right

and general_below (engine : Spines.engine) st level left right =
  let rec form_included related st level right = function
    | [] -> true
    | clause :: rest ->
        some_subclause related st level clause right
        && form_included related st level right rest
  and some_subclause related st level left = function
    | [] -> false
    | clause :: rest ->
        clause_included related st level left clause
        || some_subclause related st level left rest
  and clause_included related st level left = function
    | [] -> true
    | (atom, positive) :: rest ->
        clause_has_literal related st level atom positive left
        && clause_included related st level left rest
  and clause_has_literal related st level atom positive = function
    | [] -> false
    | (other, other_positive) :: rest ->
        Term.tick st;
        (positive = other_positive && related st level atom other)
        || clause_has_literal related st level atom positive rest
  in
  form_included engine.same st level right left

(* The boundary of one coordinate requires exactly two assignments. *)
let is_complement st i neg =
  match Eval.interval_view st (Eval.force st neg) with
  | Eval.Interval_complement inner -> (
      match Eval.force st inner with Term.VRigid (j, []) -> i = j | _ -> false)
  | _ -> false

let same_boundary st level left right =
  let coordinate face =
    match Eval.interval_view st (Eval.force st face) with
    | Eval.Interval_join (Term.VRigid (i, []), neg)
    | Eval.Interval_join (neg, Term.VRigid (i, [])) ->
        if is_complement st i neg then i else -1
    | _ -> -1
  in
  let i = coordinate left in
  i >= 0 && i < level && i = coordinate right
