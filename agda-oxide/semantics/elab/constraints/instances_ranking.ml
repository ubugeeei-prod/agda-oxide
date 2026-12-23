let track_carrier_joins (e : Session.state) ~backtracking candidates =
  let general c =
    Term.tick e.core;
    Instances_candidates.overlappable c
  in
  if
    backtracking
    || List.compare_length_with candidates 1 <= 0
    || Options.cubical e.options = `None
    || not (List.exists general candidates)
  then None
  else Some (ref true)

(* Pending levels on a record can distinguish a single specialised
   method from incoherent defaults. They cannot settle an overlap
   between two coherent record methods. *)
let permits_ranking e incoherent rankable goal candidates =
  Option.fold ~none:false ~some:( ! ) rankable
  &&
  match goal with
  | Term.VDef (_, [ _; Term.EApp carrier; _ ]) -> (
      let st = e.Session.core in
      match Eval.force st (Eval.force_operand st carrier) with
      | Term.VPi _ -> true
      | Term.VDef _ ->
          let rec unique seen = function
            | [] -> seen
            | c :: rest ->
                Term.tick st;
                if incoherent c then unique seen rest
                else (not seen) && unique true rest
          in
          unique false candidates
      | _ -> false)
  | _ -> false

(* What the comparison of carriers at one goal shares. *)
type scope = {
  e : Session.state;
  (* The metavariables from [first] on belong to the candidate. *)
  first : int;
  level : int;
  before : Term.postponed list;
}

let force_operand st operand = Eval.force st (Eval.force_operand st operand)

let matching_carriers { e; level; _ } x y =
  let st = e.core in
  match (force_operand st x, force_operand st y) with
  | Term.VPi _, Term.VPi _ -> true
  | (Term.VDef (a, _) as left), (Term.VDef (b, _) as right) when a = b && a >= 0
    -> (
      match Session.datatype_of e a with
      | Some { Term.record = true; defined = true; _ } ->
          Unify.convertible st level left right
      | _ -> false)
  | _ -> false

(* A clause split can remove inaccessible slots from both spines.
   Require exactly the same decreasing slots below the extra binder. *)
let rec same_slots st upper left right =
  Term.tick st;
  match (left, right) with
  | [], [] -> true
  | Term.EApp a :: xs, Term.EApp b :: ys -> (
      match (Eval.force_operand st a, Eval.force_operand st b) with
      | Term.VRigid (i, []), Term.VRigid (j, [])
        when i = j && i >= 0 && i < upper ->
          same_slots st i xs ys
      | _ -> false)
  | _ -> false

(* Whether a spine is [args] under the last binder, or the last two. *)
let extends st level args = function
  | Term.EApp last :: rest -> (
      match Eval.force_operand st last with
      | Term.VRigid (slot, []) when slot = level - 1 -> (
          same_slots st slot args rest
          ||
          match rest with
          | Term.EApp other :: prefix when slot > 0 -> (
              match Eval.force_operand st other with
              | Term.VRigid (i, []) when i = slot - 1 ->
                  same_slots st i args prefix
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A join of outer variables and newer holes, equal to an open index. *)
let index_join st level (equation : Term.postponed) =
  match (Eval.force st equation.left, Eval.force st equation.right) with
  | Term.VLevel (0, (_ :: _ :: _ as atoms)), Term.VFlex (index, args)
    when not (Term.meta_frozen st index) ->
      let flexible = ref false in
      List.for_all
        (fun (atom, offset) ->
          Term.tick st;
          offset = 0
          &&
          match Eval.force st atom with
          | Term.VFlex (id, spine)
            when id > index && not (Term.meta_frozen st id) ->
              flexible := true;
              extends st level args spine
          | Term.VRigid (slot, []) -> slot >= 0 && slot < level - 1
          | _ -> false)
        atoms
      && !flexible
  | _ -> false

(* Whether the family's arguments are the two fields of the variable bound
   last. *)
let applied_to_pair st level first second =
  match (Eval.force_operand st first, Eval.force_operand st second) with
  | ( Term.VRigid (x, [ Term.EProj (1, _) ]),
      Term.VRigid (y, [ Term.EProj (0, _) ]) ) ->
      x = level && y = x
  | _ -> false

(* Whether the equation by itself determines the family [meta] and nothing
   else. *)
let solves_family { e; _ } meta (equation : Term.postponed) =
  let st = e.core in
  let saved = st.postponed in
  Unify.trial ~commit:false st (fun () ->
      let isolated = [ equation ] in
      st.postponed <- isolated;
      if
        not
          (Unify.try_stuck_family
             ~projection:(Session.Ids.find_opt e.session.fields)
             st
          && st.postponed == isolated && Term.meta_solved st meta
          && (match st.solution_trail with
             | Some [ (id, _) ] -> id = meta
             | _ -> false)
          && Unify.convertible st equation.level equation.left equation.right)
      then raise Term.Mismatch;
      st.postponed <- saved)
  = Unify.Fits

(* A dependent pair method compares [P (fst z) (snd z)] with a
   result that mentions z. Test reconstruction of the candidate's
   own family in isolation. Leave the original queue and assignments
   untouched for commit, including the carrier universe equation. *)
let without_family_equation ({ e; first; level; before } as scope) =
  let st = e.core in
  match st.postponed with
  | equation :: rest as saved
    when rest != before
         && equation.level = level + 1
         && (not equation.guarded) && st.operand_capture = None
         && not (Options.cumulativity e.options || Eval.rewriting_active st)
    -> (
      match (Eval.force st equation.left, Eval.force st equation.right) with
      | Term.VFlex (meta, Term.EApp a :: Term.EApp b :: _), Term.VDef _
        when meta >= first && applied_to_pair st level a b ->
          if solves_family scope meta equation then rest else saved
      | _ -> saved)
  | equations -> equations

(* Matching a specialised function domain can fix several levels
   before we compare the join. Ignore only an unguarded prefix of
   identical rigid variables, leaving the join and older queue intact. *)
let rec skip_equal ({ e; level; before; _ } as scope)
    (equations : Term.postponed list) =
  let st = e.core in
  if equations == before then equations
  else
    match equations with
    | equation :: rest
      when rest != before && equation.level = level && (not equation.guarded)
           && st.operand_capture = None -> (
        Term.tick st;
        match (Eval.force st equation.left, Eval.force st equation.right) with
        | Term.VRigid (i, []), Term.VRigid (j, []) when i = j ->
            skip_equal scope rest
        | _ -> equations)
    | _ -> equations

(* The first level of [C {u} (A : Set u) ...] is determined by A.
   For functions and matching record types the carrier sorts can
   leave a pending level equation after matching the carriers.
   Under additional binders the method level may also be a join
   waiting on an outer index. Only rank such trials when the index
   is an open prefix and the join uses outer variables and newer
   holes applied to the full context. Commit still checks both levels. *)
let carrier_join e ~first level before result goal =
  let st = e.Session.core in
  let scope = { e; first; level; before } in
  let matches side operand =
    Unify.convertible st level side (Eval.force_operand st operand)
  in
  let equates (equation : Term.postponed) left right =
    matches equation.left left && matches equation.right right
  in
  let pending = without_family_equation scope in
  match (skip_equal scope pending, result, goal) with
  | ( first :: rest,
      Term.VDef (a, [ Term.EApp i; Term.EApp x; Term.EApp u ]),
      Term.VDef (b, [ Term.EApp j; Term.EApp y; Term.EApp v ]) )
    when first.level = level && (not first.guarded) && a = b && a >= 0
         && st.operand_capture = None
         && (not (Options.cumulativity e.options || Eval.rewriting_active st))
         && matching_carriers scope x y -> (
      match (Term.global st a).type_ with
      | Term.Pi
          ( _,
            Term.Def l,
            Term.Pi (binder, Term.Sort (Term.Universe (Term.Var 0)), tail) )
        when l = Term.level_type && not binder.irrelevant -> (
          (rest == before && equates first u v)
          ||
          match tail with
          | Term.Pi (_, Term.Def l, _) when l = Term.level_type ->
              index_join st level first && equates first i j
              && (rest == before
                 ||
                 match skip_equal scope rest with
                 | carrier :: tail
                   when tail == before && carrier.level = level
                        && not carrier.guarded ->
                     equates carrier u v
                 | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false
