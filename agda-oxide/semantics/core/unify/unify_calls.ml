(* Agda's [checkSyntacticEquality] compares two terms before reducing them.
   Two applications of one definition to syntactically equal arguments are
   convertible by congruence, whatever their unfolded images. Retained calls
   give conversion the same shortcut. The walk reads solved metavariables,
   assigns nothing and spends at most [budget] steps. A difference or an
   exhausted budget leaves ordinary conversion in charge. Identical
   values are trivially the same. *)

let budget = 256

let same_arguments st s t =
  let start = st.Term.fuel in
  let step () =
    if start - st.Term.fuel >= budget then false
    else (
      Term.tick st;
      true)
  in
  let rec expose = function
    | Term.VFlex (meta, spine) as value -> (
        match st.Term.metas.(meta).Term.solution with
        | Some solution -> expose (Eval.apply_spine st solution spine)
        | None -> value)
    | Term.VLevel _ as value -> Eval.force st value
    | value -> value
  in
  let rec same a b =
    a == b
    || step ()
       &&
       match (expose a, expose b) with
       | Term.VCall (i, s, _), Term.VCall (j, t, _) -> i = j && spine s t
       | Term.VRigid (i, s), Term.VRigid (j, t)
       | Term.VDef (i, s), Term.VDef (j, t)
       | Term.VFlex (i, s), Term.VFlex (j, t) ->
           i = j && spine s t
       | Term.VBlocked (i, s, k), Term.VBlocked (j, t, l) ->
           i = j && k = l && spine s t
       | Term.VCon (i, xs), Term.VCon (j, ys) -> i = j && cells xs ys
       | Term.VLit i, Term.VLit j -> i = j
       | Term.VLam (p, c), Term.VLam (q, d) -> p == q && closure c d
       | Term.VPi (p, x, c), Term.VPi (q, y, d) ->
           p == q && same x y && closure c d
       | Term.VSort (Term.VUniverse x), Term.VSort (Term.VUniverse y) ->
           same x y
       | Term.VLevel (i, xs), Term.VLevel (j, ys) -> i = j && levels xs ys
       | _ -> false
  and levels xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | (x, i) :: xs, (y, j) :: ys -> i = j && same x y && levels xs ys
    | _ -> false
  and cells xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | x :: xs, y :: ys ->
        same (Eval.force_operand st x) (Eval.force_operand st y) && cells xs ys
    | _ -> false
  and spine xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | Term.EApp x :: xs, Term.EApp y :: ys ->
        same (Eval.force_operand st x) (Eval.force_operand st y) && spine xs ys
    | Term.EProj (i, j) :: xs, Term.EProj (k, l) :: ys ->
        i = k && j = l && spine xs ys
    | _ -> false
  and closure (c : Term.closure) d =
    c.Term.body == d.Term.body && cells c.env d.env
  in
  st.Term.operand_capture = None && spine s t

let same_call st left right =
  left == right
  ||
  match (left, right) with
  | Term.VCall (i, s, _), Term.VCall (j, t, _) when i = j ->
      same_arguments st s t
  | _ -> false
