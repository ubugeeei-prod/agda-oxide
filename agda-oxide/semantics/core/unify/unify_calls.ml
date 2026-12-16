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
       (* Structural [=] identifies the two float zeros, which Agda's
          [doubleDenotEq] distinguishes. *)
       | Term.VLit i, Term.VLit j -> Term.equal_literals i j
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

(* Prefix projections may keep the defining call around their value. *)
let field_value st cell =
  match Eval.force_operand st cell with
  | Term.VCall (_, _, field) -> field
  | field -> field

(* A retained argument can be an eta expansion of one unknown record.
   Find a candidate in the first field, then require every projection
   to lead back to that same application, in declaration order. *)
let record_argument st constructor fields =
  let rec first fuel = function
    | _ when fuel = 0 -> Null
    | [ field ] -> (
        match field_value st field with
        | Term.VFlex (id, Term.EProj (0, _) :: spine)
          when not (Term.meta_solved st id) ->
            This (Term.VFlex (id, spine))
        | _ -> Null)
    | _ :: tail -> first (fuel - 1) tail
    | [] -> Null
  in
  match first 64 fields with
  | This (Term.VFlex (id, spine) as candidate) ->
      let start = st.Term.fuel in
      let rec record constructor fields path =
        let data = (Term.constructor_info st constructor).Term.datatype in
        let info = Term.datatype_info st data in
        (* A constructor stores the last field first. *)
        let rec check count = function
          | [] -> count = 0
          | _ when count <= 0 || start - st.fuel >= budget -> false
          | field :: rest ->
              Term.tick st;
              let index = count - 1 in
              let prefix =
                Term.EProj (index, info.projections.(index)) :: path
              in
              (match field_value st field with
              | Term.VFlex (other, actual) ->
                  other = id && same_arguments st actual prefix
              | Term.VCon (child, inner) -> record child inner prefix
              | _ -> false)
              && check index rest
        in
        info.defined && Term.eta_record st data
        && check (Array.length info.projections) fields
      in
      if record constructor fields spine then This candidate else Null
  | _ -> Null

let contract st value other =
  match (value, other) with
  | Term.VCon (constructor, fields), (Term.VRigid (_, []) | Term.VCon _) -> (
      match record_argument st constructor fields with
      | This arg -> arg
      | Null -> value)
  | _ -> value

(* Only a rollback-capable comparison may propose an assignment. *)
let[@inline] record_arguments st left right =
  if
    st.Term.call_inference = Term.Lossy
    && st.solution_trail <> None && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then #(contract st left right, contract st right left)
  else #(left, right)
