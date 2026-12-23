(* In the interpretation of a container, comparison sees only the
   shape and the position at a fresh shape. Together these observations
   determine an eta pair. Its type also determines the two levels which
   can occur only under joins in the class. *)
let remember_record records fresh (binder : Term.binder) domain =
  let argument = fresh binder domain in
  (match domain with
  | Term.VDef (id, _) when id >= 0 && binder.visibility = Term.Implicit ->
      records := (argument, domain) :: !records
  | _ -> ());
  argument

let track ~bound records fresh =
  if bound then remember_record records fresh else fresh

(* A pending equation read once, with both sides forced. *)
type equation = { depth : int; left : Term.value; right : Term.value }

(* The newest of the equations added since [before]. *)
let recent_equations st before =
  let rec collect remaining found pending =
    if pending == before || remaining = 0 then found
    else
      match pending with
      | [] -> found
      | (equation : Term.postponed) :: rest ->
          Term.tick st;
          let found =
            if equation.guarded then found
            else
              {
                depth = equation.level;
                left = Eval.force st equation.left;
                right = Eval.force st equation.right;
              }
              :: found
          in
          collect (remaining - 1) found rest
  in
  collect 32 [] st.Term.postponed

let rec same_inputs st xs ys =
  match (xs, ys) with
  | [], [] -> true
  | Term.EApp x :: xs, Term.EApp y :: ys -> (
      Term.tick st;
      match (Eval.force_operand st x, Eval.force_operand st y) with
      | Term.VRigid (a, []), Term.VRigid (b, []) ->
          a = b && same_inputs st xs ys
      | _ -> false)
  | _ -> false

(* The second projection applied to the variable bound last, with the
   eliminations before it. *)
let position st depth = function
  | Term.EApp point :: Term.EProj (1, projection) :: rest -> (
      match Eval.force st (Eval.force_operand st point) with
      | Term.VRigid (slot, []) when slot = depth - 1 -> Some (projection, rest)
      | _ -> None)
  | _ -> None

(* An argument [meta] of the record type [data], applied to [inputs]. *)
type argument = {
  e : Session.state;
  data : int;
  meta : int;
  inputs : Term.elim list;
}

let is_field { e; data; _ } index projection =
  Session.Ids.find_opt e.session.fields projection = Some (data, index)

(* The variable whose first field the argument's first field equals. *)
let owner_of_shape ({ e; meta; inputs; _ } as argument) (ctx : Context.t)
    { depth; left; right } =
  let core = e.core in
  let is_shape found p q spine =
    meta = found && p = q && is_field argument 0 p
    && same_inputs core inputs spine
  in
  Term.tick core;
  match (left, right) with
  | ( Term.VFlex (found, Term.EProj (0, p) :: spine),
      Term.VFlex (owner, [ Term.EProj (0, q) ]) )
    when is_shape found p q spine && Term.meta_frozen core owner ->
      Some (depth, Term.VFlex (owner, []))
  | ( Term.VFlex (found, Term.EProj (0, p) :: spine),
      Term.VRigid (owner, [ Term.EProj (0, q) ]) )
    when is_shape found p q spine && owner >= 0 && owner < ctx.level ->
      Some (depth, Term.VRigid (owner, []))
  | _ -> None

(* Whether the second fields agree as well, at a fresh first field. *)
let same_position ({ e; meta; inputs; _ } as argument) owner level
    { depth; left; right } =
  let core = e.core in
  Term.tick core;
  let matches xs ys =
    match (position core depth xs, position core depth ys) with
    | Some (p, xs), Some (q, []) ->
        p = q && is_field argument 1 p && same_inputs core inputs xs
    | _ -> false
  in
  depth = level + 1
  &&
  match (left, right, owner) with
  | Term.VFlex (a, xs), Term.VFlex (b, ys), Term.VFlex (found, [])
  | Term.VFlex (a, xs), Term.VRigid (b, ys), Term.VRigid (found, []) ->
      meta = a && b = found && matches xs ys
  | _ -> false

let infer_record e (ctx : Context.t) before records equate =
  let core = e.Session.core in
  let pending = recent_equations core before in
  let solve argument input domain =
    match
      ( List.find_map (owner_of_shape argument ctx) pending,
        Session.datatype_of e argument.data )
    with
    | ( Some (level, owner),
        Some ({ record = true; eta = true; defined = true; _ } as info) )
      when (Session.constructor_of e info.constructors.(0)).fields = 2
           && List.exists (same_position argument owner level) pending -> (
        match Session.type_of e ctx owner with
        | Some (Term.VDef (id, _) as actual) when id = argument.data ->
            equate domain actual;
            equate input owner
        | _ -> ())
    | _ -> ()
  in
  let check (term, domain) =
    Term.tick core;
    match (Session.eval e ctx term, domain) with
    | (Term.VFlex (meta, inputs) as input), Term.VDef (data, _)
      when not (Term.meta_solved core meta) ->
        solve { e; data; meta; inputs } input domain
    | _ -> ()
  in
  List.iter check records

let complete_records e ctx before records equate =
  if
    records <> []
    && e.Session.core.postponed != before
    && Options.cubical e.options <> `None
    && e.core.operand_capture = None
    && not (Options.cumulativity e.options || Eval.rewriting_active e.core)
  then infer_record e ctx before records equate
