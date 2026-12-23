(* A bare proof with an empty hidden domain can use the binder introduced
   by the check itself. Keep ordinary type inference first, so an operand
   whose type would still constrain an unknown family does not commit it. *)
type t = {
  actual : Term.value;
  expected : Term.value;
  value : Term.value;
  level : int;
}

let empty_witness_parameter e level actual expected =
  let core = e.Session.core in
  let neutral value =
    match Eval.force core value with
    | Term.VDef (head, arguments) | Term.VBlocked (head, arguments, _) ->
        Some (head, arguments)
    | _ -> None
  in
  let rec shared left right =
    match (left, right) with
    | Term.EApp left :: left_rest, Term.EApp right :: right_rest ->
        Term.tick core;
        let left = Eval.force_operand core left in
        let term = Eval.quote core (level + 1) left in
        Term.free_in 0 term
        && (not (Session.term_has_meta e term))
        && Unify.convertible core (level + 1) left
             (Eval.force_operand core right)
        || shared left_rest right_rest
    | _ -> false
  in
  match (Eval.force core actual, Eval.force core expected) with
  | ( Term.VPi (_, actual_input, actual_output),
      Term.VPi (_, expected_input, expected_output) )
    when Unify.convertible core level actual_input expected_input -> (
      let variable = Term.VRigid (level, []) in
      match
        ( neutral (Eval.instantiate core actual_output variable),
          neutral (Eval.instantiate core expected_output variable) )
      with
      | Some (actual_head, left), Some (expected_head, right)
        when actual_head = expected_head ->
          shared left right
      | _ -> false)
  | _ -> false

let complete e { actual; expected; value; level } =
  if
    Unify.convertible e.Session.core level actual expected
    || empty_witness_parameter e level actual expected
       && Unify.try_equate e.core level actual expected
  then
    ignore (Unify.try_equate e.core (level + 1) value (Term.VRigid (level, [])))

(* A datatype whose constructors are all excluded at its indices. *)
let is_empty_datatype e ctx domain =
  match Eval.force e.Session.core domain with
  | Term.VDef (data, _) -> (
      match Session.datatype_of e data with
      | Some info when info.Term.indices > 0 || info.constructors = [||] -> (
          match
            Indices.cases_of_type e ctx ~flexible:ctx.Context.level domain
          with
          | Some (_, cases) ->
              Array.for_all
                (function _, _, Indices.Excluded -> true | _ -> false)
                cases
          | None -> false)
      | _ -> false)
  | _ -> false

let open_proof e ctx inner ~expected ~first_meta atom argument =
  match Eval.force e.Session.core (Session.eval e inner argument) with
  | Term.VFlex (meta, _) as value when meta >= first_meta -> (
      match Heads.head_of_atom e ctx atom with
      | Some (Heads.Head_term (_, actual)) -> (
          match Eval.force e.core actual with
          | Term.VPi ({ Term.visibility = Term.Implicit; _ }, domain, _)
            when is_empty_datatype e ctx domain ->
              Some { actual; expected; value; level = ctx.level }
          | _ -> None)
      | _ -> None)
  | _ -> None

let of_operand (e : Session.state) ctx (operand : Operators.argument) expected
    ~first_meta checked =
  let rec bare_name (atom : Parse.expr) =
    match atom.form with
    | Parse.Ident -> Some atom
    | Parse.Paren inner ->
        Term.tick e.core;
        bare_name inner
    | _ -> None
  in
  match (checked, operand) with
  | ( Term.Lam
        (({ visibility = Term.Implicit; _ } as binder), Term.App (_, argument)),
      { arg_tree = Mixfix.Leaf atom; arg_binders = []; arg_checker = None; _ } )
    -> (
      match (bare_name atom, Eval.force e.core expected) with
      | Some atom, Term.VPi (_, domain, _) ->
          let inner = Context.bind e.core ctx "" binder domain in
          open_proof e ctx inner ~expected ~first_meta atom argument
      | _ -> None)
  | _ -> None
