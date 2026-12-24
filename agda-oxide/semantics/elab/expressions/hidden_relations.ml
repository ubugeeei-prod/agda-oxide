(* The relation that an unknown family states between two variables. *)
let flexible_relation (e : Session.state) type_ =
  match Eval.observed e.core (Eval.force e.core type_) with
  | Term.VFlex
      ( relation,
        Term.EApp { Term.operand_raw = Term.VRigid (right, []) }
        :: Term.EApp { Term.operand_raw = Term.VRigid (left, []) }
        :: _ ) ->
      Some (relation, left, right)
  | _ -> None

(* A binary relation applied to two distinct hidden variables is a pattern.
   Keep those variables rigid when checking a named operand against it.
   Ordinary implicit insertion still handles unary families, which can
   specialize the operand at an index determined by a later argument. *)
let on_hidden_variables e ctx expected =
  let rec inspect level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, _, closure) when binder.visibility = Term.Implicit ->
        inspect (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VPi (binder, domain, _) when binder.visibility = Term.Explicit -> (
        match flexible_relation e domain with
        | Some (_, left, right) ->
            left >= ctx.Context.level && right >= ctx.level && left <> right
        | None -> false)
    | _ -> false
  in
  inspect ctx.level expected

(* Open the hidden binders of a type with variables from [level] on. *)
let rec open_hidden (e : Session.state) level type_ =
  match Eval.force e.core type_ with
  | Term.VPi ({ Term.visibility = Term.Implicit; _ }, _, body) ->
      Term.tick e.core;
      open_hidden e (level + 1)
        (Eval.instantiate e.core body (Term.VRigid (level, [])))
  | result -> #(level, result)

(* Successive premises [R x y] and [R y z] on three distinct variables, the
   last of them hidden between [outer] and [level]. *)
let chains_relation (e : Session.state) ~outer level premises =
  match premises with
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, first, body) -> (
      match flexible_relation e first with
      | None -> false
      | Some (relation, x, y) -> (
          match
            Eval.force e.core
              (Eval.instantiate e.core body (Term.VRigid (level, [])))
          with
          | Term.VPi ({ Term.visibility = Term.Explicit; _ }, second, _) -> (
              match flexible_relation e second with
              | Some (other, middle, z) ->
                  relation = other && y = middle && z >= outer && z < level
                  && z <> x && z <> y
              | None -> false)
          | _ -> false))
  | _ -> false

(* A polymorphic proof may take a level and a carrier before the
   relation's indices. Insert only the surplus parameters so that the
   indices are still rigid when we compare the two relations. *)
let specialize e ctx token term type_ expected =
  (* [fold sym convert] needs the relation supplied by [convert].
     Only specialize a proof with successive premises [R x y] and
     [R y z] on three distinct hidden indices. *)
  let outer = ctx.Context.level in
  let #(level, premises) = open_hidden e outer expected in
  let surplus =
    if chains_relation e ~outer level premises then
      let #(stop, _) = open_hidden e outer type_ in
      stop - level
    else 0
  in
  if surplus <= 0 then None
  else
    let arguments = ref [] in
    let rec insert n type_ =
      if n = 0 then Unify.equate e.core ctx.level type_ expected
      else
        match Eval.force e.core type_ with
        | Term.VPi
            ( {
                Term.visibility = Term.Implicit;
                irrelevant = false;
                erased = false;
                flat = false;
                tactic = None;
                _;
              },
              domain,
              body ) ->
            let arg = Metas.fresh_argument e ctx in
            let value = Session.eval e ctx arg in
            arguments := (arg, value, domain) :: !arguments;
            insert (n - 1) (Eval.instantiate e.core body value)
        | _ -> raise Term.Mismatch
    in
    (* Only core assignments are trailed. Register the ordinary type and
       quantity obligations after the comparison commits. *)
    match
      Unify.trial ~commit:true e.core (fun () ->
          Term.set_origin e.core token;
          insert surplus type_)
    with
    | Unify.Different | Unify.Waits -> None
    | Unify.Fits ->
        let apply term (arg, value, domain) =
          Metas.expect_meta_type e ctx token value domain;
          Term.App (term, arg)
        in
        Some (List.fold_left apply term (List.rev !arguments))
