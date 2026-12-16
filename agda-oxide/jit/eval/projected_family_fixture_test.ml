let assert_eq = Test.assert_eq

module Family = Eval_jit.Projected_family

let relation = Unify.same_projected_relation_under
let binder = Term.explicit "i"
let rigid i = Term.VRigid (i, [])
let cell operand_raw = { Term.operand_raw }
let fresh = rigid 4

let setup ?(eval_mode = Term.Native) () =
  let st = Term.create ~eval_mode () in
  let type_ = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
  let id =
    Term.add_global st ~name:"D" ~type_ ~type_value:Term.set_zero
      (Term.Datatype
         {
           parameters = 4;
           indices = 0;
           constructors = [||];
           record = false;
           eta = false;
           projections = [||];
           transport_parameters = [||];
           irrelevant = [||];
           positive = [||];
           defined = true;
         })
  in
  (st, id)

(* Insert optional unused bindings before and between the receiver and
   parameter. The relation also reads a capture below both binders. *)
let closure ?(offset = 0) ?(gap = 0) ?(field = 0) ?(receiver = 2)
    ?(parameter = 1) ?(capture = 3) ?(point = false) id =
  let env =
    List.init offset (fun _ -> cell (rigid 0))
    @ [ cell (rigid receiver) ]
    @ List.init gap (fun _ -> cell (rigid 0))
    @ [ cell (rigid parameter); cell (rigid capture) ]
  in
  let var i = Term.Var (offset + i) in
  let head = Term.Proj (Term.Proj (var 2, 0, 11), 1, 12) in
  let argument = if point then Term.Var 1 else var (4 + gap) in
  let relation = Term.App (Term.App (head, Term.Var 0), argument) in
  let body =
    List.fold_left
      (fun f x -> Term.App (f, x))
      (Term.Def id)
      [
        var (2 + gap);
        var (2 + gap);
        Term.Proj (var 1, field, 11);
        Term.Lam (binder, relation);
      ]
  in
  { Term.env; body }

let read t st left right (compare @ local) =
  Family.read t st ~fresh ~left ~right ~relation ~compare

let train st (mode @ local) input =
  let t = Family.create () in
  for _ = 1 to Family.required do
    assert_eq ~expected:false (Family.ready t);
    assert_eq ~expected:Family.Ordinary
      (read t st input input (Unify.unify st mode 5))
  done;
  assert_eq ~expected:true (Family.ready t);
  t
