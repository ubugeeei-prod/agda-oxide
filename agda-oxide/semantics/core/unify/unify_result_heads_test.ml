let assert_eq, raises = Test.(assert_eq, raises)

let register it =
  it "should read what a clause returns through the slots of its body"
    (fun () ->
      let st = Term.create () in
      let _, zero, _ = Unify_fixture_test.naturals st in
      let head slots body = Unify.body_head st slots body [] in
      let argument = ref Unify.Hole in
      let slots = [ Unify.Argument (2, argument) ] in
      assert_eq ~expected:(Unify.Head_argument 2) (head slots (Term.Var 0));
      argument := Unify.Matched (zero, []);
      assert_eq ~expected:(Unify.Head_constant zero) (head slots (Term.Var 0));
      assert_eq ~expected:(Unify.Head_constant zero)
        (head [ Unify.Computed (Term.Var 0, slots) ] (Term.Var 0));
      (* An applied variable can return anything. *)
      assert_eq ~expected:Unify.Head_unknown
        (head slots (Term.App (Term.Var 0, Term.Con zero)));
      (* Upstream inverts no clause returning a constructor's own field. *)
      raises ~expected:"Not_injective"
        ~matches:(function Unify.Not_injective -> true | _ -> false)
        (fun () -> ignore (head [ Unify.Field (ref Unify.Hole) ] (Term.Var 0))));
  it "should look through an alias only when it receives all its arguments"
    (fun () ->
      let st = Term.create () in
      let nat, zero, suc = Unify_fixture_test.naturals st in
      let datatype = Term.Def nat in
      let first =
        Unify_fixture_test.function_of st "first"
          (Term.Pi
             ( Term.explicit "x",
               datatype,
               Term.Pi (Term.explicit "y", datatype, datatype) ))
          (Term.Bind (Term.Bind (Term.Body (Term.Var 1))))
      in
      let head arguments =
        let apply fn argument = Term.App (fn, argument) in
        Unify.body_head st []
          (List.fold_left apply (Term.Def first) arguments)
          []
      in
      let one = Term.App (Term.Con suc, Term.Con zero) in
      assert_eq ~expected:(Unify.Head_constant zero)
        (head [ Term.Con zero; one ]);
      assert_eq ~expected:(Unify.Head_constant suc)
        (head [ one; Term.Con zero ]);
      assert_eq ~expected:Unify.Head_unknown (head [ Term.Con zero ]))
