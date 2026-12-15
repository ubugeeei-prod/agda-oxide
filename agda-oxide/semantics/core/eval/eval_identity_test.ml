let assert_eq = Test.assert_eq
let add, cells, naturals = Eval_fixture_test.(add, cells, naturals)

let register it =
  it
    "should require a homogeneous identity family and a relevant reflexivity \
     constructor" (fun () ->
      let st = Term.create () in
      let pi name domain body = Term.Pi (Term.explicit name, domain, body) in
      let telescope body =
        pi "ℓ" (Term.Def Term.level_type)
          (pi "A" (Term.Sort (Term.Universe (Term.Var 0))) body)
      in
      let family =
        telescope
          (pi "x" (Term.Var 0)
             (pi "y" (Term.Var 1) (Term.Sort (Term.Universe (Term.Var 3)))))
      in
      let data = add st "Id" family Term.Axiom in
      let other = add st "Other" family Term.Axiom in
      let constructor name id erased =
        let result =
          List.fold_left
            (fun fn i -> Term.App (fn, Term.Var i))
            (Term.Def id) [ 2; 1; 0; 0 ]
        in
        add st name
          (telescope
             (Term.Pi ({ (Term.explicit "x") with erased }, Term.Var 0, result)))
          Term.Axiom
      in
      let refl = constructor "refl" data false in
      let erased = constructor "erased" data true in
      let unrelated = constructor "unrelated" other false in
      assert_eq ~expected:true (Eval.identity_family st data refl);
      assert_eq ~expected:false (Eval.identity_family st data erased);
      assert_eq ~expected:false (Eval.identity_family st data unrelated));

  it
    "should require complete unsealed point constructors with closed natural \
     fields" (fun () ->
      let st = Term.create () in
      let data, zero, suc, _ = naturals st in
      let constructor fields = Term.VCon (suc, cells fields) in
      let point = constructor [ Term.VLit (Term.Nat 42) ] in
      assert_eq ~expected:true (Eval.closed_point st (Term.VCon (zero, [])));
      assert_eq ~expected:true (Eval.closed_point st point);
      assert_eq ~expected:false (Eval.closed_point st (constructor []));
      assert_eq ~expected:false
        (Eval.closed_point st (constructor [ Term.VRigid (0, []) ]));
      (Term.global st suc).Term.sealed <- true;
      assert_eq ~expected:false (Eval.closed_point st point);
      (Term.global st suc).Term.sealed <- false;
      (Term.global st data).Term.sealed <- true;
      assert_eq ~expected:false (Eval.closed_point st point))
