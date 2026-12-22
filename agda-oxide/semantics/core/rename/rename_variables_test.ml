let assert_eq = Test.assert_eq

let register it =
  it "should keep distinct shared applications with the same shallow shape"
    (fun () ->
      let rec weave n left right =
        if n = 0 then Term.App (left, right)
        else weave (n - 1) (Term.App (left, right)) (Term.App (right, left))
      in
      let t = weave 21 (Term.Var 1) (Term.Var 2) in
      let other = weave 10 (Term.Var 3) (Term.Var 1) in
      let body = Term.Pi (Term.explicit "x", Term.App (t, other), t) in
      assert_eq ~expected:[ 3; 0; 1; 2 ] (Rename.free_variables 4 body));
  it "should distinguish a shared application under a binder" (fun () ->
      let rec expand depth node =
        if depth = 0 then node else expand (depth - 1) (Term.App (node, node))
      in
      let shared = expand 16 (Term.Var 0) in
      let under = Term.Lam (Term.explicit "x", shared) in
      assert_eq ~expected:[] (Rename.free_variables 1 under);
      assert_eq ~expected:[ 0 ]
        (Rename.free_variables 1 (Term.App (under, shared))))
