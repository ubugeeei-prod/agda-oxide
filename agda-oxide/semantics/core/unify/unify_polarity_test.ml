let assert_eq = Test.assert_eq

let register it =
  let binary st name body =
    let nat, zero, suc = Unify_fixture_test.naturals st in
    let n = Term.Def nat and x = Term.explicit "x" in
    let id =
      Term.add_global st ~name
        ~type_:(Term.Pi (x, n, Term.Pi (x, n, n)))
        ~type_value:Unify_fixture_test.set_value
        (Term.Function { Term.tree = None; constant = None; builtin = None })
    in
    let branches =
      [: Some (0, Term.Body (Term.Con zero)); Some (1, body id suc) :]
    in
    let split =
      Term.Split { slot = 1; data = nat; branches; index_refinements = None }
    in
    (match (Term.global st id).definition with
    | Term.Function fn -> fn.tree <- Some (Term.Bind (Term.Bind split))
    | _ -> Test.fail "not a function");
    id
  in
  let call fn first second = Term.App (Term.App (Term.Def fn, first), second) in
  it "should ignore an argument passed back only in its own position" (fun () ->
      let mask body =
        let st = Term.create () in
        let id = binary st "f" body in
        Unify.compute_nonvariant ~calls:Unify.Inspect st id
      in
      (* The branch binds the predecessor in front of both arguments. *)
      let predecessor = Term.Var 0 and first = Term.Var 2 in
      assert_eq ~expected:1
        (mask (fun f _ -> Term.Body (call f first predecessor)));
      assert_eq ~expected:0
        (mask (fun f _ -> Term.Body (call f predecessor first)));
      assert_eq ~expected:0 (mask (fun _ _ -> Term.Body first));
      assert_eq ~expected:0
        (mask (fun f suc ->
             let raised = Term.App (Term.Con suc, first) in
             Term.Body (call f raised predecessor))));
  it "should count an argument that the type of a used argument mentions"
    (fun () ->
      let st = Term.create () in
      let set = Unify_fixture_test.set in
      let x = Term.explicit "x" in
      let define name type_ tree =
        Unify_fixture_test.function_of st name type_ tree
      in
      let second = Term.Bind (Term.Bind (Term.Body (Term.Var 0))) in
      let mask id = Unify.compute_nonvariant ~calls:Unify.Inspect st id in
      let independent =
        define "independent" (Term.Pi (x, set, Term.Pi (x, set, set))) second
      in
      assert_eq ~expected:1 (mask independent);
      let dependent =
        define "dependent"
          (Term.Pi (x, set, Term.Pi (x, Term.Var 0, Term.Var 1)))
          second
      in
      assert_eq ~expected:0 (mask dependent))
