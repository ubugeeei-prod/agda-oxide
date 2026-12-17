let raises, assert_eq = Test.(raises, assert_eq)
let set, add, booleans = Eval_fixture_test.(set, add, booleans)

let register it =
  it "should ignore interval points bound as ordinary function arguments"
    (fun () ->
      let module Fixture = Eval_fixture_test in
      let st = Term.create () in
      let names, _ = Fixture.transport_fixture st in
      let path = add st "PathP" set Term.Axiom in
      st.faces <- { st.faces with path; endpoints = names.endpoints };
      let interval = Term.Def names.interval in
      let arrow body = Term.Pi (Term.explicit "i", interval, body) in
      let id =
        add st "ordinary" (arrow (arrow interval)) (Fixture.function_ ())
      in
      Fixture.install st id (Term.Bind (Term.Bind (Term.Body (Term.Var 0))));
      let zero = Term.VDef (names.endpoints.zero, []) in
      let x = Term.VRigid (0, []) in
      List.iter
        (fun args ->
          let stuck = Term.VDef (id, Term.spine_of args) in
          let before = Term.remaining_steps st in
          assert_eq ~expected:stuck (Eval.stuck_run st id args stuck);
          assert_eq ~expected:before (Term.remaining_steps st))
        [ [ zero; x ]; [ x; zero ]; [ zero; zero ] ]);
  it "should reduce rewritten nullary constructors during quotation" (fun () ->
      let st = Term.create ~max_depth:8 () in
      let _, source, target = booleans st in
      let saved = Eval.eval st [] (Term.Con source) in
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            Term.head = source;
            Term.uninvertible = true;
            Term.patterns = [];
            Term.arity = 0;
            Term.variables = 0;
            Term.rhs = Term.Con target;
          }
      in
      assert_eq ~expected:(Term.Con source) (Eval.quote st 0 saved);
      Term.activate_rewrite_rules st [ rule ];
      assert_eq ~expected:(Term.VCon (target, [])) (Eval.force st saved);
      assert_eq ~expected:(Term.Con target) (Eval.quote st 0 saved);
      let head = add st "neutral" set Term.Axiom in
      let nested =
        Term.VDef
          ( head,
            [
              Term.EApp { Term.operand_raw = saved };
              Term.EApp { Term.operand_raw = Term.VCon (target, []) };
            ] )
      in
      assert_eq
        ~expected:
          (Term.App (Term.App (Term.Def head, Term.Con target), Term.Con target))
        (Eval.quote st 0 nested);
      let loop =
        Term.add_rewrite_rule st
          { (Term.rewrite_rule st rule) with Term.rhs = Term.Con source }
      in
      Term.activate_rewrite_rules st [ loop ];
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (Eval.quote st 0 saved)))
