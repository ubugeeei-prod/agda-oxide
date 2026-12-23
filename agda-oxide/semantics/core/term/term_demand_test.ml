let equal_int, assert_eq, fail = Test.(equal_int, assert_eq, fail)

let register it =
  it "should mark each cell that a term reads below its binders" (fun () ->
      let binder = Term.explicit "x" in
      let reads ?(budget = 256) term = Term.term_reads (ref budget) 0 term in
      let body = Term.App (Term.Var 0, Term.Var 3) in
      equal_int ~expected:0b1001 (reads body);
      equal_int ~expected:0b100 (reads (Term.Lam (binder, body)));
      equal_int ~expected:0b101
        (reads (Term.Pi (binder, Term.Var 0, Term.Var 3)));
      equal_int ~expected:(-1) (reads ~budget:2 body);
      equal_int ~expected:(-1) (reads (Term.Var 200));
      let tactic = Some (Term.Def 0) in
      equal_int ~expected:(-1)
        (reads (Term.Lam ({ binder with tactic }, Term.Var 0))));
  it "should plan the arguments that a path of a case tree discards" (fun () ->
      let split branches =
        Term.Split { slot = 0; data = 0; branches; index_refinements = None }
      in
      let tree first second =
        Term.Bind
          (Term.Bind
             (split [: Some (0, Term.Body first); Some (1, Term.Body second) :]))
      in
      (match Term.compile_call (tree (Term.Var 0) (Term.Var 0)) with
      | Term.Demand_call plan ->
          equal_int ~expected:2 plan.arity;
          equal_int ~expected:0b10 plan.discards
      | _ -> fail "the second branch should discard the second argument");
      assert_eq ~expected:Term.Ordinary_call
        (Term.compile_call (tree (Term.Var 0) (Term.Var 1))));
  it "should project a field through the binders before its record" (fun () ->
      let field = Term.Body (Term.Proj (Term.Var 0, 1, 7)) in
      match Term.compile_call (Term.Bind (Term.Bind field)) with
      | Term.Field_call plan ->
          equal_int ~expected:1 plan.remaining_binders;
          equal_int ~expected:1 plan.field;
          equal_int ~expected:7 plan.projection
      | _ -> fail "expected a field plan")
