module ReductionRules = Eval.ReductionRules

let assert_eq = Test.assert_eq
let set, add = Eval_fixture_test.(set, add)

let register it =
  let nat n = Term.VLit (Term.Nat n) in
  let rule head patterns variables rhs =
    {
      Term.proof = Term.erased;
      head;
      uninvertible = false;
      patterns;
      arity = List.length patterns;
      variables;
      rhs;
    }
  in
  let rewrite st head rules arguments =
    let stuck = Term.VDef (head, Term.spine_of arguments) in
    ReductionRules.try_rewrite Eval.engine st arguments (List.length arguments)
      stuck Term.rigid rules
  in
  it "should apply the first rule that matches to the surplus arguments"
    (fun () ->
      let st = Term.create () in
      let f = add st "f" set Term.Axiom and g = add st "g" set Term.Axiom in
      let same =
        rule f
          [ Term.Rewrite_variable 0; Term.Rewrite_repeat (0, true) ]
          1
          (Term.App (Term.Def g, Term.Var 0))
      in
      let any =
        rule f
          [ Term.Rewrite_variable 0; Term.Rewrite_variable 1 ]
          2 (Term.Var 1)
      in
      let call head arguments = Term.VDef (head, Term.spine_of arguments) in
      let check expected arguments =
        assert_eq ~expected (rewrite st f [ same; any ] arguments)
      in
      check (call g [ nat 1 ]) [ nat 1; nat 1 ];
      check (call g [ nat 1; nat 3 ]) [ nat 1; nat 1; nat 3 ];
      check (nat 1) [ nat 1; nat 2 ];
      check (call f [ nat 1 ]) [ nat 1 ];
      assert_eq ~expected:0 (Term.depth st));
  it "should wait for the first metavariable unless a later rule applies"
    (fun () ->
      let st = Term.create () in
      let f = add st "f" set Term.Axiom in
      let literal n = rule f [ Term.Rewrite_literal (Term.Nat n) ] 0 in
      let one = literal 1 (Term.Lit (Term.Nat 10)) in
      let any = rule f [ Term.Rewrite_variable 0 ] 1 (Term.Var 0) in
      let meta = Term.fresh_meta st in
      let argument = Term.VFlex (meta, []) in
      assert_eq
        ~expected:(Term.VBlocked (f, Term.spine_of [ argument ], meta))
        (rewrite st f [ one; literal 2 (Term.Var 0) ] [ argument ]);
      assert_eq ~expected:argument (rewrite st f [ one; any ] [ argument ]);
      let rigid = Term.VDef (f, Term.spine_of [ nat 3 ]) in
      assert_eq ~expected:rigid (rewrite st f [ one ] [ nat 3 ]))
