let assert_eq = Test.assert_eq
let set, add = Eval_fixture_test.(set, add)

let register it =
  it "should refute only operands of heads that cannot compute" (fun () ->
      let st = Term.create () in
      let f = add st "f" set Term.Axiom in
      let at level = Term.VDef (f, Term.spine_of [ Term.VRigid (level, []) ]) in
      let same first_order a b =
        Eval.Repeats.same_value Eval.engine st first_order a b
      in
      assert_eq ~expected:Eval.Repeats.Matched (same true (at 0) (at 0));
      assert_eq ~expected:Eval.Repeats.Undecided (same false (at 0) (at 1)));
  it "should compare literals without evaluating a rigid value" (fun () ->
      let st = Term.create () in
      let literal n = Term.VLit (Term.Nat n) in
      let compare value =
        Eval.Repeats.match_literal Eval.engine st (Term.Nat 2) value
      in
      assert_eq ~expected:Eval.Repeats.Matched (compare (literal 2));
      assert_eq ~expected:Eval.Repeats.Unmatched (compare (literal 3));
      assert_eq ~expected:Eval.Repeats.Unmatched (compare (Term.VRigid (0, []))))
