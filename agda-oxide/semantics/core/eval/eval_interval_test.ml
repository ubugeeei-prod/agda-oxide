let assert_eq = Test.assert_eq
let transport_fixture = Eval_fixture_test.transport_fixture

let register it =
  it
    "should reduce connections at either endpoint and preserve a neutral \
     interior" (fun () ->
      let st = Term.create () in
      let names, _ = transport_fixture st in
      let ends = names.Term.endpoints in
      let zero = Term.VDef (ends.zero, []) and one = Term.VDef (ends.one, []) in
      let x = Term.VRigid (0, []) and y = Term.VRigid (1, []) in
      let check id absorbing unit =
        let reduce a b = Eval.apply_global st id [ a; b ] in
        assert_eq ~expected:absorbing (reduce absorbing x);
        assert_eq ~expected:absorbing (reduce x absorbing);
        assert_eq ~expected:x (reduce x unit);
        assert_eq ~expected:x (reduce unit x);
        assert_eq
          ~expected:(Term.VDef (id, Term.spine_of [ x; y ]))
          (reduce x y)
      in
      check ends.min zero one;
      check ends.max one zero);

  it "should swap endpoints and distribute negation over both connections"
    (fun () ->
      let st = Term.create () in
      let names, _ = transport_fixture st in
      let ends = names.Term.endpoints in
      let zero = Term.VDef (ends.zero, []) and one = Term.VDef (ends.one, []) in
      let x = Term.VRigid (0, []) and y = Term.VRigid (1, []) in
      let negate v = Eval.apply_global st names.negation [ v ] in
      let pair op a b = Eval.apply_global st op [ a; b ] in
      assert_eq ~expected:one (negate zero);
      assert_eq ~expected:zero (negate one);
      assert_eq ~expected:x (negate (negate x));
      assert_eq
        ~expected:(pair ends.max (negate x) (negate y))
        (negate (pair ends.min x y));
      assert_eq
        ~expected:(pair ends.min (negate x) (negate y))
        (negate (pair ends.max x y)));

  it
    "should keep the first flexible blocker and the original interval arguments"
    (fun () ->
      let st = Term.create () in
      let names, _ = transport_fixture st in
      let id = names.Term.endpoints.min in
      let args = [ Term.VRigid (0, []); Term.VRigid (1, []) ] in
      let rigid = Term.VBlocked (id, [], Term.rigid) in
      let result =
        Eval.interval_stuck id args
          [ rigid; Term.VFlex (4, []); Term.VFlex (5, []) ]
      in
      assert_eq ~expected:(Term.VBlocked (id, Term.spine_of args, 4)) result)
