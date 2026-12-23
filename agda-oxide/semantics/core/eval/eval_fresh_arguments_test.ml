module FreshArguments = Eval.FreshArguments

let assert_eq = Test.assert_eq

let cells, set, add, install, function_, booleans =
  Eval_fixture_test.(cells, set, add, install, function_, booleans)

let register it =
  it "should find the universe at the end of a type" (fun () ->
      let st = Term.create () in
      let bool, _, _ = booleans st in
      let arrow result = Term.Pi (Term.explicit "x", Term.Def bool, result) in
      let lives ?(fuel = 16) type_ =
        FreshArguments.lives_in_set Eval.engine st fuel (Eval.eval st [] type_)
      in
      assert_eq ~expected:true (lives set);
      assert_eq ~expected:true (lives (arrow (arrow set)));
      assert_eq ~expected:false (lives ~fuel:1 (arrow (arrow set)));
      assert_eq ~expected:false (lives (arrow (Term.Def bool)));
      assert_eq ~expected:0 (Term.depth st));
  it "should decide only calls whose split waits for a local" (fun () ->
      let st = Term.create () in
      let bool, true_, false_ = booleans st in
      let not_ = add st "not" set (function_ ()) in
      let branches =
        [:
          Some (0, Term.Body (Term.Con false_));
          Some (0, Term.Body (Term.Con true_));
        :]
      in
      install st not_
        (Term.Bind
           (Term.Split
              { slot = 0; data = bool; branches; index_refinements = None }));
      let stuck value =
        match cells [ value ] with
        | [ cell ] -> FreshArguments.stuck_call st not_ cell
        | _ -> assert false
      in
      let call blocker value =
        Term.VBlocked (not_, Term.spine_of [ value ], blocker)
      in
      let local = Term.VRigid (0, []) in
      assert_eq ~expected:true (stuck local);
      assert_eq ~expected:true (stuck (call Term.rigid local));
      assert_eq ~expected:true (stuck (call Term.rigid (call Term.rigid local)));
      assert_eq ~expected:false (stuck (call 0 local));
      assert_eq ~expected:false (stuck (Term.VCon (true_, [])));
      assert_eq ~expected:false
        (stuck (call Term.rigid (Term.VLit (Term.Nat 0)))))
