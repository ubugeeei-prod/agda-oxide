let register it =
  it "should keep level assignments only when the witnesses accept them"
    (fun () ->
      let core = Term.create () in
      let app slot = Term.EApp { Term.operand_raw = Term.VRigid (slot, []) } in
      let hole = Term.fresh_meta core in
      let applied = Term.VFlex (hole, [ app 0 ]) in
      let level = Term.VRigid (0, []) in
      let equation right =
        {
          Term.level = 1;
          left = applied;
          right;
          origin = 0;
          inversion = 0;
          arguments = 0;
          guarded = false;
        }
      in
      let commit ?(check = Fun.id) right =
        Metas.LevelTrials.commit core (equation right)
          [ (hole, applied, level) ]
          ~check
      in
      let available first = Metas.LevelTrials.available core first hole in
      Test.assert_eq ~expected:true (available 0);
      Test.assert_eq ~expected:false (available (hole + 1));
      (* The witness is rejected, *)
      Test.assert_eq ~expected:false
        (commit ~check:(fun () -> raise Term.Mismatch) level);
      Test.assert_eq ~expected:true (available 0);
      (* then the equation, *)
      Test.assert_eq ~expected:false (commit Term.zero_level);
      Test.assert_eq ~expected:true (available 0);
      (* and at last both hold. *)
      Test.assert_eq ~expected:true (commit level);
      Test.assert_eq ~expected:false (available 0));
  it "should compare section spines variable by variable" (fun () ->
      let core = Term.create () in
      let app operand_raw = Term.EApp { Term.operand_raw } in
      let variable slot = app (Term.VRigid (slot, [])) in
      let same = Metas.LevelTrials.same_variables core in
      Test.assert_eq ~expected:true
        (same [ variable 1; variable 0 ] [ variable 1; variable 0 ]);
      Test.assert_eq ~expected:false
        (same [ variable 1; variable 0 ] [ variable 0; variable 1 ]);
      Test.assert_eq ~expected:false (same [ variable 0 ] []);
      Test.assert_eq ~expected:false
        (same [ app Term.zero_level ] [ app Term.zero_level ]))
