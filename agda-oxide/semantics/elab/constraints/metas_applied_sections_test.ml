let register it level_box =
  it "should require two independent endpoint equations before solving a join"
    (fun () ->
      let core = Term.create () in
      let box = level_box core in
      let outer = Term.fresh_meta core in
      let section = Term.fresh_meta core in
      let level = Term.VRigid (0, []) in
      let app operand_raw = Term.EApp { Term.operand_raw } in
      let family x = Term.VFlex (section, [ app x; app level ]) in
      let join x = Term.VLevel (0, [ (family x, 0); (level, 0) ]) in
      let record operand_raw = Term.VCon (box, [ { Term.operand_raw } ]) in
      let x = record level and y = record (Term.VLevel (0, [])) in
      let equation origin left right =
        {
          Term.level = 2;
          origin;
          left;
          right;
          inversion = 0;
          arguments = 0;
          guarded = false;
        }
      in
      let eq =
        equation 0
          (join (Term.VRigid (1, [])))
          (Term.VFlex (outer, [ app level ]))
      in
      let direct = equation 1 (family x) level in
      let bound = equation 2 (join y) level in
      let other = equation 2 (join y) (family y) in
      let check expected evidence =
        core.postponed <- eq :: evidence;
        Test.assert_eq ~expected
          (Metas.try_level_equation ~complete:true core 0 eq);
        Test.assert_eq ~expected (Term.meta_solved core section);
        Test.assert_eq ~expected (Term.meta_solved core outer)
      in
      check false [ direct; bound ];
      check false [ direct; other ];
      check false [ bound; other ];
      check false [ direct; bound; { other with guarded = true } ];
      check false [ direct; bound; { other with origin = 3 } ];
      check false [ direct; bound; { other with left = join x } ];
      check false [ direct; bound; { other with right = family x } ];
      check false [ { direct with origin = 2 }; bound; other ];
      let application = { direct with level = 1 } in
      let zero = Term.VFlex (Term.fresh_meta core, []) in
      Unify.equate core 0 zero Term.zero_level;
      let duplicate =
        {
          application with
          left = Term.VLevel (0, [ (zero, 0); (family x, 0) ]);
        }
      in
      let probe expected evidence =
        let pending = eq :: evidence in
        core.postponed <- pending;
        Test.assert_eq ~expected:Unify.Fits
          (Unify.trial ~commit:false core (fun () ->
               Test.assert_eq ~expected
                 (Metas.try_level_equation ~complete:false core 0 eq);
               Test.assert_eq ~expected (Term.meta_solved core section);
               Test.assert_eq ~expected (Term.meta_solved core outer)));
        Test.require (core.postponed == pending) "discarded the equations";
        Test.assert_eq ~expected:false (Term.meta_solved core section);
        Test.assert_eq ~expected:false (Term.meta_solved core outer)
      in
      probe true [ application; duplicate ];
      probe false [ application; { duplicate with guarded = true } ];
      probe false [ application; { duplicate with left = join x } ];
      probe false [ application; { duplicate with right = Term.zero_level } ];
      probe false [ direct; { direct with origin = 2 } ];
      probe false (List.init 128 (fun _ -> application));
      let evidence = [ direct; bound; other ] in
      core.postponed <- eq :: evidence;
      Test.assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false core (fun () ->
             Test.assert_eq ~expected:true
               (Metas.try_level_equation ~complete:true core 0 eq)));
      Test.assert_eq ~expected:false (Term.meta_solved core section);
      Test.assert_eq ~expected:false (Term.meta_solved core outer);
      check true evidence)
