let register it level_box =
  it "should require an exact record endpoint after solving the outer level"
    (fun () ->
      let core = Term.create () in
      let box = level_box core in
      core.call_inference <- Term.Lossy;
      Term.set_origin core 10;
      let m = Term.fresh_meta core in
      let level = Term.VRigid (0, []) and x = Term.VRigid (2, []) in
      let family value = Term.VFlex (m, Term.spine_of [ level; value ]) in
      let record operand_raw = Term.VCon (box, [ { Term.operand_raw } ]) in
      let join value = Term.VLevel (0, [ (family value, 0); (level, 0) ]) in
      let eq : Term.postponed =
        {
          level = 3;
          origin = 10;
          inversion = 0;
          arguments = 1;
          guarded = false;
          left = join x;
          right = join (record level);
        }
      in
      let alias = Term.fresh_meta core in
      let endpoint = Term.VFlex (alias, Term.spine_of [ level ]) in
      Unify.equate core 1 endpoint (family (record level));
      Test.require
        (Term.meta_solved core alias)
        "expected a solved endpoint alias";
      let evidence =
        {
          eq with
          origin = 9;
          level = 4;
          arguments = 2;
          left = endpoint;
          right = level;
        }
      in
      let probe expected (q : Term.postponed) pending =
        core.postponed <- pending;
        Test.assert_eq ~expected
          (Metas.try_level_equation ~complete:true core 0 q);
        Test.assert_eq ~expected (Term.meta_solved core m)
      in
      probe false eq [];
      probe false eq [ { evidence with guarded = true } ];
      probe false eq [ { evidence with origin = 10 } ];
      probe false eq [ { evidence with left = join (record level) } ];
      probe false eq [ { evidence with right = Term.VRigid (1, []) } ];
      probe false { eq with right = join (record Term.zero_level) } [ evidence ];
      probe false { eq with left = join (Term.VRigid (1, [])) } [ evidence ];
      probe false eq
        (List.init 128 (fun _ -> { evidence with guarded = true })
        @ [ evidence ]);
      core.call_inference <- Term.Unique;
      probe false eq [ evidence ];
      core.call_inference <- Term.Lossy;
      probe true eq [ evidence ];
      Test.assert_eq ~expected:level (Eval.force core (family x));
      Test.assert_eq ~expected:None (Unify.retry core);
      Test.assert_eq ~expected:[] core.postponed);
  it "should retry a bounded section only with an independent record equality"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        let box = level_box core in
        core.call_inference <- Term.Lossy;
        Term.set_origin core 10;
        let m = Term.fresh_meta core in
        let level = Term.VRigid (0, []) and x = Term.VRigid (2, []) in
        let family value = Term.VFlex (m, Term.spine_of [ level; value ]) in
        let record = Term.VCon (box, [ { Term.operand_raw = level } ]) in
        let alias = Term.fresh_meta core in
        let endpoint = Term.VFlex (alias, Term.spine_of [ level ]) in
        Unify.equate core 1 endpoint level;
        let bound : Term.postponed =
          {
            level = 3;
            arguments = 1;
            origin = 10;
            guarded = false;
            inversion = 0;
            left = Term.VLevel (0, [ (family x, 0); (level, 0) ]);
            right = level;
          }
        in
        let exact =
          {
            bound with
            level = 4;
            origin = 9;
            arguments = 2;
            left = family record;
            right = endpoint;
          }
        in
        let probe expected pending =
          core.postponed <- pending;
          Test.assert_eq ~expected (Metas.settle_section_levels core);
          Test.assert_eq ~expected (Term.meta_solved core m);
          Test.require
            (core.postponed == pending)
            "discarded a postponed equation"
        in
        probe false [ bound ];
        probe false [ exact ];
        probe false [ bound; { exact with origin = 10 } ];
        probe false [ bound; { exact with guarded = true } ];
        probe false [ bound; { exact with left = family x } ];
        probe false
          [
            bound;
            {
              exact with
              right = Term.VFlex (alias, Term.spine_of [ Term.VRigid (1, []) ]);
            };
          ];
        probe false
          [
            bound;
            {
              exact with
              left = Term.VLevel (0, [ (family record, 0); (level, 0) ]);
            };
          ];
        probe false (List.init 128 (fun _ -> bound) @ [ exact ]);
        core.call_inference <- Term.Unique;
        probe false [ bound; exact ];
        core.call_inference <- Term.Lossy;
        probe true [ exact; bound ];
        Test.assert_eq ~expected:level (Eval.force core (family x));
        Test.assert_eq ~expected:None (Unify.retry core);
        Test.assert_eq ~expected:[] core.postponed
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
