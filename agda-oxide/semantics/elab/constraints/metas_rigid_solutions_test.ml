let register it =
  it "should distinguish rigid solutions from exposed holes in retained calls"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Unique;
        core.retain_calls <- true;
        let hole = Term.fresh_meta core in
        let meta = Term.fresh_meta core in
        let solve body =
          core.metas.(meta).solution <-
            Some (Term.VLam (Term.explicit "x", { env = []; body }))
        in
        let args = Term.spine_of [ Term.VFlex (hole, []) ] in
        let rigid = Metas.rigid_for_index core meta in
        Test.assert_eq ~expected:false (rigid args);
        solve (Term.Var 0);
        Test.assert_eq ~expected:false (rigid args);
        Test.assert_eq ~expected:true (rigid []);
        solve (Term.Meta hole);
        Test.assert_eq ~expected:false (rigid args);
        solve (Term.App (Term.Con 0, Term.Var 0));
        Test.assert_eq ~expected:true (rigid args);
        Test.assert_eq ~expected:false (rigid (Term.EProj (0, 0) :: args));
        Test.assert_eq ~expected:false (Term.meta_solved core hole);
        core.retain_calls <- false;
        Test.assert_eq ~expected:false (rigid args);
        core.retain_calls <- true;
        core.faces <- { Term.no_faces with path = 0 };
        Test.assert_eq ~expected:false (rigid args)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
