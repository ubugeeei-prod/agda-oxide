let register it =
  it "should settle a large map only after checking its captures and arguments"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let head =
          Term.add_global st ~name:"transport"
            ~type_:(Term.Sort Term.Level_universe) ~type_value:Term.set_zero
            Term.Axiom
        in
        st.scope.completed_globals <- head + 1;
        let id = Term.fresh_meta st and hole = Term.fresh_meta st in
        let point = Term.VRigid (0, []) in
        let goal = Term.VFlex (hole, []) in
        let cell operand_raw = { Term.operand_raw } in
        let proof =
          Term.VBlocked
            (head, Term.spine_of (List.init 1021 (fun _ -> point)), Term.rigid)
        in
        let pair tail =
          Term.VCon (0, [ cell proof; cell (Term.VCon (1, [ cell tail ])) ])
        in
        let applied arg = Term.VFlex (id, Term.spine_of [ arg ]) in
        let pending i = i = hole in
        let closed ?(block = -1) arg tail =
          Metas.Dependencies.closed_map st ~block pending (applied arg)
            (pair tail)
        in
        let capture tail =
          st.metas.(id).solution <-
            Some
              (Term.VLam
                 ( Term.explicit "x",
                   { Term.env = [ cell (pair tail) ]; body = Term.Var 1 } ))
        in
        Test.assert_eq ~expected:true
          (Metas.retry_readback st ~block:(-1) pending 1 (pair point));
        Test.assert_eq ~expected:false (closed point point);
        capture goal;
        Test.assert_eq ~expected:false (closed point goal);
        st.metas.(hole).solution <- Some point;
        Test.assert_eq ~expected:true (closed point goal);
        Term.retract st [ (hole, None) ] ~count:(Term.meta_count st);
        Test.assert_eq ~expected:false (closed point goal);
        capture point;
        Test.assert_eq ~expected:false (closed goal point);
        Test.assert_eq ~expected:true (closed point point);
        Test.assert_eq ~expected:false (closed ~block:0 point point);
        st.solution_trail <- Some [];
        Test.assert_eq ~expected:false (closed point point);
        st.solution_trail <- None;
        st.retain_calls <- false;
        Test.assert_eq ~expected:false (closed point point)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
