let register it =
  let modes = [ Term.Reference; Term.Cached; Term.Projection; Term.Native ] in
  it "should check the open sibling after a closed transport argument"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_depth:12 () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let add name =
          Term.add_global st ~name ~type_:(Term.Sort Term.Level_universe)
            ~type_value:Term.set_zero Term.Axiom
        in
        let f = add "f" and g = add "g" in
        st.scope.completed_globals <- Term.global_count st;
        let hole = Term.fresh_meta st and x = Term.VRigid (0, []) in
        let pair a b =
          Term.VCon (0, [ { Term.operand_raw = a }; { Term.operand_raw = b } ])
        in
        let blocked id a =
          Term.VBlocked (id, Term.spine_of [ a ], Term.rigid)
        in
        let rec deep n = if n = 0 then x else pair x (deep (n - 1)) in
        let value =
          pair
            (blocked f (blocked g (deep 24)))
            (blocked g (Term.VFlex (hole, [])))
        in
        let scan () =
          Metas.retry_readback st ~block:(-1) (( = ) hole) 1 value
        in
        Test.assert_eq ~expected:true (scan ());
        st.metas.(hole).solution <- Some x;
        Test.assert_eq ~expected:false (scan ());
        Test.assert_eq ~expected:0 (Term.depth st)
      in
      List.iter check modes);
  it "should finish the pending scan inside an opaque block" (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Lossy;
        let hole = Term.fresh_meta core in
        let outer = Term.VRigid (0, []) in
        let open_ = Term.VFlex (hole, []) in
        let scan block count tail =
          let fields =
            List.init count (fun i ->
                { Term.operand_raw = (if i + 1 = count then tail else outer) })
          in
          Metas.retry_readback core ~block (( = ) hole) 1
            (Term.VCon (0, fields))
        in
        (* The constructor itself takes one visit. Outside an opaque block
           the local limit conservatively retains the parent. *)
        Test.assert_eq ~expected:false (scan (-1) 1023 outer);
        Test.assert_eq ~expected:true (scan (-1) 1024 outer);
        Test.assert_eq ~expected:false (scan 0 1024 outer);
        Test.assert_eq ~expected:true (scan 0 1024 open_);
        core.metas.(hole).Term.solution <- Some outer;
        Test.assert_eq ~expected:false (scan 0 1024 open_);
        Test.assert_eq ~expected:0 (Term.depth core)
      in
      List.iter check modes);
  it "should keep both applied fields pending beyond a local scan" (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Unique;
        core.retain_calls <- true;
        let hole = Term.fresh_meta core in
        let outer = Term.VRigid (0, []) and goal = Term.VFlex (hole, []) in
        let field id value =
          { Term.operand_raw = Term.VCall (id, Term.spine_of [ outer ], value) }
        in
        let scan ?(reverse = false) ?(nested = false) block count tail =
          let args =
            List.init count (fun i -> if i + 1 = count then tail else outer)
          in
          let first = field 1 (Term.VRigid (0, Term.spine_of args)) in
          let second = field 2 (Term.VDef (Term.erased, [])) in
          let first =
            if nested then
              { Term.operand_raw = Term.VCon (0, [ first; second ]) }
            else first
          in
          let fields =
            if reverse then [ second; first ] else [ first; second ]
          in
          Metas.retry_readback core ~block (( = ) hole) 1
            (Term.VCon (0, fields))
        in
        Test.assert_eq ~expected:false (scan (-1) 1021 outer);
        Test.assert_eq ~expected:true (scan (-1) 1022 outer);
        Test.assert_eq ~expected:false (scan ~reverse:true (-1) 1022 outer);
        Test.assert_eq ~expected:false (scan 0 1022 outer);
        Test.assert_eq ~expected:true (scan 0 1022 goal);
        (* The nested pair and its extra field consume two visits. *)
        let nested = scan ~nested:true in
        Test.assert_eq ~expected:false (nested (-1) 1019 outer);
        Test.assert_eq ~expected:true (nested (-1) 1020 outer);
        Test.assert_eq ~expected:false (nested 0 1020 outer);
        Test.assert_eq ~expected:true (nested 0 1020 goal);
        Test.assert_eq ~expected:true (nested (-1) 1 goal);
        Test.assert_eq ~expected:false (nested ~reverse:true (-1) 1020 outer);
        Test.assert_eq ~expected:true (scan (-1) 1 goal);
        core.metas.(hole).Term.solution <- Some outer;
        Test.assert_eq ~expected:false (nested (-1) 1 goal);
        Test.assert_eq ~expected:false (scan (-1) 1 goal);
        Test.assert_eq ~expected:0 (Term.depth core)
      in
      List.iter check modes)
