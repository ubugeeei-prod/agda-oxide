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
      List.iter check modes);
  it "should reuse absence only in the same closed meta store" (fun () ->
      let st = Term.create ~max_steps:500_000 () in
      st.faces <- { Term.no_faces with path = 0 };
      let kept = Term.fresh_meta st and solved = Term.fresh_meta st in
      st.metas.(solved).solution <- Some Term.set_zero;
      let closed = Metas.closed_store st (( = ) kept) ~block:(-1) in
      Test.assert_eq ~expected:false (closed Term.set_zero);
      Term.charge st 65536;
      Test.assert_eq ~expected:true (closed Term.set_zero);
      let after = Term.remaining_steps st in
      Test.assert_eq ~expected:true (closed Term.set_zero);
      Test.assert_eq ~expected:after (Term.remaining_steps st);
      let fresh = Term.fresh_meta st in
      Term.freeze_meta st fresh;
      Test.assert_eq ~expected:false (closed Term.set_zero);
      Term.charge st 65536;
      Test.assert_eq ~expected:false (closed Term.set_zero);
      st.metas.(fresh).solution <- Some Term.set_zero;
      Term.charge st 65536;
      Test.assert_eq ~expected:true (closed Term.set_zero);
      Term.retract st [ (fresh, None) ] ~count:(Term.meta_count st);
      Test.assert_eq ~expected:false (closed Term.set_zero);
      Term.charge st 65536;
      Test.assert_eq ~expected:false (closed Term.set_zero));
  it "should survey a settled ordinary store once for each change" (fun () ->
      let st = Term.create () in
      let kept = Term.fresh_meta st in
      Term.freeze_meta st kept;
      st.scope.completed_metas <- Term.meta_count st;
      let solved = Term.fresh_meta st in
      let closed = Metas.closed_store st (( = ) kept) in
      let scan () = closed ~block:(-1) Term.set_zero in
      Test.assert_eq ~expected:false (scan ());
      let before = Term.remaining_steps st in
      Test.assert_eq ~expected:false (scan ());
      Test.assert_eq ~expected:before (Term.remaining_steps st);
      Unify.set_solution st solved Term.set_zero;
      Test.assert_eq ~expected:true (scan ());
      let after = Term.remaining_steps st in
      Test.assert_eq ~expected:true (after < before);
      Test.assert_eq ~expected:true (scan ());
      Test.assert_eq ~expected:after (Term.remaining_steps st);
      Test.assert_eq ~expected:false (closed ~block:0 Term.set_zero);
      let open_store = Metas.closed_store st (fun _ -> false) in
      Test.assert_eq ~expected:false (open_store ~block:(-1) Term.set_zero);
      let fresh = Term.fresh_meta st in
      Test.assert_eq ~expected:false (scan ());
      Term.retract st [ (solved, None) ] ~count:fresh;
      Test.assert_eq ~expected:false (scan ()));
  it "should charge a store survey before certifying closure" (fun () ->
      let st = Term.create ~max_steps:65536 () in
      st.faces <- { Term.no_faces with path = 0 };
      let kept = Term.fresh_meta st in
      let closed = Metas.closed_store st (( = ) kept) ~block:(-1) in
      Term.charge st 65536;
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (closed Term.set_zero)));
  it "should verify every solution before skipping an applied pair" (fun () ->
      let check image eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let m = Term.fresh_meta st in
        let x = { Term.operand_raw = Term.VFlex (m, []) } in
        let map v = { Term.operand_raw = Term.VCall (0, [ Term.EApp x ], v) } in
        let left = map (Term.VDef (Term.erased, [])) in
        let right = map (image x) in
        let pair = Term.VCon (1, [ left; right ]) in
        let closed = Metas.closed_store st (( = ) m) in
        let scan () = closed ~block:(-1) pair in
        st.solved <- 1;
        Test.assert_eq ~expected:false (scan ());
        st.metas.(m).solution <- Some Term.set_zero;
        Test.assert_eq ~expected:true (scan ());
        let after = st.fuel in
        Test.assert_eq ~expected:true (scan ());
        Test.assert_eq ~expected:after st.fuel;
        Test.assert_eq ~expected:false (closed ~block:0 pair);
        Test.assert_eq ~expected:false (closed ~block:(-1) left.operand_raw);
        let partial = Term.VCon (1, [ left; left ]) in
        Test.assert_eq ~expected:false (closed ~block:(-1) partial);
        st.call_inference <- Term.Lossy;
        Test.assert_eq ~expected:false (scan ());
        st.call_inference <- Term.Unique;
        st.faces <- { Term.no_faces with path = 0 };
        Test.assert_eq ~expected:false (scan ());
        st.faces <- Term.no_faces;
        Term.retract st [ (m, None) ] ~count:1;
        Test.assert_eq ~expected:false (scan ());
        st.metas.(m).solution <- Some Term.set_zero;
        Test.assert_eq ~expected:true (scan ());
        ignore (Term.fresh_meta st);
        Test.assert_eq ~expected:false (scan ())
      in
      List.iter
        (fun mode ->
          check (fun x -> Term.VCon (1, [ x ])) mode;
          check (fun x -> Term.VDef (Term.erased, [ Term.EApp x ])) mode)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ])
