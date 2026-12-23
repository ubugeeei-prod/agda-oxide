let register it =
  let modes = [ Term.Reference; Term.Cached; Term.Projection; Term.Native ] in
  let parent () =
    {
      Session.obligation_ctx = Context.empty ();
      obligation_meta = Term.VFlex (0, []);
      obligation_type = Term.set_zero;
      obligation_token = 0;
      obligation_mode = Session.Compile_time;
      obligation_irrelevant = false;
      obligation_binder = false;
      obligation_unused_sort = false;
      obligation_field = Null;
    }
  in
  it "should distinguish completed function fields on the same parent"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Lossy;
        let binder = Term.explicit "x" in
        let body = { Term.env = []; body = Term.Var 0 } in
        let value = Term.VLam (binder, body) in
        let pi = Term.VPi (binder, Term.set_zero, body) in
        let owner = parent () in
        let calls = ref 0 in
        let visit ?(complete = true) ?(parent = 1) index =
          let run _ _ _ =
            incr calls;
            Term.charge core 65536;
            complete
          in
          Metas.check_ordinary_field core run owner
            (Metas.field_path parent index)
            value pi
        in
        let pass () = List.iter (fun i -> visit i) [ 2; 4; 3; 0; 5; 1 ] in
        visit ~complete:false 3;
        pass ();
        pass ();
        Test.assert_eq ~expected:7 !calls;
        Term.withhold_definitions core;
        visit 3;
        visit 3;
        Test.assert_eq ~expected:8 !calls;
        let nested = Metas.field_path 1 0 in
        visit ~parent:nested 3;
        visit 3;
        Test.assert_eq ~expected:10 !calls;
        visit 6;
        visit 3;
        Test.assert_eq ~expected:11 !calls;
        let high = max_int lsr 6 in
        visit ~parent:high 5;
        visit ~parent:high 5;
        visit ~parent:(high + 1) 5;
        visit ~parent:(high + 1) 5;
        Test.assert_eq ~expected:14 !calls
      in
      List.iter check modes);
  it "should distinguish every subset of six siblings from the largest path"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Lossy;
        let root = max_int lsr 6 in
        let body = { Term.env = []; body = Term.Var 0 } in
        let pi = Term.VPi (Term.explicit "x", Term.set_zero, body) in
        let expected = Term.VCall (0, [], pi) in
        let subset members =
          let owner = parent () in
          let visit ~complete index =
            let called = ref false in
            let run _ () _ =
              called := true;
              Term.charge core 65536;
              complete
            in
            Metas.check_field core run owner
              (Metas.field_path root index)
              () expected;
            !called
          in
          List.iter
            (fun i -> Test.assert_eq ~expected:true (visit ~complete:true i))
            members;
          for i = 0 to 5 do
            Test.assert_eq
              ~expected:(not (List.mem i members))
              (visit ~complete:false i)
          done;
          Test.assert_eq ~expected:true (visit ~complete:true 62);
          Test.assert_eq ~expected:false (visit ~complete:true 62);
          List.iter
            (fun i -> Test.assert_eq ~expected:true (visit ~complete:false i))
            members;
          Test.assert_eq ~expected:true (visit ~complete:true 63);
          Test.assert_eq ~expected:true (visit ~complete:true 63);
          Test.assert_eq ~expected:false (visit ~complete:true 62)
        in
        let rec subsets i members =
          if i = 6 then subset members
          else (
            subsets (i + 1) members;
            subsets (i + 1) (i :: members))
        in
        subsets 0 []
      in
      List.iter check modes);
  it "should reuse only finished comparisons at the same field in a settlement"
    (fun () ->
      let st = Term.create ~max_steps:500_000 () in
      st.faces <- { Term.no_faces with path = 0 };
      st.call_inference <- Term.Lossy;
      let domain = Term.set_zero in
      let expected =
        Term.VPi
          (Term.explicit "x", domain, { Term.env = []; body = Term.Var 0 })
      in
      let calls = ref 0 in
      let checked =
        Metas.check_function_field st (fun _ run _ ->
            incr calls;
            Term.charge st 16384;
            run ())
      in
      let parent = ref 0 in
      let a = Metas.field_path 1 0 and b = Metas.field_path 1 1 in
      let check path = checked parent path (fun () -> true) expected in
      check a;
      check a;
      Test.assert_eq ~expected:1 !calls;
      check b;
      checked (ref 0) a (fun () -> true) expected;
      Test.assert_eq ~expected:3 !calls;
      Term.withhold_definitions st;
      checked parent a (fun () -> false) expected;
      check a;
      Test.assert_eq ~expected:5 !calls;
      let deep = Metas.field_path max_int 0 in
      Test.assert_eq ~expected:0 (Metas.field_path 1 63);
      Test.assert_eq ~expected:0 (Metas.field_path deep 2);
      check deep;
      check deep;
      Test.assert_eq ~expected:7 !calls;
      let nested = Metas.field_path a 0 in
      checked parent nested
        (fun () ->
          st.postponed <-
            {
              Term.level = 0;
              left = domain;
              right = domain;
              origin = 0;
              inversion = 0;
              arguments = 0;
              guarded = false;
            }
            :: st.postponed;
          true)
        expected;
      check nested;
      Test.assert_eq ~expected:9 !calls;
      let later = Metas.field_path b 0 in
      checked parent later
        (fun () ->
          st.solved <- st.solved + 1;
          true)
        expected;
      check later;
      Test.assert_eq ~expected:11 !calls);
  it
    "should recheck rigid fields after changing the completed prefix or \
     rolling back" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:1_000_000 () in
        let id =
          Term.add_global st ~name:"f" ~type_:(Term.Sort Term.Level_universe)
            ~type_value:Term.set_zero Term.Axiom
        in
        let parent =
          {
            Session.obligation_ctx = Context.empty ();
            obligation_meta = Term.VFlex (0, []);
            obligation_type = Term.set_zero;
            obligation_token = 0;
            obligation_mode = Session.Compile_time;
            obligation_irrelevant = false;
            obligation_binder = false;
            obligation_unused_sort = false;
            obligation_field = Null;
          }
        in
        let calls = ref 0 in
        let visit ?(ok = true) ?(cost = 8192) blocker =
          let field =
            Term.VBlocked (id, Term.spine_of [ Term.VRigid (0, []) ], blocker)
          in
          Metas.check_rigid_field st
            (fun _ _ _ ->
              incr calls;
              Term.charge st cost;
              ok)
            parent (Metas.field_path 1 1) field
            (Term.VDef (id, []))
        in
        st.scope.completed_globals <- id;
        visit Term.rigid;
        st.scope.completed_globals <- id + 1;
        visit ~ok:false Term.rigid;
        visit Term.rigid;
        visit Term.rigid;
        Test.equal_int ~expected:3 !calls;
        visit (Term.undefined id);
        visit (Term.fresh_meta st);
        Test.equal_int ~expected:5 !calls;
        Term.withhold_definitions st;
        visit Term.rigid;
        visit Term.rigid;
        Test.equal_int ~expected:6 !calls;
        st.scope.completed_globals <- id;
        visit Term.rigid;
        Test.equal_int ~expected:7 !calls;
        Term.withhold_definitions st;
        st.scope.completed_globals <- id + 1;
        visit ~cost:8191 Term.rigid;
        visit ~cost:8191 Term.rigid;
        Test.equal_int ~expected:9 !calls
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should carry completed sibling fields across ordinary retries" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:4000000 () in
        st.call_inference <- Term.Lossy;
        let pi =
          Term.VPi
            ( Term.explicit "x",
              Term.set_zero,
              { Term.env = []; body = Term.Var 0 } )
        in
        let expected = Term.VCall (0, [], pi) in
        let calls = ref 0 and owner = parent () in
        let a = Metas.field_path 1 0 and b = Metas.field_path 1 1 in
        let run ?(core = st) ?(who = owner) ?(cost = 65536) ?(ty = expected)
            ?(action = fun () -> true) path =
          let visit =
            Metas.check_field core (fun _ () _ ->
                incr calls;
                Term.charge core cost;
                action ())
          in
          visit who path () ty
        in
        run a;
        run a;
        Test.assert_eq ~expected:1 !calls;
        run ~who:(parent ()) a;
        run ~ty:pi a;
        run 0;
        run 0;
        run b;
        run a;
        run b;
        Test.assert_eq ~expected:6 !calls;
        run (Metas.field_path 1 2);
        Test.assert_eq ~expected:7 !calls;
        let fork = Term.fork st ~fuel:1000000 in
        run ~core:fork a;
        Term.withhold_definitions st;
        run a;
        st.solution_trail <- Some [];
        run a;
        st.solution_trail <- None;
        Test.assert_eq ~expected:10 !calls;
        let retry action =
          Term.withhold_definitions st;
          let before = !calls in
          run ~action a;
          run a;
          Test.assert_eq ~expected:(before + 2) !calls
        in
        retry (fun () -> false);
        retry (fun () ->
            Term.withhold_definitions st;
            true);
        retry (fun () ->
            st.solved <- st.solved + 1;
            true);
        retry (fun () ->
            ignore (Term.fresh_meta st);
            true);
        retry (fun () ->
            st.scope.argument_reads <- st.scope.argument_reads + 1;
            true);
        Term.withhold_definitions st;
        run ~cost:65535 a;
        run a;
        Test.assert_eq ~expected:22 !calls;
        st.depth <- 1;
        run a;
        st.depth <- 0;
        run a;
        ignore
          (Term.add_global st ~name:"opaque"
             ~type_:(Term.Sort Term.Level_universe) ~type_value:Term.set_zero
             Term.Axiom);
        run a;
        Test.assert_eq ~expected:24 !calls;
        st.scope.completed_globals <- Term.global_count st;
        run a;
        run a;
        Test.assert_eq ~expected:25 !calls;
        run b;
        Term.withhold_definitions st;
        run b;
        run a;
        run b;
        run a;
        Test.assert_eq ~expected:28 !calls;
        let other = Metas.field_path b 0 in
        run other;
        run ~action:(fun () -> false) (Metas.field_path b 1);
        run (Metas.field_path b 1);
        run other;
        Test.assert_eq ~expected:31 !calls;
        retry (fun () ->
            st.postponed <-
              {
                Term.level = 0;
                left = pi;
                right = expected;
                origin = 0;
                inversion = 0;
                arguments = 0;
                guarded = false;
              }
              :: st.postponed;
            true)
      in
      List.iter check modes)
