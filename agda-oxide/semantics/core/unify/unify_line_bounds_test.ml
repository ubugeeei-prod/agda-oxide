let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let cells, variable, set_value = Unify_fixture_test.(cells, variable, set_value)
let modes = [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]
let tree values = Term.VCon (Term.erased, cells values)
let wide head = tree (head :: List.init 256 (fun _ -> variable 0))

let register it =
  it "should reuse the bound of the first live identity slot at a new ceiling"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let env = Eval.Identity_environment.make 8 in
      let body = Term.App (Term.Var 3, Term.Var 6) in
      let value = Term.VLam (Term.explicit "i", { Term.env; body }) in
      let fits size expected cost =
        let before = st.fuel in
        assert_eq ~expected (Eval.component_fits Eval.engine st size value);
        equal_int ~expected:cost (before - st.fuel);
        equal_int ~expected:0 st.depth
      in
      Eval.with_record_lines st (fun () ->
          Unify.set_solution st meta set_value;
          Term.charge st 4096;
          Eval.with_line_bounds st (fun () ->
              fits 5 false 2;
              ignore (Eval.transport_bound st (wide (variable 0)));
              fits 6 true 2;
              fits 5 false 1;
              equal_int ~expected:6 (Eval.transport_bound st value);
              equal_int ~expected:8 (Eval.rigid_bound st value))));
  it "should share a single bucket only in a warm line after a solve" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let meta = Term.fresh_meta st in
        let fields n = List.init n (fun _ -> variable 5) in
        let small = tree (fields 6) and shared = tree (fields 7) in
        let prefix = fields 31 in
        let containing = tree (prefix @ [ shared ]) in
        let read cost value =
          let before = st.fuel in
          equal_int ~expected:6 (Eval.transport_bound st value);
          equal_int ~expected:cost (before - st.fuel)
        in
        let capacity expected =
          match st.scope.bounds with
          | None -> equal_int ~expected 0
          | Some (keys, bounds) ->
              equal_int ~expected (Array.length keys);
              equal_int ~expected (Array.length bounds)
        in
        Eval.with_record_lines st (fun () ->
            Term.charge st 4096;
            read 40 containing;
            capacity 0;
            Unify.set_solution st meta set_value;
            (* The private walker keeps the original delay. *)
            read 40 containing;
            capacity 0;
            Eval.with_line_bounds st (fun () ->
                read 32 (tree prefix);
                capacity 0;
                read 40 containing;
                capacity 4;
                read 1 shared;
                read 7 small;
                read 7 small;
                let before = st.fuel in
                assert_eq ~expected:false
                  (Eval.component_fits Eval.engine st 5 shared);
                equal_int ~expected:1 (before - st.fuel);
                equal_int ~expected:0 st.depth;
                (* A parent that started in the small table cannot
                   publish a partial result in the replacement. *)
                read 256 (tree (fields 255));
                capacity 4;
                let large = tree (fields 256) in
                read 257 large;
                capacity 256;
                read 257 large;
                read 1 large);
            capacity 0)
      in
      List.iter check modes);
  it "should share full tables only after the local line grows" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let meta = Term.fresh_meta st in
        let shared = wide (Term.VFlex (meta, [])) in
        let delay = wide (variable 0) in
        let cost expected level =
          let before = st.fuel in
          equal_int ~expected:level (Eval.transport_bound st shared);
          equal_int ~expected (before - st.fuel)
        in
        let compare level =
          Unify.set_solution st meta (variable level);
          let read expected =
            Eval.with_line_bounds st (fun () ->
                require (Option.is_none st.scope.bounds) "eager table";
                equal_int ~expected:1 (Eval.transport_bound st delay);
                cost expected (level + 1))
          in
          read 258;
          read 1;
          (* A new line still walks its short inputs without the table. *)
          Eval.with_line_bounds st (fun () -> cost 258 (level + 1));
          assert_eq ~expected:false (Eval.can_reuse_opening st)
        in
        Eval.with_record_lines st (fun () ->
            Term.charge st 4096;
            assert_eq ~expected:Unify.Fits
              (Unify.trial ~commit:false st (fun () -> compare 4));
            (* Same solve count and value identity, different solution. *)
            compare 11;
            let next = Term.fresh_meta st in
            Unify.set_solution st next set_value;
            Eval.with_line_bounds st (fun () ->
                ignore (Eval.transport_bound st delay);
                cost 258 12));
        require (st.scope.solved_bounds = Null) "retained a comparison"
      in
      List.iter check modes);
  it "should clear full tables when an enclosing comparison fails" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let read () =
        Eval.with_record_lines st (fun () ->
            Unify.set_solution st meta set_value;
            Term.charge st 4096;
            Eval.with_line_bounds st (fun () ->
                ignore (Eval.transport_bound st (wide (variable 1))));
            require (st.scope.solved_bounds <> Null) "missing full table";
            raise Term.Mismatch)
      in
      Unify_fixture_test.mismatch read;
      require (st.scope.solved_bounds = Null) "leaked a failed comparison");
  it "should use an opened family's bound to stop at a nested component"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let meta = Term.fresh_meta st in
        let shared = wide (Term.VFlex (meta, [])) in
        let family =
          Term.VLam
            ( Term.explicit "i",
              { Term.body = Term.Var 1; env = cells [ shared ] } )
        in
        let test size value = Eval.component_fits Eval.engine st size value in
        Eval.with_record_lines st (fun () ->
            let read () =
              equal_int ~expected:1 (Eval.transport_bound st shared)
            in
            read ();
            read ();
            let outer = st.scope.bounds in
            let trial point fail =
              Unify.trial ~commit:false st (fun () ->
                  Unify.set_solution st meta (variable point);
                  Term.charge st 4096;
                  Eval.with_line_bounds st (fun () ->
                      require (Option.is_none st.scope.bounds) "old bounds";
                      assert_eq ~expected:false (Eval.can_reuse_opening st);
                      ignore (Eval.transport_bound st (wide (variable 0)));
                      let #(size, line) = Eval.open_record_line st family in
                      equal_int ~expected:(point + 1) size;
                      require (line == shared) "different component";
                      let parent = tree [ shared; variable 40 ] in
                      let before = st.fuel in
                      assert_eq ~expected:false (test point parent);
                      equal_int ~expected:2 (before - st.fuel);
                      equal_int ~expected:0 st.depth;
                      let before = st.fuel in
                      assert_eq ~expected:true (test size shared);
                      equal_int ~expected:1 (before - st.fuel);
                      equal_int ~expected:41 (Eval.transport_bound st parent);
                      if fail then raise Term.Mismatch))
            in
            assert_eq ~expected:Unify.Different (trial 6 true);
            require (outer == st.scope.bounds) "lost bounds on mismatch";
            assert_eq ~expected:Unify.Fits (trial 11 false);
            require (outer == st.scope.bounds) "lost bounds on return";
            let before = st.fuel in
            read ();
            equal_int ~expected:1 (before - st.fuel));
        require (Option.is_none st.scope.bounds) "leaked bounds"
      in
      List.iter check modes);
  it "should retain completed children but never the rejected prefix" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let meta = Term.fresh_meta st in
        let shared = wide (variable 2) in
        let parent = tree [ shared; variable 3; variable 40 ] in
        Eval.with_record_lines st (fun () ->
            Unify.set_solution st meta set_value;
            Term.charge st 4096;
            Eval.with_line_bounds st (fun () ->
                ignore (Eval.transport_bound st (wide (variable 0)));
                let before = st.fuel in
                assert_eq ~expected:false
                  (Eval.component_fits Eval.engine st 3 parent);
                (* The parent, the child's 258 visits and the first witness. *)
                equal_int ~expected:260 (before - st.fuel);
                equal_int ~expected:0 st.depth;
                let before = st.fuel in
                equal_int ~expected:3 (Eval.transport_bound st shared);
                equal_int ~expected:1 (before - st.fuel);
                equal_int ~expected:41 (Eval.transport_bound st parent)))
      in
      List.iter check modes);
  it "should keep warmup, capture, rewriting and marked inference private"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let disabled () =
        Eval.with_line_bounds st (fun () ->
            equal_int ~expected:0 st.scope.bounds_at;
            equal_int ~expected:6 (Eval.transport_bound st (wide (variable 5)));
            require (Option.is_none st.scope.bounds) "unexpected table")
      in
      Eval.with_record_lines st (fun () ->
          Unify.set_solution st meta set_value;
          Term.charge st 4095;
          disabled ();
          Eval.with_line_bounds st (fun () ->
              equal_int ~expected:st.solved st.scope.bounds_at);
          st.call_inference <- Term.Marked Term.Inference_ids.empty;
          disabled ();
          st.call_inference <- Term.Unique;
          Eval.with_operand_capture st ~quotation:Term.erased ~return:None
            disabled;
          st.rewriting <-
            { Term.no_rewriting with heads = [: 0 :]; rules = [: [] :] };
          disabled ()));
  it "should invalidate the inner table on another solve and charge each hit"
    (fun () ->
      let st = Term.create () in
      let first = Term.fresh_meta st and second = Term.fresh_meta st in
      let shared = wide (Term.VFlex (second, [])) in
      Eval.with_record_lines st (fun () ->
          Unify.set_solution st first set_value;
          Term.charge st 4096;
          let outer = st.scope.bounds_at in
          let read () =
            Eval.with_line_bounds st (fun () ->
                equal_int ~expected:1 (Eval.transport_bound st shared);
                equal_int ~expected:1 (Eval.transport_bound st shared);
                let trial () =
                  Unify.set_solution st second (variable 10);
                  assert_eq ~expected:false
                    (Eval.component_fits Eval.engine st 2 shared);
                  Eval.with_line_bounds st (fun () ->
                      equal_int ~expected:11 (Eval.transport_bound st shared))
                in
                assert_eq ~expected:Unify.Fits
                  (Unify.trial ~commit:false st trial);
                st.fuel <- 1;
                assert_eq ~expected:true
                  (Eval.component_fits Eval.engine st 1 shared);
                equal_int ~expected:0 st.fuel;
                ignore (Eval.component_fits Eval.engine st 1 shared))
          in
          raises ~expected:"step budget"
            ~matches:(function
              | Term.Resource_exhausted Term.Steps -> true | _ -> false)
            read;
          equal_int ~expected:outer st.scope.bounds_at;
          require (Option.is_none st.scope.bounds) "retained exhausted scope"))
