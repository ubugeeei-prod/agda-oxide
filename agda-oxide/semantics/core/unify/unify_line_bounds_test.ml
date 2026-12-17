let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let cells, variable, set_value = Unify_fixture_test.(cells, variable, set_value)
let modes = [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]
let tree values = Term.VCon (Term.erased, cells values)
let wide head = tree (head :: List.init 256 (fun _ -> variable 0))

let register it =
  it "should keep only the fixed lines of an applied pair filler" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let add name definition =
          Term.add_global st ~name ~type_:Unify_fixture_test.set
            ~type_value:set_value definition
        in
        let primitive name op = add name (Term.Primitive op) in
        let interval = primitive "I" Term.Interval_type in
        let zero = primitive "i0" Term.Interval_zero in
        let one = primitive "i1" Term.Interval_one in
        let min = primitive "meet" Term.Interval_min in
        let max = primitive "join" Term.Interval_max in
        let endpoints = { Term.zero; one; min; max } in
        let negation = primitive "neg" (Term.Interval_negation endpoints) in
        let names = { Term.interval; endpoints; negation } in
        let id = primitive "move" (Term.Kan (Term.Transport, names)) in
        let a = add "A" Term.Axiom and b = add "B" Term.Axiom in
        let meta = Term.fresh_meta st in
        let binder = Term.explicit "i" in
        let known =
          { binder with Term.transport_levels = Term.Closed_levels (0, 0) }
        in
        let body slot = Term.App (Term.Meta meta, Term.Var slot) in
        let fn p slot =
          Term.VLam
            (binder, { Term.env = []; body = Term.Pi (p, body 0, body slot) })
        in
        let source = fn known 1 in
        let level = Eval.Fields.constant_line Term.zero_level in
        let along source point =
          let at = Term.App (Term.App (Term.Def min, Term.Var 1), Term.Var 0) in
          Term.VLam
            ( binder,
              {
                Term.env = cells [ variable point; level; source ];
                body = Term.App (Term.Var 3, at);
              } )
        in
        let run fast source point face base arg =
          let family = along source point in
          let arguments = [ level; family; face; base; arg ] in
          if fast then
            Eval.transport st id names level family face base [ arg ] arguments
          else
            Eval.Transport.transport_open_line Eval.engine st id names ~level
              ~source:family ~family ~face ~base ~rest:[ arg ] arguments
        in
        let lookup source point =
          Eval.Function.find_function st id names source point
        in
        let empty source point =
          require (lookup source point = Null) "stale function line"
        in
        let move fast source point offset =
          run fast source point (variable offset)
            (variable (offset + 1))
            (variable (offset + 2))
        in
        let compare head =
          Unify.set_solution st meta (Term.VDef (head, []));
          empty source 1;
          let first = move true source 1 3 in
          require (lookup source 1 <> Null) "missed the independent line";
          empty source 2;
          empty (fn known 1) 1;
          require
            (Eval.Function.find_function st a names source 1 = Null)
            "different transport";
          let family = along source 1 in
          let decline family =
            let #(candidate, _) =
              Eval.Transport.filler_inputs st names family
            in
            require (candidate = Null) "unexpected reusable filler"
          in
          (match family with
          | Term.VLam (p, c) ->
              let open_levels = Term.Open_levels (Term.Var 0, Term.Var 1) in
              decline (Term.VLam ({ p with transport_levels = open_levels }, c));
              let applied = Term.VRigid (1, [ Term.EProj (0, a) ]) in
              decline
                (Term.VLam (p, { c with env = cells [ applied; level; source ] }))
          | _ -> Test.fail "missing family");
          st.scope.reading_endpoint <- true;
          decline family;
          st.scope.reading_endpoint <- false;
          Eval.with_operand_capture st ~quotation:Term.erased ~return:None
            (fun () -> decline family);
          let before = st.fuel in
          let actual = move true source 1 6 in
          let used = before - st.fuel in
          let before = st.fuel in
          let expected = move false source 1 6 in
          require (used < before - st.fuel) "reopened the function";
          assert_eq ~expected actual;
          require (first <> actual) "reused another face, base or argument";
          let face = variable 6 and base = variable 7 in
          let args = [ variable 8; variable 9 ] in
          let applied =
            Eval.transport st id names level family face base args
              ([ level; family; face; base ] @ args)
          in
          assert_eq ~expected:(Eval.apply st actual (variable 9)) applied;
          let dependent = fn known 0 in
          ignore (move true dependent 1 4);
          empty dependent 1;
          let unknown = fn binder 1 in
          ignore (move true unknown 1 4);
          empty unknown 1
        in
        Eval.with_record_lines st (fun () ->
            assert_eq ~expected:Unify.Fits
              (Unify.trial ~commit:false st (fun () -> compare a));
            compare b;
            let next = Term.fresh_meta st in
            Unify.set_solution st next set_value;
            empty source 1;
            for point = 0 to 4 do
              ignore (move true source point 7)
            done;
            empty source 0;
            require (lookup source 4 <> Null) "lost the latest function");
        require (st.scope.function_lines = Null) "function survived comparison";
        Unify_fixture_test.mismatch (fun () ->
            Eval.with_record_lines st (fun () ->
                let next = Term.fresh_meta st in
                Unify.set_solution st next set_value;
                ignore (move true source 1 3);
                require (lookup source 1 <> Null) "missing function";
                raise Term.Mismatch));
        require (st.scope.function_lines = Null) "function survived failure";
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check modes);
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
