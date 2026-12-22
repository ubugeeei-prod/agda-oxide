let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, add, datatype, naturals =
  Eval_fixture_test.(cells, set, add, datatype, naturals)

let normal = Eval_fixture_test.normal

let register it =
  it "should keep the checked builder of a nested pair of functions" (fun () ->
      let check eval_mode =
        let module F = Eval_fixture_test in
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let x = Term.explicit "x" in
        let arrow a b = Term.Pi (x, a, b) in
        let n, _, _, plus = naturals st in
        let nat = Term.Def n in
        let fn = arrow nat nat in
        let product =
          add st "Product"
            (arrow set (arrow set set))
            (datatype ~parameters:2 ())
        in
        let prod a b = Term.App (Term.App (Term.Def product, a), b) in
        let pair =
          add st "pair"
            (arrow set
               (arrow set
                  (arrow (Term.Var 1)
                     (arrow (Term.Var 1) (prod (Term.Var 3) (Term.Var 2))))))
            (Term.Constructor
               {
                 datatype = product;
                 ordinal = 0;
                 parameters = 2;
                 fields = 2;
                 index_fields = None;
               })
        in
        F.complete st product [| pair |] [||];
        let map =
          add st "maps" (arrow nat (prod fn (prod fn fn))) (F.function_ ())
        in
        let pack a b = Term.App (Term.App (Term.Con pair, a), b) in
        let id = Term.Lam (x, Term.Var 0) in
        let body = pack id (pack id (Term.Lam (x, Term.Var 1))) in
        F.install st map (Term.Bind (Term.Body body));
        let arg = Term.VRigid (0, []) in
        let run () =
          st.scope.undeferred <- map;
          Eval.apply_global st map [ arg ]
        in
        let image = run () in
        (match image with
        | Term.VCon _ -> ()
        | _ -> fail "retained an unfinished builder");
        st.scope.completed_globals <- Term.global_count st;
        let call = run () in
        (match call with
        | Term.VCall (head, args, _) ->
            equal_int ~expected:map head;
            assert_eq ~expected:(Term.spine_of [ arg ]) args
        | _ -> fail "lost a completed builder");
        assert_eq ~expected:image (Eval.force st call);
        let accepts = Eval.unique_retains st map in
        assert_eq ~expected:false (Eval.unique_retains st plus image);
        let lambda = Eval.eval st [] id in
        let simple = Term.VCon (pair, cells [ lambda; lambda ]) in
        assert_eq ~expected:false (accepts simple);
        assert_eq ~expected:false
          (accepts (Term.VCon (pair, cells [ simple; arg ])));
        st.scope.reading_endpoint <- true;
        assert_eq ~expected:false (accepts image)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should retain a completed map and retry its blocked image on demand"
    (fun () ->
      let check eval_mode =
        let module F = Eval_fixture_test in
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let n, zero, _, plus = naturals st in
        let unary = Term.Pi (Term.explicit "x", Term.Def n, Term.Def n) in
        let pending = add st "pending" unary (F.function_ ()) in
        let map = add st "map" unary (F.function_ ()) in
        let arg = Term.Var 0 in
        let wait = Term.App (Term.Def pending, arg) in
        let body = Term.App (Term.App (Term.Def plus, wait), arg) in
        F.install st map (Term.Bind (Term.Body body));
        let x = Term.VRigid (0, []) in
        let run () =
          st.scope.undeferred <- map;
          Eval.apply_global st map [ x ]
        in
        let blocked = run () in
        (match blocked with
        | Term.VBlocked (id, _, b) ->
            equal_int ~expected:plus id;
            equal_int ~expected:(Term.undefined pending) b
        | _ -> fail "expected a blocked sum");
        st.scope.completed_globals <- Term.global_count st;
        let retained = run () in
        (match retained with
        | Term.VCall (id, args, image) ->
            equal_int ~expected:map id;
            assert_eq ~expected:(Term.spine_of [ x ]) args;
            assert_eq ~expected:blocked image
        | _ -> fail "lost the completed map");
        assert_eq ~expected:blocked (Eval.force st retained);
        let check_blocker b =
          let v = Term.VBlocked (plus, Term.spine_of [ x; x ], b) in
          assert_eq ~expected:false (Eval.unique_retains st map v)
        in
        check_blocker Term.rigid;
        check_blocker (Term.fresh_meta st);
        check_blocker (Term.undefined (add st "later" unary (F.function_ ())));
        let decline () =
          assert_eq ~expected:false (Eval.unique_retains st map blocked)
        in
        Eval.with_operand_capture st ~quotation:map ~return:None decline;
        st.scope.reading_endpoint <- true;
        decline ();
        st.scope.reading_endpoint <- false;
        st.scope.reading_line <- true;
        decline ();
        st.scope.reading_line <- false;
        st.faces <- { st.faces with path = map };
        decline ();
        st.faces <- Term.no_faces;
        (Term.global st map).sealed <- true;
        decline ();
        (Term.global st map).sealed <- false;
        st.rewriting <-
          { Term.no_rewriting with heads = [: map :]; rules = [: [] :] };
        decline ();
        st.rewriting <- Term.no_rewriting;
        F.install st pending (Term.Bind (Term.Body (Term.Con zero)));
        let limited = Term.fork st ~fuel:0 in
        F.exhausts_steps (fun () -> ignore (Eval.force limited retained));
        let shallow = Term.fork st ~fuel:100 in
        shallow.depth <- shallow.max_depth;
        raises ~expected:"depth limit"
          ~matches:(function
            | Term.Resource_exhausted Term.Depth -> true | _ -> false)
          (fun () -> ignore (Eval.force shallow retained));
        assert_eq ~expected:x (Eval.force st retained);
        equal_int ~expected:0 st.depth
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should share descending identity substitutions through size 64" (fun () ->
      let make = Eval.Identity_environment.make in
      let shared = Eval.Identity_environment.is_shared in
      for size = 0 to 65 do
        let env = make size in
        let expected =
          List.init size (fun i -> Term.VRigid (size - i - 1, []))
        in
        assert_eq ~expected:(cells expected) env;
        assert_eq ~expected:(size > 0 && size <= 64) (shared env);
        if size > 0 && size <= 64 then
          require (List.tl env == make (size - 1)) "copied identity suffix"
      done;
      assert_eq ~expected:false (shared (List.map Fun.id (make 4)));
      let iterations = 10_000 in
      Test.measure_allocation "shared identity environments" ~iterations
        ~expected:iterations (fun () ->
          let hits = ref 0 in
          for i = 1 to iterations do
            let env = Eval.Identity_environment.make (1 + (i land 63)) in
            if Eval.Identity_environment.is_shared env then incr hits
          done;
          !hits));
  it "should ensure that redexes reduce and normal forms are stable" (fun () ->
      let st = Term.create () in
      let identity = Term.Lam (Term.explicit "x", Term.Var 0) in
      require
        (normal st (Term.App (identity, set)) = set)
        "a beta redex did not reduce";
      require (normal st identity = identity) "a normal form changed";
      let constant =
        Term.Lam (Term.explicit "x", Term.Lam (Term.explicit "y", Term.Var 1))
      in
      require
        (normal st
           (Term.App (Term.App (constant, set), Term.Def Term.level_type))
        = set)
        "the wrong variable was returned");
  it "should take curried arguments in order within one binder of depth"
    (fun () ->
      let curried =
        Term.Lam
          ( Term.explicit "x",
            Term.Lam
              (Term.explicit "y", Term.Lam (Term.explicit "z", Term.Var 1)) )
      in
      let applied =
        Term.App
          ( Term.App
              (Term.App (curried, Term.Lit (Term.Nat 1)), Term.Lit (Term.Nat 2)),
            Term.Lit (Term.Nat 3) )
      in
      let st = Term.create ~max_depth:1 () in
      assert_eq ~expected:(Term.VLit (Term.Nat 2)) (Eval.eval st [] applied);
      equal_int ~expected:0 (Term.depth st);
      assert_eq
        ~expected:(Term.Lam (Term.explicit "z", Term.Lit (Term.Nat 2)))
        (normal
           (Term.create ~max_depth:2 ())
           (Term.App
              (Term.App (curried, Term.Lit (Term.Nat 1)), Term.Lit (Term.Nat 2))));
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (Eval.eval (Term.create ~max_depth:0 ()) [] applied)));
  it "should use the current meta solution on a slice of an open environment"
    (fun () ->
      let check mode =
        let st = Term.create ~eval_mode:mode ~max_depth:1 ~max_steps:0 () in
        let id = Term.fresh_meta st in
        let env = List.init 7 (fun i -> Term.VRigid (i, [])) in
        let captured = [ Term.VLit (Term.Nat 11); Term.VLit (Term.Nat 13) ] in
        let env_cells = cells env and captured_cells = cells captured in
        let binder = Term.explicit "_" in
        let call =
          Term.App
            ( Term.App (Term.App (Term.Meta id, Term.Var 4), Term.Var 3),
              Term.Var 2 )
        in
        let run () = Eval.eval st env_cells call in
        let neutral = run () in
        let supplied = List.map (List.nth env) [ 2; 3; 4 ] in
        assert_eq
          ~expected:
            (Term.VFlex
               ( id,
                 List.map (fun v -> Term.EApp { Term.operand_raw = v }) supplied
               ))
          neutral;
        let solve body =
          st.Term.metas.(id).Term.solution <-
            Some
              (Eval.eval st captured_cells
                 (Term.Lam (binder, Term.Lam (binder, Term.Lam (binder, body)))))
        in
        List.iteri
          (fun slot expected ->
            solve (Term.Var slot);
            require (run () == expected) "selected a different value";
            require
              (Eval.force st neutral == expected)
              "replaying the unsolved spine changed its result")
          (supplied @ captured);
        solve (Term.Lam (binder, Term.Var 3));
        (match run () with
        | Term.VLam (_, closure) ->
            assert_eq ~expected:(cells (supplied @ captured)) closure.Term.env;
            require
              (Eval.drop_variables closure.env 3 == captured_cells)
              "lost the captured suffix";
            require
              (closure.env != Eval.drop_variables env_cells 2)
              "aliased the caller's bindings"
        | _ -> fail "expected a residual closure");
        st.metas.(id).Term.solution <- None;
        assert_eq ~expected:neutral (run ());
        equal_int ~expected:0 (Term.depth st);
        equal_int ~expected:0 (Term.remaining_steps st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should read unary operands from the supplied slice and its captures"
    (fun () ->
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let meta = Term.fresh_meta st in
      let b = Term.explicit "_" in
      let captured = Term.VRigid (7, []) in
      let env =
        [
          { Term.operand_raw = Term.VLit (Term.Nat 8) };
          { Term.operand_raw = Term.VRigid (3, []) };
          { Term.operand_raw = Term.VRigid (2, []) };
          { Term.operand_raw = Term.VRigid (1, []) };
        ]
      in
      let call = Term.App (Term.App (Term.Meta meta, Term.Var 2), Term.Var 1) in
      let run body =
        st.Term.metas.(meta).Term.solution <-
          Some
            (Eval.eval st (cells [ captured ])
               (Term.Lam (b, Term.Lam (b, body))));
        Eval.eval st env call
      in
      List.iteri
        (fun i value ->
          assert_eq ~expected:(Term.VSort (Term.VUniverse value))
            (run (Term.Sort (Term.Universe (Term.Var i))));
          assert_eq
            ~expected:(Term.VLevel (0, [ (value, 1) ]))
            (run (Term.App (Term.Def Term.level_suc, Term.Var i))))
        [
          Eval.force_operand st (List.nth env 1);
          Eval.force_operand st (List.nth env 2);
          captured;
        ];
      equal_int ~expected:0 (Term.depth st);
      raises ~expected:"unbound variable"
        ~matches:(function
          | Term.Internal "unbound variable" -> true | _ -> false)
        (fun () ->
          ignore (run (Term.App (Term.Def Term.level_suc, Term.Var 3)))));
  it "should keep constructor fields in reverse order and force numeral inputs"
    (fun () ->
      let st = Term.create () in
      let _, zero, suc, _ = naturals st in
      let tuple = add st "Tuple" set (datatype ()) in
      let tag =
        add st "tuple" set
          (Term.Constructor
             {
               Term.datatype = tuple;
               Term.ordinal = 0;
               Term.parameters = 0;
               Term.fields = 3;
               Term.index_fields = None;
             })
      in
      let env =
        [
          { Term.operand_raw = Term.VLit (Term.Nat 2) };
          { Term.operand_raw = Term.VRigid (7, []) };
          { Term.operand_raw = Term.VLit (Term.Nat 4) };
        ]
      in
      let call =
        Term.App
          ( Term.App (Term.App (Term.Con tag, Term.Var 2), Term.Var 1),
            Term.Var 0 )
      in
      assert_eq ~expected:(Term.VCon (tag, env)) (Eval.eval st env call);
      st.Term.nat_zero <- zero;
      st.nat_suc <- suc;
      assert_eq ~expected:(Term.VLit (Term.Nat 3))
        (Eval.eval st env (Term.App (Term.Con suc, Term.Var 0)));
      assert_eq
        ~expected:
          (Term.VCon
             ( suc,
               [ { Term.operand_raw = Eval.force_operand st (List.nth env 1) } ]
             ))
        (Eval.eval st env (Term.App (Term.Con suc, Term.Var 1))));
  it "should release the meta's depth slot before applying surplus arguments"
    (fun () ->
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let binder = Term.explicit "_" in
      let id = Term.fresh_meta st in
      let identity = Eval.eval st [] (Term.Lam (binder, Term.Var 0)) in
      let selected = Term.VRigid (4, []) in
      let env =
        [
          { Term.operand_raw = selected };
          { Term.operand_raw = Term.VLit (Term.Nat 8) };
          { Term.operand_raw = identity };
          { Term.operand_raw = Term.VLit (Term.Nat 99) };
        ]
      in
      let term =
        Term.App
          ( Term.App (Term.App (Term.Meta id, Term.Var 2), Term.Var 1),
            Term.Var 0 )
      in
      let solve body =
        st.Term.metas.(id).Term.solution <- Some (Eval.eval st [] body)
      in
      solve (Term.Lam (binder, Term.Lam (binder, Term.Var 1)));
      require (Eval.eval st env term == selected) "lost the surplus argument";
      equal_int ~expected:0 (Term.depth st);
      solve
        (Term.Lam (binder, Term.Lam (binder, Term.Lam (binder, Term.Var 3))));
      raises ~expected:"unbound capture"
        ~matches:(function
          | Term.Internal "unbound variable" -> true | _ -> false)
        (fun () -> ignore (Eval.eval st env term)));
  it "should keep the original syntax of a quoted variable run" (fun () ->
      let st = Term.create () in
      let id = add st "quote" set Term.Axiom in
      let env = cells (List.init 4 (fun i -> Term.VRigid (i, []))) in
      let operand = Term.Var 1 in
      let term =
        Term.App
          (Term.App (Term.App (Term.Def id, Term.Var 3), Term.Var 2), operand)
      in
      Eval.with_operand_capture st ~quotation:id ~return:None (fun () ->
          let result = Eval.eval st env term in
          match Eval.captured_operand st result with
          | Some closure ->
              require (closure.Term.env == env) "lost the quotation environment";
              assert_eq ~expected:operand closure.body
          | None -> fail "missing quoted operand"));
  it "should resume an interrupted variable run in the original argument order"
    (fun () ->
      let st = Term.create ~max_steps:0 () in
      let env = List.init 9 (fun i -> Term.VLit (Term.Nat i)) in
      let id = Term.fresh_meta st in
      let apply head args =
        List.fold_left (fun fn arg -> Term.App (fn, arg)) head args
      in
      let check args expected =
        assert_eq
          ~expected:
            (Term.VFlex
               ( id,
                 List.map
                   (fun n ->
                     Term.EApp { Term.operand_raw = Term.VLit (Term.Nat n) })
                   expected ))
          (Eval.eval st (cells env) (apply (Term.Meta id) args))
      in
      check
        [ Term.Var 8; Term.Var 2; Term.Var 2; Term.Var 1; Term.Var 0 ]
        [ 0; 1; 2; 2; 8 ];
      check
        [ Term.Var 0; Term.Lit (Term.Nat 12); Term.Var 4; Term.Var 3 ]
        [ 3; 4; 12; 0 ];
      let st = Term.create ~max_depth:0 ~max_steps:0 () in
      let id = Term.fresh_meta st in
      let b = Term.explicit "_" in
      st.Term.metas.(id).Term.solution <-
        Some (Eval.eval st [] (Term.Lam (b, Term.Lam (b, Term.Var 0))));
      raises ~expected:"unbound argument before binder depth"
        ~matches:(function
          | Term.Internal "unbound variable" -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st (cells env)
               (apply (Term.Meta id) [ Term.Var 9; Term.Var 8 ])));
      raises ~expected:"binder depth"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st (cells env)
               (apply (Term.Meta id) [ Term.Var 8; Term.Var 7 ]))))
