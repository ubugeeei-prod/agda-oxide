let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, add, install, function_ =
  Eval_fixture_test.(cells, set, add, install, function_)

let naturals, numeral, normal, exhausts_steps =
  Eval_fixture_test.(naturals, numeral, normal, exhausts_steps)

let register it =
  it "should preserve the full call spine when a binder prefix gets stuck"
    (fun () ->
      let trial mode =
        let st = Term.create ~eval_mode:mode ~max_depth:1 ~max_steps:0 () in
        let id = add st "choose" set (function_ ()) in
        let meta = Term.fresh_meta st in
        let split =
          Term.Split_literal
            { slot = 1; cases = [::]; fallback = Term.Body (Term.Var 0) }
        in
        install st id (Term.Bind (Term.Bind (Term.Bind (Term.Bind split))));
        let call args =
          List.fold_left
            (fun head argument -> Term.App (head, argument))
            (Term.Def id) args
        in
        let a, b, c =
          (Term.Lit (Term.Nat 2), Term.Meta meta, Term.Lit (Term.Nat 5))
        in
        let prefix =
          [
            Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 5) };
            Term.EApp { Term.operand_raw = Term.VFlex (meta, []) };
            Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 2) };
          ]
        in
        assert_eq
          ~expected:(Term.VDef (id, prefix))
          (Eval.eval st [] (call [ a; b; c ]));
        assert_eq
          ~expected:
            (Term.VBlocked
               ( id,
                 Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 11) }
                 :: Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 7) }
                 :: prefix,
                 meta ))
          (Eval.eval st []
             (call [ a; b; c; Term.Lit (Term.Nat 7); Term.Lit (Term.Nat 11) ]));
        equal_int ~expected:0 (Term.depth st);
        equal_int ~expected:0 (Term.remaining_steps st)
      in
      List.iter trial
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should charge the case body and apply surplus inside the call depth"
    (fun () ->
      let binder = Term.explicit "_" in
      let trial mode max_depth steps =
        let st = Term.create ~eval_mode:mode ~max_depth ~max_steps:steps () in
        let id = add st "first" set (function_ ()) in
        install st id
          (Term.Bind
             (Term.Bind (Term.Bind (Term.Body (Term.Lam (binder, Term.Var 3))))));
        let term =
          List.fold_left
            (fun head n -> Term.App (head, Term.Lit (Term.Nat n)))
            (Term.Def id) [ 2; 3; 5; 7 ]
        in
        let result = Eval.eval st [] term in
        equal_int ~expected:0 (Term.depth st);
        equal_int ~expected:0 (Term.remaining_steps st);
        result
      in
      List.iter
        (fun mode ->
          assert_eq ~expected:(Term.VLit (Term.Nat 2)) (trial mode 2 1);
          exhausts_steps (fun () -> ignore (trial mode 1 0));
          raises ~expected:"surplus argument depth"
            ~matches:(function
              | Term.Resource_exhausted Term.Depth -> true | _ -> false)
            (fun () -> ignore (trial mode 1 1)))
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should evaluate the rightmost operand before entering a case tree"
    (fun () ->
      let st = Term.create ~max_depth:0 ~max_steps:0 () in
      let id = add st "first" set (function_ ()) in
      install st id (Term.Bind (Term.Bind (Term.Body (Term.Var 1))));
      let bad = Term.App (Term.Lit (Term.Nat 0), Term.Lit (Term.Nat 1)) in
      raises ~expected:"right operand failure"
        ~matches:(function
          | Term.Internal "applied a value that is not a function" -> true
          | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st []
               (Term.App (Term.App (Term.Def id, Term.Var 2), bad)))));
  it "should reduce only simultaneous predecessor tail calls" (fun () ->
      let run eval_mode =
        let st = Term.create ~eval_mode ~max_steps:1000 ~max_depth:20 () in
        let nat, zero, suc, _ = naturals st in
        Term.bind_naturals st ~zero ~suc;
        let fn = add st "distance" set (function_ ()) in
        let split slot terminal next =
          Term.Split
            {
              slot;
              data = nat;
              index_refinements = None;
              branches =
                [:
                  Some (0, Term.Body terminal);
                  Some (1, Term.Bound (Term.Var 0, next));
                :];
            }
        in
        let define first second left right =
          let body =
            Term.Body
              (Term.App (Term.App (Term.Def fn, Term.Var first), Term.Var second))
          in
          install st fn
            (Term.Bind (Term.Bind (split 1 left (split 0 right body))))
        in
        let call st m n =
          Eval.eval st []
            (Term.App
               ( Term.App (Term.Def fn, Term.Lit (Term.Nat m)),
                 Term.Lit (Term.Nat n) ))
        in
        define 0 2 (Term.Var 1) (Term.Var 2);
        List.iter
          (fun (m, n, d) ->
            assert_eq ~expected:(Term.VLit (Term.Nat d)) (call st m n))
          [
            (0, 3, 3);
            (5, 0, 5);
            (40000, 40000, 0);
            (40000, 40005, 5);
            (50000, 40000, 10000);
          ];
        equal_int ~expected:0 (Term.depth st);
        let limited = Term.fork st ~fuel:1 in
        raises ~expected:"terminal reduction budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (call limited 40000 40000));
        define 0 0 (Term.Var 1) (Term.Var 2);
        assert_eq ~expected:(Term.VLit (Term.Nat 0)) (call st 2 6);
        define 2 0 (Term.Var 1) (Term.Lit (Term.Nat 99));
        assert_eq ~expected:(Term.VLit (Term.Nat 5)) (call st 1 6);
        define 0 2
          (Term.Lam (Term.explicit "x", Term.Var 0))
          (Term.Lam (Term.explicit "x", Term.Var 3));
        let apply m n =
          Eval.apply_global st fn
            [
              Term.VLit (Term.Nat m);
              Term.VLit (Term.Nat n);
              Term.VLit (Term.Nat 7);
            ]
        in
        assert_eq ~expected:(Term.VLit (Term.Nat 7)) (apply 40000 40000);
        assert_eq ~expected:(Term.VLit (Term.Nat 3)) (apply 40000 40003)
      in
      List.iter run
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should ensure that case trees dispatch on constructors" (fun () ->
      let st = Term.create () in
      let _, zero, suc, plus = naturals st in
      require
        (normal st
           (Term.App
              (Term.App (Term.Def plus, numeral zero suc 2), numeral zero suc 3))
        = numeral zero suc 5)
        "two plus three is not five";
      (* A function applied to too few arguments waits for the rest. *)
      match Eval.eval st [] (Term.App (Term.Def plus, numeral zero suc 1)) with
      | Term.VDef (id, [ Term.EApp _ ]) -> equal_int ~expected:plus id
      | _ -> fail "a partial application did not wait");
  it "should track new bindings and constructor fields through nested splits"
    (fun () ->
      let st = Term.create ~max_steps:1024 () in
      let nat, zero, suc, _ = naturals st in
      Term.bind_naturals st ~zero ~suc;
      let nat_type = Term.Def nat in
      let nested =
        add st "nested"
          (Term.Pi (Term.explicit "n", nat_type, nat_type))
          (function_ ())
      in
      let split slot branches =
        Term.Split { slot; data = nat; branches; index_refinements = None }
      in
      let compare_predecessor =
        split 2
          [:
            Some (0, Term.Body (Term.Lit (Term.Nat 11)));
            Some (1, Term.Body (Term.Var 0));
          :]
      in
      install st nested
        (Term.Bind
           (Term.Bound
              ( Term.App (Term.Con suc, Term.Var 0),
                split 1 [: None; Some (1, compare_predecessor) :] )));
      let at n =
        normal st (Term.App (Term.Def nested, Term.Lit (Term.Nat n)))
      in
      assert_eq ~expected:(Term.Lit (Term.Nat 11)) (at 0);
      assert_eq ~expected:(Term.Lit (Term.Nat 0)) (at 1);
      assert_eq ~expected:(Term.Lit (Term.Nat 6)) (at 7));
  it "should ensure that a match on a variable is stuck for good" (fun () ->
      let st = Term.create () in
      let _, zero, suc, plus = naturals st in
      let variable = Term.VRigid (0, []) in
      (match
         Eval.eval st (cells [ variable ])
           (Term.App (Term.App (Term.Def plus, Term.Var 0), Term.Con zero))
       with
      | Term.VBlocked (id, _, blocker) ->
          equal_int ~expected:plus id;
          equal_int ~expected:Term.rigid blocker
      | _ -> fail "a match on a variable reduced");
      match
        Eval.eval st (cells [ variable ])
          (Term.App (Term.App (Term.Def plus, numeral zero suc 1), Term.Var 0))
      with
      | Term.VCon (constructor, [ { Term.operand_raw = Term.VRigid (0, []) } ])
        ->
          equal_int ~expected:suc constructor
      | _ -> fail "a match on a constructor did not reduce");
  it "should ensure that a match on a metavariable resumes" (fun () ->
      let st = Term.create () in
      let _, zero, suc, plus = naturals st in
      let meta = Term.fresh_meta st in
      let blocked =
        Eval.eval st []
          (Term.App (Term.App (Term.Def plus, Term.Meta meta), Term.Con zero))
      in
      (match blocked with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "a match on a metavariable was not blocked");
      require
        (Eval.force st blocked == blocked)
        "an unsolved blocker was retried";
      st.Term.metas.(meta).Term.solution <-
        Some (Eval.eval st [] (numeral zero suc 1));
      require
        (Eval.quote st 0 blocked = numeral zero suc 1)
        "the match did not resume after the solution");
  it "should ensure that an undefined function blocks until it is defined"
    (fun () ->
      let st = Term.create () in
      let nat, zero, _, _ = naturals st in
      let later =
        add st "later"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
          (function_ ())
      in
      let waiting =
        Eval.eval st [] (Term.App (Term.Def later, Term.Con zero))
      in
      (match waiting with
      | Term.VBlocked (_, _, blocker) ->
          equal_int ~expected:(Term.undefined later) blocker;
          require
            (Term.is_undefined blocker)
            "the blocker is not an undefined function";
          equal_int ~expected:later (Term.undefined_function blocker)
      | _ -> fail "an undefined function reduced");
      install st later (Term.Bind (Term.Body (Term.Var 0)));
      require
        (Eval.quote st 0 waiting = Term.Con zero)
        "the definition was not picked up");
  it "should charge for resuming both forms of blocked evaluation" (fun () ->
      let resume_definition steps =
        let st = Term.create ~max_steps:steps () in
        let later = add st "later" set (function_ ()) in
        let waiting = Eval.eval st [] (Term.Def later) in
        install st later (Term.Body set);
        Eval.force st waiting
      in
      let resume_match steps =
        let st = Term.create ~max_steps:steps () in
        let nat, _, _, _ = naturals st in
        let match_ =
          add st "match"
            (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
            (function_ ())
        in
        install st match_
          (Term.Bind
             (Term.Split_literal
                {
                  slot = 0;
                  cases = [: (Term.Nat 0, Term.Body (Term.Lit (Term.Nat 1))) :];
                  fallback = Term.Body (Term.Lit (Term.Nat 2));
                }));
        let input = Term.fresh_meta st in
        let waiting =
          Eval.eval st [] (Term.App (Term.Def match_, Term.Meta input))
        in
        st.Term.metas.(input).Term.solution <- Some (Term.VLit (Term.Nat 0));
        Eval.force st waiting
      in
      exhausts_steps (fun () -> ignore (resume_definition 1));
      exhausts_steps (fun () -> ignore (resume_match 2));
      assert_eq ~expected:(Term.VSort (Term.VUniverse Term.zero_level))
        (resume_definition 2);
      assert_eq ~expected:(Term.VLit (Term.Nat 1)) (resume_match 3));
  (* Repeating a match before its blocker is resolved returns the same value. *)
  it "should ensure that a match waits for the function it is stuck on"
    (fun () ->
      let st = Term.create ~max_steps:1000 () in
      let nat, zero, _, plus = naturals st in
      let later =
        add st "later"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
          (function_ ())
      in
      let stuck =
        Eval.eval st []
          (Term.App
             ( Term.App (Term.Def plus, Term.App (Term.Def later, Term.Con zero)),
               Term.Con zero ))
      in
      (match stuck with
      | Term.VBlocked (id, _, blocker) ->
          equal_int ~expected:plus id;
          (* The blocker names the undefined function, not the stuck one. *)
          equal_int ~expected:later (Term.undefined_function blocker)
      | _ -> fail "the outer match was not blocked");
      let before = Term.remaining_steps st in
      require (Eval.force st stuck == stuck) "a stuck match was rebuilt";
      equal_int ~expected:before (Term.remaining_steps st);
      (* Nested deeper, the wait is still for the same function. *)
      let nested =
        Eval.eval st []
          (Term.App
             ( Term.App
                 ( Term.Def plus,
                   Term.App
                     ( Term.App
                         ( Term.Def plus,
                           Term.App (Term.Def later, Term.Con zero) ),
                       Term.Con zero ) ),
               Term.Con zero ))
      in
      require
        (Eval.force st nested == nested)
        "a nested stuck match was rebuilt";
      install st later (Term.Bind (Term.Body (Term.Var 0)));
      require (Eval.quote st 0 stuck = Term.Con zero) "the match did not resume";
      require
        (Eval.quote st 0 nested = Term.Con zero)
        "the nested match did not resume";
      (* Resuming costs steps, so even a retry is bounded work. *)
      require (Term.remaining_steps st < before) "resuming was free")
