let require, equal_int, fail, assert_eq =
  Test.(require, equal_int, fail, assert_eq)

let set, add, install, function_, naturals =
  Eval_fixture_test.(set, add, install, function_, naturals)

let booleans = Eval_fixture_test.booleans

let register it =
  it "should retain a checked second field until it is projected" (fun () ->
      let st = Term.create () in
      let _, pair, fields = Eval_fixture_test.glue_fixture st in
      let info =
        Term.datatype_info st (Term.constructor_info st pair).datatype
      in
      info.eta <- true;
      info.irrelevant <- [| false; false |];
      let proof = add st "proof" set (function_ ()) in
      install st proof (Term.Bind (Term.Bind (Term.Body (Term.Var 1))));
      st.retain_calls <- true;
      st.call_inference <- Term.Lossy;
      let env =
        Eval_fixture_test.cells
          [ Term.VLit (Term.Nat 2); Term.VLit (Term.Nat 3) ]
      in
      let call = Term.App (Term.App (Term.Def proof, Term.Var 1), Term.Var 0) in
      let evaluate field =
        Eval.eval st env
          (Term.App (Term.App (Term.Con pair, Term.Var 0), field))
      in
      let check pending =
        let value = evaluate call in
        (match value with
        | Term.VCon
            (_, { operand_raw = Term.VCall (_, _, Term.VPending _) } :: _) ->
            require pending "unexpected pending field"
        | Term.VCon _ -> require (not pending) "missing pending field"
        | _ -> fail "missing pair");
        assert_eq ~expected:(Term.VLit (Term.Nat 2))
          (Eval.force st (Eval.project st value 0 fields.fst));
        assert_eq ~expected:(Term.VLit (Term.Nat 3))
          (Eval.force st (Eval.project st value 1 fields.snd))
      in
      check false;
      st.scope.completed_globals <- Term.global_count st;
      check true;
      info.eta <- false;
      check false;
      info.eta <- true;
      st.scope.reading_line <- true;
      check false);
  it "should defer only checked complete calls at an ordinary first field"
    (fun () ->
      let st = Term.create () in
      st.retain_calls <- true;
      let first = add st "first" set (function_ ()) in
      let proof = add st "proof" set (function_ ()) in
      let install_field i =
        let tree =
          Term.Bound
            (Term.Var 1, Term.Bound (Term.Var 1, Term.Body (Term.Var i)))
        in
        let split =
          Term.Split
            {
              slot = 2;
              data = 0;
              index_refinements = None;
              branches = [: Some (2, tree) :];
            }
        in
        install st first (Term.Bind (Term.Bind (Term.Bind split)))
      in
      install_field 1;
      install st proof (Term.Bind (Term.Body (Term.Var 0)));
      List.iter
        (fun id ->
          (Term.global st id).projection_status <- Term.Projection_candidate)
        [ first; proof ];
      st.scope.completed_globals <- Term.global_count st;
      let input = Term.Lit (Term.Nat 7) in
      let term = Term.App (Term.Def proof, input) in
      let check arg = Eval.checked_proof Eval.engine st [] first arg in
      let eager arg =
        match check arg with
        | Null -> ()
        | This _ -> fail "unexpected deferred argument"
      in
      let ordinary () = eager term in
      (match check term with
      | This (Term.VCall (_, _, Term.VPending _) as call) ->
          assert_eq ~expected:(Term.VLit (Term.Nat 7)) (Eval.force st call)
      | _ -> fail "missing checked application");
      eager (Term.Def proof);
      eager (Term.App (term, input));
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None ordinary;
      st.scope.reading_line <- true;
      ordinary ();
      st.scope.reading_line <- false;
      (Term.global st proof).sealed <- true;
      ordinary ();
      (Term.global st proof).sealed <- false;
      st.call_inference <- Term.Lossy;
      ordinary ();
      st.call_inference <- Term.Unique;
      install_field 0;
      ordinary ());
  (* [select b x y] splits on [b] and returns [x] or [y]. [twice (suc n)]
     calls [select true (twice n) (twice n)], so evaluating every operand
     doubles its work at each level. *)
  let selection st mode =
    let nat, zero, suc, plus = naturals st in
    Term.bind_naturals st ~zero ~suc;
    let bool, true_, false_ = booleans st in
    let select = add st "select" set (function_ ()) in
    let twice = add st "twice" set (function_ ()) in
    let define id tree =
      install st id tree;
      (Term.global st id).Term.call_plan <-
        (if mode then Term.compile_call tree else Term.Ordinary_call)
    in
    define select
      (Term.Bind
         (Term.Bind
            (Term.Bind
               (Term.Split
                  {
                    slot = 0;
                    data = bool;
                    index_refinements = None;
                    branches =
                      [:
                        Some (0, Term.Body (Term.Var 1));
                        Some (0, Term.Body (Term.Var 0));
                      :];
                  }))));
    let recursive = Term.App (Term.Def twice, Term.Var 0) in
    define twice
      (Term.Bind
         (Term.Split
            {
              slot = 0;
              data = nat;
              index_refinements = None;
              branches =
                [:
                  Some (0, Term.Body (Term.Con zero));
                  Some
                    ( 1,
                      Term.Body
                        (Term.App
                           ( Term.App
                               ( Term.App (Term.Def select, Term.Con true_),
                                 recursive ),
                             recursive )) );
                :];
            }));
    (plus, true_, false_, select, twice)
  in

  it "should skip the operand of a local function only when it is unread"
    (fun () ->
      let st = Term.create () in
      let same = add st "same" set (function_ ()) in
      install st same (Term.Bind (Term.Body (Term.Var 0)));
      let steps = 200 in
      let rec work n =
        if n = 0 then Term.Var 0 else Term.App (Term.Def same, work (n - 1))
      in
      let run body =
        let fn =
          Term.Lam (Term.explicit "n", Term.Lam (Term.explicit "r", body))
        in
        let env =
          Eval_fixture_test.cells [ Term.VLit (Term.Nat 7); Eval.eval st [] fn ]
        in
        let before = st.fuel in
        let value =
          Eval.eval st env
            (Term.App (Term.App (Term.Var 1, Term.Var 0), work steps))
        in
        assert_eq ~expected:(Term.VLit (Term.Nat 7)) (Eval.force st value);
        before - st.fuel
      in
      require (run (Term.Var 1) < steps) "computed an unread operand";
      require (run (Term.Var 0) >= steps) "skipped an operand that is read");
  it
    "should delay an indirectly discarded recursive result and force a used one"
    (fun () ->
      let check mode =
        let st = Term.create ~eval_mode:mode () in
        let nat, zero, suc, _ = naturals st in
        Term.bind_naturals st ~zero ~suc;
        let recursor = add st "rec" set (function_ ()) in
        let call u a step base n =
          List.fold_left
            (fun f x -> Term.App (f, x))
            (Term.Def recursor) [ u; a; step; base; n ]
        in
        let recursive =
          call (Term.Var 6) (Term.Var 5) (Term.Var 4) (Term.Var 3) (Term.Var 0)
        in
        let body = Term.App (Term.App (Term.Var 4, Term.Var 0), recursive) in
        let next = Term.Bound (Term.Var 0, Term.Body body) in
        let split =
          Term.Split
            {
              slot = 4;
              data = nat;
              index_refinements = None;
              branches = [: Some (0, Term.Body (Term.Var 1)); Some (1, next) :];
            }
        in
        let tree =
          Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Bind split))))
        in
        install st recursor tree;
        let global = Term.global st recursor in
        global.call_plan <- Term.compile_call tree;
        st.retain_calls <- true;
        st.scope.completed_globals <- Term.global_count st;
        let lit n = Term.Lit (Term.Nat n) in
        let run step n expected =
          let step =
            Term.Lam (Term.explicit "n", Term.Lam (Term.explicit "r", step))
          in
          let input = call (lit 0) (Term.Def nat) step (lit 7) (lit n) in
          let before = st.fuel in
          let result = Eval.force st (Eval.eval st [] input) in
          assert_eq ~expected:(Term.VLit (Term.Nat expected)) result;
          equal_int ~expected:0 st.demand_depth;
          equal_int ~expected:0 st.depth;
          before - st.fuel
        in
        let discard =
          Term.App (Term.Lam (Term.explicit "_", Term.Var 2), Term.Var 0)
        in
        require (run discard 200 199 < 200) "computed the entire recursion";
        ignore (run discard 0 7);
        ignore (run (Term.Var 0) 8 7);
        ignore (run (Term.App (Term.Con suc, Term.Var 0)) 8 15);
        st.scope.completed_globals <- recursor;
        require (run discard 200 199 >= 200) "deferred an unchecked call"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should plan deferred operands only for a discarding clause" (fun () ->
      let st = Term.create () in
      let plus, _, _, select, _ = selection st true in
      (match (Term.global st select).Term.call_plan with
      | Term.Demand_call plan -> equal_int ~expected:0b110 plan.Term.discards
      | _ -> fail "missing demand plan for select");
      match (Term.global st plus).Term.definition with
      | Term.Function { Term.tree = Some tree; _ } ->
          assert_eq ~expected:Term.Ordinary_call (Term.compile_call tree)
      | _ -> fail "missing addition tree");
  it "should evaluate a discarded operand never and a selected one once"
    (fun () ->
      List.iter
        (fun mode ->
          let st = Term.create ~eval_mode:mode ~max_steps:1_000 () in
          let _, _, _, _, twice = selection st true in
          assert_eq ~expected:(Term.VLit (Term.Nat 0))
            (Eval.eval st []
               (Term.App (Term.Def twice, Term.Lit (Term.Nat 60))));
          require (Term.remaining_steps st > 0) "spent the budget";
          equal_int ~expected:0 (Term.depth st))
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should give the values of eager evaluation, including stuck calls"
    (fun () ->
      (* [outer b] runs [select b (1 + 2) (3 + 4)] from a function leaf,
         where deferral applies. *)
      let outcome mode operands =
        let st = Term.create () in
        let plus, true_, false_, select, _ = selection st mode in
        let sum a b =
          Term.App
            ( Term.App (Term.Def plus, Term.Lit (Term.Nat a)),
              Term.Lit (Term.Nat b) )
        in
        let outer = add st "outer" set (function_ ()) in
        install st outer
          (Term.Bind
             (Term.Body
                (Term.App
                   ( Term.App (Term.App (Term.Def select, Term.Var 0), sum 1 2),
                     sum 3 4 ))));
        let scrutinee =
          match operands with
          | 0 -> Term.Con true_
          | 1 -> Term.Con false_
          | 2 -> Term.Var 0
          | _ -> Term.Meta (Term.fresh_meta st)
        in
        let env = [ { Term.operand_raw = Term.VRigid (0, []) } ] in
        let before = Term.remaining_steps st in
        let value = Eval.eval st env (Term.App (Term.Def outer, scrutinee)) in
        ( (value, Eval.quote st 1 value, Term.depth st),
          before - Term.remaining_steps st )
      in
      List.iter
        (fun operands ->
          let eager, eager_steps = outcome false operands in
          let deferred, deferred_steps = outcome true operands in
          assert_eq ~expected:eager deferred;
          if operands < 2 then
            require (deferred_steps < eager_steps) "evaluated a discarded sum"
          else equal_int ~expected:eager_steps deferred_steps)
        [ 0; 1; 2; 3 ]);
  it "should agree with the installed projection tree at each call boundary"
    (fun () ->
      let run compiled args fuel depth_limit update =
        let st =
          Term.create ~eval_mode:Term.Native ~max_steps:fuel
            ~max_depth:depth_limit ()
        in
        let id = add st "project" set (function_ ()) in
        let tree =
          Term.Bind
            (Term.Bind (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, id)))))
        in
        install st id tree;
        if compiled then
          (Term.global st id).Term.call_plan <- Term.compile_call tree;
        update st id;
        let identity =
          Eval.eval st [] (Term.Lam (Term.explicit "x", Term.Var 0))
        in
        let env =
          [
            { Term.operand_raw = Term.VLit (Term.Nat 12) };
            {
              Term.operand_raw =
                Term.VCon (0, [ { Term.operand_raw = identity } ]);
            };
            { Term.operand_raw = Term.VRigid (7, []) };
            { Term.operand_raw = Term.VLit (Term.Nat 4) };
          ]
        in
        let call =
          List.fold_left
            (fun fn index -> Term.App (fn, Term.Var index))
            (Term.Def id) args
        in
        let result =
          try Ok (Eval.eval st env call)
          with (Term.Internal _ | Term.Resource_exhausted _) as exn ->
            Error exn
        in
        (result, Term.remaining_steps st, Term.depth st)
      in
      let unchanged _ _ = () in
      let replace st id =
        install st id
          (Term.Bind (Term.Bind (Term.Bind (Term.Body (Term.Var 1)))))
      in
      let withhold st id =
        match (Term.global st id).Term.definition with
        | Term.Function fn -> fn.Term.tree <- None
        | _ -> fail "expected a projection function"
      in
      let rewrite st id =
        let rule =
          Term.add_rewrite_rule st
            {
              Term.proof = Term.erased;
              Term.head = id;
              Term.uninvertible = true;
              Term.patterns =
                [ Term.Rewrite_variable 0; Term.Rewrite_variable 1 ];
              Term.arity = 2;
              Term.variables = 2;
              Term.rhs = Term.Lit (Term.Nat 17);
            }
        in
        Term.activate_rewrite_rules st [ rule ]
      in
      let compare args fuel limit update =
        let expected = run false args fuel limit update in
        let actual = run true args fuel limit update in
        assert_eq ~expected actual;
        let value, _, _ = actual in
        value
      in
      (match compare [ 3 ] 0 1 unchanged with
      | Ok
          (Term.VDef
            (_, [ Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 4) } ])) ->
          ()
      | _ -> fail "lost the single argument of a partial projection");
      ignore (compare [ 3; 2 ] 0 1 unchanged);
      assert_eq ~expected:(Ok (Term.VLit (Term.Nat 17)))
        (compare [ 3; 2 ] 16 3 rewrite);
      (match compare [ 3; 2; 1 ] 0 1 withhold with
      | Ok (Term.VBlocked (id, _, blocker)) when blocker = Term.undefined id ->
          ()
      | _ -> fail "reduced a withheld projection");
      ignore (compare [ 3; 2; 1 ] 1 1 unchanged);
      assert_eq ~expected:(Ok (Term.VLit (Term.Nat 12)))
        (compare [ 3; 2; 1; 0 ] 1 2 unchanged);
      assert_eq ~expected:(Error (Term.Resource_exhausted Term.Depth))
        (compare [ 3; 2; 1; 0 ] 1 1 unchanged);
      assert_eq ~expected:(Error (Term.Resource_exhausted Term.Steps))
        (compare [ 3; 2; 0 ] 0 1 unchanged);
      assert_eq ~expected:(Error (Term.Internal "unbound variable"))
        (compare [ 4; 2; 1 ] 0 0 unchanged);
      assert_eq
        ~expected:(Ok (Term.VRigid (7, [])))
        (compare [ 3; 2; 1 ] 1 1 replace));
  it "should resume a projection at the caller's first extra argument"
    (fun () ->
      let run mode compiled fuel limit change =
        let st =
          Term.create ~eval_mode:mode ~max_depth:limit ~max_steps:fuel ()
        in
        let field = add st "field" set (function_ ()) in
        let tree =
          Term.Bind
            (Term.Bind
               (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, field)))))
        in
        install st field tree;
        let global = Term.global st field in
        if compiled then global.Term.call_plan <- Term.compile_call tree;
        let delay = add st "delay" set (function_ ()) in
        install st delay (Term.Bind (Term.Body (Term.Var 0)));
        let identity =
          Eval.eval st [] (Term.Lam (Term.explicit "x", Term.Var 0))
        in
        let record = Term.VCon (0, [ { Term.operand_raw = identity } ]) in
        let operand = Term.App (Term.Def delay, Term.Lit (Term.Nat 8)) in
        let body left = Term.App (Term.App (Term.Def field, left), operand) in
        let call left args = Eval.case_body st (body left) [] args in
        let invoke () =
          let left = Term.Lit (Term.Nat 1) in
          match change with
          | `Resume -> call left [ record; Term.VLit (Term.Nat 47) ]
          | `Unbound -> call (Term.Var 0) [ record ]
          | `Neutral -> call left [ Term.VFlex (Term.fresh_meta st, []) ]
          | `Captured ->
              Eval.with_operand_capture st ~quotation:field ~return:None
                (fun () -> call left [ record ])
          | `Replace ->
              install st field
                (Term.Bind (Term.Bind (Term.Bind (Term.Body (Term.Var 1)))));
              call left [ record ]
          | `Withhold ->
              global.sealed <- true;
              (match global.definition with
              | Term.Function fn -> fn.Term.tree <- None
              | _ -> assert false);
              call left [ record ]
          | `Rewrite ->
              let rule =
                Term.add_rewrite_rule st
                  {
                    Term.proof = Term.erased;
                    Term.head = field;
                    Term.uninvertible = true;
                    Term.patterns =
                      [ Term.Rewrite_variable 0; Term.Rewrite_variable 1 ];
                    Term.arity = 2;
                    Term.variables = 2;
                    Term.rhs =
                      Term.Lam (Term.explicit "r", Term.Lit (Term.Nat 9));
                  }
              in
              Term.activate_rewrite_rules st [ rule ];
              call left [ record ]
        in
        let result =
          try Ok (invoke ())
          with (Term.Internal _ | Term.Resource_exhausted _) as exn ->
            Error exn
        in
        (result, Term.remaining_steps st, Term.depth st)
      in
      let check mode =
        let compare fuel limit change =
          let expected = run mode false fuel limit change in
          let actual = run mode true fuel limit change in
          assert_eq ~expected actual;
          actual
        in
        assert_eq
          ~expected:(Ok (Term.VLit (Term.Nat 47)), 0, 0)
          (compare 3 1 `Resume);
        assert_eq
          ~expected:(Error (Term.Internal "unbound variable"), 0, 0)
          (compare 2 1 `Unbound);
        assert_eq
          ~expected:(Ok (Term.VLit (Term.Nat 8)), 0, 0)
          (compare 3 1 `Replace);
        let rewritten, _, _ = compare 20 4 `Rewrite in
        assert_eq ~expected:(Ok (Term.VLit (Term.Nat 9))) rewritten;
        List.iter
          (fun change -> ignore (compare 6 3 change))
          [ `Captured; `Withhold; `Neutral ];
        ignore (compare 2 1 `Resume);
        ignore (compare 3 0 `Resume)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ])
