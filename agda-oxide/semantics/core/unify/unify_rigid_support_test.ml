let assert_eq = Test.assert_eq

let set, set_value, variable, eval =
  Unify_fixture_test.(set, set_value, variable, eval)

let call id arguments unfolded =
  Term.VCall (id, Term.spine_of arguments, unfolded)

let register it =
  it "should limit inspection of a deferred record before any solve" (fun () ->
      let check eval_mode =
        let compare ?(width = 5) max_steps depth last =
          let st = Term.create ~eval_mode ~max_steps () in
          st.call_inference <- Term.Unique;
          st.retain_calls <- true;
          let pair, both = Unify_fixture_test.pair_of st set in
          let rec bind n ty tree =
            if n = 0 then Unify_fixture_test.function_of st "duplicate" ty tree
            else
              bind (n - 1)
                (Term.Pi (Term.explicit "x", set, ty))
                (Term.Bind tree)
          in
          let callee = bind width pair (Term.Body (both (Term.Var 0))) in
          st.scope.completed_globals <- Term.global_count st;
          let make i =
            let shared = List.init (width - 2) (fun _ -> variable 0) in
            let arguments =
              Term.spine_of
                ((Unify_fixture_test.rigid_tree 15 :: shared) @ [ variable i ])
            in
            let reduct = Atomic.make None in
            let image = Term.VPending { callee; arguments; reduct } in
            (Term.spine_of [ Term.VCall (callee, arguments, image) ], reduct)
          in
          let left, l = make 0 and right, r = make last in
          for _ = 1 to depth do
            Term.enter st
          done;
          let same =
            Eval.with_record_lines st (fun () ->
                Unify.check_spine st Unify.Solve 3 left right)
          in
          assert_eq ~expected:depth st.depth;
          assert_eq ~expected:0 st.argument_depth;
          assert_eq ~expected:[] st.postponed;
          (same, Option.is_some (Atomic.get l), Option.is_some (Atomic.get r))
        in
        assert_eq ~expected:(true, false, false) (compare 4_194_304 7 0);
        assert_eq ~expected:(false, true, true) (compare 4_194_304 7 2);
        assert_eq ~expected:(true, true, true) (compare 4_194_304 8 0);
        assert_eq ~expected:(false, true, true) (compare 4_194_304 8 2);
        assert_eq ~expected:(true, false, false)
          (compare ~width:2 4_194_304 3 0);
        assert_eq ~expected:(false, true, true) (compare ~width:2 4_194_304 3 2);
        assert_eq ~expected:(false, true, true) (compare 65_536 0 2);
        assert_eq ~expected:(true, true, true) (compare 65_536 0 0)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should share repeated rigid applications after a local solve" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:16384 () in
        st.call_inference <- Term.Unique;
        let m = Term.fresh_meta st in
        let application i =
          Term.VRigid
            (2, Term.spine_of [ Unify_fixture_test.rigid_tree 15; variable i ])
        in
        Eval.with_record_lines st (fun () ->
            Unify.Transport.with_call_checks st (fun () ->
                Unify.set_solution st m set_value;
                Unify.unify st Unify.Solve 3 (application 0) (application 0);
                Unify_fixture_test.mismatch (fun () ->
                    Unify.unify st Unify.Solve 3 (application 0) (application 1))));
        assert_eq ~expected:[] st.postponed;
        assert_eq ~expected:0 st.argument_depth
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should bound sparse copies of a call behind a solved input" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.retain_calls <- true;
        st.call_inference <- Term.Unique;
        let binder = Term.explicit "x" in
        let arrow body = Term.Pi (binder, set, body) in
        let type_ = arrow (arrow set) in
        let pair =
          Term.add_global st ~name:"Pair" ~type_ ~type_value:(eval st [] type_)
            Term.Axiom
        in
        let duplicate =
          Term.Lam
            (binder, Term.App (Term.App (Term.Def pair, Term.Var 0), Term.Var 0))
        in
        let rec tree n =
          if n = 0 then Term.Var 0 else Term.App (duplicate, tree (n - 1))
        in
        let rec bind n ty body =
          if n = 0 then Unify_fixture_test.function_of st "expand" ty body
          else bind (n - 1) (arrow ty) (Term.Bind body)
        in
        let expand = bind 5 set (Term.Body (tree 13)) in
        st.scope.completed_globals <- Term.global_count st;
        let apply x =
          List.fold_left
            (fun f a -> Term.App (f, a))
            (Term.Def expand) [ x; x; x; x; x ]
        in
        let input = Term.fresh_meta st in
        ignore (Unify.install st input 1 (apply (Term.Var 0)));
        let target = Term.fresh_meta st in
        let copy argument =
          let solved = Term.VFlex (input, Term.spine_of [ argument ]) in
          Rename.rename st target 1 2 [ (1, 0) ] solved
        in
        assert_eq ~expected:(apply (Term.Var 0)) (copy (variable 1));
        assert_eq ~expected:0 st.depth;
        match copy (variable 0) with
        | exception Exit -> ()
        | _ -> Test.fail "escaped from the sparse pattern"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should keep a neutral argument when pruning cannot finish its search"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let arrow body = Term.Pi (Term.explicit "x", set, body) in
        let type_ = arrow (arrow set) in
        let family =
          Term.add_global st ~name:"F" ~type_ ~type_value:(eval st [] type_)
            Term.Axiom
        in
        let branch l r = Term.VDef (family, Term.spine_of [ l; r ]) in
        let rec tree n leaf =
          if n = 0 then leaf else tree (n - 1) (branch leaf leaf)
        in
        let shared = tree 16 (variable 0) in
        let late = branch (variable 1) shared in
        (* Reaching this occurrence takes more than 8,192 steps. *)
        let distant = branch (variable 1) (tree 13 (variable 0)) in
        let prune argument =
          let meta = Term.fresh_meta st in
          let start = st.fuel in
          Unify.Metavariables.prune st 2 meta
            (Term.spine_of [ argument ])
            (variable 0);
          assert_eq ~expected:0 st.depth;
          let limit = Unify.RigidSupport.pruning_steps in
          assert_eq ~expected:true (start - st.fuel < limit + 2000);
          Term.meta_solved st meta
        in
        assert_eq ~expected:false (prune late);
        assert_eq ~expected:true (prune distant);
        assert_eq ~expected:false (prune shared);
        assert_eq ~expected:true (prune (branch shared (variable 1)));
        assert_eq ~expected:true (Unify.rigid_outside st 2 [ 0 ] late);
        st.fuel <- 500;
        match prune shared with
        | exception Term.Resource_exhausted Term.Steps -> ()
        | _ -> Test.fail "swallowed global exhaustion"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should retain both mapped inputs of a blocked operation during pruning"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let arrow body = Term.Pi (Term.explicit "_", set, body) in
        let nat, _, _ = Unify_fixture_test.naturals st in
        let select index = Term.Bind (Term.Bind (Term.Body (Term.Var index))) in
        let operation =
          Unify_fixture_test.function_of st "op"
            (Term.Pi (Term.explicit "n", Term.Def nat, arrow (arrow set)))
            (Unify_fixture_test.on_nat nat (select 1) (select 0))
        in
        let constant name =
          Unify_fixture_test.function_of st name (arrow set)
            (Term.Bind (Term.Body set))
        in
        let f = constant "f" in
        let g = constant "g" in
        let mapped id i = call id [ variable i ] set_value in
        let support x y =
          let spine = Term.spine_of [ mapped f 0; mapped x 1 ] in
          let args = Term.spine_of [ variable 2; mapped g 0; mapped y 1 ] in
          let value = Term.VBlocked (operation, args, Term.rigid) in
          Unify.RigidSupport.pruning_variables st 3 spine value
          |> List.sort Int.compare
        in
        st.scope.completed_globals <- g;
        assert_eq ~expected:[ 2 ] (support f g);
        st.scope.completed_globals <- Term.global_count st;
        assert_eq ~expected:[ 0; 1; 2 ] (support f g);
        assert_eq ~expected:[ 2 ] (support g g);
        assert_eq ~expected:[ 2 ] (support f f);
        st.call_inference <- Term.Unique;
        assert_eq ~expected:[ 2 ] (support f g);
        assert_eq ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should answer from the arguments of a call" (fun () ->
      let st = Term.create () in
      let within value = Unify.RigidSupport.within st 2 [ 0 ] value in
      let retained x = call 0 [ variable x ] set_value in
      assert_eq ~expected:true (within (retained 0));
      assert_eq ~expected:false (within (retained 1));
      (* A variable bound inside the value is not free in it. *)
      assert_eq ~expected:true (within (retained 2)));
  it "should agree with the walk that unfolds calls when it answers true"
    (fun () ->
      let st = Term.create () in
      let arrow = Term.Pi (Term.explicit "x", set, set) in
      let family =
        Term.add_global st ~name:"F" ~type_:arrow ~type_value:(eval st [] arrow)
          Term.Axiom
      in
      let applied x = Term.VDef (family, Term.spine_of [ variable x ]) in
      List.iter
        (fun x ->
          let value = call family [ variable x ] (applied x) in
          let within = Unify.RigidSupport.within st 2 [ 0 ] value in
          let outside = Unify.rigid_outside st 2 [ 0 ] value in
          assert_eq ~expected:(not within) outside)
        [ 0; 1 ]);
  it "should give up on a value with too many nodes" (fun () ->
      let st = Term.create () in
      let rec nested n =
        if n = 0 then variable 0 else call 0 [ nested (n - 1) ] set_value
      in
      let within value = Unify.RigidSupport.within st 1 [ 0 ] value in
      assert_eq ~expected:true (within (nested 32));
      assert_eq ~expected:false (within (nested 256)))
