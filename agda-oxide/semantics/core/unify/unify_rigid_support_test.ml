let assert_eq = Test.assert_eq

let set, set_value, variable, eval =
  Unify_fixture_test.(set, set_value, variable, eval)

let call id arguments unfolded =
  Term.VCall (id, Term.spine_of arguments, unfolded)

let register it =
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
