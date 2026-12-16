let assert_eq, fail = Test.(assert_eq, fail)

module Family = Eval_jit.Projected_family

let setup, closure, rigid, train, fresh, relation =
  Projected_family_fixture_test.(setup, closure, rigid, train, fresh, relation)

let register it =
  it "should compare both original environments before binding either point"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and left = closure ~point:true id in
      let t = train st mode left in
      let calls = ref 0 in
      let run side right slot =
        let partner, selected =
          if side = Family.Left then (right, left) else (left, right)
        in
        let relation st ~deferred_left peer ~body ~env ~fresh ~receiver =
          incr calls;
          let #(_, cells, point) = peer and #(index, _) = receiver in
          assert_eq ~expected:(side = Family.Left) deferred_left;
          assert_eq ~expected:slot index;
          assert_eq ~expected:true (cells == partner.Term.env);
          assert_eq ~expected:true (env == selected.Term.env);
          assert_eq ~expected:true (point == This fresh);
          relation st ~deferred_left peer ~body ~env ~fresh ~receiver
        in
        Family.read_on side t st ~fresh ~left ~right ~relation
          ~compare:(fun _ _ -> fail "materialized a matching pair")
        [@nontail]
      in
      st.depth <- 255;
      st.fuel <- 4;
      List.iter
        (fun side ->
          assert_eq ~expected:Family.Fused (run side (closure ~capture:4 id) 2);
          assert_eq ~expected:Family.Fused
            (run side (closure ~offset:2 ~capture:4 id) 0))
        [ Family.Left; Family.Right ];
      assert_eq ~expected:4 !calls;
      assert_eq ~expected:0 st.fuel;
      assert_eq ~expected:255 st.depth;
      assert_eq ~expected:511 st.scope.depth_bound);
  it
    "should restore both inputs once when a receiver slot aliases an unrelated \
     capture" (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and short = closure id in
      let t = train st mode short in
      (* The receiver of the long closure occupies slot four. Slot four in
         the short closure is its trailing argument, with a different level. *)
      let long = closure ~offset:2 ~capture:2 id in
      let calls = ref 0 and conversions = ref 0 in
      let run side left right =
        let x = Eval.instantiate st left fresh
        and y = Eval.instantiate st right fresh in
        let relation st ~deferred_left peer ~body ~env ~fresh ~receiver =
          incr calls;
          relation st ~deferred_left peer ~body ~env ~fresh ~receiver
        in
        let compare a b =
          incr conversions;
          assert_eq ~expected:x a;
          assert_eq ~expected:y b;
          Unify.unify st mode 5 a b
        in
        match
          Family.read_on side t st ~fresh ~left ~right ~relation ~compare
        with
        | exception Term.Mismatch -> st.depth <- 0
        | _ -> fail "accepted the receiver as the other argument"
      in
      run Family.Left long short;
      run Family.Right short long;
      assert_eq ~expected:2 !calls;
      assert_eq ~expected:2 !conversions);
  it "should fall back before using a changed partner or a missing input"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and left = closure id in
      let t = train st mode left in
      let run right compare =
        Family.read_on Family.Left t st ~fresh ~left ~right
          ~relation:(fun
              _ ~deferred_left:_ _ ~body:_ ~env:_ ~fresh:_ ~receiver:_ ->
            fail "checked a relation without a matching partner")
          ~compare [@nontail]
      in
      List.iter
        (fun right ->
          let expected = Eval.instantiate st right fresh in
          assert_eq ~expected:Family.Resumed
            (run right (fun _ y -> assert_eq ~expected y)))
        [ closure ~field:1 id; closure ~parameter:6 id; closure ~receiver:7 id ];
      match
        run { left with Term.env = [] } (fun _ _ ->
            fail "retried a failed opening")
      with
      | exception Term.Internal "unbound variable" -> ()
      | _ -> fail "skipped an unbound input")
