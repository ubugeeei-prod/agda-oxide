let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

module Calls = Eval_jit.Path_calls

let rigid i = Term.VRigid (i, [])
let cell operand_raw = { Term.operand_raw }

let setup ?(mode = Term.Native) () =
  let st = Term.create ~eval_mode:mode ~max_depth:512 () in
  let body = Term.Var 0 in
  let id =
    Term.add_global st ~name:"read" ~type_:(Term.Def Term.level_type)
      ~type_value:Term.set_zero
      (Term.Function
         {
           tree = Some (Term.Bind (Term.Body body));
           builtin = None;
           constant = None;
         })
  in
  (Calls.create (), st, id, body)

let run t st f =
  ignore
    (Calls.within t st (fun () ->
         f ();
         Term.set_zero))

let call ?(rise = 0) ?(cost = Calls.minimum_ticks) ?(valid = true) t st callee
    body env =
  let observe () =
    Term.charge st cost;
    let depth = st.Term.depth in
    for _ = 1 to rise do
      Term.enter st
    done;
    st.depth <- depth;
    #(Eval.read_cell st env 0, if valid then depth + rise else -1)
  in
  match Calls.dispatch t st ~callee ~body ~env ~observe with
  | #(Null, _) -> None
  | #(This v, peak) -> Some (v, peak)

let () =
  describe "EvalJIT path calls" @@ fun it ->
  it "should relearn values on every opening while keeping successful callees"
    (fun () ->
      let t, st, id, body = setup () in
      let x = rigid 7 in
      let env = [ cell x ] in
      let read () = call t st id body env in
      assert_eq ~expected:None (read ());
      for _ = 1 to 2 do
        run t st (fun () ->
            assert_eq ~expected:(Some (x, -1)) (read ());
            let before = st.fuel in
            assert_eq ~expected:(Some (x, 0)) (call t st id body [ cell x ]);
            assert_eq ~expected:Calls.minimum_ticks (before - st.fuel))
      done;
      assert_eq ~expected:None (read ()));
  it "should replay an evaluated pair of identity calls with the original tick"
    (fun () ->
      let t, st, id, _ = setup () in
      let app x = Term.App (Term.Def id, x) in
      let body = app (app (Term.Var 0)) in
      let callee =
        Term.add_global st ~name:"twice" ~type_:(Term.Def Term.level_type)
          ~type_value:Term.set_zero
          (Term.Function
             {
               tree = Some (Term.Bind (Term.Body body));
               builtin = None;
               constant = None;
             })
      in
      let x = rigid 6 in
      let env = [ cell x ] and count = ref 0 in
      let observe () =
        incr count;
        Term.tick st;
        let v = Eval.eval st env body in
        #(v, st.depth + 1)
      in
      let read () =
        match Calls.dispatch t st ~callee ~body ~env ~observe with
        | #(This v, peak) ->
            assert_eq ~expected:true (v == x);
            peak
        | _ -> fail "declined the repeated body"
      in
      run t st (fun () ->
          let before = st.fuel in
          assert_eq ~expected:(-1) (read ());
          assert_eq ~expected:3 (before - st.fuel);
          assert_eq ~expected:1 (read ());
          assert_eq ~expected:6 (before - st.fuel);
          assert_eq ~expected:1 !count));
  it "should reuse a neutral application even when only the body ticks"
    (fun () ->
      let t, st, id, variable = setup () in
      let body = Term.App (Term.Var 1, Term.Var 0) in
      let callee =
        Term.add_global st ~name:"apply" ~type_:(Term.Def Term.level_type)
          ~type_value:Term.set_zero
          (Term.Function
             {
               tree = Some (Term.Bind (Term.Bind (Term.Body body)));
               builtin = None;
               constant = None;
             })
      in
      let x = rigid 4 and fn = rigid 9 in
      let env = [ cell x; cell fn ] and evaluations = ref 0 in
      let observe () =
        incr evaluations;
        Term.tick st;
        #(Eval.eval st env body, st.depth)
      in
      let read () =
        match Calls.dispatch t st ~callee ~body ~env ~observe with
        | #(This value, peak) ->
            assert_eq ~expected:(Term.VRigid (9, [ Term.EApp (cell x) ])) value;
            peak
        | _ -> fail "declined a ready application"
      in
      run t st (fun () ->
          for _ = 1 to 2 do
            assert_eq
              ~expected:(Some (x, -1))
              (call ~cost:1 t st id variable [ cell x ])
          done;
          ignore (call ~cost:0 t st callee body env);
          let before = st.fuel in
          assert_eq ~expected:(-1) (read ());
          assert_eq ~expected:0 (read ());
          assert_eq ~expected:1 !evaluations;
          assert_eq ~expected:2 (before - st.fuel)));
  it "should leave a vetoed parent uncached while reusing a completed child"
    (fun () ->
      let t, st, child, body = setup () in
      let outer = Term.App (Term.Def child, Term.Var 0) in
      let callee =
        Term.add_global st ~name:"parent" ~type_:(Term.Def Term.level_type)
          ~type_value:Term.set_zero
          (Term.Function
             {
               tree = Some (Term.Bind (Term.Body outer));
               builtin = None;
               constant = None;
             })
      in
      let x = rigid 11 in
      let env = [ cell x ] and visits = ref 0 in
      let observe () =
        incr visits;
        Term.tick st;
        Term.enter st;
        let expected = if !visits = 1 then -1 else st.depth + 2 in
        assert_eq
          ~expected:(Some (x, expected))
          (call ~rise:2 t st child body env);
        st.depth <- st.depth - 1;
        #(x, -1)
      in
      run t st (fun () ->
          let before = st.fuel in
          for _ = 1 to 2 do
            match Calls.dispatch t st ~callee ~body:outer ~env ~observe with
            | #(This v, -1) -> assert_eq ~expected:true (v == x)
            | _ -> fail "lost the parent veto"
          done;
          assert_eq ~expected:2 !visits;
          assert_eq ~expected:0 st.depth;
          assert_eq ~expected:(2 * (1 + Calls.minimum_ticks)) (before - st.fuel)));
  it "should guard the exact body, demand context and every input" (fun () ->
      let t, st, id, body = setup () in
      let x = rigid 6 and y = rigid 7 in
      let env = [ cell x; cell y ] in
      run t st (fun () ->
          let check code inputs =
            assert_eq ~expected:(Some (x, -1)) (call t st id code inputs)
          in
          check body env;
          check body [ cell x; cell (rigid (Sys.opaque_identity 7)) ];
          check body [ cell x ];
          check (Term.Var (Sys.opaque_identity 0)) [ cell x ];
          check body env;
          st.demand_depth <- 1;
          check body env;
          st.solved <- st.solved + 1;
          assert_eq ~expected:None (call t st id body env)));
  it "should cap the environment and never trust a colliding callee" (fun () ->
      let t, st, id, body = setup () in
      for _ = 1 to Calls.capacity do
        ignore
          (Term.add_global st ~name:"other" ~type_:(Term.Def Term.level_type)
             ~type_value:Term.set_zero Term.Axiom)
      done;
      let x = rigid 8 in
      let env = List.init Calls.max_inputs (fun _ -> cell x) in
      run t st (fun () ->
          assert_eq ~expected:None (call t st id body (cell x :: env));
          let read i = call t st i body env in
          assert_eq ~expected:(Some (x, -1)) (read id);
          assert_eq ~expected:(Some (x, 0)) (read id);
          assert_eq ~expected:(Some (x, -1)) (read (id + Calls.capacity));
          assert_eq ~expected:(Some (x, -1)) (read id)));
  it "should resample an unprofitable body only after the window" (fun () ->
      let t, st, id, body = setup () in
      let x = rigid 9 in
      let read () = call t st id body [ cell x ] in
      run t st (fun () ->
          ignore (call ~valid:false t st id body [ cell x ]);
          ignore (call ~cost:(Calls.minimum_ticks - 1) t st id body [ cell x ]);
          assert_eq ~expected:(Some (x, -1)) (read ()));
      for _ = 2 to Calls.period do
        run t st (fun () -> assert_eq ~expected:None (read ()))
      done;
      run t st (fun () -> assert_eq ~expected:(Some (x, -1)) (read ())));
  it "should pass the translated peak to the caller and update the block bound"
    (fun () ->
      let t, st, id, body = setup () in
      let x = rigid 4 in
      let read () = call ~rise:2 t st id body [ cell x ] in
      run t st (fun () ->
          ignore (read ());
          st.depth <- 254;
          assert_eq ~expected:(Some (x, 256)) (read ());
          assert_eq ~expected:511 st.scope.depth_bound;
          st.depth <- st.max_depth - 2;
          st.fuel <- Calls.minimum_ticks;
          assert_eq ~expected:(Some (x, st.max_depth)) (read ());
          assert_eq ~expected:0 st.fuel));
  it
    "should leave depth and fuel failures to ordinary evaluation and release \
     entries" (fun () ->
      let t, st, id, body = setup () in
      let x = rigid 5 in
      let read () = call ~rise:2 t st id body [ cell x ] in
      let exhaust expected prepare =
        st.depth <- 0;
        st.fuel <- 100;
        match
          run t st (fun () ->
              assert_eq ~expected:(Some (x, -1)) (read ());
              prepare ();
              ignore (read ()))
        with
        | exception Term.Resource_exhausted actual -> assert_eq ~expected actual
        | _ -> fail "accepted an exhausted call"
      in
      exhaust Term.Depth (fun () -> st.depth <- st.max_depth - 1);
      exhaust Term.Steps (fun () -> st.fuel <- Calls.minimum_ticks - 1);
      assert_eq ~expected:0 st.fuel;
      assert_eq ~expected:None (read ()));
  it "should isolate ownership and exclude other evaluator modes" (fun () ->
      let t, st, id, body = setup () in
      let _, other, _, _ = setup () in
      let env = [ cell (rigid 4) ] in
      run t st (fun () ->
          assert_eq ~expected:None (call t other id body env);
          st.call_inference <- Term.Lossy;
          assert_eq ~expected:None (call t st id body env);
          st.call_inference <- Term.Unique;
          st.scope.reading_line <- true;
          assert_eq ~expected:None (call t st id body env));
      let t, st, id, body = setup ~mode:Term.Reference () in
      run t st (fun () -> assert_eq ~expected:None (call t st id body env)))
