let describe, assert_eq = Test.(describe, assert_eq)

module Readback = Eval_jit.Glue_readback

let cell operand_raw = { Term.operand_raw }
let rigid i = Term.VRigid (i, [])
let lam env body = Term.VLam (Term.explicit "_", { env; body })

let fixture () =
  let st = Term.create ~eval_mode:Term.Native () in
  let id =
    Term.add_global st ~name:"identity" ~type_:(Term.Def Term.level_type)
      ~type_value:Term.set_zero
      (Term.Function
         {
           tree = Some (Term.Bind (Term.Body (Term.Var 0)));
           builtin = None;
           constant = None;
         })
  in
  st.scope.opening_at <- st.solved;
  let body = Term.App (Term.Def id, Term.Var 2) in
  let inputs = List.init 4 (fun _ -> cell (rigid 0)) in
  (st, Readback.create st, body, inputs)

let project ?(field = 0) ?(projection = 0) ?(point = 1) body inputs =
  let branch = lam (cell (rigid point) :: inputs) body in
  lam
    [ cell branch ]
    (Term.Proj (Term.App (Term.Var 1, Term.Def Term.erased), field, projection))

let observe st level value = #(Eval.quote st level value, st.Term.depth + 16)
let env i = [ cell (rigid 1); cell (rigid i) ]

let run ?(values = env 0) ?(point = false) ?(level = 2) ?(watch = observe) st t
    projected =
  Readback.apply t st ~level ~point ~env:values ~projected ~observe:watch

let ordinary st level values projected =
  let q = Eval.quote st level projected in
  Eval.apply st (Eval.eval st values q) (Term.VDef (Term.erased, []))

let hit st t projected =
  let #(_, reused) = run st t projected in
  reused

let () =
  describe "Projected Glue readback" @@ fun it ->
  it "should read the current endpoint environment after specializing"
    (fun () ->
      let st, t, body, inputs = fixture () in
      assert_eq ~expected:false (hit st t (project body inputs));
      let projected = project body inputs in
      let values = env 7 in
      let start = st.fuel in
      let expected = ordinary st 2 values projected in
      let cost = start - st.fuel in
      let start = st.fuel in
      let #(result, reused) = run ~values st t projected in
      assert_eq ~expected:true reused;
      assert_eq ~expected result;
      assert_eq ~expected:cost (start - st.fuel);
      assert_eq ~expected:0 st.depth);
  it "should give each field at each endpoint its own slot" (fun () ->
      let st, t, body, inputs = fixture () in
      List.iter
        (fun expected ->
          List.iter
            (fun point ->
              List.iter
                (fun field ->
                  let #(_, reused) =
                    run ~point st t (project ~field body inputs)
                  in
                  assert_eq ~expected reused)
                [ 0; 1 ])
            [ false; true ])
        [ false; true ]);
  it "should guard all four inputs, the code, level and projection" (fun () ->
      let st, t, body, inputs = fixture () in
      let miss v = assert_eq ~expected:false (hit st t v) in
      let initial = project body inputs in
      miss initial;
      List.iteri
        (fun i _ ->
          let changed =
            List.mapi (fun j x -> if i = j then cell (rigid 1) else x) inputs
          in
          miss (project body changed);
          miss initial)
        inputs;
      miss (project ~projection:1 body inputs);
      miss initial;
      miss (project ~point:0 body inputs);
      let #(_, reused) =
        run ~level:3
          ~values:(cell (rigid 2) :: env 0)
          st t
          (project ~point:2 body inputs)
      in
      assert_eq ~expected:false reused;
      miss initial;
      miss (project (Term.Var 3) inputs));
  it "should veto unsafe observations and changes of inspection state"
    (fun () ->
      let st, t, body, inputs = fixture () in
      let value = project body inputs in
      let watch st level v = #(Eval.quote st level v, -1) in
      let #(_, first) = run ~watch st t value in
      assert_eq ~expected:false first;
      assert_eq ~expected:false (hit st t value);
      assert_eq ~expected:true (hit st t value);
      List.iter
        (fun state -> assert_eq ~expected:false (hit state t value))
        [
          { st with demand_depth = 1 };
          { st with evaluation = Term.Uncached };
          { st with solved = st.solved + 1 };
          { st with meta_count = st.meta_count + 1 };
          { st with scope = { st.scope with reading_line = false } };
        ]);
  it "should release captured values before the owner is discarded" (fun () ->
      let st, t, body, inputs = fixture () in
      let weak = Weak.create 1 in
      let[@inline never] train () =
        let fresh = rigid (List.length inputs - 4) in
        Weak.set weak 0 (Some fresh);
        let v = project body (cell fresh :: List.tl inputs) in
        assert_eq ~expected:false (hit st t v);
        assert_eq ~expected:true (hit st t v)
      in
      train ();
      Gc.full_major ();
      assert_eq ~expected:false (Weak.check weak 0);
      assert_eq ~expected:false (hit st t (project body inputs)));
  it "should bound retained syntax including binder level annotations"
    (fun () ->
      let st, t, body, inputs = fixture () in
      let rec large n term =
        if n = 0 then term else large (n - 1) (Term.App (Term.Var 0, term))
      in
      let make domain =
        let binder =
          {
            (Term.explicit "a") with
            transport_levels = Term.Open_levels (domain, Term.Var 0);
          }
        in
        let code = Term.Lam (binder, Term.Var 0) in
        (* The argument is unused, but its annotation is retained in the key. *)
        project (Term.App (Term.Lam (Term.explicit "x", body), code)) inputs
      in
      let small = make (Term.Var 0) in
      assert_eq ~expected:false (hit st t small);
      assert_eq ~expected:true (hit st t small);
      let huge = make (large Readback.max_nodes body) in
      assert_eq ~expected:false (hit st t huge);
      assert_eq ~expected:false (hit st t huge));
  it "should discard an observation that raises" (fun () ->
      let st, t, body, inputs = fixture () in
      let v = project body inputs in
      let watch st level v =
        let q = Eval.quote st level v in
        if st.depth = 0 then raise Exit;
        #(q, st.depth + 16)
      in
      let raised =
        try
          let #(_, _) = run ~watch st t v in
          false
        with Exit -> true
      in
      assert_eq ~expected:true raised;
      assert_eq ~expected:false (hit st t v));
  it "should propagate the original step and depth exits" (fun () ->
      let st, t, body, inputs = fixture () in
      let v = project body inputs in
      ignore (hit st t v);
      let measure fuel free f =
        st.Term.fuel <- fuel;
        st.depth <- st.max_depth - free;
        let result =
          try Ok (f ()) with Term.Resource_exhausted r -> Error r
        in
        (result, st.fuel, st.depth)
      in
      for fuel = 0 to 4 do
        for free = 0 to 18 do
          let expected =
            measure fuel free (fun () -> ordinary st 2 (env 0) v)
          in
          let actual =
            measure fuel free (fun () ->
                let #(x, _) = run st t v in
                x)
          in
          assert_eq ~expected actual
        done
      done)
