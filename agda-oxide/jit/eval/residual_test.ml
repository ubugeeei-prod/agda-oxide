let assert_eq = Test.assert_eq
let estimate, select = Eval_jit.Admission.(estimate, select)

module R = Eval_jit.Residual

let register it =
  it "should price residual windows exactly like the original offer" (fun () ->
      for width = 1 to 16 do
        for saving_per_hit = 1 to 5 do
          for extra_per_miss = 0 to 5 do
            for setup = 0 to 20 do
              let policy =
                R.price ~width ~saving_per_hit ~extra_per_miss ~setup
              in
              for hits = 0 to width do
                let expected =
                  Option.is_some
                    (estimate ~hits ~misses:(width - hits) ~windows:1
                       ~saving_per_hit ~extra_per_miss ~setup)
                in
                let actual =
                  match policy with
                  | None -> false
                  | Some p -> hits >= p.threshold
                in
                assert_eq ~expected actual
              done
            done
          done
        done
      done);
  it "should reject invalid or unrepresentable residual prices" (fun () ->
      let price width saving_per_hit extra_per_miss setup =
        R.price ~width ~saving_per_hit ~extra_per_miss ~setup
      in
      List.iter (assert_eq ~expected:None)
        [
          price 0 1 0 0;
          price (-1) 1 0 0;
          price 1 0 0 0;
          price 1 1 (-1) 0;
          price 1 1 0 (-1);
          price 1 1 0 1;
          price ((max_int / 2) + 1) 1 0 0;
          price 2 max_int 0 0;
          price 2 1 max_int 0;
        ];
      let width = max_int / 2 in
      let p = Option.get (price width 2 2 ((width * 2) - 1)) in
      assert_eq ~expected:width p.threshold;
      assert_eq ~expected:1
        (Option.get (price 1 max_int max_int (max_int - 1))).threshold);
  Residual_sample_test.register it;
  it "should charge each restart before admitting an observation" (fun () ->
      let p =
        Option.get
          (R.price ~width:8 ~saving_per_hit:5 ~extra_per_miss:1 ~setup:3)
      in
      let quote starts reached credited =
        R.forecast p ~starts ~reached ~credited
      in
      (* Equal success rates among the four eligible calls. The broader
         dispatch population and repeated setup can still reject the trial. *)
      let offer = Option.get (quote 2 17 4) in
      assert_eq ~expected:1 offer.net;
      assert_eq ~expected:None (quote 2 18 4);
      assert_eq ~expected:None (quote 3 17 4);
      assert_eq ~expected:None (quote 2 17 3);
      assert_eq ~expected:(Some [: 0 :])
        (select ~limit:1 ~fixed:0 [: Some offer; quote 2 18 4 :]));
  it "should decline malformed observations and overflowing restart fees"
    (fun () ->
      let p =
        Option.get
          (R.price ~width:1 ~saving_per_hit:max_int ~extra_per_miss:1
             ~setup:(max_int - 1))
      in
      let quote starts reached credited =
        R.forecast p ~starts ~reached ~credited
      in
      List.iter (assert_eq ~expected:None)
        [
          quote 0 1 1;
          quote 1 0 1;
          quote 2 1 1;
          quote 1 1 (-1);
          quote 1 1 0;
          quote 1 1 2;
          quote 2 2 1;
          quote 1 2 2;
        ];
      assert_eq ~expected:1 (Option.get (quote 1 1 1)).net);
  it "should require two profitable windows of remaining work" (fun () ->
      let p =
        Option.get
          (R.price ~width:4 ~saving_per_hit:2 ~extra_per_miss:1 ~setup:2)
      in
      assert_eq ~expected:3 p.threshold;
      let run a b expected =
        let t = R.create p in
        let sample hits =
          for i = 1 to p.width do
            let ticket = R.enter t in
            assert_eq ~expected:R.Observe (R.decision ticket);
            if i <= hits then R.credit t ticket
          done
        in
        sample a;
        if a >= p.threshold then sample b;
        for _ = 1 to 16 do
          let ticket = R.enter t in
          R.credit t ticket;
          assert_eq ~expected (R.decision ticket)
        done
      in
      run 2 4 R.Drop;
      run 4 2 R.Drop;
      run 3 3 R.Keep);
  it "should not credit a nested or duplicated return twice" (fun () ->
      let p =
        Option.get
          (R.price ~width:2 ~saving_per_hit:1 ~extra_per_miss:1 ~setup:0)
      in
      let t = R.create p in
      let outer = R.enter t in
      let inner = R.enter t in
      R.credit t outer;
      R.credit t inner;
      R.credit t inner;
      assert_eq ~expected:R.Drop (R.decision (R.enter t)));
  it "should leave a new active set and a new window uncredited" (fun () ->
      let p =
        Option.get
          (R.price ~width:1 ~saving_per_hit:1 ~extra_per_miss:0 ~setup:0)
      in
      let t = R.create p in
      let first = R.enter t in
      R.credit t first;
      assert_eq ~expected:R.Observe (R.decision (R.enter t));
      R.credit t first;
      assert_eq ~expected:R.Drop (R.decision (R.enter t));
      let next = R.create p in
      assert_eq ~expected:R.Observe (R.decision (R.enter next));
      assert_eq ~expected:R.Drop (R.decision (R.enter next)))
