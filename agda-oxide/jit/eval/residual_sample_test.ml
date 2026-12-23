let assert_eq = Test.assert_eq

module Admission = Eval_jit.Admission
module R = Eval_jit.Residual
module S = Eval_jit.Residual_sample
module Shared = S.Shared

let register it =
  it "should rotate through every position once per lane across restarts"
    (fun () ->
      List.iter
        (fun stride -> assert_eq ~expected:None (S.create ~stride ~seed:0))
        [ min_int; -1; 0; 3; S.max_stride + 1; S.max_stride * 2; max_int ];
      for bits = 0 to 10 do
        let stride = 1 lsl bits in
        let sample = Option.get (S.create ~stride ~seed:min_int) in
        let seen = Array.make (2 * stride) 0 in
        for block = 0 to (2 * stride) - 1 do
          let probes = ref 0 in
          for offset = 0 to stride - 1 do
            let ticket = S.enter sample ~first:(offset = 0) in
            if S.due ticket then (
              incr probes;
              let i = (block land 1 * stride) + offset in
              seen.(i) <- seen.(i) + 1)
          done;
          assert_eq ~expected:1 !probes
        done;
        Array.iter (assert_eq ~expected:1) seen
      done);
  it "should match full prices even on odd prefixes and exclude late returns"
    (fun () ->
      let policy =
        Option.get
          (R.price ~width:16 ~saving_per_hit:5 ~extra_per_miss:1 ~setup:2)
      in
      for bits = 0 to 255 do
        let t = Option.get (S.create ~stride:1 ~seed:max_int) in
        let hit = ref 0 and starts = ref 0 in
        assert_eq ~expected:S.Undecided (S.review policy t).advice;
        for reached = 1 to 8 do
          let first = reached mod 3 = 0 in
          if reached = 1 || first then incr starts;
          let ticket = S.enter t ~first in
          if bits land (1 lsl (reached - 1)) <> 0 then (
            incr hit;
            S.credit t ticket;
            S.credit t ticket);
          let r = S.review policy t in
          assert_eq
            ~expected:(reached, reached, !starts, !hit, !hit, !hit)
            (r.reached, r.probes, r.starts, r.credited, r.low, r.high);
          let expected =
            match R.forecast policy ~starts:!starts ~reached ~credited:!hit with
            | Some offer -> S.Try offer
            | None -> S.Withhold
          in
          assert_eq ~expected r.advice
        done
      done;
      let t = Option.get (S.create ~stride:4 ~seed:0) in
      let outer = S.enter t ~first:true in
      let nested = S.enter t ~first:false in
      assert_eq ~expected:true (S.due outer);
      assert_eq ~expected:false (S.due nested);
      S.credit t nested;
      S.credit t outer;
      assert_eq ~expected:0 (S.review policy t).credited);
  it "should require agreement after a full rotation and price the entire tail"
    (fun () ->
      let p =
        Option.get
          (R.price ~width:4 ~saving_per_hit:1 ~extra_per_miss:1 ~setup:0)
      in
      let run stride n hit =
        let t = Option.get (S.create ~stride ~seed:(-1)) in
        for i = 0 to n - 1 do
          let k = S.enter t ~first:false in
          if hit i then S.credit t k
        done;
        S.review p t
      in
      let all _ = true in
      assert_eq ~expected:S.Undecided (run 4 255 all).advice;
      assert_eq ~expected:S.Undecided (run 64 8191 all).advice;
      let split = run 4 256 (fun i -> i mod 8 < 4) in
      assert_eq ~expected:(0, 256, S.Undecided)
        (split.low, split.high, split.advice);
      let balanced i = i mod 4 < 2 in
      let tie = run 4 256 balanced in
      assert_eq ~expected:(128, 128, S.Withhold) (tie.low, tie.high, tie.advice);
      for n = 1 to 7 do
        let r = run 4 (256 + n) (fun i -> i >= 256 || balanced i) in
        assert_eq ~expected:(128, 128 + n, S.Undecided) (r.low, r.high, r.advice)
      done;
      let r = run 4 263 all in
      assert_eq ~expected:(66, 66, 256, 263)
        (r.probes, r.credited, r.low, r.high);
      match r.advice with
      | S.Try offer -> assert_eq ~expected:249 offer.net
      | _ -> Test.fail "declined both winning estimates");
  it "should decline sampled forecasts with unrepresentable prices" (fun () ->
      let t = Option.get (S.create ~stride:1 ~seed:0) in
      for _ = 1 to 2 do
        S.credit t (S.enter t ~first:true)
      done;
      let review saving_per_hit extra_per_miss setup =
        let p =
          Option.get (R.price ~width:1 ~saving_per_hit ~extra_per_miss ~setup)
        in
        (S.review p t).advice
      in
      assert_eq ~expected:S.Undecided (review max_int 0 0);
      assert_eq ~expected:S.Undecided (review 1 max_int 0);
      assert_eq ~expected:S.Undecided (review max_int 0 (max_int - 1)));
  it "should bound shared slots and reject invalid routes before use" (fun () ->
      let create slots stride = Shared.create ~slots ~stride ~seed:0 in
      List.iter
        (fun slots -> assert_eq ~expected:None (create slots 1))
        [ min_int; 0; Admission.max_sites + 1; max_int ];
      assert_eq ~expected:None (create 3 3);
      let t = Option.get (create 3 1) in
      let bad slot =
        match Shared.enter t ~first:true ~slot with
        | exception Invalid_argument _ -> ()
        | _ -> Test.fail "entered an absent slot"
      in
      bad (-1);
      bad 3;
      let k = Shared.enter t ~first:true ~slot:1 in
      List.iter
        (fun last ->
          match Shared.finish k ~last with
          | exception Invalid_argument _ -> ()
          | () -> Test.fail "accepted an invalid end of the prefix")
        [ 0; 3 ];
      Shared.finish k ~last:2;
      let p =
        Option.get
          (R.price ~width:1 ~saving_per_hit:1 ~extra_per_miss:0 ~setup:0)
      in
      let r = Shared.review p t ~slot:1 in
      assert_eq ~expected:(1, 1, 1) (r.reached, r.starts, r.credited));
  it "should cancel an enclosing sample without letting a late stop hide work"
    (fun () ->
      let p =
        Option.get
          (R.price ~width:1 ~saving_per_hit:1 ~extra_per_miss:0 ~setup:0)
      in
      let t = Option.get (Shared.create ~slots:4 ~stride:1 ~seed:0) in
      let outer = Shared.enter t ~first:false ~slot:0 in
      let inner = Shared.enter t ~first:false ~slot:1 in
      Shared.finish inner ~last:1;
      Shared.finish inner ~last:2;
      Shared.finish outer ~last:0;
      let late = Shared.enter t ~first:true ~slot:0 in
      Shared.skip t ~first:false;
      Shared.finish late ~last:0;
      let counts slot =
        let r = Shared.review p t ~slot in
        (r.starts, r.reached, r.credited)
      in
      assert_eq ~expected:(2, 4, 0) (counts 0);
      assert_eq ~expected:(2, 4, 1) (counts 1);
      assert_eq ~expected:(2, 3, 0) (counts 2);
      assert_eq ~expected:(2, 3, 0) (counts 3));
  it "should follow independent clocks through early exits and partial phases"
    (fun () ->
      let p =
        Option.get
          (R.price ~width:32 ~saving_per_hit:5 ~extra_per_miss:1 ~setup:2)
      in
      let run slots stride seed length =
        let t = Option.get (Shared.create ~slots ~stride ~seed) in
        let separate =
          Array.init slots (fun _ -> Option.get (S.create ~stride ~seed))
        in
        let common = Option.get (S.create ~stride ~seed) in
        let first = Array.make slots true in
        let check () =
          assert_eq ~expected:(S.review p common) (Shared.review_group p t);
          Array.iteri
            (fun slot stream ->
              assert_eq ~expected:(S.review p stream) (Shared.review p t ~slot))
            separate
        in
        check ();
        for i = 0 to length - 1 do
          let restart = i mod 19 = 0 || i mod 19 = 1 in
          if restart then Array.fill first 0 slots true;
          let slot = ((i * 13) + (i / 7)) mod slots in
          let success = i mod 5 <> 2 in
          let last =
            if (not success) || i mod 3 = 1 then slots - 1
            else if i mod 3 = 0 then slot
            else slot + (i / 2 mod (slots - slot))
          in
          let group = S.enter common ~first:restart in
          if success then S.credit common group;
          let due =
            if (not success) && i mod 2 = 0 then (
              Shared.skip t ~first:restart;
              None)
            else
              let k = Shared.enter t ~first:(restart && i <> 0) ~slot in
              if success then (
                Shared.finish k ~last;
                Shared.finish k ~last:(slots - 1));
              Some (Shared.due k)
          in
          for j = 0 to last do
            let k = S.enter separate.(j) ~first:first.(j) in
            first.(j) <- false;
            if j = slot then (
              Option.iter
                (fun actual ->
                  assert_eq ~expected:(S.due k || S.due group) actual)
                due;
              if success then S.credit separate.(j) k)
          done;
          if i < 24 || i mod 257 = 0 then check ()
        done;
        check ()
      in
      List.iter
        (fun slots ->
          List.iter (fun stride -> run slots stride (-7) 2051) [ 1; 2; 8; 32 ])
        [ 1; 2; 3; 7; 8; 9; 31; Admission.max_sites ];
      run 5 S.max_stride max_int 32771);
  it "should price one group without adding or duplicating individual offers"
    (fun () ->
      let p =
        Option.get
          (R.price ~width:32 ~saving_per_hit:1 ~extra_per_miss:1 ~setup:4)
      in
      let t = Option.get (Shared.create ~slots:4 ~stride:1 ~seed:0) in
      for i = 0 to 31 do
        let k = Shared.enter t ~first:(i = 0) ~slot:(i mod 4) in
        Shared.finish k ~last:3;
        Shared.finish k ~last:3
      done;
      for slot = 0 to 3 do
        let r = Shared.review p t ~slot in
        assert_eq ~expected:(8, S.Withhold) (r.credited, r.advice)
      done;
      let r = Shared.review_group p t in
      assert_eq ~expected:(32, 32) (r.reached, r.credited);
      match r.advice with
      | S.Try offer -> assert_eq ~expected:28 offer.net
      | _ -> Test.fail "rejected the common dispatch")
