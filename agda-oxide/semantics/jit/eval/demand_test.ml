let describe, assert_eq = Test.(describe, assert_eq)

module D = Eval_jit.Demand
module A = Eval_jit.Admission

let record, decide, window = D.(record, decide, window)

let cost ?(operations = 1) ?(setup = 0) saving_per_hit =
  D.price ~operations ~saving_per_hit ~setup

let tracker ?(initial = 2) ?(limit = 8) ?(fixed = 0) ?(budget = 8) prices =
  Option.get (D.create ~initial ~limit ~budget ~fixed prices)

let feed t slots =
  let last = List.length slots - 1 in
  List.iteri
    (fun i slot -> assert_eq ~expected:(i = last) (record t ~slot))
    slots

let () =
  describe "EvalJIT observed demand" @@ fun it ->
  it "should require valid bounded inputs and at least one eligible price"
    (fun () ->
      let create ?(initial = 1) ?(limit = 8) ?(budget = 8) ?(fixed = 0) prices =
        D.create ~initial ~limit ~budget ~fixed prices
      in
      List.iter (assert_eq ~expected:None)
        [
          cost 0;
          cost (-2);
          cost ~setup:(-1) 1;
          cost ~operations:0 1;
          cost ~operations:(A.max_operations + 1) 1;
        ];
      let one = [: cost 1 :] in
      List.iter (assert_eq ~expected:None)
        [
          create [::];
          create [: None :];
          create [: cost ~operations:9 2 :];
          create ~initial:0 one;
          create ~limit:0 one;
          create ~limit:max_int one;
          create ~initial:9 one;
          create ~budget:0 one;
          create ~budget:(A.max_operations + 1) one;
          create ~fixed:(-1) one;
          create (Iarray.init (A.max_sites + 1) (fun _ -> cost 1));
        ]);
  it "should freeze at a full pair and publish at most once" (fun () ->
      let t = tracker ~fixed:10 [: cost 6; cost 5 :] in
      assert_eq ~expected:false (record t ~slot:(-1));
      assert_eq ~expected:false (record t ~slot:2);
      assert_eq ~expected:false (record t ~slot:0);
      assert_eq ~expected:D.Continue (decide t ~remaining:100);
      feed t [ 1; 1; 0 ];
      assert_eq ~expected:false (record t ~slot:1);
      assert_eq ~expected:(D.Compile [: 0; 1 :]) (decide t ~remaining:100);
      assert_eq ~expected:false (record t ~slot:0);
      assert_eq ~expected:D.Stop (decide t ~remaining:100));
  it "should discard isolated bursts and use the whole prior prefix on deferral"
    (fun () ->
      let t = tracker ~fixed:9 [: cost 5; cost 5 :] in
      feed t [ 0; 0; 1; 1 ];
      assert_eq ~expected:D.Continue (decide t ~remaining:4);
      assert_eq ~expected:4 (window t);
      feed t [ 0; 0; 0; 0 ];
      assert_eq ~expected:(D.Compile [: 0 :]) (decide t ~remaining:4));
  it "should scale demand down to remaining entries before subtracting setup"
    (fun () ->
      let choose remaining =
        let t =
          tracker ~initial:4 ~limit:4 ~fixed:7 [: cost ~setup:2 10; cost 99 :]
        in
        feed t [ 0; 1; 0; 0; 1; 0; 0; 0 ];
        decide t ~remaining
      in
      assert_eq ~expected:D.Stop (choose (-1));
      assert_eq ~expected:D.Stop (choose 0);
      assert_eq ~expected:D.Stop (choose 1);
      assert_eq ~expected:(D.Compile [: 0 :]) (choose 2);
      assert_eq ~expected:(D.Compile [: 0; 1 :]) (choose max_int));
  it "should stop on a strict tie if the next pair cannot complete" (fun () ->
      let tie limit remaining =
        let t = tracker ~fixed:8 ~limit [: cost 4 :] in
        feed t [ 0; 0; 0; 0 ];
        decide t ~remaining
      in
      assert_eq ~expected:D.Stop (tie 3 100);
      assert_eq ~expected:D.Stop (tie 4 3);
      assert_eq ~expected:D.Continue (tie 4 4));
  it "should pass only representable gains to whole-body selection" (fun () ->
      let t =
        tracker ~initial:5 ~budget:3 ~fixed:11
          [:
            cost max_int; cost ~operations:3 11; cost ~operations:2 6; cost 6;
          :]
      in
      feed t [ 0; 0; 1; 2; 3; 3; 2; 1; 0; 0 ];
      assert_eq ~expected:(D.Compile [: 2; 3 :]) (decide t ~remaining:5));
  it "should reach the last slot without charging unknown bodies" (fun () ->
      let last = A.max_sites - 1 in
      let t =
        tracker ~initial:1
          (Iarray.init A.max_sites (fun i -> if i = last then cost 1 else None))
      in
      feed t [ 0; last ];
      assert_eq ~expected:D.Continue (decide t ~remaining:10);
      feed t [ last; 0 ];
      assert_eq
        ~expected:(D.Compile (Iarray.of_list [ last ]))
        (decide t ~remaining:10));
  it "should match replay of every eight-entry stream across two decisions"
    (fun () ->
      (* A third unpriced slot advances the clock without a payoff. *)
      let replay entries =
        let t = tracker ~fixed:5 ~limit:4 [: cost 3; cost 4; None :] in
        let count slot start width =
          let n = ref 0 in
          for j = start to start + width - 1 do
            if entries.(j) = slot then incr n
          done;
          !n
        in
        let expected width =
          let hits slot = min (count slot 0 width) (count slot width width) in
          let a = hits 0 and b = hits 1 in
          if (3 * a) + (4 * b) <= 5 then
            if width = 2 then D.Continue else D.Stop
          else
            D.Compile
              (if a = 0 then [: 1 :] else if b = 0 then [: 0 :] else [: 0; 1 :])
        in
        let rec visit i =
          let ready = record t ~slot:entries.(i) in
          assert_eq ~expected:(i = 3 || i = 7) ready;
          if not ready then visit (i + 1)
          else
            let actual = decide t ~remaining:8 in
            assert_eq ~expected:(expected ((i + 1) / 2)) actual;
            if actual = D.Continue then visit (i + 1)
        in
        visit 0
      in
      let slots = Array.make 8 0 in
      let rec enumerate i =
        if i = Array.length slots then replay slots
        else
          for slot = 0 to 2 do
            slots.(i) <- slot;
            enumerate (i + 1)
          done
      in
      enumerate 0)
