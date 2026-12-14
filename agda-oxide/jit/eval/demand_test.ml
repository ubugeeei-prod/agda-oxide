let describe, assert_eq = Test.(describe, assert_eq)

module D = Eval_jit.Demand
module S = D.Sampling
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

let residual ~fixed offers =
  let prices = Iarray.of_list (cost 1 :: offers) in
  let t = tracker ~limit:16 prices in
  feed t [ 0; 0; 0; 0 ];
  assert_eq ~expected:(D.Compile [: 0 :]) (decide t ~remaining:100);
  (Option.get (D.follow_up t ~fixed ~windows:8 prices)).tracker

let review ?(scope = S.All) ?(limit = 8) ?(max_entries = 32) ?(remaining = 16)
    ?(fixed = 0) prices slots =
  let t = residual ~fixed prices in
  feed t slots;
  S.review t ~remaining ~scope ~limit ~max_entries

let measuring = function S.Measure s -> s | _ -> failwith "expected survey"
let survey ?(fixed = 0) prices slots = measuring (review ~fixed prices slots)

let observe_three s slot baseline active =
  List.iter
    (fun order ->
      assert_eq ~expected:order (S.next s ~slot);
      S.record s ~baseline ~active ~spent:(baseline + active))
    [ S.Baseline_first; S.Active_first; S.Baseline_first ]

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
  it "should compact only previously priced residual slots that still fit"
    (fun () ->
      let original =
        [:
          cost 2;
          cost ~operations:2 10;
          None;
          cost 1;
          cost ~operations:3 1;
          cost 2;
          cost 1;
        :]
      in
      let revised =
        [:
          cost 3;
          cost ~operations:2 max_int;
          cost 99;
          cost ~operations:2 8;
          cost ~operations:3 9;
          cost 4;
          None;
        :]
      in
      let t = tracker ~budget:4 original in
      let next () = D.follow_up t ~fixed:5 ~windows:1 revised in
      assert_eq ~expected:None (next ());
      feed t [ 1; 1; 1; 1 ];
      assert_eq ~expected:None (next ());
      assert_eq ~expected:(D.Compile [: 1 :]) (decide t ~remaining:8);
      let follow = Option.get (next ()) in
      assert_eq ~expected:[: 0; 5 :] follow.slots;
      assert_eq ~expected:None (next ());
      assert_eq ~expected:D.Stop (decide t ~remaining:8);
      assert_eq ~expected:false (record follow.tracker ~slot:2);
      feed follow.tracker [ 0; 1; 1; 0 ];
      assert_eq
        ~expected:(D.Compile [: 0; 1 :])
        (decide follow.tracker ~remaining:8);
      assert_eq ~expected:None
        (D.follow_up follow.tracker ~fixed:0 ~windows:1 [: cost 5; cost 5 :]));
  it "should restart at the original width and charge the new fee strictly"
    (fun () ->
      let t = tracker ~fixed:7 [: cost 4; cost ~setup:9 4 :] in
      feed t [ 0; 1; 0; 1 ];
      assert_eq ~expected:D.Continue (decide t ~remaining:20);
      feed t [ 0; 1; 0; 1 ];
      assert_eq ~expected:(D.Compile [: 0 :]) (decide t ~remaining:16);
      let next =
        Option.get
          (D.follow_up t ~fixed:6 ~windows:1 [: None; cost ~setup:2 4 :])
      in
      assert_eq ~expected:2 (window next.tracker);
      feed next.tracker [ 0; 0; 0; 0 ];
      assert_eq ~expected:D.Continue (decide next.tracker ~remaining:12);
      feed next.tracker [ 0; 0; 0; 0 ];
      assert_eq ~expected:(D.Compile [: 0 :]) (decide next.tracker ~remaining:8));
  it "should decline invalid or empty follow-ups and consume the selection"
    (fun () ->
      let prices = [: cost 2; cost 1 :] in
      let check ?(budget = 2) ?(fixed = 0) ?(windows = 1) revised =
        let t = tracker ~initial:1 ~budget prices in
        feed t [ 0; 0 ];
        assert_eq ~expected:(D.Compile [: 0 :]) (decide t ~remaining:10);
        assert_eq ~expected:None (D.follow_up t ~fixed ~windows revised);
        assert_eq ~expected:None (D.follow_up t ~fixed:0 ~windows:1 prices)
      in
      check ~budget:1 prices;
      check ~fixed:(-1) prices;
      check ~windows:0 prices;
      check ~windows:(-1) prices;
      check [: cost 1 :];
      check [: cost 1; None :];
      let t = tracker ~initial:1 ~limit:1 prices in
      feed t [ 0; 1 ];
      assert_eq ~expected:D.Stop (decide t ~remaining:max_int);
      assert_eq ~expected:None (D.follow_up t ~fixed:0 ~windows:1 prices));
  it "should cap even an overflowing forecast before multiplying hit counts"
    (fun () ->
      let choose windows remaining fixed =
        let prices = [: cost 2; cost 1; cost 1 :] in
        let t = tracker ~initial:3 ~limit:7 prices in
        feed t [ 0; 0; 0; 0; 0; 0 ];
        assert_eq ~expected:(D.Compile [: 0 :]) (decide t ~remaining:100);
        let next = Option.get (D.follow_up t ~fixed ~windows prices) in
        feed next.tracker [ 0; 0; 1; 1; 0; 0 ];
        decide next.tracker ~remaining
      in
      let both = D.Compile [: 0; 1 :] in
      assert_eq ~expected:D.Stop (choose 1 5 3);
      assert_eq ~expected:both (choose 2 5 3);
      assert_eq ~expected:D.Stop (choose 2 5 4);
      assert_eq ~expected:both (choose max_int max_int 5);
      assert_eq ~expected:D.Continue (choose max_int max_int 6));
  it
    "should conserve the width budget across all feasible initial four-site \
     selections" (fun () ->
      let prices = Iarray.init 4 (fun i -> cost ~operations:(i + 1) (i + 1)) in
      let set mask i = mask land (1 lsl i) <> 0 in
      let weight mask =
        List.fold_left
          (fun w i -> if set mask i then w + i + 1 else w)
          0 [ 0; 1; 2; 3 ]
      in
      let exercise t slots mask =
        let seen =
          List.filter (set mask) (List.init (Iarray.length slots) Fun.id)
        in
        let stream =
          match seen with
          | [] -> [ 0; 0; 0; 0 ]
          | j :: _ -> seen @ List.init (4 - List.length seen) (fun _ -> j)
        in
        feed t (stream @ stream);
        match decide t ~remaining:8 with
        | D.Compile chosen ->
            Iarray.fold_left
              (fun acc j -> acc lor (1 lsl Iarray.get slots j))
              0 chosen
        | _ -> assert false
      in
      for budget = 1 to 10 do
        for a = 1 to 15 do
          if weight a <= budget then
            for b = 1 to 15 do
              let t = tracker ~initial:4 ~budget prices in
              let first = exercise t [: 0; 1; 2; 3 :] a in
              assert_eq ~expected:a first;
              let left = budget - weight first in
              let expected =
                List.filter
                  (fun i -> (not (set first i)) && i < left)
                  [ 0; 1; 2; 3 ]
              in
              match D.follow_up t ~fixed:0 ~windows:1 prices with
              | None -> assert_eq ~expected:[] expected
              | Some next ->
                  assert_eq ~expected (Iarray.to_list next.slots);
                  let last = exercise next.tracker next.slots b in
                  assert_eq ~expected:0 (first land last);
                  assert_eq ~expected:true (weight (first lor last) <= budget);
                  assert_eq ~expected:None
                    (D.follow_up next.tracker ~fixed:0 ~windows:1 prices)
            done
        done
      done);
  it "should consume a survey once and deduct all pairs and elapsed visits"
    (fun () ->
      let decide fixed remaining =
        let s = survey ~fixed [ cost 10 ] [ 0; 0; 0; 0 ] in
        assert_eq ~expected:S.Skip (S.next s ~slot:(-1));
        assert_eq ~expected:S.Skip (S.next s ~slot:1);
        (* The median is 5. Each pair costs eight units. The three
            observations and the finishing hit consume four of sixteen. *)
        List.iter2
          (fun order active ->
            assert_eq ~expected:order (S.next s ~slot:0);
            S.record s ~baseline:4 ~active ~spent:8)
          [ S.Baseline_first; S.Active_first; S.Baseline_first ]
          [ 1; 4; 2 ];
        assert_eq ~expected:S.Finish (S.next s ~slot:0);
        let chosen = S.finish s ~remaining in
        assert_eq ~expected:None (S.finish s ~remaining);
        assert_eq ~expected:S.Finish (S.next s ~slot:0);
        chosen
      in
      assert_eq ~expected:None (decide 36 max_int);
      assert_eq ~expected:(Some [: 0 :]) (decide 35 max_int);
      assert_eq ~expected:None (decide 31 11);
      assert_eq ~expected:(Some [: 0 :]) (decide 30 11);
      assert_eq ~expected:None (decide 0 0));
  it "should leave every unselected slot out and remap a smaller final batch"
    (fun () ->
      let s = survey [ cost 100; cost 1; cost 50 ] [ 1; 2; 1; 2 ] in
      assert_eq ~expected:S.Skip (S.next s ~slot:0);
      (* The first candidate's saving rounds down to zero. *)
      observe_three s 1 2 1;
      assert_eq ~expected:S.Skip (S.next s ~slot:1);
      observe_three s 2 1 1;
      assert_eq ~expected:S.Finish (S.next s ~slot:0);
      assert_eq ~expected:(Some [: 2 :]) (S.finish s ~remaining:100));
  it "should measure only the winners that individually cover a shortfall"
    (fun () ->
      let choose fixed =
        review ~scope:S.Pivotal ~fixed [ cost 20; cost 100 ] [ 0; 1; 0; 1 ]
      in
      (* Removing slot one leaves 160. Equality with the fee is a loss. *)
      assert_eq ~expected:(S.Ready [: 0; 1 :]) (choose 159);
      let s = measuring (choose 160) in
      assert_eq ~expected:S.Skip (S.next s ~slot:0);
      observe_three s 1 1 1;
      assert_eq ~expected:S.Finish (S.next s ~slot:0);
      assert_eq ~expected:(Some [: 0; 1 :]) (S.finish s ~remaining:16);
      let s = measuring (choose 160) in
      observe_three s 1 10 1;
      assert_eq ~expected:S.Finish (S.next s ~slot:0);
      assert_eq ~expected:None (S.finish s ~remaining:16));
  it "should match deletion from a selected pair at every fee boundary"
    (fun () ->
      for a = 1 to 6 do
        for b = 1 to 6 do
          for fixed = 0 to (8 * (a + b)) - 1 do
            let outcome =
              review ~scope:S.Pivotal ~fixed [ cost a; cost b ] [ 0; 1; 0; 1 ]
            in
            let first = 8 * b <= fixed and second = 8 * a <= fixed in
            if not (first || second) then
              assert_eq ~expected:(S.Ready [: 0; 1 :]) outcome
            else
              let s = measuring outcome in
              if not first then assert_eq ~expected:S.Skip (S.next s ~slot:0);
              if not second then assert_eq ~expected:S.Skip (S.next s ~slot:1);
              if first then observe_three s 0 1 1;
              if second then observe_three s 1 1 1;
              assert_eq ~expected:S.Finish (S.next s ~slot:0)
          done
        done
      done);
  it "should compare exact margins even when the gross total overflows"
    (fun () ->
      let p = cost (max_int / 8) in
      let choose fixed =
        review ~scope:S.Pivotal ~fixed ~limit:1 [ p; p ] [ 0; 1; 0; 1 ]
      in
      assert_eq ~expected:(S.Ready [: 0; 1 :]) (choose (max_int - 8));
      assert_eq ~expected:S.Decline (choose (max_int - 7));
      assert_eq ~expected:S.Decline (choose max_int));
  it "should bound nominations, visits and remaining demand" (fun () ->
      let pair = [ cost 10; cost 10 ] and both = [ 0; 1; 0; 1 ] in
      assert_eq ~expected:S.Decline (review ~limit:1 pair both);
      assert_eq ~expected:S.Decline (review ~max_entries:5 pair both);
      assert_eq ~expected:S.Decline (review ~remaining:7 pair both);
      let s = measuring (review ~max_entries:3 pair [ 1; 1; 1; 1 ]) in
      for _ = 1 to 3 do
        assert_eq ~expected:S.Skip (S.next s ~slot:0)
      done;
      assert_eq ~expected:S.Finish (S.next s ~slot:1);
      assert_eq ~expected:None (S.finish s ~remaining:100);
      let s = survey [ cost 10 ] [ 0; 0; 0; 0 ] in
      observe_three s 0 1 1;
      assert_eq ~expected:None (S.finish s ~remaining:100));
  it "should discard incomplete pairs, bad counters and overflowing fees"
    (fun () ->
      let start () =
        let s = survey [ cost 100 ] [ 0; 0; 0; 0 ] in
        assert_eq ~expected:S.Baseline_first (S.next s ~slot:0);
        s
      in
      let discard s =
        assert_eq ~expected:S.Finish (S.next s ~slot:0);
        assert_eq ~expected:None (S.finish s ~remaining:100)
      in
      discard (start ());
      List.iter
        (fun (baseline, active, spent) ->
          let s = start () in
          S.record s ~baseline ~active ~spent;
          discard s)
        [
          (0, 1, 3);
          (1, 0, 3);
          (-1, 1, 2);
          (1, 1, 1);
          (1, 1, 0);
          (max_int, 1, max_int);
        ];
      let s = start () in
      S.record s ~baseline:1 ~active:1 ~spent:max_int;
      assert_eq ~expected:S.Active_first (S.next s ~slot:0);
      S.record s ~baseline:1 ~active:1 ~spent:2;
      discard s;
      let s = start () in
      S.record s ~baseline:1 ~active:1 ~spent:2;
      S.record s ~baseline:1 ~active:1 ~spent:2;
      discard s);
  it "should never inflate a saving or authorize a repeated survey" (fun () ->
      let t = residual ~fixed:111 [ cost 10 ] in
      let check () =
        S.review t ~remaining:16 ~scope:S.All ~limit:1 ~max_entries:3
      in
      assert_eq ~expected:S.Defer (check ());
      feed t [ 0; 0; 0; 0 ];
      let s = measuring (check ()) in
      assert_eq ~expected:S.Decline (check ());
      observe_three s 0 1 2;
      assert_eq ~expected:S.Finish (S.next s ~slot:0);
      assert_eq ~expected:None (S.finish s ~remaining:100);
      let s = survey [ cost (max_int / 16) ] [ 0; 0; 0; 0 ] in
      observe_three s 0 20 19;
      assert_eq ~expected:S.Finish (S.next s ~slot:0);
      assert_eq ~expected:None (S.finish s ~remaining:100));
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
