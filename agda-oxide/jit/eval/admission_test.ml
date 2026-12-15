let describe, assert_eq, require = Test.(describe, assert_eq, require)

module Admission = Eval_jit.Admission
module R = Admission.Residual

let estimate, select, select_bodies = Admission.(estimate, select, select_bodies)

let cost ?(hits = 1) ?(misses = 0) ?(windows = 1) ?(extra = 0) ?(setup = 0)
    saving =
  estimate ~hits ~misses ~windows ~saving_per_hit:saving ~extra_per_miss:extra
    ~setup

let body operations saving =
  Option.map (fun offer -> Admission.{ operations; offer }) (cost saving)

let () =
  describe "EvalJIT admission" @@ fun it ->
  it "should charge misses in every window and setup once" (fun () ->
      let trial windows =
        cost ~hits:4 ~misses:2 ~windows ~extra:3 ~setup:30 4
      in
      assert_eq ~expected:None (trial 2);
      assert_eq ~expected:None (trial 3);
      let admitted = Option.get (trial 4) in
      assert_eq ~expected:4 admitted.break_even;
      assert_eq ~expected:10 admitted.net;
      assert_eq ~expected:None
        (cost ~hits:4 ~misses:8 ~extra:2 ~windows:max_int 4));
  it "should decline missing demand and invalid prices" (fun () ->
      List.iter (assert_eq ~expected:None)
        [
          cost 0;
          cost (-1);
          cost ~hits:0 1;
          cost ~hits:(-1) 1;
          cost ~misses:(-1) 1;
          cost ~windows:0 1;
          cost ~windows:(-1) 1;
          cost ~extra:(-1) 1;
          cost ~setup:(-1) 1;
        ]);
  it
    "should decline overflowing estimates and preserve the largest valid payoff"
    (fun () ->
      assert_eq ~expected:None (cost ~hits:max_int 2);
      assert_eq ~expected:None (cost ~misses:max_int ~extra:2 1);
      assert_eq ~expected:None (cost ~windows:max_int 2);
      assert_eq ~expected:None (cost ~setup:max_int ~windows:max_int 1);
      let exact = Option.get (cost ~setup:(max_int - 1) ~windows:max_int 1) in
      assert_eq ~expected:max_int exact.break_even;
      assert_eq ~expected:1 exact.net);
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
      assert_eq ~expected:R.Drop (R.decision (R.enter next)));
  it "should spend a fixed budget once after choosing the most profitable sites"
    (fun () ->
      let sites = [: None; cost 5; cost 3; cost 12; cost 5 :] in
      assert_eq ~expected:None (select ~limit:2 ~fixed:17 sites);
      assert_eq ~expected:(Some [: 1; 3 :]) (select ~limit:2 ~fixed:16 sites);
      assert_eq ~expected:(Some [: 1; 3; 4 :]) (select ~limit:3 ~fixed:17 sites);
      assert_eq ~expected:(Some [: 3 :]) (select ~limit:1 ~fixed:0 sites));
  it "should compare aggregate gains without overflowing the fixed cost"
    (fun () ->
      let sites = [: cost max_int; cost 1; cost 2 :] in
      assert_eq ~expected:None (select ~limit:1 ~fixed:max_int sites);
      assert_eq
        ~expected:(Some [: 0; 1; 2 :])
        (select ~limit:3 ~fixed:max_int sites));
  it "should bound the entire candidate list before sorting" (fun () ->
      let max = Admission.max_sites in
      let many n = Iarray.init n (fun _ -> cost 1) in
      let choose = select ~limit:max ~fixed:0 in
      assert_eq ~expected:None (choose [::]);
      assert_eq ~expected:None (choose [: None :]);
      assert_eq ~expected:None (choose (many (max + 1)));
      assert_eq ~expected:None (select ~limit:0 ~fixed:0 (many 1));
      assert_eq ~expected:None (select ~limit:(max + 1) ~fixed:0 (many 1));
      assert_eq ~expected:None (select ~limit:1 ~fixed:(-1) (many 1));
      let indices = Option.get (choose (many max)) in
      require (Iarray.length indices = max) "lost an eligible slot";
      Iarray.iteri (fun i index -> assert_eq ~expected:i index) indices);
  it "should match a ranked list for sparse, tied and oversubscribed batches"
    (fun () ->
      let rec take n = function
        | [] -> []
        | _ when n = 0 -> []
        | x :: xs -> x :: take (n - 1) xs
      in
      for bits = 0 to 1023 do
        let gain i = (bits lsr (2 * i)) land 3 in
        let offers = Iarray.init 5 (fun i -> cost (gain i)) in
        let ranked =
          List.init 5 Fun.id
          |> List.filter (fun i -> gain i > 0)
          |> List.stable_sort (fun i j -> Int.compare (gain j) (gain i))
        in
        for limit = 1 to 6 do
          let chosen = take limit ranked in
          let total = List.fold_left (fun n i -> n + gain i) 0 chosen in
          List.iter
            (fun fixed ->
              let expected =
                if total > fixed then
                  Some (Iarray.of_list (List.sort Int.compare chosen))
                else None
              in
              assert_eq ~expected (select ~limit ~fixed offers))
            [ 0; max 0 (total - 1); total; total + 1 ]
        done
      done);
  it "should charge one compiler fee across whole observed bodies" (fun () ->
      let bodies = [: body 5 6; None; body 3 5 :] in
      let choose = select_bodies ~fixed:10 bodies in
      assert_eq ~expected:None (choose ~budget:7);
      assert_eq ~expected:(Some [: 0; 2 :]) (choose ~budget:8);
      assert_eq ~expected:None (select_bodies ~budget:8 ~fixed:11 bodies));
  it "should pick the best feasible combination and never split a body"
    (fun () ->
      let bodies = [: body 3 5; body 4 6; body 4 6; body 8 11 :] in
      assert_eq
        ~expected:(Some [: 1; 2 :])
        (select_bodies ~budget:8 ~fixed:11 bodies);
      assert_eq ~expected:None (select_bodies ~budget:8 ~fixed:12 bodies);
      assert_eq
        ~expected:(Some [: 0; 1 :])
        (select_bodies ~budget:7 ~fixed:0 bodies);
      assert_eq
        ~expected:(Some [: 0; 1 :])
        (select_bodies ~budget:7 ~fixed:0 [: body 4 6; body 3 5; body 7 11 :]));
  it "should reject invalid widths and skip oversized bodies before adding"
    (fun () ->
      let n = Admission.max_sites and budget = Admission.max_operations in
      let choose = select_bodies ~fixed:0 ~budget in
      assert_eq ~expected:None (choose [::]);
      assert_eq ~expected:None (choose [: None; body 0 2; body 1 2 :]);
      assert_eq ~expected:None (choose [: body 1 2; body (-1) 2 :]);
      assert_eq ~expected:None (choose (Iarray.init (n + 1) (fun _ -> None)));
      assert_eq ~expected:None (select_bodies ~budget:0 ~fixed:0 [: body 1 1 :]);
      assert_eq ~expected:None
        (select_bodies ~budget:(budget + 1) ~fixed:0 [: body 1 1 :]);
      assert_eq ~expected:None
        (select_bodies ~budget ~fixed:(-1) [: body 1 1 :]);
      assert_eq ~expected:(Some [: 2 :])
        (choose [: body max_int max_int; None; body budget 1 :]));

  it "should match exhaustive subsets including exact fees and tied totals"
    (fun () ->
      let choices = [| (1, 0); (1, 1); (1, 2); (2, 2); (3, 4); (4, 5) |] in
      let n = 5 in
      let rec enumerate i cases =
        if i < n then
          Array.iter (fun c -> enumerate (i + 1) (c :: cases)) choices
        else
          let cases = Array.of_list cases in
          let bodies =
            Iarray.init n (fun j ->
                let w, v = cases.(j) in
                body w v)
          in
          for budget = 1 to 7 do
            let best = ref 0 and winner = ref 0 in
            for mask = 1 to (1 lsl n) - 1 do
              let used = ref 0 and total = ref 0 in
              Array.iteri
                (fun j (w, v) ->
                  if mask land (1 lsl j) <> 0 then (
                    used := !used + w;
                    total := !total + v))
                cases;
              if !used <= budget && !total > !best then (
                best := !total;
                winner := mask)
            done;
            let indices =
              List.init n Fun.id
              |> List.filter (fun j -> !winner land (1 lsl j) <> 0)
              |> Iarray.of_list
            in
            let select = select_bodies ~budget in
            assert_eq ~expected:None (select ~fixed:!best bodies);
            if !best > 0 then
              assert_eq ~expected:(Some indices)
                (select ~fixed:(!best - 1) bodies)
          done
      in
      enumerate 0 [])
