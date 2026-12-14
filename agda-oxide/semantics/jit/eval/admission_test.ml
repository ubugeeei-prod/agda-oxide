let describe, assert_eq, require = Test.(describe, assert_eq, require)

module Admission = Eval_jit.Admission

let estimate, select = Admission.(estimate, select)

let cost ?(hits = 1) ?(misses = 0) ?(windows = 1) ?(extra = 0) ?(setup = 0)
    saving =
  estimate ~hits ~misses ~windows ~saving_per_hit:saving ~extra_per_miss:extra
    ~setup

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
      done)
