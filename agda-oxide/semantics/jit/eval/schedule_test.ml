let describe, assert_eq, require, fail =
  Test.(describe, assert_eq, require, fail)

module Rules = Eval_jit.Rules
module Batch = Eval_jit.Batch

let plan ?(residual = 0) ?(rule = Rules.Neutral) slot =
  let st = Term.create ~eval_mode:Term.Native () in
  let names : Term.kan_names =
    { interval = 0; endpoints = Term.no_faces.endpoints; negation = 0 }
  in
  let definition =
    match rule with
    | Rules.Apply -> fail "slot call has no global head"
    | Rules.Neutral -> Term.Axiom
    | Rules.Transport -> Term.Primitive (Term.Kan (Term.Transport, names))
  in
  let head =
    Term.add_global st ~name:"candidate" ~type_:(Term.Def Term.level_zero)
      ~type_value:Term.zero_level definition
  in
  let rules = Rules.create () in
  assert_eq ~expected:Rules.Added (Rules.register rules ~head ~arguments:4 rule);
  let binder = Term.explicit "x" in
  let lam t = Term.Lam (binder, t) in
  let body =
    List.fold_left
      (fun f x -> Term.App (f, x))
      (Term.Def head)
      [ Term.Var slot; lam (Term.Var residual); Term.Var 0; Term.Var 1 ]
  in
  let meta = Term.fresh_meta st in
  let observed = Some (Eval.eval st [] (lam (lam body))) in
  st.metas.(meta).solution <- observed;
  Option.get (Eval_jit.prepare rules st ~meta ~observed ~arity:2)

let offer saving_per_hit =
  Eval_jit.Admission.estimate ~hits:1 ~misses:0 ~windows:1 ~saving_per_hit
    ~extra_per_miss:0 ~setup:0

let () =
  describe "EvalJIT schedule prices" @@ fun it ->
  it "should pay once across distinct residual terms and leave cold sites out"
    (fun () ->
      let a = plan 0 and b = plan ~residual:1 0 and other = plan 1 in
      let calls = ref 0 in
      let schedule_cost rule inputs =
        incr calls;
        match (rule, inputs) with
        | ( Rules.Neutral,
            [: Eval_jit.Variable 0; Evaluate 0; Variable 0; Variable 1 :] ) ->
            10
        | _ -> fail "priced an ineligible schedule"
      in
      let run limit fixed =
        calls := 0;
        let result =
          Batch.emit_selected ~schedule_cost ~limit ~fixed
            [: (a, offer 6); (other, None); (b, offer 7) :]
        in
        assert_eq ~expected:1 !calls;
        result
      in
      assert_eq ~expected:None (run 1 0);
      assert_eq ~expected:None (run 2 3);
      let sites, source = Option.get (run 2 2) in
      assert_eq ~expected:[: 0; 2 :] sites;
      assert_eq ~expected:(Batch.emit [: a; b :]) (Some source));
  it "should keep different actions and variable slots on separate accounts"
    (fun () ->
      let a = plan 0 and b = plan 1 and c = plan ~rule:Rules.Transport 0 in
      let calls = ref 0 in
      let schedule_cost rule _ =
        incr calls;
        match rule with
        | Rules.Transport -> 4
        | Rules.Neutral -> 7
        | Rules.Apply -> fail "unexpected slot call"
      in
      let indices, source =
        Option.get
          (Batch.emit_selected ~limit:3 ~fixed:0 ~schedule_cost
             [: (a, offer 6); (b, offer 6); (c, offer 6) :])
      in
      assert_eq ~expected:3 !calls;
      assert_eq ~expected:[: 2 :] indices;
      assert_eq ~expected:(Batch.emit [: c :]) (Some source));
  it "should choose a profitable pair over a larger individual offer" (fun () ->
      let a = plan 0 and b = plan 1 in
      let choose fixed =
        Batch.emit_selected ~limit:2 ~fixed
          ~schedule_cost:(fun _ _ -> 10)
          [: (a, offer 8); (b, offer 15); (a, offer 8); (a, offer 8) :]
      in
      assert_eq ~expected:None (choose 6);
      let sites, _ = Option.get (choose 5) in
      assert_eq ~expected:[: 0; 2 :] sites);
  it "should reject a single group if only the entire group could pay"
    (fun () ->
      let a = plan 1 in
      let candidates = [: (a, offer 5); (a, offer 6); (a, offer 5) :] in
      let choose fee =
        Batch.emit_selected ~limit:2 ~fixed:0
          ~schedule_cost:(fun _ _ -> fee)
          candidates
      in
      assert_eq ~expected:None (choose 11);
      let sites, _ = Option.get (choose 10) in
      assert_eq ~expected:[: 0; 1 :] sites);
  it "should match independent pricing with free code and tied offers"
    (fun () ->
      let a = plan 1 and b = plan 0 in
      let candidates =
        [: (a, offer 6); (b, offer 6); (b, None); (a, offer 6) :]
      in
      for limit = 1 to 4 do
        let choose = Batch.emit_selected ~limit ~fixed:5 in
        assert_eq ~expected:(choose candidates)
          (choose ~schedule_cost:(fun _ _ -> 0) candidates)
      done);
  it "should reconsider a profitable spread when one schedule saves more"
    (fun () ->
      let a = plan 0 and b = plan 1 in
      let candidates =
        [: (a, offer 9); (b, offer 10); (a, offer 8); (b, offer 6) :]
      in
      (* Top raw gains give 9 + 10 - 2*5 = 9. The best pair saves 12. *)
      let choose fixed =
        Batch.emit_selected ~limit:2 ~fixed
          ~schedule_cost:(fun _ _ -> 5)
          candidates
      in
      assert_eq ~expected:None (choose 12);
      let indices, source = Option.get (choose 11) in
      assert_eq ~expected:[: 0; 2 :] indices;
      assert_eq ~expected:(Batch.emit [: a; a :]) (Some source));
  it "should rank exact sums above max_int and preserve the strict fixed test"
    (fun () ->
      let a = plan 0 and b = plan 1 in
      let choose limit =
        Batch.emit_selected ~limit ~fixed:max_int
          ~schedule_cost:(fun _ _ -> max_int)
          [:
            (a, offer max_int);
            (b, offer (max_int - 1));
            (b, offer max_int);
            (a, offer max_int);
            (b, offer max_int);
            (a, offer max_int);
          :]
      in
      assert_eq ~expected:None (choose 2);
      let sites, _ = Option.get (choose 3) in
      assert_eq ~expected:[: 0; 3; 5 :] sites;
      let all, _ = Option.get (choose 6) in
      assert_eq ~expected:6 (Iarray.length all));
  it "should bound pricing and recover the largest competing prefixes"
    (fun () ->
      let a = plan 0 and b = plan 1 in
      let max = Batch.max_sites in
      let many n =
        Iarray.init n (fun i -> ((if i < max - 2 then a else b), offer max_int))
      in
      let invalid =
        Batch.emit_selected ~schedule_cost:(fun _ _ -> fail "unexpected price")
      in
      assert_eq ~expected:None (invalid ~limit:1 ~fixed:0 (many (max + 1)));
      assert_eq ~expected:None (invalid ~limit:(max + 1) ~fixed:0 (many 1));
      assert_eq ~expected:None (invalid ~limit:0 ~fixed:0 (many 1));
      assert_eq ~expected:None (invalid ~limit:1 ~fixed:(-1) (many 1));
      assert_eq ~expected:None (invalid ~limit:1 ~fixed:0 [::]);
      assert_eq ~expected:None (invalid ~limit:1 ~fixed:0 [: (a, None) :]);
      assert_eq ~expected:None
        (Batch.emit_selected ~limit:max ~fixed:0
           ~schedule_cost:(fun _ _ -> -1)
           (many max));
      let chosen, _ =
        Option.get
          (Batch.emit_selected ~limit:(max - 2) ~fixed:max_int
             ~schedule_cost:(fun _ _ -> 1)
             (many max))
      in
      assert_eq ~expected:(Iarray.init (max - 2) Fun.id) chosen);
  it "should match every subset on small overlapping and sparse batches"
    (fun () ->
      let a = plan 0 and b = plan 1 and c = plan ~rule:Rules.Transport 0 in
      let plans = [| a; b; a; c; b; a |] and group = [| 0; 1; 0; 2; 1; 0 |] in
      let price = [| 3; 2; 0 |] in
      let schedule_cost rule inputs =
        match (rule, Iarray.get inputs 0) with
        | Rules.Transport, _ -> price.(2)
        | Rules.Neutral, Eval_jit.Variable i -> price.(i)
        | _ -> fail "wrong input order"
      in
      for bits = 0 to 1023 do
        let gain i = (bits lsr (2 * i)) land 3 in
        let offers =
          Iarray.init 6 (fun i ->
              (plans.(i), offer (if i = 5 then 2 else gain i)))
        in
        let best = Array.make 7 0 in
        let score mask =
          let seen = ref 0 and total = ref 0 and count = ref 0 in
          for i = 0 to 5 do
            if mask land (1 lsl i) <> 0 then (
              incr count;
              let bit = 1 lsl group.(i) in
              if !seen land bit = 0 then total := !total - price.(group.(i));
              seen := !seen lor bit;
              total := !total + if i = 5 then 2 else gain i)
          done;
          (!count, !total)
        in
        for mask = 1 to 63 do
          let count, value = score mask in
          best.(count) <- max best.(count) value
        done;
        for limit = 1 to 6 do
          best.(limit) <- max best.(limit) best.(limit - 1);
          let fixed = bits mod 3 in
          match Batch.emit_selected ~limit ~fixed ~schedule_cost offers with
          | None -> require (best.(limit) <= fixed) "lost profitable subset"
          | Some (indices, source) ->
              let mask =
                Iarray.fold_left (fun m i -> m lor (1 lsl i)) 0 indices
              in
              let n, value = score mask in
              require
                (n <= limit && n = Iarray.length indices && value > fixed)
                "invalid selection";
              assert_eq ~expected:best.(limit) value;
              let chosen = Iarray.map (Array.get plans) indices in
              assert_eq ~expected:(Batch.emit chosen) (Some source)
        done
      done)
