let cells values = List.map (fun value -> { Term.operand_raw = value }) values

let describe, assert_eq, require, fail =
  Test.(describe, assert_eq, require, fail)

module Rules = Eval_jit.Rules
module Edge = Eval_jit.Edge

let apply, binder, fixture, env, path, prepare =
  Eval_jit_fixture_test.(apply, binder, fixture, env, path, prepare)

let miss p st env =
  let before = (st.Term.depth, st.fuel) in
  (match Eval_jit.interpret p st env with
  | Null -> ()
  | This _ -> fail "expected a miss");
  assert_eq ~expected:before (st.depth, st.fuel)

let run p st env =
  match Eval_jit.interpret p st env with
  | Null -> fail "unexpected miss"
  | This v -> v

let () =
  describe "EvalJIT solved applications" @@ fun it ->
  it "should rebuild a neutral spine and fresh captures from each open input"
    (fun () ->
      let st, _, meta, observed = fixture path in
      let p = prepare st meta observed in
      List.iter
        (fun values ->
          let expected =
            Eval.eval st values
              (Term.App (Term.App (Term.Meta meta, Term.Var 1), Term.Var 0))
          in
          let actual = run p st values in
          assert_eq ~expected actual;
          match actual with
          | Term.VDef
              (_, [ _; _; Term.EApp { Term.operand_raw = Term.VLam (_, c) }; _ ])
            ->
              require (c.env != values) "reused caller binding cells"
          | _ -> fail "unexpected neutral spine")
        [ env; List.rev env ];
      assert_eq ~expected:0 st.depth);
  it "should bound slot calls and reject any non-variable input" (fun () ->
      let plan ?(enabled = true) body =
        let st, _, meta, observed = fixture (fun _ -> body) in
        Eval_jit.prepare ~slot_calls:enabled (Rules.create ()) st ~meta ~arity:2
          ~observed
      in
      let rec chain n x =
        if n = 0 then x else Term.App (Term.Var 1, chain (n - 1) x)
      in
      let call n = chain n (Term.Var 0) in
      assert_eq ~expected:None (plan ~enabled:false (call 1));
      assert_eq ~expected:None (plan (call 0));
      assert_eq ~expected:None (plan (call (Rules.max_arguments + 1)));
      assert_eq ~expected:None (plan (chain 2 (Term.Lam (binder, Term.Var 0))));
      assert_eq ~expected:None (plan (chain 2 (Term.Var 2)));
      assert_eq ~expected:None (plan (Term.App (Term.Var (-1), Term.Var 1)));
      assert_eq ~expected:None (plan (Term.App (Term.Var 2, Term.Var 0)));
      let p = Option.get (plan (call Rules.max_arguments)) in
      assert_eq ~expected:Rules.Apply (Eval_jit.rule p);
      assert_eq ~expected:0 (Iarray.length (Eval_jit.operands p)));
  it "should guard the solution and read live functions without a global"
    (fun () ->
      let st, _, m, o = fixture (fun _ -> Term.App (Term.Var 1, Term.Var 0)) in
      let p = prepare ~slot_calls:true st m o in
      let bare = { st with global_count = 0 } in
      assert_eq
        ~expected:
          (Eval.apply bare (Eval.read_cell st env 1) (Eval.read_cell st env 0))
        (run p bare env);
      miss p st (List.tl env);
      miss p { st with call_inference = Term.Lossy } env;
      st.scope.opening_at <- -1;
      miss p st env;
      st.scope.opening_at <- st.solved;
      st.metas.(m).solution <- None;
      miss p st env);
  it "should close a bounded edge window even with zero fuel and failed guards"
    (fun () ->
      let st, _, meta, o =
        fixture (fun _ -> Term.App (Term.Var 1, Term.Var 0))
      in
      let plan = prepare ~slot_calls:true st meta o in
      let id = Eval.eval st [] (Term.Lam (binder, Term.Var 0)) in
      let same = cells [ id; id ] in
      let st = { st with fuel = 0 } in
      List.iter
        (fun limit -> assert_eq ~expected:None (Edge.create ~limit plan))
        [ min_int; 0; Edge.max_visits + 1; max_int ];
      let sample = Option.get (Edge.create ~limit:3 plan) in
      let select setup =
        Edge.select sample ~windows:2 ~saving_per_hit:7 ~extra_per_miss:4 ~setup
      in
      assert_eq ~expected:false (Edge.record sample st same);
      assert_eq ~expected:None (select 0);
      st.metas.(meta).solution <- None;
      assert_eq ~expected:false (Edge.record sample st same);
      st.metas.(meta).solution <- o;
      assert_eq ~expected:true (Edge.record sample st same);
      assert_eq ~expected:false (Edge.record sample st []);
      assert_eq ~expected:1 (Edge.misses sample);
      assert_eq ~expected:2 (Edge.count sample Read Identity);
      assert_eq ~expected:0 (Edge.repeated sample);
      assert_eq ~expected:(0, 0) (st.depth, st.fuel);
      assert_eq ~expected:None (select 20);
      let version, offer = Option.get (select 19) in
      assert_eq ~expected:1 offer.net;
      assert_eq ~expected:None (Edge.create ~limit:1 version);
      assert_eq ~expected:id (run version st same);
      miss version st [];
      miss version { st with meta_count = meta } same;
      miss version { st with call_inference = Term.Lossy } same;
      st.scope.opening_at <- -1;
      miss version st same;
      st.scope.opening_at <- st.solved;
      st.metas.(meta).solution <- Some id;
      miss version st same);
  it "should count repeated callees and decline unstable continuations"
    (fun () ->
      let st, h, _, plan, _ =
        Eval_jit_fixture_test.make_edge ~nested:true ~capture:0
      in
      let id = Eval.eval st [] (Term.Lam (binder, Term.Var 0)) in
      let capture = Eval.eval st env (Term.Lam (binder, Term.Var 1)) in
      let sample = Option.get (Edge.create ~limit:4 plan) in
      List.iter
        (fun values -> ignore (Edge.record sample st (cells values)))
        [
          [ id; id ];
          [ Term.VDef (h, []); capture ];
          [ id; capture ];
          [ Term.VRigid (1, []); id ];
        ];
      assert_eq ~expected:1 (Edge.repeated sample);
      assert_eq ~expected:1 (Edge.count sample Call Identity);
      assert_eq ~expected:1 (Edge.count sample Extend Capture);
      assert_eq ~expected:1 (Edge.count sample Call Capture);
      assert_eq ~expected:1 (Edge.count sample Extend Identity);
      assert_eq ~expected:None
        (Edge.select sample ~windows:3 ~saving_per_hit:100 ~extra_per_miss:0
           ~setup:0));
  it "should charge different guards separately and share an identical version"
    (fun () ->
      let st, h, _, base, forward =
        Eval_jit_fixture_test.make_edge ~nested:true ~capture:0
      in
      let _, _, _, _, discard =
        Eval_jit_fixture_test.make_edge ~nested:true ~capture:1
      in
      let offer =
        Eval_jit.Admission.estimate ~hits:4 ~misses:0 ~windows:1
          ~saving_per_hit:1 ~extra_per_miss:0 ~setup:0
      in
      let prices = ref 0 in
      let selected, _ =
        Option.get
          (Eval_jit.Batch.emit_selected ~limit:4 ~fixed:0
             ~schedule_cost:(fun _ _ ->
               incr prices;
               1)
             [:
               (base, offer);
               (discard, offer);
               (forward, offer);
               (discard, offer);
             :])
      in
      assert_eq ~expected:[: 0; 1; 2; 3 :] selected;
      assert_eq ~expected:3 !prices;
      let rewriting =
        { Term.no_rewriting with heads = [: h :]; rules = [: [] :] }
      in
      miss forward { st with rewriting } env;
      Eval.with_operand_capture st ~quotation:h ~return:None (fun () ->
          miss forward st env));
  it "should price one slot schedule for different outer functions" (fun () ->
      let make k =
        let st, _, m, o =
          fixture (fun _ -> Term.App (Term.Var k, Term.Var 0))
        in
        prepare ~slot_calls:true st m o
      in
      let offer =
        Eval_jit.Admission.estimate ~hits:2 ~misses:0 ~windows:1
          ~saving_per_hit:3 ~extra_per_miss:0 ~setup:0
      in
      let prices = ref 0 in
      let schedule_cost rule inputs =
        assert_eq ~expected:Rules.Apply rule;
        (match Iarray.get inputs 0 with
        | Eval_jit.Variable 0 -> ()
        | _ -> fail "wrong slot");
        incr prices;
        10
      in
      let chosen, _ =
        Option.get
          (Eval_jit.Batch.emit_selected ~schedule_cost ~fixed:1 ~limit:2
             [: (make 0, offer); (make 1, offer) :])
      in
      assert_eq ~expected:[: 0; 1 :] chosen;
      assert_eq ~expected:1 !prices);
  it "should reject changed evidence before evaluation" (fun () ->
      let st, h, m, observed = fixture path in
      let p = prepare st m observed in
      miss p st [];
      st.globals.(h).sealed <- true;
      miss p st env;
      st.globals.(h).sealed <- false;
      st.globals.(h).definition <- Term.Primitive Term.Level_type;
      miss p st env;
      st.globals.(h).definition <- Term.Axiom;
      st.scope.reading_line <- true;
      miss p st env;
      st.scope.reading_line <- false;
      st.metas.(m).solution <- None;
      miss p st env;
      assert_eq ~expected:None
        (Eval_jit.prepare (Rules.cubical st) st ~meta:m ~arity:2 ~observed));
  it "should decline captures and unsuitable applications" (fun () ->
      let decline ?captured body =
        let st, _, meta, observed = fixture ?captured body in
        assert_eq ~expected:None
          (Eval_jit.prepare (Rules.cubical st) st ~meta ~arity:2 ~observed)
      in
      decline ~captured:env path;
      decline (fun h -> apply h [ Term.Var 0 ]);
      decline (fun h ->
          apply h [ Term.Var 2; Term.Var 1; Term.Var 1; Term.Var 0 ]));
  it "should preserve exhaustion on entry" (fun () ->
      let st, _, m, o = fixture path in
      let p = prepare st m o in
      let full = { st with depth = st.max_depth } in
      Test.raises ~expected:"depth"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (run p full env));
      assert_eq ~expected:st.max_depth full.depth);
  it "should require a native evaluation scope without capturing or rewriting"
    (fun () ->
      let st, h, m, o = fixture path in
      let p = prepare st m o in
      miss p { st with evaluation = Term.Uncached } env;
      miss p { st with evaluation = Term.evaluation_cache Term.Cached } env;
      miss p { st with call_inference = Term.Lossy } env;
      let rewriting =
        { Term.no_rewriting with heads = [: h :]; rules = [: [] :] }
      in
      miss p { st with rewriting } env;
      Eval.with_operand_capture st ~quotation:h ~return:None (fun () ->
          miss p st env);
      miss p { st with meta_count = m } env;
      miss p { st with global_count = h } env;
      st.scope.opening_at <- st.solved - 1;
      miss p st env);
  it "should keep prior source and guards independent of unrelated rules"
    (fun () ->
      let st, _, meta, observed = fixture path in
      let rules = Rules.cubical st in
      let get () =
        Option.get (Eval_jit.prepare rules st ~meta ~observed ~arity:2)
      in
      let original = get () in
      let source = Eval_jit.emit original in
      let expected = run original st env in
      for head = 0 to Rules.max_head do
        ignore (Rules.register rules ~head ~arguments:8 Rules.Neutral)
      done;
      let next = get () in
      assert_eq ~expected:source (Eval_jit.emit next);
      assert_eq ~expected:(Eval_jit.operands original) (Eval_jit.operands next);
      assert_eq ~expected (run original st env);
      assert_eq ~expected (run next st env));
  it "should recheck the installed head for each candidate" (fun () ->
      let st, h, meta, observed =
        fixture ~definition:(Term.Primitive Term.Interval_type) path
      in
      let try_rule rule =
        let rules = Rules.create () in
        assert_eq ~expected:Rules.Added
          (Rules.register rules ~head:h ~arguments:4 rule);
        assert_eq ~expected:None
          (Eval_jit.prepare rules st ~meta ~observed ~arity:2)
      in
      try_rule Rules.Neutral;
      try_rule Rules.Transport);
  it "should decline shared binary applications and special ternary evaluation"
    (fun () ->
      let reject arity f =
        let st, h, meta, observed = fixture f in
        let rules = Rules.create () in
        ignore (Rules.register rules ~head:h ~arguments:arity Rules.Neutral);
        assert_eq ~expected:None
          (Eval_jit.prepare rules st ~meta ~observed ~arity:2)
      in
      let shared = Term.App (Term.Var 1, Term.Var 0) in
      reject 2 (fun h -> apply h [ shared; shared ]);
      reject 3 (fun h -> apply h [ Term.Var 0; Term.Var 1; shared ]));
  it "should preserve transport endpoints, blockers and the cost of failure"
    (fun () ->
      let names : Term.kan_names =
        { interval = 0; endpoints = Term.no_faces.endpoints; negation = 0 }
      in
      let definition = Term.Primitive (Term.Kan (Term.Transport, names)) in
      let st, h, meta, o =
        fixture ~definition (fun k ->
            apply k [ Term.Var 0; Term.Var 0; Term.Var 1; Term.Var 0 ])
      in
      st.faces <- { st.faces with path = -1; transport = h };
      let p = prepare st meta o in
      let one =
        Term.add_global st ~name:"one" ~type_:(Term.Def Term.level_zero)
          ~type_value:Term.zero_level (Term.Primitive Term.Interval_one)
      in
      let base = Term.VRigid (3, []) in
      let waiting = Term.fresh_meta st in
      let compare face =
        let values = [ base; face ] in
        let measure f =
          let initial = { st with fuel = 1 } in
          let result = f initial in
          assert_eq ~expected:0 initial.depth;
          assert_eq ~expected:0 initial.fuel;
          result
        in
        let expected =
          measure (fun s ->
              Eval.eval s (cells values)
                (Term.App (Term.App (Term.Meta meta, Term.Var 1), Term.Var 0)))
        in
        let got = measure (fun s -> run p s (cells values)) in
        assert_eq ~expected got;
        got
      in
      require (compare (Term.VDef (one, [])) == base) "lost the base at one";
      (match compare (Term.VFlex (waiting, [])) with
      | Term.VBlocked (id, _, blocker) when id = h && blocker = waiting -> ()
      | _ -> fail "lost the neutral blocker");
      let budget = { st with fuel = 0 } in
      Test.raises ~expected:"steps"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (run p budget env));
      assert_eq ~expected:1 budget.depth);
  it
    "should evaluate residual operands from right to left before building the \
     spine" (fun () ->
      let broken = Term.App (Term.Var 8, Term.Var 0) in
      let st, _, meta, o =
        fixture (fun h ->
            apply h
              [
                broken; Term.Var 0; Term.Var 0; Term.App (Term.Var 1, Term.Var 0);
              ])
      in
      let p = prepare st meta o in
      let identity = Eval.eval st [] (Term.Lam (binder, Term.Var 0)) in
      let values = [ Term.VRigid (0, []); identity ] in
      let exercise f =
        let st = { st with depth = st.max_depth - 1 } in
        Test.raises
          ~expected:"last argument exceeds depth before the first is evaluated"
          ~matches:(function
            | Term.Resource_exhausted Term.Depth -> true | _ -> false)
          (fun () -> ignore (f st))
      in
      exercise (fun s ->
          Eval.eval s (cells values)
            (Term.App (Term.App (Term.Meta meta, Term.Var 1), Term.Var 0)));
      exercise (fun s -> run p s (cells values)));
  it "should share code across heads and keep each residual operand and guard"
    (fun () ->
      let st, h, m, o = fixture path in
      let first = prepare st m o in
      let add make =
        let head =
          Term.add_global st ~name:"other" ~type_:(Term.Def Term.level_zero)
            ~type_value:Term.zero_level Term.Axiom
        in
        st.faces <- { st.faces with path = head };
        let meta = Term.fresh_meta st in
        let solution =
          Some
            (Eval.eval st [] (Term.Lam (binder, Term.Lam (binder, make head))))
        in
        st.metas.(meta).solution <- solution;
        (head, prepare st meta solution)
      in
      let other, second =
        add (fun k ->
            apply k
              [
                Term.Var 1;
                Term.Lam (binder, Term.Var 0);
                Term.Var 0;
                Term.Var 1;
              ])
      in
      let _, third =
        add (fun k ->
            apply k
              [
                Term.Var 0;
                Term.Lam (binder, Term.Var 2);
                Term.Var 0;
                Term.Var 1;
              ])
      in
      let source =
        Option.get (Eval_jit.Batch.emit [: first; third; second :])
      in
      require
        (String.ends_with ~suffix:"[: f1; f0; f1; :]" source)
        "lost site order or merged different variable reads";
      let run p head body =
        let code actual values id terms =
          require (actual == st && values == env) "wrong call environment";
          assert_eq ~expected:head id;
          assert_eq ~expected:[: Term.Lam (binder, Term.Var body) :] terms;
          Term.zero_level
        in
        match Eval_jit.Batch.run p code st env with
        | This _ -> ()
        | Null -> fail "unexpected batch miss"
      in
      run first h 2;
      st.metas.(m).solution <- None;
      let unexpected _ _ _ _ = fail "entered stale code" in
      (match Eval_jit.Batch.run first unexpected st env with
      | Null -> ()
      | This _ -> fail "expected stale miss");
      run second other 0);
  it "should keep different actions with identical operands separate" (fun () ->
      let names : Term.kan_names =
        { interval = 0; endpoints = Term.no_faces.endpoints; negation = 0 }
      in
      let st, h, m, o = fixture path in
      let neutral = prepare st m o in
      st.globals.(h).definition <-
        Term.Primitive (Term.Kan (Term.Transport, names));
      st.faces <- { st.faces with path = -1; transport = h };
      let transport = prepare st m o in
      let source = Option.get (Eval_jit.Batch.emit [: neutral; transport :]) in
      require
        (String.ends_with ~suffix:"[: f0; f1; :]" source)
        "mixed neutral and primitive actions");
  it "should bound the site table before generating any batch" (fun () ->
      let st, _, m, o = fixture path in
      let p = prepare st m o in
      let module Batch = Eval_jit.Batch in
      let many n = Batch.emit (Iarray.init n (fun _ -> p)) in
      assert_eq ~expected:None (many 0);
      require (Option.is_some (many Batch.max_sites)) "rejected full table";
      assert_eq ~expected:None (many (Batch.max_sites + 1)));
  it "should emit only the selected plans with their original positions"
    (fun () ->
      let module Batch = Eval_jit.Batch in
      let plan f =
        let st, _, m, o = fixture f in
        prepare st m o
      in
      let a = plan path in
      let b =
        plan (fun k ->
            apply k [ Term.Var 0; Term.Var 1; Term.Var 1; Term.Var 0 ])
      in
      let price hits =
        Eval_jit.Admission.estimate ~hits ~misses:0 ~windows:10
          ~saving_per_hit:1 ~extra_per_miss:1 ~setup:10
      in
      let candidates = [: (b, price 1); (a, price 3); (b, price 2) :] in
      let emit = Batch.emit_selected ~limit:1 in
      assert_eq ~expected:None (emit ~fixed:20 candidates);
      let sites, source = Option.get (emit ~fixed:19 candidates) in
      assert_eq ~expected:[: 1 :] sites;
      assert_eq ~expected:(Batch.emit [: a :]) (Some source);
      assert_eq ~expected:None
        (emit ~fixed:0
           (Iarray.init (Batch.max_sites + 1) (fun _ -> (a, price 3)))))
