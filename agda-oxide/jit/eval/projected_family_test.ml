let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

module Family = Eval_jit.Projected_family
module Trial = Family.Trial
module R = Eval_jit.Admission.Residual
module S = R.Sample
module Sampled = Family.Sampled
module Indexed = Family.Indexed

let relation = Unify.same_projected_relation_under
let binder = Term.explicit "i"
let rigid i = Term.VRigid (i, [])
let cell operand_raw = { Term.operand_raw }
let fresh = rigid 4

let setup ?(eval_mode = Term.Native) () =
  let st = Term.create ~eval_mode () in
  let type_ = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
  let id =
    Term.add_global st ~name:"D" ~type_ ~type_value:Term.set_zero
      (Term.Datatype
         {
           parameters = 4;
           indices = 0;
           constructors = [||];
           record = false;
           eta = false;
           projections = [||];
           transport_parameters = [||];
           irrelevant = [||];
           positive = [||];
           defined = true;
         })
  in
  (st, id)

(* Insert optional unused bindings before and between the receiver and
   parameter. The relation also reads a capture below both binders. *)
let closure ?(offset = 0) ?(gap = 0) ?(field = 0) ?(receiver = 2)
    ?(parameter = 1) ?(capture = 3) ?(point = false) id =
  let env =
    List.init offset (fun _ -> cell (rigid 0))
    @ [ cell (rigid receiver) ]
    @ List.init gap (fun _ -> cell (rigid 0))
    @ [ cell (rigid parameter); cell (rigid capture) ]
  in
  let var i = Term.Var (offset + i) in
  let head = Term.Proj (Term.Proj (var 2, 0, 11), 1, 12) in
  let argument = if point then Term.Var 1 else var (4 + gap) in
  let relation = Term.App (Term.App (head, Term.Var 0), argument) in
  let body =
    List.fold_left
      (fun f x -> Term.App (f, x))
      (Term.Def id)
      [
        var (2 + gap);
        var (2 + gap);
        Term.Proj (var 1, field, 11);
        Term.Lam (binder, relation);
      ]
  in
  { Term.env; body }

let read t st left right (compare @ local) =
  Family.read t st ~fresh ~left ~right ~relation ~compare

let train st (mode @ local) input =
  let t = Family.create () in
  for _ = 1 to Family.required do
    assert_eq ~expected:false (Family.ready t);
    assert_eq ~expected:Family.Ordinary
      (read t st input input (Unify.unify st mode 5))
  done;
  assert_eq ~expected:true (Family.ready t);
  t

let () =
  describe "EvalJIT projected families" @@ fun it ->
  it "should keep a repeatable residual saving and still guard every read"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and input = closure id in
      let price =
        Option.get
          (R.price ~width:16 ~saving_per_hit:2 ~extra_per_miss:1 ~setup:0)
      in
      let trial = Trial.create price in
      let run left right =
        Trial.read trial st ~fresh ~left ~right ~relation
          ~compare:(Unify.unify st mode 5) [@nontail]
      in
      let before = st.fuel in
      for i = 1 to 32 do
        let expected =
          if i <= Family.required then Family.Ordinary else Family.Fused
        in
        assert_eq ~expected (run input input);
        assert_eq ~expected:R.Observe (Trial.decision trial)
      done;
      assert_eq ~expected:Family.Fused (run input input);
      assert_eq ~expected:R.Keep (Trial.decision trial);
      assert_eq ~expected:(before - 33) st.fuel;
      let other = closure ~receiver:0 id in
      assert_eq ~expected:Family.Ordinary (run other other);
      match run input (closure ~capture:0 id) with
      | exception Term.Mismatch -> ()
      | _ -> fail "accepted a changed relation after adoption");
  it "should drop sparse work even when every attempted hot guard succeeds"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and input = closure id in
      let price =
        Option.get
          (R.price ~width:16 ~saving_per_hit:2 ~extra_per_miss:1 ~setup:0)
      in
      let trial = Trial.create price in
      let run t =
        Trial.read t st ~fresh ~left:input ~right:input ~relation
          ~compare:(Unify.unify st mode 5) [@nontail]
      in
      for _ = 1 to 8 do
        assert_eq ~expected:Family.Ordinary (run trial)
      done;
      for _ = 1 to 4 do
        Trial.skip trial;
        assert_eq ~expected:Family.Fused (run trial)
      done;
      assert_eq ~expected:Family.Ordinary (run trial);
      assert_eq ~expected:R.Drop (Trial.decision trial);
      for _ = 1 to 32 do
        assert_eq ~expected:Family.Ordinary (run trial)
      done;
      let replacement = Trial.create price in
      assert_eq ~expected:R.Observe (Trial.decision replacement);
      assert_eq ~expected:Family.Ordinary (run replacement));
  it "should leave a resumed conversion uncredited even if it returns normally"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and input = closure id in
      let price =
        Option.get
          (R.price ~width:16 ~saving_per_hit:1 ~extra_per_miss:0 ~setup:0)
      in
      let trial = Trial.create price in
      let run left (compare @ local) =
        Trial.read trial st ~fresh ~left ~right:input ~relation ~compare
      in
      for _ = 1 to 8 do
        assert_eq ~expected:Family.Ordinary (run input (Unify.unify st mode 5))
      done;
      let left = { Term.body = Term.Var 0; env = [] } in
      for _ = 1 to 8 do
        assert_eq ~expected:Family.Resumed
          (run left (fun x _ -> assert_eq ~expected:fresh x))
      done;
      Trial.skip trial;
      assert_eq ~expected:R.Drop (Trial.decision trial));
  it "should keep sampling the same guarded profile after local rejection"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and input = closure id in
      let price =
        Option.get
          (R.price ~width:8 ~saving_per_hit:2 ~extra_per_miss:1 ~setup:0)
      in
      let stream = Option.get (S.create ~stride:4 ~seed:3) in
      let sampled = Sampled.create stream ~trial:(Some price) in
      let before = st.fuel in
      let run t =
        let k = Sampled.enter t in
        let outcome =
          Sampled.read t k st ~fresh ~left:input ~right:input ~relation
            ~compare:(Unify.unify st mode 5)
        in
        #(k, outcome)
      in
      for i = 1 to 64 do
        let #(k, outcome) = run sampled in
        let hot = i > Family.required in
        assert_eq
          ~expected:(if hot then R.Drop else R.Observe)
          (Sampled.decision sampled);
        assert_eq ~expected:((not hot) || S.due k.#probe) k.#attempt;
        let expected =
          if hot && S.due k.#probe then Family.Fused else Family.Ordinary
        in
        assert_eq ~expected outcome
      done;
      assert_eq ~expected:(before - 64) st.fuel;
      let restarted = Sampled.create stream ~trial:None in
      let #(_, outcome) = run restarted in
      assert_eq ~expected:Family.Ordinary outcome;
      let r = S.review price stream in
      assert_eq ~expected:(2, 65, 16, 14)
        (r.starts, r.reached, r.probes, r.credited));
  it "should share each fusion with a live trial and count rejected dispatches"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and input = closure id in
      let price =
        Option.get
          (R.price ~width:16 ~saving_per_hit:2 ~extra_per_miss:1 ~setup:0)
      in
      let stream = Option.get (S.create ~stride:4 ~seed:0) in
      let sampled = Sampled.create stream ~trial:(Some price) in
      let before = st.fuel in
      for i = 1 to 40 do
        let k = Sampled.enter sampled in
        assert_eq ~expected:true k.#attempt;
        let expected =
          if i <= Family.required then Family.Ordinary else Family.Fused
        in
        assert_eq ~expected
          (Sampled.read sampled k st ~fresh ~left:input ~right:input ~relation
             ~compare:(Unify.unify st mode 5))
      done;
      assert_eq ~expected:(before - 40) st.fuel;
      assert_eq ~expected:R.Keep (Sampled.decision sampled);
      for _ = 1 to 8 do
        let _ = Sampled.enter sampled in
        ()
      done;
      let r = S.review price stream in
      assert_eq ~expected:(48, 12, 8) (r.reached, r.probes, r.credited));
  it "should train a withheld profile and never replay or credit a fallback"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and input = closure id in
      let price =
        Option.get
          (R.price ~width:4 ~saving_per_hit:1 ~extra_per_miss:0 ~setup:0)
      in
      let stream = Option.get (S.create ~stride:1 ~seed:0) in
      let sampled = Sampled.create stream ~trial:None in
      let run right (compare @ local) =
        Sampled.read sampled (Sampled.enter sampled) st ~fresh ~left:input
          ~right ~relation ~compare
      in
      for _ = 1 to Family.required do
        assert_eq ~expected:Family.Ordinary (run input (Unify.unify st mode 5))
      done;
      let calls = ref 0 in
      let changed = closure ~capture:0 id in
      assert_eq ~expected:Family.Resumed (run changed (fun _ _ -> incr calls));
      assert_eq ~expected:0 (S.review price stream).credited;
      (match
         run changed (fun _ _ ->
             incr calls;
             raise Term.Mismatch)
       with
      | exception Term.Mismatch -> ()
      | _ -> fail "recovered from a failed comparison");
      assert_eq ~expected:2 !calls);
  it "should index ordered families by the live receiver offset" (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st in
      let price =
        Option.get
          (R.price ~width:32 ~saving_per_hit:5 ~extra_per_miss:1 ~setup:0)
      in
      let history = Option.get (Indexed.history ~stride:1 ~seed:0) in
      let group = Indexed.start history in
      let run group input =
        Indexed.read group st ~active:true ~fresh ~left:input ~right:input
          ~relation ~compare:(Unify.unify st mode 5) [@nontail]
      in
      let a = closure id and b = closure ~offset:4 id in
      let slot right =
        match Indexed.slot right with This i -> Some i | Null -> None
      in
      assert_eq ~expected:(Some 0) (slot a);
      assert_eq ~expected:(Some 4) (slot b);
      let edge = closure ~offset:(Indexed.slots - 1) id in
      assert_eq ~expected:(Some (Indexed.slots - 1)) (slot edge);
      let far = closure ~offset:Indexed.slots id in
      assert_eq ~expected:None (slot far);
      let initial = st.fuel in
      Unify.unify st mode 5
        (Eval.instantiate st far fresh)
        (Eval.instantiate st far fresh);
      let before = st.fuel in
      let far_steps = initial - before in
      for _ = 1 to Family.required do
        assert_eq ~expected:Family.Ordinary (run group a);
        assert_eq ~expected:Family.Ordinary (run group b)
      done;
      assert_eq ~expected:Family.Fused (run group a);
      assert_eq ~expected:Family.Fused (run group b);
      assert_eq ~expected:Family.Ordinary (run group far);
      Indexed.skip group;
      assert_eq ~expected:Family.Ordinary (run (Indexed.start history) a);
      let n = (2 * Family.required) + 4 in
      assert_eq ~expected:(before - (n - 1) - far_steps) st.fuel;
      let counts slot =
        let r = Indexed.review price history ~slot in
        (r.starts, r.reached, r.credited)
      in
      assert_eq ~expected:(2, n + 1, 1) (counts 0);
      assert_eq ~expected:(2, n, 0) (counts 1);
      assert_eq ~expected:(2, n, 1) (counts 4);
      assert_eq ~expected:(2, n - 1, 0) (counts (Indexed.slots - 1));
      let r = Indexed.review_group price history in
      assert_eq ~expected:(2, n + 1, 2) (r.starts, r.reached, r.credited));
  it
    "should probe a withheld slot and propagate a failed indexed comparison \
     once" (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and input = closure id in
      let history = Option.get (Indexed.history ~stride:4 ~seed:0) in
      let group = Indexed.start history in
      let run active right (compare @ local) =
        Indexed.read group st ~active ~fresh ~left:input ~right ~relation
          ~compare
      in
      let fusions = ref 0 in
      for _ = 1 to 40 do
        if run false input (Unify.unify st mode 5) = Family.Fused then
          incr fusions
      done;
      assert_eq ~expected:8 !fusions;
      let calls = ref 0 in
      (match
         run true (closure ~capture:0 id) (fun _ _ ->
             incr calls;
             raise Term.Mismatch)
       with
      | exception Term.Mismatch -> ()
      | _ -> fail "indexed conversion hid a changed capture");
      assert_eq ~expected:1 !calls);
  it "should charge exactly the original step and preserve replay" (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st in
      let input = closure id in
      let before = st.fuel in
      let t = train st mode input in
      assert_eq ~expected:Family.required (before - st.fuel);
      assert_eq ~expected:false (Unify.can_solve mode);
      st.depth <- st.max_depth - 1;
      st.fuel <- 1;
      assert_eq ~expected:Family.Fused
        (read t st input (closure id) (fun _ _ -> fail "repeated conversion"));
      assert_eq ~expected:0 st.fuel;
      assert_eq ~expected:(st.max_depth - 1) st.depth;
      match mode with
      | Unify.Inspect { replay = true; _ } -> ()
      | _ -> fail "lost solving request");
  it "should train one version in both directions and keep argument order"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and t = Family.create () in
      let family = closure ~offset:4 ~gap:2 ~point:true id in
      let value = Eval.instantiate st (closure ~capture:4 id) fresh in
      let saved = { Term.body = Term.Var 1; env = [ cell value ] } in
      let select left right =
        match Family.select ~left ~right with
        | This side -> Some side
        | Null -> None
      in
      assert_eq ~expected:None (select saved saved);
      assert_eq ~expected:(Some Family.Right) (select family family);
      let run ?(fresh = fresh) side =
        let left, right =
          match side with
          | Family.Left -> (family, saved)
          | Family.Right -> (saved, family)
        in
        assert_eq ~expected:(Some side) (select left right);
        Family.read_on side t st ~fresh ~left ~right ~relation
          ~compare:(Unify.unify st mode 5) [@nontail]
      in
      let before = st.fuel in
      for i = 1 to Family.required do
        assert_eq ~expected:Family.Ordinary
          (run (if i mod 2 = 0 then Family.Left else Family.Right))
      done;
      assert_eq ~expected:true (Family.ready t);
      st.depth <- st.max_depth - 1;
      assert_eq ~expected:Family.Fused (run Family.Left);
      assert_eq ~expected:Family.Fused (run Family.Right);
      assert_eq ~expected:(st.max_depth - 1) st.depth;
      assert_eq ~expected:(before - Family.required - 2) st.fuel;
      st.depth <- 0;
      match run ~fresh:(rigid 3) Family.Right with
      | exception Term.Mismatch -> ()
      | _ -> fail "reused the previous point");
  it "should restore a changed left family and compare the original right once"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and input = closure id in
      let t = train st mode input in
      let left = closure ~gap:1 ~capture:0 id in
      let expected = Eval.instantiate st left fresh in
      let value = Eval.instantiate st input fresh in
      let right = { Term.body = Term.Var 1; env = [ cell value ] } in
      let relation_calls = ref 0 and comparisons = ref 0 in
      let relation st ~deferred_left r ~body ~env ~fresh ~receiver =
        let #(slot, operand) = receiver in
        assert_eq ~expected:true deferred_left;
        assert_eq ~expected:true (env == left.env);
        assert_eq ~expected:2 slot;
        assert_eq ~expected:true (operand == (Term.lookup env 0).operand_raw);
        incr relation_calls;
        (match value with
        | Term.VDef (_, Term.EApp { operand_raw = Term.VLam (_, live) } :: _) ->
            assert_eq ~expected:true (r == live)
        | _ -> fail "expected a live relation");
        Unify.same_projected_relation_under st ~deferred_left r ~body ~env
          ~fresh ~receiver
      in
      let compare x y =
        incr comparisons;
        assert_eq ~expected x;
        assert_eq ~expected:true (y == value);
        Unify.unify st mode 5 x y
      in
      (match
         Family.read_on Family.Left t st ~fresh ~left ~right ~relation ~compare
       with
      | exception Term.Mismatch -> ()
      | _ -> fail "accepted a different left capture");
      assert_eq ~expected:1 !relation_calls;
      assert_eq ~expected:1 !comparisons);
  it "should check the full slot range and live inputs after selection"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and input = closure id in
      let t = train st mode input in
      let run left right =
        Family.read_on Family.Left t st ~fresh ~left ~right ~relation
          ~compare:(Unify.unify st mode 5) [@nontail]
      in
      let miss arg = assert_eq ~expected:Family.Ordinary (run arg arg) in
      miss { Term.body = Term.Var 0; env = [] };
      miss (closure ~gap:3 ~receiver:0 id);
      miss (closure ~gap:3 ~parameter:0 id);
      miss (closure ~gap:31 id);
      let far = closure ~gap:30 id in
      assert_eq ~expected:Family.Resumed (run far far);
      let missing = { far with env = [ cell (rigid 2) ] } in
      match run missing input with
      | exception Term.Internal "unbound variable" -> ()
      | _ -> fail "accepted a missing parameter");
  it "should propagate a failed right opening and exhausted left conversion"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st and input = closure id in
      let t = train st mode input in
      let run right =
        Family.read_on Family.Left t st ~fresh ~left:input ~right ~relation
          ~compare:(Unify.unify st mode 5) [@nontail]
      in
      st.fuel <- 0;
      (match run input with
      | exception Term.Resource_exhausted Term.Steps -> ()
      | _ -> fail "skipped exhausted conversion");
      let depth = st.depth in
      (match run { Term.body = Term.Var 1; env = [] } with
      | exception Term.Internal "unbound variable" -> ()
      | _ -> fail "replaced a failed right opening");
      assert_eq ~expected:(depth + 1) st.depth;
      assert_eq ~expected:0 st.fuel);
  it "should recheck the live slots, field, and slot bound" (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st in
      let input = closure id in
      let t = train st mode input in
      let compare x y = Unify.unify st mode 5 x y in
      let miss arg =
        assert_eq ~expected:Family.Ordinary (read t st arg arg compare)
      in
      miss (closure ~parameter:0 id);
      miss (closure ~receiver:3 id);
      miss (closure ~field:1 id);
      miss (closure ~offset:31 id);
      let other = closure ~offset:4 id in
      assert_eq ~expected:Family.Fused (read t st input other compare);
      let far = closure ~offset:30 id in
      assert_eq ~expected:Family.Resumed (read t st far far compare));
  it "should resume with the exact current family after opening the left"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st in
      let input = closure id in
      let t = train st mode input in
      let right = closure ~capture:0 id in
      let original = Eval.instantiate st right fresh in
      let calls = ref 0 in
      let compare x y =
        incr calls;
        assert_eq ~expected:original y;
        Unify.unify st mode 5 x y
      in
      (match read t st input right compare with
      | exception Term.Mismatch -> ()
      | _ -> fail "accepted a different captured variable");
      assert_eq ~expected:1 !calls);
  it "should resume a non-datatype left result without repeating evaluation"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st in
      let input = closure id in
      let t = train st mode input in
      let left = { Term.body = Term.Var 1; env = [ cell (rigid 0) ] } in
      let expected = Eval.instantiate st input fresh in
      let compare x y =
        assert_eq ~expected:(rigid 0) x;
        assert_eq ~expected y;
        assert_eq ~expected:false (Unify.can_solve mode);
        Term.tick st
      in
      let before = st.fuel in
      assert_eq ~expected:Family.Resumed (read t st left input compare);
      assert_eq ~expected:(before - 1) st.fuel;
      match mode with
      | Unify.Inspect { replay = true; _ } -> ()
      | _ -> fail "lost the resumed conversion's request");
  it "should reject an unbound right slot before opening the left" (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st in
      let input = closure id in
      let t = train st mode input in
      let right = { input with Term.env = [] } in
      let left = { Term.body = Term.Var 0; env = [] } in
      let before = st.fuel in
      (match read t st left right (Unify.unify st mode 5) with
      | exception Term.Internal "unbound variable" -> ()
      | _ -> fail "accepted a missing input");
      assert_eq ~expected:before st.fuel);
  it "should spend the window on attempts and never train on failure" (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st in
      let t = Family.create () and input = closure id in
      for i = 1 to Family.window do
        let compare x y =
          Unify.unify st mode 5 x y;
          if i mod 2 = 0 then raise Term.Mismatch else Term.tick st
        in
        match read t st input input compare with
        | exception Term.Mismatch when i mod 2 = 0 -> ()
        | Family.Ordinary when i mod 2 = 1 -> ()
        | _ -> fail "accepted a failed or expensive observation"
      done;
      for _ = 1 to Family.required do
        ignore (read t st input input (Unify.unify st mode 5))
      done;
      assert_eq ~expected:false (Family.ready t));
  it "should bound observations before entering a nested read" (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st in
      let input = closure id and t = Family.create () in
      let rec nested n _ _ =
        if n = 0 then
          for _ = 1 to Family.required do
            ignore (read t st input input (Unify.unify st mode 5))
          done
        else ignore (read t st input input (nested (n - 1)))
      in
      ignore (read t st input input (nested (Family.window - 1)));
      assert_eq ~expected:false (Family.ready t));
  it "should leave exhausted openings and conversions to the evaluator"
    (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st in
      let input = closure id in
      let t = train st mode input in
      let run () = ignore (read t st input input (Unify.unify st mode 5)) in
      st.fuel <- 0;
      (match run () with
      | exception Term.Resource_exhausted Term.Steps -> ()
      | _ -> fail "missed exhausted fuel");
      st.depth <- st.max_depth;
      (match run () with
      | exception Term.Resource_exhausted Term.Depth -> ()
      | _ -> fail "entered a closure at the depth limit");
      assert_eq ~expected:0 st.fuel);
  it "should respect live opening guards and the datatype definition" (fun () ->
      let st, id = setup () in
      Eval.with_record_lines st @@ fun () ->
      let mode = Unify.inspect st in
      let input = closure id in
      let t = train st mode input in
      let miss () =
        let expected = Eval.instantiate st input fresh in
        let compare x y =
          assert_eq ~expected x;
          assert_eq ~expected y
        in
        assert_eq ~expected:Family.Ordinary (read t st input input compare)
      in
      st.scope.reading_line <- true;
      miss ();
      st.scope.reading_line <- false;
      let rule =
        Term.add_rewrite_rule st
          {
            proof = id;
            head = id;
            uninvertible = false;
            patterns = List.init 4 (fun i -> Term.Rewrite_variable i);
            arity = 4;
            variables = 4;
            rhs = Term.Var 1;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      miss ();
      Term.activate_rewrite_rules st [];
      st.operand_capture <-
        Some
          {
            quotation = 0;
            omega_quotation = None;
            return = None;
            operands = [||];
            next_operand = 0;
          };
      miss ();
      st.operand_capture <- None;
      st.call_inference <- Term.Lossy;
      miss ();
      st.call_inference <- Term.Unique;
      st.demand_depth <- 1;
      miss ();
      st.demand_depth <- 0;
      st.globals.(id).sealed <- true;
      miss ();
      st.globals.(id).sealed <- false;
      st.solved <- st.solved + 1;
      miss ());
  it "should observe only the native evaluator" (fun () ->
      List.iter
        (fun eval_mode ->
          let st, id = setup ~eval_mode () in
          Eval.with_record_lines st @@ fun () ->
          let mode = Unify.inspect st in
          let input = closure id and t = Family.create () in
          for _ = 1 to Family.window do
            ignore (read t st input input (Unify.unify st mode 5))
          done;
          assert_eq ~expected:false (Family.ready t))
        [ Term.Reference; Term.Cached; Term.Projection ])
