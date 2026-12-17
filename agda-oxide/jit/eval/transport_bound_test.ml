let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

module Bound = Eval_jit.Transport_bound

let cell operand_raw = { Term.operand_raw }
let rigid i = Term.VRigid (i, [])
let binder = Term.explicit "i"

let line ?(b = binder) body args =
  Term.VLam (b, { body; env = List.map cell args })

let fixture () =
  let st = Term.create ~eval_mode:Term.Native () in
  st.scope.opening_at <- st.solved;
  st.scope.bounds_at <- st.solved;
  st.solved <- st.solved + 1;
  (st, Bound.create st)

let wide n = Term.VRigid (0, List.init n (fun i -> Term.EApp (cell (rigid i))))

let walk st value () =
  let bound = Eval.transport_bound st value in
  #(bound, st.Term.depth + 8)

let observe t st value = Bound.observe t st value ~walk:(walk st value)

let miss t (st : Term.t) v =
  let before = (st.fuel, st.depth) in
  (match Bound.run t st v with Null -> () | This _ -> fail "expected a miss");
  assert_eq ~expected:before (st.fuel, st.depth)

let compare t (st : Term.t) v =
  let start = st.fuel and depth = st.depth in
  let expected = Eval.transport_bound st v in
  let fuel = st.fuel in
  st.fuel <- start;
  (match Bound.run t st v with
  | This actual -> assert_eq ~expected actual
  | Null -> fail "expected a specialized bound");
  assert_eq ~expected:(fuel, depth) (st.fuel, st.depth)

let () =
  describe "Private transport bound walks" @@ fun it ->
  it "should skip unused captures and preserve the disabled table" (fun () ->
      let st, t = fixture () in
      let saved = Some (Array.make 256 (rigid 0), Array.make 256 99) in
      st.scope.bounds <- saved;
      let body = Term.Var 2 and arg = wide Bound.min_ticks in
      let first = line body [ rigid 4000; arg ] in
      miss t st first;
      assert_eq ~expected:Bound.min_ticks (observe t st first);
      compare t st (line body [ rigid 5000; arg ]);
      miss t st (line body [ arg; rigid 5000 ]);
      miss t st (line body [ arg ]);
      assert_eq ~expected:true (st.scope.bounds == saved));
  it "should match a rebuilt first live closure and guard all later captures"
    (fun () ->
      let st, t = fixture () in
      let a = wide 300 and z = rigid 450 in
      let inner = Term.Var 2 and outer = Term.App (Term.Var 2, Term.Var 3) in
      let build i arg tail =
        line outer [ rigid 900; line inner [ rigid i; arg ]; tail ]
      in
      assert_eq ~expected:451 (observe t st (build 800 a z));
      compare t st (build 810 a z);
      miss t st (build 810 (wide 300) z);
      miss t st (build 810 a (rigid 400)));
  it "should guard the identity suffix even when every value is reused"
    (fun () ->
      let env = Eval.Identity_environment.make 4 in
      let copy = List.map Fun.id env in
      let prefix = cell (wide 300) in
      let body = Term.App (Term.Var 1, Term.App (Term.Var 2, Term.Var 4)) in
      let make tail = Term.VLam (binder, { Term.body; env = prefix :: tail }) in
      let check saved other =
        let st, t = fixture () in
        let before = st.fuel in
        ignore (observe t st (make saved));
        let cost = before - st.fuel in
        compare t st (make saved);
        miss t st (make other);
        cost
      in
      let short = check env copy in
      assert_eq ~expected:(short + 1) (check copy env));
  it "should guard a skipped prefix inside a rebuilt leading closure" (fun () ->
      let st, t = fixture () in
      let env = Eval.Identity_environment.make 5 in
      let inner = Term.App (Term.Var 2, Term.Var 4) in
      let outer = Term.App (Term.Var 1, Term.Var 2) and arg = wide 300 in
      let make env =
        line outer [ Term.VLam (binder, { Term.body = inner; env }); arg ]
      in
      ignore (observe t st (make env));
      compare t st (make (cell (rigid 77) :: List.tl env));
      miss t st (make (List.map Fun.id env)));
  it "should preserve aliasing once the private table starts" (fun () ->
      let st, t = fixture () in
      let body = Term.App (Term.App (Term.Var 1, Term.Var 2), Term.Var 3) in
      let prefix = wide 300 and shared = wide 8 in
      let build last = line body [ prefix; shared; last ] in
      let before = st.fuel in
      let bound = observe t st (build shared) in
      let cost = before - st.fuel in
      compare t st (build shared);
      let separate = build (wide 8) in
      miss t st separate;
      let before = st.fuel in
      assert_eq ~expected:bound (Eval.transport_bound st separate);
      assert_eq ~expected:(cost + 8) (before - st.fuel));
  it "should evict old observations even when every body collides" (fun () ->
      let st, t = fixture () in
      let body = Term.Var 1 in
      let values =
        Array.init (Bound.capacity + 1) (fun i ->
            line body [ wide (Bound.min_ticks + i) ])
      in
      Array.iter (fun v -> ignore (observe t st v)) values;
      miss t st values.(0);
      compare t st values.(Bound.capacity));
  it "should guard each spine operand and reject projections" (fun () ->
      let st, t = fixture () in
      let a = wide 300 and b = rigid 0 and c = rigid 1 and body = Term.Var 1 in
      let app x = Term.EApp (cell x) in
      let build id spine = line body [ Term.VDef (id, spine) ] in
      let current () = build Term.erased [ app a; app b; app c ] in
      ignore (observe t st (current ()));
      compare t st (current ());
      miss t st (build Term.level_type [ app a; app b; app c ]);
      miss t st (build Term.erased [ app a; app b; app c; app a ]);
      miss t st (build Term.erased [ app a; app c; app b ]);
      miss t st (build Term.erased [ app a; Term.EProj (0, 0); app c ]));
  it "should check the point and the binder policy" (fun () ->
      let st, t = fixture () in
      let wide = wide 300 and body = Term.App (Term.Var 1, Term.Var 2) in
      let build k = line body [ rigid k; wide ] in
      ignore (observe t st (build 11));
      compare t st (build 11);
      miss t st (build 12);
      let b = { binder with tactic = Some (Term.Var 0) } in
      let all = line ~b body [ rigid 11; wide ] in
      miss t st all;
      ignore (observe t st all);
      compare t st all;
      miss t st (line ~b body [ rigid 11; wide; rigid 500 ]));
  it "should exclude shared walks, trials and stale solutions" (fun () ->
      let st, t = fixture () in
      let v = line (Term.Var 1) [ wide 300 ] in
      ignore (observe t st v);
      let scope = st.scope in
      List.iter
        (fun s -> miss t s v)
        [
          { st with solution_trail = Some [] };
          { st with solved = st.solved + 1 };
          { st with meta_count = st.meta_count + 1 };
          { st with demand_depth = st.demand_depth + 1 };
          { st with scope = { scope with bounds_at = scope.bounds_at } };
          { st with evaluation = Term.Uncached };
        ];
      st.scope.bounds_at <- st.solved;
      miss t st v;
      st.scope.bounds_at <- st.scope.opening_at;
      compare t st v;
      st.scope.opening_at <- -1;
      miss t st v);
  it "should reject incomplete, tainted and changed observations" (fun () ->
      let st, t = fixture () in
      let v = line (Term.Var 1) [ wide 300 ] in
      let original = st.fuel in
      st.fuel <- 1;
      let raised =
        try
          ignore (observe t st v);
          false
        with Term.Resource_exhausted Term.Steps -> true
      in
      assert_eq ~expected:true raised;
      st.depth <- 0;
      st.fuel <- original;
      miss t st v;
      ignore
        (Bound.observe t st v ~walk:(fun () -> #(Eval.transport_bound st v, -1)));
      miss t st v;
      let solved = st.solved in
      ignore
        (Bound.observe t st v ~walk:(fun () ->
             let #(b, p) = walk st v () in
             st.solved <- solved + 1;
             #(b, p)));
      miss t st v);
  it "should decline without spending the caller's last steps or depth"
    (fun () ->
      let st, t = fixture () in
      let v = line (Term.Var 1) [ wide 300 ] in
      let start = st.fuel in
      ignore (observe t st v);
      let cost = start - st.fuel in
      st.fuel <- cost - 1;
      miss t st v;
      st.fuel <- cost;
      st.depth <- st.max_depth - 7;
      miss t st v;
      st.depth <- st.max_depth - 8;
      compare t st v;
      assert_eq ~expected:0 st.fuel);
  it "should bound the footprint and ignore short walks" (fun () ->
      let st, t = fixture () in
      let body = Term.Var 1 in
      let below = line body [ wide (Bound.min_ticks - 3) ] in
      ignore (observe t st below);
      miss t st below;
      let limit = line body [ wide (Bound.min_ticks - 2) ] in
      ignore (observe t st limit);
      compare t st limit;
      let too_many = line body (wide 300 :: List.init Bound.max_slots rigid) in
      ignore (observe t st too_many);
      miss t st too_many);
  it "should not retain the operand graph through a live version" (fun () ->
      let st, t = fixture () in
      let key = Weak.create 1 in
      let[@inline never] train n =
        let arg = wide n in
        Weak.set key 0 (Some arg);
        let v = line (Term.Var 1) [ arg ] in
        ignore (observe t st v);
        compare t st v
      in
      train 300;
      Gc.full_major ();
      assert_eq ~expected:false (Weak.check key 0);
      miss t st (line (Term.Var 1) [ wide 300 ]))
