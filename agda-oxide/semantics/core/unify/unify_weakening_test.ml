let assert_eq, equal_int, require, raises =
  Test.(assert_eq, equal_int, require, raises)

let cells, variable, mismatch = Unify_fixture_test.(cells, variable, mismatch)

module Weakening = Unify.Weakening

let register it =
  let binder = Term.explicit "x" in
  let close env body = { Term.env; body } in
  let pair id x y = Term.App (Term.App (Term.Con id, x), y) in
  let rec tree n =
    if n = 0 then Term.VLit (Term.Nat (Sys.opaque_identity 0))
    else
      let child = tree (n - 1) in
      Term.VRigid (0, Term.spine_of [ child; variable 0; child ])
  in
  it "should skip exactly one opening outside an unused point in either order"
    (fun () ->
      let check eval_mode right =
        let st = Term.create ~eval_mode () in
        let id, _, _ = Unify_fixture_test.pair st ~irrelevant:false in
        let tail = cells [ tree 16 ] in
        let big =
          close
            ({ Term.operand_raw = variable 1 } :: tail)
            (pair id (Term.Var 2) (Term.Var 0))
        in
        let small = close tail (pair id (Term.Var 1) (Term.Var 0)) in
        let fn =
          close
            (cells [ tree 16 ])
            (Term.App
               ( Term.Lam (binder, pair id (Term.Var 2) (Term.Var 1)),
                 Term.Lam (binder, Term.Var 0) ))
        in
        Eval.with_record_lines st (fun () ->
            let mode = Unify.inspect st in
            let run level c =
              let l, r = if right then (fn, c) else (c, fn) in
              let before = st.fuel in
              Unify.unify_lambdas st mode level binder l binder r;
              before - st.fuel
            in
            let cold = run 2 big in
            require (cold >= Weakening.admission) "small comparison";
            st.depth <- 300;
            let warm = run 1 small in
            require
              (warm > 0 && warm <= Weakening.probe_budget cold)
              "opened both pairs";
            require
              (st.scope.depth_bound >= 555)
              "lost the translated stack bound";
            st.depth <- 0;
            require
              (run 1 small >= Weakening.admission)
              "reused a consumed entry";
            let _ = run 2 big in
            let changed =
              close tail (pair id (Term.Var 1) (Term.Lit (Term.Nat 1)))
            in
            match run 1 changed with
            | _ -> Test.fail "accepted a changed second field"
            | exception Term.Mismatch -> ())
      in
      List.iter
        (fun mode ->
          check mode false;
          check mode true)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should bound probes by the cost of one completed read" (fun () ->
      let budget = Weakening.probe_budget in
      equal_int ~expected:16_384 (budget Weakening.admission);
      equal_int ~expected:16_384 (budget 131_071);
      equal_int ~expected:24_576 (budget 196_608);
      equal_int ~expected:32_768 (budget 262_144);
      equal_int ~expected:32_768 (budget max_int));
  it "should shift captures under nested Pi and lambda binders" (fun () ->
      let st = Term.create () in
      let same x y = Weakening.syntax st (st.fuel - 8192) 2 x y in
      let terms outer =
        let p =
          {
            binder with
            Term.transport_levels = Term.Open_levels (Term.Var outer, Term.Var 0);
          }
        in
        let domain = Term.Sort (Term.Universe (Term.Var outer)) in
        Term.Pi
          ( p,
            domain,
            Term.Lam
              ( binder,
                Term.App (Term.Proj (Term.Var (outer + 2), 0, 4), Term.Var 1) )
          )
      in
      let wide = terms 2 and short = terms 1 in
      require (same wide short) "missed a weakened Pi";
      require (not (same short short)) "skipped an identical free index";
      require (not (same (Term.Var 4) (Term.Var 3))) "escaped the environment";
      require (not (same (Term.Var (-1)) (Term.Var (-1)))) "negative variable";
      let pi k =
        let p =
          {
            binder with
            Term.transport_levels = Term.Open_levels (Term.Var 0, Term.Var k);
          }
        in
        Term.Pi (p, Term.Var 0, Term.Var 1)
      in
      require (same (pi 2) (pi 1)) "unshifted level environment";
      require (not (same (pi 1) (pi 1))) "unshifted Pi level";
      let inherited =
        {
          binder with
          Term.transport_levels = Term.Open_levels (Term.Var 0, Term.Var 1);
        }
      in
      let lam p = Term.Lam (p, Term.Var 1) in
      require (same (lam inherited) (lam inherited)) "changed inherited binder";
      require
        (not (same (lam inherited) (lam binder)))
        "replaced a lambda binder";
      require
        (not
           (same (Term.Proj (Term.Var 0, 1, 3)) (Term.Proj (Term.Var 0, 1, 4))))
        "changed projection";
      require
        (not (same (Term.Meta 0) (Term.Meta 0)))
        "accepted raw meta syntax");
  it "should key a shared syntax pair by its binder depth" (fun () ->
      let st = Term.create () in
      let rec chain n t =
        if n = 0 then t else chain (n - 1) (Term.App (t, Term.Var 0))
      in
      let both term = Term.App (term, Term.Lam (binder, term)) in
      let wide = both (chain 64 (Term.Var 2)) in
      let short = both (chain 64 (Term.Var 1)) in
      require
        (not (Weakening.syntax st 0 1 wide short))
        "cached across a binder";
      let bounded = chain 1024 (Term.Var 0) in
      require (not (Weakening.syntax st 0 1 bounded bounded)) "ignored depth";
      let before = st.fuel in
      require
        (not (Weakening.syntax st (before - 3) 1 wide short))
        "ignored local fuel";
      equal_int ~expected:3 (before - st.fuel));
  it "should check both environments without opening pending values" (fun () ->
      let st = Term.create () in
      let fits x =
        Weakening.scoped st 0 1 (cells [ variable 0 ]) (cells [ x ])
      in
      let high = variable 1 in
      let nested = Term.VLam (binder, close (cells [ high ]) (Term.Var 0)) in
      let rejected =
        [
          nested;
          Term.VCon (0, cells [ nested ]);
          Term.VPi (binder, high, close [] (Term.Var 0));
          Term.VDef (0, Term.spine_of [ high ]);
          Term.VRigid (0, Term.spine_of [ high ]);
          Term.VLevel (0, [ (high, 0) ]);
          Term.VSort (Term.VUniverse high);
        ]
      in
      List.iter
        (fun v -> require (not (fits v)) "fresh level already present")
        rejected;
      require
        (not (Weakening.scoped st 0 1 (cells [ high ]) []))
        "unscoped pair";
      let pending =
        { Term.callee = 0; arguments = []; reduct = Atomic.make None }
      in
      require (not (fits (Term.VPending pending))) "accepted pending call";
      assert_eq ~expected:None (Atomic.get pending.reduct);
      let m = Term.fresh_meta st in
      let flex x = Term.VFlex (m, Term.spine_of [ x ]) in
      require (fits (flex (variable 0))) "in-scope spine";
      require (not (fits (flex high))) "escaped through a spine";
      Unify.set_solution st m nested;
      require (not (fits (flex (variable 0)))) "escaped through a solution";
      let before = st.fuel in
      require
        (not (Weakening.scoped st (before - 4) 1 (cells [ tree 8 ]) []))
        "exceeded graph budget";
      equal_int ~expected:4 (before - st.fuel));
  let inputs () =
    let tail = cells [ variable 0 ] in
    let wide = close ({ Term.operand_raw = variable 1 } :: tail) (Term.Var 2) in
    (wide, close tail (Term.Var 1), close (cells [ variable 0 ]) (Term.Var 1))
  in
  let visit ?(right = false) ?(first = binder) st slot level c partner compare =
    Weakening.inspect st level ~right first binder c partner !slot
      ~remember:(fun v -> slot := v)
      compare
  in
  let admit st slot wide partner =
    visit st slot 2 wide partner (fun () ->
        Term.charge st Weakening.admission;
        false);
    require (!slot <> Null) "missing admission"
  in
  it "should require the exact orientation, inputs and inspection state"
    (fun () ->
      let check ?(level = 1) ?(right = false) ?(first = binder) change =
        let st = Term.create () in
        let wide, small, fn = inputs () in
        Eval.with_record_lines st (fun () ->
            let slot = ref Null in
            admit st slot wide fn;
            let small, fn = change st small fn in
            let ran = ref false in
            visit ~first ~right st slot level small fn (fun () ->
                ran := true;
                false);
            require !ran "skipped a different comparison")
      in
      let keep _ x y = (x, y) in
      check ~level:2 keep;
      check ~right:true keep;
      check ~first:(Term.explicit "other") keep;
      check (fun _ _ fn -> (close (cells [ variable 0 ]) (Term.Var 1), fn));
      check (fun _ c _ -> (c, close (cells [ variable 0 ]) (Term.Var 1)));
      check (fun _ c fn -> (c, { fn with Term.body = Term.Var 0 }));
      let change f =
        check (fun st c fn ->
            f st;
            (c, fn))
      in
      change (fun st -> st.origin <- 19);
      change (fun st -> st.inversion_depth <- 1);
      change (fun st -> st.retractions <- st.retractions + 1);
      change (fun st -> ignore (Term.fresh_meta st));
      change (fun st -> st.scope.argument_reads <- st.scope.argument_reads + 1);
      change (fun st -> st.depth <- st.max_depth - 510));
  it "should decline replay, incomplete comparisons and wide environments"
    (fun () ->
      let st = Term.create () in
      let wide, _, fn = inputs () in
      Eval.with_record_lines st (fun () ->
          let slot = ref Null in
          let no c steps act =
            visit st slot 2 c fn (fun () ->
                Term.charge st steps;
                act ());
            require (!slot = Null) "unexpected admission"
          in
          let quiet () = false in
          let cost = Weakening.admission in
          no wide (cost - 1) quiet;
          no wide cost (fun () -> true);
          no wide cost (fun () ->
              st.scope.argument_reads <- 1;
              false);
          no wide cost (fun () ->
              st.retractions <- 1;
              false);
          no (close (cells [ variable 0 ]) wide.body) cost quiet;
          let width n =
            close
              (cells (variable 1 :: List.init n (fun _ -> variable 0)))
              wide.body
          in
          no (width (Weakening.width_limit + 1)) cost quiet;
          mismatch (fun () -> no wide cost (fun () -> raise Term.Mismatch));
          require (!slot = Null) "published mismatch";
          admit st slot (width Weakening.width_limit) fn));
  it "should leave disabled modes on ordinary conversion" (fun () ->
      let st = Term.create () in
      require (not (Weakening.enabled st)) "missing inspection scope";
      Eval.with_record_lines st (fun () ->
          require (Weakening.enabled st) "disabled inspection";
          st.scope.reading_endpoint <- true;
          require (not (Weakening.enabled st)) "reading endpoint";
          st.scope.reading_endpoint <- false;
          st.scope.flexible_scrutinee <- This (variable 0);
          require (not (Weakening.enabled st)) "flexible scrutinee";
          st.scope.flexible_scrutinee <- Null;
          st.call_inference <- Term.Lossy;
          require (not (Weakening.enabled st)) "lossy mode"));
  it "should consume failed probes and propagate global exhaustion" (fun () ->
      let st = Term.create () in
      let wide, small, fn = inputs () in
      Eval.with_record_lines st (fun () ->
          let slot = ref Null in
          admit st slot wide fn;
          visit st slot 1 { small with Term.body = Term.Var 0 } fn (fun () ->
              false);
          require (!slot = Null) "retained a failed probe";
          admit st slot wide fn;
          Term.charge st st.fuel;
          raises ~expected:"step exhaustion"
            ~matches:(function
              | Term.Resource_exhausted Term.Steps -> true | _ -> false)
            (fun () ->
              visit st slot 1 small fn (fun () -> Test.fail "lost exhaustion"));
          require (!slot = Null) "retained an exhausted probe"))
