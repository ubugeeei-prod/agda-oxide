let describe, assert_eq, require, fail =
  Test.(describe, assert_eq, require, fail)

module Prefix = Eval_jit.Transport_prefix

let binder = Term.explicit "i"
let body = Term.Var 1
let rigid i = Term.VRigid (i, [])
let cell operand_raw = { Term.operand_raw }
let line x = Term.VLam (binder, { body; env = [ cell x ] })
let left = line (rigid 0)
let right = line (rigid 1)
let universe = Term.VDef (Term.level_zero, [])

let run t st ?(level = 2) ?(left_level = universe) ?(right_level = universe)
    ?(left_family = left) ?(right_family = right) (ordinary @ local) =
  Prefix.read t st ~level ~left_level ~right_level ~left_family ~right_family
    ordinary

let observe st () =
  Term.charge st 3;
  st.Term.depth + 2

let () =
  describe "EvalJIT transport prefix inspections" @@ fun it ->
  it "should start observing only after a full run of short comparisons"
    (fun () ->
      let module W = Prefix.Warmup in
      let n = ref W.cold in
      assert_eq ~expected:32 W.required;
      for i = 1 to W.required do
        assert_eq ~expected:false (W.ready !n);
        let ticks = if i mod 2 = 0 then Prefix.max_ticks else 1 in
        n := W.completed !n ~ticks
      done;
      assert_eq ~expected:true (W.ready !n);
      List.iter
        (fun ticks -> assert_eq ~expected:!n (W.completed !n ~ticks))
        [ min_int; 0; 1; Prefix.max_ticks; max_int ];
      assert_eq ~expected:false (W.ready W.cold));
  it "should restart a cold run after a comparison outside the tick bound"
    (fun () ->
      let module W = Prefix.Warmup in
      let n = ref W.cold in
      for _ = 1 to W.required - 1 do
        n := W.completed !n ~ticks:3
      done;
      assert_eq ~expected:true (W.ready (W.completed !n ~ticks:1));
      List.iter
        (fun ticks -> assert_eq ~expected:W.cold (W.completed !n ~ticks))
        [ min_int; -1; 0; Prefix.max_ticks + 1; max_int ]);
  it "should skip a completed prefix and still reject a changed base" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      Eval.with_record_lines st (fun () ->
          let t = Prefix.create st and x = rigid 0 in
          let inspection = Unify.inspect st in
          let count = ref 0 in
          let compare base =
            let l = line x and r = line x in
            let ordinary () =
              incr count;
              let spine family =
                [
                  Term.EApp (cell x);
                  Term.EApp (cell x);
                  Term.EApp (cell family);
                  Term.EApp (cell universe);
                ]
              in
              Unify.unify_transport st inspection 2 0 (spine l) (spine r);
              st.max_depth
            in
            let hit = run t st ~left_family:l ~right_family:r ordinary in
            Unify.unify st inspection 2 x base;
            hit
          in
          let start = st.fuel in
          assert_eq ~expected:false (compare x);
          let spent = start - st.fuel in
          require (spent > 0) "expected a nontrivial comparison";
          assert_eq ~expected:true (compare x);
          assert_eq ~expected:(start - (2 * spent)) st.fuel;
          (match compare (rigid 1) with
          | exception Term.Mismatch -> ()
          | _ -> fail "accepted a different base after a hit");
          assert_eq ~expected:1 !count));
  it "should retain a request to replay the solving walk" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      Eval.with_record_lines st (fun () ->
          let t = Prefix.create st in
          let inspection = Unify.inspect st in
          let read () =
            assert_eq ~expected:false (Unify.can_solve inspection);
            observe st ()
          in
          assert_eq ~expected:false (run t st read);
          assert_eq ~expected:true (run t st (fun () -> fail "missed prefix"));
          match inspection with
          | Unify.Inspect { replay = true; _ } -> ()
          | _ -> fail "lost the solving request"));
  it "should guard the ordered operands, aliasing and binder level" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      Eval.with_record_lines st (fun () ->
          let t = Prefix.create st and x = rigid 0 in
          let a = line x and b = line x in
          let reject () = -1 in
          let read = run t st ~left_family:a ~right_family:b in
          assert_eq ~expected:false (read (observe st));
          assert_eq ~expected:true (read reject);
          assert_eq ~expected:false (read ~level:3 reject);
          assert_eq ~expected:false (read ~left_level:(rigid 1) reject);
          assert_eq ~expected:false (read ~right_level:(rigid 1) reject);
          assert_eq ~expected:false
            (run t st ~left_family:a ~right_family:a reject);
          assert_eq ~expected:false
            (run t st ~left_family:a ~right_family:(line (rigid 1)) reject);
          let changed =
            Term.VLam (binder, { body = Term.Var 0; env = [ cell x ] })
          in
          assert_eq ~expected:false
            (run t st ~left_family:changed ~right_family:b reject);
          assert_eq ~expected:false (run t st (observe st));
          assert_eq ~expected:false
            (run t st ~left_family:right ~right_family:left reject)));
  it "should fall back at exact fuel and depth boundaries without retrying"
    (fun () ->
      let st =
        Term.create ~eval_mode:Term.Native ~max_depth:8 ~max_steps:32 ()
      in
      Eval.with_record_lines st (fun () ->
          let t = Prefix.create st in
          assert_eq ~expected:false (run t st (observe st));
          st.depth <- 6;
          st.fuel <- 3;
          assert_eq ~expected:true (run t st (fun () -> fail "miss at limit"));
          assert_eq ~expected:(0, 6) (st.fuel, st.depth);
          st.fuel <- 2;
          Test.raises ~expected:"steps"
            ~matches:(function
              | Term.Resource_exhausted Term.Steps -> true | _ -> false)
            (fun () -> ignore (run t st (observe st)));
          st.fuel <- 10;
          st.depth <- 7;
          Test.raises ~expected:"depth"
            ~matches:(function
              | Term.Resource_exhausted Term.Depth -> true | _ -> false)
            (fun () ->
              ignore
                (run t st (fun () ->
                     Term.tick st;
                     Term.enter st;
                     Term.enter st;
                     fail "over depth")));
          assert_eq ~expected:(9, 8) (st.fuel, st.depth)));
  it "should skip publication on failure, veto or an invalid observation"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      Eval.with_record_lines st (fun () ->
          let t = Prefix.create st in
          Test.raises ~expected:"no recovery from mismatch"
            ~matches:(function Term.Mismatch -> true | _ -> false)
            (fun () ->
              ignore
                (run t st (fun () ->
                     Term.tick st;
                     raise Term.Mismatch)));
          List.iter
            (fun (cost, peak) ->
              assert_eq ~expected:false
                (run t st (fun () ->
                     Term.charge st cost;
                     peak)))
            [
              (3, -1);
              (3, st.max_depth + 1);
              (0, st.depth);
              (Prefix.max_ticks + 1, st.depth);
            ];
          assert_eq ~expected:false (run t st (observe st));
          assert_eq ~expected:true (run t st (observe st))));
  it "should keep the capture delay outside the charged prefix" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      Eval.with_record_lines st (fun () ->
          let t = Prefix.create st in
          let read () = run t st (observe st) in
          st.scope.capture_after <- st.fuel;
          assert_eq ~expected:false
            (run t st (fun () ->
                 let peak = observe st () in
                 st.scope.capture_after <- st.fuel - 8;
                 peak));
          assert_eq ~expected:false (read ());
          assert_eq ~expected:true (read ());
          assert_eq ~expected:false (read ());
          assert_eq ~expected:false (read ());
          let warm = Prefix.create st in
          assert_eq ~expected:false (run warm st (observe st));
          st.scope.capture_after <- st.fuel - 256;
          assert_eq ~expected:false (run warm st (observe st))));
  it "should reject a changed scope, solution, capture or rewriting policy"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      Eval.with_record_lines st (fun () ->
          let t = Prefix.create st in
          let miss () = assert_eq ~expected:false (run t st (observe st)) in
          miss ();
          assert_eq ~expected:true (run t st (observe st));
          let fork = Term.fork st ~fuel:1234 in
          Eval.with_record_lines fork (fun () ->
              assert_eq ~expected:false (run t fork (observe fork)));
          st.scope.reading_line <- true;
          miss ();
          st.scope.reading_line <- false;
          st.rewriting <-
            { Term.no_rewriting with heads = [: Term.level_zero :] };
          miss ();
          st.rewriting <- Term.no_rewriting;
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
          st.omega_in_omega <- not st.omega_in_omega;
          miss ();
          st.omega_in_omega <- not st.omega_in_omega;
          st.demand_depth <- 1;
          miss ();
          st.demand_depth <- 0;
          st.solved <- st.solved + 1;
          st.scope.opening_at <- st.solved;
          miss ()));
  it "should share the short ring across levels and both variable positions"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      Eval.with_record_lines st (fun () ->
          let t = Prefix.create st in
          let application =
            Term.VLam (binder, { body = Term.App (body, body); env = [] })
          in
          let read level =
            let left_family, right_family =
              if level mod 2 = 0 then (left, application)
              else (application, right)
            in
            run t st ~level ~left_family ~right_family (observe st)
          in
          assert_eq ~expected:4 Prefix.variable_probes;
          for i = 0 to Prefix.variable_probes - 1 do
            assert_eq ~expected:false (read i);
            assert_eq ~expected:true (read 0)
          done;
          assert_eq ~expected:false (read Prefix.variable_probes);
          for i = 1 to Prefix.variable_probes do
            assert_eq ~expected:true (read i)
          done;
          assert_eq ~expected:false (read 0)));
  it "should preserve both full rings across short ring replacements" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      Eval.with_record_lines st (fun () ->
          let t = Prefix.create st in
          let application =
            Term.VLam (binder, { body = Term.App (body, body); env = [] })
          in
          let read t level =
            run t st ~level ~left_family:application ~right_family:application
              (observe st)
          in
          assert_eq ~expected:8 Prefix.probes;
          let both = 2 * Prefix.probes in
          assert_eq ~expected:(both + Prefix.variable_probes) Prefix.capacity;
          for level = 0 to both - 1 do
            assert_eq ~expected:false (read t level);
            assert_eq ~expected:false (run t st ~level (observe st))
          done;
          for level = 0 to both - 1 do
            assert_eq ~expected:true (read t level)
          done;
          assert_eq ~expected:false (read t both);
          assert_eq ~expected:true (read t 1);
          assert_eq ~expected:true (read t 2);
          assert_eq ~expected:false (read t 0);
          assert_eq ~expected:false (read (Prefix.create st) 1)));
  it "should leave every other evaluator on its ordinary path" (fun () ->
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode () in
          Eval.with_record_lines st (fun () ->
              let t = Prefix.create st in
              assert_eq ~expected:false (run t st (observe st));
              assert_eq ~expected:false (run t st (observe st))))
        [ Term.Reference; Term.Cached; Term.Projection ])
