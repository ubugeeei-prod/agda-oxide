let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let set_value, variable = Unify_fixture_test.(set_value, variable)
let mismatch = Unify_fixture_test.mismatch
let selection = Unify_fixture_test.selection

let register it =
  it "should reuse a failed argument trial only in its original state"
    (fun () ->
      let module Transport = Unify.Transport in
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let module F = Unify_fixture_test in
        let pi a b = Term.Pi (Term.explicit "x", a, b) in
        let field name = (name, false, fun _ -> F.set) in
        let data, make =
          F.record_fixture st ~name:"Triple" ~parameters:0 F.set
            (fun data -> pi F.set (pi F.set (pi F.set (Term.Def data))))
            [ field "fst"; field "snd"; field "third" ]
        in
        let id =
          F.function_of st "copy"
            (pi (Term.Def data) (Term.Def data))
            (Term.Bind (Term.Body (Term.Var 0)))
        in
        st.scope.completed_globals <- Term.global_count st;
        let meta = Term.fresh_meta st in
        let x = variable 0 and y = variable 1 in
        let group v = Term.VCon (make, F.cells [ v; x; y ]) in
        let left = group (Term.VFlex (meta, [])) in
        let compare st (mode @ local) level a b =
          Term.charge st 2048;
          Unify.engine.postpone st mode level a b
        in
        let engine = { Unify.engine with unify_argument = compare } in
        let run position v =
          let start = Term.remaining_steps st in
          let result =
            Unify.trial ~commit:true st (fun () ->
                Transport.trial_argument engine st 2 id position st.postponed
                  left (group v))
          in
          assert_eq ~expected:[] st.postponed;
          require (result <> Unify.Fits) "a delay discharged the call";
          start - Term.remaining_steps st
        in
        let fresh cost = require (cost >= 2048) "reused an unrelated delay" in
        let repeat () =
          fresh (run 3 x);
          require (run 3 x < 128) "repeated a failed trial"
        in
        Eval.with_record_lines st (fun () ->
            Transport.with_call_checks st (fun () ->
                repeat ();
                fresh (run 4 x);
                fresh (run 3 y);
                st.argument_depth <- 1;
                repeat ();
                st.argument_depth <- 0;
                let probe () =
                  Unify.set_solution st meta set_value;
                  repeat ()
                in
                assert_eq ~expected:Unify.Fits
                  (Unify.trial ~commit:false st probe);
                assert_eq ~expected:Unify.Fits
                  (Unify.trial ~commit:false st probe);
                repeat ());
            Transport.with_call_checks st repeat);
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected:[] st.scope.delayed_trials
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should retry both applications of a delayed universe join" (fun () ->
      let check eval_mode reverse agrees =
        let module F = Unify_fixture_test in
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let level = Term.Def Term.level_type in
        let pi t = Term.Pi (Term.explicit "l", level, t) in
        let field name = (name, false, fun _ -> level) in
        let pair, make =
          F.record_fixture st ~name:"Pair" ~parameters:0 F.set
            (fun data -> pi (pi (Term.Def data)))
            [ field "fst"; field "snd" ]
        in
        let body =
          Term.App (Term.App (Term.Con make, Term.Var 1), Term.Var 0)
        in
        let id =
          F.function_of st "pair"
            (pi (pi (Term.Def pair)))
            (Term.Bind (Term.Bind (Term.Body body)))
        in
        st.scope.completed_globals <- Term.global_count st;
        let call a b =
          Term.VCall
            (id, Term.spine_of [ a; b ], Term.VCon (make, F.cells [ b; a ]))
        in
        let i = variable 0 and j = variable 1 in
        let fresh () =
          Term.VFlex (Term.fresh_meta st, Term.spine_of [ i; j ])
        in
        let a = fresh () and b = fresh () in
        let join = Eval.level_maximum st in
        let l, r =
          if reverse then (join i j, join a b) else (join a b, join i j)
        in
        let x = call l l and y = call r r in
        let waits = Unify.LevelOrder.pending_parameters st 2 x in
        assert_eq ~expected:false (waits y);
        Unify.equate st 2 l r;
        assert_eq ~expected:false (waits (call r i));
        let pending = st.postponed in
        let equation = List.hd pending in
        st.postponed <- [ { equation with guarded = true } ];
        assert_eq ~expected:false (waits y);
        st.postponed <- [ { equation with level = 3 } ];
        assert_eq ~expected:false (waits y);
        st.postponed <- pending;
        assert_eq ~expected:true (waits y);
        Unify.equate st 2 x y;
        (match st.postponed with
        | [ q; _ ] ->
            require (q.left == x && q.right == y) "lost the applications"
        | _ -> Test.fail "expected a call and a level equation");
        equal_int ~expected:0 st.solved;
        Unify.equate st 2 a i;
        Unify.equate st 2 b (if agrees then j else i);
        assert_eq ~expected:(not agrees) (Option.is_some (Unify.retry st))
      in
      List.iter
        (fun mode ->
          check mode false true;
          check mode true false)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  let expensive_retry () =
    let rec tree n =
      if n = 0 then variable 0
      else
        let child = tree (n - 1) in
        Term.VRigid
          ( 0,
            [
              Term.EApp { Term.operand_raw = child };
              Term.EApp { Term.operand_raw = variable 0 };
              Term.EApp { Term.operand_raw = child };
            ] )
    in
    {
      Term.left = tree 13;
      right = tree 13;
      level = 1;
      origin = 17;
      inversion = 0;
      arguments = 0;
      guarded = false;
    }
  in
  let retry_steps st equations =
    st.Term.postponed <- List.rev equations;
    let before = st.fuel in
    assert_eq ~expected:None (Unify.retry st);
    before - st.fuel
  in
  let path_fixture st =
    let head =
      Term.add_global st ~name:"apply" ~type_:Unify_fixture_test.set
        ~type_value:set_value (Term.Primitive Term.Path_apply)
    in
    let blocker = Term.fresh_meta st in
    let rec tree n k =
      if n = 0 then Term.VLit (Term.Nat (Sys.opaque_identity k))
      else
        let child = tree (n - 1) k in
        Term.VRigid (0, Term.spine_of [ child; variable 0; child ])
    in
    let make ?(n = 18) ?(x = 0) ?(y = 0) arguments =
      let spine t p =
        Term.spine_of
          [ Term.VLevel (0, []); set_value; t; variable 3; p; variable 2 ]
      in
      {
        Term.left =
          Term.VBlocked
            (head, spine (tree n x) (Term.VFlex (blocker, [])), blocker);
        right = Term.VDef (head, spine (tree n y) (variable 1));
        level = 4;
        origin = 23;
        inversion = 0;
        arguments;
        guarded = false;
      }
    in
    (blocker, make)
  in
  it
    "should retry a nested projection after a later argument supplies the \
     record" (fun () ->
      let check eval_mode reverse agrees =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let make, first, _ = Unify_fixture_test.pair st ~irrelevant:false in
        let record = Term.Def (Term.constructor_info st make).datatype in
        let binder = Term.explicit "x" and set = Unify_fixture_test.set in
        let tag_type = Term.Pi (binder, set, set) in
        let tag =
          Term.add_global st ~name:"Tag" ~type_:tag_type
            ~type_value:(Eval.eval st [] tag_type) Term.Axiom
        in
        let body =
          Term.App
            ( Term.App (Term.Con make, Term.Var 1),
              Term.Proj (Term.Var 0, 0, first) )
        in
        let build =
          Unify_fixture_test.function_of st "build"
            (Term.Pi (binder, set, Term.Pi (binder, record, record)))
            (Term.Bind (Term.Bind (Term.Body body)))
        in
        let pair a b = Term.VCon (make, Unify_fixture_test.cells [ b; a ]) in
        let call index value =
          let tagged = Term.VDef (tag, Term.spine_of [ index ]) in
          Term.VCall
            ( build,
              Term.spine_of [ tagged; value ],
              pair tagged (Eval.project st value 0 first) )
        in
        let x = variable 0 and y = variable 1 in
        let meta = Term.fresh_meta st in
        let unknown = Term.VFlex (meta, Term.spine_of [ x; y ]) in
        let left = call (Eval.project st unknown 0 first) unknown in
        let right = call (if agrees then x else y) (pair x y) in
        let a, b = if reverse then (right, left) else (left, right) in
        Unify.postpone st Unify.Solve 2 x y;
        let before = st.postponed in
        assert_eq ~expected:agrees (Unify.lossy_compare st 2 a b);
        assert_eq ~expected:agrees (Term.meta_solved st meta);
        require (st.postponed == before) "changed the earlier equation";
        equal_int ~expected:0 st.argument_depth;
        equal_int ~expected:0 st.depth
      in
      List.iter
        (fun mode ->
          check mode false true;
          check mode true true;
          check mode false false;
          check mode true false)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should discharge rebuilt path operands at a different argument depth"
    (fun () ->
      let st = Term.create () in
      let blocker, make = path_fixture st in
      let first = make 3 and next = make 4 in
      require
        (first.left != next.left && first.right != next.right)
        "shared roots";
      require (not (Unify.path_candidate st first)) "unsolved blocker";
      Unify.set_solution st blocker (variable 1);
      require (Unify.path_candidate st first) "missing solved path";
      let cold = retry_steps st [ first ] in
      require (cold >= 262144) "expected a costly retry";
      let pair = retry_steps st [ first; next ] in
      require (pair > cold && pair <= cold + 8193) "replayed a rebuilt path";
      assert_eq ~expected:[||] st.scope.captures;
      assert_eq ~expected:0 st.argument_depth;
      assert_eq ~expected:[] st.postponed);
  it "should compare both ordered path operands including rebuilt naturals"
    (fun () ->
      let st = Term.create () in
      let blocker, make = path_fixture st in
      Unify.set_solution st blocker (variable 1);
      let first = make ~n:4 2 and next = make ~n:4 3 in
      let old =
        { Unify.equation = first; epoch = st.retractions; remaining = 8192 }
      in
      let miss eq =
        require (not (Unify.repeated_path st eq [ old ])) "invalid path match"
      in
      require (Unify.repeated_path st next [ old ]) "missing copied path";
      List.iter miss
        [
          make ~n:4 ~x:1 3;
          make ~n:4 ~y:1 3;
          { next with left = next.right; right = next.left };
          { next with level = 5 };
          { next with inversion = 1 };
          { next with origin = 24 };
        ];
      Eval.with_record_lines st (fun () -> miss next);
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None
        (fun () -> miss next);
      st.call_inference <- Term.Lossy;
      miss next;
      st.call_inference <- Term.Marked Term.Inference_ids.empty;
      miss next;
      st.call_inference <- Term.Unique;
      st.rewriting <-
        { Term.no_rewriting with heads = [: 0 :]; rules = [: [] :] };
      miss next;
      st.rewriting <- Term.no_rewriting;
      let m = Term.fresh_meta st in
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () ->
             Unify.set_solution st m set_value));
      miss next);
  it "should forget path copies when a retry solves or postpones" (fun () ->
      let st = Term.create () in
      let blocker, make = path_fixture st in
      Unify.set_solution st blocker (variable 1);
      let first = make 1 and next = make 2 in
      let cold = retry_steps st [ first ] in
      let ordinary middle =
        require
          (retry_steps st [ first; middle; next ] >= cold * 2)
          "reused through a change"
      in
      let solve =
        {
          first with
          left = Term.VFlex (Term.fresh_meta st, []);
          right = set_value;
        }
      in
      ordinary solve;
      ordinary { next with guarded = true };
      let cheap = make ~n:13 0 in
      equal_int
        ~expected:(2 * retry_steps st [ cheap ])
        (retry_steps st [ cheap; make ~n:13 1 ]);
      ordinary
        {
          solve with
          left = Term.VFlex (Term.fresh_meta st, Term.spine_of [ set_value ]);
        };
      require (st.postponed <> []) "lost a pending equation");
  it "should report a mismatch instead of reusing one changed path argument"
    (fun () ->
      let st = Term.create () in
      let blocker, make = path_fixture st in
      Unify.set_solution st blocker (variable 1);
      let different = make ~y:1 7 in
      st.postponed <- [ different; make 6 ];
      match Unify.retry st with
      | Some bad -> require (bad == different) "wrong failing path"
      | None -> Test.fail "accepted a different endpoint");
  it "should limit path probes per entry and per search" (fun () ->
      let st = Term.create () in
      let blocker, make = path_fixture st in
      Unify.set_solution st blocker (variable 1);
      let current = make 1 in
      let entry n =
        { Unify.equation = make 0; epoch = st.retractions; remaining = n }
      in
      let short = entry 3 in
      let probe entries = Unify.repeated_path st current entries in
      let before = st.fuel in
      require (not (probe [ short ])) "matched incomplete operands";
      equal_int ~expected:0 short.remaining;
      require (not (probe [ short ])) "refilled a used entry";
      equal_int ~expected:3 (before - st.fuel);
      let wide () =
        let eq = make ~n:0 1 in
        match eq.left with
        | Term.VBlocked (i, spine, m) ->
            let value =
              Term.VRigid
                (0, Term.spine_of (List.init 8192 (fun _ -> variable 1)))
            in
            {
              eq with
              left =
                Term.VBlocked
                  (i, Term.EApp { Term.operand_raw = value } :: spine, m);
            }
        | _ -> assert false
      in
      let a = { (entry 4096) with equation = wide () } in
      let b = { (entry 8192) with equation = wide () } in
      let eq = wide () in
      let before = st.fuel in
      require
        (not (Unify.repeated_path st eq [ a; b ]))
        "exceeded the search budget";
      equal_int ~expected:8192 (before - st.fuel);
      equal_int ~expected:0 a.remaining;
      equal_int ~expected:4096 b.remaining;
      let fresh = entry 8192 in
      st.fuel <- 100;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (probe [ fresh ]));
      assert_eq ~expected:[||] st.scope.captures;
      equal_int ~expected:(-1) st.scope.opening_at);
  it "should reuse only completed retries with identical operands and context"
    (fun () ->
      let st = Term.create () in
      let eq = expensive_retry () in
      let one = retry_steps st [ eq ] in
      require (one > 4096) "expected an expensive comparison";
      let cheap = { eq with left = set_value; right = set_value } in
      equal_int ~expected:(one + 1) (retry_steps st [ eq; cheap; eq ]);
      List.iter
        (fun other ->
          equal_int ~expected:(2 * one) (retry_steps st [ eq; other ]))
        [
          { eq with level = 2 };
          { eq with origin = 18 };
          { eq with inversion = 1 };
          { eq with arguments = 1 };
          { eq with guarded = true };
          { eq with left = (expensive_retry ()).left };
          { eq with right = (expensive_retry ()).right };
        ];
      let fill n =
        (eq :: List.init n (fun i -> { eq with origin = i })) @ [ eq ]
      in
      equal_int ~expected:((8 * one) + 1) (retry_steps st (fill 7));
      equal_int ~expected:(10 * one) (retry_steps st (fill 8));
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None
        (fun () -> equal_int ~expected:(2 * one) (retry_steps st [ eq; eq ]));
      let mismatch = { eq with right = variable 1; level = 2 } in
      st.postponed <- [ eq; mismatch; eq ];
      require (Option.get (Unify.retry st) == mismatch) "lost the failure");
  it "should forget completed retries on solving, postponement and rollback"
    (fun () ->
      let st = Term.create () in
      let eq = expensive_retry () in
      let one = retry_steps st [ eq ] in
      let m = Term.fresh_meta st in
      let solve = { eq with left = Term.VFlex (m, []); right = set_value } in
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () ->
             require
               (retry_steps st [ eq; solve; eq ] >= 2 * one)
               "reused across a solve";
             assert_eq ~expected:true (Term.meta_solved st m)));
      assert_eq ~expected:false (Term.meta_solved st m);
      equal_int ~expected:one (retry_steps st [ eq ]);
      let wait =
        {
          solve with
          left = Term.VFlex (m, [ Term.EApp { Term.operand_raw = set_value } ]);
        }
      in
      require
        (retry_steps st [ eq; wait; eq; wait ] >= 2 * one)
        "reused across a changed queue";
      equal_int ~expected:2 (List.length st.postponed);
      st.postponed <- [ eq; eq ];
      st.fuel <- one;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () ->
          ignore
            (Unify.trial ~commit:false st (fun () -> ignore (Unify.retry st))));
      equal_int ~expected:2 (List.length st.postponed);
      st.fuel <- one + 1;
      assert_eq ~expected:None (Unify.retry st);
      equal_int ~expected:0 st.fuel;
      assert_eq ~expected:[] st.postponed);
  it "should retry earlier equations after a later one solves their blocker"
    (fun () ->
      let st = Term.create () in
      let select, chosen = selection ~result_type:(fun id -> Term.Def id) st in
      let x = variable 0 in
      let driver = Term.VFlex (Term.fresh_meta st, []) in
      let family = Term.fresh_meta st and result = Term.fresh_meta st in
      let applied meta argument =
        Term.VFlex (meta, [ Term.EApp { Term.operand_raw = argument } ])
      in
      let first = applied result (select (applied family x) x) in
      Unify.equate st 1 first x;
      Unify.equate st 1 (applied family (select driver x)) chosen;
      equal_int ~expected:2 (List.length (Term.postponed st));
      Unify.equate st 1 driver chosen;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:true
        (Unify.convertible st 1 (applied family x) chosen);
      assert_eq ~expected:true (Unify.convertible st 1 (applied result x) x))
