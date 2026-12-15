let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let set_value, variable = Unify_fixture_test.(set_value, variable)
let mismatch = Unify_fixture_test.mismatch
let selection = Unify_fixture_test.selection

let register it =
  let expensive_retry () =
    let rec tree n =
      if n = 0 then variable 0
      else
        let child = tree (n - 1) in
        Term.VRigid
          ( 0,
            [
              Term.EApp { Term.operand_raw = child };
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
