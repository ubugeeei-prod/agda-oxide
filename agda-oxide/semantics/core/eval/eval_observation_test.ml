let assert_eq, require = Test.(assert_eq, require)
let cells = Eval_fixture_test.cells

let register it =
  it "should reuse unchanged operand lists and preserve projections" (fun () ->
      let st = Term.create () in
      let x = Term.VRigid (0, []) and y = Term.VRigid (1, []) in
      let projection = Term.EProj (1, Term.erased) in
      let fields = cells [ x; y ] in
      let spine = projection :: Term.spine_of [ x ] in
      require (Eval.observed_fields st fields == fields) "copied plain fields";
      require (Eval.observed_spine st spine == spine) "copied a plain spine";
      let call = Term.VCall (Term.erased, [], y) in
      let pending =
        Term.VPending
          {
            callee = Term.erased;
            arguments = [];
            reduct = Atomic.make (Some (st.Term.scope.generation, x));
          }
      in
      let fields = cells [ call; x; pending ] in
      let spine =
        Term.EApp { Term.operand_raw = pending }
        :: projection :: Term.spine_of [ call ]
      in
      assert_eq ~expected:(cells [ y; x; x ]) (Eval.observed_fields st fields);
      assert_eq
        ~expected:
          (Term.EApp { Term.operand_raw = x }
          :: projection :: Term.spine_of [ y ])
        (Eval.observed_spine st spine);
      List.iter
        (fun mode ->
          st.call_inference <- mode;
          require
            (Eval.observed_fields st fields == fields)
            "lost retained fields";
          require
            (Eval.observed_spine st spine == spine)
            "lost a retained spine")
        [ Term.Marked Term.Inference_ids.empty; Term.Lossy ])
