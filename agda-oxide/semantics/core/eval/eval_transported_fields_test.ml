let require, equal_int, fail, assert_eq =
  Test.(require, equal_int, fail, assert_eq)

let cells, set, add = Eval_fixture_test.(cells, set, add)

let register it =
  it "should close dependent transport lines without expanding fixed evidence"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, _ = Eval_fixture_test.transport_fixture st in
        let observe = add st "observe" set Term.Axiom in
        let _, join, _ = Eval_fixture_test.glue_fixture st in
        let tree = Eval_fixture_test.shared_tree st join in
        let binder = Term.explicit "x" in
        let outer = Term.VRigid (0, []) and point = Term.VRigid (1, []) in
        let endpoint n = Term.VDef (n, []) in
        let zero = endpoint names.endpoints.zero
        and one = endpoint names.endpoints.one in
        let body =
          Term.App
            ( Term.App (Term.App (Term.Def observe, Term.Var 3), Term.Var 1),
              Term.Var 0 )
        in
        let closure =
          {
            Term.env =
              cells
                [
                  point;
                  outer;
                  Term.VLam
                    (binder, { Term.env = cells [ outer ]; body = tree 8 });
                ];
            body;
          }
        in
        let identity = Eval.eval st [] (Term.Lam (binder, Term.Var 0)) in
        let result () =
          Eval.transport_function st observe names 1 Term.zero_level
            Term.Unknown_levels zero identity `Interval closure one
        in
        let second () =
          Eval.transport_second st observe names 1 zero Term.zero_level point
            Term.zero_level
            (Term.VLam (binder, closure))
            outer one
        in
        let move mode run =
          st.call_inference <- mode;
          let before = Term.remaining_steps st in
          match run () with
          | Term.VDef (_, [ _; _; Term.EApp line; _ ]) ->
              (before - Term.remaining_steps st, Eval.force_operand st line)
          | _ -> fail "missing result line"
        in
        let compare run =
          let slow, ordinary =
            move (Term.Marked Term.Inference_ids.empty) run
          in
          let fast, closed = move Term.Lossy run in
          require (fast < slow) "expanded the independent evidence";
          List.iter
            (fun at ->
              let read line = Eval.quote st 2 (Eval.apply st line at) in
              assert_eq ~expected:(read ordinary) (read closed))
            [ zero; one; point ];
          equal_int ~expected:0 (Term.depth st)
        in
        compare result;
        compare second
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ])
