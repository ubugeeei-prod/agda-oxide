let describe, assert_eq, fail = Test.(describe, assert_eq, fail)
let cases, make, env = Eval_jit_fixture_test.(cases, make, env)

let () =
  describe "Compiled EvalJIT applications" @@ fun it ->
  Iarray.iteri
    (fun index ((name, _, _) as case) ->
      it
        ("should preserve " ^ name ^ " in single and shared code")
        (fun () ->
          let st, meta, plan = make case in
          let single = Iarray.get Emitted_test.single index
          and shared = Iarray.get Emitted_test.batch index in
          let check env (fuel, depth) =
            let outcome f =
              let copy = { st with Term.fuel; depth } in
              let result =
                try
                  match f copy with
                  | Null -> fail "unexpected guard miss"
                  | This v -> Ok v
                with Term.Resource_exhausted reason -> Error reason
              in
              (result, copy.fuel, copy.depth)
            in
            let expected =
              outcome (fun s -> Eval.eval_meta_slice s meta env [] 2)
            in
            assert_eq ~expected
              (outcome (fun s -> Eval_jit.interpret plan s env));
            assert_eq ~expected
              (outcome (fun s ->
                   if Eval_jit.valid plan s ~arity:(List.length env) then
                     This (single s env (Eval_jit.operands plan))
                   else Null));
            assert_eq ~expected
              (outcome (fun s -> Eval_jit.Batch.run plan shared s env))
          in
          let inputs = [ env; List.rev env ] in
          let inputs =
            match Eval_jit.rule plan with
            | Eval_jit.Rules.Apply ->
                let id = Term.Lam (Term.explicit "x", Term.Var 0) in
                let fn = { Term.unforced = Eval.eval st [] id } in
                [ fn; fn ] :: [ List.hd env; fn ] :: inputs
            | _ -> inputs
          in
          List.iter
            (fun input ->
              List.iter (check input)
                [ (100, 0); (1, 0); (0, 0); (100, st.max_depth) ])
            inputs;
          let before = (st.fuel, st.depth) in
          st.metas.(meta).solution <- None;
          (match Eval_jit.Batch.run plan shared st env with
          | Null -> ()
          | This _ -> fail "entered stale code");
          assert_eq ~expected:before (st.fuel, st.depth)))
    cases
