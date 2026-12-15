module Jit = Eval_jit
module Fixture = Eval_jit_fixture_test
module Emitted = Emitted_test

let describe, assert_eq, fail = Test.(describe, assert_eq, fail)
let cases, make, env = Fixture.(cases, make, env)

let outcome (st : Term.t) fuel depth f =
  let copy = { st with Term.fuel; depth } in
  let result =
    try
      match f copy with Null -> fail "unexpected guard miss" | This v -> Ok v
    with Term.Resource_exhausted reason -> Error reason
  in
  (result, copy.fuel, copy.depth)

let () =
  describe "Compiled EvalJIT applications" @@ fun it ->
  Iarray.iteri
    (fun index ((name, _, _) as case) ->
      it
        ("should preserve " ^ name ^ " in single and shared code")
        (fun () ->
          let st, meta, plan = make case in
          let single = Iarray.get Emitted.single index
          and shared = Iarray.get Emitted.batch index in
          let check env (fuel, depth) =
            let outcome = outcome st fuel depth in
            let expected =
              outcome (fun s -> Eval.eval_meta_slice s meta env [] 2)
            in
            assert_eq ~expected (outcome (fun s -> Jit.interpret plan s env));
            assert_eq ~expected
              (outcome (fun s ->
                   if Jit.valid plan s ~arity:(List.length env) then
                     This (single s env (Jit.operands plan))
                   else Null));
            assert_eq ~expected
              (outcome (fun s -> Jit.Batch.run plan shared s env))
          in
          let inputs = [ env; List.rev env ] in
          let inputs =
            match Jit.rule plan with
            | Jit.Rules.Apply ->
                let id = Term.Lam (Term.explicit "x", Term.Var 0) in
                let fn = { Term.operand_raw = Eval.eval st [] id } in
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
          (match Jit.Batch.run plan shared st env with
          | Null -> ()
          | This _ -> fail "entered stale code");
          assert_eq ~expected:before (st.fuel, st.depth)))
    cases;
  Iarray.iteri
    (fun index (name, nested, capture) ->
      it
        ("should " ^ name ^ " only behind the current guards")
        (fun () ->
          let st, h, meta, base, plan = Fixture.make_edge ~nested ~capture in
          let code = Iarray.get Emitted.edges index in
          let binder = Fixture.binder in
          let fn captures k =
            Eval.eval st captures (Term.Lam (binder, Term.Var k))
          in
          let id = fn [] 0 and outer = fn env 1 and other = fn env 2 in
          let blocker = Term.fresh_meta st in
          let blocked = Term.VBlocked (h, [], blocker) in
          let check inner f =
            let input =
              [ { Term.operand_raw = inner }; { Term.operand_raw = f } ]
            in
            let check_budget (fuel, depth) =
              let trial = outcome st fuel depth in
              let expected =
                trial (fun s -> Eval.eval_meta_slice s meta input [] 2)
              in
              assert_eq ~expected (trial (fun s -> Jit.interpret base s input));
              assert_eq ~expected (trial (fun s -> Jit.interpret plan s input));
              assert_eq ~expected
                (trial (fun s -> Jit.Batch.run plan code s input))
            in
            List.iter check_budget
              [
                (2, 0); (1, 0); (0, 0); (1, st.max_depth - 1); (1, st.max_depth);
              ]
          in
          let exercise inner =
            List.iter (check inner)
              [ id; outer; other; fn (List.rev env) 1; Term.VRigid (2, []) ]
          in
          List.iter exercise
            [
              Term.VDef (h, []);
              Term.VRigid (3, []);
              id;
              blocked;
              Term.VFlex (blocker, []);
            ];
          (* Waking the blocker costs a tick even when the outer closure
             ignores the result. Repeating a failed guard must not replay it. *)
          st.metas.(blocker).solution <- Some id;
          exercise blocked;
          st.metas.(blocker).solution <- None;
          exercise blocked;
          let saved = st.metas.(meta).solution in
          st.metas.(meta).solution <- None;
          (match Jit.Batch.run plan code st env with
          | Null -> ()
          | This _ -> fail "entered a rolled back edge");
          st.metas.(meta).solution <- saved;
          exercise id))
    Fixture.edge_cases
