let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let cells, set, add, install, function_ =
  Eval_fixture_test.(cells, set, add, install, function_)

let register it =
  it "should avoid constructing a discarded partial field spine" (fun () ->
      let iterations = 100_000 in
      let st = Term.create ~max_steps:(iterations * 2) ~max_depth:1 () in
      let id = add st "field" set (function_ ()) in
      let tree =
        Term.Bind
          (Term.Bind (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, id)))))
      in
      install st id tree;
      (Term.global st id).Term.call_plan <- Term.compile_call tree;
      let body = Term.App (Term.App (Term.Def id, Term.Var 1), Term.Var 0) in
      let env =
        [
          { Term.operand_raw = Term.VRigid (2, []) };
          { Term.operand_raw = Term.VRigid (1, []) };
        ]
      in
      let result = Term.VRigid (9, []) in
      let args = [ Term.VCon (0, [ { Term.operand_raw = result } ]) ] in
      Test.measure_allocation "resumed_field" ~iterations ~expected:iterations
        (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.case_body st body env args == result then incr hits
          done;
          !hits);
      equal_int ~expected:0 (Term.depth st);
      equal_int ~expected:0 (Term.remaining_steps st));
  it "should preserve every argument and the captured environment" (fun () ->
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let binder = Term.explicit "_" in
      let value i = Term.VLit (Term.Nat i) in
      for count = 1 to 8 do
        let arguments = List.init count (fun i -> value (i + 1)) in
        for index = 0 to count do
          let term =
            List.fold_left
              (fun body _ -> Term.Lam (binder, body))
              (Term.Var index) arguments
          in
          let fn = Eval.eval st (cells [ value 0 ]) term in
          let actual = Eval.apply_all st fn arguments in
          assert_eq ~expected:(value (count - index)) actual;
          equal_int ~expected:0 (Term.depth st)
        done
      done);
  it "should index the captured environment beyond the supplied arguments"
    (fun () ->
      let binder = Term.explicit "_" in
      let outer = Term.VRigid (0, []) in
      let select index =
        let st = Term.create ~max_depth:1 ~max_steps:0 () in
        let fn =
          Eval.eval st
            (cells [ Term.VLit (Term.Nat 1); outer ])
            (Term.Lam (binder, Term.Lam (binder, Term.Var index)))
        in
        Eval.apply_all st fn [ Term.VLit (Term.Nat 2); Term.VLit (Term.Nat 3) ]
      in
      require (select 3 == outer) "lost the captured value";
      List.iter
        (fun index ->
          raises ~expected:"unbound variable"
            ~matches:(function
              | Term.Internal "unbound variable" -> true | _ -> false)
            (fun () -> ignore (select index)))
        [ -1; 4; max_int ]);
  it "should project a neutral argument without allocating an environment"
    (fun () ->
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let binder = Term.explicit "_" in
      let fn =
        Eval.eval st []
          (Term.Lam (binder, Term.Lam (binder, Term.Lam (binder, Term.Var 1))))
      in
      let selected = Term.VRigid (0, []) in
      let arguments =
        Sys.opaque_identity
          [ Term.VLit (Term.Nat 1); selected; Term.VLit (Term.Nat 3) ]
      in
      let iterations = 100_000 in
      Test.measure_allocation "curried_projection" ~iterations
        ~expected:iterations (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.apply_all st fn arguments == selected then incr hits
          done;
          !hits);
      equal_int ~expected:0 (Term.depth st);
      equal_int ~expected:0 (Term.remaining_steps st));
  it "should bind only the consumed prefix before applying a computed closure"
    (fun () ->
      let st = Term.create ~max_depth:2 ~max_steps:0 () in
      let binder = Term.explicit "_" in
      let identity = Term.Lam (binder, Term.Var 0) in
      let body = Term.App (identity, Term.Lam (binder, Term.Var 3)) in
      let fn =
        Eval.eval st []
          (Term.Lam (binder, Term.Lam (binder, Term.Lam (binder, body))))
      in
      let first = Term.VRigid (0, []) in
      let args =
        [
          first;
          Term.VLit (Term.Nat 2);
          Term.VLit (Term.Nat 3);
          Term.VLit (Term.Nat 4);
        ]
      in
      require (Eval.apply_all st fn args == first) "lost the first binder";
      equal_int ~expected:0 (Term.depth st));
  it "should keep the final curried body inside its depth limit" (fun () ->
      let binder = Term.explicit "_" in
      let rec wrap n term =
        if n = 0 then term else wrap (n - 1) (Term.Lam (binder, term))
      in
      let count = 128 in
      let nested = Term.App (Term.Lam (binder, Term.Var count), Term.Var 0) in
      let term = wrap count nested in
      let arguments = List.init count (fun i -> Term.VLit (Term.Nat i)) in
      let run st = Eval.apply_all st (Eval.eval st [] term) arguments in
      raises ~expected:"nested application depth"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (run (Term.create ~max_depth:1 ())));
      let st = Term.create ~max_depth:2 ~max_steps:0 () in
      assert_eq ~expected:(Term.VLit (Term.Nat 0)) (run st);
      equal_int ~expected:0 (Term.depth st));
  it "should release curried depth before applying surplus arguments" (fun () ->
      let binder = Term.explicit "_" in
      let first = Term.Lam (binder, Term.Lam (binder, Term.Var 1)) in
      let identity = Term.Lam (binder, Term.Var 0) in
      let call = Term.App (Term.App (first, identity), Term.Lit (Term.Nat 5)) in
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let result = Eval.eval st [] (Term.App (call, Term.Lit (Term.Nat 13))) in
      assert_eq ~expected:(Term.VLit (Term.Nat 13)) result;
      equal_int ~expected:0 (Term.depth st))
