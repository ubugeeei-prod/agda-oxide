let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let cells, set, add, install, function_ =
  Eval_fixture_test.(cells, set, add, install, function_)

let naturals, numeral = Eval_fixture_test.(naturals, numeral)

(* A closed solution [λ _ y → 1000 + y] whose weak head costs a clause
   step per numeral, the metavariable holding it and its own context. *)
let solved_meta () =
  let st = Term.create ~max_depth:4096 ~max_steps:1_000_000 () in
  let _, zero, suc, plus = naturals st in
  let binder = Term.explicit "_" in
  let sum =
    Term.App (Term.App (Term.Def plus, numeral zero suc 1000), Term.Var 0)
  in
  let solution = Term.Lam (binder, Term.Lam (binder, sum)) in
  let meta = Term.fresh_meta st in
  st.Term.metas.(meta).Term.solution <- Some (Eval.eval st [] solution);
  let variable level =
    Term.EApp { Term.operand_raw = Term.VRigid (level, []) }
  in
  (st, meta, solution, variable)

let force_cost st value =
  let before = Term.remaining_steps st in
  let forced = Eval.force st value in
  (forced, before - Term.remaining_steps st)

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
      equal_int ~expected:0 (Term.depth st));
  it "should reuse a solution's weak head at its own context" (fun () ->
      let st, meta, _, variable = solved_meta () in
      let own = Term.VFlex (meta, [ variable 1; variable 0 ]) in
      let first, paid = force_cost st own in
      let again, reused = force_cost st own in
      require (paid >= 256) "the solution should be worth an instance";
      equal_int ~expected:1 reused;
      require (again == first) "lost the shared weak head";
      equal_int ~expected:0 (Term.depth st));
  it "should evaluate a cheap solution again" (fun () ->
      let st = Term.create ~max_depth:8 ~max_steps:1_000 () in
      let binder = Term.explicit "_" in
      let meta = Term.fresh_meta st in
      let solution = Term.Lam (binder, Term.Lam (binder, Term.Var 1)) in
      st.Term.metas.(meta).Term.solution <- Some (Eval.eval st [] solution);
      let variable level =
        Term.EApp { Term.operand_raw = Term.VRigid (level, []) }
      in
      let own = Term.VFlex (meta, [ variable 1; variable 0 ]) in
      assert_eq ~expected:(Term.VRigid (0, [])) (fst (force_cost st own));
      require
        (st.Term.metas.(meta).Term.instance = None)
        "kept a cheap instance";
      assert_eq ~expected:[] st.Term.instanced);
  it "should release instances on request" (fun () ->
      let st, meta, _, variable = solved_meta () in
      let own = Term.VFlex (meta, [ variable 1; variable 0 ]) in
      let _, paid = force_cost st own in
      ignore (force_cost st own);
      assert_eq ~expected:[ meta ] st.Term.instanced;
      Term.release_instances st;
      require
        (st.Term.metas.(meta).Term.instance = None)
        "kept a released instance";
      assert_eq ~expected:[] st.Term.instanced;
      equal_int ~expected:paid (snd (force_cost st own)));
  it "should evaluate any other spine again" (fun () ->
      let st, meta, _, variable = solved_meta () in
      let swapped = Term.VFlex (meta, [ variable 0; variable 1 ]) in
      let _, paid = force_cost st swapped in
      let _, again = force_cost st swapped in
      equal_int ~expected:paid again;
      let deeper = Term.VFlex (meta, [ variable 2; variable 1 ]) in
      let _, deeper_paid = force_cost st deeper in
      equal_int ~expected:paid deeper_paid);
  it "should forget an instance after a retraction" (fun () ->
      let st, meta, _, variable = solved_meta () in
      let own = Term.VFlex (meta, [ variable 1; variable 0 ]) in
      let _, paid = force_cost st own in
      Term.retract st [] ~count:(Term.meta_count st);
      equal_int ~expected:1 (snd (force_cost st own));
      let other = Term.fresh_meta st in
      Term.retract st [ (other, None) ] ~count:(Term.meta_count st);
      equal_int ~expected:paid (snd (force_cost st own));
      equal_int ~expected:1 (snd (force_cost st own));
      ignore (Term.fresh_meta st : int);
      Term.retract st [] ~count:(Term.meta_count st - 1);
      equal_int ~expected:paid (snd (force_cost st own)));
  it "should key an instance by solution and inference mode" (fun () ->
      let st, meta, solution, variable = solved_meta () in
      let own = Term.VFlex (meta, [ variable 1; variable 0 ]) in
      let _, paid = force_cost st own in
      st.Term.metas.(meta).Term.solution <- Some (Eval.eval st [] solution);
      equal_int ~expected:paid (snd (force_cost st own));
      st.call_inference <- Term.Lossy;
      let _, lossy = force_cost st own in
      require (lossy >= paid) "a unique instance answered a lossy force";
      equal_int ~expected:1 (snd (force_cost st own));
      st.call_inference <- Term.Marked Term.Inference_ids.empty;
      let _, marked = force_cost st own in
      require (marked >= paid) "a marked force reused an instance";
      equal_int ~expected:marked (snd (force_cost st own)));
  it "should force a pending call once outside trials" (fun () ->
      let st = Term.create () in
      st.Term.retain_calls <- true;
      let pair = add st "pair" set (function_ ()) in
      (* [pair A = A → A] binds its argument without matching. *)
      install st pair
        (Term.Bind
           (Term.Body (Term.Pi (Term.explicit "x", Term.Var 0, Term.Var 1))));
      let argument = Term.VRigid (0, []) in
      let pending () =
        match Eval.deferred_call pair [ argument ] with
        | Term.VCall (_, _, (Term.VPending cell as value)) -> (cell, value)
        | _ -> Test.fail "expected a pending call"
      in
      let cell, value = pending () in
      require (Atomic.get cell.Term.reduct = None) "computed early";
      (match Eval.force st value with
      | Term.VPi (_, domain, _) -> assert_eq ~expected:argument domain
      | _ -> Test.fail "expected the reduct");
      require (Atomic.get cell.reduct <> None) "the reduct was not kept";
      (* A fork, as a resumed checkpoint, computes its own reduct. *)
      let fork = Term.fork st ~fuel:1_000 in
      ignore (Eval.force fork value);
      (match Atomic.get cell.reduct with
      | Some (generation, _) ->
          equal_int ~expected:fork.Term.scope.generation generation
      | None -> Test.fail "the fork kept nothing");
      (* A trial can roll its solutions back, so it keeps nothing. *)
      let cell, value = pending () in
      st.solution_trail <- Some [];
      ignore (Eval.force st value);
      st.solution_trail <- None;
      require (Atomic.get cell.reduct = None) "a trial kept the reduct");
  it "should observe a retained call as its reduct in unique mode" (fun () ->
      let st = Term.create () in
      st.Term.retain_calls <- true;
      let alias = add st "alias" set (function_ ()) in
      install st alias (Term.Bind (Term.Body (Term.Var 0)));
      let argument = Term.VRigid (0, []) in
      let retained = Term.VCall (alias, Term.spine_of [ argument ], argument) in
      let pending = Eval.deferred_call alias [ argument ] in
      assert_eq ~expected:argument (Eval.observed st retained);
      assert_eq ~expected:argument (Eval.observed st pending);
      (match
         Eval.observed_spine st [ Term.EApp { Term.operand_raw = pending } ]
       with
      | [ Term.EApp { Term.operand_raw } ] ->
          assert_eq ~expected:argument operand_raw
      | _ -> Test.fail "expected one argument");
      (* Lossy inference reads the call itself. *)
      st.call_inference <- Term.Lossy;
      require
        (Eval.observed st retained == retained)
        "a lossy call was observed")
