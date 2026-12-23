let assert_eq, fail = Test.(assert_eq, fail)

(* A balanced neutral tree of the given depth. Each copy shares its own
   subtrees, but two copies share nothing, so a structural comparison of
   two copies visits every path. Equal neighbors would be compared once. *)
let rec tree depth =
  if depth = 0 then Term.VRigid (0, [])
  else
    let child = { Term.operand_raw = tree (depth - 1) } in
    let between = { Term.operand_raw = Term.VRigid (0, []) } in
    Term.VRigid (1, [ Term.EApp child; Term.EApp between; Term.EApp child ])

let call id arguments result =
  Term.VCall
    ( id,
      List.rev_map
        (fun value -> Term.EApp { Term.operand_raw = value })
        arguments,
      result )

let pair_of st field =
  let arrow a b = Term.Pi (Term.explicit "x", a, b) in
  let slot name = (name, false, fun _ -> field) in
  let data, constructor =
    Unify_fixture_test.record_fixture st ~name:"Pair" ~parameters:0
      Unify_fixture_test.set
      (fun data -> arrow field (arrow field (Term.Def data)))
      [ slot "fst"; slot "snd" ]
  in
  (Term.Def data, fun t -> Term.App (Term.App (Term.Con constructor, t), t))

let register it =
  it "should match deferred images by completed callee and original arguments"
    (fun () ->
      let st = Term.create () in
      let make name =
        let set = Unify_fixture_test.set in
        Unify_fixture_test.function_of st name
          (Term.Pi (Term.explicit "x", set, set))
          (Term.Bind (Term.Body (Term.Var 0)))
      in
      let f = make "f" and g = make "g" in
      st.scope.completed_globals <- Term.global_count st;
      let late = make "late" in
      let image callee i =
        let arguments = Term.spine_of [ Term.VRigid (i, []) ] in
        Term.VPending { callee; arguments; reduct = Atomic.make None }
      in
      let matches id other i =
        let left = image id 0 in
        Unify.matching_equations st 256 left left (image id 0) (image other i)
      in
      assert_eq ~expected:true (matches f f 0);
      assert_eq ~expected:false (matches f f 1);
      assert_eq ~expected:false (matches f g 0);
      assert_eq ~expected:false (matches late late 0);
      let body = Term.Var 1 in
      let capture callee i =
        { Term.body; env = [ { Term.operand_raw = image callee i } ] }
      in
      (* Captures leave distinct pending cells to ordinary conversion. *)
      let defers inference =
        st.call_inference <- inference;
        assert_eq ~expected:false
          (Unify.same_captures st (capture f 0) (capture f 0));
        assert_eq ~expected:false
          (Unify.matching_captures st 256 (capture f 0) (capture f 0));
        let shared = capture f 0 in
        assert_eq ~expected:true (Unify.same_captures st shared shared)
      in
      List.iter defers [ Term.Unique; Term.Lossy ]);
  it "should reuse large comparisons before solving and drop them on assignment"
    (fun () ->
      let module Transport = Unify.Transport in
      let st = Term.create () in
      st.call_inference <- Term.Unique;
      let m = Term.fresh_meta st in
      let visits = ref 0 in
      let value i j = call 0 [ Term.VRigid (i, []) ] (Term.VRigid (j, [])) in
      let compare ?(cost = Transport.admission) i j =
        Transport.compare_calls st Unify.Solve 3 (value 0 0) (value i j)
          (fun () ->
            incr visits;
            Term.charge st cost)
      in
      Eval.with_record_lines st (fun () ->
          Transport.with_call_checks st (fun () ->
              compare ~cost:(Transport.admission - 1) 1 1;
              compare 1 1;
              compare 1 1;
              assert_eq ~expected:2 !visits;
              compare 1 2;
              compare 2 1;
              assert_eq ~expected:4 !visits;
              Unify.set_solution st m Unify_fixture_test.set_value;
              compare 1 1;
              compare 1 1;
              assert_eq ~expected:5 !visits)));
  it "should recheck both retained call arguments and images after a solve"
    (fun () ->
      let module Transport = Unify.Transport in
      let st = Term.create () in
      st.call_inference <- Term.Unique;
      let m = Term.fresh_meta st and n = Term.fresh_meta st in
      let visits = ref 0 in
      let value i j = call 0 [ Term.VRigid (i, []) ] (Term.VRigid (j, [])) in
      let check i j =
        Transport.compare_calls st Unify.Solve 3 (value 0 0) (value i j)
          (fun () ->
            incr visits;
            Term.charge st Transport.copy_admission)
      in
      Eval.with_record_lines st (fun () ->
          Transport.with_call_checks st (fun () ->
              check 1 1;
              check 1 1;
              assert_eq ~expected:2 !visits;
              Unify.set_solution st m Unify_fixture_test.set_value;
              check 1 1;
              check 1 1;
              assert_eq ~expected:3 !visits;
              check 2 1;
              check 1 2;
              assert_eq ~expected:5 !visits;
              Unify.set_solution st n Unify_fixture_test.set_value;
              check 1 1;
              assert_eq ~expected:6 !visits)));
  it "should limit optional inspection of a discarded neutral argument"
    (fun () ->
      let st = Term.create ~max_steps:49152 () in
      st.call_inference <- Term.Unique;
      st.retain_calls <- true;
      let set = Unify_fixture_test.set in
      let pair, both = pair_of st set in
      let pi body = Term.Pi (Term.explicit "x", set, body) in
      let duplicate =
        Unify_fixture_test.function_of st "duplicate"
          (pi (pi pair))
          (Term.Bind (Term.Bind (Term.Body (both (Term.Var 0)))))
      in
      st.scope.completed_globals <- Term.global_count st;
      let call i =
        Eval.apply_global st duplicate [ tree 16; Term.VRigid (i, []) ]
      in
      let left = call 0 and right = call 1 in
      let start = st.fuel in
      Unify.equate st 2 left (call 0);
      Test.require
        (start - st.fuel >= 16384)
        "did not reach the inspection limit";
      assert_eq ~expected:0 st.depth;
      assert_eq ~expected:0 st.argument_depth;
      assert_eq ~expected:[] st.postponed;
      (match Unify.equate st 2 left right with
      | () -> fail "a partial inspection certified unequal images"
      | exception Term.Mismatch -> ());
      assert_eq ~expected:[] st.postponed;
      assert_eq ~expected:0 st.argument_depth);
  it
    "should inspect all inputs to a completed lossy call before opening its \
     image" (fun () ->
      let check eval_mode =
        let module F = Unify_fixture_test in
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let x = Term.explicit "x" in
        let arrow a b = Term.Pi (x, a, b) in
        let fn = arrow F.set F.set in
        let select, _ = F.selection ~result_type:(fun _ -> fn) st in
        let head =
          match Eval.force st (select (F.variable 0) (F.variable 3)) with
          | Term.VBlocked (id, _, _) -> id
          | _ -> fail "expected a blocked selection"
        in
        let choice =
          match (Term.global st head).type_ with
          | Term.Pi (_, c, _) -> c
          | _ -> fail "expected a choice parameter"
        in
        let pair, both = pair_of st fn in
        let wrap =
          Term.add_global st ~name:"wrap" ~type_:(arrow fn fn)
            ~type_value:(F.eval st [] (arrow fn fn))
            Term.Axiom
        in
        let rec duplicate = function
          | 0 -> Term.App (Term.Var 1, Term.Var 0)
          | n ->
              let arg = duplicate (n - 1) in
              Term.App (Term.App (Term.Var 2, arg), arg)
        in
        let body = Term.Lam (x, duplicate 7) in
        let make name result image =
          F.function_of st name
            (arrow choice
               (arrow F.set (arrow (arrow F.set fn) (arrow fn result))))
            (Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body image)))))
        in
        let blocked = Term.App (Term.App (Term.Def head, Term.Var 3), body) in
        let early = make "early" fn blocked in
        let record = make "record" pair (both body) in
        let wrapped = make "wrapped" fn (Term.App (Term.Def wrap, body)) in
        st.scope.completed_globals <- Term.global_count st;
        let late = make "late" fn blocked in
        let eta i =
          F.eval st
            [ F.variable i ]
            (Term.Lam (x, Term.App (Term.Var 1, Term.Var 0)))
        in
        let apply ?(unused = F.variable 1) id arg =
          let args = [ F.variable 0; unused; F.variable 2; arg ] in
          let image = Eval.force st (Eval.apply_global st id args) in
          Term.spine_of [ Term.VCall (id, Term.spine_of args, image) ]
        in
        let compare expected l r =
          let start = st.fuel in
          assert_eq ~expected (Unify.check_spine st Unify.Solve 5 l r);
          start - st.fuel
        in
        let m = Term.fresh_meta st in
        Eval.with_record_lines st (fun () ->
            List.iter
              (fun id ->
                let l = apply id (F.variable 3) and r = apply id (eta 3) in
                Test.require (compare true l r < 96) "expanded a completed call";
                Test.require
                  (compare true r l < 96)
                  "expanded the opposite call";
                ignore (compare false l (apply id (eta 4)));
                ignore
                  (compare true l
                     (apply ~unused:(Term.VFlex (m, [])) id (eta 3))))
              [ early; record; wrapped ];
            let l = apply late (F.variable 3) and r = apply late (eta 3) in
            Test.require (compare true l r > 96) "used an unfinished call";
            assert_eq ~expected:false (Term.meta_solved st m);
            assert_eq ~expected:[] st.postponed;
            assert_eq ~expected:0 st.depth)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should reuse completed constructor and blocked comparisons after a solve"
    (fun () ->
      let module Transport = Unify.Transport in
      let st = Term.create () in
      st.call_inference <- Term.Unique;
      let id, _, _ = Unify_fixture_test.pair st ~irrelevant:false in
      let pair i =
        Term.VCon (id, Unify_fixture_test.cells [ tree 2; Term.VRigid (i, []) ])
      in
      let m = Term.fresh_meta st and n = Term.fresh_meta st in
      let visits = ref 0 in
      let check ?(level = 3) ?(cost = Transport.copy_admission) i j action =
        Transport.compare_calls st Unify.Solve level (pair i) (pair j)
          (fun () ->
            incr visits;
            Term.charge st cost;
            action ())
      in
      let plain () = () in
      let same () = check 0 1 plain in
      Eval.with_record_lines st (fun () ->
          Transport.with_call_checks st (fun () ->
              same ();
              same ();
              assert_eq ~expected:2 !visits;
              Unify.set_solution st m Unify_fixture_test.set_value;
              check ~cost:(Transport.copy_admission - 1) 0 1 plain;
              check 0 1 (fun () -> ignore (Unify.observed_arguments st));
              Unify_fixture_test.mismatch (fun () ->
                  check 0 1 (fun () -> raise Term.Mismatch));
              same ();
              same ();
              assert_eq ~expected:6 !visits;
              check 1 0 plain;
              check 0 2 plain;
              check ~level:4 0 1 plain;
              st.scope.reading_endpoint <- true;
              same ();
              st.scope.reading_endpoint <- false;
              assert_eq ~expected:10 !visits;
              Unify.set_solution st n Unify_fixture_test.set_value;
              same ();
              same ();
              assert_eq ~expected:11 !visits;
              let run blocker =
                let blocked i =
                  Term.VBlocked
                    (id, Term.spine_of [ Term.VRigid (i, []) ], blocker)
                in
                Transport.compare_calls st Unify.Solve 3 (blocked 0) (blocked 1)
                  (fun () ->
                    incr visits;
                    Term.charge st Transport.copy_admission)
              in
              run Term.rigid;
              run Term.rigid;
              run m;
              assert_eq ~expected:13 !visits));
      Test.require (st.scope.call_checks = Null) "retained a solved equation");
  it "should keep a completed wide record only for a fresh full pattern"
    (fun () ->
      let check eval_mode =
        let module F = Unify_fixture_test in
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let n, zero, suc = F.naturals st in
        let nat = Term.Def n in
        let fields =
          List.init 9 (fun i ->
              ("field" ^ string_of_int i, false, fun _ -> nat))
        in
        let record, constructor =
          F.record_fixture st ~name:"Wide" ~parameters:0 F.set
            (fun r ->
              List.fold_right
                (fun _ t -> Term.Pi (Term.explicit "x", nat, t))
                fields (Term.Def r))
            fields
        in
        let body value =
          List.fold_left
            (fun t _ -> Term.App (t, value))
            (Term.Con constructor) fields
        in
        let make name =
          F.function_of st name (Term.Def record)
            (Term.Body (body (Term.Con zero)))
        in
        let early = make "early" in
        let old = Term.fresh_meta st in
        st.scope.completed_globals <- Term.global_count st;
        st.scope.completed_metas <- Term.meta_count st;
        let late = make "late" in
        let target m = Term.VFlex (m, Term.spine_of [ F.variable 0 ]) in
        let equate m id swap =
          let a = target m and b = Eval.apply_global st id [] in
          if swap then Unify.equate st 1 b a else Unify.equate st 1 a b
        in
        let folded m =
          match st.metas.(m).solution with
          | Some (Term.VLam (_, { body = Term.Def _; _ })) -> true
          | Some (Term.VLam _) -> false
          | _ -> fail "expected a solved pattern"
        in
        let m = Term.fresh_meta st in
        assert_eq ~expected:Unify.Fits
          (Unify.trial ~commit:false st (fun () -> equate m early false));
        assert_eq ~expected:false (Term.meta_solved st m);
        equate m early false;
        assert_eq ~expected:true (folded m);
        let other = Term.fresh_meta st in
        equate other early true;
        assert_eq ~expected:true (folded other);
        let changed =
          F.eval st [] (body (Term.App (Term.Con suc, Term.Con zero)))
        in
        F.mismatch (fun () -> Unify.equate st 1 (target m) changed);
        equate old early false;
        assert_eq ~expected:false (folded old);
        let recent = Term.fresh_meta st in
        equate recent late true;
        assert_eq ~expected:false (folded recent)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should inspect a completed map only after both calls are rigidly stuck"
    (fun () ->
      let check eval_mode =
        let module F = Unify_fixture_test in
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let x = Term.explicit "x" in
        let arrow a b = Term.Pi (x, a, b) in
        let fn = arrow F.set F.set in
        let select, _ = F.selection ~result_type:(fun _ -> fn) st in
        let id =
          match Eval.force st (select (F.variable 0) (F.variable 2)) with
          | Term.VBlocked (id, _, _) -> id
          | _ -> fail "expected a stuck selection"
        in
        let choice =
          match (Term.global st id).type_ with
          | Term.Pi (_, c, _) -> c
          | _ -> fail "expected a choice domain"
        in
        let rec duplicate = function
          | 0 -> Term.App (Term.Var 1, Term.Var 0)
          | n ->
              let arg = duplicate (n - 1) in
              Term.App (Term.App (Term.Var 2, arg), arg)
        in
        let make name =
          let image =
            Term.App
              (Term.App (Term.Def id, Term.Var 2), Term.Lam (x, duplicate 8))
          in
          F.function_of st name
            (arrow choice (arrow (arrow F.set fn) (arrow fn fn)))
            (Term.Bind (Term.Bind (Term.Bind (Term.Body image))))
        in
        let early = make "early" in
        st.scope.completed_globals <- Term.global_count st;
        let late = make "late" in
        let eta i =
          F.eval st
            [ F.variable i ]
            (Term.Lam (x, Term.App (Term.Var 1, Term.Var 0)))
        in
        let apply id arg =
          let v = Eval.apply_global st id [ F.variable 0; F.variable 1; arg ] in
          ignore (Eval.force st v);
          Term.spine_of [ v ]
        in
        let compare (mode @ local) expected l r =
          let start = st.fuel in
          assert_eq ~expected (Unify.check_spine st mode 4 l r);
          start - st.fuel
        in
        let l = apply early (F.variable 2) and r = apply early (eta 2) in
        let late_l = apply late (F.variable 2)
        and late_r = apply late (eta 2) in
        let m = Term.fresh_meta st in
        Eval.with_record_lines st (fun () ->
            assert_eq ~expected:true (compare Unify.Solve true l r < 64);
            assert_eq ~expected:true (compare (Unify.inspect st) true r l < 64);
            assert_eq ~expected:true
              (compare Unify.Solve true late_l late_r > 64);
            ignore (compare Unify.Solve false l (apply early (eta 3)));
            ignore
              (compare (Unify.inspect st) false l
                 (apply early (Term.VFlex (m, []))));
            assert_eq ~expected:false (Term.meta_solved st m);
            assert_eq ~expected:[] st.postponed;
            assert_eq ~expected:0 st.depth)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should inspect eta-equal arguments of completed calls before duplication"
    (fun () ->
      let check eval_mode =
        let eval, variable = Unify_fixture_test.(eval, variable) in
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let set = Unify_fixture_test.set in
        let x = Term.explicit "x" in
        let arrow a b = Term.Pi (x, a, b) in
        let rec duplicate = function
          | 0 -> Term.App (Term.Var 1, Term.Var 0)
          | n ->
              let arg = duplicate (n - 1) in
              Term.App (Term.App (Term.Var 2, arg), arg)
        in
        let fn = arrow set set in
        let pair, both = pair_of st fn in
        let make name =
          Unify_fixture_test.function_of st name
            (arrow (arrow set fn) (arrow fn pair))
            (Term.Bind
               (Term.Bind (Term.Body (both (Term.Lam (x, duplicate 8))))))
        in
        let early = make "early" in
        st.scope.completed_globals <- Term.global_count st;
        let late = make "late" in
        let eta i =
          eval st
            [ variable i ]
            (Term.Lam (x, Term.App (Term.Var 1, Term.Var 0)))
        in
        let call id arg = Eval.apply_global st id [ variable 0; arg ] in
        let compare expected a b =
          let l = Term.spine_of [ a ] and r = Term.spine_of [ b ] in
          let start = st.fuel in
          assert_eq ~expected (Unify.check_spine st Unify.Solve 3 l r);
          start - st.fuel
        in
        let l = call early (variable 1) and r = call early (eta 1) in
        assert_eq ~expected:true (compare true l r < 64);
        assert_eq ~expected:true (compare true r l < 64);
        assert_eq ~expected:true
          (compare true (call late (variable 1)) (call late (eta 1)) > 64);
        ignore (compare false l (call early (eta 2)));
        let constant =
          Unify_fixture_test.function_of st "ignored" (arrow set pair)
            (Term.Bind (Term.Body (both (Term.Lam (x, Term.Var 0)))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let m = Term.fresh_meta st in
        let call arg = Eval.apply_global st constant [ arg ] in
        let hole = call (Term.VFlex (m, [])) and other = call (variable 1) in
        ignore (compare true hole other);
        ignore (compare true other hole);
        assert_eq ~expected:false (Term.meta_solved st m);
        assert_eq ~expected:[] st.postponed;
        assert_eq ~expected:0 st.depth
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should skip unused arguments once an erased input requires replay"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      st.call_inference <- Term.Unique;
      st.retain_calls <- true;
      let set = Unify_fixture_test.set in
      let pair, both = pair_of st set in
      let pi body = Term.Pi (Term.explicit "x", set, body) in
      let duplicate =
        Unify_fixture_test.function_of st "duplicate"
          (pi (pi pair))
          (Term.Bind (Term.Bind (Term.Body (both (Term.Var 1)))))
      in
      st.scope.completed_globals <- Term.global_count st;
      let call value =
        Eval.apply_global st duplicate
          [ Term.VDef (Term.erased, Term.spine_of [ value ]); tree 16 ]
      in
      let m = Term.fresh_meta st in
      Term.mark_irrelevant_goal st m;
      let hole = Term.VFlex (m, []) and proof = Unify_fixture_test.set_value in
      let left = call hole and right = call proof in
      Unify.equate st 2 left right;
      assert_eq ~expected:proof (Eval.force st hole);
      assert_eq ~expected:[] st.postponed;
      assert_eq ~expected:0 st.depth;
      assert_eq ~expected:0 st.argument_depth);
  it "should replay an erased evidence request on the call images" (fun () ->
      let check swap =
        let st = Term.create () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let set = Unify_fixture_test.set in
        let pair, both = pair_of st set in
        let duplicate =
          Unify_fixture_test.function_of st "duplicate"
            (Term.Pi (Term.explicit "x", set, pair))
            (Term.Bind (Term.Body (both (Term.Var 0))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let call value =
          Eval.apply_global st duplicate
            [ Term.VDef (Term.erased, Term.spine_of [ value ]) ]
        in
        let m = Term.fresh_meta st in
        Term.mark_irrelevant_goal st m;
        let hole = Term.VFlex (m, [])
        and proof = Unify_fixture_test.set_value in
        let left = call hole and right = call proof in
        assert_eq ~expected:true (Unify.convertible st 0 left right);
        assert_eq ~expected:false (Term.meta_solved st m);
        if swap then Unify.equate st 0 right left
        else Unify.equate st 0 left right;
        assert_eq ~expected:proof (Eval.force st hole);
        assert_eq ~expected:[] st.postponed
      in
      List.iter check [ false; true ]);
  it "should contract only a complete eta expansion of the same meta" (fun () ->
      let module Fixture = Unify_fixture_test in
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let field name = (name, false, fun _ -> Fixture.set) in
        let data, constructor =
          Fixture.record_fixture st ~name:"Pair" ~parameters:0 Fixture.set
            (fun id ->
              Term.Pi
                ( Term.explicit "a",
                  Fixture.set,
                  Term.Pi (Term.explicit "b", Fixture.set, Term.Def id) ))
            [ field "first"; field "last" ]
        in
        let info = Term.datatype_info st data in
        let m = Term.fresh_meta st and n = Term.fresh_meta st in
        let variable = Fixture.variable 0 in
        let component meta i =
          Term.VFlex
            ( meta,
              [
                Term.EProj (i, info.projections.(i));
                Term.EApp { Term.operand_raw = variable };
              ] )
        in
        let compare a b =
          let record = Term.VCon (constructor, Fixture.cells [ b; a ]) in
          let result =
            Unify.trial ~commit:false st (fun () ->
                Unify.unify_argument st Unify.Solve 1 record variable)
          in
          assert_eq ~expected:false (Term.meta_solved st m);
          assert_eq ~expected:false (Term.meta_solved st n);
          assert_eq ~expected:[] st.postponed;
          result
        in
        let a = component m 0 and b = component m 1 in
        assert_eq ~expected:Unify.Fits (compare a b);
        assert_eq ~expected:Unify.Waits (compare b a);
        assert_eq ~expected:Unify.Waits (compare a (component n 1));
        assert_eq ~expected:Unify.Waits (compare a a);
        st.call_inference <- Term.Unique;
        assert_eq ~expected:Unify.Waits (compare a b)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should equate retained calls with the same arguments before unfolding"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let expensive () = Unify.equate st 2 (tree 40) (tree 40) in
      (match expensive () with
      | () -> fail "two unfolded copies compared within the budget"
      | exception Term.Resource_exhausted _ -> ());
      let st = Term.create ~max_steps:4096 () in
      Unify.equate st 2
        (call 7 [ Term.VRigid (0, []) ] (tree 40))
        (call 7 [ Term.VRigid (0, []) ] (tree 40)));
  it "should read solved metavariables among the arguments" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let meta = Term.fresh_meta st in
      let closed = Term.VSort (Term.VUniverse Term.zero_level) in
      Unify.equate st 0 (Term.VFlex (meta, [])) closed;
      assert_eq ~expected:true (Term.meta_solved st meta);
      Unify.equate st 2
        (call 7 [ Term.VFlex (meta, []) ] (tree 40))
        (call 7 [ closed ] (tree 40)));
  it "should compare the unfolded values when the arguments differ" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      Unify.equate st 2
        (call 7 [ Term.VRigid (0, []) ] (Term.VRigid (1, [])))
        (call 7 [ Term.VRigid (1, []) ] (Term.VRigid (1, [])));
      assert_eq ~expected:true
        (match
           Unify.equate st 2
             (call 7 [ Term.VRigid (0, []) ] (Term.VRigid (0, [])))
             (call 7 [ Term.VRigid (1, []) ] (Term.VRigid (1, [])))
         with
        | () -> false
        | exception Term.Mismatch -> true);
      (* Agda distinguishes the two float zeros, unlike OCaml's [=]. *)
      let zero sign = Term.VLit (Term.Float (Float.copy_sign 0. sign)) in
      assert_eq ~expected:true
        (match
           Unify.equate st 2
             (call 7 [ zero 1. ] (zero 1.))
             (call 7 [ zero (-1.) ] (zero (-1.)))
         with
        | () -> false
        | exception Term.Mismatch -> true);
      (* A different head is never compared by its arguments. *)
      assert_eq ~expected:true
        (match
           Unify.equate st 2
             (call 7 [ Term.VRigid (0, []) ] (Term.VRigid (0, [])))
             (call 8 [ Term.VRigid (0, []) ] (Term.VRigid (1, [])))
         with
        | () -> false
        | exception Term.Mismatch -> true))
