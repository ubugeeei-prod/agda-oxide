let require, equal_int, fail, assert_eq =
  Test.(require, equal_int, fail, assert_eq)

let set, set_value, eval, variable =
  Unify_fixture_test.(set, set_value, eval, variable)

let mismatch, record_fixture = Unify_fixture_test.(mismatch, record_fixture)

let selection, datatype_family, naturals, pair =
  Unify_fixture_test.(selection, datatype_family, naturals, pair)

let enumeration, function_of, on_nat =
  Unify_fixture_test.(enumeration, function_of, on_nat)

let register it =
  it "should keep a scoped call when solving a sparse pattern through an alias"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.retain_calls <- true;
        st.call_inference <- Term.Unique;
        let rec bind n ty tree =
          if n = 0 then function_of st "last" ty tree
          else
            bind (n - 1) (Term.Pi (Term.explicit "x", set, ty)) (Term.Bind tree)
        in
        let callee = bind 5 set (Term.Body (Term.Var 0)) in
        st.scope.completed_globals <- Term.global_count st;
        let x = variable 0 in
        let solve ?(reverse = false) ?(level = 3) first =
          let y = variable (level - 1) in
          let spine = Term.spine_of [ x; y ] in
          let m = Term.fresh_meta st in
          let alias = Term.fresh_meta st in
          let body =
            Term.App (Term.App (Term.Meta m, Term.Var 1), Term.Var 0)
          in
          ignore (Unify.install st alias 2 body);
          let arguments = Term.spine_of [ first m; x; y; x; y ] in
          let reduct = Atomic.make None in
          let pending = Term.VPending { callee; arguments; reduct } in
          let call = Term.VCall (callee, arguments, pending) in
          let hole = Term.VFlex (alias, spine) in
          if reverse then Unify.equate st level hole call
          else Unify.equate st level call hole;
          let forced = Option.is_some (Atomic.get reduct) in
          require (Term.meta_solved st m) "unsolved pattern";
          let solved = Term.VFlex (m, spine) in
          assert_eq ~expected:true (Unify.convertible st level solved call);
          assert_eq ~expected:false (Unify.convertible st level solved x);
          assert_eq ~expected:y (Eval.force st (Term.VFlex (m, spine)));
          assert_eq ~expected:[] st.postponed;
          equal_int ~expected:0 st.depth;
          forced
        in
        assert_eq ~expected:false (solve (fun _ -> x));
        assert_eq ~expected:false (solve ~reverse:true (fun _ -> x));
        (* A pattern over the whole context shares the computed image. *)
        assert_eq ~expected:true (solve ~level:2 (fun _ -> x));
        assert_eq ~expected:true (solve ~level:2 ~reverse:true (fun _ -> x));
        assert_eq ~expected:true (solve (fun _ -> variable 1));
        let spine = Term.spine_of [ x; variable 2 ] in
        assert_eq ~expected:true (solve (fun m -> Term.VFlex (m, spine)))
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should only observe projected family arguments during inspection"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.retain_calls <- true;
        st.call_inference <- Term.Unique;
        let nat, _, _ = naturals st in
        let type_ = Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat) in
        let callee =
          function_of st "id" type_ (Term.Bind (Term.Body (Term.Var 0)))
        in
        st.scope.completed_globals <- Term.global_count st;
        let arguments = Term.spine_of [ variable 0 ] in
        let reduct = Atomic.make None in
        let pending = Term.VPending { callee; arguments; reduct } in
        let spine = Term.spine_of [ Term.VCall (callee, arguments, pending) ] in
        let compare (mode @ local) =
          assert_eq ~expected:false
            (Unify.Spines.projected_family st mode spine spine)
        in
        compare Unify.Read;
        compare Unify.Solve;
        assert_eq ~expected:None (Atomic.get reduct);
        compare (Unify.inspect st);
        require (Option.is_some (Atomic.get reduct)) "skipped inspection"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should prune a projected function only with an independent prefix"
    (fun () ->
      let st = Term.create () in
      let check ?index receiver argument expected =
        let meta = Term.fresh_meta st in
        let call = Term.App (Term.Var 1, receiver) in
        let field = Term.Proj (call, 0, 13) in
        let prefix =
          match index with Some i -> Term.App (field, i) | None -> field
        in
        let body = Term.App (prefix, argument) in
        let fn =
          eval st
            [ variable 1; variable 0 ]
            (Term.Lam (Term.explicit "x", body))
        in
        let spine =
          [
            Term.EApp { Term.operand_raw = fn };
            Term.EApp { Term.operand_raw = variable 0 };
          ]
        in
        Unify.Metavariables.prune st 2 meta spine (variable 0);
        assert_eq ~expected (Term.meta_solved st meta)
      in
      check (Term.Var 2) (Term.Var 0) true;
      check (Term.Var 0) (Term.Var 0) false;
      check (Term.Var 2) (Term.Var 2) false;
      check ~index:(Term.Var 2) (Term.Var 2) (Term.Var 0) true;
      check ~index:(Term.Var 0) (Term.Var 2) (Term.Var 0) false;
      check ~index:(Term.Var 2) (Term.Var 0) (Term.Var 0) false);
  it "should prune an eta-expanded family only with an independent prefix"
    (fun () ->
      let st = Term.create () in
      let pair = datatype_family st in
      let check left right expected =
        let meta = Term.fresh_meta st in
        let body = Term.App (Term.App (Term.Def pair, left), right) in
        let fn = eval st [ variable 1 ] (Term.Lam (Term.explicit "x", body)) in
        let spine =
          [
            Term.EApp { Term.operand_raw = fn };
            Term.EApp { Term.operand_raw = variable 0 };
          ]
        in
        Unify.Metavariables.prune st 2 meta spine (variable 0);
        assert_eq ~expected (Term.meta_solved st meta)
      in
      check (Term.Var 1) (Term.Var 0) true;
      check (Term.Var 0) (Term.Var 1) false;
      check (Term.Var 0) (Term.Var 0) false);
  it "should replay nested evidence only after every argument agrees" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let binder = Term.explicit "_" in
        let hidden = { binder with Term.irrelevant = true } in
        let arrow = Term.Pi (binder, set, set) in
        let keep =
          function_of st "keep"
            (Term.Pi (hidden, set, Term.Pi (binder, set, arrow)))
            (Term.Bind (Term.Bind (Term.Bind (Term.Body (Term.Var 0)))))
        in
        let wrap =
          function_of st "wrap"
            (Term.Pi (binder, arrow, arrow))
            (Term.Bind
               (Term.Bind (Term.Body (Term.App (Term.Var 1, Term.Var 0)))))
        in
        let partial proof argument =
          let evidence =
            Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = proof } ])
          in
          let inner =
            Term.VDef
              ( keep,
                [
                  Term.EApp { Term.operand_raw = argument };
                  Term.EApp { Term.operand_raw = evidence };
                ] )
          in
          Term.VDef (wrap, [ Term.EApp { Term.operand_raw = inner } ])
        in
        let meta = Term.fresh_meta st in
        Term.mark_irrelevant_goal st meta;
        let x = variable 0 and y = variable 1 in
        let hole = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]) in
        let left = partial hole x and right = partial x x in
        (* Eta succeeds after the second argument disagrees. The first
           argument alone cannot license a speculative assignment. *)
        Unify.equate st 2 left (partial x y);
        assert_eq ~expected:false (Term.meta_solved st meta);
        (* An out-of-scope witness fails without postponing the equation. *)
        Unify.equate st 2 left (partial y x);
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected:Unify.Fits (Unify.probe_equate st 2 left right);
        assert_eq ~expected:false (Term.meta_solved st meta);
        Unify.equate st 2 left right;
        assert_eq ~expected:x (Eval.force st hole);
        assert_eq ~expected:[] (Term.postponed st);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should fail a trial whose assignment makes a postponed equation false"
    (fun () ->
      (* Upstream's [solveAwakeConstraints] inside [checkCandidateForMeta]. *)
      let st = Term.create ~max_steps:4096 () in
      let nat, zero, _ = naturals st in
      let three, constructors = enumeration st in
      let f =
        function_of st "f"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def three))
          (on_nat nat
             (Term.Body (Term.Con constructors.(0)))
             (Term.Body (Term.Con constructors.(1))))
      in
      let input = Term.VFlex (Term.fresh_meta st, []) in
      Unify.equate st 0
        (eval st [ input ] (Term.App (Term.Def f, Term.Var 0)))
        (Term.VLit (Term.Character 0));
      equal_int ~expected:1 (List.length (Term.postponed st));
      let assign value () =
        Unify.equate st 0 input value;
        Unify.wake st
      in
      assert_eq ~expected:Unify.Different
        (Unify.trial ~commit:false st (assign (Term.VCon (zero, []))));
      (* An equation that still waits leaves the trial as it was. *)
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () -> Unify.wake st));
      equal_int ~expected:1 (List.length (Term.postponed st)));
  it "should reuse scoped erased evidence in either orientation" (fun () ->
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let check reverse =
        let st = Term.create () in
        let x = variable 0 in
        let meta = Term.fresh_meta st in
        Term.mark_irrelevant_goal st meta;
        let hole = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]) in
        let left = erase (erase hole) and right = erase (erase (erase x)) in
        let left, right = if reverse then (right, left) else (left, right) in
        assert_eq ~expected:true (Unify.convertible st 1 left right);
        assert_eq ~expected:false (Term.meta_solved st meta);
        Unify.equate st 1 left right;
        assert_eq ~expected:x (Eval.force st hole);
        assert_eq ~expected:[] (Term.postponed st)
      in
      check false;
      check true);
  it "should reuse evidence only in the retained scope of a narrowed goal"
    (fun () ->
      let st = Term.create () in
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let x = variable 0 and y = variable 1 in
      let narrow ~irrelevant =
        let meta = Term.fresh_meta st in
        if irrelevant then Term.mark_irrelevant_goal st meta;
        let hole =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = y };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        let restricted = Term.meta_count st in
        Unify.narrow st meta 2 [ true; false ] (fun keep -> keep);
        assert_eq
          ~expected:
            (Term.VFlex (restricted, [ Term.EApp { Term.operand_raw = x } ]))
          (Eval.force st hole);
        (restricted, hole)
      in
      let restricted, hole = narrow ~irrelevant:true in
      Unify.equate st 2 (erase hole) (erase y);
      assert_eq ~expected:false (Term.meta_solved st restricted);
      Unify.equate st 2 (erase hole) (erase x);
      assert_eq ~expected:x (Eval.force st hole);
      let ordinary, hole = narrow ~irrelevant:false in
      Unify.equate st 2 (erase hole) (erase x);
      assert_eq ~expected:false (Term.meta_solved st ordinary);
      assert_eq ~expected:[] (Term.postponed st));
  it "should accept erased evidence whose reuse fails the occurs check"
    (fun () ->
      (* As upstream's [compareIrrelevant]: in [Data.Rational.Unnormalised
         .Properties], an earlier argument solved one witness to the other,
         so [_m := _m] was tried, and the [_/_] applications were reported
         unequal. *)
      let st = Term.create () in
      let _, _, suc = naturals st in
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let meta = Term.fresh_meta st in
      Term.mark_irrelevant_goal st meta;
      let hole =
        Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ])
      in
      List.iter
        (fun (left, right) ->
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:true st (fun () ->
                 Unify.equate st 1 left right)))
        [
          (erase (erase hole), erase hole);
          (erase hole, erase (Term.VCon (suc, [ { Term.operand_raw = hole } ])));
        ];
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should keep an erased goal open when its witness cannot be reused"
    (fun () ->
      let st = Term.create () in
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let x = variable 0 and y = variable 1 in
      let check ~irrelevant witness =
        let meta = Term.fresh_meta st in
        if irrelevant then Term.mark_irrelevant_goal st meta;
        let hole = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]) in
        Unify.equate st 2 (erase hole) (erase witness);
        assert_eq ~expected:false (Term.meta_solved st meta)
      in
      check ~irrelevant:false x;
      check ~irrelevant:true y;
      check ~irrelevant:true (Term.VDef (Term.erased, []));
      assert_eq ~expected:[] (Term.postponed st));
  it "should preserve arguments when another argument can be matched" (fun () ->
      let st = Term.create () in
      let _, chosen = selection st in
      let x = variable 0 in
      let check argument =
        let meta = Term.fresh_meta st in
        Unify.equate st 1
          (Term.VFlex
             ( meta,
               [
                 Term.EApp { Term.operand_raw = argument };
                 Term.EApp { Term.operand_raw = x };
               ] ))
          chosen;
        require
          (not (Term.meta_solved st meta))
          "a potentially needed argument was dropped"
      in
      check chosen;
      check (Term.VFlex (Term.fresh_meta st, []));
      equal_int ~expected:2 (List.length (Term.postponed st)));
  it "should wait on a projected hole without reading an unusable result"
    (fun () ->
      let check eval_mode ~max_depth ~wrong =
        let st = Term.create ~eval_mode ~max_depth () in
        let b = Term.explicit "x" in
        let r, make =
          record_fixture st ~name:"Box" ~parameters:0 set
            (fun id -> Term.Pi (b, set, Term.Def id))
            [ ("field", false, fun id -> Term.Pi (b, Term.Def id, set)) ]
        in
        let projection = (Term.datatype_info st r).Term.projections.(0) in
        let a =
          Term.add_global st ~name:"A" ~type_:set ~type_value:set_value
            Term.Axiom
        in
        let rec nested n =
          if n = 0 then Term.Def a else Term.Pi (b, Term.Def a, nested (n - 1))
        in
        let hole = Term.fresh_meta st in
        let left = Term.VFlex (hole, [ Term.EProj (0, projection) ]) in
        let type_ = Term.Pi (b, set, set) in
        let family =
          Term.add_global st ~name:"F" ~type_ ~type_value:(eval st [] type_)
            Term.Axiom
        in
        let right =
          Term.VDef
            (family, [ Term.EApp { Term.operand_raw = eval st [] (nested 24) } ])
        in
        let attempt () = Unify.equate st 0 left right in
        assert_eq ~expected:Unify.Waits (Unify.trial ~commit:false st attempt);
        assert_eq ~expected:[] (Term.postponed st);
        attempt ();
        equal_int ~expected:1 (Term.meta_count st);
        equal_int ~expected:0 (Term.solved_count st);
        (match Term.postponed st with
        | [ eq ] ->
            require
              (eq.Term.left == left && eq.right == right)
              "changed the equation"
        | _ -> fail "missing projected equation");
        let field = if wrong then Term.VDef (a, []) else right in
        Unify.set_solution st hole
          (Term.VCon (make, [ { Term.operand_raw = field } ]));
        assert_eq ~expected:wrong (Option.is_some (Unify.retry st));
        assert_eq ~expected:[] (Term.postponed st);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter
        (fun wrong ->
          List.iter
            (fun mode -> check mode ~max_depth:8 ~wrong)
            [ Term.Reference; Term.Projection; Term.Cached; Term.Native ])
        [ false; true ]);
  it "should leave a constructor argument unpruned without reading the solution"
    (fun () ->
      let st = Term.create ~max_depth:16 () in
      let _, _, suc = naturals st in
      let next n = Term.VCon (suc, [ { Term.operand_raw = n } ]) in
      let rec tower n value =
        if n = 0 then value else tower (n - 1) (next value)
      in
      let meta = Term.fresh_meta st in
      let x = variable 0 in
      let spine = Term.spine_of [ x; next x ] in
      Unify.Metavariables.prune st 1 meta spine (tower 64 x);
      require (not (Term.meta_solved st meta)) "pruned through a constructor";
      equal_int ~expected:1 (Term.meta_count st));
  it "should keep completed constructor fields when pruning a solved input"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.retain_calls <- true;
        let nat, _, suc = naturals st in
        let b = Term.explicit "n" in
        let type_ = Term.Pi (b, Term.Def nat, Term.Def nat) in
        let p =
          Term.add_global st ~name:"p" ~type_ ~type_value:(eval st [] type_)
            Term.Axiom
        in
        let body = Term.App (Term.Def p, Term.Var 0) in
        let fn = function_of st "g" type_ (Term.Bind (Term.Body body)) in
        st.scope.completed_globals <- Term.global_count st;
        let x, y = (variable 0, variable 1) in
        let arguments = Term.spine_of [ x ] and reduct = Atomic.make None in
        let pending = Term.VPending { callee = fn; arguments; reduct } in
        let field = Term.VCall (fn, arguments, pending) in
        let value = Term.VCon (suc, [ { Term.operand_raw = field } ]) in
        let id = Term.fresh_meta st in
        Unify.set_solution st id (eval st [] (Term.Lam (b, body)));
        let input = Term.VFlex (id, arguments) in
        let prune arg =
          let meta = Term.fresh_meta st in
          let spine = Term.spine_of [ arg; input ] in
          Unify.Metavariables.prune st 2 meta spine value;
          Eval.force st (Term.VFlex (meta, spine))
        in
        (match prune x with
        | Term.VFlex (_, args) ->
            assert_eq ~expected:(Term.spine_of [ x; input ]) args
        | _ -> fail "lost the covered inputs");
        assert_eq ~expected:None (Atomic.get reduct);
        match prune y with
        | Term.VFlex (_, [ Term.EApp arg ]) ->
            assert_eq
              ~expected:(Term.VDef (p, arguments))
              (Eval.force st arg.operand_raw)
        | _ -> fail "kept an absent variable"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should reconsider a constructor when a rewrite makes it neutral"
    (fun () ->
      let st = Term.create () in
      let data, constructors = enumeration st in
      let head = constructors.(0) in
      let type_ = Term.Def data in
      let neutral =
        Term.add_global st ~name:"neutral" ~type_ ~type_value:(eval st [] type_)
          Term.Axiom
      in
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            head;
            uninvertible = true;
            patterns = [];
            arity = 0;
            variables = 0;
            rhs = Term.Def neutral;
          }
      in
      let meta = Term.fresh_meta st in
      let spine = Term.spine_of [ variable 0; Term.VCon (head, []) ] in
      let prune () =
        Unify.Metavariables.prune st 1 meta spine (Term.VDef (neutral, []))
      in
      prune ();
      require (not (Term.meta_solved st meta)) "pruned before activation";
      Term.activate_rewrite_rules st [ rule ];
      prune ();
      require (Term.meta_solved st meta) "ignored the active rewrite";
      equal_int ~expected:2 (Term.meta_count st));
  it "should prune a finally stuck argument with an unused rigid head"
    (fun () ->
      let st = Term.create () in
      let select, _ = selection ~result_type:(fun id -> Term.Def id) st in
      let choice = variable 0 and input = variable 1 and result = variable 2 in
      let stuck = select choice input in
      let meta = Term.fresh_meta st in
      let left =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = stuck };
              Term.EApp { Term.operand_raw = result };
              Term.EApp { Term.operand_raw = input };
              Term.EApp { Term.operand_raw = choice };
            ] )
      in
      require
        (not (Unify.try_equate st 3 left result))
        "the speculative equation did not finish";
      equal_int ~expected:1 (Term.meta_count st);
      require
        (not (Term.meta_solved st meta))
        "the trial leaked its substitution";
      Unify.equate st 3 left result;
      require (Term.meta_solved st meta) "the unused argument was kept";
      require (Unify.retry st = None) "the restricted equation did not solve";
      require (Unify.convertible st 3 left result) "the inferred term differs");
  it "should prune a neutral argument by any definitely rigid variable"
    (fun () ->
      (* As upstream [rigidVarsNotContainedIn]: [x₁] occurs only inside a
         datatype argument of the stuck call, and the result is [x₀]. *)
      let st = Term.create () in
      let pair = datatype_family st in
      let select, _ = selection ~result_type:(fun _ -> set) st in
      let inner =
        Term.VDef
          ( pair,
            [
              Term.EApp { Term.operand_raw = variable 1 };
              Term.EApp { Term.operand_raw = variable 1 };
            ] )
      in
      let check argument =
        let meta = Term.fresh_meta st in
        let left =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = argument };
                Term.EApp { Term.operand_raw = variable 0 };
              ] )
        in
        Unify.equate st 2 left (variable 0);
        assert_eq ~expected:None (Unify.retry st);
        require (Term.meta_solved st meta) "the neutral argument was kept"
      in
      check (select (variable 0) inner);
      check inner;
      assert_eq ~expected:[] (Term.postponed st));
  it "should not count the variables of an irrelevant argument as rigid"
    (fun () ->
      (* As upstream [AnyRigid (Arg a)]: [x₁] occurs only as evidence of an
         irrelevant argument, which any value may replace. Agda 2.8.0
         leaves [?m (P x₁) x₀ = x₀] unsolved for [P : .Nat → Set]. *)
      let st = Term.create () in
      let pair = datatype_family st in
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let inner =
        Term.VDef
          ( pair,
            [
              Term.EApp { Term.operand_raw = erase (variable 1) };
              Term.EApp { Term.operand_raw = erase (variable 1) };
            ] )
      in
      let meta = Term.fresh_meta st in
      let left =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = inner };
              Term.EApp { Term.operand_raw = variable 0 };
            ] )
      in
      Unify.equate st 2 left (variable 0);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:1 (List.length (Term.postponed st)));
  it "should stop inverting at the inversion depth and resume there" (fun () ->
      (* Upstream's [--inversion-max-depth]: past the limit an equation
         waits, and a retry resumes at the depth where it waited. *)
      let st = Term.create ~max_steps:4096 () in
      let nat, zero, _ = naturals st in
      let three, constructors = enumeration st in
      let a = Term.VCon (constructors.(0), [])
      and c = Term.VCon (constructors.(2), []) in
      let f =
        function_of st "f"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def three))
          (on_nat nat
             (Term.Body (Term.Con constructors.(0)))
             (Term.Body (Term.Con constructors.(1))))
      in
      let call () =
        let meta = Term.fresh_meta st in
        (meta, eval st [] (Term.App (Term.Def f, Term.Meta meta)))
      in
      equal_int ~expected:Term.default_max_inversion_depth
        st.Term.max_inversion_depth;
      st.inversion_depth <- st.max_inversion_depth;
      let meta, blocked = call () in
      Unify.equate st 0 blocked a;
      assert_eq ~expected:false (Term.meta_solved st meta);
      st.inversion_depth <- 0;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:0 st.inversion_depth;
      (* A lower depth inverts it. *)
      st.max_inversion_depth <- st.max_inversion_depth + 1;
      let reads = st.scope.argument_reads in
      assert_eq ~expected:None (Unify.retry st);
      require (reads < st.scope.argument_reads) "unrecorded inversion depth";
      assert_eq ~expected:true
        (Unify.convertible st 0 (Term.VFlex (meta, [])) (Term.VCon (zero, [])));
      assert_eq ~expected:[] (Term.postponed st);
      (* No clause returns [c], so the inversion fails and the depth is
         restored, also when a retried equation fails. *)
      mismatch (fun () -> Unify.equate st 0 (snd (call ())) c);
      equal_int ~expected:0 st.inversion_depth;
      st.max_inversion_depth <- 0;
      let _, blocked = call () in
      Unify.equate st 0 blocked c;
      st.max_inversion_depth <- 1;
      (match Unify.retry st with
      | Some equation -> equal_int ~expected:0 equation.Term.inversion
      | None -> fail "the retried inversion did not fail");
      equal_int ~expected:0 st.inversion_depth);
  it "should ignore an irrelevant argument when inverting a spine" (fun () ->
      (* Upstream [inverseSubst'] drops an irrelevant argument that is not a
         variable: [?F x₀ (erased (f x₁)) = x₀] is solved by [λ x _ → x].
         A variable bound only irrelevantly is not available to the
         solution. *)
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let check argument result ~expected =
        let st = Term.create () in
        let meta = Term.fresh_meta st in
        let left =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = variable 0 };
                Term.EApp { Term.operand_raw = argument };
              ] )
        in
        Unify.equate st 2 left result;
        assert_eq ~expected (Term.meta_solved st meta)
      in
      check
        (erase
           (Term.VRigid (1, [ Term.EApp { Term.operand_raw = variable 0 } ])))
        (variable 0) ~expected:true;
      check (Term.VDef (Term.erased, [])) (variable 0) ~expected:true;
      check (erase (variable 1)) (variable 1) ~expected:false)
