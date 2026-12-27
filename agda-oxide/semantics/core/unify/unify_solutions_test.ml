let require, raises, fail, assert_eq = Test.(require, raises, fail, assert_eq)
let x = Term.VRigid (0, [])
let blocked args = Term.VBlocked (Term.erased, Term.spine_of args, Term.rigid)

(* A proof that repeats one subterm at every level. *)
let rec tree = function
  | 0 -> x
  | n ->
      let child = tree (n - 1) in
      blocked [ child; child ]

let long shared = blocked [ x; x; x; x; x; x; shared; shared ]

let session ?max_steps eval_mode =
  let st = Term.create ?max_steps ~eval_mode () in
  st.call_inference <- Term.Unique;
  (st, Term.fresh_meta st)

let modes = [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]

let register it =
  it "should distinguish switched selector arguments under two lambdas"
    (fun () ->
      let eval = Unify_fixture_test.eval in
      let check eval_mode =
        let st, meta = session eval_mode in
        let p = Term.explicit "x" in
        let pair body = Term.Lam (p, Term.Lam (p, body)) in
        let select i j =
          Term.App (Term.App (Term.Meta meta, Term.Var i), Term.Var j)
        in
        let call body =
          let fn = eval st [] (pair body) in
          Term.VCall (0, Term.spine_of [ fn ], x)
        in
        let first = call (select 1 0) and switched = call (select 0 1) in
        Eval.with_record_lines st (fun () ->
            let run i =
              let trial =
                Unify.trial ~commit:false st (fun () ->
                    Unify.set_solution st meta (eval st [] (pair (Term.Var i)));
                    let direct = call (Term.Var i) in
                    let other = call (Term.Var (1 - i)) in
                    assert_eq ~expected:false (Unify.same_call st first other);
                    assert_eq ~expected:false
                      (Unify.same_call st direct switched);
                    assert_eq ~expected:false
                      (Unify.same_call st first switched))
              in
              assert_eq ~expected:Unify.Fits trial;
              assert_eq ~expected:None st.metas.(meta).solution;
              assert_eq ~expected:false
                (Unify.same_call st first (call (Term.Var i)))
            in
            run 1;
            run 0)
      in
      List.iter check modes);
  it "should inspect deferred calls behind a solution without solving inputs"
    (fun () ->
      let set, eval, function_of =
        Unify_fixture_test.(set, eval, function_of)
      in
      let check eval_mode =
        let st, meta = session ~max_steps:8_388_608 eval_mode in
        st.retain_calls <- true;
        let binder = Term.explicit "x" in
        let arrow a b = Term.Pi (binder, a, b) in
        let fn = arrow set set in
        let axiom name type_ =
          let id =
            Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
              Term.Axiom
          in
          Term.VDef (id, [])
        in
        let a = axiom "A" set and f = axiom "f" fn and g = axiom "g" fn in
        let eta value =
          eval st [ value ]
            (Term.Lam (binder, Term.App (Term.Var 1, Term.Var 0)))
        in
        let rec bind n ty tree =
          if n = 0 then function_of st "last" ty tree
          else bind (n - 1) (arrow set ty) (Term.Bind tree)
        in
        let callee =
          bind 4 (arrow fn fn) (Term.Bind (Term.Body (Term.Var 0)))
        in
        st.scope.completed_globals <- Term.global_count st;
        let call first last =
          let arguments = Term.spine_of [ first; a; a; a; last ] in
          let reduct = Atomic.make None in
          let image = Term.VPending { callee; arguments; reduct } in
          (Term.VCall (callee, arguments, image), reduct)
        in
        let compare first last reverse =
          let left, l = call first last in
          let right, r = call a (eta f) in
          let id = Term.fresh_meta st in
          Unify.set_solution st id right;
          let alias = Term.VFlex (id, []) in
          let x, y = if reverse then (alias, left) else (left, alias) in
          let same =
            Unify.check_spine st Unify.Solve 0 (Term.spine_of [ x ])
              (Term.spine_of [ y ])
          in
          (same, Option.is_some (Atomic.get l), Option.is_some (Atomic.get r))
        in
        let wide depth last =
          let make arg = call (Unify_fixture_test.rigid_tree depth) arg in
          let left, l = make last and right, r = make (eta f) in
          let start = st.fuel in
          let same =
            Unify.check_spine st Unify.Solve 2 (Term.spine_of [ left ])
              (Term.spine_of [ right ])
          in
          require (start - st.fuel >= 16_384) "missed the ordinary cutoff";
          (same, Option.is_some (Atomic.get l), Option.is_some (Atomic.get r))
        in
        Eval.with_record_lines st (fun () ->
            assert_eq ~expected:(true, false, false) (compare a f false);
            assert_eq ~expected:(true, false, false) (compare a f true);
            assert_eq ~expected:(false, true, true) (compare a g false);
            assert_eq ~expected:(true, true, true)
              (compare (Term.VFlex (meta, [])) f false);
            assert_eq ~expected:(true, false, false) (wide 15 f);
            assert_eq ~expected:(false, true, true) (wide 15 g);
            assert_eq ~expected:(true, false, false) (wide 18 f);
            assert_eq ~expected:(false, true, true) (wide 18 g);
            assert_eq ~expected:(true, true, true) (wide 20 f);
            assert_eq ~expected:(false, true, true) (wide 20 g);
            assert_eq ~expected:false (Term.meta_solved st meta);
            assert_eq ~expected:[] st.postponed;
            assert_eq ~expected:0 st.depth)
      in
      List.iter check modes);
  it "should share a repeated proof without expanding it first" (fun () ->
      let check eval_mode =
        let st, meta = session eval_mode in
        (* The expansion would have 2^60 leaves. *)
        match Unify.Solutions.full_body st meta 1 (long (tree 60)) with
        | Term.App (Term.App (_, left), right) ->
            require (left == right) "duplicated a shared argument";
            assert_eq ~expected:0 st.depth
        | _ -> fail "missing argument"
      in
      List.iter check modes);
  it "should name a call whose image takes too long to write out" (fun () ->
      let set, eval, function_of =
        Unify_fixture_test.(set, eval, function_of)
      in
      let binder = Term.explicit "x" in
      let check eval_mode =
        let st, _ = session eval_mode in
        let define name body =
          function_of st name
            (Term.Pi (binder, set, set))
            (Term.Bind (Term.Body body))
        in
        let apply id argument = Term.App (Term.Def id, argument) in
        let proof = define "proof" (Term.Var 0) in
        let axiom name type_ =
          Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
            Term.Axiom
        in
        let arrow a b = Term.Pi (binder, a, b) in
        let join = axiom "join" (arrow set (arrow set set)) in
        let f = axiom "f" (arrow set set) and g = axiom "g" (arrow set set) in
        st.scope.completed_globals <- Term.global_count st;
        let local = define "local" (Term.Var 0) in
        (* No two of the 2^n leaves are equal, so nothing can be shared. *)
        let rec leaves n =
          if n = 0 then define "leaf" (Term.Var 0)
          else
            let next = leaves (n - 1) in
            define "leaves"
              (Term.App
                 ( apply join (apply next (apply f (Term.Var 0))),
                   apply next (apply g (Term.Var 0)) ))
        in
        let image n =
          Term.VLam
            ( binder,
              {
                Term.env = [ { Term.operand_raw = x } ];
                body =
                  Term.App
                    (apply join (Term.Var 1), apply (leaves n) (Term.Var 0));
              } )
        in
        let spine = Term.spine_of [ x ] in
        let solution image call =
          let meta = Term.fresh_meta st in
          assert_eq ~expected:true
            (Unify.Metavariables.assign_or_name st 2 meta spine image call x);
          match st.metas.(meta).solution with
          | Some (Term.VLam (_, { Term.body; _ })) -> body
          | _ -> fail "missing solution"
        in
        let named = Term.App (Term.Def proof, Term.Var 0) in
        let large = image 24 in
        let call = Term.VCall (proof, spine, large) in
        assert_eq ~expected:named (solution large call);
        assert_eq ~expected:named
          (solution large (Term.VCall (local, spine, call)));
        let small = image 2 in
        require
          (solution small (Term.VCall (proof, spine, small)) <> named)
          "named a call with a small image"
      in
      List.iter check modes);
  it "should count the expansion at its exact limit" (fun () ->
      let fits = Unify.Solutions.expands_within in
      (* Six variables, two children and the application itself. *)
      let value = long x in
      assert_eq ~expected:true (fits 9 value);
      assert_eq ~expected:false (fits 8 value);
      let call = Term.VCall (0, Term.spine_of [ x; x ], tree 60) in
      assert_eq ~expected:true (fits 3 call);
      let lambda =
        Term.VLam
          ( Term.explicit "x",
            { Term.env = [ { Term.operand_raw = tree 60 } ]; body = Term.Var 0 }
          )
      in
      assert_eq ~expected:false (fits 65536 lambda));
  it "should rename within the budget and charge only its steps" (fun () ->
      let check eval_mode =
        let st, meta = session eval_mode in
        let value = long (tree 4) in
        let before = st.Term.fuel in
        let body = Unify.Solutions.full_body st meta 1 value in
        let spent = before - st.fuel in
        assert_eq ~expected:true (spent >= 0 && spent < 4096);
        require
          (Term.equal_terms (Rename.rename_full st meta 1 value) body)
          "the budget changed the solution"
      in
      List.iter check modes);
  it "should refuse a variable outside the context" (fun () ->
      let check eval_mode =
        let st, meta = session eval_mode in
        let before = st.Term.fuel in
        raises ~expected:"escape"
          ~matches:(function Exit -> true | _ -> false)
          (fun () ->
            ignore
              (Unify.Solutions.full_body st meta 1 (long (Term.VRigid (1, [])))));
        assert_eq ~expected:true (before - st.fuel < 4096)
      in
      List.iter check modes)
