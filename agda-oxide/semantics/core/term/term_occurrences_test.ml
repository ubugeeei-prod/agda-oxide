let require, equal_string, assert_eq = Test.(require, equal_string, assert_eq)

let register ~set ~set_value it =
  it
    "should read the last four arguments in source order without flattening \
     the head" (fun () ->
      let head = Term.App (Term.Def 17, Term.Var 8) in
      let a, b, c, d = Term.(Var 2, Var 1, Var 0, Con 3) in
      let apply fn arg = Term.App (fn, arg) in
      let view head = List.fold_left apply head [ a; b; c; d ] in
      List.iter
        (fun head ->
          match Term.spine4 (view head) with
          | Term.Applied4 (fn, first, second, third, fourth) ->
              require (fn == head) "head shared";
              require
                (first == a && second == b && third == c && fourth == d)
                "arguments shared in order"
          | Term.Short_spine -> Test.fail "expected four arguments")
        [ Term.Def 17; head; Term.Var 5 ]);
  it "should stop at a short spine or an intervening projection" (fun () ->
      let rec check count head =
        (match Term.spine4 head with
        | Term.Short_spine -> ()
        | Term.Applied4 _ -> Test.fail "expected a short spine");
        if count > 0 then check (count - 1) (Term.App (head, Term.Var count))
      in
      check 3 (Term.Def 17);
      check 3 (Term.Proj (Term.App (Term.Def 0, Term.Var 0), 0, 1)));
  it "should find free variables in ranges across each binder and term form"
    (fun () ->
      let x = Term.explicit "x" in
      let cases =
        [
          (Term.Var 0, [ 0 ]);
          (Term.Lam (x, Term.Var 0), []);
          (Term.Lam (x, Term.Lam (x, Term.Var 2)), [ 0 ]);
          (Term.Pi (x, Term.Var 2, Term.Var 0), [ 2 ]);
          ( Term.Pi ({ x with Term.tactic = Some (Term.Var 1) }, set, Term.Var 0),
            [ 1 ] );
          ( Term.Pi
              ( {
                  x with
                  Term.transport_levels =
                    Term.Open_levels (Term.Var 2, Term.Var 0);
                },
                set,
                Term.Var 0 ),
            [ 0; 2 ] );
          ( Term.Pi (x, Term.Var 0, Term.App (Term.Var 3, Term.Var 2)),
            [ 0; 1; 2 ] );
          (Term.App (Term.Var 2, Term.Var 1), [ 1; 2 ]);
          (Term.Proj (Term.Var 3, 0, 7), [ 3 ]);
          (Term.Sort (Term.Proposition (Term.Var 1)), [ 1 ]);
          (Term.Sort (Term.Omega 0), []);
          (Term.Lit (Term.Nat 0), []);
        ]
      in
      List.iter
        (fun (term, free) ->
          for start = 0 to 4 do
            for count = 0 to 4 do
              let expected =
                List.exists
                  (fun slot -> start <= slot && slot < start + count)
                  free
              in
              assert_eq ~expected (Term.free_in_range start count term);
              if start = 0 then
                assert_eq ~expected (Term.free_in_prefix count term)
            done
          done)
        cases);
  it "should ensure that terms are equal up to binder names" (fun () ->
      let lam name body = Term.Lam (Term.explicit name, body) in
      require
        (Term.equal_terms (lam "x" (Term.Var 0)) (lam "y" (Term.Var 0)))
        "names matter";
      require
        (not (Term.equal_terms (lam "x" (Term.Var 0)) (lam "x" (Term.Var 1))))
        "bodies ignored";
      let hidden =
        { (Term.explicit "x") with Term.visibility = Term.Implicit }
      in
      require
        (not
           (Term.equal_terms
              (Term.Pi (Term.explicit "x", set, set))
              (Term.Pi (hidden, set, set))))
        "visibility ignored";
      let irrelevant = { (Term.explicit "x") with Term.irrelevant = true } in
      require
        (not
           (Term.equal_terms
              (Term.Pi (Term.explicit "x", set, set))
              (Term.Pi (irrelevant, set, set))))
        "relevance ignored";
      require
        (Term.equal_terms (Term.Lit (Term.Nat 3)) (Term.Lit (Term.Nat 3)))
        "literals differ";
      require
        (not (Term.equal_terms (Term.Def 1) (Term.Con 1)))
        "a definition equals a constructor";
      require
        (Term.equal_terms
           (Term.Proj (Term.Var 0, 1, 7))
           (Term.Proj (Term.Var 0, 1, 8)))
        "the projection's display identity matters");
  it "should distinguish term components that affect conversion" (fun () ->
      let x = Term.explicit "x" in
      let implicit = { x with Term.visibility = Term.Implicit } in
      let cases =
        [
          (Term.Lam (x, Term.Var 0), Term.Lam (implicit, Term.Var 0));
          ( Term.Pi (x, Term.Var 0, Term.Var 0),
            Term.Pi (x, Term.Var 1, Term.Var 0) );
          ( Term.Pi (x, Term.Var 0, Term.Var 0),
            Term.Pi (x, Term.Var 0, Term.Var 1) );
          ( Term.Pi (x, set, set),
            Term.Pi ({ x with Term.erased = true }, set, set) );
          (Term.App (Term.Var 0, Term.Var 2), Term.App (Term.Var 1, Term.Var 2));
          (Term.App (Term.Var 0, Term.Var 1), Term.App (Term.Var 0, Term.Var 2));
          (Term.Proj (Term.Var 0, 1, 7), Term.Proj (Term.Var 0, 2, 7));
          (Term.Proj (Term.Var 0, 1, 7), Term.Proj (Term.Var 1, 1, 7));
          ( Term.Sort (Term.Universe (Term.Var 0)),
            Term.Sort (Term.Universe (Term.Var 1)) );
          ( Term.Sort (Term.Proposition (Term.Var 0)),
            Term.Sort (Term.Universe (Term.Var 0)) );
          (Term.Sort (Term.Omega 0), Term.Sort (Term.Omega 1));
        ]
      in
      List.iter
        (fun (left, right) ->
          assert_eq ~expected:false (Term.equal_terms left right))
        cases;
      let sorts =
        [
          Term.Omega 1;
          Term.Interval_universe;
          Term.Level_universe;
          Term.Size_universe;
        ]
      in
      List.iter
        (fun left ->
          List.iter
            (fun right ->
              assert_eq ~expected:(left = right)
                (Term.equal_terms (Term.Sort left) (Term.Sort right)))
            sorts)
        sorts);
  it "should count a shared part of a term at every occurrence" (fun () ->
      let rec tree depth =
        if depth = 0 then Term.Var 0
        else
          let part = tree (depth - 1) in
          Term.App (part, part)
      in
      let fits limit term = Term.expands_within ~limit term in
      assert_eq ~expected:true (fits 15 (tree 3));
      assert_eq ~expected:false (fits 14 (tree 3));
      (* This one has 2^61 - 1 nodes. *)
      assert_eq ~expected:false (fits 65536 (tree 60));
      let x = Term.explicit "x" and part = tree 1 in
      let levels =
        { x with Term.transport_levels = Term.Open_levels (part, part) }
      in
      List.iter
        (fun (nodes, term) ->
          assert_eq ~expected:true (fits nodes term);
          assert_eq ~expected:false (fits (nodes - 1) term))
        [
          (4, Term.Lam (x, part));
          (7, Term.Pi (x, part, part));
          (13, Term.Pi (levels, part, part));
          (4, Term.Proj (part, 0, 0));
          (4, Term.Sort (Term.Universe part));
          (1, Term.Sort (Term.Omega 0));
        ]);
  it "should ensure that free variables respect binders" (fun () ->
      require (Term.free_in 0 (Term.Var 0)) "a variable is not free in itself";
      require (not (Term.free_in 0 (Term.Var 1))) "another variable is free";
      require
        (not (Term.free_in 0 (Term.Lam (Term.explicit "x", Term.Var 0))))
        "a bound variable is free";
      require
        (Term.free_in 0 (Term.Lam (Term.explicit "x", Term.Var 1)))
        "a free variable under a binder";
      require
        (Term.free_in 0 (Term.Pi (Term.explicit "x", Term.Var 0, Term.Var 0)))
        "the domain is outside the binder";
      require
        (Term.free_in 2
           (Term.App (Term.Def 1, Term.Sort (Term.Universe (Term.Var 2)))))
        "inside a sort";
      require
        (not (Term.free_in 0 (Term.Sort (Term.Omega 1))))
        "Setω has variables";
      (* An occurrence among the arguments of a metavariable may go away when
     the metavariable is solved; any other stays. *)
      require
        (Term.free_in 0 (Term.App (Term.Meta 3, Term.Var 0))
        && not (Term.free_rigidly 0 (Term.App (Term.Meta 3, Term.Var 0))))
        "an argument of a metavariable is a rigid occurrence";
      require
        (not
           (Term.free_rigidly 0
              (Term.App
                 ( Term.App (Term.Meta 3, Term.Var 1),
                   Term.App (Term.Def 2, Term.Var 0) ))))
        "an occurrence deep in a metavariable's argument is rigid";
      require
        (Term.free_rigidly 0 (Term.App (Term.Def 2, Term.Var 0)))
        "an argument of a definition is not a rigid occurrence";
      require
        (Term.free_rigidly 0
           (Term.App
              ( Term.App (Term.Def 2, Term.App (Term.Meta 3, Term.Var 0)),
                Term.Var 0 )))
        "an occurrence beside a metavariable is not rigid";
      require
        (Term.free_rigidly 0 (Term.Lam (Term.explicit "x", Term.Var 1))
        && not (Term.free_rigidly 0 (Term.Lam (Term.explicit "x", Term.Var 0)))
        )
        "binders shift the variable");
  it "should classify each telescope slot like the independent scans" (fun () ->
      let b = Term.explicit "p" in
      let annotated =
        {
          b with
          Term.tactic = Some (Term.Var 4);
          Term.transport_levels = Term.Open_levels (Term.Var 5, Term.Var 6);
        }
      in
      let last =
        Term.App
          ( Term.App
              (Term.Proj (Term.App (Term.Meta 1, Term.Var 1), 0, 9), Term.Var 2),
            Term.App
              (Term.App (Term.Meta 0, Term.Var 3), Term.Lam (b, Term.Var 1)) )
      in
      let rec pad n t = if n = 0 then t else Term.Pi (b, set, pad (n - 1) t) in
      let body =
        pad 7 (Term.Pi (annotated, Term.Pi (b, set, Term.Var 0), last))
      in
      let ty = Term.VPi (b, set_value, { Term.env = []; Term.body }) in
      let indexes = Term.telescope_uses ty (List.init 9 Fun.id) in
      let rec compare t =
        let expected =
          if Term.free_rigidly 0 t then Term.Rigid_use
          else if Term.free_in 0 t then Term.Under_meta
          else Term.Absent
        in
        assert_eq ~expected (Term.indexed_occurrence indexes t);
        assert_eq ~expected:(Term.free_in 0 t) (Term.uses_argument indexes t);
        match t with Term.Pi (_, _, rest) -> compare rest | _ -> ()
      in
      compare body;
      assert_eq ~expected:Term.Unindexed
        (Term.indexed_occurrence indexes (Term.Var 0));
      assert_eq ~expected:true (Term.uses_argument indexes (Term.Var 0));
      let skipped = Term.index_telescope body in
      assert_eq ~expected:Term.Under_meta (Term.indexed_occurrence skipped last);
      assert_eq ~expected:None (Term.telescope_uses ty [ 1; 2 ]);
      assert_eq ~expected:None (Term.index_telescope (pad 6 (Term.Var 0)));
      let rec shared n =
        if n = 0 then set
        else
          let t = shared (n - 1) in
          Term.App (t, t)
      in
      assert_eq ~expected:None (Term.index_telescope (pad 8 (shared 30))));
  it "should keep a long rigid spine distinct from a meta application"
    (fun () ->
      let rec apply n f =
        if n = 0 then Term.App (f, Term.Var 0)
        else apply (n - 1) (Term.App (f, set))
      in
      assert_eq ~expected:true (Term.free_rigidly 0 (apply 4096 (Term.Def 7)));
      assert_eq ~expected:false (Term.free_rigidly 0 (apply 4096 (Term.Meta 0)));
      assert_eq ~expected:true
        (Term.free_rigidly 0 (apply 4096 (Term.Proj (Term.Meta 0, 0, 0)))));
  it "should check the current family solution before dropping an operand"
    (fun () ->
      let st = Term.create () in
      let m = Term.fresh_meta st in
      let binder = Term.explicit "x" in
      let family body = Term.VLam (binder, { Term.env = []; Term.body }) in
      let needs fn =
        Term.codomain_needs_argument st
          {
            Term.env =
              [
                { Term.operand_raw = Term.zero_level };
                { Term.operand_raw = fn };
              ];
            Term.body = Term.App (Term.Var 2, Term.Var 0);
          }
      in
      let argument = Term.EApp { Term.operand_raw = Term.VRigid (0, []) } in
      let applied = Term.VFlex (m, [ argument ]) in
      assert_eq ~expected:true (needs applied);
      st.Term.metas.(m).Term.solution <-
        Some (family (Term.Lam (binder, Term.Var 1)));
      assert_eq ~expected:false (needs applied);
      assert_eq ~expected:true (needs (Term.VFlex (m, [ Term.EProj (0, 1) ])));
      assert_eq ~expected:true (needs (Term.VFlex (m, [ argument; argument ])));
      st.metas.(m).Term.solution <-
        Some (family (Term.Lam (binder, Term.Var 0)));
      assert_eq ~expected:true (needs applied);
      st.metas.(m).Term.solution <- None;
      assert_eq ~expected:true (needs applied);
      assert_eq ~expected:false (needs (family (Term.Def Term.level_zero)));
      assert_eq ~expected:true
        (needs (family (Term.App (Term.Meta m, Term.Var 0))));
      assert_eq ~expected:true (needs (family (Term.Proj (Term.Var 0, 0, 1))));
      let rec shared n =
        if n = 0 then Term.Def Term.level_zero
        else
          let sub = shared (n - 1) in
          Term.App (sub, sub)
      in
      assert_eq ~expected:true (needs (family (shared 30))));
  it "should find rigid variables in dependent domains and codomains" (fun () ->
      let binder = Term.explicit "x" in
      assert_eq ~expected:true
        (Term.free_rigidly 0 (Term.Pi (binder, Term.Var 0, Term.Var 0)));
      assert_eq ~expected:true
        (Term.free_rigidly 0 (Term.Pi (binder, set, Term.Var 1)));
      assert_eq ~expected:false
        (Term.free_rigidly 0 (Term.Pi (binder, set, Term.Var 0)));
      assert_eq ~expected:true
        (Term.free_rigidly 0 (Term.Proj (Term.Var 0, 0, 8)));
      assert_eq ~expected:false (Term.free_rigidly 0 (Term.Sort (Term.Omega 0))));
  it "should ensure that spines and names are viewed structurally" (fun () ->
      let head, arguments =
        Term.spine_view []
          (Term.App (Term.App (Term.Def 9, Term.Var 0), Term.Var 1))
      in
      require
        (head = Term.Def 9 && arguments = [ Term.Var 0; Term.Var 1 ])
        "the spine was reordered";
      let head, arguments = Term.spine_view [] (Term.Var 3) in
      require (head = Term.Var 3 && arguments = []) "a head has arguments";
      equal_string ~expected:"c" (Term.short_name "A.B.c");
      equal_string ~expected:"plain" (Term.short_name "plain");
      equal_string ~expected:"A." (Term.short_name "A."))
