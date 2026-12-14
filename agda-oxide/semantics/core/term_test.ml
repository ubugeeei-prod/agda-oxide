let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, raises = Test.(equal_string, raises)
let assert_eq = Test.assert_eq
let invalid_argument = Test.invalid_argument

let () =
  describe "term" @@ fun it ->
  let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in

  let set_value = Term.VSort (Term.VUniverse Term.zero_level) in

  let axiom st name =
    Term.add_global st ~name ~type_:set ~type_value:set_value Term.Axiom
  in
  it "should compare literals by kind and the visible bytes of text" (fun () ->
      let shared = "x猫" in
      let cases =
        [
          (Term.Nat 0, (0, 0, ""));
          (Term.Nat max_int, (0, max_int, ""));
          (Term.natural_add (Term.Nat max_int) (Term.Nat 1), (0, max_int, "a"));
          (Term.natural_add (Term.Nat max_int) (Term.Nat 2), (0, max_int, "b"));
          (Term.text "", (1, 0, ""));
          (Term.Text ("prefix", 6), (1, 0, ""));
          (Term.text "a", (1, 1, "a"));
          (Term.Text ("xa", 1), (1, 1, "a"));
          (Term.text "z", (1, 1, "z"));
          (Term.text "aa", (1, 2, "aa"));
          (Term.Text ("yzaa", 2), (1, 2, "aa"));
          (Term.text shared, (1, 4, "x猫"));
          (Term.Text (shared, 1), (1, 3, "猫"));
          (Term.Text ("猫猫", 3), (1, 3, "猫"));
          (Term.Text ("猫犬", 3), (1, 3, "犬"));
          (Term.text "x犬", (1, 4, "x犬"));
          (Term.Character 0x61, (2, 0x61, ""));
          (Term.Character 0x732b, (2, 0x732b, ""));
          (Term.Word { high = 0; low = 0 }, (3, 0, ""));
        ]
      in
      let sign order = Int.compare order 0 in
      List.iter
        (fun (left, left_key) ->
          List.iter
            (fun (right, right_key) ->
              let expected = Stdlib.compare left_key right_key in
              assert_eq ~expected:(sign expected)
                (sign (Term.compare_literals left right));
              assert_eq ~expected:(expected = 0)
                (Term.equal_literals left right))
            cases)
        cases);
  it "should order float denotations by optional unsigned bit pattern"
    (fun () ->
      let nan2 = Int64.float_of_bits 0xfff8_0000_0000_0001L in
      let cases =
        [
          Term.Float nan;
          Term.Float 0.;
          Term.Float 1.;
          Term.Float infinity;
          Term.Float (-0.);
          Term.Float (-1.);
          Term.Float neg_infinity;
        ]
      in
      assert_eq ~expected:0
        (Term.compare_literals (Term.Float nan) (Term.Float nan2));
      require
        (Term.equal_literals (Term.Float nan) (Term.Float nan2))
        "NaN payload leaked into equality";
      List.iteri
        (fun i left ->
          List.iteri
            (fun j right ->
              assert_eq ~expected:(Int.compare i j)
                (Int.compare (Term.compare_literals left right) 0);
              assert_eq ~expected:(i = j) (Term.equal_literals left right))
            cases)
        cases);
  it "should compare both limbs of unsigned words" (fun () ->
      let word high low = Term.Word { high; low } in
      let ascending =
        [
          word 0 0;
          word 0 0xffff_ffff;
          word 1 0;
          word 0x8000_0000 0;
          word 0xffff_ffff 0xffff_ffff;
        ]
      in
      List.iteri
        (fun i left ->
          List.iteri
            (fun j right ->
              assert_eq ~expected:(Int.compare i j)
                (Int.compare (Term.compare_literals left right) 0);
              assert_eq ~expected:(i = j) (Term.equal_literals left right))
            ascending)
        ascending;
      require
        (not (Term.equal_literals (word 0 0) (Term.Nat 0)))
        "a word and a natural shared a literal kind";
      require
        (Term.compare_literals (Term.Character 0) (word 0 0) < 0)
        "word order displaced character order");
  it "should order name literals by their globals after every other kind"
    (fun () ->
      assert_eq ~expected:(-1)
        (Int.compare
           (Term.compare_literals (Term.Name (Term.Defined_name 2))
              (Term.Name (Term.Defined_name 5)))
           0);
      require
        (Term.equal_literals (Term.Name (Term.Defined_name 3))
           (Term.Name (Term.Defined_name 3)))
        "equal names differed";
      require
        (not
           (Term.equal_literals (Term.Name (Term.Defined_name 3)) (Term.Nat 3)))
        "a name equalled a natural";
      require
        (Term.compare_literals (Term.Name (Term.Defined_name 0))
           (Term.Word { high = 0; low = 0 })
        > 0)
        "a name preceded a word";
      require
        (Term.compare_literals
           (Term.Text ("", 0))
           (Term.Name (Term.Defined_name 0))
        < 0)
        "a name preceded a string");
  it "should order a copied name by its stamp among the globals" (fun () ->
      (* A copy made when [before_global] globals existed sorts after the
         globals defined before it and before those defined after it. *)
      let copy ~stamp ~before_global =
        Term.Copied_name
          {
            target = 0;
            stamp;
            before_global;
            spelling = "x";
            erased = false;
            refixed = None;
          }
      in
      let sign left right = Int.compare (Term.compare_names left right) 0 in
      assert_eq ~expected:(-1)
        (sign (copy ~stamp:4 ~before_global:4) (copy ~stamp:7 ~before_global:7));
      assert_eq ~expected:1
        (sign (copy ~stamp:7 ~before_global:7) (copy ~stamp:4 ~before_global:4));
      assert_eq ~expected:(-1)
        (sign (Term.Defined_name 3) (copy ~stamp:5 ~before_global:4));
      assert_eq ~expected:1
        (sign (Term.Defined_name 4) (copy ~stamp:5 ~before_global:4));
      assert_eq ~expected:1
        (sign (copy ~stamp:5 ~before_global:4) (Term.Defined_name 3));
      assert_eq ~expected:(-1)
        (sign (copy ~stamp:5 ~before_global:4) (Term.Defined_name 4)));
  it "should order metavariable literals after names" (fun () ->
      require
        (Term.equal_literals (Term.Metavariable 1) (Term.Metavariable 1))
        "unequal metas";
      require
        (Term.compare_literals (Term.Metavariable 0) (Term.Metavariable 2) < 0)
        "metavariables out of order";
      require
        (Term.compare_literals (Term.Metavariable 0)
           (Term.Name (Term.Defined_name 9))
        > 0)
        "a meta preceded a name";
      require
        (Term.compare_literals (Term.Nat 9) (Term.Metavariable 0) < 0)
        "a meta preceded a natural");
  it "should extract the visible text at either end of a shared buffer"
    (fun () ->
      let bytes = "x猫" in
      equal_string ~expected:bytes (Term.text_contents bytes 0);
      equal_string ~expected:"猫" (Term.text_contents bytes 1);
      equal_string ~expected:"" (Term.text_contents bytes (String.length bytes)));
  it "should ensure that identifiers are dense and stable" (fun () ->
      let st = Term.create () in
      let reserved = Term.global_count st in
      equal_int ~expected:5 reserved;
      let first = axiom st "A" in
      let second = axiom st "B" in
      equal_int ~expected:reserved first;
      equal_int ~expected:(reserved + 1) second;
      for _ = 1 to 200 do
        ignore (axiom st "more")
      done;
      equal_string ~expected:"A" (Term.global st first).Term.name;
      equal_string ~expected:"B" (Term.global st second).Term.name;
      equal_int ~expected:(reserved + 202) (Term.global_count st);
      raises ~expected:"an unknown global"
        ~matches:(function Term.Internal _ -> true | _ -> false)
        (fun () -> ignore (Term.global st (Term.global_count st))));
  it "should reject unknown references and globals of the wrong kind" (fun () ->
      let st = Term.create () in
      let reject expected lookup =
        raises ~expected
          ~matches:(function
            | Term.Internal actual -> actual = expected | _ -> false)
          (fun () -> ignore (lookup ()))
      in
      reject "unknown global" (fun () -> Term.global st (-1));
      List.iter
        (fun number ->
          reject "unknown rewrite rule" (fun () -> Term.rewrite_rule st number))
        [ -1; 0 ];
      let id = axiom st "A" in
      reject "expected a constructor" (fun () -> Term.constructor_info st id);
      reject "expected a datatype" (fun () -> Term.datatype_info st id);
      let fields = [ Term.VLit (Term.Nat 3) ] in
      assert_eq ~expected:(Term.VLit (Term.Nat 3)) (Term.field_at fields 0);
      reject "missing constructor field" (fun () -> Term.field_at fields 1));
  it "should keep the evaluation mode but isolate a fork's family cache"
    (fun () ->
      let cache st =
        match st.Term.evaluation with
        | Term.Families cache -> cache
        | _ -> Test.fail "missing family cache"
      in
      List.iter
        (fun eval_mode ->
          let parent = Term.create ~eval_mode () in
          let original = cache parent in
          original.Term.hits <- 2;
          original.native_hits <- 1;
          let child = cache (Term.fork parent ~fuel:10) in
          assert_eq ~expected:eval_mode child.Term.mode;
          assert_eq ~expected:(0, 0) (child.hits, child.native_hits);
          assert_eq ~expected:(2, 1) (original.hits, original.native_hits);
          require (child.slots != original.slots) "fork shared its plan slots")
        [ Term.Cached; Term.Native ]);
  it "should ensure that the reserved globals are the level primitives"
    (fun () ->
      let st = Term.create () in
      equal_string ~expected:"Level" (Term.global st Term.level_type).Term.name;
      equal_string ~expected:"lzero" (Term.global st Term.level_zero).Term.name;
      equal_string ~expected:"lsuc" (Term.global st Term.level_suc).Term.name;
      equal_string ~expected:"_⊔_" (Term.global st Term.level_max).Term.name;
      require
        (match (Term.global st Term.level_max).Term.definition with
        | Term.Primitive Term.Level_max -> true
        | _ -> false)
        "the maximum is not a primitive";
      require
        (match (Term.global st Term.erased).Term.definition with
        | Term.Axiom -> true
        | _ -> false)
        "the erased stand-in is not opaque");
  it "should ensure that metavariables remember their origin" (fun () ->
      let st = Term.create () in
      Term.set_origin st 7;
      let first = Term.fresh_meta st in
      Term.set_origin st 9;
      let second = Term.fresh_meta st in
      equal_int ~expected:0 first;
      equal_int ~expected:1 second;
      equal_int ~expected:7 (Term.meta_origin st first);
      equal_int ~expected:9 (Term.meta_origin st second);
      equal_int ~expected:9 (Term.origin st);
      require (not (Term.meta_solved st first)) "a fresh metavariable is solved";
      for _ = 1 to 100 do
        ignore (Term.fresh_meta st)
      done;
      equal_int ~expected:102 (Term.meta_count st);
      equal_int ~expected:7 (Term.meta_origin st first));
  it "should give metavariables that stand in for another its birth" (fun () ->
      let st = Term.create () in
      let outer = Term.fresh_meta st in
      let inner = Term.fresh_meta st in
      equal_int ~expected:outer (Term.meta_birth st outer);
      equal_int ~expected:inner (Term.meta_birth st inner);
      let narrowed = Term.fresh_meta_born st (Term.meta_birth st outer) in
      equal_int ~expected:outer (Term.meta_birth st narrowed);
      let first = Term.meta_count st in
      let field = Term.fresh_meta st in
      let other = Term.fresh_meta st in
      Term.adopt_metas st ~first inner;
      equal_int ~expected:inner (Term.meta_birth st field);
      equal_int ~expected:inner (Term.meta_birth st other);
      (* An earlier birth is kept. *)
      Term.adopt_metas st ~first:narrowed inner;
      equal_int ~expected:outer (Term.meta_birth st narrowed));
  it "should ensure that stores and work are bounded" (fun () ->
      let st =
        Term.create ~max_globals:6 ~max_metas:1 ~max_steps:2 ~max_depth:1 ()
      in
      ignore (axiom st "last");
      raises ~expected:"global limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Globals -> true | _ -> false)
        (fun () -> ignore (axiom st "one too many"));
      ignore (Term.fresh_meta st);
      raises ~expected:"metavariable limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Metas -> true | _ -> false)
        (fun () -> ignore (Term.fresh_meta st));
      Term.tick st;
      Term.tick st;
      equal_int ~expected:0 (Term.remaining_steps st);
      raises ~expected:"step limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> Term.tick st);
      Term.enter st;
      raises ~expected:"depth limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> Term.enter st);
      Term.restore_depth st 0;
      Term.enter st;
      equal_int ~expected:1 (Term.depth st);
      List.iter
        (fun create -> invalid_argument (fun () -> ignore (create ())))
        [
          (fun () -> Term.create ~max_steps:(-1) ());
          (fun () -> Term.create ~max_depth:(-1) ());
          (fun () -> Term.create ~max_globals:4 ());
          (fun () -> Term.create ~max_metas:(-1) ());
        ]);
  it "should distinguish a bound variable from the newer free variables"
    (fun () ->
      let binder = Term.explicit "x" in
      let term =
        Term.Pi (binder, Term.Var 2, Term.App (Term.Var 0, Term.Var 2))
      in
      assert (Term.free_in_prefix 0 term = false);
      assert (Term.free_in_prefix 1 term = false);
      assert (Term.free_in_prefix 2 term = true);
      assert (Term.free_in_range 2 1 term = true));
  it "should share small variables and build the rest" (fun () ->
      List.iter
        (fun index ->
          assert_eq ~expected:(Term.Var index) (Term.var index);
          if index >= 0 && index < 64 then
            require
              (Term.var index == Term.var index)
              "a small variable was not shared")
        [ -1; 0; 1; 63; 64; 65 ]);
  it "should find every environment slot and refuse the rest" (fun () ->
      for length = 0 to 13 do
        let env = List.init length (fun slot -> Term.VLit (Term.Nat slot)) in
        for index = -1 to length + 4 do
          match Term.lookup env index with
          | Term.VLit (Term.Nat slot) ->
              require (index >= 0 && index < length) "found a missing slot";
              equal_int ~expected:index slot
          | _ -> require false "found another value"
          | exception Term.Internal _ ->
              require (index < 0 || index >= length) "lost a bound slot"
        done
      done);
  it "should admit zero work and the last available step" (fun () ->
      let st =
        Term.create ~max_globals:5 ~max_metas:0 ~max_steps:0 ~max_depth:0 ()
      in
      equal_int ~expected:5 (Term.global_count st);
      equal_int ~expected:0 (Term.meta_count st);
      equal_int ~expected:0 (Term.depth st);
      Term.charge st 0;
      equal_int ~expected:0 (Term.remaining_steps st);
      raises ~expected:"metavariable limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Metas -> true | _ -> false)
        (fun () -> ignore (Term.fresh_meta st));
      let st = Term.create ~max_steps:3 () in
      Term.charge st 3;
      equal_int ~expected:0 (Term.remaining_steps st));
  it "should exhaust the remaining fuel when a charge exceeds it" (fun () ->
      let st = Term.create ~max_steps:2 () in
      let exhausted f =
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          f
      in
      exhausted (fun () -> Term.charge st 3);
      equal_int ~expected:0 (Term.remaining_steps st);
      exhausted (fun () -> Term.tick st));
  it "should accept the largest representable natural and reject overflow"
    (fun () ->
      equal_int ~expected:max_int (Term.checked_add (max_int - 1) 1);
      equal_int ~expected:max_int (Term.checked_add 0 max_int);
      equal_int ~expected:max_int (Term.checked_mul 1 max_int);
      equal_int ~expected:(max_int - 1) (Term.checked_mul 2 (max_int / 2));
      let overflow f =
        raises ~expected:"literal overflow"
          ~matches:(function
            | Term.Resource_exhausted Term.Literal -> true | _ -> false)
          (fun () -> ignore (f ()))
      in
      overflow (fun () -> Term.checked_add max_int 1);
      overflow (fun () -> Term.checked_mul 2 ((max_int / 2) + 1)));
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
