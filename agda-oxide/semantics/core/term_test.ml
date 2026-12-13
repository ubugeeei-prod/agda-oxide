let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, raises = Test.(equal_string, raises)
let assert_eq = Test.assert_eq
let invalid_argument = Test.invalid_argument

open Term

let () =
  describe "term" @@ fun it ->
  let set = Sort (Universe (Def level_zero)) in

  let set_value = VSort (VUniverse zero_level) in

  let axiom st name =
    add_global st ~name ~type_:set ~type_value:set_value Axiom
  in
  it "should compare literals by kind and the visible bytes of text" (fun () ->
      let shared = "x猫" in
      let cases =
        [
          (Nat 0, (0, 0, ""));
          (Nat max_int, (0, max_int, ""));
          (natural_add (Nat max_int) (Nat 1), (0, max_int, "a"));
          (natural_add (Nat max_int) (Nat 2), (0, max_int, "b"));
          (text "", (1, 0, ""));
          (Text ("prefix", 6), (1, 0, ""));
          (text "a", (1, 1, "a"));
          (Text ("xa", 1), (1, 1, "a"));
          (text "z", (1, 1, "z"));
          (text "aa", (1, 2, "aa"));
          (Text ("yzaa", 2), (1, 2, "aa"));
          (text shared, (1, 4, "x猫"));
          (Text (shared, 1), (1, 3, "猫"));
          (Text ("猫猫", 3), (1, 3, "猫"));
          (Text ("猫犬", 3), (1, 3, "犬"));
          (text "x犬", (1, 4, "x犬"));
          (Character 0x61, (2, 0x61, ""));
          (Character 0x732b, (2, 0x732b, ""));
          (Word { high = 0; low = 0 }, (3, 0, ""));
        ]
      in
      let sign order = Int.compare order 0 in
      List.iter
        (fun (left, left_key) ->
          List.iter
            (fun (right, right_key) ->
              let expected = Stdlib.compare left_key right_key in
              assert_eq ~expected:(sign expected)
                (sign (compare_literals left right));
              assert_eq ~expected:(expected = 0) (equal_literals left right))
            cases)
        cases);
  it "should order float denotations by optional unsigned bit pattern"
    (fun () ->
      let nan2 = Int64.float_of_bits 0xfff8_0000_0000_0001L in
      let cases =
        [
          Float nan;
          Float 0.;
          Float 1.;
          Float infinity;
          Float (-0.);
          Float (-1.);
          Float neg_infinity;
        ]
      in
      assert_eq ~expected:0 (compare_literals (Float nan) (Float nan2));
      require
        (equal_literals (Float nan) (Float nan2))
        "NaN payload leaked into equality";
      List.iteri
        (fun i left ->
          List.iteri
            (fun j right ->
              assert_eq ~expected:(Int.compare i j)
                (Int.compare (compare_literals left right) 0);
              assert_eq ~expected:(i = j) (equal_literals left right))
            cases)
        cases);
  it "should compare both limbs of unsigned words" (fun () ->
      let word high low = Word { high; low } in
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
                (Int.compare (compare_literals left right) 0);
              assert_eq ~expected:(i = j) (equal_literals left right))
            ascending)
        ascending;
      require
        (not (equal_literals (word 0 0) (Nat 0)))
        "a word and a natural shared a literal kind";
      require
        (compare_literals (Character 0) (word 0 0) < 0)
        "word order displaced character order");
  it "should order name literals by their globals after every other kind"
    (fun () ->
      assert_eq ~expected:(-1)
        (Int.compare
           (compare_literals (Name (Defined_name 2)) (Name (Defined_name 5)))
           0);
      require
        (equal_literals (Name (Defined_name 3)) (Name (Defined_name 3)))
        "equal names differed";
      require
        (not (equal_literals (Name (Defined_name 3)) (Nat 3)))
        "a name equalled a natural";
      require
        (compare_literals (Name (Defined_name 0)) (Word { high = 0; low = 0 })
        > 0)
        "a name preceded a word";
      require
        (compare_literals (Text ("", 0)) (Name (Defined_name 0)) < 0)
        "a name preceded a string");
  it "should order a copied name by its stamp among the globals" (fun () ->
      (* A copy made when [before_global] globals existed sorts after the
         globals defined before it and before those defined after it. *)
      let copy ~stamp ~before_global =
        Copied_name
          {
            target = 0;
            stamp;
            before_global;
            spelling = "x";
            erased = false;
            refixed = None;
          }
      in
      let sign left right = Int.compare (compare_names left right) 0 in
      assert_eq ~expected:(-1)
        (sign (copy ~stamp:4 ~before_global:4) (copy ~stamp:7 ~before_global:7));
      assert_eq ~expected:1
        (sign (copy ~stamp:7 ~before_global:7) (copy ~stamp:4 ~before_global:4));
      assert_eq ~expected:(-1)
        (sign (Defined_name 3) (copy ~stamp:5 ~before_global:4));
      assert_eq ~expected:1
        (sign (Defined_name 4) (copy ~stamp:5 ~before_global:4));
      assert_eq ~expected:1
        (sign (copy ~stamp:5 ~before_global:4) (Defined_name 3));
      assert_eq ~expected:(-1)
        (sign (copy ~stamp:5 ~before_global:4) (Defined_name 4)));
  it "should order metavariable literals after names" (fun () ->
      require (equal_literals (Metavariable 1) (Metavariable 1)) "unequal metas";
      require
        (compare_literals (Metavariable 0) (Metavariable 2) < 0)
        "metavariables out of order";
      require
        (compare_literals (Metavariable 0) (Name (Defined_name 9)) > 0)
        "a meta preceded a name";
      require
        (compare_literals (Nat 9) (Metavariable 0) < 0)
        "a meta preceded a natural");
  it "should extract the visible text at either end of a shared buffer"
    (fun () ->
      let bytes = "x猫" in
      equal_string ~expected:bytes (text_contents bytes 0);
      equal_string ~expected:"猫" (text_contents bytes 1);
      equal_string ~expected:"" (text_contents bytes (String.length bytes)));
  it "should ensure that identifiers are dense and stable" (fun () ->
      let st = create () in
      let reserved = global_count st in
      equal_int ~expected:5 reserved;
      let first = axiom st "A" in
      let second = axiom st "B" in
      equal_int ~expected:reserved first;
      equal_int ~expected:(reserved + 1) second;
      for _ = 1 to 200 do
        ignore (axiom st "more")
      done;
      equal_string ~expected:"A" (global st first).name;
      equal_string ~expected:"B" (global st second).name;
      equal_int ~expected:(reserved + 202) (global_count st);
      raises ~expected:"an unknown global"
        ~matches:(function Internal _ -> true | _ -> false)
        (fun () -> ignore (global st (global_count st))));
  it "should reject unknown references and globals of the wrong kind" (fun () ->
      let st = create () in
      let reject expected lookup =
        raises ~expected
          ~matches:(function
            | Internal actual -> actual = expected | _ -> false)
          (fun () -> ignore (lookup ()))
      in
      reject "unknown global" (fun () -> global st (-1));
      List.iter
        (fun number ->
          reject "unknown rewrite rule" (fun () -> rewrite_rule st number))
        [ -1; 0 ];
      let id = axiom st "A" in
      reject "expected a constructor" (fun () -> constructor_info st id);
      reject "expected a datatype" (fun () -> datatype_info st id);
      let fields = [ VLit (Nat 3) ] in
      assert_eq ~expected:(VLit (Nat 3)) (field_at fields 0);
      reject "missing constructor field" (fun () -> field_at fields 1));
  it "should keep the evaluation mode but isolate a fork's family cache"
    (fun () ->
      let cache st =
        match st.evaluation with
        | Families cache -> cache
        | _ -> Test.fail "missing family cache"
      in
      List.iter
        (fun eval_mode ->
          let parent = create ~eval_mode () in
          let original = cache parent in
          original.hits <- 2;
          original.native_hits <- 1;
          let child = cache (fork parent ~fuel:10) in
          assert_eq ~expected:eval_mode child.mode;
          assert_eq ~expected:(0, 0) (child.hits, child.native_hits);
          assert_eq ~expected:(2, 1) (original.hits, original.native_hits);
          require (child.slots != original.slots) "fork shared its plan slots")
        [ Cached; Native ]);
  it "should ensure that the reserved globals are the level primitives"
    (fun () ->
      let st = create () in
      equal_string ~expected:"Level" (global st level_type).name;
      equal_string ~expected:"lzero" (global st level_zero).name;
      equal_string ~expected:"lsuc" (global st level_suc).name;
      equal_string ~expected:"_⊔_" (global st level_max).name;
      require
        (match (global st level_max).definition with
        | Primitive Level_max -> true
        | _ -> false)
        "the maximum is not a primitive";
      require
        (match (global st erased).definition with Axiom -> true | _ -> false)
        "the erased stand-in is not opaque");
  it "should ensure that metavariables remember their origin" (fun () ->
      let st = create () in
      set_origin st 7;
      let first = fresh_meta st in
      set_origin st 9;
      let second = fresh_meta st in
      equal_int ~expected:0 first;
      equal_int ~expected:1 second;
      equal_int ~expected:7 (meta_origin st first);
      equal_int ~expected:9 (meta_origin st second);
      equal_int ~expected:9 (origin st);
      require (not (meta_solved st first)) "a fresh metavariable is solved";
      for _ = 1 to 100 do
        ignore (fresh_meta st)
      done;
      equal_int ~expected:102 (meta_count st);
      equal_int ~expected:7 (meta_origin st first));
  it "should give metavariables that stand in for another its birth" (fun () ->
      let st = create () in
      let outer = fresh_meta st in
      let inner = fresh_meta st in
      equal_int ~expected:outer (meta_birth st outer);
      equal_int ~expected:inner (meta_birth st inner);
      let narrowed = fresh_meta_born st (meta_birth st outer) in
      equal_int ~expected:outer (meta_birth st narrowed);
      let first = meta_count st in
      let field = fresh_meta st in
      let other = fresh_meta st in
      adopt_metas st ~first inner;
      equal_int ~expected:inner (meta_birth st field);
      equal_int ~expected:inner (meta_birth st other);
      (* An earlier birth is kept. *)
      adopt_metas st ~first:narrowed inner;
      equal_int ~expected:outer (meta_birth st narrowed));
  it "should ensure that stores and work are bounded" (fun () ->
      let st =
        create ~max_globals:6 ~max_metas:1 ~max_steps:2 ~max_depth:1 ()
      in
      ignore (axiom st "last");
      raises ~expected:"global limit"
        ~matches:(function Resource_exhausted Globals -> true | _ -> false)
        (fun () -> ignore (axiom st "one too many"));
      ignore (fresh_meta st);
      raises ~expected:"metavariable limit"
        ~matches:(function Resource_exhausted Metas -> true | _ -> false)
        (fun () -> ignore (fresh_meta st));
      tick st;
      tick st;
      equal_int ~expected:0 (remaining_steps st);
      raises ~expected:"step limit"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> tick st);
      enter st;
      raises ~expected:"depth limit"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> enter st);
      restore_depth st 0;
      enter st;
      equal_int ~expected:1 (depth st);
      List.iter
        (fun create -> invalid_argument (fun () -> ignore (create ())))
        [
          (fun () -> create ~max_steps:(-1) ());
          (fun () -> create ~max_depth:(-1) ());
          (fun () -> create ~max_globals:4 ());
          (fun () -> create ~max_metas:(-1) ());
        ]);
  it "should distinguish a bound variable from the newer free variables"
    (fun () ->
      let binder = explicit "x" in
      let term = Pi (binder, Var 2, App (Var 0, Var 2)) in
      assert (free_in_prefix 0 term = false);
      assert (free_in_prefix 1 term = false);
      assert (free_in_prefix 2 term = true);
      assert (free_in_range 2 1 term = true));
  it "should share small variables and build the rest" (fun () ->
      List.iter
        (fun index ->
          assert_eq ~expected:(Var index) (var index);
          if index >= 0 && index < 64 then
            require (var index == var index) "a small variable was not shared")
        [ -1; 0; 1; 63; 64; 65 ]);
  it "should find every environment slot and refuse the rest" (fun () ->
      for length = 0 to 13 do
        let env = List.init length (fun slot -> VLit (Nat slot)) in
        for index = -1 to length + 4 do
          match lookup env index with
          | VLit (Nat slot) ->
              require (index >= 0 && index < length) "found a missing slot";
              equal_int ~expected:index slot
          | _ -> require false "found another value"
          | exception Internal _ ->
              require (index < 0 || index >= length) "lost a bound slot"
        done
      done);
  it "should admit zero work and the last available step" (fun () ->
      let st =
        create ~max_globals:5 ~max_metas:0 ~max_steps:0 ~max_depth:0 ()
      in
      equal_int ~expected:5 (global_count st);
      equal_int ~expected:0 (meta_count st);
      equal_int ~expected:0 (depth st);
      charge st 0;
      equal_int ~expected:0 (remaining_steps st);
      raises ~expected:"metavariable limit"
        ~matches:(function Resource_exhausted Metas -> true | _ -> false)
        (fun () -> ignore (fresh_meta st));
      let st = create ~max_steps:3 () in
      charge st 3;
      equal_int ~expected:0 (remaining_steps st));
  it "should exhaust the remaining fuel when a charge exceeds it" (fun () ->
      let st = create ~max_steps:2 () in
      let exhausted f =
        raises ~expected:"step budget"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
          f
      in
      exhausted (fun () -> charge st 3);
      equal_int ~expected:0 (remaining_steps st);
      exhausted (fun () -> tick st));
  it "should accept the largest representable natural and reject overflow"
    (fun () ->
      equal_int ~expected:max_int (checked_add (max_int - 1) 1);
      equal_int ~expected:max_int (checked_add 0 max_int);
      equal_int ~expected:max_int (checked_mul 1 max_int);
      equal_int ~expected:(max_int - 1) (checked_mul 2 (max_int / 2));
      let overflow f =
        raises ~expected:"literal overflow"
          ~matches:(function Resource_exhausted Literal -> true | _ -> false)
          (fun () -> ignore (f ()))
      in
      overflow (fun () -> checked_add max_int 1);
      overflow (fun () -> checked_mul 2 ((max_int / 2) + 1)));
  it "should find free variables in ranges across each binder and term form"
    (fun () ->
      let x = explicit "x" in
      let cases =
        [
          (Var 0, [ 0 ]);
          (Lam (x, Var 0), []);
          (Lam (x, Lam (x, Var 2)), [ 0 ]);
          (Pi (x, Var 2, Var 0), [ 2 ]);
          (Pi ({ x with tactic = Some (Var 1) }, set, Var 0), [ 1 ]);
          ( Pi
              ( { x with transport_levels = Open_levels (Var 2, Var 0) },
                set,
                Var 0 ),
            [ 0; 2 ] );
          (Pi (x, Var 0, App (Var 3, Var 2)), [ 0; 1; 2 ]);
          (App (Var 2, Var 1), [ 1; 2 ]);
          (Proj (Var 3, 0, 7), [ 3 ]);
          (Sort (Proposition (Var 1)), [ 1 ]);
          (Sort (Omega 0), []);
          (Lit (Nat 0), []);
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
              assert_eq ~expected (free_in_range start count term);
              if start = 0 then assert_eq ~expected (free_in_prefix count term)
            done
          done)
        cases);
  it "should ensure that terms are equal up to binder names" (fun () ->
      let lam name body = Lam (explicit name, body) in
      require (equal_terms (lam "x" (Var 0)) (lam "y" (Var 0))) "names matter";
      require
        (not (equal_terms (lam "x" (Var 0)) (lam "x" (Var 1))))
        "bodies ignored";
      let hidden = { (explicit "x") with visibility = Implicit } in
      require
        (not
           (equal_terms (Pi (explicit "x", set, set)) (Pi (hidden, set, set))))
        "visibility ignored";
      let irrelevant = { (explicit "x") with irrelevant = true } in
      require
        (not
           (equal_terms
              (Pi (explicit "x", set, set))
              (Pi (irrelevant, set, set))))
        "relevance ignored";
      require (equal_terms (Lit (Nat 3)) (Lit (Nat 3))) "literals differ";
      require
        (not (equal_terms (Def 1) (Con 1)))
        "a definition equals a constructor";
      require
        (equal_terms (Proj (Var 0, 1, 7)) (Proj (Var 0, 1, 8)))
        "the projection's display identity matters");
  it "should distinguish term components that affect conversion" (fun () ->
      let x = explicit "x" in
      let implicit = { x with visibility = Implicit } in
      let cases =
        [
          (Lam (x, Var 0), Lam (implicit, Var 0));
          (Pi (x, Var 0, Var 0), Pi (x, Var 1, Var 0));
          (Pi (x, Var 0, Var 0), Pi (x, Var 0, Var 1));
          (Pi (x, set, set), Pi ({ x with erased = true }, set, set));
          (App (Var 0, Var 2), App (Var 1, Var 2));
          (App (Var 0, Var 1), App (Var 0, Var 2));
          (Proj (Var 0, 1, 7), Proj (Var 0, 2, 7));
          (Proj (Var 0, 1, 7), Proj (Var 1, 1, 7));
          (Sort (Universe (Var 0)), Sort (Universe (Var 1)));
          (Sort (Proposition (Var 0)), Sort (Universe (Var 0)));
          (Sort (Omega 0), Sort (Omega 1));
        ]
      in
      List.iter
        (fun (left, right) ->
          assert_eq ~expected:false (equal_terms left right))
        cases;
      let sorts =
        [ Omega 1; Interval_universe; Level_universe; Size_universe ]
      in
      List.iter
        (fun left ->
          List.iter
            (fun right ->
              assert_eq ~expected:(left = right)
                (equal_terms (Sort left) (Sort right)))
            sorts)
        sorts);
  it "should ensure that free variables respect binders" (fun () ->
      require (free_in 0 (Var 0)) "a variable is not free in itself";
      require (not (free_in 0 (Var 1))) "another variable is free";
      require
        (not (free_in 0 (Lam (explicit "x", Var 0))))
        "a bound variable is free";
      require
        (free_in 0 (Lam (explicit "x", Var 1)))
        "a free variable under a binder";
      require
        (free_in 0 (Pi (explicit "x", Var 0, Var 0)))
        "the domain is outside the binder";
      require (free_in 2 (App (Def 1, Sort (Universe (Var 2))))) "inside a sort";
      require (not (free_in 0 (Sort (Omega 1)))) "Setω has variables";
      (* An occurrence among the arguments of a metavariable may go away when
     the metavariable is solved; any other stays. *)
      require
        (free_in 0 (App (Meta 3, Var 0))
        && not (free_rigidly 0 (App (Meta 3, Var 0))))
        "an argument of a metavariable is a rigid occurrence";
      require
        (not (free_rigidly 0 (App (App (Meta 3, Var 1), App (Def 2, Var 0)))))
        "an occurrence deep in a metavariable's argument is rigid";
      require
        (free_rigidly 0 (App (Def 2, Var 0)))
        "an argument of a definition is not a rigid occurrence";
      require
        (free_rigidly 0 (App (App (Def 2, App (Meta 3, Var 0)), Var 0)))
        "an occurrence beside a metavariable is not rigid";
      require
        (free_rigidly 0 (Lam (explicit "x", Var 1))
        && not (free_rigidly 0 (Lam (explicit "x", Var 0))))
        "binders shift the variable");
  it "should classify each telescope slot like the independent scans" (fun () ->
      let b = explicit "p" in
      let annotated =
        {
          b with
          tactic = Some (Var 4);
          transport_levels = Open_levels (Var 5, Var 6);
        }
      in
      let last =
        App
          ( App (Proj (App (Meta 1, Var 1), 0, 9), Var 2),
            App (App (Meta 0, Var 3), Lam (b, Var 1)) )
      in
      let rec pad n t = if n = 0 then t else Pi (b, set, pad (n - 1) t) in
      let body = pad 7 (Pi (annotated, Pi (b, set, Var 0), last)) in
      let ty = VPi (b, set_value, { env = []; body }) in
      let indexes = telescope_uses ty (List.init 9 Fun.id) in
      let rec compare t =
        let expected =
          if free_rigidly 0 t then Rigid_use
          else if free_in 0 t then Under_meta
          else Absent
        in
        assert_eq ~expected (indexed_occurrence indexes t);
        assert_eq ~expected:(free_in 0 t) (uses_argument indexes t);
        match t with Pi (_, _, rest) -> compare rest | _ -> ()
      in
      compare body;
      assert_eq ~expected:Unindexed (indexed_occurrence indexes (Var 0));
      assert_eq ~expected:true (uses_argument indexes (Var 0));
      let skipped = index_telescope body in
      assert_eq ~expected:Under_meta (indexed_occurrence skipped last);
      assert_eq ~expected:None (telescope_uses ty [ 1; 2 ]);
      assert_eq ~expected:None (index_telescope (pad 6 (Var 0)));
      let rec shared n =
        if n = 0 then set
        else
          let t = shared (n - 1) in
          App (t, t)
      in
      assert_eq ~expected:None (index_telescope (pad 8 (shared 30))));
  it "should keep a long rigid spine distinct from a meta application"
    (fun () ->
      let rec apply n f =
        if n = 0 then App (f, Var 0) else apply (n - 1) (App (f, set))
      in
      assert_eq ~expected:true (free_rigidly 0 (apply 4096 (Def 7)));
      assert_eq ~expected:false (free_rigidly 0 (apply 4096 (Meta 0)));
      assert_eq ~expected:true
        (free_rigidly 0 (apply 4096 (Proj (Meta 0, 0, 0)))));
  it "should check the current family solution before dropping an operand"
    (fun () ->
      let st = create () in
      let m = fresh_meta st in
      let binder = explicit "x" in
      let family body = VLam (binder, { env = []; body }) in
      let needs fn =
        codomain_needs_argument st
          { env = [ zero_level; fn ]; body = App (Var 2, Var 0) }
      in
      let argument = EApp (VRigid (0, [])) in
      let applied = VFlex (m, [ argument ]) in
      assert_eq ~expected:true (needs applied);
      st.metas.(m).solution <- Some (family (Lam (binder, Var 1)));
      assert_eq ~expected:false (needs applied);
      assert_eq ~expected:true (needs (VFlex (m, [ EProj (0, 1) ])));
      assert_eq ~expected:true (needs (VFlex (m, [ argument; argument ])));
      st.metas.(m).solution <- Some (family (Lam (binder, Var 0)));
      assert_eq ~expected:true (needs applied);
      st.metas.(m).solution <- None;
      assert_eq ~expected:true (needs applied);
      assert_eq ~expected:false (needs (family (Def level_zero)));
      assert_eq ~expected:true (needs (family (App (Meta m, Var 0))));
      assert_eq ~expected:true (needs (family (Proj (Var 0, 0, 1))));
      let rec shared n =
        if n = 0 then Def level_zero
        else
          let sub = shared (n - 1) in
          App (sub, sub)
      in
      assert_eq ~expected:true (needs (family (shared 30))));
  it "should find rigid variables in dependent domains and codomains" (fun () ->
      let binder = explicit "x" in
      assert_eq ~expected:true (free_rigidly 0 (Pi (binder, Var 0, Var 0)));
      assert_eq ~expected:true (free_rigidly 0 (Pi (binder, set, Var 1)));
      assert_eq ~expected:false (free_rigidly 0 (Pi (binder, set, Var 0)));
      assert_eq ~expected:true (free_rigidly 0 (Proj (Var 0, 0, 8)));
      assert_eq ~expected:false (free_rigidly 0 (Sort (Omega 0))));
  it "should ensure that spines and names are viewed structurally" (fun () ->
      let head, arguments = spine_view [] (App (App (Def 9, Var 0), Var 1)) in
      require
        (head = Def 9 && arguments = [ Var 0; Var 1 ])
        "the spine was reordered";
      let head, arguments = spine_view [] (Var 3) in
      require (head = Var 3 && arguments = []) "a head has arguments";
      equal_string ~expected:"c" (short_name "A.B.c");
      equal_string ~expected:"plain" (short_name "plain");
      equal_string ~expected:"A." (short_name "A."))
