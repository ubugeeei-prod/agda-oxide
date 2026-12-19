let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let set, variable = Unify_fixture_test.(set, variable)
let selection = Unify_fixture_test.selection

let register it =
  it "should compare flat maxima inside repeated projections" (fun () ->
      let st = Term.create () in
      let _, first, _ = Unify_fixture_test.pair st ~irrelevant:false in
      let i = variable 1 and j = variable 2 and k = variable 3 in
      let at constant atoms =
        Eval.apply st
          (Eval.project st (variable 0) 0 first)
          (Term.VLevel (constant, atoms))
      in
      let a = at 0 [ (i, 0); (j, 1) ] in
      let check expected b =
        let maximum = Term.VLevel (0, [ (a, 0); (b, 0) ]) in
        assert_eq ~expected (Unify.probe_equate st 4 a maximum);
        assert_eq ~expected (Unify.probe_equate st 4 maximum a)
      in
      check Unify.Fits (at 0 [ (j, 1); (i, 0) ]);
      check Unify.Different (at 0 [ (j, 0); (i, 0) ]);
      check Unify.Different (at 0 [ (i, 0); (k, 1) ]);
      check Unify.Different (at 0 [ (i, 0); (j, 1); (k, 0) ]);
      check Unify.Different (at 0 [ (j, 1) ]);
      check Unify.Different (at 2 [ (i, 0); (j, 1) ]);
      assert_eq ~expected:[] (Term.postponed st));
  it "should collapse duplicate projected levels only at matching arguments"
    (fun () ->
      let st = Term.create () in
      let _, first, second = Unify_fixture_test.pair st ~irrelevant:false in
      let at receiver field projection argument =
        Eval.apply st (Eval.project st receiver field projection) argument
      in
      let r = variable 0 and s = variable 1 and i = variable 2 in
      let a = at r 0 first i in
      let check expected b =
        let maximum = Term.VLevel (0, [ (a, 0); (b, 0) ]) in
        assert_eq ~expected (Unify.probe_equate st 3 a maximum);
        assert_eq ~expected (Unify.probe_equate st 3 maximum a)
      in
      check Unify.Fits (at r 0 first i);
      check Unify.Different (at r 1 second i);
      check Unify.Different (at s 0 first i);
      check Unify.Different (at r 0 first Term.zero_level);
      assert_eq ~expected:[] (Term.postponed st));
  it
    "should keep applied level bounds separate without matching variable spines"
    (fun () ->
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let waits ?(guarded = false) xs ys =
        let st = Term.create () in
        let applied xs =
          Term.VFlex
            ( Term.fresh_meta st,
              List.map (fun x -> Term.EApp { Term.operand_raw = x }) xs )
        in
        let l = applied xs and r = applied ys in
        let join = Eval.level_maximum st in
        if guarded then Unify.postpone_guarded st 3 l (join l r)
        else Unify.equate st 3 l (join l r);
        Unify.equate st 3 (join r l) r;
        equal_int ~expected:0 (Term.solved_count st);
        equal_int ~expected:2 (List.length (Term.postponed st))
      in
      waits [ j; i ] [ k; i ];
      waits [ j; i ] [ j ];
      waits [ j; j ] [ j; j ];
      waits [ j; Term.zero_level ] [ j; Term.zero_level ];
      waits [ j; i ] [ i; j ];
      waits ~guarded:true [ j; i ] [ j; i ]);
  it "should decline a repeated slot before trying to solve applied bounds"
    (fun () ->
      let st = Term.create () in
      let i = variable 0 and j = variable 1 in
      let applied () =
        Term.VFlex
          ( Term.fresh_meta st,
            [
              Term.EApp { Term.operand_raw = j };
              Term.EApp { Term.operand_raw = i };
              Term.EApp { Term.operand_raw = i };
            ] )
      in
      let a = applied () and b = applied () in
      assert_eq ~expected:false
        (Unify.absorb_level_maximum st 2 a (Eval.level_maximum st a b));
      equal_int ~expected:0 (Term.solved_count st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should charge both alignment and matching of applied level arguments"
    (fun () ->
      let prefix =
        List.init 8 (fun i -> Term.EApp { Term.operand_raw = variable (9 - i) })
      in
      let exhaust xs ys =
        let st = Term.create ~max_steps:8 () in
        let a = Term.VFlex (Term.fresh_meta st, xs)
        and b = Term.VFlex (Term.fresh_meta st, ys) in
        let maximum = Term.VLevel (0, [ (a, 0); (b, 0) ]) in
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (Unify.absorb_level_maximum st 10 a maximum));
        equal_int ~expected:0 (Term.solved_count st);
        assert_eq ~expected:[] (Term.postponed st)
      in
      (* The shared prefix consumes the budget before either the last
         comparison or the separate match against the single operand. *)
      exhaust
        (prefix @ [ Term.EApp { Term.operand_raw = variable 0 } ])
        (prefix @ [ Term.EApp { Term.operand_raw = variable 1 } ]);
      exhaust prefix prefix);
  it "should distinguish the same level functions at different arguments"
    (fun () ->
      let st = Term.create () in
      let a = Term.fresh_meta st and b = Term.fresh_meta st in
      let at m x = Term.VFlex (m, [ Term.EApp { Term.operand_raw = x } ]) in
      let join x = Eval.level_maximum st (at a x) (at b x) in
      let i = variable 0 in
      Unify.equate st 1 (at a Term.zero_level) (join Term.zero_level);
      Unify.equate st 1 (at b i) (join i);
      equal_int ~expected:0 (Term.solved_count st);
      equal_int ~expected:2 (List.length (Term.postponed st));
      (* The constant zero function and the identity satisfy both bounds. *)
      Unify.equate st 1 (at a i) Term.zero_level;
      Unify.equate st 1 (at b i) i;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should allow strict level bounds that share only the middle application"
    (fun () ->
      let check reverse =
        let st = Term.create () in
        let applied () =
          Term.VFlex
            (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = variable 0 } ])
        in
        let a = applied () and b = applied () and c = applied () in
        let join = Eval.level_maximum st in
        (* c ≤ a ≤ b does not imply a = b, in either order of the join. *)
        assert_eq ~expected:false (Unify.absorb_level_maximum st 1 b (join a c));
        Unify.equate st 1 a (join a c);
        Unify.equate st 1 b (if reverse then join b a else join a b);
        equal_int ~expected:0 (Term.solved_count st);
        equal_int ~expected:2 (List.length (Term.postponed st));
        Unify.equate st 1 c Term.zero_level;
        Unify.equate st 1 a Term.zero_level;
        Unify.equate st 1 b (Eval.level_successor st Term.zero_level);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] (Term.postponed st)
      in
      check false;
      check true);
  it "should search the first 32 pending equations for a reciprocal bound"
    (fun () ->
      let probe padding =
        let st = Term.create () in
        let applied () =
          Term.VFlex
            (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = variable 0 } ])
        in
        let a = applied () and b = applied () in
        let join = Eval.level_maximum st a b in
        Unify.equate st 1 a join;
        for _ = 1 to padding do
          Unify.postpone_guarded st 1 a join
        done;
        let result = Unify.probe_equate st 1 b join in
        equal_int ~expected:0 (Term.solved_count st);
        equal_int ~expected:(padding + 1) (List.length (Term.postponed st));
        result
      in
      assert_eq ~expected:Unify.Fits (probe 31);
      assert_eq ~expected:Unify.Waits (probe 32));
  it "should charge guarded equations while scanning for a reciprocal bound"
    (fun () ->
      let st = Term.create ~max_steps:8 () in
      let a = Term.VFlex (Term.fresh_meta st, [])
      and b = Term.VFlex (Term.fresh_meta st, []) in
      let join = Term.VLevel (0, [ (a, 0); (b, 0) ]) in
      for _ = 1 to 9 do
        Unify.postpone_guarded st 0 a join
      done;
      let pending = Term.postponed st in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.absorb_level_maximum st 0 b join));
      equal_int ~expected:0 (Term.solved_count st);
      assert_eq ~expected:pending (Term.postponed st));
  it "should reject a level bound containing its own successor" (fun () ->
      let st = Term.create () in
      let a = Term.VFlex (Term.fresh_meta st, [])
      and b = Term.VFlex (Term.fresh_meta st, []) in
      let impossible = Eval.level_maximum st (Eval.level_successor st a) b in
      assert_eq ~expected:Unify.Different (Unify.probe_equate st 0 a impossible));
  it
    "should subtract a common successor from an open level with a constant \
     floor" (fun () ->
      let st = Term.create () in
      let suc = Eval.level_successor st and join = Eval.level_maximum st in
      let a = variable 0 in
      let hole =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = a } ])
      in
      let two = suc (suc Term.zero_level) in
      let target = join (suc two) (suc a) in
      assert_eq ~expected:true (Unify.try_equate st 1 (suc hole) target);
      assert_eq ~expected:true (Unify.convertible st 1 hole (join two a)));
  it "should postpone a level equation while one of its atoms can still reduce"
    (fun () ->
      let st = Term.create ~max_steps:1024 () in
      let select, chosen =
        selection ~result_type:(fun _ -> Term.Def Term.level_type) st
      in
      let suc = Eval.level_successor st in
      let a = variable 1 in
      let pending = Term.VFlex (Term.fresh_meta st, []) in
      let fixed = suc a in
      let right = suc (select pending a) in
      assert_eq ~expected:Unify.Waits (Unify.probe_equate st 2 fixed right);
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 2 fixed (suc (select (variable 0) a)));
      Unify.equate st 2 fixed right;
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 2 pending chosen;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should solve only a maximum of unshifted flexible levels to zero"
    (fun () ->
      let st = Term.create () in
      let join = Eval.level_maximum st and suc = Eval.level_successor st in
      let hole () = Term.VFlex (Term.fresh_meta st, []) in
      let a = hole () and b = hole () and c = hole () and d = hole () in
      Unify.equate st 0 (join a b) Term.zero_level;
      Unify.equate st 0 Term.zero_level (join c d);
      List.iter
        (fun level ->
          assert_eq ~expected:true
            (Unify.convertible st 0 level Term.zero_level))
        [ a; b; c; d ];
      let waits level =
        assert_eq ~expected:Unify.Waits
          (Unify.probe_equate st 1 level Term.zero_level)
      in
      waits (join (suc (hole ())) (hole ()));
      waits (join (variable 0) (hole ()));
      waits (join (suc Term.zero_level) (join (hole ()) (hole ()))));
  it "should compare open levels by their constants and shifted variables"
    (fun () ->
      let st = Term.create ~max_steps:100_000 () in
      let a = variable 0 and b = variable 1 in
      let suc = Eval.level_successor st and join = Eval.level_maximum st in
      let one = suc Term.zero_level in
      (* Zero tests the constant floor. A large value for one variable
         exposes its presence and offset independently of the other. *)
      let valuations = [ (0, 0); (8, 0); (0, 8) ] in
      let cases =
        [
          (Term.zero_level, fun _ _ -> 0);
          (one, fun _ _ -> 1);
          (a, fun x _ -> x);
          (b, fun _ y -> y);
          (suc a, fun x _ -> x + 1);
          (join one a, fun x _ -> max 1 x);
          (join one (suc a), fun x _ -> x + 1);
          (join (suc one) a, fun x _ -> max 2 x);
          (join a b, max);
          (join b a, max);
          (join a (suc b), fun x y -> max x (y + 1));
          (join (suc a) b, fun x y -> max (x + 1) y);
          (suc (join a b), fun x y -> max x y + 1);
          (join (suc a) (suc b), fun x y -> max (x + 1) (y + 1));
        ]
      in
      List.iter
        (fun (level, expected) ->
          let quoted = Eval.quote st 2 level in
          List.iter
            (fun (x, y) ->
              let env =
                [
                  { Term.operand_raw = Term.VLevel (y, []) };
                  { Term.operand_raw = Term.VLevel (x, []) };
                ]
              in
              assert_eq
                ~expected:(Term.VLevel (expected x y, []))
                (Eval.eval st env quoted))
            valuations;
          List.iter
            (fun (other, other_expected) ->
              let compare relation =
                List.for_all
                  (fun (x, y) -> relation (expected x y) (other_expected x y))
                  valuations
              in
              assert_eq ~expected:(compare ( = ))
                (Unify.convertible st 2 level other);
              assert_eq ~expected:(compare ( <= ))
                (Unify.sort_leq st 2 (Term.VUniverse level)
                   (Term.VUniverse other)))
            cases)
        cases);
  it "should compare and raise proposition and omega sorts" (fun () ->
      let st = Term.create () in
      let prop = Term.VProposition Term.zero_level in
      let higher_prop =
        Term.VProposition (Eval.level_successor st Term.zero_level)
      in
      let omega = Term.VOmega 2 and higher = Term.VOmega 3 in
      List.iter
        (fun (left, right, expected) ->
          assert_eq ~expected (Unify.sort_leq st 0 left right))
        [
          (prop, prop, true);
          (prop, higher_prop, true);
          (higher_prop, prop, false);
          (prop, Term.VUniverse Term.zero_level, true);
          (Term.VUniverse Term.zero_level, prop, false);
          (omega, omega, true);
          (omega, higher, true);
          (higher, omega, false);
        ];
      assert_eq ~expected:true
        (Unify.convertible st 0 (Term.VSort omega) (Term.VSort (Term.VOmega 2)));
      assert_eq ~expected:false
        (Unify.convertible st 0 (Term.VSort omega) (Term.VSort higher));
      assert_eq ~expected:higher (Unify.pi_sort st 0 omega higher);
      assert_eq ~expected:higher (Unify.pi_sort st 0 higher omega);
      assert_eq ~expected:higher (Unify.successor_sort st omega));
  it "should order Propω below Setω and keep the codomain's kind" (fun () ->
      let st = Term.create () in
      let prop = Term.VProposition Term.zero_level
      and set = Term.VUniverse Term.zero_level in
      let prop_omega = Term.VProposition_omega 0 and omega = Term.VOmega 0 in
      List.iter
        (fun (left, right, expected) ->
          assert_eq ~expected (Unify.sort_leq st 0 left right))
        [
          (prop, prop_omega, true);
          (set, prop_omega, false);
          (prop_omega, omega, true);
          (omega, prop_omega, false);
          (prop_omega, Term.VProposition_omega 1, true);
          (Term.VProposition_omega 1, omega, false);
          (prop_omega, prop, false);
        ];
      assert_eq ~expected:false
        (Unify.convertible st 0 (Term.VSort prop_omega) (Term.VSort omega));
      assert_eq ~expected:prop_omega (Unify.pi_sort st 0 omega prop);
      assert_eq ~expected:omega (Unify.pi_sort st 0 prop_omega set);
      assert_eq ~expected:(Term.VProposition_omega 1)
        (Unify.pi_sort st 0 (Term.VOmega 1) prop_omega);
      assert_eq ~expected:(Term.VOmega 1) (Unify.successor_sort st prop_omega);
      match Unify.pi_sort st 0 set prop with
      | Term.VProposition level ->
          require (Unify.convertible st 0 level Term.zero_level) "Set → Prop"
      | _ -> fail "a function into Prop left Prop");
  it "should ensure that sorts of function types follow their levels" (fun () ->
      let st = Term.create () in
      let one = Eval.level_successor st Term.zero_level in
      (match
         Unify.pi_sort st 0 (Term.VUniverse Term.zero_level)
           (Term.VUniverse one)
       with
      | Term.VUniverse level ->
          require (Unify.convertible st 0 level one) "max of 0 and 1"
      | _ -> fail "a small function type left the hierarchy");
      (match
         Unify.pi_sort st 0 (Term.VUniverse Term.zero_level)
           (Term.VUniverse (variable 0))
       with
      | Term.VOmega 0 -> ()
      | _ -> fail "a level-polymorphic function type has a finite level");
      require
        (Unify.sort_leq st 0 (Term.VUniverse Term.zero_level)
           (Term.VUniverse one))
        "Set ≤ Set₁";
      require
        (not
           (Unify.sort_leq st 0 (Term.VUniverse one)
              (Term.VUniverse Term.zero_level)))
        "Set₁ ≤ Set";
      require
        (Unify.sort_leq st 0 (Term.VUniverse one) (Term.VOmega 0))
        "Set₁ ≤ Setω";
      require
        (not (Unify.sort_leq st 0 (Term.VOmega 0) (Term.VUniverse one)))
        "Setω ≤ Set₁";
      match Unify.successor_sort st (Term.VUniverse Term.zero_level) with
      | Term.VUniverse level ->
          require (Unify.convertible st 0 level one) "the sort of Set"
      | _ -> fail "the sort of Set is not a universe");
  it "should keep an outer maximum and detect a dependent level spine"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let outer = Eval.level_maximum st (variable 0) (Term.VFlex (meta, [])) in
      let domain = Term.VUniverse Term.zero_level in
      (match Unify.pi_sort st 1 domain (Term.VProposition outer) with
      | Term.VProposition result -> assert (Unify.convertible st 1 result outer)
      | _ -> fail "an outer level left its universe");
      let dependent =
        Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 1 } ])
      in
      assert (
        Unify.pi_sort st 1 domain (Term.VUniverse dependent) = Term.VOmega 0));
  it "should keep outer variable applications when strengthening a codomain"
    (fun () ->
      let st = Term.create () in
      let domain = Term.VUniverse Term.zero_level in
      let outer =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = variable 1 } ])
      in
      let inner =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = variable 2 } ])
      in
      assert_eq ~expected:(Term.VUniverse outer)
        (Unify.pi_sort st 2 domain (Term.VUniverse outer));
      assert_eq ~expected:(Term.VProposition_omega 0)
        (Unify.pi_sort st 2 domain (Term.VProposition inner)));
  it "should preserve a positive floor in a level equation against zero"
    (fun () ->
      let st = Term.create () in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      let floor = Eval.level_successor st Term.zero_level in
      let maximum = Eval.level_maximum st floor hole in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 0 maximum Term.zero_level);
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 0 Term.zero_level maximum));
  it "should detect an inner level among otherwise outer atoms" (fun () ->
      let st = Term.create () in
      let both = Eval.level_maximum st (variable 0) (variable 1) in
      assert_eq ~expected:(Term.VOmega 0)
        (Unify.pi_sort st 1 (Term.VUniverse Term.zero_level)
           (Term.VUniverse both)));
  it "should keep a constructor-refined family with unsupported arguments open"
    (fun () ->
      let st = Term.create () in
      let _, choice = selection st in
      let carrier =
        match choice with
        | Term.VCon (id, []) -> (Term.constructor_info st id).Term.datatype
        | _ -> fail "expected the choice constructor"
      in
      let meta = Term.fresh_meta st in
      let family =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = choice };
              Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 0) };
            ] )
      in
      Unify.equate st 0 family (Term.VDef (carrier, []));
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:1 (List.length (Term.postponed st)));
  it "should preserve reflexive and strict ordering between omega sorts"
    (fun () ->
      let st = Term.create () in
      let smaller = Term.VOmega 0 and larger = Term.VOmega 1 in
      assert_eq ~expected:true (Unify.sort_leq st 0 smaller smaller);
      assert_eq ~expected:true (Unify.sort_leq st 0 smaller larger);
      assert_eq ~expected:false (Unify.sort_leq st 0 larger smaller));
  it "should keep a level equation with a rigid atom open against zero"
    (fun () ->
      let st = Term.create () in
      let rigid = variable 0 in
      let hole =
        Term.VFlex
          (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = rigid } ])
      in
      let maximum = Eval.level_maximum st rigid hole in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1 maximum Term.zero_level);
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1 Term.zero_level maximum))
