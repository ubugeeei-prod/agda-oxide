let equal_int, raises, assert_eq = Test.(equal_int, raises, assert_eq)
let variable = Unify_fixture_test.variable

let register it =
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
      assert_eq ~expected:Unify.Different (Unify.probe_equate st 0 a impossible))
