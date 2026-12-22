let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let variable = Unify_fixture_test.variable
let mismatch = Unify_fixture_test.mismatch
let selection = Unify_fixture_test.selection

let register it =
  it "should retry the original record when a repeated level join settles"
    (fun () ->
      let check eval_mode reverse conflict =
        let module F = Unify_fixture_test in
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let level = Term.Def Term.level_type in
        let pi t = Term.Pi (Term.explicit "l", level, t) in
        let field name = (name, false, fun _ -> level) in
        let pair, constructor =
          F.record_fixture st ~name:"Pair" ~parameters:0 F.set
            (fun data -> pi (pi (Term.Def data)))
            [ field "fst"; field "snd" ]
        in
        let body =
          Term.App (Term.App (Term.Con constructor, Term.Var 3), Term.Var 2)
        in
        let build =
          F.function_of st "build"
            (pi (pi (pi (pi (Term.Def pair)))))
            (Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body body)))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let i = variable 0 and j = variable 1 in
        let call x y =
          let args = [ x; y; i; j ] in
          Term.VCall
            ( build,
              Term.spine_of args,
              Eval.force st (Eval.apply_global st build args) )
        in
        let fresh () =
          Term.VFlex (Term.fresh_meta st, Term.spine_of [ i; j ])
        in
        let a = fresh () and b = fresh () and c = fresh () in
        let x = fresh () and y = fresh () and alias = fresh () in
        let first = Eval.level_maximum st a b in
        let both = Eval.level_maximum st first c in
        Unify.equate st 2 x both;
        Unify.equate st 2 y both;
        Unify.equate st 2 alias (call first c);
        let direct = call x y in
        let left, right =
          if reverse then (alias, direct) else (direct, alias)
        in
        Unify.equate st 2 left right;
        (match st.postponed with
        | [ q ] ->
            require (q.left == left && q.right == right) "lost record operands"
        | _ -> Test.fail "expected one pending record");
        equal_int ~expected:3 (Term.solved_count st);
        Unify.equate st 2 a i;
        Unify.equate st 2 b i;
        Unify.equate st 2 c (if conflict then j else i);
        assert_eq ~expected:conflict (Option.is_some (Unify.retry st));
        assert_eq ~expected:[] st.postponed;
        equal_int ~expected:0 st.depth
      in
      List.iter
        (fun mode ->
          check mode false false;
          check mode true false;
          check mode false true;
          check mode true true)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should solve a level maximum when only the meta can reach a numeral"
    (fun () ->
      let check swapped =
        let st = Term.create () in
        let suc = Eval.level_successor st and join = Eval.level_maximum st in
        let one = suc Term.zero_level in
        let two = suc one in
        let fresh () =
          Term.VFlex (Term.fresh_meta st, Term.spine_of [ variable 0 ])
        in
        let equate a b =
          if swapped then Unify.equate st 1 b a else Unify.equate st 1 a b
        in
        let plain = fresh () and shifted = fresh () in
        equate (join one plain) two;
        equate (join two (suc shifted)) (suc two);
        assert_eq ~expected:true (Unify.convertible st 1 plain two);
        assert_eq ~expected:true (Unify.convertible st 1 shifted two);
        assert_eq ~expected:[] (Term.postponed st);
        let bounded = fresh () in
        equate (join two bounded) two;
        equal_int ~expected:1 (List.length (Term.postponed st));
        equate bounded one;
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] (Term.postponed st)
      in
      List.iter check [ false; true ]);
  it "should ensure that level equations are inverted" (fun () ->
      let st = Term.create () in
      let a = variable 0 in
      let suc = Eval.level_successor st in
      let meta = Term.fresh_meta st in
      let applied = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = a } ]) in
      Unify.equate st 1 (suc applied) (suc (suc a));
      require
        (Unify.convertible st 1 applied (suc a))
        "a successor was not inverted";
      let meta = Term.fresh_meta st in
      let applied = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = a } ]) in
      (* ?m ⊔ a = lzero forces both to be lzero; a is a variable, so it fails. *)
      mismatch (fun () -> Unify.equate st 1 (suc a) Term.zero_level);
      Unify.equate st 1 applied Term.zero_level;
      require
        (Unify.convertible st 1 applied Term.zero_level)
        "a level was not solved";
      mismatch (fun () -> Unify.equate st 1 a (suc a)));
  it "should keep a level applied to a constructor argument waiting" (fun () ->
      (* A solution could match on the constructor. Agda 2.8.0 leaves
         [?ℓ true a = lsuc a] unsolved; a level under an anonymous arrow
         never takes that argument. *)
      let st = Term.create ~max_steps:4096 () in
      let _, choice = selection st in
      let a = variable 1 in
      let meta = Term.fresh_meta st in
      let goal =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = a };
              Term.EApp { Term.operand_raw = choice };
            ] )
      in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 2 goal (Eval.level_successor st a));
      equal_int ~expected:0 (Term.solved_count st));
  it "should subtract a successor only when every level component admits it"
    (fun () ->
      let st = Term.create () in
      let suc = Eval.level_successor st and join = Eval.level_maximum st in
      let a = variable 0 and b = variable 1 in
      let applied meta =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = b };
              Term.EApp { Term.operand_raw = a };
            ] )
      in
      let expected = join a (suc b) in
      let rhs = join (suc a) (suc (suc b)) in
      let left = applied (Term.fresh_meta st)
      and right = applied (Term.fresh_meta st) in
      Unify.equate st 2 (suc left) rhs;
      Unify.equate st 2 rhs (suc right);
      assert_eq ~expected:true (Unify.convertible st 2 left expected);
      assert_eq ~expected:true (Unify.convertible st 2 right expected);
      let waits lhs rhs =
        assert_eq ~expected:Unify.Waits (Unify.probe_equate st 2 lhs rhs)
      in
      waits (suc (suc (applied (Term.fresh_meta st)))) rhs;
      waits (suc (applied (Term.fresh_meta st))) Term.zero_level;
      waits
        (join (suc (suc Term.zero_level)) (suc (applied (Term.fresh_meta st))))
        rhs);
  it "should retry a shifted level after its rigid head's arguments settle"
    (fun () ->
      let check ~joined ~swapped =
        let st = Term.create () in
        let i = variable 1 and j = variable 2 in
        let meta = Term.fresh_meta st in
        let unknown =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = j };
                Term.EApp { Term.operand_raw = i };
              ] )
        in
        let family x =
          let value =
            Term.VRigid
              ( 0,
                [
                  Term.EApp { Term.operand_raw = j };
                  Term.EApp { Term.operand_raw = x };
                ] )
          in
          let raised = Eval.level_successor st value in
          if joined then Eval.level_maximum st i raised else raised
        in
        let lhs = family unknown and rhs = family i in
        assert_eq ~expected:false (Unify.convertible st 3 lhs rhs);
        Unify.equate st 3 lhs rhs;
        equal_int ~expected:1 (List.length (Term.postponed st));
        assert_eq ~expected:false (Term.meta_solved st meta);
        Unify.equate st 3 unknown (if swapped then j else i);
        assert_eq ~expected:swapped (Option.is_some (Unify.retry st));
        assert_eq ~expected:(not swapped) (Unify.convertible st 3 lhs rhs)
      in
      check ~joined:false ~swapped:false;
      check ~joined:false ~swapped:true;
      check ~joined:true ~swapped:false;
      check ~joined:true ~swapped:true);
  it "should compare a maximum whose rigid operands settle to one application"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let i = variable 1 and j = variable 2 in
      let meta = Term.fresh_meta st in
      let hole =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = j };
              Term.EApp { Term.operand_raw = i };
            ] )
      in
      let atom x =
        Term.VRigid
          ( 0,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = i };
            ] )
      in
      let one = atom i in
      let joined = Eval.level_maximum st (atom hole) one in
      let suc = Eval.level_successor st in
      assert_eq ~expected:false (Unify.convertible st 3 joined one);
      Unify.equate st 3 joined one;
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 3 hole i;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:true (Unify.convertible st 3 one joined);
      assert_eq ~expected:true (Unify.convertible st 3 (suc joined) (suc one));
      assert_eq ~expected:false (Unify.convertible st 3 (suc joined) one);
      assert_eq ~expected:false (Unify.convertible st 3 joined (atom j)));
  it "should charge the operands of each repeated level application" (fun () ->
      let st = Term.create ~max_steps:8 () in
      let args =
        List.init 8 (fun i -> Term.EApp { Term.operand_raw = variable (i + 1) })
      in
      let atom = Term.VRigid (0, args) in
      let single = (0, [ (atom, 0) ]) in
      let repeated = (0, [ (atom, 0); (atom, 0) ]) in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.level_equal st 9 single repeated)));
  it "should reject a shifted rigid application with only frozen operands"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Term.freeze_meta st meta;
      let shifted arg =
        Eval.level_successor st
          (Term.VRigid (0, [ Term.EApp { Term.operand_raw = arg } ]))
      in
      let lhs = shifted (Term.VFlex (meta, []))
      and rhs = shifted (variable 1) in
      assert_eq ~expected:Unify.Different (Unify.probe_equate st 2 lhs rhs);
      assert_eq ~expected:[] (Term.postponed st));
  it "should share a level when opposite bounds meet across binders" (fun () ->
      let st = Term.create () in
      let older = Term.fresh_meta st and younger = Term.fresh_meta st in
      Term.keep_meta st older;
      Term.keep_meta st younger;
      let a = Term.VFlex (older, []) and b = Term.VFlex (younger, []) in
      let join = Eval.level_maximum st in
      let first = join a b and second = join b a in
      Unify.equate st 2 a first;
      equal_int ~expected:1 (List.length (Term.postponed st));
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 3 second b);
      assert_eq ~expected:false (Term.meta_solved st older);
      assert_eq ~expected:false (Term.meta_solved st younger);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 3 second b;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:false (Term.meta_solved st older);
      assert_eq ~expected:true (Term.meta_solved st younger);
      assert_eq ~expected:true (Unify.convertible st 0 a b));
  it "should meet opposite bounds at the same local level across binders"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let at x y =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      let i = variable 0 and j = variable 1 in
      let join = Eval.level_maximum st in
      Unify.equate st 2 i (join (at i j) i);
      assert_eq ~expected:false (Term.meta_solved st meta);
      Unify.equate st 3 (join i (at i j)) (at i j);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:true (Unify.convertible st 2 (at j i) j));
  it "should meet both bounds on a successor across extra binders" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let at x y =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      let i = variable 0 and j = variable 1 in
      let join = Eval.level_maximum st and suc = Eval.level_successor st in
      let m = at i j and bound = suc i in
      Unify.equate st 2 bound (join m bound);
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 3 (join bound m) m);
      assert_eq ~expected:false (Term.meta_solved st meta);
      Unify.equate st 3 (join bound m) m;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert (Unify.convertible st 2 (at j i) (suc j)));
  it "should leave reciprocal joins open without type evidence" (fun () ->
      let check reverse =
        let st = Term.create () in
        let meta = Term.fresh_meta st in
        let i = variable 0 and j = variable 1 in
        let join = Eval.level_maximum st in
        let m = Term.VFlex (meta, Term.spine_of [ i; j ]) in
        let bound = join i j in
        let a, b = if reverse then (m, bound) else (bound, m) in
        Unify.equate st 2 a (join m bound);
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected:Unify.Waits
          (Unify.probe_equate st 3 (join bound m) b);
        assert_eq ~expected:false (Term.meta_solved st meta);
        Unify.equate st 3 (join bound m) b;
        assert_eq ~expected:None (Unify.retry st);
        assert (Term.postponed st <> []);
        assert_eq ~expected:false (Term.meta_solved st meta)
      in
      check false;
      check true);
  it "should postpone guarded and mismatched reciprocal joins" (fun () ->
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let waits ?(guarded = false) other xs ys =
        let st = Term.create () in
        let meta = Term.fresh_meta st in
        let at args = Term.VFlex (meta, Term.spine_of args) in
        let join = Eval.level_maximum st in
        let bound = join i j in
        let first = join (at xs) bound in
        if guarded then Unify.postpone_guarded st 3 first bound
        else Unify.equate st 3 first bound;
        Unify.equate st 4 (at ys) (join (join i other) (at ys));
        assert_eq ~expected:false (Term.meta_solved st meta)
      in
      waits j [ i; j ] [ j; i ];
      waits j [ i ] [ i ];
      waits k [ i; j; k ] [ i; j; k ];
      waits j [ i; j; i ] [ i; j; i ];
      waits ~guarded:true j [ i; j ] [ i; j ]);
  it "should require the exact reciprocal successor bound" (fun () ->
      let i = variable 0 and j = variable 1 in
      let waits ?(guarded = false) upper lower xs ys =
        let st = Term.create () in
        let meta = Term.fresh_meta st in
        let at args =
          Term.VFlex
            (meta, List.map (fun x -> Term.EApp { Term.operand_raw = x }) args)
        in
        let join = Eval.level_maximum st in
        let upper = upper st and lower = lower st in
        let first = join (at xs) upper in
        if guarded then Unify.postpone_guarded st 2 first upper
        else Unify.equate st 2 first upper;
        Unify.equate st 3 (at ys) (join lower (at ys));
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:2 (List.length (Term.postponed st))
      in
      let suc st = Eval.level_successor st i in
      waits suc (fun _ -> i) [ j; i ] [ j; i ];
      waits suc suc [ j; i ] [ i; j ];
      waits suc suc [ i; i ] [ i; i ];
      waits suc suc [ j ] [ j ];
      waits ~guarded:true suc suc [ j; i ] [ j; i ]);
  it "should respect the parameter position in permuted level bounds" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let at x y z =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = z };
            ] )
      in
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let applied = at i k j in
      let join = Eval.level_maximum st in
      Unify.equate st 3 i (join applied i);
      assert_eq ~expected:false (Term.meta_solved st meta);
      Unify.equate st 4 applied (join i applied);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:j (Eval.force st (at j k i)));
  let generalized st =
    let m = Term.fresh_meta st in
    Term.keep_meta st m;
    Term.freeze_meta st m;
    Term.VFlex (m, [])
  in
  it "should project a generalized level across the written binders" (fun () ->
      let st = Term.create () in
      let x = generalized st in
      let y = generalized st in
      let meta = Term.fresh_meta st in
      let at a b =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = a };
              Term.EApp { Term.operand_raw = b };
              Term.EApp { Term.operand_raw = variable 1 };
              Term.EApp { Term.operand_raw = variable 0 };
            ] )
      in
      let applied = at y x and join = Eval.level_maximum st in
      Unify.equate st 2 x (join applied x);
      assert_eq ~expected:false (Term.meta_solved st meta);
      Unify.equate st 3 applied (join x applied);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:(variable 2)
        (Eval.force st (at (variable 3) (variable 2))));
  it "should require matching generalized parameters and distinct local slots"
    (fun () ->
      let i = variable 0 and j = variable 1 in
      let st = Term.create () in
      let x = generalized st in
      let y = generalized st in
      let z = generalized st in
      let waits ?(guarded = false) ?other args =
        let meta = Term.fresh_meta st in
        let at xs =
          Term.VFlex
            (meta, List.map (fun v -> Term.EApp { Term.operand_raw = v }) xs)
        in
        let first = at args
        and second = at (Option.value ~default:args other) in
        let join = Eval.level_maximum st in
        if guarded then Unify.postpone_guarded st 2 x (join x first)
        else Unify.equate st 2 x (join x first);
        Unify.equate st 2 second (join x second);
        assert_eq ~expected:false (Term.meta_solved st meta)
      in
      waits [ y; j; i ];
      waits [ y; y; x; j; i ];
      waits [ x; y; j; i ];
      waits [ y; x; i; i ];
      waits [ y; x; variable 2 ];
      waits ~other:[ z; x; j; i ] [ y; x; j; i ];
      waits ~guarded:true [ y; x; j; i ]);
  it "should leave unrelated or non-pattern level bounds open" (fun () ->
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let waits ~guarded xs ys =
        let st = Term.create () in
        let meta = Term.fresh_meta st in
        let at xs =
          Term.VFlex
            (meta, List.map (fun x -> Term.EApp { Term.operand_raw = x }) xs)
        in
        let join = Eval.level_maximum st in
        let first = at xs and second = at ys in
        if guarded then Unify.postpone_guarded st 3 first (join i first)
        else Unify.equate st 3 first (join i first);
        Unify.equate st 3 i (join second i);
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:2 (List.length (Term.postponed st))
      in
      waits ~guarded:false [ j; i ] [ k; i ];
      waits ~guarded:false [ i; k; j ] [ j; k; i ];
      waits ~guarded:false [ i; k; i ] [ i; k; i ];
      waits ~guarded:false [ j; i; k; j ] [ j; i; k; j ];
      waits ~guarded:false [ i; k; Term.zero_level ] [ i; k; Term.zero_level ];
      waits ~guarded:false [ j; k ] [ j; k ];
      waits ~guarded:true [ i; k; j ] [ i; k; j ];
      waits ~guarded:false [ j; i; i ] [ j; i; i ];
      waits ~guarded:false [ j ] [ j ];
      waits ~guarded:true [ j; i ] [ j; i ]);
  it "should charge the duplicate scan before using permuted bounds" (fun () ->
      let st = Term.create ~max_steps:8 () in
      let i = variable 0 in
      let args =
        List.init 16 (fun slot ->
            Term.EApp { Term.operand_raw = variable slot })
      in
      let meta = Term.fresh_meta st in
      let maximum = Term.VLevel (0, [ (i, 0); (Term.VFlex (meta, args), 0) ]) in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.absorb_level_maximum st 16 i maximum));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:[] (Term.postponed st));
  it "should preserve strict level bounds without inferring equality" (fun () ->
      let st = Term.create () in
      let upper = Term.fresh_meta st and lower = Term.fresh_meta st in
      let a = Term.VFlex (upper, []) and b = Term.VFlex (lower, []) in
      let one = Eval.level_successor st Term.zero_level in
      Unify.equate st 0 a (Eval.level_maximum st a b);
      equal_int ~expected:1 (List.length (Term.postponed st));
      assert_eq ~expected:false (Term.meta_solved st upper);
      assert_eq ~expected:false (Term.meta_solved st lower);
      Unify.equate st 0 a one;
      Unify.equate st 0 b Term.zero_level;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should postpone a level that is its own maximum under arguments"
    (fun () ->
      (* [?a x = ?a x ⊔ ?b x] bounds [?b] by [?a] without solving either. *)
      let st = Term.create () in
      let upper = Term.fresh_meta st and lower = Term.fresh_meta st in
      let a = Term.VFlex (upper, [ Term.EApp { Term.operand_raw = variable 0 } ])
      and b =
        Term.VFlex (lower, [ Term.EApp { Term.operand_raw = variable 0 } ])
      in
      Unify.equate st 1 a (Eval.level_maximum st a b);
      equal_int ~expected:1 (List.length (Term.postponed st));
      assert_eq ~expected:false (Term.meta_solved st upper);
      assert_eq ~expected:false (Term.meta_solved st lower);
      (* Its own successor is still a contradiction. *)
      let impossible = Eval.level_maximum st (Eval.level_successor st a) b in
      assert_eq ~expected:Unify.Different (Unify.probe_equate st 1 a impossible));
  it
    "should meet a local bound in a three-way maximum and retain the third \
     bound" (fun () ->
      let st = Term.create () in
      let i = variable 0 in
      let applied () =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = i } ])
      in
      let a = applied () and b = applied () in
      let join = Term.VLevel (0, [ (i, 0); (a, 0); (b, 0) ]) in
      Unify.equate st 1 i join;
      equal_int ~expected:0 (Term.solved_count st);
      Unify.equate st 1 join a;
      assert_eq ~expected:i (Eval.force st a);
      equal_int ~expected:1 (Term.solved_count st);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 1 join b;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:i (Eval.force st b));
  it "should identify only atoms equal to the same three-way maximum" (fun () ->
      let check ~guarded ~different =
        let st = Term.create () in
        let applied () =
          Term.VFlex
            (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = variable 0 } ])
        in
        let a = applied () and b = applied () and c = applied () in
        let join third = Term.VLevel (0, [ (a, 0); (b, 0); (third, 0) ]) in
        if guarded then Unify.postpone_guarded st 1 a (join c)
        else Unify.equate st 1 a (join c);
        equal_int ~expected:0 (Term.solved_count st);
        Unify.equate st 1 (join (if different then applied () else c)) b;
        equal_int
          ~expected:(if guarded || different then 0 else 1)
          (Term.solved_count st);
        if not (guarded || different) then (
          Unify.equate st 1 c Term.zero_level;
          Unify.equate st 1 a (variable 0);
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:[] (Term.postponed st);
          assert_eq ~expected:(variable 0) (Eval.force st b))
      in
      check ~guarded:false ~different:false;
      check ~guarded:true ~different:false;
      check ~guarded:false ~different:true);
  it "should share applied levels after both bounds and respect rollback"
    (fun () ->
      let st = Term.create () in
      let a = Term.fresh_meta st and b = Term.fresh_meta st in
      let at meta i j =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = j };
              Term.EApp { Term.operand_raw = i };
            ] )
      in
      let i = variable 0 and j = variable 1 in
      let l = at a i j and r = at b i j in
      let join = Eval.level_maximum st in
      Unify.equate st 2 (join l r) l;
      equal_int ~expected:1 (List.length (Term.postponed st));
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 3 r (join r l));
      equal_int ~expected:0 (Term.solved_count st);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 3 r (join r l);
      Unify.equate st 2 (join l r) j;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:i (Eval.force st (at a j i));
      assert_eq ~expected:i (Eval.force st (at b j i)))
