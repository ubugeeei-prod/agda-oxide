let assert_eq = Test.assert_eq
let pair, variable = Unify_fixture_test.(pair, variable)

let register it =
  it "should drop only the independent input of a diagonal equation" (fun () ->
      let check ?(reverse = false) ?(kept = false) ?(frozen = false)
          ?(level = 4) ?(prefix = 0) ?(first = 2) ?(project = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let meta = Term.fresh_meta st in
        let apply a b c =
          Term.VFlex (meta, Term.spine_of [ variable a; b; variable c ])
        in
        let repeat =
          if project then Term.VRigid (3, [ Term.EProj (0, 17) ])
          else variable 3
        in
        let linear = apply 0 (variable first) 3
        and diagonal = apply prefix repeat 3 in
        let left, right =
          if reverse then (diagonal, linear) else (linear, diagonal)
        in
        if kept then Term.keep_meta st meta;
        Unify.equate st level left right;
        if frozen then Term.freeze_meta st meta;
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st level left right);
          assert_eq ~expected:false (Term.meta_solved st (meta + 1));
          let result a b = Term.VRigid (a, Term.spine_of [ variable b ]) in
          Unify.equate st level diagonal (result 0 3);
          assert_eq ~expected:true
            (Unify.convertible st level (apply 1 (variable 3) 2) (result 1 2)))
      in
      check true;
      check ~reverse:true true;
      check ~prefix:1 false;
      check ~first:0 false;
      check ~project:true false;
      check ~level:5 false;
      check ~kept:true false;
      check ~frozen:true false);
  it "should drop a fresh interval when fixing it leaves every result unchanged"
    (fun () ->
      let check ?(reverse = false) ?(at_one = false) ?(registered = true)
          ?(frozen = false) ?(kept = false) ?(level = 3)
          ?(endpoints_only = false) ?(first = [ 0 ]) ?(prefix = [ 0 ]) expected
          =
        let st = Term.create ~max_steps:4096 () in
        let add name primitive =
          Term.add_global st ~name ~type_:Unify_fixture_test.set
            ~type_value:Unify_fixture_test.set_value (Term.Primitive primitive)
        in
        let zero = add "i0" Term.Interval_zero in
        let one = add "i1" Term.Interval_one in
        if registered then
          st.faces <-
            { st.faces with endpoints = { Term.zero; one; min = -1; max = -1 } };
        let endpoint which = Term.VDef ((if which then one else zero), []) in
        let meta = Term.fresh_meta st in
        let apply slots point =
          Term.VFlex (meta, Term.spine_of (List.map variable slots @ [ point ]))
        in
        let point =
          if endpoints_only then endpoint (not at_one) else variable 2
        in
        let left = apply first point
        and right = apply prefix (endpoint at_one) in
        let lhs, rhs = if reverse then (right, left) else (left, right) in
        if kept then Term.keep_meta st meta;
        Unify.equate st level lhs rhs;
        if frozen then Term.freeze_meta st meta;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st level lhs rhs);
          (* Restriction alone gives no value to the surviving family. *)
          assert_eq ~expected:2 (Term.meta_count st);
          assert_eq ~expected:false (Term.meta_solved st (meta + 1));
          Unify.equate st level left (variable 0);
          assert_eq ~expected:true
            (Unify.convertible st level
               (apply [ 1 ] (endpoint (not at_one)))
               (variable 1)))
      in
      check true;
      check ~reverse:true ~at_one:true true;
      check ~registered:false false;
      check ~endpoints_only:true false;
      check ~prefix:[ 1 ] false;
      check ~first:[ 2 ] ~prefix:[ 2 ] false;
      check ~level:4 true;
      check ~level:5 ~reverse:true ~at_one:true true;
      check ~level:5 ~first:[ 3 ] ~prefix:[ 3 ] false;
      check ~level:5 ~first:[ 0; 1 ] ~prefix:[ 1; 0 ] false;
      check ~level:5 ~first:[ 0; 0 ] ~prefix:[ 0; 0 ] false;
      check ~level:5 ~endpoints_only:true false;
      check ~frozen:true false;
      check ~kept:true false);
  it "should drop only an independent last record input of a shared hole"
    (fun () ->
      let check ?(reverse = false) ?(dependent = false) ?(eta = true)
          ?(prefix = 0) ?(kept = false) ?(frozen = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, _ = pair st ~irrelevant:false in
        let data = (Term.constructor_info st constructor).datatype in
        (Term.datatype_info st data).eta <- eta;
        let meta = Term.fresh_meta st in
        if kept then Term.keep_meta st meta;
        let apply a b = Term.VFlex (meta, Term.spine_of [ variable a; b ]) in
        let field =
          if dependent then Term.VRigid (2, [ Term.EProj (0, first) ])
          else variable 0
        in
        let record =
          Eval.apply st
            (Eval.apply st (Term.VCon (constructor, [])) field)
            (variable 1)
        in
        let lhs = apply 0 (variable 2) and rhs = apply prefix record in
        let left, right = if reverse then (rhs, lhs) else (lhs, rhs) in
        Unify.equate st 3 left right;
        if frozen then Term.freeze_meta st meta;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left right);
          Unify.equate st 3 left (variable 0);
          assert_eq ~expected:true
            (Unify.convertible st 3 (apply 1 record) (variable 1)))
      in
      check true;
      check ~reverse:true true;
      check ~dependent:true false;
      check ~prefix:1 false;
      check ~eta:false false;
      check ~kept:true false;
      check ~frozen:true false)
