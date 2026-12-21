let assert_eq = Test.assert_eq
let pair, variable = Unify_fixture_test.(pair, variable)

let register it =
  it "should drop a fresh interval when fixing it leaves every result unchanged"
    (fun () ->
      let check ?(reverse = false) ?(at_one = false) ?(registered = true)
          ?(frozen = false) ?(kept = false) ?(distinct = true)
          ?(endpoints_only = false) ?(prefix = 0) expected =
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
        let apply local point =
          Term.VFlex (meta, Term.spine_of [ variable local; point ])
        in
        let newest = variable 2 in
        let first = if distinct then 0 else 2 in
        let point = if endpoints_only then endpoint (not at_one) else newest in
        let left = apply first point
        and right = apply prefix (endpoint at_one) in
        let lhs, rhs = if reverse then (right, left) else (left, right) in
        if kept then Term.keep_meta st meta;
        Unify.equate st 3 lhs rhs;
        if frozen then Term.freeze_meta st meta;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 lhs rhs);
          Unify.equate st 3 left (variable 0);
          assert_eq ~expected:true
            (Unify.convertible st 3
               (apply 1 (endpoint (not at_one)))
               (variable 1)))
      in
      check true;
      check ~reverse:true ~at_one:true true;
      check ~registered:false false;
      check ~endpoints_only:true false;
      check ~prefix:1 false;
      check ~distinct:false ~prefix:2 false;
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
