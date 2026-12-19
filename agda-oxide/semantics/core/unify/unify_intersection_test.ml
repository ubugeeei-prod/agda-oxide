let assert_eq = Test.assert_eq
let pair, variable = Unify_fixture_test.(pair, variable)

let register it =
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
