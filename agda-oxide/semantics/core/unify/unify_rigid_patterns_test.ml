let assert_eq = Test.assert_eq
let set, set_value = Unify_fixture_test.(set, set_value)

let register it =
  it "should require a rigid clash with every active decoder pattern" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let opaque name =
        Term.add_global st ~name ~type_:set ~type_value:set_value Term.Axiom
      in
      let decode = opaque "decode" and outer = opaque "outer" in
      let left = opaque "left" and right = opaque "right" in
      let rule tag =
        let nested =
          Term.Rewrite_application (tag, [ Term.Rewrite_variable 0 ])
        in
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            head = decode;
            uninvertible = true;
            patterns = [ Term.Rewrite_application (outer, [ nested ]) ];
            arity = 1;
            variables = 1;
            rhs = set;
          }
      in
      let first = rule left and second = rule right in
      let apply id x = Term.VDef (id, Term.spine_of [ x ]) in
      let rigid value =
        Unify.RigidPatterns.rigid_application st decode
          (Term.spine_of [ apply outer value ])
      in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      Term.activate_rewrite_rules st [ first ];
      assert_eq ~expected:false (rigid hole);
      assert_eq ~expected:false (rigid (apply left hole));
      assert_eq ~expected:true (rigid (apply right hole));
      Term.activate_rewrite_rules st [ first; second ];
      assert_eq ~expected:false (rigid (apply right hole)))
