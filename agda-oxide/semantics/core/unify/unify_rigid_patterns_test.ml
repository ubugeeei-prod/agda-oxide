let assert_eq = Test.assert_eq
let set, set_value = Unify_fixture_test.(set, set_value)

let register it =
  it "should narrow a field only under a rigid relevant pair match" (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(erased = false)
          ?(frozen = false) ?(blocked = false) ?(escape = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let data, zero, _ = Unify_fixture_test.naturals st in
        let nat = Term.Def data in
        let field = { (Term.explicit "b") with erased; irrelevant } in
        let receiver id = Term.Pi (Term.explicit "p", Term.Def id, nat) in
        let pair, mk =
          Unify_fixture_test.record_fixture st ~name:"Pair" ~parameters:0 set
            (fun id ->
              Term.Pi (Term.explicit "a", nat, Term.Pi (field, nat, Term.Def id)))
            [ ("first", false, receiver); ("second", irrelevant, receiver) ]
        in
        (Term.datatype_info st pair).eta <- eta;
        let split slot data branches =
          Term.Split { slot; data; branches; index_refinements = None }
        in
        let base = Term.Body (Term.Con zero) in
        let body =
          if irrelevant || erased then base else Term.Body (Term.Var 0)
        in
        let branch = split 1 data [: Some (0, body); Some (1, base) :] in
        let read =
          Unify_fixture_test.function_of st "read" (receiver pair)
            (Term.Bind (split 0 pair [: Some (2, branch) :]))
        in
        let hole = Term.fresh_meta st and field = Term.fresh_meta st in
        if frozen then Term.freeze_meta st field;
        let x = Term.VRigid (0, []) and y = Term.VRigid (1, []) in
        let first =
          if blocked then Term.VFlex (Term.fresh_meta st, [])
          else if escape then y
          else x
        in
        let nested = Term.VFlex (field, Term.spine_of [ x; y ]) in
        let arg = Term.VCon (mk, Unify_fixture_test.cells [ nested; first ]) in
        let value = Eval.apply_global st read [ arg ] in
        let changed =
          Unify.Metavariables.restrict_datatype_arguments st 2 hole
            (Term.spine_of [ x ]) (Eval.force st value)
        in
        assert_eq ~expected changed;
        assert_eq ~expected (Term.meta_solved st field);
        if changed then (
          let outer = Term.VFlex (hole, Term.spine_of [ x ]) in
          Unify.equate st 2 outer value;
          assert_eq ~expected:true (Term.meta_solved st hole);
          assert_eq ~expected:true (Unify.convertible st 2 outer value))
      in
      check true;
      check ~eta:false false;
      check ~irrelevant:true false;
      check ~erased:true false;
      check ~frozen:true false;
      check ~blocked:true false;
      check ~escape:true false);
  it "should require two relevant eta records before rebuilding three fields"
    (fun () ->
      let check ?(outer = true) ?(inner = true) ?(irrelevant = false)
          ?(frozen = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let record eta irrelevant =
          let mk, first, second = Unify_fixture_test.pair st ~irrelevant in
          let id = (Term.constructor_info st mk).datatype in
          (Term.datatype_info st id).eta <- eta;
          (id, first, second)
        in
        let a, p, q = record outer false in
        let b, r, s = record inner irrelevant in
        let _, wrap =
          Unify_fixture_test.record_fixture st ~name:"Wrap" ~parameters:0 set
            (fun id -> Term.Pi (Term.explicit "x", Term.Def a, Term.Def id))
            [
              ( "unwrap",
                false,
                fun id -> Term.Pi (Term.explicit "w", Term.Def id, Term.Def a)
              );
            ]
        in
        let projection id =
          List.assoc_opt id
            [ (p, (a, 0)); (q, (a, 1)); (r, (b, 0)); (s, (b, 1)) ]
        in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let field path = Term.VRigid (0, path) in
        let second = Term.EProj (1, q) in
        let args =
          Term.spine_of
            [
              field [ Term.EProj (0, p) ];
              field [ Term.EProj (0, r); second ];
              field [ Term.EProj (1, s); second ];
            ]
        in
        let left = Term.VFlex (meta, args) in
        let right = Term.VCon (wrap, [ { Term.operand_raw = field [] } ]) in
        Unify.postpone st Unify.Solve 1 left right;
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected (Unify.convertible st 1 left right)
      in
      check true;
      check ~outer:false false;
      check ~inner:false false;
      check ~irrelevant:true false;
      check ~frozen:true false);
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
