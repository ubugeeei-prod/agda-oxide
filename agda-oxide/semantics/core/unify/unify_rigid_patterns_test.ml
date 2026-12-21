let assert_eq = Test.assert_eq
let set, set_value = Unify_fixture_test.(set, set_value)

let register it =
  it "should pass a shared fresh image to the captured family" (fun () ->
      let check ?(reverse = false) ?(projected = false) ?(other = false)
          ?(moved = false) ?(captured = false) ?(escape = false) ?(kept = false)
          ?(preserved = false) ?(frozen = false) ?(rollback = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let _, fst, snd = Unify_fixture_test.pair st ~irrelevant:false in
        let var = Unify_fixture_test.variable in
        let prefix =
          if reverse then [ var 1; var 0; var 2 ] else [ var 0; var 1; var 2 ]
        in
        let image projection i =
          let g =
            if projected then
              Eval.project st (var 1)
                (if projection = fst then 0 else 1)
                projection
            else var 1
          in
          Eval.apply st g (var i)
        in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        if kept then Term.keep_meta st meta;
        let hole arg = Term.VFlex (meta, Term.spine_of (prefix @ [ arg ])) in
        let point = if captured then 1 else 3 in
        let x = image fst point in
        let y =
          image (if other then snd else fst) (if moved then 4 else point)
        in
        let left = hole x in
        let right = Eval.apply st (var (if escape then 4 else 0)) y in
        let compare () =
          Unify.trial ~commit:true st (fun () ->
              Unify.equate st 5 left right;
              if Option.is_some (Unify.retry st) then raise Term.Mismatch;
              if rollback then (
                assert_eq ~expected:true (Term.meta_solved st meta);
                raise Term.Mismatch))
        in
        let result =
          if preserved then Term.preserve_meta_scope st meta compare
          else compare ()
        in
        assert_eq ~expected (result = Unify.Fits);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected:[] (Term.postponed st);
        assert_eq ~expected:(1 + Bool.to_int expected) (Term.meta_count st);
        if expected then (
          assert_eq ~expected:true (Unify.convertible st 5 left right);
          assert_eq ~expected:true
            (Unify.convertible st 5
               (hole (var 4))
               (Eval.apply st (var 0) (var 4))))
      in
      check true;
      check ~projected:true ~reverse:true true;
      check ~projected:true ~other:true false;
      check ~moved:true false;
      check ~captured:true false;
      check ~escape:true false;
      check ~kept:true false;
      check ~preserved:true false;
      check ~frozen:true false;
      check ~rollback:true false);
  it "should restrict only relevant arguments of a completed sealed family"
    (fun () ->
      let check ?(sealed = true) ?(published = true) ?(own = true)
          ?(ignored = false) ?(erased = false) ?(partial = false)
          ?(frozen = false) ?(rollback = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let x, y = Unify_fixture_test.(variable 0, variable 1) in
        let binder =
          { (Term.explicit "i") with irrelevant = ignored; erased }
        in
        let type_ =
          Term.Pi (binder, set, Term.Pi (Term.explicit "j", set, set))
        in
        let id =
          Term.add_global st ~name:"Family" ~type_
            ~type_value:(Unify_fixture_test.eval st [] type_)
            (Term.Function { tree = None; constant = None; builtin = None })
        in
        (Term.global st id).sealed <- sealed;
        if published then st.scope.completed_globals <- Term.global_count st;
        let outer = Term.fresh_meta st and inner = Term.fresh_meta st in
        if frozen then Term.freeze_meta st inner;
        let args = Term.spine_of [ x ] in
        let arg = Term.VFlex (inner, Term.spine_of [ x; y ]) in
        let spine = Term.spine_of (if partial then [ arg ] else [ arg; x ]) in
        let blocker = Term.undefined (if own then id else Term.erased) in
        let left = Term.VFlex (outer, args) in
        let right = Term.VBlocked (id, spine, blocker) in
        let result =
          Unify.trial ~commit:true st (fun () ->
              if not (Unify.restrict_datatype_arguments st 2 outer args right)
              then raise Term.Mismatch;
              Unify.equate st 2 left right;
              Unify.equate st 2 arg x;
              if rollback then Unify.equate st 2 arg y)
        in
        assert_eq ~expected (result = Unify.Fits);
        assert_eq ~expected (Term.meta_solved st outer);
        assert_eq ~expected (Term.meta_solved st inner);
        if expected then (
          assert_eq ~expected:true (Unify.convertible st 2 left right);
          assert_eq ~expected:(Term.Var 1) (Eval.quote st 2 arg))
      in
      check true;
      check ~sealed:false false;
      check ~published:false false;
      check ~own:false false;
      check ~ignored:true false;
      check ~erased:true false;
      check ~partial:true false;
      check ~frozen:true false;
      check ~rollback:true false);
  it "should restrict the second field only in a checked projected family"
    (fun () ->
      let check ?(known = true) ?(projected = true) ?(eta = true)
          ?(irrelevant = false) ?(erased = false) ?(frozen = false)
          ?(rollback = false) expected =
        let st = Term.create ~max_steps:10_000 () in
        let mk, _, _ = Unify_fixture_test.pair st ~irrelevant in
        let data = (Term.constructor_info st mk).datatype in
        (Term.datatype_info st data).eta <- eta;
        let arg = { (Term.explicit "p") with erased } in
        let family =
          Term.Pi (Term.explicit "u", set, Term.Pi (arg, Term.Def data, set))
        in
        let record, _ =
          Unify_fixture_test.record_fixture st ~name:"Family" ~parameters:0 set
            (fun id -> Term.Pi (Term.explicit "T", family, Term.Def id))
            [
              ( "T",
                false,
                fun id -> Term.Pi (Term.explicit "r", Term.Def id, family) );
            ]
        in
        let field = (Term.datatype_info st record).projections.(0) in
        let projection id =
          if known && id = field then Some (record, 0) else None
        in
        let hole = Term.fresh_meta st and inner = Term.fresh_meta st in
        if frozen then Term.freeze_meta st inner;
        let slot n = Term.VRigid (n, []) in
        let prefix = [ slot 0; slot 1; slot 2 ] in
        let args = Term.spine_of prefix in
        let body arg = Term.VFlex (inner, Term.spine_of (prefix @ [ arg ])) in
        let pair =
          Term.VCon (mk, Unify_fixture_test.cells [ body (slot 3); slot 2 ])
        in
        let spine =
          Term.spine_of [ slot 1; pair ] @ [ Term.EProj (0, field) ]
        in
        let value = Term.VRigid (0, spine)
        and outer = Term.VFlex (hole, args) in
        let before = Term.meta_count st in
        let result =
          Unify.trial ~commit:true st (fun () ->
              if
                not
                  (Unify.restrict_datatype_arguments ~projection ~projected st 4
                     hole args value)
              then raise Term.Mismatch;
              Unify.equate st 4 outer value;
              assert_eq ~expected:true (Term.meta_solved st hole);
              if rollback then (
                Unify.equate st 4 (body (slot 3)) (slot 1);
                Unify.equate st 4 (body (slot 2)) (slot 2)))
        in
        assert_eq ~expected (result = Unify.Fits);
        assert_eq ~expected (Term.meta_solved st inner);
        assert_eq ~expected (Term.meta_solved st hole);
        assert_eq ~expected:(before + Bool.to_int expected) (Term.meta_count st);
        assert_eq ~expected:[] (Term.postponed st);
        if expected then (
          assert_eq ~expected:true (Unify.convertible st 4 outer value);
          assert_eq ~expected:true
            (Unify.convertible st 4 (body (slot 3)) (body (slot 2))))
        else if rollback then
          Test.require (st.retractions > 0) "Expected rollback"
      in
      check true;
      check ~projected:false false;
      check ~known:false false;
      check ~eta:false false;
      check ~irrelevant:true false;
      check ~erased:true false;
      check ~frozen:true false;
      check ~rollback:true false);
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
