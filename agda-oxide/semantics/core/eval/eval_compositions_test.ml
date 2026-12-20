let assert_eq = Test.assert_eq
let add, set, transport_fixture = Eval_fixture_test.(add, set, transport_fixture)

module Compositions = Eval.Compositions

let register it =
  it "should specialize the live captures of a universe side" (fun () ->
      let st = Term.create () in
      let names, _ = transport_fixture st in
      let i = Term.VRigid (1, []) and j = Term.VRigid (0, []) in
      let neg = Eval.apply_global st names.negation [ i ] in
      let side body =
        Term.VLam
          ( Term.explicit "o",
            { Term.body; env = Eval_fixture_test.cells [ neg; j ] } )
      in
      let check endpoint expected =
        let point = Term.VDef (endpoint, []) in
        let apply system =
          match Compositions.specialize Eval.engine st 1 point system with
          | None -> Test.fail "expected a specialized side"
          | Some f -> Eval.apply st f (Term.VDef (Term.erased, []))
        in
        assert_eq
          ~expected:(Term.VDef (expected, []))
          (apply (side (Term.Var 1)));
        assert_eq ~expected:j (apply (side (Term.Var 2)))
      in
      check names.endpoints.zero names.endpoints.one;
      check names.endpoints.one names.endpoints.zero);
  it "should compose only with available transport and union operations"
    (fun () ->
      let st = Term.create () in
      let names, transport = transport_fixture st in
      let hcomp =
        add st "hcomp" set
          (Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)))
      in
      let union =
        add st "union" set (Term.Primitive (Term.Partial_union names.endpoints))
      in
      let available () =
        match Compositions.composition_kit st hcomp with
        | Null -> false
        | This kit ->
            assert_eq ~expected:transport kit.transport;
            assert_eq ~expected:union kit.union;
            assert_eq ~expected:names kit.names;
            true
      in
      st.faces <- { st.faces with transport; union = -1 };
      assert_eq ~expected:false (available ());
      st.faces <- { st.faces with union };
      assert_eq ~expected:true (available ());
      List.iter
        (fun id ->
          (Term.global st id).sealed <- true;
          assert_eq ~expected:false (available ());
          (Term.global st id).sealed <- false;
          assert_eq ~expected:true (available ()))
        [ transport; union ];
      let _, other = transport_fixture st in
      st.faces <- { st.faces with transport = other };
      assert_eq ~expected:false (available ()));

  it "should read a family level only from the requested parameter" (fun () ->
      let st = Term.create () in
      let pi name domain body = Term.Pi (Term.explicit name, domain, body) in
      let family = pi "x" (Term.Var 0) set in
      let signature = Eval.eval st [] (pi "A" set (pi "B" family set)) in
      let level position args =
        match
          Compositions.family_level Eval.engine st signature position args
        with
        | Null -> None
        | This value -> Some value
      in
      let a = Term.VRigid (0, []) and b = Term.VRigid (1, []) in
      assert_eq ~expected:None (level 0 [ a; b ]);
      assert_eq ~expected:None (level 1 [ a ]);
      assert_eq ~expected:(Some Term.zero_level) (level 1 [ a; b ]))
