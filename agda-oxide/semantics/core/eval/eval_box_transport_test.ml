module BoxTransport = Eval.BoxTransport

let assert_eq = Test.assert_eq
let set, add, transport_fixture = Eval_fixture_test.(set, add, transport_fixture)

let register it =
  it "should admit an extent that covers both ends of one coordinate" (fun () ->
      let st = Term.create () in
      let names, _ = transport_fixture st in
      let i = Term.VRigid (0, []) and j = Term.VRigid (1, []) in
      let negate v = Eval.apply_global st names.Term.negation [ v ] in
      let join a b = Eval.apply_global st names.endpoints.max [ a; b ] in
      let check expected extent =
        assert_eq ~expected
          (BoxTransport.single_coordinate Eval.engine st extent)
      in
      check true i;
      check true (negate i);
      check true (join (negate i) i);
      check false (join i j);
      check false (join (negate i) j);
      check false (Term.VDef (names.endpoints.one, [])));
  it "should count every argument before the path a constructor returns"
    (fun () ->
      let st = Term.create () in
      let path = add st "PathP" set Term.Axiom in
      st.faces <- { st.faces with path };
      let pi body = Term.Pi (Term.explicit "x", set, body) in
      let line =
        List.fold_left
          (fun fn argument -> Term.App (fn, argument))
          (Term.Def path) [ set; set; set; set ]
      in
      let check expected n type_ =
        assert_eq ~expected (BoxTransport.returns_path st n type_)
      in
      check true 2 (pi (pi line));
      check false 1 (pi (pi line));
      check false 3 (pi (pi line));
      check false 1 (pi set))
