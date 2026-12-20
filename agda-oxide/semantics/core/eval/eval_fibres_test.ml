let assert_eq = Test.assert_eq

let register it =
  it "should recognize adjacent transports on either face of one coordinate"
    (fun () ->
      let st = Term.create () in
      let names, tr = Eval_fixture_test.transport_fixture st in
      let i = Term.VRigid (0, []) and j = Term.VRigid (1, []) in
      let neg x = Eval.apply_global st names.negation [ x ] in
      let point = Term.VLit (Term.Nat 0) in
      let inner r x =
        Term.VDef (tr, Term.spine_of [ Term.zero_level; j; r; x ])
      in
      let head r x = Eval.Fibres.adjacent st tr r x false in
      assert_eq ~expected:true (head i (inner (neg i) point));
      assert_eq ~expected:true (head (neg i) (inner i point));
      assert_eq ~expected:false (head i (inner j point));
      let zero = Term.VDef (names.endpoints.zero, []) in
      let glue r x =
        Eval.Fibres.adjacent ~empty_inner:true st tr i (inner r x) false
      in
      let retained x = Term.VCall (tr, [], x) in
      let source x = retained (inner (retained i) (retained x)) in
      let exposed x =
        Eval.Fibres.adjacent ~engine:Eval.engine st tr i (source x) false
      in
      assert_eq ~expected:true (exposed point);
      assert_eq ~expected:false (exposed j);
      assert_eq ~expected:false (head i (source point));
      assert_eq ~expected:false (head i (inner zero point));
      assert_eq ~expected:true (glue zero point);
      assert_eq ~expected:false (glue zero j);
      assert_eq ~expected:false (glue j point);
      assert_eq ~expected:false (head i (inner i j));
      assert_eq ~expected:false (head i point);
      assert_eq ~expected:true (Eval.Fibres.adjacent st tr i point true);
      assert_eq ~expected:false (Eval.Fibres.adjacent st tr i j true))
