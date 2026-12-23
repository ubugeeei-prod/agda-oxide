module SplitCompositions = Eval.SplitCompositions

let assert_eq, fail = Test.(assert_eq, fail)

let ( set,
      add,
      datatype,
      function_,
      complete,
      install,
      naturals,
      transport_fixture ) =
  Eval_fixture_test.
    ( set,
      add,
      datatype,
      function_,
      complete,
      install,
      naturals,
      transport_fixture )

let register it =
  let circle st =
    let data = add st "Circle" set (datatype ()) in
    let constructor name ordinal =
      add st name (Term.Def data)
        (Term.Constructor
           {
             datatype = data;
             ordinal;
             parameters = 0;
             fields = 0;
             index_fields = None;
           })
    in
    let constructors = [| constructor "base" 0; constructor "loop" 1 |] in
    complete st data constructors [||];
    (data, constructors)
  in
  it "should find a branch that binds a path coordinate" (fun () ->
      let st = Term.create () in
      let _, constructors = circle st in
      let body = Term.Body set in
      let has branches =
        SplitCompositions.has_path_branch st constructors branches 0
      in
      assert_eq ~expected:false (has [: Some (0, body); None :]);
      assert_eq ~expected:false (has [: Some (0, body); Some (0, body) :]);
      assert_eq ~expected:true (has [: Some (0, body); Some (1, body) :]));
  it "should map a split function over the sides and base" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, _ = transport_fixture st in
        let hcomp =
          add st "hcomp" set
            (Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)))
        in
        let nat, zero, _, _ = naturals st in
        let data, _ = circle st in
        let compose ~coordinates =
          let fn =
            add st "count"
              (Term.Pi (Term.explicit "x", Term.Def data, Term.Def nat))
              (function_ ())
          in
          let zero = Term.Body (Term.Con zero) in
          let branches = [: Some (0, zero); Some (coordinates, zero) :] in
          let split =
            Term.Split { slot = 0; data; branches; index_refinements = None }
          in
          install st fn (Term.Bind split);
          let rigid level = Term.VRigid (level, []) in
          let face = rigid 0 and sides = rigid 1 and base = rigid 2 in
          let result =
            SplitCompositions.split_composition Eval.engine st fn data hcomp
              face sides base [] 0 [] None
          in
          (fn, result)
        in
        (match compose ~coordinates:0 with
        | _, Null -> ()
        | _, This _ -> fail "an ordinary datatype was composed");
        match compose ~coordinates:1 with
        | ( fn,
            This
              (Term.VDef
                ( head,
                  [
                    Term.EApp base;
                    Term.EApp _;
                    Term.EApp face;
                    Term.EApp carrier;
                    Term.EApp _;
                  ] )) ) ->
            assert_eq ~expected:hcomp head;
            assert_eq
              ~expected:(Eval.apply_global st fn [ Term.VRigid (2, []) ])
              base.operand_raw;
            assert_eq ~expected:(Term.VRigid (0, [])) face.operand_raw;
            assert_eq ~expected:(Term.VDef (nat, [])) carrier.operand_raw;
            assert_eq ~expected:0 (Term.depth st)
        | _ -> fail "the composition was not mapped"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
