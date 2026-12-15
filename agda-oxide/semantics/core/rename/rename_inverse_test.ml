let assert_eq = Test.assert_eq
let cells, spine, set_value = Rename_fixture_test.(cells, spine, set_value)

let register it =
  it "should invert the surviving projections of a refined nested eta pair"
    (fun () ->
      let st = Term.create () in
      let add name definition =
        let type_ = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
        Term.add_global st ~name ~type_ ~type_value:set_value definition
      in
      let first = add "fst" Term.Axiom and second = add "snd" Term.Axiom in
      let record =
        {
          Term.parameters = 0;
          indices = 0;
          constructors = [||];
          record = true;
          eta = true;
          projections = [| first; second |];
          transport_parameters = [||];
          irrelevant = [| false; false |];
          positive = [||];
          defined = true;
        }
      in
      let datatype = add "Pair" (Term.Datatype record) in
      let constructor =
        add "pair"
          (Term.Constructor
             {
               datatype;
               ordinal = 0;
               parameters = 0;
               fields = 2;
               index_fields = None;
             })
      in
      record.constructors <- [| constructor |];
      let outer_first source =
        Term.VRigid (source, [ Term.EProj (0, first) ])
      in
      let suffix = [ Term.EProj (1, second); Term.EProj (1, second) ] in
      let pack x y = Term.VCon (constructor, cells [ y; x ]) in
      let argument alias =
        pack (outer_first 0)
          (pack (outer_first alias) (Term.VRigid (0, suffix)))
      in
      let meta = Term.fresh_meta st in
      let solve arguments =
        let target = Term.VRigid (0, Term.EProj (0, first) :: suffix) in
        match Rename.rename_pattern st meta 2 (spine arguments) target with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
      in
      let projected =
        Term.Proj (Term.Proj (Term.Var 0, 1, second), 1, second)
      in
      assert_eq
        ~expected:(Some (1, Term.Proj (projected, 0, first)))
        (solve [ argument 0 ]);
      assert_eq ~expected:None (solve [ argument 1 ]);
      assert_eq ~expected:None (solve [ Term.VRigid (0, []); argument 0 ]);
      record.eta <- false;
      assert_eq ~expected:None (solve [ argument 0 ]))
