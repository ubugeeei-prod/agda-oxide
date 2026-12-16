let assert_eq = Test.assert_eq
let cells, spine, set_value = Rename_fixture_test.(cells, spine, set_value)

let register it =
  it "should invert only exact eta projections on independent receivers"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let receiver = Term.VRigid (0, []) and other = Term.VRigid (1, []) in
      let projected = Term.VRigid (0, [ Term.EProj (0, 13) ]) in
      let explicit = Term.explicit "i" in
      let expand ?(binder = explicit) ?(env = cells [ other; receiver ]) n i =
        let body = Term.App (Term.Proj (Term.Var n, 0, 13), Term.Var i) in
        Term.VLam (binder, { Term.env; body })
      in
      let eta = expand 2 0 in
      let solve arguments result =
        match Rename.rename_pattern st meta 2 (spine arguments) result with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
      in
      assert_eq
        ~expected:(Some (2, Term.Var 0))
        (solve [ other; eta ] projected);
      let reject args = assert_eq ~expected:None (solve args other) in
      reject [ other; expand 0 0 ];
      reject [ other; expand 2 1 ];
      reject [ other; expand ~binder:{ explicit with erased = true } 2 0 ];
      reject [ other; expand ~binder:{ explicit with irrelevant = true } 2 0 ];
      reject [ other; expand ~env:(cells [ projected ]) 1 0 ];
      reject [ other; projected; eta ];
      reject [ other; receiver; eta ];
      reject [ other; eta; receiver ];
      Rename_fixture_test.escapes (fun () ->
          match solve [ other; eta ] receiver with
          | Some (_, body) -> body
          | None -> Test.fail "the eta projection was not inverted"));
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
