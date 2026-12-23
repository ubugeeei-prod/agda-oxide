module ProductCompositions = Eval.ProductCompositions

let require, assert_eq, fail = Test.(require, assert_eq, fail)

let cells, set, add, datatype, complete, transport_fixture =
  Eval_fixture_test.(cells, set, add, datatype, complete, transport_fixture)

let register it =
  it "should compose each field of a pair over complementary faces" (fun () ->
      let st = Term.create () in
      let names, _ = transport_fixture st in
      let hcomp =
        add st "hcomp" set
          (Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)))
      in
      let union =
        add st "union" set (Term.Primitive (Term.Partial_union names.endpoints))
      in
      st.faces <- { st.faces with endpoints = names.endpoints; hcomp; union };
      let element = add st "E" set (datatype ()) in
      complete st element [||] [||];
      let pi name domain body = Term.Pi (Term.explicit name, domain, body) in
      let product =
        add st "Product"
          (pi "A" set (pi "B" set set))
          (datatype ~parameters:2 ())
      in
      let applied =
        Term.App (Term.App (Term.Def product, Term.Var 3), Term.Var 2)
      in
      let pair =
        add st "pair"
          (pi "A" set
             (pi "B" set (pi "x" (Term.Var 1) (pi "y" (Term.Var 1) applied))))
          (Term.Constructor
             {
               datatype = product;
               ordinal = 0;
               parameters = 2;
               fields = 2;
               index_fields = None;
             })
      in
      complete st product [| pair |] [||];
      let point level = Term.VRigid (level, []) in
      let pair_of first second =
        Term.VCon (pair, cells [ point second; point first ])
      in
      let i = point 0 in
      let neg = Eval.apply_global st names.negation [ i ] in
      let face left right =
        Eval.apply_global st names.endpoints.max [ left; right ]
      in
      let element = Term.VDef (element, []) in
      let params =
        List.map (fun x -> Term.EApp x) (cells [ element; element ])
      in
      let side slot = Term.Lam (Term.explicit "o", Term.Var slot) in
      let sides =
        let body =
          List.fold_left
            (fun f x -> Term.App (f, x))
            (Term.Def union)
            [
              Term.Def Term.level_zero;
              Term.Var 1;
              Term.Var 2;
              side 5;
              side 5;
              side 6;
            ]
        in
        let env =
          cells
            [ i; neg; Term.VDef (product, params); pair_of 1 2; pair_of 3 4 ]
        in
        Term.VLam (Term.explicit "j", { Term.env; body })
      in
      let compose face sides =
        ProductCompositions.product Eval.engine st product params face sides
          (pair_of 5 6)
      in
      (match compose (face i neg) sides with
      | Some (Term.VCon (id, [ second; first ])) ->
          assert_eq ~expected:pair id;
          let base (cell : Term.operand) =
            match cell.operand_raw with
            | Term.VDef (id, Term.EApp base :: _) ->
                assert_eq ~expected:hcomp id;
                base.operand_raw
            | _ -> fail "expected a composition in the field"
          in
          assert_eq ~expected:(point 5) (base first);
          assert_eq ~expected:(point 6) (base second)
      | _ -> fail "expected a pair of compositions");
      require
        (compose (face i i) sides = None)
        "the two faces should be complementary";
      (Term.global st pair).sealed <- true;
      require
        (compose (face i neg) sides = None)
        "a sealed constructor should stay stuck")
