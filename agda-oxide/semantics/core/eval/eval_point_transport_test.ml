module PointTransport = Eval.PointTransport

let require, assert_eq = Test.(require, assert_eq)

let set, add, datatype, complete, transport_fixture =
  Eval_fixture_test.(set, add, datatype, complete, transport_fixture)

let register it =
  it "should move only parameter fields of the constructor's own datatype"
    (fun () ->
      let st = Term.create () in
      let names, transp = transport_fixture st in
      let pair =
        add st "Pair"
          (Term.Pi (Term.explicit "A", set, set))
          (datatype ~parameters:1 ())
      in
      let element = add st "e" set (datatype ()) in
      complete st element [||] [||];
      let field name type_ body = Term.Pi (Term.explicit name, type_, body) in
      let constructor name type_ fields =
        add st name (field "A" set type_)
          (Term.Constructor
             {
               Term.datatype = pair;
               ordinal = 0;
               parameters = 1;
               fields;
               index_fields = None;
             })
      in
      let result index = Term.App (Term.Def pair, Term.Var index) in
      let both =
        constructor "both"
          (field "x" (Term.Var 0) (field "y" (Term.Var 1) (result 2)))
          2
      in
      let constant =
        constructor "constant" (field "x" (Term.Def element) (result 1)) 1
      in
      complete st pair [| both; constant |] [||];
      let type_ = Term.VRigid (0, []) in
      let base = { Term.operand_raw = Term.VRigid (1, []) } in
      let source = Term.VLam (Term.explicit "i", { env = []; body = set }) in
      let move ?(head = pair) constructor fields =
        PointTransport.transport_constructor Eval.engine st transp names 2
          (Term.VDef (names.Term.endpoints.zero, []))
          source head
          [ Term.EApp { Term.operand_raw = type_ } ]
          constructor fields
      in
      (match move both [ base; base ] with
      | `Moved (Term.VCon (id, [ y; x ])) ->
          assert_eq ~expected:both id;
          let transported (cell : Term.operand) =
            match cell.operand_raw with
            | Term.VDef (id, [ Term.EApp argument; _; _; _ ]) ->
                id = transp && argument.operand_raw == base.operand_raw
            | _ -> false
          in
          require
            (transported x && transported y)
            "both fields should be transported"
      | _ -> failwith "a pair of parameters should move");
      require
        (match move constant [ base ] with `Base -> true | _ -> false)
        "a constant field should keep the whole constructor";
      let stuck = function `Stuck _ -> true | _ -> false in
      require (stuck (move ~head:element both [ base; base ])) "wrong datatype";
      require (stuck (move both [ base ])) "missing field";
      (Term.global st both).sealed <- true;
      require (stuck (move both [ base; base ])) "sealed constructor");
  it "should resume constructor transport when the field type or base is solved"
    (fun () ->
      let st = Term.create () in
      let names, transp = transport_fixture st in
      let zero = names.Term.endpoints.zero in
      let data = add st "D" set (datatype ()) in
      let element = add st "d" (Term.Def data) Term.Axiom in
      let box =
        add st "Box"
          (Term.Pi (Term.explicit "A", set, set))
          (datatype ~parameters:1 ())
      in
      let wrap =
        add st "wrap"
          (Term.Pi
             ( Term.explicit "A",
               set,
               Term.Pi
                 ( Term.explicit "x",
                   Term.Var 0,
                   Term.App (Term.Def box, Term.Var 1) ) ))
          (Term.Constructor
             {
               Term.datatype = box;
               Term.ordinal = 0;
               Term.parameters = 1;
               Term.fields = 1;
               Term.index_fields = None;
             })
      in
      complete st box [| wrap |] [||];
      let move type_ base =
        let constant body = Term.Lam (Term.explicit "i", body) in
        Eval.eval st []
          (List.fold_left
             (fun fn x -> Term.App (fn, x))
             (Term.Def transp)
             [
               constant (Term.Def Term.level_zero);
               constant (Term.App (Term.Def box, type_));
               Term.Def zero;
               base;
             ])
      in
      let value = Term.App (Term.Con wrap, Term.Def element) in
      let resume meta result solution =
        require
          (match result with
          | Term.VBlocked (id, _, blocker) -> id = transp && blocker = meta
          | _ -> false)
          "transport must track its blocker";
        st.Term.metas.(meta).Term.solution <- Some (Eval.eval st [] solution);
        assert_eq ~expected:value (Eval.quote st 0 result)
      in
      let field = Term.fresh_meta st in
      resume field (move (Term.Meta field) value) (Term.Def data);
      let base = Term.fresh_meta st in
      resume base (move (Term.Def data) (Term.Meta base)) value)
