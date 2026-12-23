module IndexTags = Eval.IndexTags

let assert_eq = Test.assert_eq

let cells, set, add, datatype, complete, install, function_, booleans =
  Eval_fixture_test.
    (cells, set, add, datatype, complete, install, function_, booleans)

let register it =
  it "should select a clause through a transport of both indices" (fun () ->
      let st = Term.create () in
      let names, transport = Eval_fixture_test.transport_fixture st in
      st.faces <- { st.faces with transport; endpoints = names.endpoints };
      let bool, true_, false_ = booleans st in
      let pi name domain body = Term.Pi (Term.explicit name, domain, body) in
      let points body = pi "x" (Term.Def bool) (pi "y" (Term.Def bool) body) in
      let indexed =
        match datatype () with
        | Term.Datatype info -> Term.Datatype { info with indices = 2 }
        | _ -> assert false
      in
      let data = add st "D" (points set) indexed in
      let at x y =
        Term.App (Term.App (Term.Def data, Term.Var x), Term.Var y)
      in
      let constructor name ordinal =
        add st name
          (points (at 1 0))
          (Term.Constructor
             {
               datatype = data;
               ordinal;
               parameters = 0;
               fields = 2;
               index_fields = None;
             })
      in
      let left = constructor "left" 0 and right = constructor "right" 1 in
      complete st data [| left; right |] [||];
      let observe =
        add st "observe"
          (points (pi "d" (at 1 0) (Term.Def bool)))
          (function_ ())
      in
      let branches =
        [:
          Some (2, Term.Body (Term.Con true_));
          Some (2, Term.Body (Term.Con false_));
        :]
      in
      let split =
        Term.Split { slot = 2; data; branches; index_refinements = None }
      in
      install st observe (Term.Bind (Term.Bind (Term.Bind split)));
      let x = Term.VRigid (0, []) and y = Term.VRigid (1, []) in
      let point constructor = Term.VCon (constructor, cells [ y; x ]) in
      let line = Term.VLam (Term.explicit "i", { env = []; body = at 0 0 }) in
      let move face base =
        let spine =
          List.map
            (fun v -> Term.EApp v)
            (cells [ base; Term.VDef (face, []); line; Term.zero_level ])
        in
        Term.VDef (transport, spine)
      in
      let observed value =
        match IndexTags.observed_tag Eval.engine st observe data 2 value with
        | This result -> Some result
        | Null -> None
      in
      let zero = names.endpoints.zero and one = names.endpoints.one in
      let expected = Some (Term.VCon (true_, [])) in
      assert_eq ~expected (observed (move zero (point left)));
      assert_eq
        ~expected:(Some (Term.VCon (false_, [])))
        (observed (move zero (move zero (point right))));
      assert_eq ~expected:None (observed (point left));
      assert_eq ~expected:None (observed (move one (point left)));
      assert_eq ~expected:None (observed (move zero x)))
