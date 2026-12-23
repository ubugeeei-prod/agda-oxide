module BinaryCalls = Eval.BinaryCalls

let assert_eq = Test.assert_eq

let set, add, datatype, complete, install, function_, booleans =
  Eval_fixture_test.(set, add, datatype, complete, install, function_, booleans)

let register it =
  it "should observe the constructor of a binary call without its field"
    (fun () ->
      let st = Term.create () in
      let bool, true_, false_ = booleans st in
      let pi name domain body = Term.Pi (Term.explicit name, domain, body) in
      let decision = add st "Dec" set (datatype ()) in
      let constructor name ordinal =
        add st name
          (pi "proof" (Term.Def bool) (Term.Def decision))
          (Term.Constructor
             {
               datatype = decision;
               ordinal;
               parameters = 0;
               fields = 1;
               index_fields = None;
             })
      in
      let yes = constructor "yes" 0 and no = constructor "no" 1 in
      complete st decision [| yes; no |] [||];
      let split slot data fields first second =
        let branches =
          [: Some (fields, Term.Body first); Some (fields, Term.Body second) :]
        in
        Term.Split { slot; data; branches; index_refinements = None }
      in
      let arguments result =
        pi "x" (Term.Def bool) (pi "y" (Term.Def bool) result)
      in
      let decide =
        add st "decide" (arguments (Term.Def decision)) (function_ ())
      in
      let wrap constructor = Term.App (Term.Con constructor, Term.Var 0) in
      install st decide
        (Term.Bind (Term.Bind (split 0 bool 0 (wrap yes) (wrap no))));
      let observer =
        add st "observer"
          (arguments (pi "decision" (Term.Def decision) (Term.Def bool)))
          (function_ ())
      in
      let observe first =
        install st observer
          (Term.Bind
             (Term.Bind (Term.Bind (split 2 decision 1 first (Term.Con false_)))));
        fun x ->
          match
            BinaryCalls.observe_binary_call Eval.engine st observer decide x
              (Term.VRigid (0, []))
          with
          | This value -> Some value
          | Null -> None
      in
      let point id = Term.VCon (id, []) in
      let observed = observe (Term.Con true_) in
      assert_eq ~expected:(Some (point true_)) (observed (point true_));
      assert_eq ~expected:(Some (point false_)) (observed (point false_));
      assert_eq ~expected:None (observed (Term.VRigid (1, [])));
      let reads_field = observe (Term.Var 0) in
      assert_eq ~expected:None (reads_field (point true_)))
