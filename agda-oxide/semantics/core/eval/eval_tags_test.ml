module Tags = Eval.Tags

let assert_eq = Test.assert_eq
let set, booleans = Eval_fixture_test.(set, booleans)

let observed action =
  match action () with tag -> Some tag | exception Tags.Unknown -> None

let register it =
  it "should select a clause only when its body returns a constructor"
    (fun () ->
      let st = Term.create () in
      let bool, true_, false_ = booleans st in
      let select ?(extra = 0) body constructor =
        let branches = [: Some (0, body); None :] in
        observed (fun () -> Tags.select st bool branches constructor extra bool)
      in
      let result = Term.Body (Term.Con false_) in
      assert_eq ~expected:(Some false_) (select result true_);
      assert_eq ~expected:None (select result false_);
      assert_eq ~expected:None (select (Term.Body (Term.Var 0)) true_);
      assert_eq ~expected:None (select (Term.Bind result) true_);
      assert_eq ~expected:(Some false_)
        (select ~extra:1 (Term.Bind result) true_);
      (Term.global st true_).sealed <- true;
      assert_eq ~expected:None (select result true_));
  it "should accept only a function that splits on its last argument" (fun () ->
      let st = Term.create () in
      let bool, _, _ = booleans st in
      let split slot =
        Term.Split
          {
            slot;
            data = bool;
            branches = [: None; None :];
            index_refinements = None;
          }
      in
      let arity tree =
        observed (fun () ->
            let arity, data, _ = Tags.split st 0 tree in
            assert_eq ~expected:bool data;
            arity)
      in
      assert_eq ~expected:(Some 2) (arity (Term.Bind (Term.Bind (split 1))));
      assert_eq ~expected:None (arity (Term.Bind (Term.Bind (split 0))));
      assert_eq ~expected:None (arity (Term.Body set)))
