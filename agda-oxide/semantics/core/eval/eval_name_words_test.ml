module NameWords = Eval.NameWords

let assert_eq = Test.assert_eq

let cells, set, add, install, function_, booleans, datatype, complete =
  Eval_fixture_test.
    (cells, set, add, install, function_, booleans, datatype, complete)

let register it =
  it "should separate two constructors only by the first word of their names"
    (fun () ->
      let st = Term.create () in
      let _, true_, false_ = booleans st in
      let words = add st "words" set (Term.Primitive Term.Name_to_words) in
      let compare field left right =
        let word id =
          let name = Term.VLit (Term.Name (Term.Defined_name id)) in
          let argument = List.map (fun x -> Term.EApp x) (cells [ name ]) in
          Term.VDef (words, Term.EProj (field, words) :: argument)
        in
        match cells [ word left; word right ] with
        | [ x; y ] -> (
            match NameWords.name_word_equality Eval.engine st x y with
            | This equal -> Some equal
            | Null -> None)
        | _ -> assert false
      in
      assert_eq ~expected:(Some true) (compare 0 true_ true_);
      assert_eq ~expected:(Some true) (compare 1 true_ true_);
      assert_eq ~expected:(Some false) (compare 0 true_ false_);
      assert_eq ~expected:None (compare 1 true_ false_);
      assert_eq ~expected:None (compare 0 true_ words));
  it "should recognize a map that returns reflexivity for reflexivity"
    (fun () ->
      let st = Term.create () in
      let data = add st "Id" set (datatype ()) in
      let refl =
        add st "refl" (Term.Def data)
          (Term.Constructor
             {
               datatype = data;
               ordinal = 0;
               parameters = 0;
               fields = 0;
               index_fields = None;
             })
      in
      complete st data [| refl |] [||];
      let cong = add st "cong" set (function_ ()) in
      let define slot body =
        let branches = [: Some (0, Term.Body body) :] in
        install st cong
          (Term.Bind
             (Term.Bind
                (Term.Split { slot; data; branches; index_refinements = None })))
      in
      let preserves term = NameWords.preserves_refl st refl term in
      let applied = Term.App (Term.Def cong, Term.Var 0) in
      define 1 (Term.Con refl);
      assert_eq ~expected:true (preserves applied);
      assert_eq ~expected:false (preserves (Term.Def cong));
      define 1 (Term.Var 0);
      assert_eq ~expected:false (preserves applied);
      define 1 (Term.Con refl);
      (Term.global st cong).sealed <- true;
      assert_eq ~expected:false (preserves applied))
