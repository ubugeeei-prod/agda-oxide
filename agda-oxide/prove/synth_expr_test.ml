let describe, equal_string, equal_int = Test.(describe, equal_string, equal_int)
let require, raises = Test.(require, raises)

let () =
  describe "synth_expr" @@ fun it ->
  let name text = Synth_expr.Name text in
  it "should parenthesize arguments that are not atoms" (fun () ->
      let expr =
        Synth_expr.Apply
          ( name "suc",
            [ Synth_expr.Apply (name "suc", [ name "zero" ]); name "n" ] )
      in
      equal_string ~expected:"suc (suc zero) n" (Synth_expr.render expr);
      equal_int ~expected:4 (Synth_expr.size expr));
  it "should share one lambda between consecutive binders" (fun () ->
      let expr =
        Synth_expr.Lambda
          ( Synth_expr.Explicit,
            "x",
            Synth_expr.Lambda
              ( Synth_expr.Implicit,
                "y",
                Synth_expr.Lambda (Synth_expr.Instance, "z", name "x") ) )
      in
      equal_string ~expected:"λ x {y} ⦃ z ⦄ → x" (Synth_expr.render expr));
  it "should render absurd lambdas, records, and literals" (fun () ->
      equal_string ~expected:"λ ()"
        (Synth_expr.render (Synth_expr.Absurd_lambda Synth_expr.Explicit));
      equal_string ~expected:"λ {}"
        (Synth_expr.render (Synth_expr.Absurd_lambda Synth_expr.Implicit));
      let record =
        Synth_expr.Record
          [
            ("fst", Synth_expr.Apply (name "snd", [ name "p" ]));
            ("snd", Synth_expr.Natural 2);
          ]
      in
      equal_string ~expected:"record { fst = snd p ; snd = 2 }"
        (Synth_expr.render record);
      require (Synth_expr.atomic record) "a record is delimited");
  it "should parenthesize a lambda argument" (fun () ->
      let lambda = Synth_expr.Lambda (Synth_expr.Explicit, "x", name "x") in
      require (not (Synth_expr.atomic lambda)) "a lambda extends rightwards";
      equal_string ~expected:"f (λ x → x)"
        (Synth_expr.render (Synth_expr.Apply (name "f", [ lambda ]))));
  it "should refuse text past its byte limit" (fun () ->
      let expr = Synth_expr.Apply (name "f", [ name "x" ]) in
      equal_string ~expected:"f x" (Synth_expr.render ~limit:3 expr);
      raises ~expected:"Too_long"
        ~matches:(function Synth_expr.Too_long -> true | _ -> false)
        (fun () -> ignore (Synth_expr.render ~limit:2 expr)))

let () =
  describe "synth_expr forms" @@ fun it ->
  let name text = Synth_expr.Name text in
  let apply head arguments = Synth_expr.Apply (name head, arguments) in
  it "should write an operator applied to all its holes in mixfix form"
    (fun () ->
      equal_string ~expected:"f x ∷ map f xs"
        (Synth_expr.render
           (apply "_∷_"
              [ apply "f" [ name "x" ]; apply "map" [ name "f"; name "xs" ] ]));
      equal_string ~expected:"¬ (a ∨ b)"
        (Synth_expr.render (apply "¬_" [ apply "_∨_" [ name "a"; name "b" ] ]));
      equal_string ~expected:"_∷_ x"
        (Synth_expr.render (apply "_∷_" [ name "x" ]));
      equal_string ~expected:"M._∷_ x xs"
        (Synth_expr.render (apply "M._∷_" [ name "x"; name "xs" ])));
  it "should write function types, named only when dependent" (fun () ->
      let arrow =
        Synth_expr.Pi (Synth_expr.Explicit, None, name "A", name "B")
      in
      equal_string ~expected:"(A → B) → B"
        (Synth_expr.render
           (Synth_expr.Pi (Synth_expr.Explicit, None, arrow, name "B")));
      equal_string ~expected:"{x : A} → P x"
        (Synth_expr.render
           (Synth_expr.Pi
              (Synth_expr.Implicit, Some "x", name "A", apply "P" [ name "x" ])));
      require (not (Synth_expr.atomic arrow)) "a function type is no atom");
  it "should contract a lambda that only applies a function" (fun () ->
      let lambda body = Synth_expr.Lambda (Synth_expr.Explicit, "y", body) in
      equal_string ~expected:"f a"
        (Synth_expr.render
           (Synth_expr.eta
              (lambda
                 (Synth_expr.Apply (apply "f" [ name "a" ], [ apply "y" [] ])))));
      equal_string ~expected:"λ y → f y y"
        (Synth_expr.render
           (Synth_expr.eta (lambda (apply "f" [ name "y"; name "y" ]))));
      equal_string ~expected:"λ {y} → f y"
        (Synth_expr.render
           (Synth_expr.eta
              (Synth_expr.Lambda
                 (Synth_expr.Implicit, "y", apply "f" [ name "y" ])))))
