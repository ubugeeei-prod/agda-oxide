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
