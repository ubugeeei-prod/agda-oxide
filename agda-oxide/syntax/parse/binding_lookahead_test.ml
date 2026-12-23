let equal_int, assert_eq, fail = Test.(equal_int, assert_eq, fail)
let cursor, expression = Grammar_support_test.(cursor, expression)

let register it =
  it "should tell a typed group from a parenthesized domain" (fun () ->
      let is_telescope text =
        match (expression (text ^ " → B")).form with
        | Concrete.Pi _ -> true
        | Concrete.Arrow _ -> false
        | _ -> fail "neither a telescope nor an arrow"
      in
      let expect expected text =
        assert_eq ~show:string_of_bool ~expected (is_telescope text)
      in
      List.iter (expect true)
        [
          "(x : A)";
          "(x {y z} {{w}} ⦃ v ⦄ : A)";
          "(p@(a , (b , c)) (d , e) : A)";
          "{x : A}";
          "{x = y : A}";
          "{{x : A}}";
          "⦃ x : A ⦄";
          ".(x : A)";
          "(@0 @(tactic t x) y : A)";
        ];
      List.iter (expect false)
        [ "(x)"; "(f {y})"; "(f {y = z})"; "(f (A → A))"; ". (A)" ]);
  it "should leave the cursor where it was" (fun () ->
      List.iter
        (fun (text, expected) ->
          let cursor = cursor text in
          assert_eq ~show:string_of_bool ~expected
            (Grammar.at_typed_binding cursor);
          equal_int ~expected:0 cursor.position)
        [
          ("(x : A)", true);
          ("(x y)", false);
          ("(x (y : A", false);
          ("{ {x} : A}", false);
          ("x : A", false);
          ("", false);
        ])
