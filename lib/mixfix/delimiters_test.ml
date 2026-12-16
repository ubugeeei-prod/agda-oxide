let describe, require, equal_string = Test.(describe, require, equal_string)
let resolve, tokens = Mixfix_fixture_test.(resolve, tokens)

let () =
  describe "mixfix delimiters" @@ fun it ->
  it "should let an argument begin with the delimiter its operator awaits"
    (fun () ->
      equal_string ~expected:"[∣_∣ [_+_ a (f [∣_∣ b])]]"
        (resolve "∣ a + f ∣ b ∣ ∣");
      equal_string ~expected:"[∣_∣ (f a)]" (resolve "∣ f a ∣");
      require
        (Result.is_error (Mixfix.resolve (tokens [ "∣"; "f"; "∣"; "b"; "∣" ])))
        "a nested bar parsed without its closing part");
  it "should pair repeated delimiters from the outside in" (fun () ->
      equal_string ~expected:"[_∙∙_∙∙_ a [_∙∙_∙∙_ b c d] e]"
        (resolve "a ∙∙ b ∙∙ c ∙∙ d ∙∙ e"))
