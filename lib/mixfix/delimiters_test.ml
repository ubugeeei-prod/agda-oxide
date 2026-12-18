let describe, require, equal_string = Test.(describe, require, equal_string)
let resolve, tokens = Mixfix_fixture_test.(resolve, tokens)

let () =
  describe "mixfix delimiters" @@ fun it ->
  it "should preserve an outer closing bar after a nested product" (fun () ->
      let input = "∣ f ∣ a ∣ * ∣ b ∣ ∣" in
      let expected = "[∣_∣ [_*_ (f [∣_∣ a]) [∣_∣ b]]]" in
      equal_string ~expected (resolve input);
      let prefix = Option.get (Mixfix.notation "∣_" Mixfix.default_fixity) in
      let add = function
        | Mixfix.Part (atom, "∣", ops) -> Mixfix.Part (atom, "∣", prefix :: ops)
        | token -> token
      in
      let parts = Array.map add (tokens (String.split_on_char ' ' input)) in
      match Mixfix.resolve parts with
      | Ok tree -> equal_string ~expected (Mixfix_fixture_test.show tree)
      | Error _ -> Test.fail "a prefix took the closing bar");
  it "should retry a prefix when a closed application strands a delimiter"
    (fun () ->
      equal_string ~expected:"[⟦_⟧_≈⟦_⟧_∈_ a b c d e]"
        (resolve "⟦ a ⟧ b ≈⟦ c ⟧ d ∈ e");
      equal_string ~expected:"[⟦_⟧_≈⟦_⟧_∈_ a [_+_ b c] d e f]"
        (resolve "⟦ a ⟧ b + c ≈⟦ d ⟧ e ∈ f");
      equal_string ~expected:"[_+_ ([⟦_⟧ a] b) c]" (resolve "⟦ a ⟧ b + c");
      equal_string ~expected:"([⟦_⟧ a] b)" (resolve "⟦ a ⟧ b");
      equal_string ~expected:"[∣_∣ ([⟦_⟧ a] b)]" (resolve "∣ ⟦ a ⟧ b ∣");
      require
        (Result.is_error
           (Mixfix.resolve (tokens [ "⟦"; "a"; "⟧"; "b"; "≈⟦"; "c" ])))
        "a prefix parsed without its remaining delimiters");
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
