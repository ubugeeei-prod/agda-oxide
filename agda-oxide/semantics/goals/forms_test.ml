let assert_eq = Test.assert_eq

let register it =
  it "should introduce a fresh argument when the context already binds x"
    (fun () ->
      let text =
        "open import Agda.Builtin.Nat\nf : Nat → Nat → Nat\nf x = ?\n"
      in
      let result = Goal_display_test.collect text in
      assert_eq ~expected:None result.failure;
      match result.goals with
      | [ goal ] ->
          assert_eq ~expected:[ "x₁" ] goal.arguments;
          assert_eq ~expected:(Ok "λ x₁ → ?") goal.intro
      | _ -> Test.fail "expected a single reached goal")
