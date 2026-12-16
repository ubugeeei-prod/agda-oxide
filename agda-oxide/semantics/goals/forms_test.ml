let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "goal forms" @@ fun it ->
  it "should introduce a fresh argument when the context already binds x"
    (fun () ->
      let text =
        "open import Agda.Builtin.Nat\nf : Nat → Nat → Nat\nf x = ?\n"
      in
      let syntax =
        match Result.bind (Check.scan (Source.of_string text)) Check.parse with
        | Ok syntax -> syntax
        | Error (diagnostic : Check.diagnostic) -> Test.fail diagnostic.message
      in
      let result =
        Goals.collect syntax ~check:(fun interact _ ->
            Check.from_syntax ~interact syntax)
      in
      assert_eq ~expected:None result.failure;
      match result.goals with
      | [ goal ] ->
          assert_eq ~expected:[ "x₁" ] goal.arguments;
          assert_eq ~expected:(Ok "λ x₁ → ?") goal.intro
      | _ -> Test.fail "expected a single reached goal")
