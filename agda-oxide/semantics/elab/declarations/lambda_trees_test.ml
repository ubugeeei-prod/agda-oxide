let register ~without_k it =
  it "should rename deep bodies and dependent branch refinements" (fun () ->
      let source =
        without_k ^ "module test where\n" ^ Source_cases.prelude
        ^ {|
data Choice (seed : ℕ) : ℕ → Set where
  marked : ℕ → Choice seed (suc seed)
  unmarked : Choice seed zero

sum : (seed ignored : ℕ) → {n : ℕ} → Choice seed n → ℕ → ℕ → ℕ
sum seed ignored =
  λ { (marked delta) → λ x y → seed + delta + x + y
    ; unmarked → λ x y → seed + x + y
    }

agrees : ∀ seed {n : ℕ} (p : Choice seed n) x y →
  sum seed 1 p x y ≡ sum seed 2 p x y
agrees seed p x y = refl

_ : sum 3 10 (marked 4) 5 6 ≡ 18
_ = refl

_ : sum 3 10 unmarked 5 6 ≡ 14
_ = refl
|}
      in
      let checked =
        match Check.run (Source.of_string source) with
        | Ok checked -> checked
        | Error diagnostic -> Test.failf "%s" diagnostic.message
      in
      let rec lambda_id id =
        if id = Check.Hir.global_count checked then
          Test.failf "missing pattern lambda"
        else if Check.Hir.global_name checked id = "test.λ-1" then id
        else lambda_id (id + 1)
      in
      let id = lambda_id Check.Hir.first_definition in
      match Check.Hir.definition checked id with
      | _, Term.Function { tree = Some (Bind (Bind (Bind (Split split)))); _ }
        -> (
          Test.assert_eq ~expected:2 split.slot;
          match split.index_refinements with
          | Some facts -> (
              match Iarray.get facts 0 with
              | [ (key, Term.App (Con constructor, Var offset)) ] ->
                  Test.assert_eq ~expected:2 key;
                  Test.assert_eq ~expected:"Agda.Builtin.Nat.suc"
                    (Check.Hir.global_name checked constructor);
                  Test.assert_eq ~expected:3 offset
              | _ ->
                  Test.failf "expected the branch index to refine to suc seed")
          | None -> Test.failf "missing dependent branch refinements")
      | _ ->
          Test.failf "expected three binders and the indexed constructor split")
