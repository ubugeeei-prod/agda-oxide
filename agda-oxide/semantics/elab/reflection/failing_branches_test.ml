let describe = Test.describe
let accepts = Source_cases.accepts
let header = Metaprograms_sources_test.header

let () =
  describe "failing branches" @@ fun it ->
  it "should detect an escaping variable under a sealed head in catchTC"
    (fun () ->
      accepts
        (header
       ^ {|
abstract
  F : Set → Set
  F X = X
constant : Set → Set → Set
constant A _ = A
macro
  test : Term → Term → TC ⊤
  test t hole = catchTC
    (bindTC (checkType unknown (agda-sort (lit 0))) λ A →
     bindTC (unify t (def (quote constant) (vArg A ∷ []))) λ _ → unify hole (lit (nat 0)))
    (unify hole (lit (nat 1)))
answer : test (λ (X : Set) → F X) ≡ 1
answer = refl
constantAnswer : test (λ (X : Set) → F ℕ) ≡ 0
constantAnswer = refl
|}
        ))
