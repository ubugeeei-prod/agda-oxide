let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should compare the surviving slots under a split" (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source result =
        Instances_ranking_test.eliminators "  {-# OVERLAPPABLE fun #-}"
        ^ {|
recall : ∀ {a b m} {A : Set a} {B : Set b}
  → ⦃ r : C (A → B) m ⦄ → r .Arg → A → B
recall ⦃ r ⦄ = r .run
data Token : Set where
  tok : Token
test : ∀ {a b} {A : Set a} {B : Set b} → Token → (A → B) → A → B
test tok = recall (λ f x → |}
        ^ result ^ ")\n"
      in
      accepts ~bare:true ~options (source "f x");
      rejects ~bare:true ~options (source "x") "A !=< B")
