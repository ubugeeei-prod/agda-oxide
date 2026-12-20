let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head targets" @@ fun it ->
  it "should infer an inverse without specializing hidden fields of the map"
    (fun () ->
      let options = "{-# OPTIONS --cubical-compatible --safe #-}\n" in
      let source arguments =
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
Proof : Set → Set
Proof A = {x y : A} → (a b : x ≡ y) → a ≡ b

record G : Set₁ where
  field
    A : Set
    p : Proof A

Pack : Set₁
Pack = Σ Set Proof

record Iso (A B : Set₁) : Set₁ where
  constructor iso
  field
    f : A → B
    g : B → A
    fg : ∀ x → f (g x) ≡ x
    gf : ∀ x → g (f x) ≡ x

by-refl : {A : Set₁} → (x : A) → x ≡ x
by-refl _ = refl

mk : {A B : Set₁} → (f : A → B) → (g : B → A) →
     (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → Iso A B
mk f g fg gf = iso f g fg gf

pair : Iso G Pack
pair = mk |}
        ^ arguments ^ "\n"
      in
      let valid = "(λ g → G.A g , G.p g) " in
      let accept arguments = accepts ~bare:true ~options (source arguments) in
      let reject arguments = rejects ~bare:true ~options (source arguments) in
      accept (valid ^ "_ by-refl by-refl");
      accept (valid ^ "(λ v → record { A = fst v; p = snd v }) by-refl by-refl");
      reject "(λ g → G.A g , G.A g) _ by-refl by-refl" "!=<";
      reject (valid ^ "_ (λ x → x) by-refl") "!=<";
      reject (valid ^ "_ by-refl (λ x → x)") "!=<";
      reject (valid ^ "_ _ _") "unsolved";
      reject (valid ^ "_ by-refl _") "unsolved";
      reject (valid ^ "{_} by-refl by-refl") "unexpected hidden argument";
      let checked = source (valid ^ "_ by-refl by-refl") in
      accepts ~bare:true ~options
        (checked
       ^ {|
record At (A B : Set₁) (f : A → B) : Set₁ where
  field item : Iso A B
at : {A B : Set₁} → (f : A → B) → (g : B → A) →
      (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → At A B f
at f g fg gf = record { item = mk f g fg gf }
indexed : At G Pack (λ g → G.A g , G.p g)
indexed = at {G} {Pack} (λ g → G.A g , G.p g) _ by-refl by-refl
|}
        );
      rejects ~bare:true ~options
        (checked
       ^ {|
record Tagged (A B C : Set₁) : Set₁ where
  field item : Iso A B
tag : {A B : Set₁} → (f : A → B) → (g : B → A) →
      (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → Tagged A B G
tag f g fg gf = record { item = mk f g fg gf }
bad : Tagged G Pack Pack
bad = tag (λ g → G.A g , G.p g) _ by-refl by-refl
|}
        )
        "Tagged G")
