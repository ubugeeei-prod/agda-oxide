let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should ensure that later fields may depend on earlier ones" (fun () ->
      accepts
        {|
record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ
p : Σ ℕ (λ n → n ≡ 2)
p = 2 , refl
a : fst p ≡ 2
a = refl
q : Σ ℕ (λ n → n ≡ 2)
q = record { fst = 2 ; snd = refl }
|});
  it "should use field fixities in later field signatures" (fun () ->
      accepts
        {|
record Category : Set₁ where
  infix 4 _≈_
  infixr 9 _∘_
  field
    _≈_ : ℕ → ℕ → Set
    _∘_ : ℕ → ℕ → ℕ
  field
    assoc : (h g f : ℕ) → (h ∘ g) ∘ f ≈ h ∘ (g ∘ f)
|});
  it "should keep differently associated fields in their own records" (fun () ->
      let left =
        {|
record Left : Set where
  infixl 5 _∘_
  field
    _∘_ : ℕ → ℕ → ℕ
    law : (a b c : ℕ) → a ∘ b ∘ c ≡ (a ∘ b) ∘ c
|}
      in
      let right =
        {|
record Right : Set where
  infixr 8 _∘_
  field
    _∘_ : ℕ → ℕ → ℕ
    law : (a b c : ℕ) → a ∘ b ∘ c ≡ a ∘ (b ∘ c)
|}
      in
      accepts
        (left ^ right
       ^ {|
left : Left
left = record { _∘_ = _+_ ; law = λ a b c → refl }

right : Right
right = record { _∘_ = _+_ ; law = λ a b c → refl }
|}
        );
      rejects (left ^ "open Left\n" ^ right) "different precedence levels");
  it "should use default fixity for a binder that shadows a field" (fun () ->
      rejects
        {|
record Shadow : Set where
  infixr 9 _∘_
  field
    _∘_ : ℕ → ℕ → ℕ
    law : (_∘_ : ℕ → ℕ → ℕ) (a b c : ℕ) →
          a ∘ b ∘ c ≡ a ∘ (b ∘ c)
|}
        "could not parse this operator application")
