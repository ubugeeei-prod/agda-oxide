{-# OPTIONS --safe --without-K #-}

module head_order where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Equality using (_≡_; refl)

module AppliedFold where
  open import Agda.Builtin.List using (List; []; _∷_)

  fold : {A B : Set} → (A → B → B) → B → List A → B
  fold f b [] = b
  fold f b (x ∷ xs) = f x (fold f b xs)

  count : List ℕ → ℕ → ℕ
  count xs k = fold (λ where
    x f n → f (suc n)) (λ n → n) xs k

  step : ∀ x xs k → count (x ∷ xs) k ≡ count xs (suc k)
  step x xs k = refl

module AppliedProducer where
  _∘₂_ : ∀ {a b c d} {A : Set a} {D : A → Set d}
      {B : (x : A) → D x → Set b}
      {C : {x : A} {y : D x} → B x y → Set c} →
      ({x : A} {y : D x} (z : B x y) → C z) →
      (g : (x : A) (y : D x) → B x y) →
      ((x : A) (y : D x) → C (g x y))
  (f ∘₂ g) x y = f (g x y)

  wrap : ∀ {ℓ} {A : Set ℓ} → (Bool → A) → Bool → A
  wrap f b = f b

  lift : (ℕ → ℕ → ℕ) → ℕ → ℕ → Bool → ℕ
  lift f x y b = f x y

  -- The two inputs of lift f determine the hidden indices. The level
  -- and type of wrap are inferred separately at the produced value.
  lifted : (ℕ → ℕ → ℕ) → ℕ → ℕ → Bool → ℕ
  lifted f = wrap ∘₂ lift f

  computes : (f : ℕ → ℕ → ℕ) (m n : ℕ) (b : Bool) → lifted f m n b ≡ f m n
  computes f m n b = refl

module RelationCarrier where
  Rel : Set → Set₁
  Rel A = A → A → Set

  data Less : Rel ℕ where

  less-empty : ∀ {x y} → Less x y → ℕ
  less-empty ()

  data Closure {A : Set} (R : Rel A) (x : A) : A → Set where
    same : Closure R x x

  carry : ∀ {A : Set} {R : Rel A} (E : Rel A) →
    (∀ {x y} → R x y → ℕ) →
    ∀ {x y} → Closure R x y → E x y → E x y
  carry E code closure equality = equality

  less-char : Rel Char
  less-char c d = Less (primCharToNat c) (primCharToNat d)

  at-char : ∀ {c d} → Closure less-char c d → c ≡ d → c ≡ d
  at-char = carry _≡_ less-empty

  inferred-carrier : ∀ {c d} (closure : Closure less-char c d) (eq : c ≡ d) →
    at-char closure eq ≡ carry {A = Char} {R = less-char} _≡_ less-empty closure eq
  inferred-carrier closure eq = refl

-- Checking the path first determines the carrier of the missing
-- section argument. In either position the resulting map acts on
-- equality exactly like its explicit lambda.
module SectionCarrier where
  data A : Set where
    e : A
    _·_ : A → A → A

  data B : Set where
    e : B
    _·_ : B → B → B

  image : ∀ {X Y : Set} {x y : X} (f : X → Y) → x ≡ y → f x ≡ f y
  image f refl = refl

  before : ∀ {x y : A} (p : x ≡ y) →
    image (_· e) p ≡ image (λ a → a · e) p
  before refl = refl

  after : ∀ {x y : A} (p : x ≡ y) →
    image (e ·_) p ≡ image (λ a → e · a) p
  after refl = refl
