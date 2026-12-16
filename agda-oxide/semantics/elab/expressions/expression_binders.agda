{-# OPTIONS --safe --without-K #-}

module expression_binders where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

module ArrowScope where
  open import Agda.Builtin.Bool using (Bool; true)
  record R : Set where
    no-eta-equality
    field get : Bool
  open R using (get)

  data Stamp (r : R) : Bool → Set where
    yes : Stamp r true

  test : (f : Bool → Bool) (x : Bool) → f x ≡ true →
         Stamp (λ where .get → x) (f x)
  test f x eq with f x
  test f x refl | true = yes

  computes : (x : Bool) → test (λ _ → true) x refl ≡ yes
  computes x = refl

-- A binder that takes apart a dependent pair reduces to its projection
-- even while the pair is a variable.
second : (A : Set) (B : A → Set) (p : Σ A B) → B (fst p)
second = λ A B (_ , y) → y

second-projection :
  (A : Set) (B : A → Set) (p : Σ A B) → second A B p ≡ snd p
second-projection A B p = refl

at-two : ({n : ℕ} → ℕ) → ℕ
at-two f = f {2}

hidden-pattern : at-two (λ { {zero} → 0 ; {suc n} → n }) ≡ 1
hidden-pattern = refl

module ExplicitQuantity where
  apply : ({@ω p q : ℕ} → ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
  apply f p q n = f {p} {q} n

  choose : ℕ → ℕ → ℕ → ℕ
  choose = apply (λ {@ω p q : ℕ} (@plenty _ : ℕ) → q)

  computes : (p q n : ℕ) → choose p q n ≡ q
  computes p q n = refl

  -- An arrow domain written @ω, @plenty or @relevant is the plain domain,
  -- so the function may use its argument.
  sum : @ω ℕ → @plenty @relevant ℕ → ℕ
  sum m n = m + n

  sums : sum 2 3 ≡ 5
  sums = refl

  plain : (ℕ → ℕ → ℕ) → ℕ
  plain f = f 1 2

  same-type : plain sum ≡ 3
  same-type = refl
