{-# OPTIONS --safe --without-K #-}

module generalized_results where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Nat using (zero; suc; _+_; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

private
  variable
    a : Level
    A : Set a

-- The hidden parameter of Wrap fixes A's level in the constructor
-- result. A itself remains a field, followed by its element.
module ConstructorTarget where
  data Wrap {ℓ : Level} : Set ℓ → Set (lsuc ℓ) where
    pack : A → Wrap A

  unwrap : Wrap A → A
  unwrap (pack x) = x

  roundtrip : (x : A) → unwrap (pack x) ≡ x
  roundtrip x = refl

  sample : unwrap (pack {A = ℕ} 7) ≡ 7
  sample = refl

-- A variable with a solved length can still carry a fresh predecessor.
-- The constructor target determines this predecessor before abstraction.
module InheritedPredecessor (T : ℕ → Set) (lam : ∀ {n} → T (suc n) → T n) where
  variable
    k : ℕ
    t : T k

  data Head {n : ℕ} : T n → Set where
    intro : Head (lam t)

  at-length : ∀ {n} (body : T (suc n)) → Head (lam body)
  at-length body = intro {t = body}

  determines-length : ∀ {m n : ℕ} → suc m ≡ suc n → m ≡ n
  determines-length refl = refl
