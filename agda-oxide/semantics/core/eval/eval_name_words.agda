{-# OPTIONS --safe --without-K #-}

module eval_name_words where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

-- Descending in lockstep down both copies of a private natural
-- produces reflexivity only when the step preserves it.
module Repeated where
  open import Agda.Builtin.Nat using (_==_)
  open import Agda.Builtin.Unit using (⊤)

  data Empty : Set where

  T : Bool → Set
  T true = ⊤
  T false = Empty

  map : ∀ {a} {A : Set a} {b} {B : Set b} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  map f refl = refl

  same : ∀ m n → T (m == n) → m ≡ n
  same zero zero _ = refl
  same (suc m) (suc n) p = map suc (same m n p)

  diagonal : ∀ n (p : T (n == n)) → same n n p ≡ refl
  diagonal zero p = refl
  diagonal (suc n) p = map (map suc) (diagonal n p)
