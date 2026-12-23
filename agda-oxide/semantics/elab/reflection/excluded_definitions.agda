{-# OPTIONS --safe --without-K #-}

module excluded_definitions where

open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (suc; _==_) renaming (Nat to ℕ)

-- The excluded fields, as far as [askReduceDefs] can give them back: more
-- than one has no order.
data Fields : Set where
  none several : Fields
  one : ℕ → Fields

exclude : Fields → ℕ → Fields
exclude none id = one id
exclude several id = several
exclude (one prior) id with prior == id
... | true = one prior
... | false = several

exclude-all : Fields → List ℕ → Fields
exclude-all seen [] = seen
exclude-all seen (id ∷ ids) = exclude-all (exclude seen id) ids

same : ∀ n → (n == n) ≡ true
same 0 = refl
same (suc n) = same n

-- Excluding a field twice is excluding it once.
idempotent : ∀ seen id → exclude (exclude seen id) id ≡ exclude seen id
idempotent none id rewrite same id = refl
idempotent several id = refl
idempotent (one prior) id with prior == id in eq
... | true rewrite eq = refl
... | false = refl

-- Once the order is lost it stays lost.
absorbing : ∀ ids → exclude-all several ids ≡ several
absorbing [] = refl
absorbing (_ ∷ ids) = absorbing ids
