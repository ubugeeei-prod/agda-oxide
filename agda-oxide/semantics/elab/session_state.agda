{-# OPTIONS --safe --without-K #-}

module session_state where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A block records the names it has declared. Declaring a name twice in one
-- block is an error, so the record never holds a duplicate.

infix 4 _∈ᵇ_

_∈ᵇ_ : ℕ → List ℕ → Bool
x ∈ᵇ [] = false
x ∈ᵇ (y ∷ ys) with x == y
... | true = true
... | false = x ∈ᵇ ys

declare : ℕ → List ℕ → Maybe (List ℕ)
declare x xs with x ∈ᵇ xs
... | true = nothing
... | false = just (x ∷ xs)

data Unique : List ℕ → Set where
  [] : Unique []
  _∷_ : ∀ {x xs} → (x ∈ᵇ xs) ≡ false → Unique xs → Unique (x ∷ xs)

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

-- A successful declaration keeps the record duplicate-free.
declare-unique : ∀ x xs ys → Unique xs → declare x xs ≡ just ys → Unique ys
declare-unique x xs ys unique p with x ∈ᵇ xs in fresh
declare-unique x xs .(x ∷ xs) unique refl | false = fresh ∷ unique

-- A name that is already declared is refused.
declare-duplicate : ∀ x xs → (x ∈ᵇ xs) ≡ true → declare x xs ≡ nothing
declare-duplicate x xs p rewrite p = refl

-- A fresh name is accepted and recorded.
declare-fresh : ∀ x xs → (x ∈ᵇ xs) ≡ false → declare x xs ≡ just (x ∷ xs)
declare-fresh x xs p rewrite p = refl

-- After a declaration the name is known, so declaring it again fails.
∈ᵇ-head : ∀ x xs → (x ∈ᵇ (x ∷ xs)) ≡ true
∈ᵇ-head x xs rewrite ==-refl x = refl

redeclare : ∀ x xs → declare x (x ∷ xs) ≡ nothing
redeclare x xs = declare-duplicate x (x ∷ xs) (∈ᵇ-head x xs)
