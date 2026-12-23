{-# OPTIONS --safe --without-K #-}

module applied_fields where

open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)

module _ {Value : Set} where

  data Elimination : Set where
    apply : Value → Elimination
    project : (field-name : ℕ) → Elimination

  -- The last elimination comes first.
  Spine : Set
  Spine = List Elimination

  -- The receiver of a field that is applied to [count] arguments.
  receiver : (name count : ℕ) → Spine → Maybe Spine
  receiver name (suc count) (apply _ ∷ rest) = receiver name count rest
  receiver name zero (project found ∷ rest) with found == name
  ... | true = just rest
  ... | false = nothing
  receiver _ _ _ = nothing

  -- A receiver, the field and then exactly [count] arguments.
  data Applied (name : ℕ) (before : Spine) : ℕ → Spine → Set where
    field-only : Applied name before zero (project name ∷ before)
    argument : ∀ {count value spine} → Applied name before count spine →
      Applied name before (suc count) (apply value ∷ spine)

  equal : ∀ m n → (m == n) ≡ true → m ≡ n
  equal zero zero _ = refl
  equal (suc m) (suc n) same rewrite equal m n same = refl

  sound : ∀ name count spine {before} →
    receiver name count spine ≡ just before → Applied name before count spine
  sound name (suc count) (apply _ ∷ rest) found =
    argument (sound name count rest found)
  sound name zero (project other ∷ rest) found with other == name in same
  sound name zero (project other ∷ rest) refl | true
    rewrite equal other name same = field-only

  same-name : ∀ n → (n == n) ≡ true
  same-name zero = refl
  same-name (suc n) = same-name n

  complete : ∀ {name count spine before} →
    Applied name before count spine → receiver name count spine ≡ just before
  complete {name} field-only rewrite same-name name = refl
  complete (argument applied) = complete applied
