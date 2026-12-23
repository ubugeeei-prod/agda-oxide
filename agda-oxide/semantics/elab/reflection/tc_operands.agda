{-# OPTIONS --safe --without-K #-}

module tc_operands where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

module _ {Cell : Set} where

  lookup : List Cell → ℕ → Maybe Cell
  lookup [] i = nothing
  lookup (x ∷ env) zero = just x
  lookup (x ∷ env) (suc i) = lookup env i

  -- [env ⊒ operand at n]: the environment of an operand is the rest of the
  -- caller's after [n] cells. [lexical_index] finds that distance.
  data _⊒_at_ : List Cell → List Cell → ℕ → Set where
    here : ∀ {env} → env ⊒ env at zero
    below : ∀ {x env operand n} →
      env ⊒ operand at n → (x ∷ env) ⊒ operand at suc n

  -- Moving a variable of the operand by that distance names the same cell.
  rebase : ∀ {env operand n} → env ⊒ operand at n → ∀ i →
    lookup env (n + i) ≡ lookup operand i
  rebase here i = refl
  rebase (below shared) i = rebase shared i
