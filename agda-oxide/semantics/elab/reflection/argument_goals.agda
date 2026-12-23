{-# OPTIONS --safe --without-K #-}

module argument_goals where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)

-- The exposed slots of a problem, last first, down to the flexible ones.
ordered : (flexible : ℕ) → ℕ → List ℕ → Bool
ordered flexible count [] = count == flexible
ordered flexible zero (_ ∷ _) = false
ordered flexible (suc count) (slot ∷ slots) with slot == count
... | true = ordered flexible count slots
... | false = false

-- The slots from [flexible] on, [count] of them.
slots-from : ℕ → ℕ → List ℕ
slots-from flexible zero = []
slots-from flexible (suc count) = (count + flexible) ∷ slots-from flexible count

same : ∀ n → (n == n) ≡ true
same zero = refl
same (suc n) = same n

-- The variables of the context in order are accepted.
accepted : ∀ flexible count →
  ordered flexible (count + flexible) (slots-from flexible count) ≡ true
accepted flexible zero = same flexible
accepted flexible (suc count) rewrite same (count + flexible) =
  accepted flexible count

-- An alias or a missing slot is not.
_ : ordered 0 2 (0 ∷ 1 ∷ []) ≡ false
_ = refl

_ : ordered 0 2 (1 ∷ []) ≡ false
_ = refl
