{-# OPTIONS --safe --without-K #-}

module expression_heads where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- A section binds a variable for its missing operand and puts it at the
-- hole of the operator. The variable is then the operand at that position,
-- and the written operands stay as they were.
module Section {Operand : Set} where

  data _≤_ : ℕ → ℕ → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  length : List Operand → ℕ
  length [] = zero
  length (_ ∷ rest) = suc (length rest)

  insert : ℕ → Operand → List Operand → List Operand
  insert zero bound written = bound ∷ written
  insert (suc hole) bound [] = bound ∷ []
  insert (suc hole) bound (first ∷ rest) = first ∷ insert hole bound rest

  operand-at : ℕ → List Operand → Maybe Operand
  operand-at _ [] = nothing
  operand-at zero (first ∷ _) = just first
  operand-at (suc position) (_ ∷ rest) = operand-at position rest

  remove : ℕ → List Operand → List Operand
  remove _ [] = []
  remove zero (_ ∷ rest) = rest
  remove (suc position) (first ∷ rest) = first ∷ remove position rest

  cong-∷ : ∀ (first : Operand) {xs ys} → xs ≡ ys → first ∷ xs ≡ first ∷ ys
  cong-∷ _ refl = refl

  fills-hole : ∀ hole bound written → hole ≤ length written →
    operand-at hole (insert hole bound written) ≡ just bound
  fills-hole zero _ _ _ = refl
  fills-hole (suc hole) bound (_ ∷ rest) (s≤s within) =
    fills-hole hole bound rest within

  keeps-written : ∀ hole bound written → hole ≤ length written →
    remove hole (insert hole bound written) ≡ written
  keeps-written zero _ _ _ = refl
  keeps-written (suc hole) bound (first ∷ rest) (s≤s within) =
    cong-∷ first (keeps-written hole bound rest within)
