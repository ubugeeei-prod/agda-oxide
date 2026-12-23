{-# OPTIONS --safe --without-K #-}

module applied_members where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

-- A member takes the smaller of what it wants and what is supplied. The
-- copy still wants the rest.
taken : (wanted supplied : Nat) → Nat
taken zero _ = zero
taken (suc _) zero = zero
taken (suc wanted) (suc supplied) = suc (taken wanted supplied)

remaining : (wanted supplied : Nat) → Nat
remaining zero _ = zero
remaining (suc wanted) zero = suc wanted
remaining (suc wanted) (suc supplied) = remaining wanted supplied

cong-suc : ∀ {m n : Nat} → m ≡ n → suc m ≡ suc n
cong-suc refl = refl

nothing-lost : ∀ wanted supplied →
  taken wanted supplied + remaining wanted supplied ≡ wanted
nothing-lost zero _ = refl
nothing-lost (suc _) zero = refl
nothing-lost (suc wanted) (suc supplied) =
  cong-suc (nothing-lost wanted supplied)

fully-applied : ∀ wanted → remaining wanted wanted ≡ zero
fully-applied zero = refl
fully-applied (suc wanted) = fully-applied wanted
