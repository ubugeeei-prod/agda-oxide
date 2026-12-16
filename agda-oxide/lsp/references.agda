{-# OPTIONS --safe --without-K #-}

module references where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of how references and rename select occurrences: two occurrences
-- refer to the same declaration exactly when their sites agree in every
-- field, so the relation is reflexive and symmetric and every occurrence
-- of a declaration selects the same set. interaction_test.ml checks the
-- native replies; this model does not prove them.

_==_ : Nat → Nat → Bool
zero == zero = true
zero == suc n = false
suc m == zero = false
suc m == suc n = m == n

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

record Site : Set where
  constructor site
  field
    path start length : Nat

same : Site → Site → Bool
same (site p s l) (site p′ s′ l′) = (s == s′) ∧ ((l == l′) ∧ (p == p′))

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

==-sym : ∀ m n → (m == n) ≡ (n == m)
==-sym zero zero = refl
==-sym zero (suc n) = refl
==-sym (suc m) zero = refl
==-sym (suc m) (suc n) = ==-sym m n

same-refl : ∀ x → same x x ≡ true
same-refl (site p s l) rewrite ==-refl s | ==-refl l | ==-refl p = refl

same-sym : ∀ x y → same x y ≡ same y x
same-sym (site p s l) (site p′ s′ l′)
  rewrite ==-sym s s′ | ==-sym l l′ | ==-sym p p′ = refl
