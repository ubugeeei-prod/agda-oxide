{-# OPTIONS --safe --without-K #-}

module unify_family_parameters where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)

-- [Reach] never mentions [C] in a constructor, so its values can be rebuilt
-- at any other [C]. [Family] passes [C] on to that parameter alone.
data Reach (C : Nat) : Nat → Nat → Set where
  stop : ∀ {n} → Reach C n n
  step : ∀ {m n} → Reach C m n → Reach C (suc m) n

Family : Nat → Bool → Nat → Nat → Set
Family C true m n = m ≡ n
Family C false m n = Reach C m n

-- Conversion skips the first argument of [Family].
skipped : ∀ {m n} c → Family 1 c m n → Family 2 c m n
skipped c x = x

-- The two instances are equivalent, although conversion keeps [Reach 1] and
-- [Reach 2] apart.
convert : ∀ {C D m n} → Reach C m n → Reach D m n
convert stop = stop
convert (step r) = step (convert r)

round : ∀ {C D m n} (r : Reach C m n) → convert {D} {C} (convert r) ≡ r
round stop = refl
round {D = D} (step r) rewrite round {D = D} r = refl
