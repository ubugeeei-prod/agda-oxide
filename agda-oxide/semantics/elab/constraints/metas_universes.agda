{-# OPTIONS --safe --without-K #-}

module metas_universes where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level; _⊔_)

-- The checked family body and the pending upper bound describe
-- the same total level. This models the equality after matching the
-- two applications, independently of how the checker found them.
common-total : {total result bound : Level}
             → total ≡ result → total ≡ bound → result ≡ bound
common-total refl upper = upper

family-level : (i j m : Level)
             → ((i ⊔ j) ⊔ m) ≡ m
             → ((i ⊔ j) ⊔ m) ≡ (i ⊔ j)
             → m ≡ (i ⊔ j)
family-level i j m = common-total {total = (i ⊔ j) ⊔ m} {result = m} {bound = i ⊔ j}

-- When two comparisons at one endpoint have the same left side,
-- the endpoint itself must agree with the required level.
endpoint : {a b : Level}
         → (b ⊔ a) ≡ b → (b ⊔ a) ≡ a → b ≡ a
endpoint {a} {b} = common-total {total = b ⊔ a} {result = b} {bound = a}

-- A constant candidate satisfies both the generic join and the
-- equation at the application. This does not assert uniqueness.
constant : {X : Set} → Level → X → Level
constant a _ = a

section-join : {X : Set} (a : Level) (x : X) → (constant a x ⊔ a) ≡ a
section-join a x = refl

applied : {X : Set} (a : Level) (x : X) → constant a x ≡ a
applied a x = refl
