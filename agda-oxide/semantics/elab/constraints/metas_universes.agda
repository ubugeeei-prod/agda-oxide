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
