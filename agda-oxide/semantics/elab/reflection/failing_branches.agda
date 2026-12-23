{-# OPTIONS --safe --without-K #-}

module failing_branches where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

-- A solution that does not see a binder is the same for all its values, so
-- it cannot equal the bound variable itself.
module _ {Scope : Set} (scope : Scope) where

  escaping : (solution : Scope → Bool) → (∀ bound → solution scope ≡ bound) → ⊥
  escaping solution equal with solution scope | equal true | equal false
  ... | true | _ | ()
  ... | false | () | _

  -- A solution that sees the binder can.
  visible : (∀ bound → (λ (_ : Scope) (b : Bool) → b) scope bound ≡ bound)
  visible bound = refl
