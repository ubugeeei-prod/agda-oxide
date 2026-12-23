{-# OPTIONS --safe --without-K #-}

module solved_terms where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

-- A checked term can stand on metavariables; its syntax cannot.
data Syntax : Set where
  constant : ℕ → Syntax
  app : Syntax → Syntax → Syntax

data Checked : Set where
  constant meta : ℕ → Checked
  app : Checked → Checked → Checked

both : Maybe Syntax → Maybe Syntax → Maybe Syntax
both (just f) (just x) = just (app f x)
both (just _) nothing = nothing
both nothing _ = nothing

module _ (solution : ℕ → Maybe Syntax) where

  -- An unsolved metavariable refuses the whole term.
  instantiate : Checked → Maybe Syntax
  instantiate (constant n) = just (constant n)
  instantiate (meta m) = solution m
  instantiate (app f x) = both (instantiate f) (instantiate x)

  module _ {Value : Set} (constant-value : ℕ → Value)
           (apply : Value → Value → Value) where

    value : Syntax → Value
    value (constant n) = constant-value n
    value (app f x) = apply (value f) (value x)

    -- [t ⇓ v]: the value of a checked term, where a metavariable has the
    -- value of its solution.
    data _⇓_ : Checked → Value → Set where
      constant : ∀ n → constant n ⇓ constant-value n
      meta : ∀ m {s} → solution m ≡ just s → meta m ⇓ value s
      app : ∀ {f x v w} → f ⇓ v → x ⇓ w → app f x ⇓ apply v w

    -- The syntax found for a term has the value of the term.
    preserves-value : ∀ t s → instantiate t ≡ just s → t ⇓ value s
    preserves-value (constant n) .(constant n) refl = constant n
    preserves-value (meta m) s found = meta m found
    preserves-value (app f x) s found
      with instantiate f in left | instantiate x in right
    preserves-value (app f x) .(app a b) refl | just a | just b =
      app (preserves-value f a left) (preserves-value x b right)
    preserves-value (app f x) s () | just a | nothing
    preserves-value (app f x) s () | nothing | _
