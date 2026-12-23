{-# OPTIONS --safe --without-K #-}

module clause_types where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

module _ {Value : Set} (variable-at : ℕ → Value) where

  -- The environment of an unsplit clause: every slot is its own variable,
  -- the newest first.
  variables : ℕ → List Value
  variables zero = []
  variables (suc level) = variable-at level ∷ variables level

  data OnlyVariables : ℕ → List Value → Set where
    none : OnlyVariables zero []
    next : ∀ {level rest} → OnlyVariables level rest →
      OnlyVariables (suc level) (variable-at level ∷ rest)

  -- An environment that passes the check is that one. A domain which was
  -- saved in one such environment can be read in another.
  unique : ∀ {level env} → OnlyVariables level env → env ≡ variables level
  unique none = refl
  unique (next rest) rewrite unique rest = refl

  accepted : ∀ level → OnlyVariables level (variables level)
  accepted zero = none
  accepted (suc level) = next (accepted level)

  moved : {Domain : Set} (eval : List Value → Domain) →
    ∀ {level left right} →
    OnlyVariables level left → OnlyVariables level right →
    eval left ≡ eval right
  moved eval left right rewrite unique left | unique right = refl
