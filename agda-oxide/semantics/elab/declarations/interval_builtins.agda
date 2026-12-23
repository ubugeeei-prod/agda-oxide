{-# OPTIONS --safe --without-K #-}

module interval_builtins where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

-- An interval builtin needs a cubical mode, its home module and a free role.
admitted : (cubical home bound : Bool) → Bool
admitted true true false = true
admitted true true true = false
admitted true false _ = false
admitted false _ _ = false

data Admissible : Bool → Bool → Bool → Set where
  admissible : Admissible true true false

admitted-is-admissible : ∀ cubical home bound →
  admitted cubical home bound ≡ true → Admissible cubical home bound
admitted-is-admissible true true false _ = admissible
admitted-is-admissible true true true ()
admitted-is-admissible true false _ ()
admitted-is-admissible false _ _ ()
