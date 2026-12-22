{-# OPTIONS --safe --without-K #-}

module unify_solutions where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- Two readers of one value. The first can give up at its budget. The
-- second always answers.
module Model
  (Value Term : Set)
  (eval : Term → Value)
  (bounded : Value → Maybe Term)
  (shared : Value → Term)
  where

  choose : Maybe Term → Term → Term
  choose (just body) other = body
  choose nothing other = other

  read : Value → Term
  read value = choose (bounded value) (shared value)

  -- The choice of reader cannot change what the solution denotes.
  sound :
    (∀ {value body} → bounded value ≡ just body → eval body ≡ value) →
    (∀ value → eval (shared value) ≡ value) →
    ∀ value → eval (read value) ≡ value
  sound first second value with bounded value | first {value}
  ... | just body | ok = ok refl
  ... | nothing | _ = second value
