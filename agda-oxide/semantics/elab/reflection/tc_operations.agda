{-# OPTIONS --safe --without-K #-}

module tc_operations where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)

-- The interpreter handles control operations itself and asks `perform` for
-- the value of every other one. An operation that `perform` does not know is
-- reported. It never resumes the continuation.
module Delegation {Operation Value Result : Set}
  (perform : Operation → Maybe Value)
  (unsupported : Operation → Result) where

  finish : Operation → (Value → Result) → Maybe Value → Result
  finish operation _ nothing = unsupported operation
  finish _ continue (just value) = continue value

  delegate : Operation → (Value → Result) → Result
  delegate operation continue = finish operation continue (perform operation)

  unknown-is-reported : ∀ operation continue →
    perform operation ≡ nothing →
    delegate operation continue ≡ unsupported operation
  unknown-is-reported operation continue unknown rewrite unknown = refl

  value-resumes : ∀ operation continue value →
    perform operation ≡ just value →
    delegate operation continue ≡ continue value
  value-resumes operation continue value known rewrite known = refl
