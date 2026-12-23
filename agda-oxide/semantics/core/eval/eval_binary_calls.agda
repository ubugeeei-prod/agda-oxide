{-# OPTIONS --safe --without-K #-}

module eval_binary_calls where

open import Agda.Builtin.Equality using (_≡_; refl)

----------------------------------------------------------------------
-- Reading the constructor of a call without its field.
--
-- A producer either returns a constructor with a payload, or passes the
-- result of another call to a function that chooses the constructor by the
-- inner one alone. Its payload may use the inner payload. Proves that
-- tracing constructors agrees with running the call.

module Tracing (Tag Payload : Set) where

  record Result : Set where
    constructor _with-field_
    field
      tag : Tag
      payload : Payload

  open Result using (tag; payload)

  data Call : Set where
    return : Tag → Payload → Call
    observe : (Tag → Tag) → (Result → Payload) → Call → Call

  run : Call → Result
  run (return c p) = c with-field p
  run (observe choose build call) =
    choose (tag (run call)) with-field build (run call)

  trace : Call → Tag
  trace (return c p) = c
  trace (observe choose build call) = choose (trace call)

  sound : ∀ call → trace call ≡ tag (run call)
  sound (return c p) = refl
  sound (observe choose build call) rewrite sound call = refl
