{-# OPTIONS --safe --without-K #-}

module warning_marks where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A scan keeps the first token of each mark, where a refusal is reported.
-- Follow one mark: the tokens that have it, in source order.
module Occurrences (Token : Set) where

  add : Maybe Token → Token → Maybe Token
  add nothing token = just token
  add (just first) token = just first

  scan : Maybe Token → List Token → Maybe Token
  scan found [] = found
  scan found (token ∷ rest) = scan (add found token) rest

  keeps-first : ∀ first tokens → scan (just first) tokens ≡ just first
  keeps-first first [] = refl
  keeps-first first (token ∷ rest) = keeps-first first rest

  finds-first : ∀ token rest → scan nothing (token ∷ rest) ≡ just token
  finds-first token rest = keeps-first token rest

  -- A mark is absent only if no token has it.
  absent : ∀ tokens → scan nothing tokens ≡ nothing → tokens ≡ []
  absent [] _ = refl
  absent (token ∷ rest) eq with scan (just token) rest | keeps-first token rest
  absent (token ∷ rest) () | _ | refl

-- The tokens that have each mark are covered by the executable cases.
