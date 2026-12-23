{-# OPTIONS --safe --without-K #-}

module eval_index_tags where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

----------------------------------------------------------------------
-- Observing a constructor through transports of its indices.
--
-- Transport of an indexed point keeps its constructor, and a stuck case
-- split sends one constructor to another. The search follows both under a
-- depth bound and accepts a constructor only below a transport. Proves
-- that an observed tag is the constructor of the value itself.

module Observation (Tag : Set) where

  data Value : Set where
    point : Tag → Value
    move : Value → Value
    split : (Tag → Tag) → Value → Value
    neutral : Value

  value : Value → Maybe Tag
  value (point c) = just c
  value (move v) = value v
  value (split f v) with value v
  ... | just c = just (f c)
  ... | nothing = nothing
  value neutral = nothing

  accept : Bool → Tag → Maybe Tag
  accept true c = just c
  accept false c = nothing

  observe : ℕ → Bool → Value → Maybe Tag
  observe zero moved v = nothing
  observe (suc depth) moved (point c) = accept moved c
  observe (suc depth) moved (move v) = observe depth true v
  observe (suc depth) moved (split f v) with observe depth moved v
  ... | just c = just (f c)
  ... | nothing = nothing
  observe (suc depth) moved neutral = nothing

  sound : ∀ depth moved v {c} → observe depth moved v ≡ just c →
    value v ≡ just c
  sound zero moved v ()
  sound (suc depth) true (point c) found = found
  sound (suc depth) false (point c) ()
  sound (suc depth) moved (move v) found = sound depth true v found
  sound (suc depth) moved (split f v) found with observe depth moved v in inner
  sound (suc depth) moved (split f v) found | just c
    rewrite sound depth moved v inner = found
  sound (suc depth) moved (split f v) () | nothing
  sound (suc depth) moved neutral ()
