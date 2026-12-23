{-# OPTIONS --safe --without-K #-}

module unify_polarity where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Each remaining branch can only shorten the eligible prefix and
-- add argument uses. Model one bit of the masks at a time. A clause
-- contributes an eligibility bit and a use bit for the selected slot.
module PolaritySaturation where
  record Bits : Set where
    constructor bits
    field eligible used : Bool

  narrow : Bool → Bool → Bool
  narrow false _ = false
  narrow true b = b

  grow : Bool → Bool → Bool
  grow false b = b
  grow true _ = true

  combine : Bits → Bits → Bits
  combine (bits e u) (bits f v) = bits (narrow e f) (grow u v)

  unused : Bits → Bool
  unused (bits true false) = true
  unused _ = false

  scan : Bits → List Bits → Bits
  scan b [] = b
  scan b (c ∷ cs) = scan (combine b c) cs

  stable : ∀ b c → unused b ≡ false → unused (combine b c) ≡ false
  stable (bits false _) (bits _ _) _ = refl
  stable (bits true false) _ ()
  stable (bits true true) (bits false _) _ = refl
  stable (bits true true) (bits true _) _ = refl

  stop : ∀ b cs → unused b ≡ false → unused (scan b cs) ≡ false
  stop b [] none = none
  stop b (c ∷ cs) none = stop (combine b c) cs (stable b c none)
