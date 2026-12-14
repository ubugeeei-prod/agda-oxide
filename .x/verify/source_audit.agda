{-# OPTIONS --safe --without-K #-}

module source_audit where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The Agda import audit reads each open in order. An open is accepted only
-- with an explicit using list, and the first open without one rejects the
-- whole file.

data Open : Set where
  with-using without-using : Open

data Verdict : Set where
  accepted : Verdict
  rejected-at : Open → Verdict

audit : List Open → Verdict
audit [] = accepted
audit (with-using ∷ rest) = audit rest
audit (without-using ∷ rest) = rejected-at without-using

data All-explicit : List Open → Set where
  none : All-explicit []
  more : ∀ {rest} → All-explicit rest → All-explicit (with-using ∷ rest)

-- An accepted file has a using list on every open ...
accepted-explicit : ∀ opens → audit opens ≡ accepted → All-explicit opens
accepted-explicit [] refl = none
accepted-explicit (with-using ∷ rest) p = more (accepted-explicit rest p)
accepted-explicit (without-using ∷ rest) ()

-- ... and every such file is accepted.
explicit-accepted : ∀ {opens} → All-explicit opens → audit opens ≡ accepted
explicit-accepted none = refl
explicit-accepted (more rest) = explicit-accepted rest

-- The I/O audit lets only the effect handler use effects.
data Path : Set where
  handler library : Path

may-use-effects : Path → Bool
may-use-effects handler = true
may-use-effects library = false

library-is-audited : may-use-effects library ≡ false
library-is-audited = refl

-- The model takes the parsed opens and the path classification as input.
-- Parsing OCaml and Agda, and the lists of forbidden names, are covered by
-- the executable cases.
