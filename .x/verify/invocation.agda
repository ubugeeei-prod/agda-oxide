{-# OPTIONS --safe --without-K #-}

module invocation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- [--full] forces a rerun; [--no-cache] also bypasses the caches. Read in
-- any order, [--no-cache] wins, so a later [--full] cannot bring a cache
-- back.

data Mode : Set where
  incremental full uncached : Mode

data Flag : Set where
  full-flag no-cache-flag : Flag

apply : Mode → Flag → Mode
apply mode no-cache-flag = uncached
apply uncached full-flag = uncached
apply incremental full-flag = full
apply full full-flag = full

read : Mode → List Flag → Mode
read mode [] = mode
read mode (flag ∷ flags) = read (apply mode flag) flags

infixr 5 _++_

_++_ : List Flag → List Flag → List Flag
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- Once uncached, every further flag keeps it uncached ...
stays-uncached : ∀ flags → read uncached flags ≡ uncached
stays-uncached [] = refl
stays-uncached (full-flag ∷ flags) = stays-uncached flags
stays-uncached (no-cache-flag ∷ flags) = stays-uncached flags

-- ... so [--no-cache] anywhere selects an uncached verification.
no-cache-wins : ∀ mode before after →
  read mode (before ++ no-cache-flag ∷ after) ≡ uncached
no-cache-wins mode [] after = stays-uncached after
no-cache-wins mode (flag ∷ before) after =
  no-cache-wins (apply mode flag) before after

-- The model takes the parsed flags as input. The other options and the
-- action names are covered by the executable cases.
