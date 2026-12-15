{-# OPTIONS --safe --without-K #-}

module cli_request where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Only an explicit positive job count reaches the checker. Absence
-- of the option leaves worker selection to the command.
data Request : Set where
  invalid automatic : Request
  workers : Nat → Request

jobs : Nat → Request
jobs zero = invalid
jobs (suc n) = workers (suc n)

preserves-count : ∀ count n → jobs count ≡ workers n → count ≡ n
preserves-count (suc count) .(suc count) refl = refl

no-zero-workers : ∀ count → jobs count ≡ workers zero → ∀ {A : Set} → A
no-zero-workers zero ()
no-zero-workers (suc count) ()
