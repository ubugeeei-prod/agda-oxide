{-# OPTIONS --safe --without-K #-}

module ag2o where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Equality using (_≡_; refl)
open import agx using (Arg; Outcome; All; files; main; exit-status; main-success; success)

-- The executable name is separate from the arguments given to the checker.
data Launcher : Set where
  primary compatibility : Launcher

launch : Launcher → (Nat → Outcome) → List Arg → Nat
launch primary check args = exit-status (main check args)
launch compatibility check args = launch primary check args

same-status : ∀ check args →
  launch compatibility check args ≡ launch primary check args
same-status check args = refl

-- Either name reports success only if every file succeeded.
launch-success : ∀ name check args → launch name check args ≡ 0 →
  All (λ path → check path ≡ success) (files args)
launch-success primary = main-success
launch-success compatibility = main-success
