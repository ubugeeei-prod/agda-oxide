{-# OPTIONS --safe --without-K #-}

module reflection_trials where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Only a rolled-back trial may leave the two fresh slots for a local
-- domain or inferred type unassigned. Other obligations must settle.
data Pending : Set where
  none local-pair other : Pending

allowed : Bool → Pending → Bool
allowed _     none       = true
allowed false local-pair = true
allowed true  local-pair = false
allowed _     other      = false

local-requires-rollback : (commit : Bool)
                        → allowed commit local-pair ≡ true
                        → commit ≡ false
local-requires-rollback false _ = refl
local-requires-rollback true ()

other-stays-pending : (commit : Bool) → allowed commit other ≡ false
other-stays-pending _ = refl

module Reversible where
  open import Agda.Builtin.Nat using (Nat)
  open import Agda.Builtin.Unit using (⊤)
  open import Agda.Builtin.List using ([]; _∷_)
  open import Agda.Builtin.Sigma using (_,_)
  open import Agda.Builtin.Reflection
    using (Term; TC; bindTC; runSpeculative; inferType; unknown; meta; arg;
           var; unify; def; returnTC; typeError; strErr; termErr; lit; nat)

  macro
    fetch : Term → TC ⊤
    fetch h =
      bindTC (runSpeculative
        (bindTC (inferType unknown) λ where
          t@(meta _ (arg _ (var 0 []) ∷ [])) →
            bindTC (runSpeculative (bindTC (unify t (def (quote Bool) [])) λ _ →
              returnTC (7 , false))) λ n → returnTC (n , false)
          v → typeError (strErr "expected type meta, got " ∷ termErr v ∷ [])))
        (λ n → unify h (lit (nat n)))

  test : Bool → Nat
  test b = fetch

  law : test true ≡ 7
  law = refl
