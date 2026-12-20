{-# OPTIONS --safe --without-K #-}

module reflection_trials where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Rollback can leave a pair of local domain slots or an argument
-- whose domain was solved. All other obligations must settle.
data Pending : Set where
  none local-pair argument other : Pending

allowed : Bool → Pending → Bool
allowed _     none       = true
allowed false local-pair = true
allowed true  local-pair = false
allowed false argument   = true
allowed true  argument   = false
allowed _     other      = false

local-requires-rollback : (commit : Bool)
                        → allowed commit local-pair ≡ true
                        → commit ≡ false
local-requires-rollback false _ = refl
local-requires-rollback true ()

argument-requires-rollback : (commit : Bool)
                           → allowed commit argument ≡ true
                           → commit ≡ false
argument-requires-rollback false _ = refl
argument-requires-rollback true ()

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

module Argument where
  open import Agda.Builtin.Reflection
    using (Term; TC; bindTC; runSpeculative; unknown; arg; def; checkType;
           unify; returnTC; typeError; lit; nat; arg-info; visible; modality;
           relevant; quantity-ω; withReconstructed; con)
  open import Agda.Builtin.Nat using (Nat)
  open import Agda.Builtin.List using ([]; _∷_)
  open import Agda.Builtin.Sigma using (_,_)
  open import Agda.Builtin.Unit using (⊤)

  id : Nat → Nat
  id n = n
  call : Term → Term
  call x = def (quote id) (arg (arg-info visible (modality relevant quantity-ω)) x ∷ [])
  macro
    probe : Term → TC ⊤
    probe h =
      bindTC (runSpeculative
        (bindTC (checkType unknown unknown) λ x →
         bindTC (checkType (call x) (quoteTerm Nat)) λ _ →
         bindTC (withReconstructed true
           (checkType (con (quote true) []) (quoteTerm Bool))) λ where
         (con (quote true) []) → returnTC (7 , false)
         _ → typeError []))
        (λ n → unify h (lit (nat n)))
  test : Nat
  test = probe
  law : test ≡ 7
  law = refl
