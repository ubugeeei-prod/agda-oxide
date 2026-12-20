{-# OPTIONS --safe --without-K #-}

module reflection_trials where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Only rollback can leave an unused domain pair, an argument with a
-- solved type or the shared variable in a successful index comparison.
data Pending : Set where
  none local-pair argument shared-index other : Pending

allowed : Bool → Pending → Bool
allowed _     none       = true
allowed false local-pair = true
allowed true  local-pair = false
allowed false argument   = true
allowed true  argument   = false
allowed false shared-index = true
allowed true  shared-index = false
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

index-requires-rollback : (commit : Bool)
                        → allowed commit shared-index ≡ true
                        → commit ≡ false
index-requires-rollback false _ = refl
index-requires-rollback true ()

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

module Compatibility where
  open import Agda.Builtin.Reflection
    using (Term; TC; Arg; bindTC; catchTC; runSpeculative; unknown; arg;
           def; con; unify; returnTC; arg-info; visible; modality; relevant;
           quantity-ω)
  open import Agda.Builtin.Nat using (Nat; suc)
  open import Agda.Builtin.List using ([]; _∷_)
  open import Agda.Builtin.Sigma using (_,_)
  open import Agda.Builtin.Unit using (⊤)

  data F : Nat → Set where
    here : ∀ {n} → F (suc n)
  vis : Term → Arg Term
  vis = arg (arg-info visible (modality relevant quantity-ω))
  index : Term → Term
  index t = def (quote F) (vis t ∷ [])
  left right : Term
  left = index (con (quote suc) (vis unknown ∷ []))
  right = left
  macro
    inspect : Term → TC ⊤
    inspect h = bindTC (runSpeculative
      (catchTC (bindTC (unify left right) λ _ → returnTC (true , false))
               (returnTC (false , false)))) λ where
      true → unify h (con (quote true) [])
      false → unify h (con (quote false) [])
  answer : Bool
  answer = inspect
  law : answer ≡ true
  law = refl
