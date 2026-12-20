{-# OPTIONS --safe --without-K #-}

module reflection_domains where

open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; inferType; pi; arg; def; abs; getContext; unify;
         lit; nat; typeError; strErr; agda-sort; con; var; getDefinition; function; clause)

macro
  inspect : Term → Term → TC ⊤
  inspect t h = bindTC (inferType t) λ where
    (pi (arg _ (def (quote Bool) [])) (abs _ (def (quote Nat) []))) →
      bindTC getContext λ where
        ((_ , arg _ (def (quote Bool) [])) ∷
         (_ , arg _ (pi (arg _ (def (quote Bool) [])) (abs _ (def (quote Nat) [])))) ∷ []) →
           unify h (lit (nat 1))
        _ → typeError (strErr "wrong context" ∷ [])
    _ → typeError (strErr "wrong variable" ∷ [])

sample : (Bool → Nat) → Bool → Nat
sample f b = inspect f

witness : sample (λ _ → 0) Agda.Builtin.Bool.true ≡ 1
witness = refl

module Closed where
  macro
    infer : Term → TC ⊤
    infer h = bindTC (inferType (quoteTerm (Bool → Nat))) λ where
      (agda-sort (lit 0)) → bindTC (inferType (def (quote Bool) [])) λ where
        (agda-sort (lit 0)) → bindTC (inferType (con (quote Agda.Builtin.Bool.true) [])) λ where
          (def (quote Bool) []) → bindTC (inferType (quoteTerm (1 + 1))) λ where
            (def (quote Nat) []) → unify h (lit (nat 1))
            _ → typeError (strErr "wrong application" ∷ [])
          _ → typeError (strErr "wrong constructor" ∷ [])
        _ → typeError (strErr "wrong data sort" ∷ [])
      _ → typeError (strErr "wrong function sort" ∷ [])

  value : Nat
  value = infer
  proof : value ≡ 1
  proof = refl

data Key (i : Nat) : Set where
  key : Key i

identity : (A : Set) → A → A
identity A a = a

macro
  expect : Term → Term → TC ⊤
  expect t h = bindTC (inferType h) λ where
    (pi (arg _ (def (quote Key) (arg _ (var 0 []) ∷ []))) _) →
      bindTC (inferType t) λ where
        (pi (arg _ (def (quote Key) (arg _ (var 0 []) ∷ [])))
            (abs _ (def (quote Key) (arg _ (var 1 []) ∷ [])))) → unify h t
        _ → typeError (strErr "wrong tail" ∷ [])
    _ → typeError (strErr "wrong goal" ∷ [])

module Example (k : Nat) where
  test : (i : Nat) → Key i → Key i
  test i = expect (identity (Key i))
  law : test k key ≡ key
  law = refl

record Record : Set where
  field value : Nat
  read = value

macro
  inspectField : Term → TC ⊤
  inspectField h = bindTC (getDefinition (quote Record.read)) λ where
    (function (clause ((_ , arg _ (def (quote Record) [])) ∷ [])
                      (arg _ (var 0) ∷ [])
                      (def (quote Record.value) (arg _ (var 0 []) ∷ [])) ∷ [])) →
       unify h (lit (nat 1))
    _ → typeError (strErr "wrong clause" ∷ [])

observed : Nat
observed = inspectField

clause-witness : observed ≡ 1
clause-witness = refl
