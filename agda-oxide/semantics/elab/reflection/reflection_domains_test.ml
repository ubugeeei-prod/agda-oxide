let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep the arguments of a projected relation on a module parameter"
    (fun () ->
      let source inspect lhs =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module AppliedField where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; arg; bindTC; inferType; reduce; unify; typeError; strErr; quoteTC)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)

record Rel : Set₁ where
  field R : Nat → Nat → Set

module _ (r : Rel) (proof : Rel.R r (1 + 2) 3) where
  inspect : Term → Term → TC ⊤
  inspect (def (quote Rel.R)
    (_ ∷ arg _ (def (quote _+_) _) ∷ arg _ (lit (nat 3)) ∷ [])) h =
    bindTC (quoteTC proof) (unify h)
  inspect _ _ = typeError (strErr "wrong arguments" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → %s

  test : Rel.R r %s 3
  test = solve
|}
          inspect lhs
      in
      List.iter
        (fun inspect ->
          accepts ~bare:true (source inspect "(1 + 2)");
          rejects ~bare:true (source inspect "3") "wrong arguments")
        [ "inspect t h"; "bindTC (reduce t) λ v → inspect v h" ]);
  it "should reflect a direct function domain for inferType and getContext"
    (fun () ->
      let source argument outer =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection

macro
  inspect : Term → Term → TC ⊤
  inspect t h = bindTC (inferType t) λ where
    (pi (arg _ (def (quote %s) [])) (abs _ (def (quote Nat) []))) →
      bindTC getContext λ where
        ((_ , arg _ (def (quote %s) [])) ∷
         (_ , arg _ (pi (arg _ (def (quote Bool) [])) (abs _ (def (quote Nat) [])))) ∷ []) →
           unify h (lit (nat 1))
        _ → typeError (strErr "wrong context" ∷ [])
    _ → typeError (strErr "wrong variable" ∷ [])

sample : (Bool → Nat) → Bool → Nat
sample f b = inspect f
|}
          argument outer
      in
      accepts ~bare:true (source "Bool" "Bool");
      rejects ~bare:true (source "Nat" "Bool") "wrong variable";
      rejects ~bare:true (source "Bool" "Nat") "wrong context");
  it "should infer the sorts and results of closed reflected expressions"
    (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection

macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType (quoteTerm (Bool → Nat))) λ where
    (agda-sort (lit 0)) → bindTC (inferType (def (quote Bool) [])) λ where
      (agda-sort (lit 0)) → bindTC (inferType (con (quote true) [])) λ where
        (def (quote Bool) []) → bindTC (inferType (quoteTerm (1 + 1))) λ where
          (def (quote Nat) []) → unify h (lit (nat 1))
          _ → typeError (strErr "wrong application" ∷ [])
        _ → typeError (strErr "wrong constructor" ∷ [])
      _ → typeError (strErr "wrong data sort" ∷ [])
    _ → typeError (strErr "wrong function sort" ∷ [])

sample : Nat
sample = inspect
witness : sample ≡ 1
witness = refl
|});
  it "should shift the arguments of a dependent product under its binder"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; inferType; pi; arg; abs; def; var; unify; typeError; strErr)
open import Agda.Builtin.Equality using (_≡_; refl)

data Key (i : Nat) : Set where
  key : Key i

identity : (A : Set) → A → A
identity A a = a

macro
  inspect : Term → Term → TC ⊤
  inspect t h = bindTC (inferType h) λ where
    (pi (arg _ (def (quote Key) (arg _ (var 0 []) ∷ []))) _) →
      bindTC (inferType t) λ where
        (pi (arg _ (def (quote Key) (arg _ (var 0 []) ∷ [])))
            (abs _ (def (quote Key) (arg _ (var %d []) ∷ [])))) → unify h t
        _ → typeError (strErr "wrong tail" ∷ [])
    _ → typeError (strErr "wrong goal" ∷ [])

module Example (k : Nat) where
  test : (i : Nat) → Key i → Key i
  test i = inspect (identity (Key i))
  law : test k key ≡ key
  law = refl
|}
          index
      in
      accepts ~bare:true (source 1);
      rejects ~bare:true (source 0) "wrong tail");
  it "should expose an unsplit projection clause with its module parameter"
    (fun () ->
      let source field =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Equality using (_≡_; refl)

record Record : Set where
  field value other : Nat
  read = value

macro
  inspectField : Term → TC ⊤
  inspectField h = bindTC (getDefinition (quote Record.read)) λ where
    (function (clause ((_ , arg _ (def (quote Record) [])) ∷ [])
                      (arg _ (var 0) ∷ [])
                      (def (quote Record.%s) (arg _ (var 0 []) ∷ [])) ∷ [])) →
       unify h (lit (nat 1))
    _ → typeError (strErr "wrong clause" ∷ [])

observed : Nat
observed = inspectField

clause-witness : observed ≡ 1
clause-witness = refl
|}
          field
      in
      accepts ~bare:true (source "value");
      rejects ~bare:true (source "other") "wrong clause")
