let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "inferred arguments" @@ fun it ->
  it "should retain the domain and result syntax of a constant lambda's type"
    (fun () ->
      let source name =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module ConstantType where
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; abs; pi; unify; quoteTC; reduce; bindTC; typeError; strErr)

inspect : Term → Term → TC ⊤
inspect (pi (arg _ (def (quote ⊤) [])) (abs _ (def (quote _≡_) (_ ∷ _ ∷ arg _ (def (quote _+_) _) ∷ _ ∷ [])))) h =
  unify h (con (quote tt) [])
inspect _ _ = typeError (strErr "wrong product" ∷ [])

macro
  solve : {A : Set} → A → Term → TC ⊤
  solve {A} _ h = bindTC (quoteTC A) λ t → bindTC (reduce t) λ v → inspect v h

Alias : Set
Alias = ⊤

module _ (assumption : 0 + 48 ≡ 42) where
  test : ⊤
  test = solve (λ (_ : %s) → assumption)
|}
          name
      in
      accepts ~bare:true (source "⊤");
      rejects ~bare:true (source "Alias") "wrong product";
      rejects ~bare:true (source "Nat") "wrong product");
  it "should retain the written product of a direct clause argument" (fun () ->
      let source name =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module ClauseType where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; abs; pi; unify; quoteTC; reduce; bindTC; typeError; strErr)

inspect : Term → Term → TC ⊤
inspect (pi (arg _ (def (quote ⊤) [])) (abs _ (def (quote _≡_) _))) h =
  unify h (con (quote tt) [])
inspect _ _ = typeError (strErr "wrong product" ∷ [])

macro
  solve : {A : Set} → A → Term → TC ⊤
  solve {A} _ h = bindTC (quoteTC A) λ t → bindTC (reduce t) λ v → inspect v h

Alias : Set
Alias = ⊤
test : (%s → 48 ≡ 42) → ⊤
test hyp = solve hyp
|}
          name
      in
      accepts ~bare:true (source "⊤");
      rejects ~bare:true (source "Alias") "wrong product")
