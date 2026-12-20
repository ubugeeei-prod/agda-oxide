let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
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
|})
