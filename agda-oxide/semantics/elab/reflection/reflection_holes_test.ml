let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should preserve hidden variable arguments of local holes" (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Equality using (_≡_; refl)
ty : Term
ty = def (quote Nat) []
argTy : Arg Term
argTy = arg (arg-info hidden (modality relevant quantity-ω)) ty
macro
  build : Term → TC ⊤
  build h = bindTC (extendContext "x" argTy (checkType unknown ty)) λ where
    t@(meta _ (arg (arg-info hidden _) (var 0 []) ∷ [])) →
      bindTC (extendContext "z" argTy (unify t (var 0 []))) λ _ → unify h (lit (nat 3))
    _ → typeError (strErr "wrong spine" ∷ [])
test : Nat
test = build
law : test ≡ 3
law = refl
|});
  it "should reject a pending binder domain inside noConstraints" (fun () ->
      rejects ~bare:true
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
answer : Nat
answer = unquote λ h → bindTC
  (noConstraints (extendContext "z"
    (arg (arg-info visible (modality relevant quantity-ω)) unknown)
    (unify (lit (nat 1)) (lit (nat 1)))))
  (λ _ → unify h (lit (nat 4)))
|}
        "noConstraints with pending obligations")
