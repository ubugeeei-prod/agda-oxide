let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "hole scopes" @@ fun it ->
  it "should recover a checked type under an equivalent local telescope"
    (fun () ->
      let source domain hole =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection
  using (Term; TC; Arg; arg; arg-info; visible; modality; relevant; quantity-ω;
         bindTC; noConstraints; extendContext; checkType; unknown; meta; var; unify; lam;
         abs; inferType; def; pi; typeError; strErr)
ty : Term
ty = def (quote Nat) []
domain : Arg Term
domain = arg (arg-info visible (modality relevant quantity-ω)) ty

macro
  build : Term → TC ⊤
  build h = bindTC (extendContext "x" domain (checkType unknown (quoteTerm (Bool → Nat)))) λ where
    t@(meta m (arg _ (var 0 []) ∷ [])) →
      bindTC (unify h (lam visible (abs "y" t))) λ _ →
      bindTC (extendContext "z" %s (inferType %s)) λ where
        (pi (arg _ (def (quote Bool) [])) (abs _ (def (quote Nat) []))) →
          noConstraints (extendContext "z" domain (unify t (lam visible (abs "b" (var 1 [])))))
        _ → typeError (strErr "wrong type" ∷ [])
    _ → typeError (strErr "wrong spine" ∷ [])
test : Nat → Bool → Nat
test = build
law : test 3 false ≡ 3
law = refl
|}
          domain hole
      in
      accepts ~bare:true (source "domain" "t");
      let reject domain hole =
        rejects ~bare:true (source domain hole)
          "unquoting a metavariable other than the hole of the tactic"
      in
      reject "domain" "(meta m [])";
      reject
        "(arg (arg-info visible (modality relevant quantity-ω)) (def (quote \
         Bool) []))"
        "t")
