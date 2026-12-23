let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "eta contraction" @@ fun it ->
  it "should contract an inferred path in a generated projection clause"
    (fun () ->
      let generated codomain =
        Printf.sprintf
          {|
{-# OPTIONS --cubical #-}
module test where

open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection using
  (Name; TC; bindTC; quoteTC; defineFun; clause; arg; arg-info; visible;
   modality; relevant; quantity-ω; proj)

record Box (A : Set) : Set where
  field value : A

generate : {A B : Set} → Name → (A → B) → TC ⊤
generate n f = bindTC (quoteTC f) λ t →
  defineFun n (clause []
    (arg (arg-info visible (modality relevant quantity-ω))
      (proj (quote Box.value)) ∷ []) t ∷ [])

module _ {A : Set} {x y : A} (p : x ≡ y) where
  Family : (x ≡ y) → Set
  Family q = PathP (λ i → q i ≡ q i) (λ _ → x) (λ _ → y)

  same : {q : x ≡ y} → Family q → Family q
  same s = s

  result : Box (Family p → %s)
  unquoteDef result = generate result same
|}
          codomain
      in
      accepts ~bare:true (generated "Family p");
      rejects ~bare:true (generated "A") "!=<");
  it "should contract lambdas but not projections of their variable" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Reflection

info : Visibility → ArgInfo
info v = arg-info v (modality relevant quantity-ω)
vArg hArg iArg : {A : Set} → A → Arg A
vArg = arg (info visible)
hArg = arg (info hidden)
iArg = arg (info instance′)

one : Nat → Nat
one x = x
inst : {{x : Nat}} → Nat
inst {{x}} = x

r1 : quoteTerm (λ (p : Σ Nat (λ _ → Nat)) → p .fst) ≡ lam visible (abs "p" (def (quote fst) (hArg unknown ∷ hArg unknown ∷ hArg unknown ∷ hArg unknown ∷ vArg (var 0 []) ∷ [])))
r1 = refl
r2 : quoteTerm (λ (x : Nat) → one x) ≡ def (quote one) []
r2 = refl
r3 : quoteTerm (inst {{1}}) ≡ def (quote inst) (iArg (lit (nat 1)) ∷ [])
r3 = refl
r4 : quoteTerm (λ (g : (Nat → Nat) → Nat → Nat) (x : Nat) → g (λ y → y) x) ≡ lam visible (abs "g" (var 0 (vArg (lam visible (abs "y" (var 0 []))) ∷ [])))
r4 = refl
r5 : quoteTerm (λ (h : Set → Nat → Nat) (x : Nat) → h (Nat → Nat) x) ≡ lam visible (abs "h" (var 0 (vArg (pi (vArg (def (quote Nat) [])) (abs "_" (def (quote Nat) []))) ∷ [])))
r5 = refl
r6 : quoteTerm (λ (h : Set₁ → Nat → Nat) (x : Nat) → h Set x) ≡ lam visible (abs "h" (var 0 (vArg (agda-sort (lit 0)) ∷ [])))
r6 = refl
r7 : quoteTerm (λ (f : Nat → Nat → Nat) (x : Nat) → f x x) ≡ lam visible (abs "f" (lam visible (abs "x" (var 1 (vArg (var 0 []) ∷ vArg (var 0 []) ∷ [])))))
r7 = refl
r8 : quoteTerm (λ (h : (Nat → Nat) → Nat → Nat) (x : Nat) → h (λ y → x) x) ≡ lam visible (abs "h" (lam visible (abs "x" (var 1 (vArg (lam visible (abs "y" (var 1 []))) ∷ vArg (var 0 []) ∷ [])))))
r8 = refl
|})
