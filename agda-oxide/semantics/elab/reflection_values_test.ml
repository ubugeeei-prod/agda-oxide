let accepts, rejects = Source_cases.(accepts, rejects)
let header = Metaprograms_sources_test.header

let register it =
  it "should check the sort and indices of a reflected large type" (fun () ->
      let build index =
        header
        ^ {|
open import Agda.Primitive using (Setω)
data Large : ℕ → Setω where
  point : Large 1

built : Large 1
built = unquote λ h →
  bindTC (checkType unknown (def (quote Large) (vArg (lit (nat |}
        ^ index
        ^ {|)) ∷ []))) λ d →
  bindTC (unify d (con (quote point) [])) λ _ →
  unify h d
|}
      in
      accepts (build "1");
      rejects (build "2") "Large 1 !=< Large 2";
      rejects
        (header
       ^ {|
a : ℕ
a = 1
bad : ℕ
bad = unquote λ h → bindTC (checkType unknown (def (quote a) [])) λ _ → unify h (lit (nat 1))
|}
        )
        "is not a sort");
  it "should check a reflected hole type against a supplied sort" (fun () ->
      let source index =
        header
        ^ {|
open import Agda.Primitive using (Setω)
data Large : ℕ → Setω where
  point : Large 1
macro
  build : Term → TC ⊤
  build h =
    bindTC (inferType h) λ goal →
    bindTC (unify (def (quote Large) (vArg (lit (nat |}
        ^ index
        ^ {|)) ∷ [])) goal) λ _ →
    unify h (con (quote point) [])
built = build
check : Large 1
check = built
|}
      in
      accepts (source "1");
      rejects (source "2") "Large 1 !=< Large 2");
  it "should check reflected products over universe levels" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Primitive
vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
family : Term
family = pi (vArg (def (quote Level) [])) (abs "ℓ" (agda-sort (set (var 0 []))))
unquoteDecl F = declarePostulate (vArg F) family
test : (ℓ : Level) → Set ℓ
test = F
|});
  it "should keep unknown reflected sorts outside catchTC recovery" (fun () ->
      rejects ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
z : Nat
z = unquote λ h → catchTC
  (bindTC (inferType unknown) λ t → bindTC (normalise t) λ _ → unify h (lit (nat 0)))
  (unify h (lit (nat 1)))
|}
        "unsupported: the sort of a reflected type: an unsolved metavariable");
  it "should reflect and unquote canonical float literals" (fun () ->
      accepts
        (header
       ^ {|
open import Agda.Builtin.Float
p : quoteTerm 1.25 ≡ lit (float 1.25)
p = refl
f : Float
f = unquote (λ h → unify h (lit (float 1.25)))
q : f ≡ 1.25
q = refl
|}
        ))
