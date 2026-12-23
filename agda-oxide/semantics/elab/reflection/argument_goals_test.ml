let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "argument goals" @@ fun it ->
  it "should substitute a pair's first argument in the reflected path goal"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source first =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
v : Term → Arg Term
v = arg (arg-info visible (modality relevant quantity-ω))
inspect : Term → Term → TC ⊤
inspect h (def (quote _≡_) (_ ∷ _ ∷ arg _ (def (quote _+_) (arg _ (var 0 []) ∷ arg _ (lit (nat 2)) ∷ [])) ∷ _ ∷ [])) =
  unify h (lam visible (abs "i" (def (quote _+_) (v (var 1 []) ∷ v (lit (nat 2)) ∷ []))))
inspect _ _ = typeError (strErr "unexpected boundary" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote _+_ ∷ [])
    (bindTC (inferType h) (inspect h))
Pair : Nat → Set
Pair n = Σ Nat (λ k → n + k ≡ n + k)
result : (n : Nat) → Pair n
result n = %d , solve
|}
          first
      in
      accepts ~options ~bare:true (source 2);
      rejects ~options ~bare:true (source 3) "unexpected boundary");
  it "should preserve both endpoints when checking an excluded sum in a path"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
P = PathP
Eq : (A : Set) → A → A → Set
Eq A x y = P (λ _ → A) x y
v : Term → Arg Term
v = arg (arg-info visible (modality relevant quantity-ω))
inspect : Term → Term → TC ⊤
inspect h t@(def (quote PathP) (_ ∷ _ ∷ arg _ x ∷ arg _ y ∷ [])) =
  bindTC (unify t (def (quote Eq) (v (def (quote Nat) []) ∷ v x ∷ v %s ∷ [])))
    λ _ → noConstraints (unify h (lam visible (abs "i" x)))
inspect _ _ = typeError (strErr "unexpected path" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote _+_ ∷ quote _*_ ∷ [])
    (bindTC (inferType h) λ t → bindTC (reduce t) (inspect h))
example : 1 + 2 ≡ 1 + 2
example = solve
|}
          endpoint
      in
      accepts ~options ~bare:true (source "y");
      rejects ~options ~bare:true (source "(lit (nat 3))")
        "restricted definition reduction outside a fresh goal")
