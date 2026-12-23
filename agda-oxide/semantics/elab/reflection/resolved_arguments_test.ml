let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "resolved arguments" @@ fun it ->
  it "should replay an opaque instance body only under its checked binder"
    (fun () ->
      let source solution domain value =
        Printf.sprintf
          {|{-# OPTIONS --safe --erased-cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive.Cubical using (I)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _==_)
record Tag (P : I → Set) : Set₁ where
  field val : Nat
instance
  tag : {F : {i : I} → Set} → Tag (λ i → F {i})
  tag .Tag.val = zero
see : Term → Term → TC ⊤
see t@(def (quote tag) (arg _ (lam hidden (abs _ body)) ∷ [])) h = unify h %s
see (meta m _) _ = blockOnMeta m
see _ _ = typeError (strErr "wrong witness" ∷ [])
solve : {P : I → Set} → Tag P → Term → TC ⊤
solve i h = bindTC (quoteTC i) λ t → see t h
app : {P : I → Set} → ⦃ i : Tag P ⦄ → Nat → {@(tactic solve i) k : %s} → Nat
app x {k} = %s
use : zero == zero → Nat
use p = app {λ i → p i ≡ zero} 0
|}
          solution domain value
      in
      accepts ~bare:true (source "t" "Tag P" "Tag.val k");
      let outside = "an instance body outside its binder" in
      rejects ~bare:true (source "body" "Tag P" "Tag.val k") outside;
      rejects ~bare:true
        (source {|(lam visible (abs "n" body))|} "Nat → Set" "x")
        outside);
  it "should unquote a blocked instance argument without exposing its numeral"
    (fun () ->
      let source pattern rhs expected =
        Printf.sprintf
          {|{-# OPTIONS --safe --erased-cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality using (_≡_; refl)
record Tag (n : Nat) : Set where
  field val : Nat
instance
  tag : {n : Nat} → Tag n
  tag {n} .Tag.val = n
see : Term → Term → TC ⊤
see (def (quote tag) (arg _ %s ∷ [])) h = unify h %s
see (meta m _) _ = blockOnMeta m
see _ _ = typeError (strErr "wrong instance" ∷ [])
solve : {n : Nat} → Tag n → Term → TC ⊤
solve i h = bindTC (quoteTC i) λ t → see t h
app : {n : Nat} → ⦃ i : Tag n ⦄ → Nat → {@(tactic solve i) k : Nat} → Nat
app x {k} = k
use : Nat
use = app {suc zero} 0
proof : use ≡ %d
proof = refl
|}
          pattern rhs expected
      in
      accepts ~bare:true (source "t" "t" 1);
      rejects ~bare:true (source "t" "t" 2) "1 ≡ 1 !=< 1 ≡ 2";
      rejects ~bare:true
        (source "(lit (nat 1))" "(lit (nat 1))" 1)
        "withheld reflection")
