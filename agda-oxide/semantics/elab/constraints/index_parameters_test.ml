let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer an earlier parameter after refining the first field"
    (fun () ->
      let source body =
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
data Box : Set where
  box : Nat → Box
data Key : Box → Set where
  key : ∀ {n} → Key (box n)
pattern tag = box _
check : ∀ {n} → Key (box n) → ((p : Σ Box (λ _ → Nat)) → fst p ≡ box n → Nat) → Nat
check {n} k f = f (box n , zero) refl
finish : (n : Nat) → Key (box n) → Nat
finish n k = n
use : (m : Nat) → Key tag → Nat
use m k = check k λ where
  p refl → |}
        ^ body ^ "\n"
      in
      accepts ~bare:true (source "finish m k");
      rejects ~bare:true (source "zero") "unsolved metavariable";
      rejects ~bare:true (source "finish (snd p) k") "unsolved metavariable";
      rejects ~bare:true (source "finish zero (key {suc zero})") "!=<");
  it "should block a constructor parameter that can capture the pair" (fun () ->
      rejects ~bare:true
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; fst)
data Box : Set where
  box : Nat → Box
pattern tag = box _
use : (p : Σ Box (λ _ → Nat)) → fst p ≡ tag → fst p ≡ box zero
use p refl = refl
|}
        "cannot decide whether the constructor refl applies")
