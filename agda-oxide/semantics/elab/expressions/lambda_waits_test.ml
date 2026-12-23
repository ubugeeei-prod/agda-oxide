let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should learn an absurd lambda's domain from a later operand" (fun () ->
      let source last =
        {|open import Agda.Builtin.Nat using (Nat; zero; suc)
data Fin : Nat → Set where
  here : {n : Nat} → Fin (suc n)
data At (n : Nat) : Set where
  at : At n
data Empty : Set where
use : {n : Nat} → (Fin n → Empty) → At n → Nat
use _ _ = zero
test : Nat
test = use (λ ()) (at {|}
        ^ last ^ "})\n"
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "suc zero") "here");
  it "should decide whether a local is a square before applying it twice"
    (fun () ->
      let source type_ =
        {|{-# OPTIONS --safe --erased-cubical #-}
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat)
flip : {A : Set} {x : A} → (p : _≡_ {A = x ≡ x} (λ _ → x) (λ _ → x)) →
  _≡_ {A = x ≡ x} (λ _ → x) (λ _ → x)
flip h = λ i j → h j i
test : (n : |}
        ^ type_
        ^ {|) → _≡_ {A = n ≡ n} (λ _ → n) (λ _ → n)
test n = flip (λ i j → n)
|}
      in
      accepts ~bare:true (source "Nat"))
