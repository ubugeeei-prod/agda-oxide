let accepts, rejects = Source_cases.(accepts, rejects)
let options = "{-# OPTIONS --cubical #-}\n"

let shared =
  {|module test where
open import Agda.Primitive.Cubical using (I; i0; i1; primHComp; isOneEmpty)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Cubical.Sub using (inS)
  renaming (Sub to _[_↦_])
open import Agda.Builtin.Nat using (Nat; zero; suc)
|}

let register it =
  it "should check a composition at the carrier of the result" (fun () ->
      accepts ~bare:true ~options
        (shared
       ^ {|test : Nat → Nat
test n = primHComp {φ = i0} (λ i → isOneEmpty) n
|}
        ));
  it "should check a path at the carrier of the extension type" (fun () ->
      accepts ~bare:true ~options
        (shared
       ^ {|test : (n : Nat) → (n ≡ n) [ i0 ↦ isOneEmpty ]
test n = inS (λ i → n)
|}
        );
      rejects ~bare:true ~options
        (shared
       ^ {|test : (n : Nat) → (n ≡ suc n) [ i0 ↦ isOneEmpty ]
test n = inS (λ i → n)
|}
        )
        "n != suc n of type Nat")
