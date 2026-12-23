let accepts, rejects = Source_cases.(accepts, rejects)
let options = "{-# OPTIONS --guardedness #-}\n"

let shared =
  {|module test where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
infix 1000 ♯_
postulate
  ∞ : ∀ {a : Level} (A : Set a) → Set a
  ♯_ : ∀ {a : Level} {A : Set a} → A → ∞ A
  ♭ : ∀ {a : Level} {A : Set a} → ∞ A → A
{-# BUILTIN INFINITY ∞ #-}
{-# BUILTIN SHARP ♯_ #-}
{-# BUILTIN FLAT ♭ #-}
|}

let register it =
  it "should force a suspension to the written term" (fun () ->
      accepts ~bare:true ~options
        (shared ^ {|test : (n : Nat) → ♭ (♯ suc n) ≡ suc n
test n = refl
|}));
  it "should guard a corecursive definition" (fun () ->
      accepts ~bare:true ~options
        (shared
       ^ {|data Stream : Set where
  _∷_ : Nat → ∞ Stream → Stream
from : Nat → Stream
from n = n ∷ ♯ from (suc n)
|}
        ));
  it "should check the suspended term at the content of the type" (fun () ->
      rejects (shared ^ "test : ∞ Nat\ntest = ♯ refl\n") "!=< Nat")
