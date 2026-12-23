let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should expose a completed polymorphic method only by projection"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Package : Set₁ where
  no-eta-equality
  constructor pack
  field
    Carrier : Set
    run : {A : Set} → Carrier → A → A
{-# INLINE pack #-}
identity : {A : Set} → Nat → A → A
identity n x = x
value : Package
value = pack Nat identity
example : Package.run value zero (suc zero) ≡ suc zero
example = refl
|}
      in
      accepts ~bare:true source;
      rejects ~bare:true
        (source ^ "wrong : value ≡ pack Nat identity\nwrong = refl\n")
        "!=";
      rejects ~bare:true ~options:"{-# OPTIONS --exact-split -Werror #-}\n"
        source "[InlineNoExactSplit]");
  it "should keep a mutually recursive method in the termination group"
    (fun () ->
      rejects ~bare:true
        {|
open import Agda.Builtin.Nat using (Nat)
record Box : Set where
  no-eta-equality
  constructor box
  field get : Nat
{-# INLINE box #-}
mutual
  loop : Nat
  value : Box
  loop = Box.get value
  value = box loop
|}
        "copattern translation of an inline non-eta record constructor")
