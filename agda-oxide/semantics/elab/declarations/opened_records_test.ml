let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it
    "should check opened fields indexed by a record builder under local binders"
    (fun () ->
      let source recursion target =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Box : Set where
  constructor box
  field n : Nat
make : Level → Box
make _ = box zero
record R (p : Box) : Set where
  field at : (x : Nat) → x ≡ Box.n p
record T (ℓ : Level) : Set where
  inductive
  field r : R (make ℓ)
%s
  open R r using (at)
  field test : at zero ≡ at zero
  example : zero ≡ %s
  example = at zero
|}
          recursion target
      in
      accepts ~bare:true (source "" "zero");
      rejects ~bare:true (source "" "suc zero") "0 ≡ 0 !=< 0 ≡ 1";
      rejects ~bare:true
        (source "  field negative : T ℓ → Nat\n" "zero")
        "not strictly positive")
