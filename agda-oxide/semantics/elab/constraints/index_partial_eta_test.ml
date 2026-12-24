let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should split an eta record containing its own unchanged projection"
    (fun () ->
      let source directive tail first result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record Pair : Set where
%s  constructor pair
  field
    x : Bool
    y : %s
open Pair
flip : Bool → Bool
flip true = false
flip false = true
align : (r s : Pair) → r ≡ pair (%s) (y s) → %s
align r s refl = refl
|}
          directive tail first result
      in
      let aligned = "y r ≡ y s" in
      let stuck = "cannot decide whether the constructor refl applies" in
      accepts ~bare:true (source "" "Bool" "x r" aligned);
      rejects ~bare:true (source "" "Bool" "x r" "x r ≡ x s") "!=<";
      rejects ~bare:true
        (source "  no-eta-equality\n" "Bool" "x r" aligned)
        stuck;
      rejects ~bare:true (source "  inductive\n" "Pair" "x r" aligned) stuck;
      rejects ~bare:true (source "" "Bool" "flip (x r)" aligned) stuck);
  it "should compare aligned projections with the same section parameters"
    (fun () ->
      let source directive field result =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Equality
record Box (A : Set) : Set where
  field value : A
module Outer (A : Set) ⦃ _ : Box A ⦄ (B : Set) ⦃ _ : Box B ⦄ where
  record Pair : Set where
%s    constructor pair
    field
      x : A
      y : %s
  open Pair
  align : (r s : Pair) → r ≡ pair (x r) (y s) → %s
  align r s refl = refl
|}
          directive field result
      in
      let aligned = "y r ≡ y s" in
      let stuck = "cannot decide whether the constructor refl applies" in
      accepts ~bare:true (source "" "B" aligned);
      rejects ~bare:true (source "" "B" "x r ≡ x s") "!=<";
      rejects ~bare:true
        ("{-# OPTIONS --without-K #-}\n" ^ source "" "B" aligned)
        stuck;
      rejects ~bare:true (source "    inductive\n" "Pair" aligned) stuck;
      rejects ~bare:true (source "    no-eta-equality\n" "B" aligned) stuck);
  it "should infer hidden arguments after a match fixes fields of a record"
    (fun () ->
      let source result body =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
data Vec : Nat → Set where
  [] : Vec zero
  _∷_ : ∀ {n} → Nat → Vec n → Vec (suc n)
data Empty : ∀ {n} → Vec n → Set where
  empty : Empty []
record Setup : Set where
  field
    label : Nat
    size : Nat
    limit : Nat
    items : Vec size
    bound : Nat
module _ (Holds : Nat → Set) (Below : Nat → Nat → Set) (s : Setup)
         (parts : ∀ {x y} → Below x y → Σ (Holds x) λ _ → Holds y)
         (below : ∀ {x} → Holds x → Below x (Setup.limit s)) where
  test : (n : Nat) → Empty (Setup.items s) → Holds n → %s
  test n empty h = %s
|}
          result body
      in
      let first = "let r , _ = parts (below h) in r" in
      let last = "let _ , r = parts (below h) in r" in
      accepts ~bare:true (source "Holds n" first);
      accepts ~bare:true (source "Holds (Setup.limit s)" last);
      rejects ~bare:true (source "Holds (Setup.bound s)" last) "!=<";
      rejects ~bare:true (source "Holds n" last) "!=<")
