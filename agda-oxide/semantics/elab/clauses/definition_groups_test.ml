let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should settle implicit carriers after the dependent path fields"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let line carrier element =
        {|
record Point : Set₁ where
  constructor point
  field
    Carrier : Set
    elem : Carrier
open Point
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
choose : {X : Set} → Set
choose {X} = |}
        ^ carrier
        ^ {|
p : point Bool true ≡p point Bool true
p i .Carrier = choose
p i .elem = |}
        ^ element ^ "\n"
      in
      accepts ~options (line "X" "true");
      rejects ~options (line "X" "false") "at the endpoint i0";
      rejects ~options (line "Bool" "true") "unsolved metavariable");
  it "should check each mixed projection's where block in its own scope"
    (fun () ->
      let source ?(first = "m = n") ?(second = "n") ?(recursive = "f n")
          ?(result = "3") () =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

record Pair (A B : Set) : Set where
  constructor pair
  field left : A
        right : B
open Pair using (left; right)

f : Nat → Pair Nat (Pair Nat Nat)
left (f (suc n)) = m
  where
  %s
left (right (f (suc n))) = %s
right (right (f (suc n))) = suc (right (right m))
  where
  m = %s
f zero with zero
... | _ = pair 0 (pair 0 0)

ok : f 3 ≡ pair 2 (pair 2 %s)
ok = refl
|}
          first second recursive result
      in
      accepts ~bare:true (source ());
      rejects ~bare:true (source ~result:"4" ()) "!=<";
      rejects ~bare:true (source ~second:"m" ()) "not in scope: m";
      rejects ~bare:true
        (source ~first:"m = n\n  n = 1" ())
        "duplicate definition of n";
      rejects ~bare:true
        (source ~first:"m = n\n  z : Nat\n  z = Pair" ())
        "!=< Nat";
      rejects ~bare:true (source ~recursive:"n" ()) "Nat !=< Pair";
      rejects ~bare:true
        (source ~recursive:"f (suc n)" ())
        "termination checking failed")
