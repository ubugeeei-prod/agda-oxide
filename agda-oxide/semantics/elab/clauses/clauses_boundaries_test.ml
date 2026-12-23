let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer the path body before specializing its integer index"
    (fun () ->
      let source left right =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.Cubical.Path using (_≡_)

data Line : Set where
  point : Nat → Line
  join : (p q : Line) → p ≡ q

F : Int → Set
F (pos zero) = Int
F (pos (suc m)) = Nat
F (negsuc m) = Nat

module Test (connect : {m : Int} → (x y : F m) → x ≡ y) where
  map : (m : Int) → Line → F m
  map (pos zero) (point n) = pos n
  map (pos (suc m)) (point n) = n
  map (negsuc m) (point n) = n
  map m (join p q i) = connect (map m %s) (map m %s) i
|}
          left right
      in
      accepts ~bare:true (source "p" "q");
      rejects ~bare:true (source "p" "p") "at the endpoint i1";
      rejects ~bare:true (source "q" "q") "at the endpoint i0");
  it "should compare partial arguments only on the endpoint face" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source extension point =
        {|open import Agda.Primitive.Cubical using (I; i0; Partial)
open import Agda.Builtin.Cubical.Sub using (Sub; primSubOut)
open import Agda.Builtin.Cubical.Path using (_≡_)
law : {A : Set} (x y : A) (ex ey : (i : I) (p : Partial i A) → Sub A i p)
    → primSubOut (ex i0 (λ _ → y)) ≡ x
law x y ex ey i = primSubOut (|}
        ^ extension ^ " i (λ _ → " ^ point ^ "))\n"
      in
      accepts ~bare:true ~options (source "ex" "x");
      rejects ~bare:true ~options (source "ey" "x") "at the endpoint i0";
      rejects ~bare:true ~options (source "ex" "y") "at the endpoint i1")
