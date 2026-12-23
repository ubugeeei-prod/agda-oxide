let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should refine a recursive path from a field to a point constructor"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let cone =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data Cone : Set where
  base : Cone
  contract : (x : Cone) → x ≡p base
copy : Cone → Cone
copy base = base
|}
      in
      accepts ~options (cone ^ "copy (contract x i) = contract (copy x) i\n");
      rejects ~options cone "incomplete pattern matching";
      rejects ~options
        (cone ^ "copy (contract x i) = x\n")
        "x != base at the endpoint i1");
  it "should check a nested line under the coordinates of a square and a line"
    (fun () ->
      let source last =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where

open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data S : Set where
  pt : S
  surf : PathP (λ _ → pt ≡ pt) (λ _ → pt) (λ _ → pt)
data W : Set where
  a b : W
  line : a ≡ b
data P : Set where
  l r : P
  push : W → l ≡ r
f : S → P → Nat
f pt l = zero
f (surf i j) l = zero
f pt r = zero
f (surf i j) r = zero
f pt (push a k) = zero
f (surf i j) (push a k) = zero
f pt (push b k) = zero
f (surf i j) (push b k) = zero
f pt (push (line t) k) = zero
|}
        ^ last ^ "\n"
      in
      let corner rhs = "f (surf i j) (push (line t) k) = " ^ rhs in
      accepts ~bare:true (source (corner "zero"));
      rejects ~bare:true (source (corner "suc zero")) "at the endpoint";
      rejects ~bare:true (source "") "incomplete pattern matching");
  it "should refine the preceding input after a point or line split" (fun () ->
      let source point line square =
        Printf.sprintf
          {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_)
data P : Set where
  z : P
  s : P → P
  link : s z ≡ z

first : P → P → P
first x z = x
first z (link i) = z
first z (s x) = z
first (s x) (s y) = s x
first (s x) (link i) = %s
first (link i) (s y) = %s
%s
|}
          point line square
      in
      let corner value = "first (link i) (link j) = " ^ value in
      let valid = corner "link i" in
      accepts ~bare:true (source "s x" "link i" valid);
      rejects ~bare:true (source "z" "link i" valid) "at the endpoint i1";
      rejects ~bare:true (source "s x" "z" valid) "at the endpoint i0";
      rejects ~bare:true
        (source "s x" "link i" (corner "link j"))
        "at the endpoint i0";
      rejects ~bare:true (source "s x" "link i" "")
        "incomplete pattern matching");
  it "should check the function path and both lines of a refined pair"
    (fun () ->
      let source endpoint corner =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool; true; false)
data S : Set where
  a : S
  loop : a ≡ a
data T : Set where
  pair : S → S → T
f : T → Bool
f x = true
g : T → Bool
g x = |}
        ^ endpoint
        ^ {|
p : f ≡ g
p i (pair a a) = true
p i (pair a (loop j)) = true
p i (pair (loop j) a) = true
|}
        ^ corner
      in
      let square result = "p i (pair (loop j) (loop k)) = " ^ result ^ "\n" in
      accepts ~bare:true (source "true" (square "true"));
      rejects ~bare:true (source "false" (square "true")) "at the endpoint i1";
      rejects ~bare:true (source "true" (square "false")) "at the endpoint i0";
      rejects ~bare:true (source "true" "") "incomplete pattern matching")
