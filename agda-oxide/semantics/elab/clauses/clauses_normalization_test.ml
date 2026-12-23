let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should expose nested record fields before solving a projected equality"
    (fun () ->
      let source left right relation proof =
        Printf.sprintf
          {|{-# OPTIONS --without-K --safe #-}
module test where
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
infixr 5 _×_
_×_ : Set → Set → Set
X × Y = Σ X (λ _ → Y)

module Assoc (A B C : Set) where
  L = (A × B) × C
  R = A × B × C
  rel : L → R → Set
  rel ((a , b) , c) (x , y , z) = (a ≡ x) × (b ≡ y) × (c ≡ z)

  law : {p q : %s} → Σ %s (λ r → %s) → p ≡ q
  law (_ , ((refl , refl , refl) , (refl , refl , refl))) = %s
|}
          left right relation proof
      in
      let forward = source "L" "R" "rel p r × rel q r" in
      accepts ~bare:true (forward "refl");
      accepts ~bare:true (source "R" "L" "rel r p × rel r q" "refl");
      rejects ~bare:true (forward "_") "unsolved metavariable";
      rejects ~bare:true (source "L" "R" "rel p r × rel p r" "refl") "without K");
  it "should keep independent projected fields distinct after record eta"
    (fun () ->
      let source ?(eta = "") goal patterns =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair (A B : Set) : Set where
%s  constructor pair
  field
    first : A
    second : B
open Pair using (first; second)
law : {A B C : Set} {p : Pair A B} {q : Pair A C} → first p ≡ first q → %s
law %s = refl
|}
          eta goal patterns
      in
      let same = "first q ≡ first p" in
      accepts ~bare:true (source same "refl");
      rejects ~bare:true (source "(a : A) → first p ≡ a" "refl a") "!=<";
      rejects ~bare:true
        (source ~eta:"  no-eta-equality\n" same "refl")
        "cannot decide";
      rejects ~bare:true
        (source ("first p ≡ first q → " ^ same) "refl refl")
        "without K")
