let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should inherit endpoints of a relation projected through a record"
    (fun () ->
      let source proof =
        {|{-# OPTIONS --hidden-argument-puns #-}
module Test where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Primitive using (Level)
record Relation : Set₁ where
  no-eta-equality
  field R : {A : Set} → A → A → Set
record Theory : Set₁ where
  no-eta-equality
  field rel : Relation
private
  variable
    a : Level
    A : Set a
    eq : A
module M (t : Theory) where
  open Relation (Theory.rel t)
  postulate
    use : {x y : Bool} → R x y → Bool
    lemma : {x y : Bool} (e : R x y) → use e ≡ use e
  test : (a b : Bool) → use eq ≡ use eq
  test {eq} a b = |}
        ^ proof
      in
      accepts ~bare:true (source "lemma eq");
      rejects ~bare:true (source "lemma {x = true} eq") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should inherit a projected carrier outside the law's local binder"
    (fun () ->
      let source arguments =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
private variable
  A B : Set
  x : A
record Mod : Set₁ where
  field F : Set → Set
module D (M : Mod) where
  open Mod M
  postulate
    op : {A B : Set} → F A → B → F A
  opaque
    law : {y : B} → op x y ≡ op x y
    law = refl
  use : (A B : Set) (x : F A) (y : B) → op x y ≡ op x y
  use A B x y = law %s {x} {y}
|}
          arguments
      in
      accepts ~bare:true (source "{B} {A}");
      rejects ~bare:true (source "{A} {B}") "M .F A !=< M .F B");
  it "should delay a carrier's implicit level through instance projection"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical --erasure --postfix-projections #-}\n"
      in
      let source domain level =
        Printf.sprintf
          {|open import Agda.Primitive using (Level; Setω; lsuc)
open import Agda.Builtin.Sigma using (Σ; fst)
record Underlying {ℓ} (T : Set ℓ) : Setω where
  field
    level : Level
    carrier : T → Set level
open Underlying ⦃ ... ⦄ using (level; carrier)

private variable
  a b : Level
  A : Set a
  B : %s → Set b

instance
  atType : Underlying (Set a)
  atType {a} .level = a
  atType .carrier x = x
  underlying : ⦃ ua : Underlying A ⦄ → Underlying (Σ (carrier A) B)
  underlying ⦃ ua ⦄ .level = %s
  underlying .carrier x = carrier (x .fst)
|}
          domain level
      in
      accepts ~options ~bare:true (source "A" "ua .level");
      rejects ~options ~bare:true
        (source "Set b" "ua .level")
        "unsolved constraint";
      rejects ~options ~bare:true (source "A" "lsuc (ua .level)") "!=< lsuc")
