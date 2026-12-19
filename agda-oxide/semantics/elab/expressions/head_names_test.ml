let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head names" @@ fun it ->
  it "should search for the instance parameters of a postfix field" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source global local category =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path using (_≡_)
record R : Set₁ where
  field
    Ob : Set
    Hom : Ob → Ob → Set
    id : ∀ {x} → Hom x x
open R
record K {T : Set} (F : T → T → Set) : Set where
  field k : {x : T} → F x x
%skey : {C : R} → K (Hom C)
%skey {C} .K.k = id C
record Arrow {T : Set} (F : T → T → Set) ⦃ i : K F ⦄ (a b : T) : Set where
  no-eta-equality
  field to : F a b
open Arrow
postulate
  f : {C : R} {a b : Ob C} → a ≡ b → Arrow (Hom C) ⦃ key {C} ⦄ a b
module _ (C : R) where
%s  test : {a b : Ob C} (p : a ≡ b) → Hom C a b
  test p = f %sp .to
|}
          (if global then "instance\n  " else "")
          (if global then "  " else "")
          local category
      in
      let local = "  instance\n    local : K (Hom C)\n    local = key {C}\n" in
      accepts ~bare:true ~options (source false local "");
      accepts ~bare:true ~options (source false local "{C} ");
      rejects ~bare:true ~options (source false "" "{C} ") "No instance of type";
      rejects ~bare:true ~options (source true local "")
        "Resolve instance argument");
  it "should resolve a shadowing argument before the global definition"
    (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat; zero)

key : Nat
key = zero

read : Bool → %s
read key = key
|}
          result
      in
      accepts ~bare:true (source "Bool");
      rejects ~bare:true (source "Nat") "!=<")
