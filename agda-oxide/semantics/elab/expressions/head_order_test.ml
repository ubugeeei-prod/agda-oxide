let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head order" @@ fun it ->
  it "should infer the path carrier after checking a dependent index" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source carrier index proof =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_)
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
is : Nat → Set → Set
is 0 A = Σ A (λ p → (q : A) → p ≡ q)
is _ A = A
record H (n : Nat) (A : Set) : Set where
  no-eta-equality
  field get : A
wrap : {A : Set} → (n : Nat) → is n A → {k : Nat} → H (n + k) A
wrap 0 (p , _) .H.get = p
wrap (Agda.Builtin.Nat.suc _) p .H.get = p
f : {x y : %s} → H 0 (x ≡ y)
f = wrap %d (refl , λ _ → %s)
|}
          carrier index proof
      in
      accepts ~bare:true ~options (source "⊤" 0 "refl");
      rejects ~bare:true ~options (source "Nat" 0 "refl") "!=<";
      rejects ~bare:true ~options (source "⊤" 1 "refl") "!=<";
      rejects ~bare:true ~options (source "⊤" 0 "tt") "!=<";
      rejects ~bare:true ~options (source "⊤" 0 "_") "unsolved metavariable");
  it "should use the result of composition to select the constructor" (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat)

data L : Set where
  pack : Nat → L

data R : Set where
  pack : Bool → R

compose : {A B C : Set} → (B → C) → (A → B) → A → C
compose f g x = f (g x)

make : (Nat → Nat) → Nat → %s
make g = compose pack g
|}
          result
      in
      accepts ~bare:true (source "L");
      rejects ~bare:true (source "R") "!=<")
