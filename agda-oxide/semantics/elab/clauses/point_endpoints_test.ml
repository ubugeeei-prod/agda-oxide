let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should apply checked point clauses at a function-valued path endpoint"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source unit rhs =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data D : Set where
  unit : D
  pair : D → D → D
  right : (a : D) → pair a unit ≡ a

plus : Nat → Nat → Nat
plus m zero = %s
plus m (suc n) = suc (plus m n)

f : D → Nat → Nat
f unit _ = zero
f (pair a b) n = plus (f a n) (f b n)
f (right a i) %s
|}
          unit rhs
      in
      accepts ~bare:true ~options (source "m" "= f a");
      accepts ~bare:true ~options (source "m" "n = f a n");
      accepts ~bare:true ~options (source "m" "= λ n → f a n");
      rejects ~bare:true ~options (source "m" "= f unit") "at the endpoint";
      rejects ~bare:true ~options (source "suc m" "= f a") "at the endpoint i0");
  it "should compare the inverse point beneath an unapplied path composition"
    (fun () ->
      let source inverse =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using () renaming (primINeg to ~_)
data D : Set where
  unit : D
  pair : D → D → D
  inv : D → D
  cancel : (g : D) → pair g (inv g) ≡ unit
module Test (A : Set) (a : A) where
  refl : a ≡ a
  refl i = a
  sym : a ≡ a → a ≡ a
  sym p i = p (~ i)
  _∙_ : a ≡ a → a ≡ a → a ≡ a
  (p ∙ q) i = q i

  module _ (rCancel : (p : a ≡ a) → (p ∙ sym p) ≡ refl) where
    f : D → a ≡ a
    f unit = refl
    f (pair x y) = f x ∙ f y
    f (inv g) = %s
    f (cancel g i) = rCancel (f g) i
|}
          inverse
      in
      accepts ~bare:true (source "sym (f g)");
      rejects ~bare:true (source "f g") "at the endpoint i0")
