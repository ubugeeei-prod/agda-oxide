let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep the level of a generalized type rigid during projection"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let prefix candidates =
        {|
open import Agda.Primitive using (Level; lsuc; lzero)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Arrow (u : Level) : Set (lsuc u) where
  field Fn : Set u → Set u
open Arrow ⦃ ... ⦄ using (Fn)
private variable
  u : Level
  A : Set u
  P : A → Set u
instance
|}
        ^ candidates
      in
      let source candidates =
        prefix candidates
        ^ {|
law : (f : Fn A) (x : A) → f x ≡ f x
law f x i = f x
|}
      in
      let general =
        "  arrow : ∀ {ℓ} → Arrow ℓ\n  arrow .Arrow.Fn X = X → X\n"
      in
      accepts ~bare:true ~options (source general);
      accepts ~bare:true ~options
        (prefix general
       ^ {|
law : (f : Fn A) (x : A) → P x → f x ≡ f x
law f x p i = f x
|});
      rejects ~bare:true ~options
        (prefix general
       ^ {|
law : (f : Fn A) (x : A) → P (f x) → P (f x)
law f x p = p
|})
        "not a function type";
      rejects ~bare:true ~options
        (source "  arrow : Arrow lzero\n  arrow .Arrow.Fn X = X → X\n")
        "No instance of type Arrow";
      rejects ~bare:true ~options
        (source
           (general ^ "  other : ∀ {ℓ} → Arrow ℓ\n  other .Arrow.Fn X = X\n"))
        "is not a function type")
