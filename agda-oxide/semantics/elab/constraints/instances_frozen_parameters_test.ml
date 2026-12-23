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
  R : A → A → Set u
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
      accepts ~bare:true ~options
        (prefix general
       ^ {|
law : (f : Fn A) (x : A) → R x x → f x ≡ f x
law f x p i = f x
|});
      rejects ~bare:true ~options
        (prefix general
       ^ {|
law : (f : Fn A) (x : A) → R (f x) (f x) → R (f x) (f x)
law f x p = p
|}
        )
        "not a function type";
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
        "is not a function type");
  it "should resolve a function action through a generalized record projection"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source receiver =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
open import Agda.Primitive
data Mode : Set where
  plain other : Mode
Fun : Mode → Set → Set → Set
Fun plain A B = A → B
Fun other A B = B
record Action (m : Mode) (A B C : Set) : Set where
  field act : A → Fun m B C
open Action ⦃ ... ⦄
record Obj : Set₁ where
  no-eta-equality
  field carrier : Set
open Obj
record Notation (A : Set₁) : Set₁ where
  field Hom : A → A → Set
open Notation ⦃ ... ⦄
record Map (P Q : Obj) : Set where
  no-eta-equality
  field run : carrier P → carrier Q
private variable P Q : Obj
postulate fixed : Obj
instance
  maps : Notation Obj
  maps .Notation.Hom = Map
  app : Action plain (Hom %s Q) (carrier %s) (carrier Q)
  app .Action.act = Map.run
postulate
  R : {A : Set} → A → Set
  test : (x : carrier P) → Σ (Hom P Q) (λ f → R {carrier Q} (act f x))
|}
          receiver receiver
      in
      accepts ~bare:true ~options (source "P");
      rejects ~bare:true ~options (source "fixed") "No instance of type Action")
