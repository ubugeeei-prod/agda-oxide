let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  Test.describe "instances" @@ fun it ->
  it "should check projected function types at a rigid written level" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source instances =
        {|open import Agda.Primitive using (Level; lsuc; lzero)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Arrow (u : Level) : Set (lsuc u) where
  field Fn : Set u → Set u
open Arrow ⦃ ... ⦄ using (Fn)
private variable u : Level
instance
|}
        ^ instances
        ^ {|law : {A : Set u} (f : Fn A) (x : A) → f x ≡ f x
law f x i = f x
|}
      in
      let polymorphic =
        {|  arrow : ∀ {ℓ} → Arrow ℓ
  arrow .Arrow.Fn A = A → A
|}
      in
      accepts ~bare:true ~options (source polymorphic);
      rejects ~bare:true ~options
        (source "  arrow : Arrow lzero\n  arrow .Arrow.Fn A = A → A\n")
        "No instance of type Arrow u";
      rejects ~bare:true ~options
        (source
           (polymorphic ^ "  other : ∀ {ℓ} → Arrow ℓ\n  other .Arrow.Fn A = A\n"))
        "is not a function type");
  it "should recover both levels of an instance for a function carrier"
    (fun () ->
      let source instances =
        {|open import Agda.Primitive using (Level)
data Bit : Set where yes no : Bit
record Arrow {a} (A : Set a) : Set a where
  field
    app : A → A
    tag : Bit
open Arrow ⦃ ... ⦄ using (app)
instance
|}
        ^ instances
        ^ {|variable
  a b : Level
  X : Set a
use : (f : X → Set b) → (x : X) → app f x → f x
use f x y = y
|}
      in
      let point =
        {|  point : ∀ {a b} {A : Set a} {B : Set b} → Arrow (A → B)
  point .Arrow.app f = f
  point .Arrow.tag = yes
|}
      in
      let same =
        {|  point : ∀ {a} {A B : Set a} → Arrow (A → B)
  point .Arrow.app f = f
  point .Arrow.tag = yes
|}
      in
      let other =
        {|  other : ∀ {a b} {A : Set a} {B : Set b} → Arrow (A → B)
  other .Arrow.app f = f
  other .Arrow.tag = no
|}
      in
      accepts ~bare:true (source point);
      accepts ~bare:true (source (same ^ other));
      rejects ~bare:true (source same) "No instance of type Arrow";
      rejects ~bare:true (source (point ^ other)) "Resolve instance argument");
  it "should compare a class relation at its function type" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source relation other =
        {|open import Agda.Builtin.Cubical.Path using (_≡_)
data Bit : Set where yes no : Bit
path : (A : Set) → A → A → Set
path A x y = |}
        ^ relation
        ^ {|
record Laws {A : Set} (P : A → A → Set) : Set where
  field tag : Bit
instance
  evidence : {A : Set} → Laws (path A)
  evidence .Laws.tag = yes
|}
        ^ other
        ^ {|request : (A : Set) (P : A → A → Set) ⦃ _ : Laws P ⦄ → A → A
request A P x = x
use : (A : Set) → A → A
use A = request A _≡_
|}
      in
      accepts ~options ~bare:true (source "x ≡ y" "");
      rejects ~options ~bare:true (source "y ≡ x" "") "No instance of type Laws";
      let ambiguous =
        source "x ≡ y"
          {|  other : {A : Set} → Laws (path A)
  other .Laws.tag = no
|}
      in
      rejects ~options ~bare:true ambiguous "candidates evidence, other";
      let options =
        options ^ "{-# OPTIONS --backtracking-instance-search #-}\n"
      in
      rejects ~options ~bare:true ambiguous "candidates evidence, other");
  Instances_indexed_search_test.register it;
  Instances_candidates_test.register it;
  Instances_trials_test.register it;
  Instances_registered_fields_test.register it;
  Instances_generalized_search_test.register it
