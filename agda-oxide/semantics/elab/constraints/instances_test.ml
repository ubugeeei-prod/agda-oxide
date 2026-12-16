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
  Instances_indexed_search_test.register it;
  Instances_candidates_test.register it;
  Instances_trials_test.register it;
  Instances_registered_fields_test.register it;
  Instances_generalized_search_test.register it
