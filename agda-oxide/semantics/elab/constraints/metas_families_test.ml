let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should share the level of a family with a function into it" (fun () ->
      let source proof =
        {|
open import Agda.Builtin.Equality using (_≡_)
record Maps (A B : Set) : Set where
  field
    to : A → B
    from : B → A
postulate
  lift : {A : Set} {B : A → Set} (g : A → A) →
         ((x : A) → B (g x)) → Maps A ((x : A) → B x)
  witness : {A B : Set} (m : Maps A B) → ∀ x → Maps.to m (Maps.from m x) ≡ x
module _ {A : Set} {B : A → Set} (g : A → A) (t : (x : A) → B (g x)) where
  maps : Maps A ((x : A) → B x)
  maps = lift g t
  opaque
    check : ∀ f → Maps.to maps (Maps.from maps f) ≡ f
    check f = |}
        ^ proof ^ "\n"
      in
      accepts ~bare:true (source "witness maps f");
      rejects ~bare:true (source "_") "unsolved metavariable")
