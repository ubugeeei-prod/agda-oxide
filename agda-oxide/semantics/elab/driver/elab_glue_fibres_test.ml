let cubical = Elab_check_support_test.cubical

let register it =
  it "should map a box over a parameterized type to the centre of a fibre"
    (fun () ->
      let source point =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Sub
open import Agda.Builtin.Cubical.Glue
data D (A : Set) : Set where
  a b : D A
open import Agda.Builtin.Sigma
module _ (A : Set) (eq : D A ≃ D A) where
  U : I → Set
  U j = primGlue (D A) {φ = j} (λ _ → D A) (λ _ → eq)
  start : U i0
  start = prim^glue {φ = i0} {T = λ _ → D A} {e = λ _ → eq} (λ _ → a) a
  box : I → U i0
  box k = primHComp {φ = k} (λ _ _ → start) start
  target : I → D A
  target k = primTransp (λ _ → D A) i0 (primHComp {φ = k} (λ _ _ → %s) %s)
  test : (k : I) → primTransp U i0 (box k) ≡ fst (fst (snd eq .isEquiv.equiv-proof (target k)))
  test k i = primTransp U i0 (box k)
|}
          point point
      in
      Source_cases.accepts ~options:cubical ~bare:true (source "a");
      Source_cases.rejects ~options:cubical ~bare:true (source "b")
        "at the endpoint i1")
