let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should transport a record field from the same source box" (fun () ->
      let law box =
        {|
{-# OPTIONS --cubical #-}
open import Agda.Primitive.Cubical using (I; i0; primTransp)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Box (A : Set) : Set where
  field get : A
open Box
law : (P : I → Set) (b c : Box (P i0)) →
      get (primTransp (λ i → Box (P i)) i0 b) ≡ primTransp P i0 (get b)
law P b c i = primTransp P i0 (get |}
        ^ box ^ ")\n"
      in
      accepts ~bare:true (law "b");
      rejects ~bare:true (law "c") "at the endpoint i0 of the path")
