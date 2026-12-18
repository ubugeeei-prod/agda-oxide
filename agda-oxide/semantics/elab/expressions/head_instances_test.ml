let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head instances" @@ fun it ->
  it "should use the record target to check a path in a pattern lambda"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source application point =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Primitive.Cubical
record Box (A : Set) : Set where
  field value : A → Bool
record Class : Set where
  constructor witness
instance
  here : Class
  here = witness
postulate
  wrap : {A : Set} → ⦃ Class ⦄ → Bool → (I → A → Bool) → Box A
  _$_ : {A B : Set} → ⦃ Class ⦄ → (A → B) → A → B
  ident : {A : Set} → Box A → Box A
test : Box (Σ Bool (λ x → x ≡ x))
test = |}
        ^ application ^ "wrap true (λ i (x , q) → q " ^ point ^ ")\n"
      in
      List.iter
        (fun prefix ->
          accepts ~bare:true ~options (source prefix "i");
          rejects ~bare:true ~options (source prefix "true") "Bool !=< I")
        [ ""; "ident $ " ])
