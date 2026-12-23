let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should compare adjacent face clauses on their common corner" (fun () ->
      let sides second =
        {|{-# OPTIONS --safe --cubical #-}
open import Agda.Builtin.Bool
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)
sides : (i j : I) → Partial (i ∨ j) Bool
sides i j (i = i1) = true
sides i j (j = i1) = |}
        ^ second ^ "\n"
      in
      accepts ~bare:true (sides "true");
      rejects ~bare:true (sides "false") "true != false of type Bool")
