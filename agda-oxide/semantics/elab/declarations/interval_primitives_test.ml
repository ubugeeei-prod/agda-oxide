let register it =
  it "should reject a unary interval maximum" (fun () ->
      Source_cases.rejects ~bare:true
        {|{-# OPTIONS --cubical #-}
module Demo where
open import Agda.Primitive.Cubical using (I)
primitive primIMax : I → I
|}
        "primIMax does not have the type of the primitive")
