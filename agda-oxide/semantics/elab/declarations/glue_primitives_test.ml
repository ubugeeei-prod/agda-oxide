let register it =
  it "should require an interval family as the input of face quantification"
    (fun () ->
      Source_cases.accepts ~bare:true
        {|{-# OPTIONS --cubical #-}
module Demo where
open import Agda.Primitive.Cubical using (I)
primitive primFaceForall : (I → I) → I
|};
      Source_cases.rejects ~bare:true
        {|{-# OPTIONS --cubical #-}
module Demo where
open import Agda.Primitive.Cubical using (I)
primitive primFaceForall : I → I
|}
        "primFaceForall does not have the type of the primitive")
