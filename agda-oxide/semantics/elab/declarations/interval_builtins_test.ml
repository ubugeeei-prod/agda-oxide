let register it =
  it "should keep the interval endpoint in its defining module" (fun () ->
      Source_cases.rejects ~bare:true
        {|{-# OPTIONS --erased-cubical #-}
module Demo where
{-# BUILTIN IONE here #-}
|}
        "Duplicate binding for built-in thing IONE, previous binding to \
         Agda.Primitive.Cubical")
