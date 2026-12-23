let register it =
  it "should reject equivalence bindings that capture a module parameter"
    (fun () ->
      let source role =
        Printf.sprintf
          {|{-# OPTIONS --cubical #-}
module Demo where
module Inner (A : Set) where
  f : Set
  f = A
  {-# BUILTIN %s f #-}
|}
          role
      in
      List.iter
        (fun role ->
          Source_cases.rejects ~bare:true (source role)
            "The BUILTIN pragma cannot appear inside a bound context")
        [ "EQUIV"; "EQUIVFUN" ])
