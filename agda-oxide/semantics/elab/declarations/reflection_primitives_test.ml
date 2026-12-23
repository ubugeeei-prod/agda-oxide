let register it =
  it "should convert a reflected metavariable to a natural number" (fun () ->
      Source_cases.accepts ~bare:true
        {|module Demo where
open import Agda.Builtin.Reflection using (Meta; primMetaToNat)
open import Agda.Builtin.Nat using (Nat)
number : Meta → Nat
number = primMetaToNat
|};
      Source_cases.rejects ~bare:true
        {|module Demo where
open import Agda.Builtin.Reflection using (Meta)
open import Agda.Builtin.Nat using (Nat)
primitive primMetaToNat : Nat → Meta
|}
        "primMetaToNat does not have the type of the primitive")
