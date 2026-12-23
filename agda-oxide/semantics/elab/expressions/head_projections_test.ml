let accepts, rejects = Source_cases.(accepts, rejects)

let shared =
  {|open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool)
record One : Set where
  constructor one
  field value : Nat
record Two : Set where
  constructor two
  field value : Bool
open One
open Two
|}

let register it =
  it "should choose an overloaded projection by its principal argument"
    (fun () ->
      accepts ~bare:true
        (shared
       ^ {|first : One → Nat
first r = value r
second : Two → Bool
second r = r .value
|}
        ));
  it "should choose an overloaded projection by the expected type" (fun () ->
      accepts ~bare:true (shared ^ "test : Two → Bool\ntest = value\n"));
  it "should refuse a projection that the record does not have" (fun () ->
      rejects ~bare:true
        (shared ^ "test : Nat → Nat\ntest n = value n\n")
        "cannot resolve the overloaded projection value")
