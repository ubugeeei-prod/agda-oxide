let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should propagate a previous field refinement through the remaining fields"
    (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record Pair : Set where
  constructor pair
  field
    x : Bool
    y : Bool
open Pair
align : (r s : Pair) → x r ≡ x s → r ≡ s → y r ≡ y s
align r s refl refl = refl
|})
