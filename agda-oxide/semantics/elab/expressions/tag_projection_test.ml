let accepts, rejects = Source_cases.(accepts, rejects)
let options = "{-# OPTIONS --cubical #-}\n"

let shared =
  {|module test where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
data One : Set where
  one : One
pack : Bool → Σ Bool (λ _ → One)
pack b = b , one
|}

let register it =
  it "should split on the tag when no clause uses the witness" (fun () ->
      accepts ~bare:true ~options
        (shared
       ^ {|test : Bool → Bool
test b with pack b
... | true , _ = false
... | false , _ = true
|}
        ));
  it "should keep the pair when a clause names the witness" (fun () ->
      accepts ~bare:true ~options
        (shared
       ^ {|test : Bool → One
test b with pack b
... | true , proof = proof
... | false , _ = one
|}
        ));
  it "should still need a clause for each tag" (fun () ->
      rejects ~bare:true ~options
        (shared
       ^ {|test : Bool → Bool
test b with pack b
... | true , _ = false
|})
        "no clause covers (b) (false)")
