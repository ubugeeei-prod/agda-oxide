let accepts, rejects = Source_cases.(accepts, rejects)
let options = "{-# OPTIONS --safe --erased-cubical #-}\n"

let register it =
  it "should compare a path lambda with both of its endpoints" (fun () ->
      let source left right =
        "open import Agda.Builtin.Cubical.Path using (_≡_)\n\
         open import Agda.Builtin.Nat using (Nat)\n\
         constant : " ^ left ^ " ≡ " ^ right ^ "\nconstant = λ i → 0\n"
      in
      accepts ~bare:true ~options (source "0" "0");
      rejects ~bare:true ~options (source "1" "0") "0 != 1 of type Nat";
      rejects ~bare:true ~options (source "0" "1") "0 != 1 of type Nat");
  it "should compare a composition's base with its sides at i0" (fun () ->
      let source base =
        "open import Agda.Primitive.Cubical\n\
        \  using (I; i0; i1; IsOne; primHComp)\n\
         open import Agda.Builtin.Nat using (Nat)\n\
         composite : I → Nat\n\
         composite j = primHComp {φ = j} (λ i _ → 0) " ^ base ^ "\n"
      in
      accepts ~bare:true ~options (source "0");
      rejects ~bare:true ~options (source "1") "1 != 0 of type Nat")
