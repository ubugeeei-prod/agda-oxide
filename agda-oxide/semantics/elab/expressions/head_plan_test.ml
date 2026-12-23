let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head plan" @@ fun it ->
  it "should keep erased indices when a dependent operand waits for its motive"
    (fun () ->
      let source quantity index =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Sigma using (Σ; fst; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

Hyp : Set₁
Hyp = (A : Set) (%s x : A) (P : (@0 y : A) → @0 x ≡ y → Set)
      (r : P x refl) → Σ ((@0 y : A) (@0 eq : x ≡ y) → P y eq) (λ e → e x refl ≡ r)

Elim : Set₁
Elim = {A : Set} {@0 x y : A} (P : {@0 y : A} → @0 x ≡ y → Set) →
       P refl → (@0 eq : x ≡ y) → P eq

test : Hyp → Elim
test hyp {A} {x} = λ P r → hyp _ %s (λ _ → P) r .fst _
|}
          quantity index
      in
      accepts ~bare:true (source "@0" "_");
      accepts ~bare:true (source "@0" "x");
      rejects ~bare:true (source "" "_") "unsolved metavariable";
      rejects ~bare:true (source "" "x") "VariableIsErased")
