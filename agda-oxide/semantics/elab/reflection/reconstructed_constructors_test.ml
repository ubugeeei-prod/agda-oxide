let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "reconstructed constructors" @@ fun it ->
  it "should expose checked constructor parameters before their fresh fields"
    (fun () ->
      let source parameter endpoint =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Equality using (_≡_; refl)
data Box (A : Set) : Set where
  box : A → Box A

a : Visibility → Arg Term
a v = arg (arg-info v (modality relevant quantity-ω)) unknown

macro
  go : Term → TC ⊤
  go h = bindTC (inferType h) λ ty →
    bindTC (withReconstructed true
      (checkType (con (quote box) (a hidden ∷ a visible ∷ [])) ty)) λ where
    t@(con (quote box)
      (arg (arg-info hidden _) (def (quote _≡_) (_ ∷ _ ∷ arg _ %s ∷ _)) ∷
       arg _ m@(meta _ []) ∷ [])) →
      bindTC (unify h t) λ _ → unify m (con (quote refl) [])
    t → typeError (strErr "not reconstructed " ∷ termErr t ∷ [])

Alias : Set → Set
Alias A = Box A

test : Alias (1 + 1 ≡ %d)
test = go
law : test ≡ box refl
law = refl
|}
          parameter endpoint
      in
      let addition = "(def (quote _+_) _)" in
      accepts ~bare:true (source addition 2);
      rejects ~bare:true (source "(lit (nat 2))" 2) "not reconstructed";
      rejects ~bare:true (source addition 3) "!=<")
