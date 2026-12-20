let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should preserve a checked definition until normalisation is requested"
    (fun () ->
      let source expected normal pattern answer =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Equality
record Bundle : Set where
  constructor pack
  field element : Nat
sample : Bundle
sample = pack 7
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (%s (checkType (def (quote sample) []) (quoteTerm %s))) λ where
    %s → unify h (lit (nat 7))
    _ → typeError []
answer : Nat
answer = inspect
law : answer ≡ %d
law = refl
|}
          normal expected pattern answer
      in
      let direct expected = source expected "" "(def (quote sample) [])" in
      accepts ~bare:true (direct "Bundle" 7);
      accepts ~bare:true
        (source "Bundle" "withNormalisation true"
           "(con (quote pack) (arg _ (lit (nat 7)) ∷ []))" 7);
      rejects ~bare:true (direct "Nat" 7) "Bundle !=< Nat";
      rejects ~bare:true (direct "Bundle" 8) "!=<")
