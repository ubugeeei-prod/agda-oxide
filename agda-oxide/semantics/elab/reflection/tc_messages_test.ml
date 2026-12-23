let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "metaprogram messages" @@ fun it ->
  it "should format a visible constructor or definition as a reflected string"
    (fun () ->
      let source term expected =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
open import Agda.Builtin.String
open import Agda.Builtin.List
open import Agda.Builtin.Equality
example : String
example = ""
macro
  render : Term → TC ⊤
  render h = bindTC (formatErrorParts (termErr (%s) ∷ []))
    λ s → unify h (lit (string s))
test : render ≡ "%s"
test = refl
|}
          term expected
      in
      accepts ~bare:true (source "con (quote _,_) []" "_,_");
      accepts ~bare:true (source "def (quote example) []" "example");
      rejects ~bare:true (source "def (quote example) []" "other") "!=";
      rejects ~bare:true
        (source
           "def (quote example) (arg (arg-info visible (modality relevant \
            quantity-ω)) unknown ∷ [])"
           "example")
        "formatErrorParts outside a visible head")
