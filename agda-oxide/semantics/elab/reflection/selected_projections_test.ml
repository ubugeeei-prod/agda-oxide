let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let source = Reflection_definitions_test.source

let () =
  describe "selected projections" @@ fun it ->
  it "should reduce only the selected projection and preserve its field name"
    (fun () ->
      let example allowed projected expected other =
        source "sample = bundle one two" "one"
        ^ Printf.sprintf
            {|
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection
  using (withReduceDefs; reduce; arg-info; visible; modality; relevant; quantity-ω)

macro
  project : Term → TC ⊤
  project h =
    bindTC (withReduceDefs (true , (quote Bundle.%s ∷ []))
      (reduce (def (quote Bundle.%s)
        (explicit (con (quote bundle)
          (explicit (def (quote %s) []) ∷ explicit (def (quote two) []) ∷ [])) ∷ [])))) λ where
      (def (quote %s) []) → unify h (lit (nat 2))
      _ → typeError (strErr "wrong projection" ∷ [])
    where
    explicit = arg (arg-info visible (modality relevant quantity-ω))

selected : Nat
selected = project

selection : selected ≡ 2
selection = refl
|}
            allowed projected other expected
      in
      accepts ~bare:true (example "second" "second" "two" "one");
      rejects ~bare:true
        (example "second" "second" "one" "one")
        "wrong projection";
      rejects ~bare:true
        (example "first" "second" "two" "one")
        "restricted definition reduction";
      rejects ~bare:true (example "second" "second" "two" "Bundle") "!=<")
