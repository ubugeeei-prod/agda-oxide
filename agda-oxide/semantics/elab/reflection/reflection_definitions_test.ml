let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let source body first =
    Printf.sprintf
      {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; arg; def; con; getDefinition; function; clause;
         unify; lit; nat; typeError; strErr)
open import Agda.Builtin.Equality using (_≡_; refl)

record Bundle : Set where
  constructor bundle
  field
    first second : Nat

one two : Nat
one = 1
two = 2

sample : Bundle
%s

macro
  observe : Term → TC ⊤
  observe h = bindTC (getDefinition (quote sample)) λ where
    (function (clause [] [] (con (quote bundle)
      (arg _ (def (quote %s) []) ∷ arg _ (def (quote two) []) ∷ [])) ∷ [])) →
      unify h (lit (nat 1))
    _ → typeError (strErr "wrong clause" ∷ [])

read : Nat → Nat
read n = observe

witness : read 2 ≡ 1
witness = refl
|}
      body first
  in
  it "should quote the single record clause without unfolding the fields"
    (fun () ->
      let direct = source "sample = record { second = two ; first = one }" in
      accepts ~bare:true (direct "one");
      rejects ~bare:true (direct "two") "wrong clause");
  it "should withhold the constructor synthesized from copatterns" (fun () ->
      rejects ~bare:true
        (source "Bundle.first sample = one\nBundle.second sample = two" "one")
        "a metaprogram that inspects a withheld reflection");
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
