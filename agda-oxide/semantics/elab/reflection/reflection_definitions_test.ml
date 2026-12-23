let accepts, rejects = Source_cases.(accepts, rejects)

(* A record with a definition by [body], whose clause has to show [first] in its
   first field. *)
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

let register it =
  it "should quote the single record clause without unfolding the fields"
    (fun () ->
      let direct = source "sample = record { second = two ; first = one }" in
      accepts ~bare:true (direct "one");
      rejects ~bare:true (direct "two") "wrong clause");
  it "should withhold the constructor synthesized from copatterns" (fun () ->
      rejects ~bare:true
        (source "Bundle.first sample = one\nBundle.second sample = two" "one")
        "a metaprogram that inspects a withheld reflection")
