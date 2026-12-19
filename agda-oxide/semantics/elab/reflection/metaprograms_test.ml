let () =
  Test.describe "metaprograms" @@ fun it ->
  it "should resume a binder tactic only when it blocks on the quoted instance"
    (fun () ->
      let source name wait =
        Printf.sprintf
          {|{-# OPTIONS --cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
record Tag (A : Set) : Set where
  field val : A → A
instance
  tag : {A : Set} → Tag A
  tag .Tag.val x = x
see : Term → Term → TC ⊤
see (def (quote %s) _) h = unify h (con (quote zero) [])
see (meta m _) _ = %s
see _ _ = typeError (strErr "wrong instance" ∷ [])
solve : {A : Set} → Tag A → Term → TC ⊤
solve i h = bindTC (quoteTC i) λ t → see t h
app : {A : Set} → ⦃ i : Tag A ⦄ → A → {@(tactic solve i) n : Nat} → Nat
app x {n} = n
use : (A : Set) (x : A) → Nat
use A x = app x
|}
          name wait
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (source "tag" "blockOnMeta m");
      rejects ~bare:true (source "Tag" "blockOnMeta m") "wrong instance";
      rejects ~bare:true (source "tag" "typeError []") "withheld reflection");
  Reflection_queries_test.register it;
  Reflection_values_test.register it;
  Reflection_trials_test.register it;
  Tc_interpreter_test.register it;
  Reflected_terms_test.register it;
  Metaprograms_tactics_test.register it;
  Reflected_clauses_test.register it;
  Reflection_declarations_test.register it;
  Reflection_datatypes_test.register it

let () = Metaprograms_reflection_differential_test.run ()
