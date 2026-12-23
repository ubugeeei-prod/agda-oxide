let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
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
  it "should replay an opaque instance body only under its checked binder"
    (fun () ->
      let source solution domain value =
        Printf.sprintf
          {|{-# OPTIONS --safe --erased-cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive.Cubical using (I)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _==_)
record Tag (P : I → Set) : Set₁ where
  field val : Nat
instance
  tag : {F : {i : I} → Set} → Tag (λ i → F {i})
  tag .Tag.val = zero
see : Term → Term → TC ⊤
see t@(def (quote tag) (arg _ (lam hidden (abs _ body)) ∷ [])) h = unify h %s
see (meta m _) _ = blockOnMeta m
see _ _ = typeError (strErr "wrong witness" ∷ [])
solve : {P : I → Set} → Tag P → Term → TC ⊤
solve i h = bindTC (quoteTC i) λ t → see t h
app : {P : I → Set} → ⦃ i : Tag P ⦄ → Nat → {@(tactic solve i) k : %s} → Nat
app x {k} = %s
use : zero == zero → Nat
use p = app {λ i → p i ≡ zero} 0
|}
          solution domain value
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (source "t" "Tag P" "Tag.val k");
      let outside = "an instance body outside its binder" in
      rejects ~bare:true (source "body" "Tag P" "Tag.val k") outside;
      rejects ~bare:true
        (source {|(lam visible (abs "n" body))|} "Nat → Set" "x")
        outside);
  it "should use the result path when an omitted tactic blocks on its instance"
    (fun () ->
      let source witness endpoint =
        Printf.sprintf
          {|{-# OPTIONS --erased-cubical --erasure #-}
module test where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
record Tag (A : Set) : Set where
  field val : A → A
instance
  tag : Tag Nat
  tag .Tag.val x = x
  bool : Tag Bool
  bool .Tag.val x = x
see : Term → Term → TC ⊤
see (def (quote %s) _) h = unify h (con (quote zero) [])
see (meta m _) _ = blockOnMeta m
see _ _ = typeError (strErr "wrong instance" ∷ [])
solve : {A : Set} → Tag A → Term → TC ⊤
solve i h = bindTC (quoteTC i) λ t → see t h
app : {A : Set} {x : A} ⦃ i : Tag A ⦄ → {@(tactic solve i) n : Nat} → x ≡ x
app {x = x} j = x
use : (x : Nat) → x ≡ %s
use x = app
|}
          witness endpoint
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (source "tag" "x");
      rejects ~bare:true (source "bool" "x") "wrong instance";
      rejects ~bare:true (source "tag" "zero") "withheld reflection");
  Reflection_checks_test.register it;
  Reflection_domains_test.register it;
  Reflection_definitions_test.register it;
  Reflection_holes_test.register it;
  Clause_goals_test.register it;
  Reflection_queries_test.register it;
  Reflection_values_test.register it;
  Reflection_trials_test.register it;
  Tc_operations_test.register it;
  Hole_runs_test.register it;
  Macros_test.register it;
  Tc_interpreter_test.register it;
  Reflected_lambdas_test.register it;
  Reflected_terms_test.register it;
  Metaprograms_tactics_test.register it;
  Reflected_clauses_test.register it;
  Reflection_declarations_test.register it;
  Reflection_datatypes_test.register it

let () = Metaprograms_reflection_differential_test.run ()
