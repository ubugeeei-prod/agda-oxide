let () =
  Test.describe "metaprograms" @@ fun it ->
  it "should disambiguate a constructor under a macro callback's instance"
    (fun () ->
      let source action expected =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Reflection using (Term; TC; bindTC; returnTC; unify; lit; nat)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)

record Monad (M : Set → Set) : Set₁ where
  field return : ∀ {A} → A → M A
open Monad ⦃ ... ⦄

%s

macro
  go : (Nat → TC Term) → Term → TC ⊤
  go f h = bindTC (f 0) (unify h)

result : Nat
result = go λ _ → return (lit (nat 1))

law : result ≡ %d
law = refl
|}
          action expected
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let action = "instance\n  tc : Monad TC\n  Monad.return tc = returnTC" in
      accepts ~bare:true (source action 1);
      rejects ~bare:true (source action 2) "1 ≡ 1 !=< 1 ≡ 2";
      rejects ~bare:true (source "" 1) "No instance");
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
  Reflection_domains_test.register it;
  Reflection_holes_test.register it;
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
