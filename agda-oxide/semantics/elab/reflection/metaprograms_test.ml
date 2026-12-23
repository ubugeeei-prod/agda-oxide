let () =
  Test.describe "metaprograms" @@ fun it ->
  it "should recheck captures after a field reduces to a helper" (fun () ->
      let source definition =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
record R : Set where
  field f : (Nat → Nat) → Nat → Nat
r : R
r = λ where .R.f g n → g n
%s
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType (lit (nat 1))) λ t →
    bindTC (quoteTC (R.f r (λ n → ignore n t))) (unify h)
y : Nat → Nat
y = probe
|}
          definition
      in
      let valid = source "ignore : Nat → Term → Nat\nignore n _ = n" in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (valid ^ "ok : y 2 ≡ 2\nok = refl\n");
      rejects ~bare:true
        (valid ^ "bad : y 2 ≡ 1\nbad = refl\n")
        "2 ≡ 2 !=< 2 ≡ 1";
      rejects ~bare:true
        (source "postulate ignore : Nat → Term → Nat")
        "quoteTC of a value that holds a withheld term");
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
  it "should recover the hidden binder of an inferred instance family"
    (fun () ->
      let source visibility =
        Printf.sprintf
          {|{-# OPTIONS --safe --erased-cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality using (_≡_; refl)
record Tag (P : Nat → Set) : Set₁ where
  field val : Nat
instance
  tag : {F : {n : Nat} → Set} → Tag (λ n → F {n})
  tag .Tag.val = zero
see : Term → Term → TC ⊤
see (def (quote tag) (arg _ (lam %s _) ∷ [])) h = unify h (con (quote zero) [])
see (meta m _) _ = blockOnMeta m
see _ _ = typeError (strErr "wrong visibility" ∷ [])
solve : {P : Nat → Set} → Tag P → Term → TC ⊤
solve i h = bindTC (quoteTC i) λ t → see t h
app : {P : Nat → Set} → ⦃ i : Tag P ⦄ → Nat → {@(tactic solve i) k : Nat} → Nat
app x {k} = k
use : Nat
use = app {λ n → n ≡ n} 0
|}
          visibility
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (source "hidden");
      rejects ~bare:true (source "visible") "wrong visibility");
  it "should preserve a reflected definition at a polymorphic domain" (fun () ->
      let source signature lhs arguments =
        Printf.sprintf
          {|{-# OPTIONS --safe --erased-cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality using (_≡_; refl)
id : %s
id %s = x
test : ({X : Set} → X → X) → Nat
test f = f 4
macro
  go : Term → TC ⊤
  go h = unify h (def (quote test) (arg (arg-info visible (modality relevant quantity-ω)) (def (quote id) %s) ∷ []))
result : Nat
result = go
proof : result ≡ 4
proof = refl
|}
          signature lhs arguments
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let argument =
        "(arg (arg-info visible (modality relevant quantity-ω)) (lit (nat 0)) \
         ∷ [])"
      in
      accepts ~bare:true (source "{X : Set} → X → X" "x" "[]");
      accepts ~bare:true (source "Nat → {X : Set} → X → X" "_ x" argument);
      rejects ~bare:true (source "Nat → Nat" "x" "[]") "Nat → Nat !=<";
      rejects ~bare:true
        (source "Nat → Nat → Nat" "_ x" argument)
        "Nat → Nat !=<");
  it "should unquote a blocked instance argument without exposing its numeral"
    (fun () ->
      let source pattern rhs expected =
        Printf.sprintf
          {|{-# OPTIONS --safe --erased-cubical #-}
module test where
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality using (_≡_; refl)
record Tag (n : Nat) : Set where
  field val : Nat
instance
  tag : {n : Nat} → Tag n
  tag {n} .Tag.val = n
see : Term → Term → TC ⊤
see (def (quote tag) (arg _ %s ∷ [])) h = unify h %s
see (meta m _) _ = blockOnMeta m
see _ _ = typeError (strErr "wrong instance" ∷ [])
solve : {n : Nat} → Tag n → Term → TC ⊤
solve i h = bindTC (quoteTC i) λ t → see t h
app : {n : Nat} → ⦃ i : Tag n ⦄ → Nat → {@(tactic solve i) k : Nat} → Nat
app x {k} = k
use : Nat
use = app {suc zero} 0
proof : use ≡ %d
proof = refl
|}
          pattern rhs expected
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (source "t" "t" 1);
      rejects ~bare:true (source "t" "t" 2) "1 ≡ 1 !=< 1 ≡ 2";
      rejects ~bare:true
        (source "(lit (nat 1))" "(lit (nat 1))" 1)
        "withheld reflection");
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
  Tc_interpreter_test.register it;
  Reflected_lambdas_test.register it;
  Reflected_terms_test.register it;
  Metaprograms_tactics_test.register it;
  Reflected_clauses_test.register it;
  Reflection_declarations_test.register it;
  Reflection_datatypes_test.register it

let () = Metaprograms_reflection_differential_test.run ()
