let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep the module telescope when a nested macro has its own goal"
    (fun () ->
      let source index clauses =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module NestedContext where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; var; pi; abs; arg; bindTC; getContext; unify; typeError; strErr)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Unit using (⊤)

record Family (x y : Nat) : Set where
  field get : Nat

macro
  inspect : Term → TC ⊤
  inspect h = bindTC getContext λ where
    (_ ∷ _ ∷ (_ , arg _ (pi _ (abs _ (def (quote Family)
      (arg _ (var 0 []) ∷ arg _ (var %d []) ∷ []))))) ∷ _ ∷ []) →
        unify h (lit (nat 1))
    _ → typeError (strErr "wrong context" ∷ [])

choose : Nat → Bool
choose n = true

module _ (n : Nat) (f : ∀ {m} → Family m n) (x : Nat) where
  sample : Nat → Bool
  %s
|}
          index clauses
      in
      let step = "sample (suc k) = choose inspect"
      and base = "sample zero = true" in
      List.iter
        (fun clauses ->
          accepts ~bare:true (source 1 clauses);
          rejects ~bare:true (source 2 clauses) "wrong context")
        [
          "sample y = choose inspect";
          step ^ "\n  " ^ base;
          base ^ "\n  " ^ step;
        ]);
  it "should expose the receiver of an opened field on reduction" (fun () ->
      let source field prefix inspect =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module OpenedField where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; arg; bindTC; inferType; reduce; unify; typeError; strErr; quoteTC)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)

record Rel : Set₁ where
  field R : Nat → Nat → Set

module _ (r : Rel) (proof : Rel.R r (1 + 2) 3) where
  open Rel r using (R)

  inspect : Term → Term → TC ⊤
  inspect (def (quote %s)
    (%sarg _ (def (quote _+_) _) ∷ arg _ (lit (nat 3)) ∷ [])) h =
    bindTC (quoteTC proof) (unify h)
  inspect _ _ = typeError (strErr "wrong arguments" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → %s

  test : R (1 + 2) 3
  test = solve
|}
          field prefix inspect
      in
      let direct = "inspect t h"
      and reduce = "bindTC (reduce t) λ v → inspect v h" in
      accepts ~bare:true (source "R" "" direct);
      rejects ~bare:true (source "Rel.R" "_ ∷ " direct) "wrong arguments";
      accepts ~bare:true (source "Rel.R" "_ ∷ " reduce);
      rejects ~bare:true (source "R" "" reduce) "wrong arguments");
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
