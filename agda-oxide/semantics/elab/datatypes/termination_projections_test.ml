let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination projections" @@ fun it ->
  it "should preserve descent through a projection of an applied variable"
    (fun () ->
      let traversal call =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ)

data D : Set where
  leaf : D
  node : (Nat → Σ Nat (λ _ → Nat → D)) → D

depth : D → Nat
depth leaf = zero
depth (node f) = |}
        ^ call
      in
      accepts ~bare:true (traversal "suc (depth (Σ.snd (f zero) zero))");
      accepts ~bare:true
        (traversal "suc (depth (snd zero))\n  where open Σ (f zero)");
      let reject call =
        rejects ~bare:true
          ({|
open import Agda.Builtin.Nat using (Nat; zero)
record F : Set where
  inductive
  field next : Nat → F
bad : (Nat → F) → Nat
bad f = bad |}
         ^ call)
          "termination checking failed"
      in
      reject "(F.next (f zero))";
      reject "next\n  where open F (f zero)");
  it "should keep the receiver of a locally opened projection" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(receiver = "b") call =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
mutual
  data Tree : Set where
    leaf : Tree
    node : Branch → Tree
  record Branch : Set where
    inductive
    no-eta-equality
    pattern
    constructor branch
    field next : Nat → Tree

mutual
  go : Tree → Nat
  go leaf = zero
  go (node b) = visit b zero
  visit : Branch → Nat → Nat
  visit b n = go |}
        ^ call ^ "\n    where open Branch " ^ receiver ^ "\n"
      in
      accepts ~bare:true ~options (source "(next n)");
      let reject ?receiver call =
        rejects ~bare:true ~options (source ?receiver call)
          "termination checking failed"
      in
      reject "(node b)";
      reject "(node (branch (λ _ → next n)))";
      reject ~receiver:"(branch (λ _ → node b))" "(next n)");
  it "should follow an unbound projection through nested section copies"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(receiver = "b") call =
        {|
module Nest where
open import Agda.Builtin.Nat using (Nat; zero)
module Base (A : Set) where
  mutual
    data Tree : Set where
      leaf : Tree
      node : Branch → Tree
    record Branch : Set where
      inductive
      no-eta-equality
      pattern
      constructor branch
      field next : A → Tree
module Outer (A : Set) where
  open Base A public
open Outer Nat
mutual
  go : Tree → Nat
  go leaf = zero
  go (node b) = visit b zero
  visit : Branch → Nat → Nat
  visit b n = go |}
        ^ call ^ "\n    where open Branch " ^ receiver ^ "\n"
      in
      accepts ~bare:true ~options (source "(next n)");
      accepts ~bare:true ~options (source "(Branch.next b n)");
      let reject ?receiver call =
        rejects ~bare:true ~options (source ?receiver call)
          "termination checking failed"
      in
      reject "(node b)";
      reject "(node (branch (λ _ → next n)))";
      reject "(node (branch (λ _ → Branch.next b n)))";
      reject "(Branch.next (branch (λ _ → node b)) n)";
      reject ~receiver:"(branch (λ _ → node b))" "(next n)")
