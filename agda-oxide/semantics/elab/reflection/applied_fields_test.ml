let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "applied fields" @@ fun it ->
  it "should keep the fixed argument of a member under a variable application"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module NestedMember where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; var; arg; bindTC; inferType; reduce; unify; typeError; strErr; quoteTC)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)

record Rel : Set₁ where
  field R : Nat → Nat → Set

record Bundle : Set₁ where
  field rel : Rel

module M (f : Nat → Bundle) where
  mark : Nat → Nat
  mark x = x
  {-# NOINLINE mark #-}

module M′ (f : Nat → Bundle) where
  open M f public using (mark)

read : (Nat → Bundle) → Rel
read s = Bundle.rel (s (1 + 2))

module _ (s : Nat → Bundle) (f : Nat → Nat) (proof : Rel.R (read s) (f (1 + 2)) 3) where
  open Rel (read s) using (R)

  open M′ s using (mark)
  inspect : Term → Term → TC ⊤
  inspect (def (quote Rel.R)
    (_ ∷ arg _ (var 1 (arg _ (def (quote M.mark)
         (arg _ (var 2 []) ∷ arg _ (def (quote _+_) _) ∷ [])) ∷ [])) ∷
     arg _ (lit (nat 3)) ∷ [])) h =
    bindTC (quoteTC proof) (unify h)
  inspect _ _ = typeError (strErr "wrong arguments" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → bindTC (reduce t) λ v → inspect v h

  test : R (f %s) 3
  test = solve
|}
          argument
      in
      accepts ~bare:true (source "(mark (1 + 2))");
      rejects ~bare:true (source "(1 + 2)") "wrong arguments";
      rejects ~bare:true (source "(mark 3)") "wrong arguments");
  it
    "should expose the original member and its fixed argument after two \
     openings" (fun () ->
      let source lhs =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module CopiedOperand where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; var; arg; bindTC; inferType; reduce; unify; typeError; strErr; quoteTC)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)

record Rel : Set₁ where
  field R : Nat → Nat → Set

record Bundle : Set₁ where
  field rel : Rel

module M (f : Nat → Bundle) where
  mark : Nat → Nat
  mark x = x
  {-# NOINLINE mark #-}

module M′ (f : Nat → Bundle) where
  open M (λ x → f x) public using (mark)

read : (Nat → Bundle) → Rel
read s = Bundle.rel (s (1 + 2))

module _ (s : Nat → Bundle) (proof : Rel.R (read s) (1 + 2) 3) where
  open Rel (read s) using (R)

  open M′ (λ y → s y) using (mark)
  inspect : Term → Term → TC ⊤
  inspect (def (quote Rel.R)
    (_ ∷ arg _ (def (quote M.mark) (arg _ (var 1 []) ∷ arg _ (def (quote _+_) _) ∷ [])) ∷
     arg _ (lit (nat 3)) ∷ [])) h =
    bindTC (quoteTC proof) (unify h)
  inspect _ _ = typeError (strErr "wrong arguments" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → bindTC (reduce t) λ v → inspect v h

  test : R %s 3
  test = solve
|}
          lhs
      in
      accepts ~bare:true (source "(mark (1 + 2))");
      rejects ~bare:true (source "(1 + 2)") "wrong arguments");
  it "should retain arguments after a projection with an opaque receiver"
    (fun () ->
      let source lhs =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module AppliedReceiver where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; arg; bindTC; inferType; reduce; unify; typeError; strErr; quoteTC)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)

record Rel : Set₁ where
  field R : Nat → Nat → Set

record Bundle : Set₁ where
  field rel : Rel

read : (Nat → Bundle) → Rel
read s = Bundle.rel (s (1 + 2))

module _ (s : Nat → Bundle) (proof : Rel.R (read s) (1 + 2) 3) where
  open Rel (read s) using (R)

  inspect : Term → Term → TC ⊤
  inspect (def (quote Rel.R)
    (_ ∷ arg _ (def (quote _+_) _) ∷ arg _ (lit (nat 3)) ∷ [])) h =
    bindTC (quoteTC proof) (unify h)
  inspect _ _ = typeError (strErr "wrong arguments" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → bindTC (reduce t) λ v → inspect v h

  test : R %s 3
  test = solve
|}
          lhs
      in
      accepts ~bare:true (source "(1 + 2)");
      rejects ~bare:true (source "3") "wrong arguments");
  it "should reduce an opened field receiver without normalising its operands"
    (fun () ->
      let source name lhs =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module NestedReceiver where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; arg; bindTC; inferType; reduce; unify; typeError; strErr; quoteTC)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)

record Rel : Set₁ where
  field R : Nat → Nat → Set

record Bundle : Set₁ where
  field rel : Rel

read : Bundle → Rel
read s = Bundle.rel s

module _ (s : Bundle) (proof : Rel.R (read s) (1 + 2) 3) where
  open Rel (read s) using (R)

  inspect : Term → Term → TC ⊤
  inspect (def (quote Rel.R)
    (arg _ (def (quote %s) (_ ∷ [])) ∷ arg _ (def (quote _+_) _) ∷ arg _ (lit (nat 3)) ∷ [])) h =
    bindTC (quoteTC proof) (unify h)
  inspect _ _ = typeError (strErr "wrong arguments" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → bindTC (reduce t) λ v → inspect v h

  test : R %s 3
  test = solve
|}
          name lhs
      in
      accepts ~bare:true (source "Bundle.rel" "(1 + 2)");
      rejects ~bare:true (source "read" "(1 + 2)") "wrong arguments";
      rejects ~bare:true (source "Bundle.rel" "3") "wrong arguments");
  it "should keep a variable receiver's operands under two projections"
    (fun () ->
      let source input =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module ReceiverArgs where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; var; arg; bindTC; inferType; reduce; unify; typeError; strErr; quoteTC)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)

record Rel : Set₁ where
  field R : Nat → Nat → Set

record Bundle : Set₁ where
  field rel : Rel

module _ (s : Nat → Bundle) (proof : Rel.R (Bundle.rel (s %s)) (1 + 2) 3) where
  open Rel (Bundle.rel (s %s)) using (R)

  inspect : Term → Term → TC ⊤
  inspect (def (quote Rel.R)
    (arg _ (def (quote Bundle.rel)
      (arg _ (var _ (arg _ (def (quote _+_) _) ∷ [])) ∷ [])) ∷
     arg _ (def (quote _+_) _) ∷ arg _ (lit (nat 3)) ∷ [])) h =
    bindTC (quoteTC proof) (unify h)
  inspect _ _ = typeError (strErr "wrong arguments" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → bindTC (reduce t) λ v → inspect v h

  test : R (1 + 2) 3
  test = solve
|}
          input input
      in
      accepts ~bare:true (source "(1 + 2)");
      rejects ~bare:true (source "3") "wrong arguments")
