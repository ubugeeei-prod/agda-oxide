let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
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
      rejects ~bare:true (source "3") "wrong arguments");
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
