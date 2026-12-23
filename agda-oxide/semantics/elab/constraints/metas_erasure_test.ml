let register it =
  it "should recover field quantities before the record parameters are known"
    (fun () ->
      let source live =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Bool using (Bool; true)
record Box (@0 A : Set) : Set where
  no-eta-equality
  pattern
  constructor box
  field
    @0 value : A
    live : Bool

open Box using (value)
postulate step : (X : Set) {Y : Set} → X → Y

test : (@0 f : Bool → Bool) (g : Box Bool → Box Bool) →
       Box (∀ x → value (g (box (f x) true)) ≡ x) →
       (∀ x → g (box (f (value x)) %s) ≡ x)
test f g = inner g
  where
  inner : ∀ h →
       Box (∀ x → value (h (box (f x) true)) ≡ x) →
       (∀ x → h (box (f (value x)) %s) ≡ x)
  inner h = step (Box (∀ x → value (h (box (f x) true)) ≡ x))
|}
          live live
      in
      Source_cases.accepts ~bare:true (source "true");
      Source_cases.rejects ~bare:true (source "(f true)")
        "unsolved metavariable");
  it
    "should reduce a partial function before accepting its inferred runtime use"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source declaration =
        Printf.sprintf
          {|open import Agda.Builtin.Equality using (_≡_; refl)
%s
use : {@0 A : Set} {f : A → A} → @0 f ≡ pass {A} → A → A
use {f = f} _ = f
test : {@0 A : Set} → A → A
test {A} = use (refl {x = pass {A}})
|}
          declaration
      in
      let signature = "pass : {A : Set} → A → A" in
      Source_cases.accepts ~bare:true ~options
        (source (signature ^ "\npass x = x"));
      Source_cases.rejects ~bare:true ~options
        (source ("postulate " ^ signature))
        "unsolved metavariable");
  it "should reject an erased capture left in an inferred function body"
    (fun () ->
      Source_cases.rejects ~bare:true ~options:"{-# OPTIONS --erasure #-}\n"
        {|open import Agda.Builtin.Equality using (_≡_; refl)
keep : {A : Set} → A → A → A
keep v x = v
use : {@0 A : Set} {@0 v : A} {f : A → A} → @0 f ≡ keep {A} v → A → A
use {f = f} _ = f
test : {@0 A : Set} {@0 v : A} → A → A
test {A} {v} = use {v = v} (refl {x = keep {A} v})
|}
        "unsolved metavariable");
  it "should check every distinct branch of a shared erasure solution"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let rec shared = function
        | 0 -> "Base"
        | n -> "twice (" ^ shared (n - 1) ^ ")"
      in
      let source body depth last =
        {|postulate
  @0 hidden : Set
  Base : Set
  Pair : Set → Set → Set
  P : Set → Set
  infer : {X : Set} → P X

twice : Set → Set
twice X = |}
        ^ body ^ {|

test : P (Pair (|} ^ shared depth ^ ") " ^ last
        ^ ")\ntest = infer\n"
      in
      let check source =
        Source_cases.accepts ~bare:true ~options (source "Base");
        Source_cases.rejects ~bare:true ~options (source "hidden")
          "Cannot solve erasure constraint"
      in
      check (source "Pair X X" 11);
      check (source "Pair (Base → X) (Base → X)" 13));
  it "should distinguish alternating pairs after a long erasure walk" (fun () ->
      let options = "{-# OPTIONS --erasure --without-K #-}\n" in
      let rec grow = function
        | 0 -> "Pair"
        | n -> "grow (" ^ grow (n - 1) ^ ")"
      in
      let source depth last =
        {|
postulate
  @0 hidden : Set
  Base Other : Set
  Pair : Set → Set → Set
  P : Set → Set
  infer : {X : Set} → P X

grow : (Set → Set → Set) → Set → Set → Set
grow f X Y = f (Pair X Y) (Pair Y X)

test : P (Pair (|}
        ^ grow depth ^ " Base Other) " ^ last ^ ")\ntest = infer\n"
      in
      List.iter
        (fun depth ->
          Source_cases.accepts ~bare:true ~options (source depth "Base");
          Source_cases.rejects ~bare:true ~options (source depth "hidden")
            "Cannot solve erasure constraint")
        [ 14; 20 ])
