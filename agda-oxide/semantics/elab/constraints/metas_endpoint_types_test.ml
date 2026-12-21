let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should respect a hidden index in a line of dependent functions" (fun () ->
      let source line =
        {|{-# OPTIONS --cubical #-}
module HiddenIndex where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool; true)

postulate
  subst : {X : Set} (P : X → Set) {x y : X} → x ≡ y → P x → P y
  refl : {X : Set} {x : X} → x ≡ x

module _ (A : Set) (B : A → Bool → Set) where
  F : Set
  F = {a : A} → (z : Bool) → B a z → Bool
  postulate
    f g : F
    p : _≡_ {A = F} f g

  test : (a c : A) (b : B a true) → f true b ≡ g true b
  test a c b = subst (λ h → f true b ≡ h true b) (λ i → |}
        ^ line ^ ") refl\n"
      in
      accepts ~bare:true (source "p i");
      accepts ~bare:true (source "p i {a}");
      rejects ~bare:true (source "p i {c}") "!=";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should require more than endpoint equations to resolve a path hole"
    (fun () ->
      let source example =
        {|{-# OPTIONS --cubical #-}
module PathHole where

open import Agda.Builtin.Cubical.Path using (_≡_)

private
  variable
    A : Set

|}
        ^ example
      in
      accepts ~bare:true
        (source
           {|
test : (B : A → Set) (f : (x : A) → B x) (x : A) → f x ≡ f x
test B f x = λ i → f _
|});
      let unresolved example =
        rejects ~bare:true (source example) "unsolved metavariable"
      in
      unresolved {|
test : (x : A) → x ≡ x
test x = λ i → _
|};
      unresolved
        {|
test : (f : A → A) (x : A) → f x ≡ f x
test f x = λ i → f _
|};
      unresolved
        {|
test : (f g : A → A) (p : f ≡ g) (x : A) → f x ≡ g x
test f g p x = λ i → p i _
|});
  it
    "should infer a projected image without computing the handler on fresh \
     points" (fun () ->
      let source =
        Source.of_string
          {|{-# OPTIONS --safe --cubical #-}
module Handler where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree

grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = fork (grow n x) (grow n x)

record Result : Set where
  constructor pack
  field
    out : Tree
    tag : Nat

call : Nat → (Nat → Nat → Nat → Nat → Tree) → Result
call zero f = pack (f 1 2 3 4) 0
call (suc n) f = pack (leaf n) 1

data Witness (t : Tree) : Set where
  witness : Witness t

take : {t : Tree} → Nat → Witness t
take n = witness

example : (n z : Nat) → Witness (Result.out (call n (λ a b c d → grow 14 z)))
example n z = take 0
|}
      in
      let check eval_mode =
        match
          Check.run ~eval_mode ~max_steps:1024 ~path:"Handler.agda" source
        with
        | Ok result -> Test.assert_eq ~expected:13 (Check.declarations result)
        | Error d -> Test.failf "%s" d.message
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it
    "should infer hidden eta records before comparing repeated path projections"
    (fun () ->
      let example ?(annotation = "") ?(field = "Pair.b p") ?(target = "image y")
          () =
        Printf.sprintf
          {|{-# OPTIONS --cubical #-}
module Endpoint where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

record Pair : Set where
%s  constructor pair
  field
    a b : Nat

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree

grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = fork (grow n x) (grow n x)

data Box : Set where
  wrap : Tree → Nat → Nat → Box

image : Pair → Box
image p = wrap (grow 8 (Pair.a p)) (Pair.a p) (%s)

postulate
  step : {p q : Pair} → Nat → image p ≡ image q

example : (x y : Pair) → image x ≡ %s
example x y = step zero
|}
          annotation field target
      in
      let source = Source.of_string (example ()) in
      let check eval_mode =
        let run max_steps =
          Check.run ~eval_mode ~path:"Endpoint.agda" ~max_steps source
        in
        (match run 3847 with
        | Ok result -> Test.assert_eq ~expected:13 (Check.declarations result)
        | Error d -> Test.failf "%s" d.message);
        match run 3846 with
        | Error d -> Test.assert_eq ~expected:Check.Resource d.kind
        | Ok _ ->
            Test.fail "the endpoint comparison must still pay for its work"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ];
      rejects ~bare:true
        (example ~annotation:"  no-eta-equality\n" ())
        "unsolved metavariable";
      rejects ~bare:true (example ~field:"Pair.a p" ()) "unsolved metavariable";
      rejects ~bare:true
        (example ~field:"Pair.a p"
           ~target:"wrap (grow 8 (Pair.a y)) (Pair.a y) (Pair.b y)" ())
        "!=");
  it "should check dependent fields after expanding hidden endpoint records"
    (fun () ->
      let example parameters endpoint target =
        Printf.sprintf
          {|{-# OPTIONS --cubical #-}
module Dependent where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero)

record Package : Set₁ where
  constructor pack
  field
    Carrier : Set
    elem : Carrier

data Image : Set₁ where
  wrap : (A : Set) → A → Image

render : Package → Image
render p = wrap (Package.Carrier p) (Package.elem p)

postulate
  step : {%s : Package} → Nat → render p ≡ render %s

example : (x y : Package) → render x ≡ %s
example x y = step zero
|}
          parameters endpoint target
      in
      accepts ~bare:true (example "p q" "q" "render y");
      rejects ~bare:true (example "p" "p" "render y") "!=<";
      rejects ~bare:true
        (example "p q" "q" "wrap (Package.Carrier y) (Package.elem x)")
        "Carrier !=<");
  it "should leave a path carrier open until its endpoint type computes"
    (fun () ->
      let source carrier point =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤; tt)
data S¹ : Set where
  base : S¹
  loop : base ≡ base
data Hub (A : Set) (n : Nat) : Set where
  ∣_∣ : A → Hub A n
Trunc : Set → Nat → Set
Trunc A zero = ⊤
Trunc A (suc n) = Hub A n
∣_∣ₕ : {A : Set} {n : Nat} → A → Trunc A n
∣_∣ₕ {n = zero} a = tt
∣_∣ₕ {n = suc n} a = ∣ a ∣
postulate
  post : (p : _≡_ {A = %s} %s %s) → p ≡ (λ _ → %s)
help : (λ i → ∣ loop i ∣ₕ) ≡ (λ _ → ∣ base ∣ₕ)
help = post _
|}
          carrier point point point
      in
      let options = "{-# OPTIONS --cubical #-}\n" in
      let accepts = accepts ~bare:true ~options in
      let rejects = rejects ~bare:true ~options in
      accepts (source "Hub S¹ 1" "∣ base ∣");
      accepts (source "Trunc S¹ 2" "∣ base ∣ₕ");
      rejects (source "Hub Nat 1" "∣ zero ∣") "S¹ !=< Nat";
      rejects (source "Nat" "zero") "!=< Nat")
