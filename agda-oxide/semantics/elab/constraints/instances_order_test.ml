let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should settle a numeral before unfolding equal abbreviations" (fun () ->
      let check target =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.FromNat using (Number; fromNat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Cubical.Path using (_≡_)
instance
  numbers : Number Nat
  numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = fork (grow k n) (grow k n)
data Box (t : Tree) : Set where
  box : Box t
Grown : Nat → Set
Grown n = Box (grow 12 n)
use : (n : Nat) → Grown n → Nat
use n b = zero
grown : (n : Nat) → Grown n
grown n = box
g2 : Grown %d
g2 = box
test : Nat
test = use 2 g2
|}
            target
        in
        Check.run ~max_steps:12_000 ~path:"Demo.agda" (Source.of_string source)
      in
      Test.require (Result.is_ok (check 2)) "expected a shared tree";
      Test.assert_eq ~expected:Check.Typing (Result.get_error (check 3)).kind);
  it "should settle an instance before comparing a built pair with a call"
    (fun () ->
      let builtin = "open import Agda.Builtin.Equality using (_≡_; refl)" in
      let indexed =
        "data _≡_ {A : Set} : A → A → Set where\n  refl : {x : A} → x ≡ x"
      in
      let check ~max_steps equality (rounds, size) argument =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
%s
record Canon (A B : Set) : Set where
  field embed : A → B
open Canon {{...}} using (embed)
data Wrap : Set where
  wrap : Nat → Wrap
data Other : Set where
  other : Nat → Other
instance
  canon : Canon Nat Wrap
  canon = record { embed = wrap }
  second : Canon Nat Other
  second = record { embed = other }
unwrap : Wrap → Nat
unwrap (wrap n) = n
count : Nat → Wrap → Nat
count zero w = unwrap w
count (suc n) w = count n w + count n w
data Good : Wrap → Set where
  good : (w : Wrap) → Nat → Good w
grow : Nat → (w : Wrap) → Good w → Good w
grow zero w g = g
grow (suc n) w (good _ k) = grow n w (good w (k + count %d w))
make : Wrap → Σ Wrap Good
make w = w , grow %d w (good w (unwrap w))
opened : (w : Wrap) → (w , grow %d w (good w (unwrap w))) ≡ make w
opened _ = refl
test : (p q : Nat) → make (wrap p) ≡ make (wrap p)
test p q = opened (embed %s)
|}
            equality size rounds rounds argument
        in
        Check.run ~max_steps ~path:"Demo.agda" (Source.of_string source)
      in
      List.iter
        (fun equality ->
          Test.require
            (Result.is_ok (check ~max_steps:40_000 equality (100, 20) "p"))
            "expected the instance before the proofs";
          Test.assert_eq ~expected:Check.Typing
            (Result.get_error (check ~max_steps:100_000 equality (2, 2) "q"))
              .kind)
        [ builtin; indexed ]);
  it
    "should let the components of a dependent pair fix a contextual class level"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --without-K --lossy-unification #-}\n"
      in
      let claim relation =
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

record Carrier {a : Level} (A : Set (lsuc a)) : Set (lsuc a) where
  field
    El : A → Set a
    R : (x : A) → El x → El x → Set a

open Carrier {{...}}

O : (a : Level) → Set (lsuc a)
O a = Σ (Set a) (λ X → X → X → Set a)

instance
  base : {a : Level} → Carrier (O a)
  base .El = fst
  base .R = snd

part : {a : Level} → (X : O a) → El X → O a
part X x = Σ (El X) (R X x) , (λ y z → R X (fst y) (fst z))

variable a : Level

_×_ : ∀ {i j} → Set i → Set j → Set (i ⊔ j)
A × B = Σ A (λ _ → B)

test : (X : O a) (x : El X) (Y : O a) →
       Y ≡ part X x →
       (Y ≡ part X x) × (El (part X x) ≡ Σ (El X) (λ y → |}
        ^ relation ^ {|))
test X x Y p = p , refl
|}
      in
      accepts ~options ~bare:true (claim "R X x y");
      rejects ~options ~bare:true (claim "R X y x") "!=<");
  it "should expose completed let instances to later bindings only" (fun () ->
      let source members =
        {|
module test where
data A : Set where
  seed : A
data B : Set where
  done : B
postulate
  step : {{_ : A}} → A → B
  finish : {{_ : B}} → A
test : A
test =
  let instance
        |}
        ^ members ^ {|
  in finish
|}
      in
      accepts ~bare:true (source "first = seed\n        second = step seed");
      accepts ~bare:true
        (source "first : A\n        first = seed\n        second = step seed");
      rejects ~bare:true
        (source "second = step seed\n        first = seed")
        "No instance of type A");
  it "should prefer a constant product over an arbitrary dependent pair"
    (fun () ->
      let source a b =
        {|
open import Agda.Builtin.Sigma using (Σ)
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record S (F : Nat → Set) : Set where
  field code : Nat
open S using (code)
instance
  dep : ∀ {A} {B : A → Set} → S (λ _ → Σ A B)
  dep .code = zero
  {-# OVERLAPS dep #-}
  pair : ∀ {A B : Set} → S (λ _ → Σ A (λ _ → B))
  pair .code = suc zero
  {-# OVERLAPPING pair #-}
use : ∀ {A : Set} → ⦃ S (λ _ → A) ⦄ → A → Nat
use ⦃ s ⦄ _ = code s
constant : ∀ {A B} (x : Σ A (λ _ → B)) → use x ≡ |}
        ^ a
        ^ {|
constant x = refl
dependent : ∀ {A} {B : A → Set} (x : Σ A B) → use x ≡ |}
        ^ b ^ {|
dependent x = refl
|}
      in
      accepts ~bare:true (source "suc zero" "zero");
      rejects ~bare:true (source "zero" "zero") "1 ≡ 1 !=< 1 ≡ 0";
      rejects ~bare:true (source "suc zero" "suc zero") "0 ≡ 0 !=< 0 ≡ 1");
  it "should ignore binders introduced after instance registration" (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
instance
  early : Bool
  early = true
  late : Bool
  late = false
  {-# INCOHERENT late #-}
pick : Bool → Bool → Bool → Bool → Bool
pick a b c d = a
{-# INCOHERENT early #-}
auto : {A : Set} → ⦃ A ⦄ → A
auto ⦃ x ⦄ = x
picked : auto {Bool} ≡ true
picked = refl
|});
  it "should count local binders when ordering incoherent globals" (fun () ->
      let modules =
        [
          ( "Early",
            {|module Early where
open import Agda.Builtin.Bool
postulate p q : Bool
instance
  early : Bool
  early = true
  {-# INCOHERENT early #-}
|}
          );
          ( "Late",
            {|module Late where
open import Agda.Builtin.Bool
pick : Bool → Bool → Bool → Bool → Bool → Bool → Bool
pick a b c d e f = a
instance
  late : Bool
  late = false
  {-# INCOHERENT late #-}
|}
          );
        ]
      in
      let source imports value =
        imports
        ^ {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
auto : {A : Set} → ⦃ A ⦄ → A
auto ⦃ x ⦄ = x
picked : auto {Bool} ≡ |}
        ^ value ^ "\npicked = refl\n"
      in
      List.iter
        (fun imports ->
          accepts ~modules ~bare:true (source imports "true");
          rejects ~modules ~bare:true (source imports "false")
            "true ≡ true !=< true ≡ false")
        [
          "open import Early\nopen import Late";
          "open import Late\nopen import Early";
        ]);
  it "should compare incoherent globals in their defining modules" (fun () ->
      let modules =
        [
          ( "Early",
            {|module Early where
open import Agda.Builtin.Bool
instance
  early : Bool
  early = true
  {-# INCOHERENT early #-}
|}
          );
          ( "Late",
            {|module Late where
open import Agda.Builtin.Bool
id : Bool → Bool
id b = b
keep : Bool → Bool → Bool
keep x y = x
instance
  late : Bool
  late = false
  {-# INCOHERENT late #-}
|}
          );
        ]
      in
      let source imports value =
        imports
        ^ {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
auto : {A : Set} → ⦃ A ⦄ → A
auto ⦃ x ⦄ = x
picked : auto {Bool} ≡ |}
        ^ value ^ {|
picked = refl
|}
      in
      let early = "open import Early\nopen import Late" in
      let late = "open import Late\nopen import Early" in
      accepts ~modules ~bare:true (source early "true");
      accepts ~modules ~bare:true (source late "true");
      rejects ~modules ~bare:true (source late "false")
        "true ≡ true !=< true ≡ false")
