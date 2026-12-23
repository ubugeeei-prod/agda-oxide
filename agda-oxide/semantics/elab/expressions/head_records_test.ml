let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head records" @@ fun it ->
  Written_records_test.register it;
  it "should copy erased fields in their own quantity during record updates"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K --erasure #-}\n" in
      let source update =
        {|
data N : Set where
  z s : N
record R : Set where
  no-eta-equality
  field live : N
        @0 ghost : N
open R using (live; ghost)
copy : R → R
copy r = r
update : R → R
update r = record |}
        ^ update
      in
      accepts ~bare:true ~options (source "r { live = s }");
      accepts ~bare:true ~options (source "(copy r) { live = s }");
      accepts ~bare:true ~options (source "r { ghost = ghost r }");
      rejects ~bare:true ~options
        (source "r { live = ghost r }")
        "Identifier ghost is declared erased");
  it "should infer the whole bundle when applying a solved projection"
    (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source goal evidence =
        Printf.sprintf
          {|open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
postulate Law : (Nat → Nat) → Set
Bundle = Σ (Nat → Nat) Law
run : Bundle → Nat → Nat
run (f , p) = f
evidence : (e : Bundle) → Law (run e)
evidence = snd
postulate cancel : (f : Nat → Nat) → Law f → {x y : Nat} → f x ≡ f y → x ≡ y
recover : (e : Bundle) (x y : Nat) → run e x ≡ run e y → %s
recover e x y r = cancel _ %s r
|}
          goal evidence
      in
      let infer = source "x ≡ y" "(evidence _)" in
      accepts ~options infer;
      rejects ~options:"{-# OPTIONS --without-K #-}\n" infer
        "unsolved metavariable";
      rejects ~options (source "y ≡ x" "(evidence _)") "!=<";
      rejects ~options (source "x ≡ y" "_") "unsolved metavariable");
  it "should check each written record field at its own quantity" (fun () ->
      let source proof live =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Bool using (Bool; true)
record Source : Set where
  field p : Bool
record Target : Set where
  field
    @0 proof : Bool
    live : Bool
test : @0 Source → Target
test src = record { proof = %s ; live = %s }
|}
          proof live
      in
      accepts ~bare:true (source "src .Source.p" "true");
      rejects ~bare:true
        (source "src .Source.p" "src .Source.p")
        "VariableIsErased";
      rejects ~bare:true (source "_" "true") "unsolved metavariable";
      rejects ~bare:true (source "src" "true") "!=<");
  it "should check the input witness before projecting a nested application"
    (fun () ->
      let source index value =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

data Code : Set where
  n : Code
  _⇒_ : Code → Code → Code

postulate
  T : Code → Set
  app : ∀ {a b} → T (a ⇒ b) → T a → T b
  z : T n
  s : T (n ⇒ n)

V : Code → Set
V n = Nat
V (a ⇒ b) = Σ (T (a ⇒ b)) (λ _ → V a → V b)

lit : ∀ {a} → V a → T a
lit {n} zero = z
lit {n} (suc m) = app s (lit m)
lit {a ⇒ b} p = fst p

R : ∀ {a} → T a → V a → Set
R {n} t m = t ≡ lit m
R {a ⇒ b} t f = Σ (t ≡ lit {a ⇒ b} f) (λ _ → ∀ {u x} → R {a} u x → R {b} (app t u) (snd f x))

use : ∀ {a b} {t : T (a ⇒ b)} {f : V (a ⇒ b)} {u : T a} {x : V a}
    → R t f → R u x → R (app t u) (snd f x)
use (_ , k) p = k p

test : ∀ {a} {t : T (n ⇒ (a ⇒ a))} {f : V (n ⇒ (a ⇒ a))}
       {u : T a} {x : V a} (m : Nat)
     → R t f → R u x → R (app (app t (lit %s)) u) (snd (snd f %s) x)
test m q p = use (use q refl) p
|}
          index value
      in
      accepts ~bare:true (source "m" "m");
      rejects ~bare:true (source "(suc m)" "m") "!=<";
      rejects ~bare:true (source "m" "(suc m)") "!=<");
  it "should infer hidden arguments of a projected map from a later record"
    (fun () ->
      let source carrier image =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Primitive

E : {a b : Level} → Set a → Set b → Set (a ⊔ b)
E A B = Σ (A → B) (λ _ → Nat)

T = Σ ({x y : Nat} → x ≡ y → x ≡ y) (λ _ → Nat)

law : ({x y : Nat} → x ≡ y → x ≡ y) → Set
law F = F {zero} {zero} refl ≡ refl

postulate
  use : {B : Set} (C : B → Set) (e : E Nat B) → Σ B C
  pack : E Nat %s

test : Σ T (λ t → law (λ f → fst t f))
test = use (λ t → law (λ f → %s)) pack
|}
          carrier image
      in
      accepts ~bare:true (source "T" "fst t f");
      rejects ~bare:true (source "T" "f") "!=<";
      rejects ~bare:true (source "Nat" "fst t f") "!=<");
  it "should infer the forward map before checking the two inverse laws"
    (fun () ->
      let source left right =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat

postulate op : {A : Set} {x y : A} → x ≡ y → y ≡ y

Iso : {A B : Set} → (A → B) → Set
Iso {A} {B} f = Σ (Σ (B → A) (λ g → (x : B) → f (g x) ≡ x))
                (λ _ → Σ (B → A) (λ g → (x : A) → g (f x) ≡ x))

prove : {A B : Set} {f : A → B} (g : B → A) →
        ((x : B) → f (g x) ≡ x) → ((x : A) → g (f x) ≡ x) → Iso f
prove g h k = (g , h) , (g , k)

module _ (T : Σ Set (λ A → A)) where
  X = Σ (fst T) (λ a → a ≡ snd T)
  Y = Σ (snd T ≡ snd T) (λ _ → Nat)
  F : X → Y
  F (a , p) = op p , zero
  G : Y → X
  G (q , r) = snd T , q

  postulate
    h : (x : Y) → F (G x) ≡ %s
    k : (x : X) → G (F x) ≡ %s

  test : Iso F
  test = prove G h k
|}
          left right
      in
      accepts ~bare:true (source "x" "x");
      rejects ~bare:true (source "F (G x)" "x") "!=<";
      rejects ~bare:true (source "x" "G (F x)") "!=<");
  it
    "should check record fields in dependency order despite reversed \
     assignments" (fun () ->
      let source element =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat; zero)

record Pair : Set₁ where
  field
    carrier : Set
    element : carrier

value : Pair
value = record { element = %s ; carrier = Nat }
|}
          element
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "true") "!=<")
