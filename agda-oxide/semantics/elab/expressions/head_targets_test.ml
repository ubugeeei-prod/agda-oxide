let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head targets" @@ fun it ->
  it "should infer both images before comparing projections under a section"
    (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source first tail proof =
        Printf.sprintf
          {|open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.List using (List; []; _∷_)
data Other : Set where
  _∷_ : Nat → Other → Other

data _≡_ {A : Set} : A → A → Set where
  refl : {x : A} → x ≡ x

LC : {X Y : Set} → (X → Y) → Set
LC f = ∀ {x y} → f x ≡ f y → x ≡ y

module _ (A : Set) where
  Pair : A → Set
  Pair a = Σ A (λ _ → a ≡ a)
  get : (a : A) → Pair a → A
  get _ = fst
  postulate
    join : {a : A} → LC (get a)
postulate
  ap : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
  ap₂ : {X Y Z : Set} (f : X → Y → Z) {x x' : X} {y y' : Y}
      → x ≡ x' → y ≡ y' → f x y ≡ f x' y'

example : (n : Nat) (p q : n ≡ n) →
  _≡_ {List (Σ Nat (λ _ → Pair Nat n))} ((n , (zero , p)) ∷ []) ((n , (%s , q)) ∷ %s)
example n p q = ap₂ _∷_ (ap (n ,_) (join Nat %s)) refl
|}
          first tail proof
      in
      accepts ~bare:true ~options (source "zero" "[]" "refl");
      rejects ~bare:true ~options (source "n" "[]" "refl") "!=<";
      rejects ~bare:true ~options
        (source "zero" "((n , (zero , q)) ∷ [])" "refl")
        "!=<";
      rejects ~bare:true ~options (source "zero" "[]" "_") "unsolved");
  it "should recover distinct pair endpoints before checking their images"
    (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source first =
        Printf.sprintf
          {|open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Nat using (Nat; zero)

data _≡_ {A : Set} : A → A → Set where
  refl : {x : A} → x ≡ x

module _ (A B : Set) where
  Pair = Σ A (λ _ → B)
  get : Pair → A
  get = fst

  postulate
    join : {x y : Pair} → get x ≡ get y → x ≡ y

example : (n : Nat) → (zero , zero) ≡ (%s , n)
example n = join Nat Nat refl
|}
          first
      in
      accepts ~bare:true ~options (source "zero");
      rejects ~bare:true ~options (source "n") "!=<");
  it "should check a section before the pointwise proof of its argument"
    (fun () ->
      let source ?(reverse = false) ?(body = "inv (q _) (g _)") ?(proof = "law")
          apply section =
        let pair f = if reverse then "(" ^ f ^ " , u)" else "(u , " ^ f ^ ")" in
        Printf.sprintf
          {|
{-# OPTIONS --erasure #-}
module test where
open import Agda.Builtin.Sigma
infixr 0 _$_
_$_ : ∀ {a b} {A : Set a} %s
f $ x = f x

record Lift (A : Set) : Set where
  constructor lift
  field lower : A
open Lift

module M (R : ∀ {l} {X : Set l} → X → X → Set l)
         (I S : Set) (h : S → I) (A B : I → Set) where
  infix 4 _≡_
  _≡_ : ∀ {l} {X : Set l} → X → X → Set l
  _≡_ = R
  postulate
    cong : ∀ {a b} {A : Set a} {B : Set b} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
    inv : {X Y : Set} → X ≡ Y → Y → X
    w : (∀ i → A i ≡ B i) → ∀ i → A i ≡ B i
    family : ∀ i → A i ≡ B i
  lemma : ∀ i → A i ≡ B i
  lemma i = w family i
  postulate
    combine : (i : I) → A i ≡ B i → A i ≡ B i
    law : (λ i → combine i (family i)) ≡ lemma
    ext : {X : Set} {P : X → Set} {f g : (x : X) → P x} → ((x : X) → f x ≡ g x) → f ≡ g
  test : (u v : S) (g : (s : Lift S) → B (h (lower s))) →
    %s ≡ %s
  test u v g = cong (%s) $ ext λ x → cong (λ (q : ∀ i → A i ≡ B i) → %s) $ %s
|}
          apply
          (pair
             "(λ x → inv (combine (h (lower x)) (family (h (lower x)))) (g x))")
          (pair "(λ x → inv (lemma (h (lower x))) (g x))")
          section body proof
      in
      let check apply =
        accepts ~bare:true (source apply "u ,_");
        accepts ~bare:true (source ~reverse:true apply "_, u");
        rejects ~bare:true (source apply "v ,_") "!=<";
        rejects ~bare:true (source ~reverse:true apply "_, v") "!=<";
        rejects ~bare:true
          (source ~body:"inv (lemma _) (g _)" apply "u ,_")
          "!=<";
        rejects ~bare:true
          (source ~body:"inv (q _) (g (lift v))" apply "u ,_")
          "!=<";
        rejects ~bare:true (source ~body:"_" apply "u ,_") "unsolved";
        rejects ~bare:true (source ~proof:"_" apply "u ,_") "unsolved"
      in
      check "{B : Set b} → (A → B) → A → B";
      check "{@0 B : A → Set b} → ((x : A) → B x) → (x : A) → B x");
  it "should infer an inverse without specializing hidden fields of the map"
    (fun () ->
      let options = "{-# OPTIONS --cubical-compatible --safe #-}\n" in
      let source arguments =
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
Proof : Set → Set
Proof A = {x y : A} → (a b : x ≡ y) → a ≡ b

record G : Set₁ where
  field
    A : Set
    p : Proof A

Pack : Set₁
Pack = Σ Set Proof

record Iso (A B : Set₁) : Set₁ where
  constructor iso
  field
    f : A → B
    g : B → A
    fg : ∀ x → f (g x) ≡ x
    gf : ∀ x → g (f x) ≡ x

by-refl : {A : Set₁} → (x : A) → x ≡ x
by-refl _ = refl

mk : {A B : Set₁} → (f : A → B) → (g : B → A) →
     (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → Iso A B
mk f g fg gf = iso f g fg gf

pair : Iso G Pack
pair = mk |}
        ^ arguments ^ "\n"
      in
      let valid = "(λ g → G.A g , G.p g) " in
      let accept arguments = accepts ~bare:true ~options (source arguments) in
      let reject arguments = rejects ~bare:true ~options (source arguments) in
      accept (valid ^ "_ by-refl by-refl");
      accept (valid ^ "(λ v → record { A = fst v; p = snd v }) by-refl by-refl");
      reject "(λ g → G.A g , G.A g) _ by-refl by-refl" "!=<";
      reject (valid ^ "_ (λ x → x) by-refl") "!=<";
      reject (valid ^ "_ by-refl (λ x → x)") "!=<";
      reject (valid ^ "_ _ _") "unsolved";
      reject (valid ^ "_ by-refl _") "unsolved";
      reject (valid ^ "{_} by-refl by-refl") "unexpected hidden argument";
      let checked = source (valid ^ "_ by-refl by-refl") in
      accepts ~bare:true ~options
        (checked
       ^ {|
record At (A B : Set₁) (f : A → B) : Set₁ where
  field item : Iso A B
at : {A B : Set₁} → (f : A → B) → (g : B → A) →
      (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → At A B f
at f g fg gf = record { item = mk f g fg gf }
indexed : At G Pack (λ g → G.A g , G.p g)
indexed = at {G} {Pack} (λ g → G.A g , G.p g) _ by-refl by-refl
|}
        );
      rejects ~bare:true ~options
        (checked
       ^ {|
record Tagged (A B C : Set₁) : Set₁ where
  field item : Iso A B
tag : {A B : Set₁} → (f : A → B) → (g : B → A) →
      (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → Tagged A B G
tag f g fg gf = record { item = mk f g fg gf }
bad : Tagged G Pack Pack
bad = tag (λ g → G.A g , G.p g) _ by-refl by-refl
|}
        )
        "Tagged G")
