let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should let the body determine a family level below a section parameter"
    (fun () ->
      let source level body =
        Printf.sprintf
          {|
{-# OPTIONS --without-K #-}
module test where
open import Agda.Primitive using (Level; _⊔_)
variable
  a p : Level
  A : Set a
  P : A → Set p

module _ {a : Level} (M : Set a → Set a) where
  postulate
    W : ∀ {i j} (X : Set i) → (X → Set j) → Set (i ⊔ j)
    take : {X : Set a} (B : X → %s) → M (W X B) → M (W X B)
  test : M (W (M A) P) → M (W (M A) P)
  test %s
|}
          level body
      in
      accepts ~bare:true (source "Set a" "{P = Q} = take Q");
      accepts ~bare:true (source "Set" "{P = Q} = take Q");
      rejects ~bare:true (source "Set a" "x = x") "unsolved metavariable");
  it "should share the sort of a family inherited by the inverse of a split"
    (fun () ->
      let source proof =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
variable
  a b c : Level
  A : Set a
  B : Set b
  f g p q : A
infixr 2 _⊎_
data _⊎_ (A : Set a) (B : Set b) : Set (a ⊔ b) where
  inl : A → A ⊎ B
  inr : B → A ⊎ B
merge : {C : A ⊎ B → Set c} → ((x : A) → C (inl x)) → ((y : B) → C (inr y)) → (z : A ⊎ B) → C z
merge f g (inl x) = f x
merge f g (inr y) = g y
variable
  P : A ⊎ B → Set c
_×_ : Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)
split : ((z : A ⊎ B) → P z) → ((x : A) → P (inl x)) × ((y : B) → P (inr y))
split h = (λ x → h (inl x)) , (λ y → h (inr y))
back :
  Σ (((x : A) → P (inl x)) × ((y : B) → P (inr y))) (λ e → e ≡ q) →
  Σ ((z : A ⊎ B) → P z) (λ h → split h ≡ q)
back ((f , g) , p) = merge f g , p
_ : back ((f , g) , p) ≡ (merge f g , p)
_ = %s
|}
          proof
      in
      accepts ~bare:true (source "refl");
      rejects ~bare:true (source "_") "unsolved");
  it "should identify hidden eta records only when every field agrees"
    (fun () ->
      let source ?(eta = "") ?(extra = "")
          ?(family = "(i : Nat) → Σ (A R i) (B R i)") body =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; _⊔_; lsuc)
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
record F (p : Level) : Set (lsuc p) where
%s  field
    A : Nat → Set p
    B : ∀ i → A i → Set p
%sopen F
private variable
  p : Level
  R : F p
T : F p → Set p
T R = %s
private variable
  X Y : T R
test : {F' : F p} → T F' → T F' → Set p
test x y = x ≡ y
law : test X Y → test Y X
%s
|}
          eta extra family body
      in
      let law = "law refl = refl" in
      accepts ~bare:true (source law);
      accepts ~bare:true
        (source ~family:"(i : Nat) → Nat → Σ (A R i) (B R i)" law);
      rejects ~bare:true (source "law a = refl") "!=<";
      rejects ~bare:true (source ~extra:"    extra : Nat\n" law) "unsolved";
      rejects ~bare:true (source ~eta:"  no-eta-equality\n" law) "unsolved";
      rejects ~bare:true
        (source ~family:"Σ (A R zero) (B R zero)" law)
        "unsolved");
  it "should inherit the domain and an eta-expanded family in order" (fun () ->
      let source family =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
private variable
  A : Set
  m f : A
module D (F M : Set → Set) where
  postulate
    η : {A : Set} → A → F A
    stable : {A : Set} → M A → F A → A
  op : {A : Set} {P : A → Set} →
       ((x : A) → M (P x)) → ((x : A) → F (P x)) → F ((x : A) → P x)
  op m f = η (λ x → stable (m x) (f x))
  law : op m f ≡ η (λ x → stable (m x) (f x))
  law = refl
  use : (A : Set) (P : A → Set) (m : (x : A) → M (P x)) (f : (x : A) → F (P x)) →
    op m f ≡ η (λ x → stable (m x) (f x))
  use A P m f = law {A} {%s} {m} {f}
|}
          family
      in
      accepts ~bare:true (source "P");
      rejects ~bare:true (source "λ _ → A") "!=< A → M A");
  it "should infer a constant codomain from a generalized argument" (fun () ->
      let source proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level)
private variable
  a : Level
  A B : Set a
  s f x : A
module D (a : Level) (F : Set a → Set a) where
  postulate
    η : A → F A
    rec : (F B → B) → (A → B) → F A → B
    rule : {A B : Set a} {s : F B → B} {f : A → B} {x : A} →
      s (η (f x)) ≡ f x → rec s f (η x) ≡ f x
  opaque
    law : s (η (f x)) ≡ f x → rec s f (η x) ≡ f x
    law {s = s} = %s
|}
          proof
      in
      accepts ~bare:true (source "rule {s = s}");
      rejects ~bare:true (source "λ _ → refl") "!=< rec");
  it "should keep written universe levels distinct from fixed levels" (fun () ->
      let source level domain =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level)
variable b : Level
module D (a : Level) (F : Set %s → Set a) where
  postulate
    law : (Q : Set %s) → F Q
|}
          level domain
      in
      accepts ~bare:true (source "a" "a");
      List.iter
        (fun level ->
          rejects ~bare:true (source level "b")
            "a written universe level cannot be fixed")
        [ "a"; "" ]);
  it "should infer the result level of a family after freezing its applications"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source binder argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level)
private variable
  a b c p : Level
  A B : Set a
  x : A
  P Q : A → Set p
_∘_ :
  {@0 B : A → Set b} {@0 C : {x : A} → B x → Set c} →
  (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
  ((x : A) → C (g x))
f ∘ g = λ x → f (g x)
module D (a b : Level) (F : Set a → Set a) where
  postulate
    map : (A → B) → F A → F B
    run : {A : Set a} {P : A → Set a} →
      F ((x : A) → P x) → ((x : A) → F (P x))
    elim : {A : Set a} {P : F A → Set a} → (x : F A) → P x
  law :
    %s{f : ∀ {x} → P x → Q x} {g : F ((x : A) → P x)} →
    run (map (f ∘_) g) x ≡ map f (run g x)
  law {x = x} %s{f} {g} =
    elim {P = λ g → run (map (f ∘_) g) x ≡ map f (run g x)} g
|}
          binder argument
      in
      accepts ~bare:true ~options (source "" "");
      rejects ~bare:true ~options
        (source "{Q : A → Set b} " "{Q} ")
        "Set b !=< Set a");
  it "should inherit endpoints of a relation projected through a record"
    (fun () ->
      let source proof =
        {|{-# OPTIONS --hidden-argument-puns #-}
module Test where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Primitive using (Level)
record Relation : Set₁ where
  no-eta-equality
  field R : {A : Set} → A → A → Set
record Theory : Set₁ where
  no-eta-equality
  field rel : Relation
private
  variable
    a : Level
    A : Set a
    eq : A
module M (t : Theory) where
  open Relation (Theory.rel t)
  postulate
    use : {x y : Bool} → R x y → Bool
    lemma : {x y : Bool} (e : R x y) → use e ≡ use e
  test : (a b : Bool) → use eq ≡ use eq
  test {eq} a b = |}
        ^ proof
      in
      accepts ~bare:true (source "lemma eq");
      rejects ~bare:true (source "lemma {x = true} eq") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should inherit a projected carrier outside the law's local binder"
    (fun () ->
      let source arguments =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
private variable
  A B : Set
  x : A
record Mod : Set₁ where
  field F : Set → Set
module D (M : Mod) where
  open Mod M
  postulate
    op : {A B : Set} → F A → B → F A
  opaque
    law : {y : B} → op x y ≡ op x y
    law = refl
  use : (A B : Set) (x : F A) (y : B) → op x y ≡ op x y
  use A B x y = law %s {x} {y}
|}
          arguments
      in
      accepts ~bare:true (source "{B} {A}");
      rejects ~bare:true (source "{A} {B}") "M .F A !=< M .F B");
  it "should share the universe of a carrier inherited by an opaque law"
    (fun () ->
      let source proof =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level)
private variable
  a : Level
  A B : Set a
  m f x : A
record Mod (a : Level) : Set (Agda.Primitive.lsuc a) where
  field
    Modal : Set a → Set a
module D (M : Mod a) where
  open Mod M
  opaque
    rec : Modal B → (A → B) → A → B
    rec _ f = f

    law : rec m f x ≡ f x
    law = |}
        ^ proof ^ "\n"
      in
      accepts ~bare:true (source "refl");
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should inherit a pair's carriers together with their universe levels"
    (fun () ->
      let source arguments =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Primitive
variable
  a c d : Level
  A B : Set a
  p : A
flip : {C : A → B → Set c} → ((x : A) (y : B) → C x y) → ((y : B) (x : A) → C x y)
flip f x y = f y x
map : {P : A → Set c} {Q : B → Set d} (f : A → B) → (∀ {x} → P x → Q (f x)) → Σ A P → Σ B Q
map f g (x , y) = f x , g y
swap : {P : A → B → Set c} {Q : A → B → (∀ x y → P x y) → Set d} →
  Σ (∀ x y → P x y) (λ f → ∀ x y → Q x y f) →
  Σ (∀ y x → P x y) (λ f → ∀ y x → Q x y (flip f))
swap (f , g) = flip f , flip g
law : swap p ≡ map flip flip p
law = refl
use : ∀ {a b c d} {A : Set a} {B : Set b} {P : A → B → Set c}
  {Q : A → B → (∀ x y → P x y) → Set d}
  (p : Σ (∀ x y → P x y) (λ f → ∀ x y → Q x y f)) →
  swap p ≡ map flip flip p
use {a} {b} {c} {d} {A} {B} {P} {Q} p = law %s {P} {Q} {p}
|}
          arguments
      in
      accepts (source "{a} {A} {b} {B} {c} {d}");
      rejects (source "{a} {b} {c} {d} {A} {B}") "Level !=< Set");
  it "should bind the carrier level before selecting a function notation"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical --erasure #-}\n" in
      let source instance carrier =
        Printf.sprintf
          {|open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Cubical.Equiv using (isEquiv; equiv-proof)
data Empty : Set where
record Neg {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  field
    neg : (X : A) → B
open Neg ⦃ ... ⦄ using (neg)
instance
  arrow : %s
  arrow .Neg.neg X = X → Empty
private variable
  u : Level
  X : %s
test : {f : neg X} → isEquiv f
test .equiv-proof ()
|}
          instance carrier
      in
      accepts ~bare:true ~options (source "∀ {u} → Neg (Set u) (Set u)" "Set u");
      accepts ~bare:true ~options (source "Neg Set Set" "Set");
      rejects ~bare:true ~options
        (source "Neg Set Set" "Set u")
        "No instance of type Neg");
  it "should use the projected sort of an assigned family domain" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source domain body =
        Printf.sprintf
          {|open import Agda.Primitive using (Level; Setω; lsuc)
open import Agda.Builtin.Sigma using (Σ; _,_)
record Underlying {ℓ} (T : Set ℓ) : Setω where
  field
    level : Level
    carrier : T → Set level
open Underlying ⦃ ... ⦄ using (level; carrier)
private variable
  a b : Level
  A : Set a
  B : %s → Set b
instance
  atType : Underlying (Set a)
  atType {a} .level = a
  atType .carrier x = x
pick : (∀ x → B x) → Σ (carrier A) B → A
pick f (x , y) = %s
|}
          domain body
      in
      accepts ~bare:true ~options (source "A" "x");
      rejects ~bare:true ~options (source "Set a" "x") "unsolved constraint";
      rejects ~bare:true ~options (source "A" "y") "B x !=< A");
  it "should retain an earlier level identified during signature retry"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source arguments =
        Printf.sprintf
          {|open import Agda.Primitive using (Level; _⊔_)
open import Agda.Primitive.Cubical using (primTransp; i0)
open import Agda.Builtin.Cubical.Path using (_≡_)
private variable
  ℓ : Level
  A : Set ℓ
record Refl {u v} {X : Set u} (_~_ : X → X → Set v) : Set (u ⊔ v) where
  no-eta-equality
  field refl : ∀ {x} → x ~ x
open Refl ⦃ ... ⦄ using (refl)
instance
  r : ∀ {u} {X : Set u} → Refl {X = X} (λ x y → x ≡ y)
  r .refl {x} _ = x
record Rel (X Y : Set ℓ) : Set ℓ where
  constructor pack
  field run : X → Y
pick : {X Y : Set ℓ} → X ≡ Y → Rel X Y
pick p = pack (λ x → primTransp (λ i → p i) i0 x)
test : pick (refl {x = A}) ≡ pack (λ x → x)
test {A = A} i = pack (λ x → primTransp (λ _ → A) %s)
|}
          arguments
      in
      accepts ~bare:true ~options (source "i x");
      rejects ~bare:true ~options (source "i0 x") "at the endpoint i1";
      rejects ~bare:true ~options (source "i _") "unsolved metavariable");
  it "should delay a carrier's implicit level through instance projection"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical --erasure --postfix-projections #-}\n"
      in
      let source domain level =
        Printf.sprintf
          {|open import Agda.Primitive using (Level; Setω; lsuc)
open import Agda.Builtin.Sigma using (Σ; fst)
record Underlying {ℓ} (T : Set ℓ) : Setω where
  field
    level : Level
    carrier : T → Set level
open Underlying ⦃ ... ⦄ using (level; carrier)

private variable
  a b : Level
  A : Set a
  B : %s → Set b

instance
  atType : Underlying (Set a)
  atType {a} .level = a
  atType .carrier x = x
  underlying : ⦃ ua : Underlying A ⦄ → Underlying (Σ (carrier A) B)
  underlying ⦃ ua ⦄ .level = %s
  underlying .carrier x = carrier (x .fst)
|}
          domain level
      in
      accepts ~options ~bare:true (source "A" "ua .level");
      rejects ~options ~bare:true
        (source "Set b" "ua .level")
        "unsolved constraint";
      rejects ~options ~bare:true (source "A" "lsuc (ua .level)") "!=< lsuc")
