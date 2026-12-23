let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should compare a relation at both fresh indices with its required result"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source candidates =
        {|
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive using (Level; _⊔_; lsuc)
record Refl {a ℓ} {A : Set a} (R : A → A → Set ℓ) : Set (a ⊔ ℓ) where
  no-eta-equality
  field point : ∀ {x} → R x x
instance
  path : ∀ {a} {A : Set a} → Refl {A = A} _≡_
  path .Refl.point {x} i = x
postulate
  act : ∀ {a ℓ} {A : Set a} {R : A → A → Set ℓ} ⦃ r : Refl R ⦄ {x y : A} → x ≡ y → R x y
private variable
  u : Level
  A : Set u
  x y : A
record Order (a ℓ : Level) : Set (lsuc (a ⊔ ℓ)) where
  no-eta-equality
  field
    Ob : Set a
    Le : Ob → Ob → Set ℓ
    unit : Le x x
|}
        ^ candidates ^ {|
  cast : x ≡ y → Le x y
  cast = act
|}
      in
      accepts ~bare:true ~options
        (source
           {|
  instance
    local : Refl Le
    local .Refl.point = unit
|});
      rejects ~bare:true ~options (source "") "No instance of type Refl");
  it "should distinguish interval families from constant path instances"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source pragma same line =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
open import Agda.Primitive.Cubical using (I; i0; i1)
open import Agda.Builtin.Bool using (Bool; false; true)
record Tag {a} (A : Set a) : Set where
  field bit : Bool
open Tag ⦃ ... ⦄
instance
  same : ∀ {a} {A : Set a} {x y : A} → Tag (x ≡ y)
  same .Tag.bit = true
%s
  line : ∀ {a} {A : I → Set a} {x : A i0} {y : A i1} → Tag (PathP A x y)
  line .Tag.bit = false
check : ∀ {a} {A : Set a} {x y : A} → bit {A = x ≡ y} ≡ %s
check i = %s
checkP : ∀ {a} {A : I → Set a} {x : A i0} {y : A i1} → bit {A = PathP A x y} ≡ %s
checkP i = %s
|}
          pragma same same line line
      in
      let overlap = "  {-# OVERLAPPING same #-}" in
      accepts ~bare:true ~options (source overlap "true" "false");
      rejects ~bare:true ~options (source overlap "false" "false") "endpoint i0";
      rejects ~bare:true ~options (source overlap "true" "true") "endpoint i0";
      rejects ~bare:true ~options (source "" "true" "false")
        "Resolve instance argument");
  it "should distinguish a path endpoint from an inner function binder"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source goal tag =
        Printf.sprintf
          {|open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Cubical.Path using (_≡_)
record C (A : Set) : Set where
  no-eta-equality
  field tag : Bool
open C ⦃ ... ⦄
instance
  arrow : {A B : Set} → C (A → B)
  arrow .C.tag = false
  {-# OVERLAPPABLE arrow #-}
  dep : {A : Set} {B : A → Set} → C ((a : A) → B a)
  dep .C.tag = true
  {-# OVERLAPPABLE dep #-}
neg : Bool → Bool
neg true = false
neg false = true
postulate Empty : Set
chosen : tag {A = %s} ≡ %s
chosen i = %s
|}
          goal tag tag
      in
      let dependent = "(x y : Bool) → (x ≡ y → Empty) → x ≡ neg y" in
      let constant = "Bool → (y : Bool) → (true ≡ y → Empty) → true ≡ neg y" in
      accepts ~bare:true ~options (source dependent "true");
      accepts ~bare:true ~options (source "(x y : Bool) → neg x ≡ neg y" "true");
      accepts ~bare:true ~options (source constant "false");
      rejects ~bare:true ~options (source dependent "false") "endpoint i0";
      rejects ~bare:true ~options (source constant "true") "endpoint i0");
  it "should infer local domains without choosing ambiguous evidence" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let prefix =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (Nat)
Act : Bool → Set
Act true = Nat → Nat
Act false = Nat
record Map (b : Bool) (F : Set) : Set where
  infixl 30 _#_
  field _#_ : F → Act b
open Map ⦃ ... ⦄
instance
  mb : Map true Bool
  mb ._#_ _ n = n
|}
      in
      let source extra =
        prefix ^ extra
        ^ {|postulate
  P : Nat → Nat → Set
test : (F G : Bool) → Set
test F G = ∀ x y → P (F # x) (G # y)
|}
      in
      accepts ~options ~bare:true (source "");
      rejects ~options ~bare:true
        (source
           "  other : Map true Bool\n  other ._#_ _ n = Agda.Builtin.Nat.zero\n")
        "candidates mb, other";
      let projected carrier =
        prefix
        ^ {|
record View (A : Set) : Set₁ where
  field El : A → Set
open View ⦃ ... ⦄
instance
  view : View Bool
  view .El _ = |}
        ^ carrier
        ^ {|
postulate
  P : Nat → Nat → Set
test : (F : Bool) → Set
test F = ∀ {n} (x : El F) → P (F # x) n
|}
      in
      accepts ~options ~bare:true (projected "Nat");
      rejects ~options ~bare:true (projected "Bool") "Bool !=< Nat");
  it "should infer the sort of a predicate in a pointwise instance" (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source binders level =
        {|open import Agda.Primitive using (Level; Setω; _⊔_)
record Op {a b c} (A : Set a) (B : Set b) (C : Set c) : Setω where
  field _⇒_ : A → B → C
open Op ⦃ ... ⦄
private variable
  a b c x : Level
  T : Set a
instance
  base : Op (Set a) (Set b) (Set (a ⊔ b))
  base ._⇒_ A B = A → B
  point : {A : Set a} {B : Set b} {C : Set c} {X : Set x} ⦃ op : Op A B C ⦄ →
          Op (X → A) (X → B) (X → C)
  point ._⇒_ f g x = f x ⇒ g x
postulate
  P : {A : Set a} {B : Set b} → (A → B → Set c) → Set (a ⊔ b ⊔ c)
  test : |}
        ^ binders ^ {| → P |} ^ level ^ {| (R ⇒ S) → Set
|}
      in
      List.iter
        (fun binders ->
          accepts ~options ~bare:true (source binders "");
          rejects ~options ~bare:true
            (source binders "{c = Agda.Primitive.lsuc c}")
            "unsolved constraint")
        [
          "{A : Set a} {B : Set b} (R S : A → B → Set c)";
          "(R S : T → T → Set c)";
        ]);
  it "should let later composition premises determine an open join" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let law output =
        {|open import Agda.Primitive using (Level; _⊔_; Setω)
record Comp {a b c i j k} {A : Set a} {B : Set b} {C : Set c}
            (X : A → B → Set i) (Y : B → C → Set j) (Z : A → C → Set k) : Setω where
  no-eta-equality
record Assoc {a b c d i j k u v w} {A : Set a} {B : Set b} {C : Set c} {D : Set d}
             (X : A → B → Set i) (Y : B → C → Set j) (Z : C → D → Set k)
             (U : A → C → Set u) (V : B → D → Set v) (W : A → D → Set w)
             ⦃ xy : Comp X Y U ⦄ ⦃ yz : Comp Y Z V ⦄
             ⦃ xv : Comp X V W ⦄ ⦃ uz : Comp U Z W ⦄ : Setω where
private variable
  a b c d i j k : Level
instance
  comp : Comp {A = Set a} {B = Set b} {C = Set c}
    (λ A B → A → B → Set i) (λ B C → B → C → Set j)
    (λ A C → A → C → Set (i ⊔ b ⊔ j))
  comp = record {}
law : Assoc {A = Set a} {B = Set b} {C = Set c} {D = Set d}
  (λ A B → A → B → Set i) (λ B C → B → C → Set j) (λ C D → C → D → Set k) _ _ |}
        ^ output ^ {|
law = record {}
|}
      in
      accepts ~options ~bare:true (law "_");
      rejects ~options ~bare:true (law "(λ A D → A → D → Set i)") "No instance")
