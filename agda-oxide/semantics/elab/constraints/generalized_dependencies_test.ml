let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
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
      rejects ~options ~bare:true (source "A" "lsuc (ua .level)") "!=< lsuc");
  it
    "should retain an erased record index after resolving its instance receiver"
    (fun () ->
      let source =
        {|{-# OPTIONS --erasure #-}
module geneta where
data N : Set where z : N
record Key : Set where
  constructor key
  field
    @0 tag : N
    val : N
record Global : Set where
  no-eta-equality
  field
    F : Key → N
record Family (@0 n : N) : Set where
  field u : N
@0 P : {{@0 g : Global}} → Key → Set
P {{g}} k = Family (Global.F g k)
data Branch {{@0 g : Global}} (@0 x : N) {@0 k : Key} (@0 v : P k) : Set where node : Branch x v
module _ {{@0 g : Global}} where
  variable
    @0 k : Key
    @0 v : P k
    @0 x y : N
  dup : N → Branch x {k} v → Branch y v
|}
      in
      let call =
        {|
  call : {@0 k : Key} {@0 v : P k} → Branch z {k} v → Branch z {k} v
  call a = dup z a
|}
      in
      let named = source ^ "  dup {k = k} n node = node\n" in
      accepts ~bare:true (named ^ call);
      accepts ~bare:true (source ^ "  dup n node = node\n" ^ call);
      rejects ~bare:true (source ^ "  dup {k = k} n node = z\n") "!=<";
      rejects ~bare:true
        (source ^ "  dup {missing = k} n node = node\n")
        "unexpected hidden argument pattern";
      rejects ~bare:true
        (named ^ call ^ "  leak : Branch z {k} v → Key\n  leak {k = k} a = k\n")
        "VariableIsErased");
  it "should infer a family after generalizing its universe levels" (fun () ->
      let declarations =
        {|
module Demo where
open import Agda.Primitive using (Level)

variable
  l m : Level

postulate
  family : {l m : Level} {A : Set l} {B : A → Set m} (x y : A) → B x → B y
  Witness : {m : Level} {S T : Set m} → (S → T) → Set m
  witness : {l m : Level} {A : Set l} {B : A → Set m} (x y : A) → Witness (family {B = B} x y)
|}
      in
      let signature =
        {|recovered : {A : Set l} {B : A → Set m} (x y : A) → Witness (family x y)
|}
      in
      accepts ~bare:true
        (declarations ^ signature ^ "recovered {B = B} = witness {B = B}\n");
      rejects ~bare:true
        (declarations ^ "postulate " ^ signature)
        "unsolved metavariable");
  it "should keep a generalized record index available by its written name"
    (fun () ->
      let source =
        {|
{-# OPTIONS --hidden-argument-puns #-}
module test where
data B : Set where
  yes no : B
record C : Set where
  field n m : B
data D (c : C) : Set where
  d : D c
data T {c : C} (x : D c) : Set where
  t : T x
variable
  c : C
  x : D _
f : T {c} x
|}
      in
      let use index =
        source
        ^ {|
f {c} = t
v w : C
v = record { n = yes ; m = no }
w = record { n = no ; m = yes }
example : T {v} d
example = f {c = |}
        ^ index ^ "} {x = d}\n"
      in
      accepts ~bare:true (use "v");
      accepts ~bare:true (source ^ "f {c} {x} = t\n");
      rejects ~bare:true (use "w") "!=< T";
      rejects ~bare:true (source ^ "f {m} = t\n")
        "unexpected hidden argument pattern";
      rejects ~bare:true (source ^ "f {c} = c\n") "C !=< T");
  it "should generalize an inherited index after a split defines a slot"
    (fun () ->
      let source arguments =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data C : Nat → Set where
  z : C zero
  s : ∀ {n} → C n → C (suc n)
variable
  v : C _
opaque
  f : ∀ {n} → C n → Nat
  f z = helper %s refl
    where
    helper : v ≡ v → Nat
    helper _ = zero
  f (s _) = zero
|}
          arguments
      in
      accepts ~bare:true (source "{zero} {z}");
      accepts ~bare:true (source "{suc zero} {s z}");
      rejects ~bare:true (source "{suc zero} {z}") "C 0 !=< C 1";
      rejects ~bare:true (source "{zero} {s z}") "C 1 !=< C 0");
  it "should preserve the argument of a written family" (fun () ->
      let law goal =
        {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_)
private
  variable
    A : Set
    P : A → Set
    x : A
    f : (a : A) → P a

test : (a : A) → (p : P a) → |}
        ^ goal ^ " → " ^ goal ^ "\ntest _ _ proof = proof\n"
      in
      accepts ~bare:true (law "p ≡ f a");
      accepts ~bare:true (law "f a ≡ p");
      let fixed = "a generalized family cannot be fixed at a single index" in
      rejects ~bare:true (law "p ≡ f x") fixed;
      rejects ~bare:true (law "f x ≡ p") fixed);
  it "should generalize the domain shared by two composed maps" (fun () ->
      let source extra =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
private
  variable
    A B C : Set
    P : A → Set
    x y u v : A
    f g h : (x : A) → P x

_∘_ : {B : A → Set} {C : {x : A} → B x → Set} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
      ((x : A) → C (g x))
(h ∘ k) x = h (k x)

cong : (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl
cong₂ : (f : A → B → C) → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

opaque
  law : %s{p : x ≡ y} {q : u ≡ v} →
    cong₂ (λ x → f x ∘ g) p q ≡ cong₂ f p (cong g q)
  law {p = refl} {q = refl} = refl
|}
          extra
      in
      let use order =
        source ""
        ^ Printf.sprintf
            {|
use : ∀ {A D B C : Set} {x y : A} {u v : D} (f : A → B → C) (g : D → B)
      (p : x ≡ y) (q : u ≡ v) →
    cong₂ (λ x → f x ∘ g) p q ≡ cong₂ f p (cong g q)
use {A} {D} {B} {C} {x} {y} {u} {v} f g p q =
  law {A} {x} {y} {D} {u} {v} %s {f} {g} {p} {q}
|}
            order
      in
      accepts ~bare:true (use "{B} {C}");
      rejects ~bare:true (use "{C} {B}") "A → B → C !=< A → C → B";
      accepts ~bare:true (source "{a : A} {r : f a ≡ f x} → ");
      rejects ~bare:true
        (source "{a : A} {r : h a ≡ h x} → ")
        "unsolved constraint");
  it
    "should restrict a congruence codomain to the scope of a generalized family"
    (fun () ->
      let options = "{-# OPTIONS --cubical-compatible --safe #-}\n" in
      let source ending =
        {|
open import Agda.Primitive using (Level)
variable
  ℓ : Level
  A B : Set ℓ
  P : A → Set ℓ
  x y : A
  f : (x : A) → P x
  xy : x ≡ y
cong : ∀ {a b} {A : Set a} {B : Set b} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl
test : |}
        ^ ending
      in
      accepts ~options (source "(u : A) → cong f xy ≡ cong f xy\ntest u = refl");
      accepts ~options
        (source "(u v : A) → (t : B) → cong f xy ≡ cong f xy\ntest u v t = refl");
      rejects ~options
        (source "(u : A) → f x ≡ f y → f x ≡ f y\ntest u p = p")
        "unsolved constraint";
      rejects ~options
        (source
           "(B : Set) → cong {B = B} f xy ≡ cong {B = B} f xy\ntest u = refl")
        "unsolved constraint";
      rejects ~options
        (source
           "(b : Level) → cong {_} {b} f xy ≡ cong {_} {b} f xy\ntest u = refl")
        "unsolved metavariable");
  it "should restrict a local level shared by a binder and an outer endpoint"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let law ?(sort = "Set a") lhs endpoint clause =
        {|
open import Agda.Primitive using (Level)
variable
  a b : Level
  A : |}
        ^ sort
        ^ {|
  x y : A
  xy : x ≡ y
id : A → A
id t = t
sym : x ≡ y → y ≡ x
sym refl = refl
subst : (P : A → Set b) → x ≡ y → P x → P y
subst P refl z = z
opaque
  law : |}
        ^ lhs ^ " ≡ subst (λ z → x ≡ z → z ≡ " ^ endpoint ^ ") xy id xy\n  law "
        ^ clause ^ " = refl\n"
      in
      let pattern = "{xy = refl}" in
      accepts ~options (law "sym xy" "x" pattern);
      rejects ~options (law "sym xy" "x" "") "!=<";
      rejects ~options (law "xy" "x" pattern) "without K";
      accepts (law "xy" "x" pattern);
      accepts ~options (law ~sort:"Set" "sym xy" "x" pattern);
      rejects ~options
        (law ~sort:"Set" "sym xy" "y" pattern)
        "distinct generalized variables cannot be identified";
      Test.require
        (Result.is_error
           (Source_cases.check ~options (law "sym xy" "y" pattern)))
        "distinct written endpoints were identified");
  it
    "should keep different written variables distinct when solving dependencies"
    (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let law declarations left right =
        declarations
        ^ {|
id : ∀ {ℓ} {B : Set ℓ} → B → B
id v = v
lemma : id {B = |} ^ left
        ^ "} ≡ id {B = " ^ right ^ "}\nlemma = refl\n"
      in
      let variables = "variable\n  A : Set\n  x y : A\n" in
      let collision = "distinct generalized variables cannot be identified" in
      rejects ~options (law variables "x ≡ x" "y ≡ y") collision;
      rejects ~options (law variables "y ≡ y" "x ≡ x") collision;
      accepts ~options (law variables "x ≡ x" "x ≡ x");
      accepts ~options
        (law
           {|
module M where
  variable
    A : Set
    x : A
open M using (A; x)
open M using () renaming (x to y)
|}
           "x ≡ x" "y ≡ y");
      accepts ~options
        (law "postulate F : .ℕ → Set\nvariable x y : ℕ\n" "F x" "F y");
      accepts ~options:"{-# OPTIONS --without-K --prop #-}\n"
        (law "postulate P : Prop\npostulate F : P → Set\nvariable x y : P\n"
           "F x" "F y"));
  it "should generalize a pruned codomain together with its universe level"
    (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let helpers =
        {|
variable
  A : Set _
  x y f : A
cong : ∀ {a b} {A : Set a} {B : Set b} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl
sym : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
sym refl = refl
|}
      in
      let header =
        helpers
        ^ {|
opaque
  cong-sym : (eq : x ≡ y) → cong f (sym eq) ≡ sym (cong f eq)
|}
      in
      let use level =
        header
        ^ {|
  cong-sym refl = refl
use : ∀ {a b} {A : Set a} {B : Set b} {x y : A} (f : A → B) (eq : x ≡ y) →
      cong f (sym eq) ≡ sym (cong f eq)
use {a} {b} {A} {B} {x} {y} f eq = cong-sym {a} {A} {x} {y} |}
        ^ level ^ " {B} {f} eq\n"
      in
      accepts ~options (use "{b}");
      rejects ~options (use "{a}") "Set b !=< Set a";
      rejects ~options (header ^ "  cong-sym eq = refl\n") "!=<";
      (* A level bound inside the signature cannot escape into [f]. *)
      rejects ~options
        (helpers
       ^ {|
open import Agda.Primitive using (Level)
opaque
  bad : (b : Level) (eq : x ≡ y) → cong {_} {b} f (sym eq) ≡ sym (cong f eq)
  bad b refl = refl
|}
        )
        "Missing type signature for opaque definition bad.");
  it "should order inherited indices by creation before abstracting a product"
    (fun () ->
      let check_order order =
        {|
module Inherited
  (O : Set) (pair pow : O → O → O) (Hom : O → O → Set)
  (ev : {b a : O} → Hom (pair (pow b a) a) b)
  (curry : {c a b : O} → Hom (pair c a) b → Hom c (pow b a))
  (ident : {a : O} → Hom a a)
  (tensor : {a b c d : O} → Hom a b → Hom c d → Hom (pair a c) (pair b d))
  (compose : {a b c : O} → Hom b c → Hom a b → Hom a c) where
  data Rel {a b : O} (x y : Hom a b) : Set where
    witness : Rel x y

  variable
    X Y : O
    f : Hom X Y

  proof : Rel (compose ev (tensor (curry f) ident)) f
  proof = witness

  ordered : (x y z : O) (g : Hom (pair x y) z) →
            Rel (compose ev (tensor (curry g) ident)) g
  ordered x y z g = proof |}
        ^ order ^ " {g}\n"
      in
      accepts (check_order "{z} {y} {x}");
      rejects (check_order "{z} {x} {y}") "!=<");
  it "should move a late dependency before its user without moving a sibling"
    (fun () ->
      let header =
        {|
data T (m : ℕ) : Set where
data R (v : ℕ) {A : Set} {m : ℕ} (f : A → T m) (u : ℕ) : Set where
  done : R v f u
variable
  u v : ℕ
  U V : Set
  k : U → V
test : R v k u
|}
      in
      accepts (header ^ "test {v = v} {k = k} {u = u} = done\n");
      rejects
        (header ^ "test {v = v} {u = u} {k = k} = done\n")
        "unexpected hidden argument pattern";
      let applied arguments =
        header ^ "test = done\nuse : (g : ℕ → T 3) → R 9 g 11\nuse g = test "
        ^ arguments ^ "\n"
      in
      accepts (applied "{9} {ℕ} {3} {g} {11}");
      rejects (applied "{9} {ℕ} {11} {3} {g}") "!=<");
  it "should fix a generalized field's level from the constructor target"
    (fun () ->
      let header =
        {|
open import Agda.Primitive using (Level; lsuc)
variable
  a k : Level
  A : Set a
Ty : ∀ ℓ → Set (lsuc (lsuc ℓ))
Ty ℓ = Set ℓ → ℕ → Set (lsuc ℓ)
data D {ℓ} : Ty ℓ where
|}
      in
      let body =
        header
        ^ {|
  mk : ∀ n → A → D A n
sample : D ℕ 7
sample = mk {A = ℕ} 7 1
|}
      in
      accepts ~options:"{-# OPTIONS --safe --with-K #-}\n" body;
      accepts ~options:"{-# OPTIONS --safe --without-K #-}\n" body;
      (* Even when k aliases A's level, the signature names it explicitly. *)
      rejects (header ^ "  mk : ∀ n → A → D {k} A n\n") "declared parameters";
      rejects
        (header ^ "  mk : ∀ n → D {lsuc ℓ} (Set ℓ) n\n")
        "declared parameters");
  it "should constrain an index inherited through a solved dependency"
    (fun () ->
      let header =
        {|
data T (n : ℕ) : Set where
  lam : T (suc n) → T n
variable
  k : ℕ
  t : T k
data W {n : ℕ} : T n → Set where
|}
      in
      accepts
        (header
       ^ {|
  c : W (lam t)
use : ∀ {n} (p : T (suc n)) → W (lam p)
use p = c {t = p}
|}
        );
      accepts (header ^ "  c : W (lam (lam t))\n");
      rejects (header ^ "  c : W {k} (lam t)\n") "declared parameters";
      rejects (header ^ "  c : W {suc n} (lam t)\n") "declared parameters");
  it "should preserve an index after solving its implicit parameter" (fun () ->
      let header =
        {|
variable n : ℕ
data Cell : ℕ → Set where
  at : ∀ i → Cell i
variable x : Cell n
data Box {k : ℕ} : Cell k → Set where
  box : Box x
sample : Box (at 41)
|}
      in
      accepts (header ^ "sample = box {x = at 41}\n");
      rejects (header ^ "sample = box {x = at 42}\n") "Cell 42 !=< Cell 41");
  it "should infer the pointed structures of a generalized map" (fun () ->
      let common =
        {|
open import Agda.Builtin.Sigma using (Σ; fst; snd)
record Point (A : Set) : Set where
  field base : A

Bundle : Set₁
Bundle = Σ Set Point
variable
  G H : Bundle

record Preserves {A B : Set} (s : Point A) (f : A → B) (t : Point B) : Set where
  field law : f (Point.base s) ≡ Point.base t

Map : Bundle → Bundle → Set
Map X Y = Σ (fst X → fst Y) (λ f → Preserves (snd X) f (snd Y))

Image : Map G H → fst H → Set
Image {G = G} f y = Σ (fst G) (λ x → fst f x ≡ y)
|}
      in
      accepts
        (common
       ^ {|
idImage : (f : Map G H) (y : fst H) → Image f y → Image f y
idImage f y i = i
|}
        );
      rejects
        (common
       ^ {|
wrong : (f : Map G H) (y : fst H) → Image {G = G} {H = G} f y → ℕ
wrong f y _ = zero
|}
        )
        "unsolved constraint");
  it "should capture generalized levels and data in suspension helpers"
    (fun () ->
      let options = "{-# OPTIONS --guardedness #-}\n" in
      let prefix =
        {|open import Agda.Builtin.Coinduction
open import Agda.Primitive
abstract
  f : {l : Level} {X : Set l} → X → X
  f x = x
data Later {k : Level} {B : Set k} : ∞ B → B → Set k where
  tag : (x : ∞ B) → Later x (♭ x)
variable
  ℓ : Level
  A : Set ℓ
|}
      in
      let signature = prefix ^ "p : (x : A) → Later (♯ f x) (f x)\n" in
      accepts ~options (signature ^ "p x = tag _\n");
      rejects ~options (signature ^ "p x = tag (♯ f x)\n") "!=< Later";
      rejects ~options
        (prefix ^ "p : (x : A) → Later (♯ f x) x\np x = tag _\n")
        "!=< Later";
      let nested result =
        prefix
        ^ {|module Nested (C : Set) (c : C) where
  variable B : Set
  g : {T : Set} → C → T → T
  g _ x = f x
  p : (x y : B) → Later (♯ g c x) (f |}
        ^ result ^ ")\n  p x y = tag _\n"
      in
      accepts ~options (nested "x");
      rejects ~options (nested "y") "!=< Later");
  it "should keep a forward signature's holes in their original telescope"
    (fun () ->
      let group =
        {|
variable A : Set
f : _ → A
g : ∀ x → f {A = A} x ≡ f {A = A} x
f x = x
g x = refl
|}
      in
      accepts (group ^ "ok : f true ≡ true\nok = refl\n");
      rejects (group ^ "bad : ℕ\nbad = f true\n") "Bool !=< Nat");
  it "should infer the family index before checking an erased use" (fun () ->
      let options = "{-# OPTIONS --cubical-compatible --erasure #-}\n" in
      let signature =
        {|
postulate
  A : Set
  P : A → Set
  Q : {x : A} → P x → P x → Set
variable
  B : Set
  @0 q : B
postulate
  F : ∀ p → Q p q → Set
|}
      in
      accepts ~options signature;
      rejects ~options
        (signature
       ^ "use : {@0 x : A} ({q} p : P x) (r : Q p q) → Set\nuse = F\n")
        "unsolved metavariable");
  let indexed =
    {|
postulate
  V : (A : Set) → ℕ → Set
  P : ∀ {A n} → V A n → Set
variable
  v : V _ _
  n : ℕ
|}
  in
  it "should check unused variable types before putting them in scope"
    (fun () ->
      rejects "variable .bad : Missing\n" "not in scope: Missing";
      rejects "variable {{bad}} : zero\n" "not a sort";
      rejects "variable bad : ?\n" "unsolved goal";
      accepts indexed);
  it "should generalize instance variables as instance arguments" (fun () ->
      let signature = "variable {{x}} : ℕ\np : x ≡ x → ℕ\n" in
      accepts (signature ^ "p {{x}} _ = x\n");
      rejects (signature ^ "p {x} _ = x\n") "unexpected hidden");
  it "should check relevance before and after generalizing a variable"
    (fun () ->
      let declaration = "postulate T : .ℕ → Set\nvariable .x : ℕ\n" in
      accepts (declaration ^ "p : T x → T x\np a = a\n");
      rejects (declaration ^ "p : x ≡ x\np = refl\n") "DefinitionIsIrrelevant";
      rejects (declaration ^ "p : T x → ℕ\np {x} _ = x\n") "x is irrelevant");
  it "should insert unnamed dependencies before their owner" (fun () ->
      let use args =
        indexed
        ^ "postulate thm : P v → V ℕ n\n\
           used : (w : V ℕ 3) → P w → V ℕ 4\n\
           used w = thm " ^ args ^ "\n"
      in
      accepts (use "{ℕ} {3} {w} {4}");
      accepts (use "{v = w} {4}");
      rejects (use "{4} {ℕ} {3} {w}") "Nat !=< Set";
      rejects (use "{ℕ} {2} {w} {4}") "V Nat 3 !=< V Nat 2");
  it "should generalize only the parameters left open by the variable"
    (fun () ->
      accepts
        (indexed
       ^ "postulate Q : V ℕ 2 → Set\n\
          postulate thm : Q v\n\
          used : (w : V ℕ 2) → Q w\n\
          used w = thm {w}\n");
      rejects
        (indexed ^ "postulate thm : P v → V ℕ _\n")
        "unsolved metavariable";
      rejects
        (indexed ^ "variable x : V _ ?\npostulate thm : P x\n")
        "unsolved goal")
