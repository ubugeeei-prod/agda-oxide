let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "generalization" @@ fun it ->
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
        "unsolved goal");
  let levels =
    {|
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
variable
  a b : Level
  A B : Set a
  x y : A
|}
  in

  let the_variables_in_a_variable's_type_are_its_own () =
    (* [A] and [B] each have a level, in that order before them. *)
    accepts
      (levels
     ^ {|
conv : (A → B) → A → B
conv f z = f z
t : (Set → ℕ) → Set → ℕ
t = conv
u : (Set → ℕ) → Set → ℕ
u = conv {lsuc lzero} {Set} {lzero} {ℕ}
|}
      );
    rejects
      (levels
     ^ {|
conv : (A → B) → A → B
conv f z = f z
u : (Set → ℕ) → Set → ℕ
u = conv {lsuc lzero} {lzero} {Set} {ℕ}
|}
      )
      "Level !=< Set₁";
    (* Where the signature makes two of them equal they are one argument. *)
    accepts
      (levels
     ^ {|
same : x ≡ y → y ≡ x
same refl = refl
t : 1 ≡ 1
t = same {lzero} {ℕ} {1} {1} refl
|}
      );
    (* A level that the signature names is another one than the level of a
     variable's type, *)
    accepts
      (levels
     ^ {|
both : (A → Set a) → A → Set a
both P z = P z
t : (ℕ → Set₁) → ℕ → Set₁
t = both
|}
      );
    rejects
      (levels ^ "pair : A → B → Set (a ⊔ b)\npair {A = A} {B = B} _ _ = A → B\n")
      "Set (A.a ⊔ B.a) !=< Set (a ⊔ b)";
    (* and the level of a variable's type has no name to give it by. *)
    rejects
      (levels ^ "lvl : A → Level\nlvl {a = ℓ} _ = ℓ\n")
      "unexpected hidden argument pattern";
    (* Binders of the signature may be typed by the variables. *)
    accepts
      (levels
     ^ {|
cong-app : ∀ {A : Set a} {B : A → Set b} {f g : (x : A) → B x} →
           f ≡ g → (x : A) → f x ≡ g x
cong-app refl x = refl
|}
      )
  in

  let a_level_left_open_by_a_variable's_type_is_generalized_too () =
    accepts
      {|
open import Agda.Primitive using (Level; lzero; lsuc)
variable
  Whatever : Set _
elim : ⊥ → Whatever
elim ()
a : ⊥ → ℕ
a = elim
b : ⊥ → Set
b = elim
-- The level stands before the variable it belongs to.
c : ⊥ → Set₁
c = elim {lsuc (lsuc lzero)}
d : {x : Whatever} → x ≡ x
d = refl
|};
    (* A level that the type fixes is not a new argument. *)
    rejects
      {|
open import Agda.Primitive using (Level; lzero; lsuc)
variable
  Small : Set
elim : ⊥ → Small
elim ()
c : ⊥ → ℕ
c = elim {lzero}
|}
      "!=<"
  in

  let a_variable's_type_means_what_it_meant_where_it_was_declared () =
    (* [y : A] was declared with the generalizable [A]. Inside a module that
     has a parameter of that name, the type of [y] is still its own, and
     here it comes out as [B]. *)
    accepts
      (levels
     ^ {|
variable
  ℓ : Level
module Chain (R : A → B → Set ℓ) {S : A → B → Set ℓ}
  (reflexive : ∀ {p q} → R p q → S p q) where
  begin_ : R x y → S x y
  begin_ = reflexive
|}
      )
  in
  it "should generalize a where declaration under a split" (fun () ->
      (* The split defines the scrutinee's slot, which a metavariable made
         there does not take as an argument (decision 0628). *)
      accepts
        {|
variable
  A : Set

f : Bool → List A → List A
f true l = g l where
  g : List A → List A
  g [] = []
  g (x ∷ xs) = x ∷ g xs
f false l = l
|};
      rejects
        {|
variable
  A : Set

f : Bool → Bool
f true = g where
  g : List A → List A
  g xs = xs
f false = false
|}
        "!=< Bool");
  it "should keep the written name of a variable solved to a dependency"
    (fun () ->
      (* [q] comes first, so [m] is solved to the [m] made for [q]'s type;
         the argument is still named [m]. *)
      accepts
        {|
data Arrow : ℕ → ℕ → Set where
  arrow : ∀ m n → Arrow m n

variable
  m n : ℕ
  q : Arrow m n

pick : q ≡ arrow m n → ℕ
pick {m = m} _ = m

t : pick {q = arrow 2 3} refl ≡ 2
t = refl
|});
  it "should ensure that the variables in a variable's type are its own"
    the_variables_in_a_variable's_type_are_its_own;
  it
    "should ensure that a level left open by a variable's type is generalized \
     too"
    a_level_left_open_by_a_variable's_type_is_generalized_too;
  (* A level that a variable's type leaves open below its own binders is
     generalized over the outer context, so each use chooses it. Pinned
     Agda 2.8.0 accepts the module and rejects the mismatch. *)
  it "should generalize a level left open below a variable's binders" (fun () ->
      accepts
        {|
variable
  P : (n : ℕ) → Set _
  Q : (A : Set) → A → Set _
f : P 0 → P 0
f x = x
g : {A : Set} {a : A} → Q A a → Q A a
g x = x
small : (R : ℕ → Set) → R 0 → R 0
small R = f {P = R}
large : (R : ℕ → Set₁) → R 0 → R 0
large R = f {P = R}
larger : (R : (A : Set) → A → Set₂) → R ℕ 0 → R ℕ 0
larger R = g {Q = R}
|};
      rejects "variable P : (n : ℕ) → Set _\nf : P 0 → P 1\nf x = x\n"
        "P 0 !=< P 1");
  it "should generalize a proposition of a generalized level" (fun () ->
      (* Pinned Agda 2.8.0 accepts this module. *)
      accepts ~options:"{-# OPTIONS --prop #-}\n"
        {|
open import Agda.Primitive
variable
  ℓ : Level
  P : Prop ℓ
  A : Set ℓ
keep : P → A → A
keep p a = a
used : (Q : Prop) → Q → ℕ
used Q q = keep q 3
|});
  it "should solve a constrained dependency once the variables are bound"
    (fun () ->
      (* As [Data.List.Fresh.Relation.Unary.Any]: [pr]'s type has its own
         [pr.x] and [pr.xs], and [fresh _ _ pr.x pr.xs = fresh A R x xs]
         waits. As upstream's [computeGeneralization], those
         metavariables are not generalized: once [x] and [xs] stand for
         bound variables, the injective [fresh] solves them. When its
         second clause returns [R a x], [fresh] is not injective, and pinned
         Agda 2.8.0 leaves the constraint unsolved. *)
      let program second =
        {|
open import Agda.Primitive
open import Agda.Builtin.Sigma

record ⊤ {ℓ : Level} : Set ℓ where
  constructor tt

_×_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)

Rel : ∀ {a} → Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Rel A ℓ = A → A → Set ℓ

module _ {a r} (A : Set a) (R : Rel A r) where
  data List# : Set (a ⊔ r)
  fresh : A → List# → Set r

  data List# where
    []   : List#
    cons : (x : A) (xs : List#) → fresh x xs → List#

  fresh a [] = ⊤
|}
        ^ second
        ^ {|

_#[_]_ : ∀ {a r} {A : Set a} → A → (R : Rel A r) → List# A R → Set r
x #[ R ] xs = fresh _ R x xs

private
  variable
    a p r : Level
    A : Set a
    R : Rel A r
    x : A
    xs : List# A R
    pr : x #[ R ] xs

module _ {A : Set a} {R : Rel A r} (P : A → Set p) where

  data Any : List# A R → Set (p ⊔ a ⊔ r) where
    here : P x → Any (cons x xs pr)
|}
      in
      accepts (program "  fresh a (cons x xs _) = R a x × fresh a xs");
      rejects (program "  fresh a (cons x xs _) = R a x") "generalization");
  it "should move a later dependency before the variable that needs it"
    (fun () ->
      accepts
        {|
data Cell (n : ℕ) : Set where
  box : Cell n

variable
  A : Set
  x : A
  n : ℕ

swap : x ≡ box {n = n} → box {n = n} ≡ x
swap refl = refl

use : box {n = 0} ≡ box {n = 0}
use = swap {0} {box} refl
|});
  it
    "should ensure that a variable's type means what it meant where it was \
     declared"
    a_variable's_type_means_what_it_meant_where_it_was_declared;
  it "should ensure that a variable is an argument only where it is used"
    (fun () ->
      accepts
        {|
variable
  A : Set
  n : ℕ
-- One that the signature does not mention is no argument.
plain : ℕ → ℕ
plain m = m
a : plain 2 ≡ 2
a = refl
-- One mentioned twice is one argument.
twice : A → A → A
twice u v = u
b : twice {ℕ} 1 2 ≡ 1
b = refl
-- A postulate is generalized like a definition.
postulate
  axiom : n ≡ n
c : 3 ≡ 3
c = axiom
|};
      (* Outside a signature a variable is no value. *)
      rejects "variable\n  A : Set\nf : ℕ\nf = A\n" "generalizable variable");
  it "should capture the variable's declaring module parameters" (fun () ->
      accepts
        {|
module M (X : Set) where
  variable
    u : X

  module N (X : Set) where
    keep : (x : X) → u ≡ u
    keep x = refl

fromNat : M.N.keep ℕ Bool {u = 0} true ≡ refl
fromNat = refl
|};
      rejects
        {|
module M (X : Set) where
  variable
    u : X

  witness : X → X
  witness x = x

module N (X : Set) where
  open M ℕ using (u)

  proof : u ≡ u
  proof = refl
|}
        "a generalizable variable from a different module context");
  it "should generalize a record as one implicit argument" (fun () ->
      accepts
        {|
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)

record Order (a b : Level) : Set (lsuc (a ⊔ b)) where
  field
    carrier : Set a
    relation : Set b

private
  variable
    a b : Level
    R : Order a b

flipOrder : Order a b → Order a b
flipOrder r = r

module _ (O : Order a b) where
  record Low : Set a where
    field value : Order.carrier O
  record High : Set a where
    field value : Order.carrier O

convert : Low R → High (flipOrder R)
convert v = record { value = Low.value v }

example : Order lzero lzero
example = record { carrier = ℕ ; relation = Bool }

low : Low example
low = record { value = 2 }

preserves-value : High.value (convert low) ≡ 2
preserves-value = refl
|});
  it "should let a variable solve an earlier implicit argument" (fun () ->
      (* [Any X] makes the implicit [V] of [Any] before the variable [X]. The
         record [Value] has eta, but [V] must become [X]'s own record
         variable rather than a record of unrelated field metavariables. *)
      accepts
        {|
open import Agda.Primitive
record Value v : Set (lsuc v) where
  field family : Set v
postulate K : ∀ {v} → Value v → Set v
variable
  v : Level
  V : Value v
  X : K V
postulate Any : ∀ {v} {V : Value v} → K V → Set
f : Any X → Set₁
f x = Set
|});
  it "should generalize what a solved variable leaves open" (fun () ->
      (* [V] becomes [ℕ × V′] for the implicit [V′] of [Any], and [V′] is
         generalized with it. *)
      accepts
        {|
open import Agda.Primitive
open import Agda.Builtin.Sigma
_×_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)
Pred : ∀ {a} → Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Pred A ℓ = A → Set ℓ
_⊆_ : ∀ {a ℓ₁ ℓ₂} {A : Set a} → Pred A ℓ₁ → Pred A ℓ₂ → Set (a ⊔ ℓ₁ ⊔ ℓ₂)
P ⊆ Q = ∀ {x} → P x → Q x
data Any {v p} {V : Set v} (P : Pred (ℕ × V) p) : Pred V (v ⊔ p) where
  here : ∀ {x} → P (0 , x) → Any P x
variable
  v p q : Level
  V : Set v
  P : Pred V p
  Q : Pred V q
map : P ⊆ Q → Any P ⊆ Any Q
map f (here px) = here (f px)
lift : (ℕ × ℕ → Set) → ℕ → Set
lift R = Any R
flip : ∀ {n} → lift (λ x → snd x ≡ 1) n → lift (λ x → 1 ≡ snd x) n
flip = map λ e → sym e
  where
  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl
|});
  it "should generalize variables mentioned only inside do notation" (fun () ->
      accepts
        {|
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= f = nothing
just x >>= f = f x
_>>_ : {A B : Set} → Maybe A → Maybe B → Maybe B
m >> n = m >>= λ _ → n
variable
  m n : ℕ
bound : (do x ← just m ; just 1) ≡ just 1
bound = refl
sequenced : (do just n ; just 1) ≡ just 1
sequenced = refl
matched : (do (suc k) ← just (suc m) where zero → just 0
              just 1) ≡ just 1
matched = refl
lets : (do let k = 1
           just k) ≡ just 1
lets = refl
bound₃ : (do x ← just 3 ; just 1) ≡ just 1
bound₃ = bound {m = 3}
sequenced₂ : (do just 2 ; just 1) ≡ just 1
sequenced₂ = sequenced {n = 2}
matched₁ : (do (suc k) ← just 2 where zero → just 0
               just 1) ≡ just 1
matched₁ = matched {m = 1}
|});
  it "should generalize datatype parameters whose types use do notation"
    (fun () ->
      accepts
        {|
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= f = nothing
just x >>= f = f x
_>>_ : {A B : Set} → Maybe A → Maybe B → Maybe B
m >> n = m >>= λ _ → n
variable
  m n : ℕ
data Bound (e : (do x ← just m ; just 1) ≡ just 1) : Set where
  mk : Bound e
data Then (e : (do just n ; just 1) ≡ just 1) : Set where
  mk : Then e
data Match (e : (do (suc k) ← just (suc m) where zero → just 0
                    just 1) ≡ just 1) : Set where
  mk : Match e
data Let (e : (do let k = m
                  just k) ≡ just m) : Set where
  mk : Let e
b : Bound {m = 2} refl
b = mk
t : Then {n = 2} refl
t = mk
c : Match {m = 2} refl
c = mk
l : Let {m = 2} refl
l = mk
|})

(* Generated declarations over generalized variables, compared with pinned
   Agda 2.8.0. *)
let () =
  describe "generalization differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: a
     wrong name or order for a generalized argument, a variable outside a
     signature, or a type that does not match. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      match pick state 13 with
      | 0 -> add (Printf.sprintf "id%d : A → A\nid%d a = a\n" d d)
      | 1 ->
          add
            (Printf.sprintf "len%d : Vec A n → ℕ\nlen%d {%s = k} _ = k\n" d d
               (pick2 "n" "m"));
          if pick state 2 = 0 then
            add
              (Printf.sprintf
                 "use%d : len%d {A = ℕ} (cons 1 nil) ≡ %s\nuse%d = refl\n" d d
                 (pick2 "1" "2") d)
      | 2 ->
          add
            (Printf.sprintf
               "head%d : Vec A (suc n) → A\nhead%d (cons a _) = a\n" d d)
      | 3 -> add (Printf.sprintf "same%d : xs ≡ xs\nsame%d = refl\n" d d)
      | 4 ->
          add
            (Printf.sprintf
               "app%d : Vec A n → Vec A m → Vec A (%s)\n\
                app%d nil ys = ys\n\
                app%d (cons x xs) ys = cons x (app%d xs ys)\n"
               d (pick2 "n + m" "m + n") d d d)
      | 5 ->
          add
            (Printf.sprintf
               "data Le%d : ℕ → ℕ → Set where\n\
               \  z : Le%d zero n\n\
               \  s : Le%d n m → Le%d (suc n) (suc m)\n\
                le%d : (k : ℕ) → Le%d k %s\n\
                le%d zero = z\n\
                le%d (suc k) = s (le%d k)\n"
               d d d d d d (pick2 "k" "(suc k)") d d d)
      | 6 ->
          add (Printf.sprintf "bad%d : ℕ\nbad%d = %s\n" d d (pick2 "zero" "n"))
      | 7 ->
          add
            (Printf.sprintf "two%d : {B : Set} → A → B → %s\ntwo%d a _ = a\n" d
               (pick2 "A" "B") d)
      | 8 ->
          add
            (Printf.sprintf
               "postulate ax%d : Vec A n → Vec B n\n\
                tail%d : Vec B (suc n) → Vec A %s\n\
                tail%d (cons _ ys) = ax%d ys\n"
               d d (pick2 "n" "m") d d)
      | 9 ->
          add (Printf.sprintf "ap%d : (a : A) → f a ≡ f a\nap%d a = refl\n" d d);
          if wrong then
            add (Printf.sprintf "use%d : A → B\nuse%d a = f a\n" d d)
      | 10 ->
          add
            (Printf.sprintf "ord%d : Vec A n → ℕ\nord%d %s _ = k\n" d d
               (pick2 "{_} {k}" "{k} {_}"))
      | 11 ->
          add
            (Printf.sprintf "record Box%d : Set₁ where\n  field unbox%d : %s\n"
               d d (pick2 "Set" "A"))
      | _ ->
          add
            (Printf.sprintf "data Wrap%d : Set₁ where\n  wrap%d : %s → Wrap%d\n"
               d d (pick2 "Set" "A") d)
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "data Vec (A : Set) : ℕ → Set where\n\
      \  nil : Vec A zero\n\
      \  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\
       variable\n\
      \  A B : Set\n\
      \  n m : ℕ\n\
      \  xs : Vec A n\n\
      \  f : A → B\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "G%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 1,500 cases from seed 1, in order:
     [A]ccepted or [R]ejected. The rejections are UnequalTerms,
     GeneralizeNotSupportedHere, and WrongHidingInLHS, and agx agrees on
     every case. *)
  let agda =
    "AARARARAAARAAAAARRAAAAAAAAARAAARAAAAARARRRAARAARAARAARRAAAARAARRAAAAAARAAAAAARARAARARARAARAARAAAARAAARARARAAARRAARAAAARAAAAAAAARARAAARAAARAAARRARAAAARAAAAAAAAAAAAAARRAAARRAARAARAAAAAARARAAAARAAAARRARAAAAARRRARAAAAAARRAAAARAARRAARAAAAAARAARAAAAARAAARARARRAARARAARAAARARRRAAAAAAAAAAAAAARAARAARAARARARARARRARARRRAAAAAAAAAAAAAARRAAAAAAAARAAAAAAAAAAARRARAAAAAAAARARAAAARAARAAAARAAAARAAAARAARRARAARARAAAAAARARRRARAAARAAAAAAAARAAAARARRAARRAAAARAAARAAAAARAAAAAAAAAARRAAAARAAAAARAAAAAAAARAARAAAAAAARAAAAAARARRARRRAARARAAAAAAARAARAAARAAAAAAARAAAAAARAARRRAAAAAAAAAAAAAARAAAAAAAAARAAAARAAAAAAAAAARAAAARAAAAAAAAARARAAAAAARAAAAAAAAAAARRARAAARRARAAARRARRAAAAAAAAAARAAAAAARAAARRAARRARAAAARAARAAAARARARAARRAAAARAAAARAAARAAAARAAARAAAARAAAARRAARRARAAAAAARRARAARRRARAAAAAAAAAAAAAARAARRARARAAAAAAAARAAAAAAARARARRARAAARRAAAAARAAARAARAAARRARRAARRRARARRARAAARRARAAAARRAAAAAAAAARRRARRAAAAAAARAARRAAAAAARAAAAAARARRARRAAAAARAAAAAAAAARARAAAAARAAAAAARARRARAAAARAAARAAARAAAAAAAAAAARARRAAAARAAAARRARRAAAAAAARRRARARAAAAAAAARAAAAAAAARARARARAAAAARARARAAAAAARAAAAARAAAAAAAARAAAAARAAARARAARARAAAARAAAAARRRAAARAAARAARAAAAARRARAAAAAAAAARRAAAARAAAAARAAARAARRRRRAAAAARAAARRAAAAARAAAARAARARAAAAAAARAAAAARAARARAAAARAARAAAAARAARAAARRRAAAARARRAARAARAAAAAARARRAAAAAAAAARRAAARAARARAAAAAAAAAAARARARAAAAARAAARAAAAAAAAAAAAAAAARARAAAAAAARAAARAAARAAARAARAAAAAARRARAAAAARAAAARAAAAAAARAAARARRARAARAAAAAAAAAAAAAAAARRRRAAAAARRAARAAAAAARRAARAAAAAAARAAARRARRRRAAAAAAAARAARARARRAARAAAARAAAAAAAARAAAARAAAARAAARAAAAAAAARRAARARRARAARARRAARAAAAAARARRARAAARARAAAA"
  in
  it "should decide generated generalized declarations as pinned Agda does"
    (fun () ->
      let cases = cases 1 1500 in
      Test.equal_string ~expected:"e7236a854bc6ec59979f6395c491889f"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let actual = verdict name body in
          if actual <> agda.[i] then
            disagree :=
              Printf.sprintf "G%d: agx %c, Agda %c\n%s" i actual agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_GENERALIZATION_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_GENERALIZATION_SEED") in
          let count = int_of_string (Sys.getenv "AGX_GENERALIZATION_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None -> ()
