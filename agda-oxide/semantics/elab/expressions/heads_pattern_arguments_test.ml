let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should retain hidden arguments after resolving a pair constructor"
    (fun () ->
      let source declaration endpoint =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
data P : Set where
  pack : Nat → Nat → P
R : Nat → Nat → Set
R a b = ∀ {m n : Nat} → n ≡ m → a ≡ b
T : Nat → Nat → Set
T a b = Σ Nat λ x → Σ Nat λ y → pack a b ≡ pack x y × R x y
%s
law : ∀ a b → T a b → a ≡ a × R a %s
law a b = λ (_ , _ , eq , rest) →
  case eq of λ { refl → refl , rest }
|}
          declaration endpoint
      in
      let overload = "data Alt : Set where\n  _,_ : Nat → Nat → Alt" in
      accepts ~bare:true (source overload "b");
      rejects ~bare:true (source overload "a") "!=<";
      rejects ~bare:true (source "" "b") "unsolved metavariable");
  it "should infer the case motive before checking overloaded constructors"
    (fun () ->
      let source ?(declaration = "postulate ") scrutinee =
        {|
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
data T : Set where
  con : Nat → List Nat → T
data P : Set where
  con : Nat → List Bool → P
ap2 : ∀ {A B C : Set} (f : A → B → C) {x x′ : A} {y y′ : B} → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
ap2 f refl refl = refl
case : {A : Set} (x : A) (B : A → Set) (f : (a : A) → B a) → B x
case x B f = f x
record Box (A : Set) : Set where
  constructor box
  field get : A
|}
        ^ declaration
        ^ {|test : List Bool → List Bool → Bool
ok : (b : Bool) → ∀ {x x′ : Nat} {y y′ : List Bool} → x ≡ x′ → y ≡ y′ → Box (_≡_ {A = P} (con x y) (con x′ y′))
ok b {x} {x′} {y} {y′} p q = case |}
        ^ scrutinee
        ^ {| (λ _ → Box (con x y ≡ con x′ y′)) λ where
  true → box (ap2 con p q)
  false → box (ap2 con p q)
|}
      in
      accepts ~bare:true (source "b");
      accepts ~bare:true (source "(test y y′)");
      rejects ~bare:true (source "true") "ambiguous constructor";
      let pending = source ~declaration:"" "(test y y′)" in
      accepts ~bare:true (pending ^ "test [] _ = false\ntest (_ ∷ _) _ = true\n");
      rejects ~bare:true
        (pending ^ "test _ _ = false\n")
        "ambiguous constructor");
  it "should infer a named continuation before checking the final clauses"
    (fun () ->
      let source clauses =
        {|
open import Agda.Builtin.Bool
postulate p : Bool → Bool
choose : Bool → Bool → Bool → Bool
choose a b true = a
choose a b false = b
postulate
  Witness : Bool → Set
  at : (x : Bool) → Witness (p x)
  Map : (Bool → Bool) → Set
  prove : {f : Bool → Bool} → Bool → ((b : Bool) → Witness (f b)) → Map f
test : Map (choose (p false) (p false))
test = prove {f = choose _ _} false λ { |}
        ^ clauses ^ " }\n"
      in
      accepts (source "true → at _ ; false → at _");
      rejects (source "true → at true ; false → at _") "!=<";
      rejects (source "true → at _") "incomplete pattern matching");
  it "should infer both endpoints before checking a pointwise record field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source ?(left = "_") agreement path =
        {|
open import Agda.Builtin.Cubical.Path using (_≡_)

data S : Set where
  b c : S
  l : b ≡ c

record Point (A : Set) : Set where
  constructor pt
  field
    key : A → S
    extra : S

open Point using (key; extra)

a d : Point S
a = pt (λ _ → b) b
d = pt (λ _ → b) c

other : a ≡ d
other i = pt (λ _ → b) (l i)

value : {A : Set} → Point A → A → S
value x = key x

record Witness (A : Set) (x y : Point A) : Set where
  field
    agree : (z : A) → value x z ≡ value y z
    path : x ≡ y

finish : (A : Set) (x y : Point A) → Witness A x y → x ≡ y
finish A x y w = Witness.path w

refl : ∀ {A : Set} {x : A} → x ≡ x
refl {x = x} i = x

test : a ≡ d
test = finish _ |}
        ^ left ^ " _ (record { agree = λ _ → " ^ agreement ^ " ; path = " ^ path
        ^ " })\n"
      in
      accepts ~bare:true ~options (source "refl" "other");
      accepts ~bare:true ~options (source ~left:"a" "refl" "other");
      rejects ~bare:true ~options (source "l" "other") "!=<";
      rejects ~bare:true ~options (source "refl" "refl") "!=<");
  it "should infer the target relation before checking a pointwise law"
    (fun () ->
      let source proof =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Bool using (Bool; true)
record Rel : Set₁ where
  field
    A : Set
    R : A → A → Set
open Rel using (A; R)

record Hom (P Q : Rel) : Set where
  field
    map : A P → A Q
    mono : {x y : A P} → R P x y → R Q (map x) (map y)

pack : (P Q : Rel) (f : A P → A Q) →
  ({x y : A P} → R P x y → R Q (f x) (f y)) → Hom P Q
pack P Q f h = record { map = f ; mono = h }

pointwise : Rel → Rel
pointwise Q = record { A = Bool → A Q ; R = λ f g → {i : Bool} → R Q (f i) (g i) }

lift : (P Q : Rel) (f : A P → Bool → A Q) →
  ({x y : A P} → R P x y → {j : Bool} → R Q (f x j) (f y j)) →
  Hom P (pointwise Q)
lift P Q f h = pack _ _ f (%s)
|}
          proof
      in
      accepts ~bare:true (source "λ p → h p");
      accepts ~bare:true (source "λ p {i} → h p {i}");
      rejects ~bare:true (source "λ p → h p {true}") "!=<";
      rejects ~bare:true (source "λ p → h p {true} true") "is not a function";
      rejects ~bare:true (source "λ p → _") "unsolved metavariable");
  it "should infer a missing map before checking a wrapped pattern lambda"
    (fun () ->
      let source map pattern body =
        {|
open import Agda.Builtin.Bool
data Box : Set where
  box : Bool → Box
data P {Y : Set} (z : Y) : Set where
  mark : P z
m : {b : Bool} → P (box b)
m = mark
data Tag {X Y : Set} (f : X → Y) : Set where
  tag : Tag f
combine : ∀ {X Y} (f : X → Y) → X → Y → ((x : X) → P (f x)) → Tag f
combine f x y p = tag
pass : {T : Set} → T → T
pass x = x
test : Tag {Box} {Box} |}
        ^ map ^ "\ntest = combine _ (box true) (box true) (pass λ { (box "
        ^ pattern ^ ") → " ^ body ^ " })\n"
      in
      let identity = "(λ x → x)" in
      accepts ~bare:true (source identity "x" "m");
      rejects ~bare:true (source identity "x" "m {true}") "!=<";
      rejects ~bare:true
        (source identity "true" "m")
        "incomplete pattern matching";
      rejects ~bare:true (source "_" "x" "m") "unsolved metavariable");
  it "should check a pattern lambda after a later operand solves its domain"
    (fun () ->
      let tree =
        {|
open import Agda.Primitive
record Value : Set₁ where
  field family : Set
record K& (V : Value) : Set where
  constructor wrap
  field value : Value.family V
postulate
  Tree : Value → Set
  Any : ∀ {p} {V : Value} → (K& V → Set p) → Tree V → Set
  V : Value
  t : Tree V
|}
      in
      (* [V] of [Any] is known only from [t], after the lambda. *)
      accepts (tree ^ "body : Set\nbody = Any (λ{ (wrap x) → x ≡ x }) t\n");
      accepts (tree ^ "postulate signature : Any (λ{ (wrap x) → x ≡ x }) t\n");
      rejects
        (tree ^ "postulate bad : (u : Tree _) → Any (λ{ (wrap x) → x ≡ x }) u\n")
        "unsolved");
  it "should infer a later pattern domain through an omitted instance"
    (fun () ->
      let source =
        {|
data Option (A : Set) : Set where
  none : Option A
  some : A → Option A
record Walk (T : Set → Set) : Set₁ where
  field run : {A : Set} → (A → ℕ) → T A → ℕ
record Class (T : Set → Set) : Set where
  field value : ℕ
|}
      in
      let evidence =
        "instance\n  c : Class Option\n  c = record { value = 0 }\n"
      in
      let build binder =
        "build : {T : Set → Set} → " ^ binder
        ^ " → ({A : Set} → (A → ℕ) → T A → ℕ) → Walk T\n\
           build walk = record { run = walk }\n"
      in
      let example =
        {|
example : Walk Option
example = build λ where
  f none → 0
  f (some x) → f x
proof : Walk.run example suc (some 1) ≡ 2
proof = refl
|}
      in
      let options = "{-# OPTIONS --erasure #-}\n" in
      List.iter
        (fun binder ->
          accepts ~options (source ^ evidence ^ build binder ^ example);
          rejects ~options
            (source ^ build binder ^ example)
            "No instance of type Class Option")
        [ "⦃ Class T ⦄"; ".⦃ Class T ⦄"; "⦃ @0 d : Class T ⦄" ];
      let prefix = source ^ evidence ^ build "⦃ Class T ⦄" in
      rejects
        (prefix ^ "bad : Walk Option\nbad = build λ where\n  f none → 0\n")
        "incomplete pattern matching";
      rejects
        (prefix ^ "instance\n  d : Class Option\n  d = record { value = 1 }\n"
       ^ example)
        "Resolve instance argument of type Class Option");
  it "should check a postponed lambda before reporting its instance" (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source =
        {|
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Void : Set where

data Reflects (P : Set) : Bool → Set where
  holds : P → Reflects P true
  refutes : (P → Void) → Reflects P false

record Dec (P : Set) : Set where
  constructor because
  field
    verdict : Bool
    proof : Reflects P verdict

pattern yes p = because true (holds p)
pattern no p = because false (refutes p)

data Evidence {A : Set} (x y : A) : Set where
  evidence : Evidence x y

record Compare (A : Set) : Set where
  field decide : (x y : A) → Dec (Evidence x y)

open Compare ⦃...⦄ using (decide)

instance
  natural : Compare Nat
  natural .Compare.decide _ _ = yes evidence

  boolean : Compare Bool
  boolean .Compare.decide _ _ = yes evidence

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

apply : {A B : Set} → A → (A → B) → B
apply x use = use x

|}
      in
      let check instance_ =
        source
        ^ {|
check : (x y : Nat) → Evidence x y ⊎ ((Evidence x y) → Void)
check x y = apply (decide |}
        ^ instance_ ^ {|_ _) λ where
  (yes p) → inl p
  (no p) → inr p
|}
      in
      accepts ~bare:true ~options (check "");
      rejects ~bare:true ~options (check "{A = Bool} ") "Evidence Bool";
      rejects ~bare:true ~options
        (source
       ^ {|
check : Bool
check = apply (decide _ _) λ where
  (yes _) → true
  (no _) → false
|}
        )
        "candidates natural, boolean");
  it "should postpone a pattern lambda until its argument type is known"
    (fun () ->
      let any =
        {|
infixr 9 _∘_
_∘_ : ∀ {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)
postulate
  _≤_ : ℕ → ℕ → Set
  refl′ : ∀ {x} → x ≤ x
data Any (P : ℕ → Set) : List ℕ → Set where
  here : ∀ {x xs} → P x → Any P (x ∷ xs)
map : ∀ {P Q : ℕ → Set} → (∀ {x} → P x → Q x) → ∀ {xs} → Any P xs → Any Q xs
map g (here p) = here (g p)
postulate
  xs : List ℕ
  k : Any (_≡ 3) xs
|}
      in
      (* [map]'s [P] is known only from [k], after the composition. *)
      accepts
        (any
       ^ "test : Any (_≤ 3) xs\n\
          test = (map (λ { refl → refl′ }) ∘ (λ a → a)) k\n");
      (* Nothing determines the argument type: the lambda is checked as
         it stands and cannot match. *)
      rejects
        "postulate\n\
        \  use : ∀ {P : ℕ → Set} → (∀ {x} → P x → ℕ) → ℕ\n\
         test : ℕ\n\
         test = use (λ { refl → 0 })\n"
        "cannot match");
  it "should ensure that sorts are names until they are shadowed" (fun () ->
      accepts "a : Set₁\na = Set\n";
      accepts
        {|
open import Agda.Primitive using (Level; lzero; lsuc; Setω)
u : (ℓ : Level) → Set (lsuc ℓ)
u ℓ = Set ℓ
v : u lzero
v = ℕ
every : Setω
every = (ℓ : Level) → Set ℓ
|};
      (* Setω is a name of Agda.Primitive, and Prop needs an unsupported option. *)
      rejects "every : Setω\nevery = (A : Set) → A\n" "not in scope: Setω";
      rejects "a : Set₁\na = Prop\n" "not in scope: Prop";
      rejects "a : Set₂\na = Prop₁\n" "not in scope: Prop₁";
      rejects "a : Set\na = Set ℕ ℕ\n" "at most one explicit level");
  it "should ensure that definitions in a module take its parameters" (fun () ->
      accepts
        {|
module M (A : Set) (a : A) where
  it : A
  it = a
  twice : (A → A) → A
  twice f = f (f it)
inside : M.it ℕ 3 ≡ 3
inside = refl
applied : M.twice ℕ 3 suc ≡ 5
applied = refl
|});
  it "should ensure that misused names are reported" (fun () ->
      rejects {|
variable
  A : Set
f : ℕ
f = A
|} "generalizable variable";
      rejects "f : .ℕ → ℕ\nf n = n\n" "n is irrelevant");
  it "should check the supplied operand of a deferred section" (fun () ->
      rejects
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; snd)

record Maps (A B : Set) : Set where
  field
    to : A → B
    back : B → A

maps : {A B : Set} → (to : A → B) (back : B → A) →
       ((x : A) → back (to x) ≡ x) → Maps A B
maps to back _ = record { to = to ; back = back }

bad : Maps (Σ ℕ (λ _ → ℕ)) ℕ
bad = maps snd (true ,_) (λ _ → refl)
|}
        "!=< Nat");
  it "should reject a constructor whose datatype nothing determines" (fun () ->
      rejects
        {|
data A : Set where
  c : ℕ → A
data B : Set where
  c : ℕ → B
f : ℕ
f = (λ y → 0) (c 1)
|}
        "ambiguous constructor: the expected type is not yet known");
  it "should require a record type for a record expression" (fun () ->
      rejects "f : ℕ → ℕ\nf = record { }\n" "is not a record type");
  it "should let a later argument determine a bare field's record" (fun () ->
      let records =
        {|
record S : Set where
  field f : Bool
record T : Set where
  field f : Bool
open S
open T
apply : ∀ {A B : Set} → (A → B) → A → B
apply g x = g x
cong : ∀ {A B : Set} (g : A → B) {x y} → x ≡ y → g x ≡ g y
cong g refl = refl
|}
      in
      accepts
        (records
       ^ {|
first : S → Bool
first s = apply f s
second : T → Bool
second t = apply (f) t
dependent : ∀ {s t : S} → s ≡ t → S.f s ≡ S.f t
dependent p = cong f p
shadow : (Bool → Bool) → Bool
shadow f = apply f true
|}
        );
      rejects
        (records ^ "bad : Bool → Bool\nbad s = apply f s\n")
        "not a record type";
      rejects (records ^ "bad : Bool\nbad = apply f _\n") "not yet known";
      rejects (records ^ "bad : S → Bool\nbad s = apply T.f s\n") "S !=< T";
      rejects
        (records
       ^ "bad : ∀ {s t : S} → s ≡ t → true ≡ false\nbad p = cong f p\n")
        "!=< true")
