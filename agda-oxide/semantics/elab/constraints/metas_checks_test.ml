let accepts, rejects = Source_cases.(accepts, rejects)
let polymorphism = Metas_inferred_levels_test.polymorphism

let register it =
  it "should infer nested record arguments under retained kernel calls"
    (fun () ->
      let source a b =
        {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Kernel where
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Point (A : Set) : Set where
  constructor marked
  field
    unit : A
    law : (x y : A) → (p q : x ≡ y) → p ≡ q
open Point using (unit; law)
Obj : Set₁
Obj = Σ Set Point
record Preserves (A B : Obj) (f : fst A → fst B) : Set where
  field image : f (unit (snd A)) ≡ unit (snd B)
Hom : Obj → Obj → Set
Hom A B = Σ (fst A → fst B) (Preserves A B)
K : {A B : Obj} → Hom A B → fst A → Set
K {B = B} f x = fst f x ≡ unit (snd B)
Prop : Set → Set
Prop T = (x y : T) → x ≡ y
lemma : {A B : Obj} (f : Hom A B) (x : fst A)
      → Prop (K {|}
        ^ a ^ "} {" ^ b
        ^ {|} f x)
lemma {B = B} f x = law (snd B) (fst f x) (unit (snd B))
example : (A B : Obj) (f : Hom A B) (x : fst A) → Prop (K f x)
example A B f x = lemma _ _
|}
      in
      let a = "A .fst , marked (A .snd .unit) (A .snd .law)" in
      let b = "B .fst , marked (B .snd .unit) (B .snd .law)" in
      accepts ~bare:true (source a b);
      rejects ~bare:true (source a a) "!=");
  it
    "should expose generalized record fields before searching a dependent class"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source instances field =
        {|open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Primitive using (Level; _⊔_; lsuc)
record Iso {a b : Level} (F : Set a → Set b → Set (a ⊔ b))
    (G : Set b → Set a → Set (a ⊔ b)) (A : Set a) (B : Set b) : Set (a ⊔ b) where
  no-eta-equality
  field to : F A B
        from : G B A
record Notation {a b r} (A : Set a) (B : Set b) (R : Set r) : Set (a ⊔ b ⊔ r) where
  field pair : A → B → R
open Notation ⦃ ... ⦄ using (pair)
record Adj {a b} (A : Set a) (B : Set b) : Set (lsuc (a ⊔ b)) where
  no-eta-equality
  field relates : A → B → Set
open Adj ⦃ ... ⦄ using (relates)
Fun : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
Fun A B = A → B
instance
  maps : ∀ {a b} → Notation (Set a) (Set b) (Set (a ⊔ b))
  maps .pair = Iso Fun Fun
|}
        ^ instances
        ^ {|private variable
  a b : Level
  A : Set a
  B : Set b
test : (i : pair A B) → relates (Iso.to i) (Iso.|}
        ^ field ^ " i)\ntest i = tt\n"
      in
      let instance name =
        "  " ^ name
        ^ " : ∀ {a b} {A : Set a} {B : Set b} → Adj (A → B) (B → A)\n  " ^ name
        ^ " .relates f g = ⊤\n"
      in
      let first = instance "funs" in
      accepts ~bare:true ~options (source first "from");
      rejects ~bare:true ~options (source first "to") "No instance of type Adj";
      rejects ~bare:true ~options (source "" "from") "No instance of type Adj";
      rejects ~bare:true ~options
        (source (first ^ instance "other") "from")
        "candidates funs, other");
  it "should check an inferred partial element on its declared face" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source face endpoint index =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical using (I; i0; i1; Partial; itIsOne; primINeg)
open import Agda.Builtin.Cubical.Sub using (Sub)
test : (A : I → Set) (i : I) (p : Partial %s (A i))
     → (f : (q : Partial %s (A %s)) → Sub (A %s) %s q)
     → Sub (A %s) %s (λ { (i = %s) → p itIsOne })
test A i p f = f _
|}
          face face index index face index face endpoint
      in
      accepts ~bare:true ~options (source "i" "i1" "i1");
      accepts ~bare:true ~options (source "(primINeg i)" "i0" "i0");
      rejects ~bare:true ~options (source "i" "i1" "i0") "A i1 !=< A i0";
      rejects ~bare:true ~options
        (source "(primINeg i)" "i0" "i1")
        "A i0 !=< A i1");
  it "should recover the path carrier before retrying a pending dual" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source extra endpoint =
        {|open import Agda.Primitive.Cubical using (I; primINeg)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
record Dual {A B : Set} (R : A → B → Set) (S : B → A → Set) : Set where
  no-eta-equality
  field rev : {x : A} {y : B} → R x y → S y x
open Dual ⦃ ... ⦄ using (rev)
sym : {A : Set} {R : A → A → Set} ⦃ d : Dual R R ⦄ {x y : A} → R x y → R y x
sym = rev
instance
  dual : {A : I → Set} → Dual (λ x y → PathP A x y) (λ x y → PathP (λ i → A (primINeg i)) x y)
  dual .rev p i = p (primINeg i)
open import Agda.Builtin.Unit using (⊤)
instance
  alt : {A B : Set} → Dual {A} {B} (λ _ _ → ⊤) (λ _ _ → ⊤)
  alt .rev p = p
path : (A : Set) → A → A → Set
path A x y = x ≡ y
record Inv {A B : Set} (P : A → B → Set) (Q : B → A → Set) (R : A → A → Set)
  ⦃ r : Dual Q P ⦄ : Set where
  no-eta-equality
  field law : {x : A} {y : B} → Q y x → R x x
open Inv ⦃ ... ⦄ using (law)
instance
  inv : {A : Set} → Inv (path A) (path A) (path A)
  inv .law {x} _ _ = x
|}
        ^ extra ^ "check : {A : Set} {x y : A} → x ≡ y → x ≡ " ^ endpoint
        ^ "\ncheck p = law (sym p)\n"
      in
      accepts ~bare:true ~options (source "" "x");
      rejects ~bare:true ~options (source "" "y") "No instance of type Inv";
      rejects ~bare:true ~options
        (source
           {|  other : {A : Set} → Inv (path A) (path A) (path A)
  other .law {x} _ _ = x
|}
           "x")
        "candidates inv, other");
  let a_signature's_level_may_depend_on_a_level_it_binds () =
    accepts
      {|
open import Agda.Primitive using (Level; _⊔_; lsuc; lzero)
variable
  a ℓ₁ ℓ₂ : Level
  A : Set a
Rel : Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Rel A ℓ = A → A → Set ℓ
_Respects_ : (A → Set ℓ₁) → Rel A ℓ₂ → Set _
P Respects _∼_ = ∀ {x y} → x ∼ y → P x → P y
Substitutive : Rel A ℓ₁ → (ℓ₂ : Level) → Set _
Substitutive {A = A} _∼_ p = (P : A → Set p) → P Respects _∼_
-- The underscore depends on the level,
F : (ℓ : Level) → Set _
F ℓ = Set ℓ
-- or it does not,
G : (ℓ : Level) → Set _
G ℓ = ℕ
x : G lzero
x = 1
-- under a hidden binder and under further binders alike.
H : ∀ {ℓ} → Set ℓ → Set _
H {ℓ} X = X → Set ℓ
K : (ℓ : Level) → (X : Set ℓ) → (X → X) → Set _
K ℓ X f = X
|};
    (* Used as a term, a type that quantifies over the level it lives at is
     in Setω. *)
    rejects
      {|
open import Agda.Primitive using (Level)
F : (ℓ : Level) → Set _
F ℓ = Set ℓ
bad : Set₁
bad = (ℓ : Level) → F ℓ
|}
      "Setω !=< Set₁"
  in
  it "should leave an indexed argument unsolved when two constructors fit"
    (fun () ->
      let declarations =
        {|
data Index : ℕ → Set where
  first : ∀ {n} → Index (suc n)
  next : ∀ {n} → Index n → Index (suc n)
  skip : ∀ {n} → Index n → Index (suc n)

rank : ∀ {n} → Index n → ℕ
rank first = zero
rank (next i) = suc (rank i)
rank (skip i) = suc (rank i)

select : ∀ {n} {i : Index (suc n)} → Index (rank i) → Index n → Index n
select j fallback = fallback

choose : ∀ {n} (i : Index n) → Index (suc (rank i)) → Index n
|}
      in
      accepts (declarations ^ "choose i j = select {i = next i} j i\n");
      rejects
        (declarations ^ "choose i j = select j i\n")
        "unsolved metavariable");
  it "should ensure that universe levels follow from the types of solutions"
    (fun () ->
      accepts
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
id : ∀ {a} {A : Set a} → A → A
id x = x
a : ℕ
a = id 1
b : Set₁
b = id Set
c : Set₂
c = id (id Set₁)
pair : ∀ {a b} (A : Set a) (B : Set b) → Set (a ⊔ b)
pair A B = A → B
d : Set₁
d = pair ℕ Set
|});
  it "should ensure that a function type takes the level of both sides"
    (fun () ->
      accepts {|
a : Set₁
a = Set → ℕ
b : Set₁
b = ℕ → Set
c : Set
c = ℕ → ℕ
|};
      rejects "a : Set\na = Set → ℕ\n" "Set₁ !=< Set";
      (* The level is known only after the quantified variable's type is. *)
      accepts "same : ∀ (x y : ℕ) → Set\nsame x y = x ≡ y\n";
      accepts "eq : Set\neq = ∀ n → n + 0 ≡ n\n");
  it "should ensure that unsolved metavariables are reported where they arose"
    (fun () ->
      rejects "u : Set₁\nu = _\n" "unsolved metavariable";
      rejects
        {|
const : {A B : Set} → A → B → A
const x _ = x
bad : ℕ
bad = const 0 _
|}
        "unsolved metavariable";
      rejects "f : {A : Set} → ℕ\nf = 0\nn : ℕ\nn = f\n" "unsolved metavariable";
      (* The variable's type is never determined. *)
      rejects "f : ∀ x → ℕ\nf x = 0\n" "unsolved metavariable");
  it "should infer the unique function into an eta record" (fun () ->
      let declarations =
        {|
record Unit : Set where
  constructor unit
record Lift (A : Set) : Set where
  constructor lift
  field lower : A
|}
      in
      accepts
        (declarations
       ^ {|
value : (n : ℕ) → Lift Unit
value = _
law : Lift.lower (value 0) ≡ unit
law = refl
|}
        );
      rejects
        (declarations ^ "value : (n : ℕ) → Lift ℕ\nvalue = _\n")
        "unsolved metavariable";
      rejects
        (declarations ^ "value : (n : ℕ) → Lift Unit\nvalue = {! !}\n")
        "unsolved goal");
  it "should ensure that clauses may determine what a signature left open"
    (fun () ->
      accepts "double : ∀ n → ℕ\ndouble n = n + n\n";
      accepts
        {|
apply : ∀ {A : Set} (f : _) → A → ℕ
apply {A} f x = f x
  where
  check : A → ℕ
  check = f
|};
      (* A postulate has no clauses to do so. *)
      rejects "postulate\n  p : ∀ x → ℕ\n" "unsolved metavariable");
  it
    "should ensure that a binder without a type takes its universe from its use"
    (fun () ->
      (* The type of [y] is found from [B y]; its universe is the variable [a],
     and the function type then lives where that puts it. *)
      accepts
        (polymorphism
       ^ {|
apply : ∀ {a b} {A : Set a} {B : A → Set b} → (x : A) → (∀ y → B y) → B x
apply x f = f x
through : ∀ {a b} {A : Set a} {B : A → Set b} → ((y : _) → B y) → (x : A) → B x
through f x = f x
|}
        );
      (* A binder that nothing determines is still an error. *)
      rejects
        (polymorphism ^ "f : ∀ {a} {A : Set a} → (∀ y → A) → A → A\nf g x = x\n")
        "unsolved metavariable");
  it "should ensure that a function-valued solution determines universe levels"
    (fun () ->
      (* The family of [_$_] is solved by [λ x → B x]. Its level is read under
     the binder, since a function has no type to read off. *)
      accepts
        (polymorphism
       ^ {|
flip : ∀ {a b c} {A : Set a} {B : Set b} {C : A → B → Set c} →
       ((x : A) (y : B) → C x y) → ((y : B) (x : A) → C x y)
flip f = λ y x → f x y
infixr -1 _$_
_$_ : ∀ {a b} {A : Set a} {B : A → Set b} →
      ((x : A) → B x) → ((x : A) → B x)
f $ x = f x
_|>_ : ∀ {a b} {A : Set a} {B : A → Set b} → (x : A) → (∀ x → B x) → B x
_|>_ = flip _$_
three : (2 |> suc) ≡ 3
three = refl
|}
        ));
  it "should recover an eta pair inside a call waiting for a constructor"
    (fun () ->
      let source fields result =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma using (Σ; fst; snd)
Pair = Σ ℕ (λ _ → ℕ)
mix : ℕ → Pair → ℕ
mix zero p = fst p
mix (suc n) p = snd p
apply : (F : ℕ → ℕ → ℕ) →
        ((r s : Pair) → F %s ≡ mix (fst r) r) → ℕ
apply F law = F 2 3
goal : ℕ
goal = apply _ (λ r s → refl)
computes : goal ≡ %d
computes = refl
|}
          fields result
      in
      accepts (source "(fst r) (snd r)" 3);
      accepts (source "(snd r) (fst r)" 2);
      rejects (source "(fst r) (snd r)" 2) "!=<";
      rejects (source "(fst r) (snd s)" 3) "unsolved metavariable";
      rejects (source "(fst r) (fst r)" 3) "unsolved metavariable";
      rejects (source "(fst r) 0" 3) "unsolved metavariable");
  it "should ensure that a projection of a variable is as good as a variable"
    (fun () ->
      (* The families of [dmap] are applied to [fst p] and [snd p]. They are
     determined as functions of two arguments, because every pair of values
     is the pair of projections of some [p]. *)
      accepts
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
dmap : {A : Set} {B : A → Set} {P : A → Set} {Q : ∀ {a} → P a → B a → Set} →
       (f : (a : A) → B a) → (∀ {a} (b : P a) → Q b (f a)) →
       ((a , b) : Σ A P) → Σ (B a) (Q b)
dmap f g (x , y) = f x , g y
dmap′ : {A B : Set} {X : A → Set} {Y : B → Set} →
        ((a : A) → X a) → ((b : B) → Y b) → ((a , b) : A × B) → X a × Y b
dmap′ f g = dmap f g
swap : {A B : Set} → A × B → B × A
swap (x , y) = y , x
pick : {A B : Set} {C : A → Set} → ((p : A × B) → C (fst p)) → (a : A) → B → C a
pick f a b = f (a , b)
|});
  it "should ensure that a metavariable of a record type is its constructor"
    (fun () ->
      let unit =
        {|
open import Agda.Builtin.Unit using (⊤; tt)
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
|}
      in
      (* A record without fields has one value, so nothing is left to infer. *)
      accepts
        (unit
       ^ {|
f : ⊤ → ℕ
f _ = 1
a : ℕ
a = f _
b : ⊤ × ⊤
b = _
c : ℕ × ⊤
c = 3 , _
g : {x : ⊤} → ℕ → ℕ
g n = n
d : g 2 ≡ 2
d = refl
e : ⊤ × (⊤ × ⊤) → ℕ
e _ = 0
h : e _ ≡ 0
h = refl
|}
        );
      (* A field that is not such a record is still unknown. *)
      rejects (unit ^ "c : ℕ × ⊤\nc = _\n") "unsolved metavariable";
      (* Without eta-equality a value is not determined by its fields. *)
      rejects
        {|
record Unit : Set where
  no-eta-equality
  constructor unit
f : Unit → ℕ
f _ = 1
a : ℕ
a = f _
|}
        "unsolved metavariable");
  it
    "should leave an outer metavariable's fields to the declaration that owns \
     it" (fun () ->
      (* The absurd lambda's type mentions the omitted cocone of [!-unique].
         Settling it inside the lambda expands that metavariable, and only
         the field [!] afterwards determines it. Pinned Agda 2.8.0 accepts. *)
      accepts
        {|
record Coapex (N : Set) : Set where
  field
    ψ : ⊥ → N

record Cocone : Set₁ where
  field
    {N}    : Set
    coapex : Coapex N
  open Coapex coapex public

record Arrow (c d : Cocone) : Set where
  field
    arr     : Cocone.N c → Cocone.N d
    commute : ∀ {x} → arr (Cocone.ψ c x) ≡ Cocone.ψ d x

record Initial (c : Cocone) : Set₁ where
  field
    !        : (K : Cocone) → Arrow c K
    !-unique : ∀ {K} (f : Arrow c K) → Arrow.arr (! K) ≡ Arrow.arr f

record IsInitial (B : Set) : Set₁ where
  field
    !        : {A : Set} → B → A
    !-unique : ∀ {A} (f : B → A) → ! {A} ≡ f

module _ (colimit : Cocone) (initial : Initial colimit) where
  open Cocone colimit

  rep : ∀ K → N → Cocone.N K
  rep K = Arrow.arr (Initial.! initial K)

  t : IsInitial N
  t = record
    { !        = rep record { coapex = record { ψ = λ () } }
    ; !-unique = λ f → Initial.!-unique initial record
      { arr = f
      ; commute = λ { {()} }
      }
    }
|};
      (* The enclosing declaration still reports what nothing determines. *)
      rejects
        {|
record Coapex (N : Set) : Set where
  field
    ψ : ⊥ → N

record Box : Set₁ where
  field
    {N}   : Set
    inner : Coapex N

unique : {b : Box} → ((x : ⊥) → Coapex.ψ (Box.inner b) x ≡ Coapex.ψ (Box.inner b) x) → ℕ
unique _ = 0

bad : ℕ
bad = unique λ { () }
|}
        "unsolved metavariable");
  it "should ensure that a signature's level may depend on a level it binds"
    a_signature's_level_may_depend_on_a_level_it_binds;
  it "should ensure that an equation solved late still settles its levels"
    (fun () ->
      (* The family [C] of the composition is found only when a postponed
     equation is retried at the end; its universe level is an obligation
     that must be settled after that, not before. *)
      accepts
        {|
open import Agda.Primitive using (Level)
variable
  a b c : Level
  A : Set a
  B : Set b
if_then_else_ : {X : Set a} → Bool → X → X → X
if true then x else y = x
if false then x else y = y
¬_ : Set a → Set a
¬ A = A → ⊥
infixr 9 _∘_
_∘_ : ∀ {A : Set a} {B : A → Set b} {C : {x : A} → B x → Set c} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
      ((x : A) → C (g x))
f ∘ g = λ x → f (g x)
data Reflects (A : Set a) : Bool → Set a where
  ofʸ : A → Reflects A true
  ofⁿ : ¬ A → Reflects A false
invert : ∀ {b} → Reflects A b → if b then A else ¬ A
invert (ofʸ a) = a
invert (ofⁿ ¬a) = ¬a
t : Reflects A false → (B → A) → B → ⊥
t r g = invert r ∘ g
|});
  it "should ensure that an unknown function type is refined in scope"
    (fun () ->
      accepts
        {|
compose : ∀ {A B C : Set} → (B → C) → (A → B) → A → C
compose f g = λ x → f (g x)
twice : ℕ → ℕ
twice = compose suc suc
|};
      accepts
        {|
flip : ∀ {A B : Set} {C : A → B → Set} →
       ((x : A) (y : B) → C x y) → ((y : B) (x : A) → C x y)
flip f = λ y x → f x y
app : ∀ {A : Set} {B : A → Set} → ((x : A) → B x) → ((x : A) → B x)
app f x = f x
pipe : ∀ {A : Set} {B : A → Set} → (a : A) → (∀ a → B a) → B a
pipe = flip app
|};
      (* A family that is never given a type stays unsolved instead of looping. *)
      rejects "f : ∀ {A : Set} {B} (a : A) (b : B a) → A\nf a b = a\n"
        "unsolved metavariable");
  it "should require checked evidence for an irrelevant underscore" (fun () ->
      rejects
        {|
data Evidence : ℕ → Set where
  step : (n : ℕ) → Evidence (suc n)

probe : (n : ℕ) → .(Evidence n) → ℕ
probe zero _ = zero
probe (suc n) _ = n

bad : (n : ℕ) → ℕ
bad n = probe n _
|}
        "unsolved metavariable");
  it "should infer a whole irrelevant function from checked evidence" (fun () ->
      let declarations =
        {|
Proof : ℕ → Set
Proof n = ∀ {k} → k ≡ n → k ≡ n

hide : (n : ℕ) → .(Proof n) → ℕ
hide zero _ = zero
hide (suc n) _ = n

id : (n : ℕ) → Proof n
id n p = p

known : (n : ℕ) → ℕ
known n = hide n (id n)
|}
      in
      accepts (declarations ^ "ok : ∀ n → known n ≡ hide n _\nok n = refl\n");
      rejects
        (declarations ^ "bad : ∀ n → hide n _ ≡ hide n _\nbad n = refl\n")
        "unsolved metavariable";
      rejects
        (declarations
       ^ "bad : ∀ n → hide n (id (suc n)) ≡ hide n _\nbad n = refl\n")
        "!=<");
  it "should solve a sum that returns its variable addend" (fun () ->
      (* Only zero leaves [m] unchanged. *)
      accepts "x : ∀ m → _ + m ≡ m\nx m = refl\n";
      accepts "x : ∀ m → suc _ + m ≡ suc (suc m)\nx m = refl\n";
      (* Upstream leaves these open. *)
      rejects "x : ∀ m → _ + suc m ≡ suc m\nx m = refl\n" "unsolved";
      rejects "x : ∀ m → _ + (m + m) ≡ m + m\nx m = refl\n" "unsolved";
      (* Pinned Agda 2.8.0 inverts [_+_] here and reports [m != n]. *)
      rejects "x : ∀ m n → _ + m ≡ n\nx m n = refl\n" "!=<");
  (* Conformance with PatternFragment in core/unify.agda (record 0446): a
     metavariable is solved from a spine of distinct variables and a
     right-hand side that mentions only them. A constructor in the spine,
     a variable outside it, or a repeated variable that the right-hand
     side mentions leaves several solutions or none, and the input is
     refused. Pinned Agda 2.8.0 gives the same answers. *)
  it "should compare stuck spines only as the stuck spine model allows"
    (fun () ->
      (* [StuckSpines] in unify.agda (decision 0505). Pinned Agda 2.8.0
         gives the same three answers. *)
      let recursive = {|
g : ℕ → ℕ
g zero = zero
g (suc n) = g n
|} in
      (* The suc clause returns a call of g, so g ?m = g x has the second
         solution suc x, which a later argument forces. *)
      accepts
        (recursive
       ^ {|
pick : (x : ℕ) {m : ℕ} → g m ≡ g x → m ≡ suc x → ℕ
pick x _ _ = x

use : ℕ → ℕ
use x = pick x refl refl
|}
        );
      rejects
        (recursive
       ^ {|
pick : (x : ℕ) {m : ℕ} → g m ≡ g x → ℕ
pick x _ = x

use : ℕ → ℕ
use x = pick x refl
|}
        )
        "unsolved metavariable";
      (* No clause of h returns a call of h, so x is the only solution. *)
      accepts
        {|
h : ℕ → ℕ
h zero = zero
h (suc n) = suc (suc n)

pick : (x : ℕ) {m : ℕ} → h m ≡ h x → ℕ
pick x _ = x

use : ℕ → ℕ
use x = pick x refl
|});
  it "should solve metavariables exactly in the pattern fragment model"
    (fun () ->
      let pick spine family body =
        "pick : {F : " ^ family ^ "} → (" ^ spine ^ " → " ^ body
        ^ ") → ℕ\npick _ = 0\nt : ℕ\nt = pick (λ _ → refl)\n"
      in
      let pick2 spine family body =
        "pick : {F : " ^ family ^ "} → (" ^ spine ^ " → " ^ body
        ^ ") → ℕ\npick _ = 0\nt : ℕ\nt = pick (λ _ _ → refl)\n"
      in
      accepts (pick2 "(x y : ℕ)" "ℕ → ℕ → ℕ" "F x y ≡ y");
      accepts (pick "(x : ℕ)" "ℕ → ℕ → ℕ" "F x x ≡ zero");
      rejects (pick "(x : ℕ)" "ℕ → ℕ" "F (suc x) ≡ x") "unsolved";
      rejects (pick2 "(x y : ℕ)" "ℕ → ℕ" "F x ≡ y") "unsolved";
      rejects (pick "(x : ℕ)" "ℕ → ℕ → ℕ" "F x x ≡ x") "unsolved")
