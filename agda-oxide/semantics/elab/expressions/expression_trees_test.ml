let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a section operand from dependent path endpoints" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source ~leading args =
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
record R (G : Set) : Set where
  field
    _·_ : G → G → G
    inv : G → G
postulate
  cong : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
  subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
module _ (g : Σ Set R) (P : fst g → Set) where
  open R (snd g)
  postulate
    dist : (x y : fst g) → inv y · inv x ≡ inv (x · y)
|}
        ^ (if leading then
             {|
  result : (a b : fst g) → P ((inv b · inv a) · (a · b)) → P (inv (a · b) · (a · b))
  result a b p = subst P (cong (_· _) (dist |}
           else
             {|
  result : (a b : fst g) → P ((a · b) · (inv b · inv a)) → P ((a · b) · inv (a · b))
  result a b p = subst P (cong (_ ·_) (dist |})
        ^ args ^ {|)) p
|}
      in
      List.iter
        (fun leading ->
          accepts ~options ~bare:true (source ~leading "_ _");
          rejects ~options ~bare:true (source ~leading "b a") "!=<")
        [ false; true ]);
  it "should infer the hole in a trailing relation section before transport"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint =
        {|
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
Rel : Set → Set₁
Rel A = A → A → Set
opaque
  _≤_ : Nat → Nat → Set
  m ≤ n = Σ Nat (λ k → m + k ≡ n)
  _<_ : Rel Nat
  m < n = suc m ≤ n
record Ref {a} (P : Set a) : Set a where
  field absurd : P → Nat
postulate
  inst : {m : Nat} → Ref (suc m ≤ m)
instance
  registered : {m : Nat} → Ref (suc m ≤ m)
  registered = inst
use : ∀ {a} {P : Set a} → ⦃ Ref P ⦄ → P → Nat
use ⦃ r ⦄ = Ref.absurd r
postulate subst : {A : Set} {x y : A} → (B : A → Set) → x ≡ y → B x → B y

opaque
  unfolding _<_
  example : {x y z : Nat} → x < y → y ≡ |}
        ^ endpoint ^ {| → Nat
  example p q = use (subst (_ <_) q p)
|}
      in
      accepts ~options ~bare:true (source "x");
      rejects ~options ~bare:true (source "z") "No instance of type Ref");
  it
    "should infer a local helper with a predicate and an element in either \
     order" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source inputs binders result =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (Nat)
Act : Bool → Set → Set → Set
Act true A B = A → B
Act false A B = A
record Map (b : Bool) (F A B : Set) : Set where
  infixl 30 _#_
  field _#_ : F → Act b A B
open Map ⦃ ... ⦄
instance
  mn : Map false Nat Bool Nat
  mn ._#_ _ = true
  mb : Map true Bool Nat Nat
  mb ._#_ _ n = n
record Inv (A B : Set) : Set where
  field inv : A → B
open Inv ⦃ ... ⦄
instance
  ib : Inv Bool Bool
  ib .inv b = b
postulate
  use : {A B : Set} → (A → B) → (|}
        ^ inputs ^ {| → Bool) → A → B → Bool
test : Bool → Bool → Nat → |}
        ^ result ^ {| → Bool
test f g = h where
  h = use (f #_) (λ |} ^ binders
        ^ {| → p (inv g # y))
|}
      in
      let forward = source "(A → Bool) → B" "p y" in
      accepts ~bare:true ~options (forward "Nat");
      accepts ~bare:true ~options (source "B → (A → Bool)" "y p" "Nat");
      rejects ~bare:true ~options (forward "Bool") "Bool !=< Nat");
  it "should infer an interval family from a later path before applying a map"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source arg =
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
  mn : Map false Nat
  mn ._#_ _ = Agda.Builtin.Nat.zero
open import Agda.Primitive.Cubical using (I; i0; i1)
open import Agda.Builtin.Cubical.Path
postulate
  act : {A : I → Set} → ((i : I) → A i → Nat) → {x : A i0} {y : A i1} → PathP A x y → Nat
test : (f g : Bool) → f ≡ g → Nat
test f g p = act (λ i e → e # |}
        ^ arg ^ ") p\n"
      in
      accepts ~bare:true ~options (source "Agda.Builtin.Nat.zero");
      rejects ~bare:true ~options (source "true") "Bool !=< Nat");
  it "should wait for the instance defining a local relation operand" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source carrier =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (Nat)
record Rel (A : Set) : Set₁ where
  field _⇒_ : A → A → Set
open Rel ⦃ ... ⦄
Act : Bool → Set
Act true = |}
        ^ carrier
        ^ {|
Act false = Nat
record Map (b : Bool) (F : Set) : Set where
  infixl 30 _#_
  field _#_ : F → Act b
open Map ⦃ ... ⦄
instance
  rb : Rel Bool
  rb ._⇒_ _ _ = Nat
  mb : Map true Bool
  mb ._#_ _ n = n
postulate
  _∙_ : Nat → Nat → Nat
  P : Nat → Nat → Set
test : (F G : Bool) → (Bool → Nat) → Set
test F G h = ∀ x y (f : x ⇒ y) → P (F # f ∙ h y) (h x ∙ G # f)
|}
      in
      accepts ~bare:true ~options (source "Nat → Nat");
      rejects ~bare:true ~options (source "Bool → Bool") "Nat !=< Bool");
  it "should infer generalized membership from a trailing index section"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source result =
        {|
open import Agda.Primitive
open import Agda.Builtin.List
record Member {l e} (A : Set e) (B : Set l) (m : Level) : Set (l ⊔ lsuc (e ⊔ m)) where
  field inside : A → B → Set m
open Member ⦃ ... ⦄
private variable
  u v : Level
  A : Set u
  x : A
instance
  list : {A : Set v} → Member A (List A) v
  list {A = T} .inside x xs = T
open import Agda.Builtin.Nat
postulate
  _!_ : List A → Nat → |}
        ^ result
        ^ {|
  Fibre : ∀ {l r} {A : Set l} {B : Set r} → (A → B) → B → Set (l ⊔ r)
  Equiv : ∀ {l r} → Set l → Set r → Set (l ⊔ r)
  f : {xs : List A} → Equiv (inside x xs) (Fibre (xs !_) x)
|}
      in
      accepts ~bare:true ~options (source "A");
      rejects ~bare:true ~options (source "Nat") "No instance of type Member");
  it "should infer the middle type of two function-like sections" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source composition middle =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (Nat; zero)
Action : Bool → Set → Set → Set
Action true A B = A → B
Action false A B = B
record Act (m : Bool) (F A B : Set) : Set₁ where
  field _#_ : F → Action m A B
open Act ⦃ ... ⦄
instance
  apply : {A B : Set} → Act true (A → B) A B
  apply ._#_ f = f
  constant : Act false Bool Bool Bool
  constant ._#_ b = b
infixr 5 _∘_
|}
        ^ composition ^ {|
(f ∘ g) x = f (g x)
test : (Bool → Nat) → (Nat → |}
        ^ middle ^ {|) → Nat → Nat
test f g = f #_ ∘ g #_
|}
      in
      let check composition =
        accepts ~bare:true ~options (source composition "Bool");
        rejects ~bare:true ~options (source composition "Nat")
          "No instance of type Act"
      in
      check "_∘_ : ∀ {A B C : Set} → (B → C) → (A → B) → A → C";
      check
        {|
_∘_ : ∀ {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
    → ({a : A} (b : B a) → C a b) → (g : (a : A) → B a) → (x : A) → C x (g x)
|});
  it "should resolve an overloaded field passed before its receiver" (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source body =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Bool using (Bool; true)
record Count : Set where
  constructor count
  field key : Nat
record Flag : Set where
  constructor flag
  field key : Bool
open Count
open Flag
apply : ∀ {A B : Set} → (A → B) → A → B
apply f a = f a
|}
        ^ body
      in
      let later value =
        source
          ({|first : {X : Set} → X → X → X
first x _ = x
test : Nat
test = first key |}
         ^ value ^ "\n")
      in
      accepts ~bare:true ~options (later "(λ (x : Count) → zero) (count zero)");
      rejects ~bare:true ~options
        (later "(λ (x : Nat) → zero) zero")
        "not a record";
      accepts ~bare:true ~options (source "test = apply key (count zero)\n");
      accepts ~bare:true ~options (source "test = apply key (flag true)\n");
      rejects ~bare:true ~options
        (source "test = apply key zero\n")
        "not a record");
  it "should reject synthesis through an unsupplied instance parameter"
    (fun () ->
      rejects
        {|
record Item {{index : ℕ}} : Set where
  field proof : index ≡ zero

bad = record { proof = refl }
|}
        "inferring an instance or irrelevant record parameter");
  it "should let a use fix the type of a lambda with clauses" (fun () ->
      (* As [step] in the ring solver's [⊠-cons-hom]: a where definition
         without a signature waits until the parent clause uses it. Pinned
         Agda 2.8.0 accepts the module. *)
      accepts
        {|
app : (ℕ → ℕ) → ℕ → ℕ
app f n = f n

g : ℕ → ℕ
g n = app step n
  where
  step = λ { zero → zero ; (suc m) → m }
|});
  it "should let an enclosing use determine a split after an accumulator"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(element = "Pair") ?(result = "run xs") clause =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
fold : ∀ {A B : Set} → (B → A → B) → B → List A → B
fold f z [] = z
fold f z (x ∷ xs) = fold f (f z x) xs

Pair : Set
Pair = Σ Nat (λ _ → Bool)

compute : List %s → Nat
compute xs = %s
  where run = fold (λ { %s }) zero
|}
          element result clause
      in
      let good = "n (d , _) → d" in
      let reject text = rejects ~bare:true ~options text in
      accepts ~bare:true ~options
        (source good
       ^ {|proof : compute ((suc zero , true) ∷ []) ≡ suc zero
proof = refl
|});
      accepts ~bare:true ~options (source "_ (d , _) → d");
      reject (source "n (d , p) → p") "Bool !=< Nat";
      reject (source "n (zero , _) → n") "incomplete pattern matching";
      reject (source ~element:"Nat" good) "incomplete pattern matching";
      reject (source "n (d , _) → _") "unsolved metavariable";
      reject (source ~result:"zero" good) "cannot match on a value");
  it "should wait for the domain of a mixfix constructor pattern" (fun () ->
      let program body =
        {|
data Other : Set where
  [_] : ℕ → Other
data Wrapped : Set where
  [_] : ℕ → Wrapped
postulate
  D : Set → Set
  d : D ℕ
  map : {A B : Set} → (A → B) → (B → A) → D A → D B
  _$_ : {A : Set} {B : A → Set} → ((x : A) → B x) → ((x : A) → B x)
answer : D Wrapped
answer = map [_] (λ where [ p ] → |}
        ^ body ^ ") $ d\n"
      in
      accepts (program "p");
      rejects (program "Set") "Set₁ !=<");
  it "should refuse to infer the type of pattern syntax and hidden arguments"
    (fun () ->
      (* Checked against an unknown type, the lambda waits for a use that
         never comes. Pinned Agda 2.8.0 reports UnsolvedConstraints. *)
      rejects "f = λ { zero → zero ; (suc n) → n }\n" "unsolved constraint";
      rejects "f = λ ()\n" "a pattern-matching lambda needs an expected type";
      rejects "f = {zero}\n" "a hidden argument is not expected here";
      rejects "f = {{zero}}\n" "a hidden argument is not expected here";
      rejects "f = .zero\n" "this pattern syntax is not an expression";
      rejects "f = ...\n" "this pattern syntax is not an expression");
  it "should require the module that a record expression opens" (fun () ->
      rejects "record R : Set where\n  field x : ℕ\nr : R\nr = record { M }\n"
        "no module M in scope");
  (* Pinned Agda 2.8.0 checks or rejects each of the following modules as
     agx does. *)
  it "should check a projected family after a later argument determines it"
    (fun () ->
      let program family =
        {|
open import Agda.Builtin.Sigma
postulate
  use : {B : ℕ → Set} → (Σ ℕ B → ℕ) → (C : ℕ → Set) → C ≡ B → ℕ
test : ℕ
test = use (λ e → e .snd .fst) |}
        ^ family ^ " refl\n"
      in
      accepts (program "(λ n → Σ ℕ (λ _ → Bool))");
      rejects (program "(λ n → Bool)") "!=<");
  it "should project from the supplied record through an instance opening"
    (fun () ->
      let fields =
        {|
record C (A : Set) : Set where
  field a : A
record R (A : Set) {{c : C A}} : Set where
  field f : A → A
open R {{...}}
record S : Set where
  field f : ℕ → ℕ
open S
|}
      in
      accepts
        (fields
       ^ {|
read : (c : C ℕ) → R ℕ {{c}} → ℕ
read c r = f r 3
named : (c : C ℕ) → R ℕ {{c}} → ℕ
named c r = f {{c = c}} r 3
postfix : (c : C ℕ) → R ℕ {{c}} → ℕ
postfix c r = r .f 3
postulate t : C ℕ
computed : postfix t (record { f = λ n → n }) ≡ 3
computed = refl
|}
        );
      rejects
        (fields
       ^ "bad : (c d : C ℕ) → R ℕ {{c}} → ℕ\nbad c d r = f {ℕ} {{d}} r 3\n")
        "d !=< c";
      rejects
        (fields
       ^ "bad : (c : C ℕ) → R ℕ {{c}} → ℕ\nbad c r = f {{c}} {{r}} r 3\n")
        "[InvalidProjectionParameter]";
      rejects (fields ^ "bad : ℕ\nbad = f 3\n") "not a record type");
  it "should use the explicit receiver of an overloaded field opened on a local"
    (fun () ->
      let source receiver =
        Printf.sprintf
          {|
record Poset : Set₁ where
  no-eta-equality
  field Ob : Set
record Category : Set₁ where
  no-eta-equality
  field Ob : Set
build : Poset → Poset → Category
build Q P = cat where
  open Poset P
  open Category
  cat : Category
  cat .Ob = Q .Ob
open import Agda.Builtin.Equality
test : (P Q : Poset) → Category.Ob (build Q P) ≡ Poset.Ob %s
test P Q = refl
|}
          receiver
      in
      accepts ~bare:true (source "Q");
      rejects ~bare:true (source "P") "!=<");
  it "should let the record type choose an overloaded postfix projection"
    (fun () ->
      accepts
        {|
record A : Set where
  field π : ℕ
record B : Set where
  field π : Bool
open A
open B

f : A → ℕ
f r = r .π

g : B → Bool
g r = r .π
|});
  it "should wait for a later use to fix an overloaded prefix receiver"
    (fun () ->
      let source =
        {|
record Count : Set where
  constructor count
  field key : ℕ
record Flag : Set where
  constructor flag
  field key : Bool
open Count
open Flag
data Tag : Set where
  pack : Count → Tag
  mark : Flag → Tag
|}
      in
      accepts
        (source
       ^ {|
data Witness : Tag → Set where
  first : ∀ {x} → key x ≡ zero → Witness (pack x)
  second : ∀ {x} → key x ≡ true → Witness (mark x)
example : Witness (pack (count zero))
example = first refl
|}
        );
      rejects
        (source ^ "postulate missing : ∀ {x} → key x ≡ zero\n")
        "the type of its principal argument is not yet known";
      rejects
        (source
       ^ {|
data Broken : Tag → Set where
  bad : ∀ {x} → key x ≡ true → Broken (pack x)
|}
        )
        "Nat !=< Bool");
  it "should insert trailing hidden arguments after resolving a field"
    (fun () ->
      accepts ~options:"{-# OPTIONS --sized-types #-}\n"
        {|
open import Agda.Builtin.Size
record R (i : Size) : Set where
  field force : {j : Size< i} → ℕ
record S : Set where
  field force : ℕ
open R
open S
postulate
  use : ℕ → R ∞ → Set
  test : ∀ {x} → use (force x) x
|});
  it "should wait for a later use to fix an overloaded postfix receiver"
    (fun () ->
      let source =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
record Count : Set where
  constructor count
  field key : Nat
record Flag : Set where
  constructor flag
  field key : Bool
open Count using (key)
open Flag using (key)
record NoKey : Set where
  field value : Nat
data Tag : Set where
  pack : Count → Tag
  mark : Flag → Tag
  absent : NoKey → Tag
|}
      in
      accepts ~bare:true
        (source
       ^ {|
data Witness : Tag → Set where
  first : ∀ {x} → x .key ≡ zero → Witness (pack x)
  second : ∀ {x} → x .key ≡ true → Witness (mark x)

first-witness : Witness (pack (count zero))
first-witness = first refl

second-witness : Witness (mark (flag true))
second-witness = second refl
|}
        );
      rejects ~bare:true
        (source
       ^ "data Broken : Set where\n  missing : ∀ {x} → x .key ≡ zero → Broken\n"
        )
        "the type of its principal argument is not yet known";
      let witness tag argument =
        source ^ "data Broken : Tag → Set where\n  missing : ∀ {x} → x .key ≡ "
        ^ argument ^ " → Broken (" ^ tag ^ " x)\n"
      in
      rejects ~bare:true (witness "absent" "zero") "no matching candidate found";
      rejects ~bare:true (witness "pack" "true") "Nat !=< Bool");
  it "should check a lambda only against a function type" (fun () ->
      rejects "f : ℕ\nf = λ x → x\n" "a lambda cannot have the type");
  it "should check sections against the function types they stand for"
    (fun () ->
      accepts
        {|
if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

f : ℕ → ℕ → ℕ
f = if true then_else_

g : Bool → ℕ
g = if_then 1 else 2

h : ℕ → ℕ
h = _+ 3

k : ℕ → ℕ
k = 2 *_

apply : (ℕ → ℕ → ℕ) → ℕ
apply op = op 1 2

t : h 1 ≡ 4
t = refl

u : apply _*_ ≡ 2
u = refl
|};
      (* A section is no polymorphic function. *)
      rejects {|
g : ({A : Set} → A → A) → ℕ
g h = h 1

t : ℕ
t = g (_+ 0)
|}
        "!=<");
  it "should desugar do statements without a binding to _>>_" (fun () ->
      accepts
        {|
record M (F : Set → Set) : Set₁ where
  field
    _>>=_ : {A B : Set} → F A → (A → F B) → F B
    _>>_ : {A B : Set} → F A → F B → F B
open M {{...}}

record Id (A : Set) : Set where
  constructor box
  field unbox : A

instance
  mId : M Id
  mId = record { _>>=_ = λ x f → f (Id.unbox x) ; _>>_ = λ _ y → y }

prog : Id ℕ
prog = do
  box 1
  x ← box 2
  box x

t : Id.unbox prog ≡ 2
t = refl
|});
  it "should infer do blocks and check them under implicit binders" (fun () ->
      (* A do block that heads an application or an operator is inferred,
         and an implicit binder of the expected type is introduced first.
         Pinned Agda 2.8.0 accepts this module. *)
      accepts
        {|data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= _ = nothing
just x >>= f = f x
t1 : {A : Set} → Maybe ℕ
t1 = do
  x ← just 1
  just (suc x)
t2 : ℕ
t2 = (do
  let f = suc
  f) 1
t3 : Maybe ℕ
t3 = ((do
  x ← just 1
  just x) >>= λ y → just y)
|})
