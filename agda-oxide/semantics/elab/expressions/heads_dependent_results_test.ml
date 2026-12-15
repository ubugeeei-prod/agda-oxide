let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let vec =
    {|
data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
  _∷_ : {n : ℕ} → A → Vec A n → Vec A (suc n)
|}
  in

  let reflects =
    {|
if_then_else_ : {A : Set₁} → Bool → A → A → A
if true then a else b = a
if false then a else b = b
data Reflects {a : Level} (A : Set a) : Bool → Set a where
  ofʸ : A → Reflects A true
  ofⁿ : (A → ⊥) → Reflects A false
of : ∀ {A : Set} {b} → if b then A else (A → ⊥) → Reflects A b
of {b = false} ¬a = ofⁿ ¬a
of {b = true} a = ofʸ a
|}
  in
  it "should use the result family to type a later lambda" (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma

infixr 4 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

zip : ∀ {C : Set} {P Q : ℕ → Set} {R : C → Set} →
      (combine : ℕ → ℕ → C) →
      (∀ {x y} → P x → Q y → R (combine x y)) →
      Σ ℕ P → Σ ℕ Q → Σ C R
zip combine proof (a , p) (b , q) = combine a b , proof p q

witness : ∀ n → Σ ℕ (λ k → ∀ m → k ≡ m → k ≡ m)
witness n = n , λ m eq → eq

proof : Σ (ℕ × ℕ) (λ p → ∀ q →
          (fst p ≡ fst q → fst p ≡ fst q) ×
          (snd p ≡ snd q → snd p ≡ snd q))
proof = zip _,_ (λ fp fq q → fp (fst q) , fq (snd q)) (witness 2) (witness 3)

first-coordinate : fst (fst proof) ≡ 2
first-coordinate = refl
|});
  it "should infer a binary family from the producer in dependent composition"
    (fun () ->
      let declarations =
        {|
compose : ∀ {A : Set} {D : A → Set}
    {B : (x : A) → D x → Set}
    {C : {x : A} → {y : D x} → B x y → Set} →
    ({x : A} → {y : D x} → (z : B x y) → C z) →
    (g : (x : A) → (y : D x) → B x y) →
    ((x : A) → (y : D x) → C (g x y))
compose f g x y = f (g x y)

data R (m n : ℕ) : Set where
  pack : m ≡ n → R m n

wrap : ∀ {m n} → m ≡ n → R m n
wrap p = pack p

add : ∀ m n → (suc m) + n ≡ suc (m + n)
add m n = refl
|}
      in
      accepts
        (declarations
       ^ {|
test : ∀ m n → R ((suc m) + n) (suc (m + n))
test = compose wrap add

computes : test 2 3 ≡ pack refl
computes = refl
|}
        );
      rejects
        (declarations
       ^ {|
incompatible : ℕ → ℕ → ℕ
incompatible x y = x + y
bad : ∀ m n → R ((suc m) + n) (suc (m + n))
bad = compose wrap incompatible
|}
        )
        "!=<";
      rejects
        (declarations
       ^ "bad : ∀ m n → R ((suc m) + n) (m + n)\nbad = compose wrap add\n")
        "!=<");
  it "should compare a blocked record result before specializing a field"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source codomain argument =
        {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)

F : Bool → Set
F true = Nat
F false = Bool

Field : Set
Field = {b : Bool} → |}
        ^ codomain
        ^ {|

Choice : Bool → Set
Choice true = Σ Field (λ _ → ⊤)
Choice false = ⊤

consume : {b : Bool} → Choice b → ⊤
consume _ = tt

test : Field → ⊤
test f = consume |}
        ^ argument ^ "\n"
      in
      accepts ~bare:true ~options (source "F b → F b" "(f , tt)");
      accepts ~bare:true ~options (source "F b → F b" "{true} (f , tt)");
      rejects ~bare:true ~options
        (source "F b → F b" "((λ {b} → f {true}) , tt)")
        "!=<";
      rejects ~bare:true ~options (source "Bool" "(f , tt)")
        "unsolved metavariable");
  it "should infer a binary family before specializing a polymorphic consumer"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source output =
        {|
_∘₂_ : ∀ {a b c d} {A : Set a} {D : A → Set d}
    {B : (x : A) → D x → Set b}
    {C : {x : A} {y : D x} → B x y → Set c} →
    ({x : A} {y : D x} (z : B x y) → C z) →
    (g : (x : A) (y : D x) → B x y) →
    ((x : A) (y : D x) → C (g x y))
(f ∘₂ g) x y = f (g x y)

wrap : ∀ {ℓ} {A : Set ℓ} → (Bool → A) → Bool → A
wrap f b = f b

lift : (ℕ → ℕ → ℕ) → ℕ → ℕ → Bool → ℕ
lift f x y b = f x y

first : ℕ → ℕ → ℕ
first x y = x

test : ℕ → |}
        ^ output ^ "\ntest = wrap ∘₂ lift first\n"
      in
      let computes result =
        source "ℕ → Bool → ℕ" ^ "β : test 3 5 true ≡ " ^ result ^ "\nβ = refl\n"
      in
      accepts ~options (computes "3");
      rejects ~options (computes "5") "!=<";
      rejects ~options (source "Bool → Bool → ℕ") "!=<";
      rejects ~options (source "ℕ → Bool → Bool") "!=<");
  it "should type a pattern lambda inside a dependent composition" (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma

data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B

either : ∀ {A B : Set} {C : Sum A B → Set} →
         ((x : A) → C (left x)) → ((y : B) → C (right y)) →
         (s : Sum A B) → C s
either f g (left x) = f x
either f g (right y) = g y

map : ∀ {A B : Set} {P : A → Set} {Q : B → Set} →
      (f : A → B) → (∀ {x} → P x → Q (f x)) → Σ A P → Σ B Q
map f g (x , y) = f x , g y

infixr 9 _∘_
_∘_ : ∀ {A : Set} {B : A → Set} {C : {x : A} → B x → Set} →
      (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
      ((x : A) → C (g x))
f ∘ g = λ x → f (g x)

data Shape : Sum ℕ ℕ → Set where
  is-left : ∀ {n} → ℕ → Shape (left n)
  is-right : ∀ {n} → ℕ → Shape (right n)

Source : Set
Source = ℕ → Σ ℕ (λ _ → ℕ → ℕ)

lift : Source → Source → (y : Sum ℕ ℕ) →
       Σ (Sum ℕ ℕ) (λ s → Shape s → Shape y → ℕ)
lift f g = either
  (map left (λ { next (is-left n) _ → next n }) ∘ f)
  (map right (λ { next (is-right n) _ → next n }) ∘ g)

source : Source
source n = n , λ q → q

checked : snd (lift source source (left 7)) (is-left 2) (is-left 0) ≡ 2
checked = refl
|});
  it "should reject a deferred constructor that conflicts with a solved value"
    (fun () ->
      rejects
        {|
data Left : Set where
  red : Left
data Right : Set where
  red blue : Right

judge : {A : Set} (a : A) {b : A} → a ≡ b → Bool
judge a p = true

source : blue ≡ blue
source = refl

bad : Bool
bad = judge red source
|}
        "constructor conflicts with the expected result");
  it "should check written constructor operands once the result is known"
    (fun () ->
      let wrappers =
        {|
data Box (A : Set) : Set where
  pack : A → Box A

data Other (A : Set) : Set where
  pack : A → Other A

map : {A B : Set} → (A → B) → Box A → Box B
map f (pack x) = pack (f x)
|}
      in
      accepts
        (wrappers
       ^ {|
map-pack : ∀ {A B : Set} {f : A → B} {b a} →
           b ≡ pack a → map f b ≡ pack (f a)
map-pack refl = refl

law : map suc (pack 2) ≡ pack 3
law = map-pack {f = suc} {b = pack 2} {a = 2} refl
|}
        );
      rejects
        (wrappers
       ^ {|
bad : ∀ {f : ℕ → ℕ} {b} → b ≡ pack true → map f b ≡ pack 0
bad refl = refl
|}
        )
        "Bool";
      rejects
        (wrappers
       ^ {|
ignore : {A : Set} → A → Bool
ignore _ = true

bad : Bool
bad = ignore (pack 0)
|}
        )
        "ambiguous constructor");
  it "should settle constructors in the source of a generalizable variable"
    (fun () ->
      rejects
        {|
data Left : Set where
  red : Left
data Right : Set where
  red blue : Right

judge : {A : Set} (a : A) {b : A} → a ≡ b → Bool
judge a p = true

source : blue ≡ blue
source = refl

data Box : Bool → Set where
  item : Box true

variable x : Box (judge red source)

constant : x ≡ x
constant = refl
|}
        "constructor conflicts with the expected result");
  it "should reject a deferred constructor whose type stays unknown" (fun () ->
      rejects
        {|
data Left : Set where
  red : Left
data Right : Set where
  red : Right

ignore : {A : Set} → A → Bool
ignore _ = true

bad : Bool
bad = ignore red
|}
        "ambiguous constructor");
  it "should use a function's result datatype without leaking its binders"
    (fun () ->
      accepts
        {|
data Box (A : Set) : Set where
  pack : A → Box A
data Other : Set where
  pack : ℕ → Other

selected : ℕ → Box ℕ
selected = pack

get : Box ℕ → ℕ
get (pack n) = n

test : get (selected 3) ≡ 3
test = refl
|});
  it "should reject underdetermined and ill-typed constructor candidates"
    (fun () ->
      let prefix =
        {|
data Left : Set where
  wrap : ℕ → Left
known : ℕ
known = 3
|}
      in
      let different =
        prefix ^ "data Right : Set where\n  wrap : Bool → Right\n"
      in
      List.iter
        (fun expression ->
          rejects
            (different ^ "bad = " ^ expression ^ "\n")
            "ambiguous constructor")
        [ "wrap _"; "wrap 3" ];
      rejects
        (prefix
       ^ "data Right : Set where\n  wrap : ℕ → Right\nbad = wrap known\n")
        "ambiguous constructor";
      rejects
        (prefix
       ^ {|
data Poly : Set₁ where
  wrap : {A : Set} → A → Poly
bad = wrap known
|}
        )
        "ambiguous constructor";
      rejects (different ^ "bad : Right\nbad = wrap known\n") "!=<";
      rejects
        {|
data Left : Set where
  wrap : (n : ℕ) → n ≡ 0 → Left
data Right : Set where
  wrap : (b : Bool) → b ≡ false → Right

one : ℕ
one = 1

equality : 0 ≡ 0
equality = refl

bad = wrap one equality
|}
        "!=<");
  it "should use a dependent result to resolve a constructor operand" (fun () ->
      let definitions =
        {|
module Other where
  data Index : ℕ → Set where
    suc : ∀ {n} → Index n → Index (Agda.Builtin.Nat.suc n)
open Other using (suc)

cong : {A B : Set} {x y : A} → (f : A → B) → x ≡ y → f x ≡ f y
cong f refl = refl

infixr 9 _∘_
_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)
|}
      in
      accepts
        (definitions
       ^ {|
bump : ℕ → ℕ
bump = Agda.Builtin.Nat.suc

example : {n m : ℕ} → (bump n ≡ bump m → ℕ) → n ≡ m → ℕ
example f = f ∘ cong (suc)
|}
        );
      rejects
        (definitions
       ^ {|
bump : ℕ → ℕ
bump n = Agda.Builtin.Nat.suc (Agda.Builtin.Nat.suc n)

bad : {n m : ℕ} → n ≡ m → bump n ≡ bump m
bad = cong suc
|}
        )
        "constructor conflicts with the expected result");
  it
    "should ensure that constructor parameters come from the type, not the term"
    (fun () ->
      accepts
        {|
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
a : Maybe ℕ
a = just 1
b : Maybe (Maybe Bool)
b = just nothing
c : just 1 ≡ just (0 + 1)
c = refl
wrap : ℕ → Maybe ℕ
wrap = just
|});
  it "should ensure that a constructor takes its parameters as hidden arguments"
    (fun () ->
      (* Before its own hidden arguments, by position or by name. *)
      accepts
        (vec
       ^ {|
a : Vec ℕ 1
a = _∷_ {ℕ} {0} 1 []
b : Vec ℕ 1
b = _∷_ {n = 0} 1 []
c : Vec ℕ 1
c = _∷_ {A = ℕ} 1 []
d : a ≡ b
d = refl
data Box (A : Set) : Set where
  box : A → Box A
e = box {ℕ} 1
f : e ≡ box 1
f = refl
|}
        );
      (* So the first hidden argument is the parameter, not the length. *)
      rejects (vec ^ "a : Vec ℕ 1\na = _∷_ {0} 1 []\n") "Nat !=< Set";
      (* A parameter that is written must be the one the type asks for. *)
      rejects (vec ^ "a : Vec ℕ 1\na = _∷_ {Bool} 1 []\n") "Bool !=< Nat");
  it "should use the expected carrier after checking a dependent relation"
    (fun () ->
      let definitions =
        {|
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)

Rel : Set → Set₁
Rel A = A → A → Set

data Less : Rel Nat where

less-empty : ∀ {x y} → Less x y → Nat
less-empty ()

data Closure {A : Set} (R : Rel A) (x : A) : A → Set where
  same : Closure R x x

carry : ∀ {A : Set} {R : Rel A} (E : Rel A) →
  (∀ {x y} → R x y → Nat) →
  ∀ {x y} → Closure R x y → E x y → E x y
carry E code closure equality = equality

less-char : Rel Char
less-char c d = Less (primCharToNat c) (primCharToNat d)

at-char : ∀ {c d} → Closure less-char c d → c ≡ d → c ≡ d
|}
      in
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options ~bare:true
        (definitions
       ^ {|
at-char = carry _≡_ less-empty

reduces : at-char {c = 'a'} same refl ≡ refl
reduces = refl
|}
        );
      rejects ~options ~bare:true
        (definitions ^ "at-char = carry {A = Nat} _≡_ less-empty\n")
        "!=<");
  it
    "should ensure that the result of an application is compared before its \
     arguments" (fun () ->
      (* The type of the argument is known only once the result has said which
     boolean it is; the level of the result is a solved metavariable applied
     to the argument, which is no dependency. *)
      accepts
        ("open import Agda.Primitive using (Level)\n" ^ reflects
       ^ {|
r₁ : Reflects ⊥ false
r₁ = of λ ()
r₂ : Reflects ℕ true
r₂ = of 3
r₃ : Reflects ⊥ false
r₃ = of (λ x → x)
|}
        );
      rejects
        ("open import Agda.Primitive using (Level)\n" ^ reflects
       ^ "r : Reflects ℕ false\nr = of 3\n")
        "Nat !=< Nat → ⊥";
      (* A result that does not fit is reported for the application. *)
      rejects
        {|
const : {A B : Set} → A → B → A
const x _ = x
b : Bool → ℕ → Bool
b = const (λ x → x) 5
|}
        "!=<";
      (* A result that is still a metavariable is not compared first: the pair
     decides what its component is, hidden arguments and all. *)
      accepts
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
Both : Set₁
Both = Σ ({A : Set} → A → A) (λ _ → {A : Set} → A → A → A)
first : Both → {A : Set} → A → A
first p = fst p
second : Both → ℕ → ℕ → ℕ
second p = snd p
|};
      (* A function written out waits for the other arguments when they are to
     say what its argument is: [v] below takes a hidden argument first,
     which only the pair tells. *)
      accepts
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
map₂ : ∀ {A : Set} {B C : A → Set} → (∀ {x} → B x → C x) → Σ A B → Σ A C
map₂ f (x , y) = (x , f y)
P : ℕ → Set
P n = ∀ {z : ℕ} → z ≡ n → n ≡ z
Q : ℕ → Set
Q n = n ≡ n
t : Σ ℕ P → Σ ℕ Q
t p = map₂ (λ v → v refl) p
|};
      (* An argument that the result depends on is checked first, as before. *)
      accepts
        {|
data Vec (A : Set) : ℕ → Set where
  nil : Vec A zero
replicate : {A : Set} (n : ℕ) → A → Vec A zero → Vec A n → Vec A n
replicate n x e v = v
a : Vec ℕ zero
a = replicate zero 1 nil nil
|});
  it "should rebuild applications in source order after checking eager operands"
    (fun () ->
      accepts
        {|
select : {A B : Set} → (A → A) → A → (B → B) → B → (B → ℕ) → ℕ
select f a g b use = use (g b)

value : ℕ
value = select (λ x → x) false (λ n → suc n) 4 (λ n → n)

value-proof : value ≡ 5
value-proof = refl
|});
  it "should let a later outer argument determine absurdity" (fun () ->
      let example input output =
        {|
postulate
  At : ℕ → Set
  choose : {i j : ℕ} → (i ≡ j → ⊥) → At i → At j
  test : {i j : ℕ} → (ℕ → At i → At j) → At i → At j
  at0 : |}
        ^ input ^ "\nanswer : At " ^ output
        ^ "\nanswer = test (λ n → choose (λ ())) at0\n"
      in
      accepts (example "At 0" "1");
      rejects (example "At 0" "0") "not absurd";
      rejects (example "{i : ℕ} → At i" "1") "cannot decide whether");
  it "should check an absurd function after the result solves its domain"
    (fun () ->
      let mk =
        {|
record NonZero (n : ℕ) : Set where
  field nonZero : (n ≡ zero) → ⊥
data C (n : ℕ) : Set where
  c : C n
mk : ∀ {n} d → .{{NonZero d}} → (d ≡ n → ⊥) → C n
mk d _ = c
instance
  one : NonZero 1
  one = record { nonZero = λ () }
|}
      in
      (* [n] is known only from the expected [C 2]. *)
      accepts (mk ^ "ex : C 2\nex = mk 1 (λ ())\n");
      rejects (mk ^ "ex : C 1\nex = mk 1 (λ ())\n") "not absurd";
      (* A constructor's operand learns its domain from the result too. *)
      let fresh =
        {|
data _∈_ {A : Set} (a : A) : List A → Set where
  here : ∀ {as} → a ∈ (a ∷ as)
data Fresh {A : Set} : List A → Set where
  none : Fresh []
  cons : ∀ {x xs} → (x ∈ xs → ⊥) → Fresh xs → Fresh (x ∷ xs)
|}
      in
      accepts
        (fresh ^ "one : (x : ℕ) → Fresh (x ∷ [])\none x = cons (λ ()) none\n");
      rejects
        (fresh
       ^ "two : (x : ℕ) → Fresh (x ∷ x ∷ [])\n\
          two x = cons (λ ()) (cons (λ ()) none)\n")
        "not absurd";
      (* So does a pattern lambda: pinned Agda 2.8.0 accepts [ok] and
         reports the missing case [here] in [bad]. *)
      let apart =
        {|
data _∈′_ (a : ℕ) : List ℕ → Set where
  here : ∀ {as} → a ∈′ (a ∷ as)
  there : ∀ {b as} → a ∈′ as → a ∈′ (b ∷ as)
data Apart : List ℕ → Set where
  nil : Apart []
  _∷_ : ∀ {a as} → (a ∈′ as → ⊥) → Apart as → Apart (a ∷ as)
|}
      in
      accepts
        (apart
       ^ "ok : Apart (0 ∷ 1 ∷ [])\nok = (λ { (there ()) }) ∷ ((λ ()) ∷ nil)\n");
      rejects
        (apart
       ^ "bad : Apart (0 ∷ 0 ∷ [])\nbad = (λ { (there ()) }) ∷ ((λ ()) ∷ nil)\n"
        )
        "incomplete pattern matching")
