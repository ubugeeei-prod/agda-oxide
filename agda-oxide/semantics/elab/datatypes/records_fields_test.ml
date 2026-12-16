let accepts, rejects = Source_cases.(accepts, rejects)

let pair =
  {|
record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open Pair
|}

let register it =
  it "should register each instance field without affecting adjacent fields"
    (fun () ->
      let source projection =
        {|
{-# OPTIONS -Werror #-}
data B : Set where
  yes no : B

record R : Set where
  field
    ordinary : B
    instance
      fst snd : B
    other : B

get : {{x : B}} → B
get {{x}} = x

use : R → B
use r = get where open R r using (|}
        ^ projection ^ ")\n"
      in
      accepts ~bare:true (source "fst");
      accepts ~bare:true (source "snd");
      rejects ~bare:true (source "ordinary") "No instance of type B";
      rejects ~bare:true (source "other") "No instance of type B");
  it "should ensure that fields become projections" (fun () ->
      accepts
        (pair
       ^ {|
p : Pair ℕ Bool
p = 1 , true
a : fst p ≡ 1
a = refl
b : Pair.snd p ≡ true
b = refl
swap : ∀ {A B} → Pair A B → Pair B A
swap q = snd q , fst q
c : fst (swap p) ≡ true
c = refl
|}
        );
      (* Projections are not in scope until the record module is opened. *)
      rejects
        {|
record R : Set where
  field
    n : ℕ
x : R → ℕ
x r = n r
|}
        "not in scope: n");
  it "should distinguish guarded and unguarded recursive record eta" (fun () ->
      let record ?(directive = "") field =
        "record Box (A : Set) : Set where\n\
        \  field val : A\n\
         record R : Set where\n\
        \  inductive\n" ^ directive ^ "  constructor mk\n  field get : " ^ field
        ^ "\nopen R\ntest : (r : R) → r ≡ mk (get r)\ntest r = refl\n"
      in
      List.iter
        (fun field -> accepts (record field))
        [ "List R"; "ℕ → List R"; "List (Box R)"; "Box (List R)" ];
      List.iter
        (fun field -> rejects (record field) "!=<")
        [ "R"; "ℕ → R"; "Box R" ];
      rejects (record ~directive:"  no-eta-equality\n" "List R") "!=<";
      accepts (record ~directive:"  eta-equality\n" "R"));
  it "should follow recursive paths through a second record" (fun () ->
      let cycle field =
        {|
mutual
  record R : Set where
    inductive
    constructor mk
    field get : |}
        ^ field
        ^ {|
  record S : Set where
    inductive
    constructor other
    field back : R
open R
test : (r : R) → r ≡ mk (get r)
test r = refl
|}
      in
      rejects (cycle "S") "!=<";
      accepts (cycle "List S"));
  it "should ensure that records have eta" (fun () ->
      accepts
        (pair
       ^ {|
η : ∀ {A B} (p : Pair A B) → p ≡ (fst p , snd p)
η p = refl
record Unit : Set where
  constructor tt
one : (u : Unit) → u ≡ tt
one u = refl
|}
        );
      (* A datatype with one constructor has no eta. *)
      rejects
        {|
data Unit : Set where
  tt : Unit
one : (u v : Unit) → u ≡ v
one u v = refl
|}
        "!=<";
      rejects
        {|
record Box : Set where
  no-eta-equality
  constructor box
  field
    out : ℕ
open Box
η : (b : Box) → b ≡ box (out b)
η b = refl
|}
        "!=<");
  it "should ensure that later fields may depend on earlier ones" (fun () ->
      accepts
        {|
record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ
p : Σ ℕ (λ n → n ≡ 2)
p = 2 , refl
a : fst p ≡ 2
a = refl
q : Σ ℕ (λ n → n ≡ 2)
q = record { fst = 2 ; snd = refl }
|});
  it "should use field fixities in later field signatures" (fun () ->
      accepts
        {|
record Category : Set₁ where
  infix 4 _≈_
  infixr 9 _∘_
  field
    _≈_ : ℕ → ℕ → Set
    _∘_ : ℕ → ℕ → ℕ
  field
    assoc : (h g f : ℕ) → (h ∘ g) ∘ f ≈ h ∘ (g ∘ f)
|});
  it "should keep differently associated fields in their own records" (fun () ->
      let left =
        {|
record Left : Set where
  infixl 5 _∘_
  field
    _∘_ : ℕ → ℕ → ℕ
    law : (a b c : ℕ) → a ∘ b ∘ c ≡ (a ∘ b) ∘ c
|}
      in
      let right =
        {|
record Right : Set where
  infixr 8 _∘_
  field
    _∘_ : ℕ → ℕ → ℕ
    law : (a b c : ℕ) → a ∘ b ∘ c ≡ a ∘ (b ∘ c)
|}
      in
      accepts
        (left ^ right
       ^ {|
left : Left
left = record { _∘_ = _+_ ; law = λ a b c → refl }

right : Right
right = record { _∘_ = _+_ ; law = λ a b c → refl }
|}
        );
      rejects (left ^ "open Left\n" ^ right) "different precedence levels");
  it "should use default fixity for a binder that shadows a field" (fun () ->
      rejects
        {|
record Shadow : Set where
  infixr 9 _∘_
  field
    _∘_ : ℕ → ℕ → ℕ
    law : (_∘_ : ℕ → ℕ → ℕ) (a b c : ℕ) →
          a ∘ b ∘ c ≡ a ∘ (b ∘ c)
|}
        "could not parse this operator application");
  it "should ensure that record constructors are patterns" (fun () ->
      accepts
        (pair
       ^ {|
add : Pair ℕ ℕ → ℕ
add (m , n) = m + n
a : add (1 , 2) ≡ 3
a = refl
|}
        ));
  it "should ensure that fields must fit the record's universe" (fun () ->
      rejects "record R : Set where\n  field\n    T : Set\n"
        "a field does not fit in the universe of its record";
      accepts "record R : Set₁ where\n  field\n    T : Set\n    x : T\n";
      rejects "record R : ℕ → Set where\n  field\n    n : ℕ\n"
        "a record type cannot have indices");
  it
    "should ensure that declarations after the fields belong to the record's \
     module" (fun () ->
      (* They are functions of a value of the record, in which a field is that
     value's projection. *)
      accepts
        {|
open import Agda.Primitive using (Level; _⊔_; lsuc; lzero)
record RawSetoid (a ℓ : Level) : Set (lsuc (a ⊔ ℓ)) where
  infix 4 _≈_
  field
    Carrier : Set a
    _≈_ : Carrier → Carrier → Set ℓ
  infix 4 _≉_
  _≉_ : Carrier → Carrier → Set ℓ
  x ≉ y = x ≈ y → ⊥
  twice : (Carrier → Carrier) → Carrier → Carrier
  twice f x = f (f x)
nat : RawSetoid lzero lzero
nat = record { Carrier = ℕ ; _≈_ = _≡_ }
a : RawSetoid._≉_ nat 1 2
a ()
b : RawSetoid.twice nat suc 0 ≡ 2
b = refl
open RawSetoid
c : twice nat suc 3 ≡ 5
c = refl
d : ∀ {a ℓ} (S : RawSetoid a ℓ) → Carrier S → Carrier S → Set ℓ
d S = _≉_ S
|};
      (* The record's parameters are hidden arguments of them, as of the
     projections; private names stay inside; modules nest. *)
      accepts
        (pair
       ^ {|
record Triple (A : Set) : Set where
  field
    one two three : A
  first : A
  first = one
  private
    hidden : A
    hidden = two
  second : A
  second = hidden
  module Last where
    third : A
    third = three
  open Last public
t : Triple ℕ
t = record { one = 1 ; two = 2 ; three = 3 }
a : Triple.second t ≡ 2
a = refl
b : Triple.first {ℕ} t ≡ 1
b = refl
c : Triple.Last.third t ≡ 3
c = refl
d : Triple.third t ≡ 3
d = refl
|}
        );
      rejects
        {|
record R : Set where
  field
    n : ℕ
  private
    hidden : ℕ
    hidden = n
x : R → ℕ
x = R.hidden
|}
        "not in scope: R.hidden";
      (* A record inside a module with parameters takes them too. *)
      accepts
        {|
module M (k : ℕ) where
  record R : Set where
    field
      n : ℕ
    plus : ℕ
    plus = n + k
r : M.R 5
r = record { n = 1 }
a : M.R.plus r ≡ 6
a = refl
b : M.R.plus {5} r ≡ 6
b = refl
|});
  it "should ensure that declarations may stand between the fields" (fun () ->
      let defs =
        "module Defs (A : Set) where\n  Op : Set\n  Op = A → A → A\n"
      in
      (* A later field may use what stands before it, and so may the rest of
     the record's module, which also holds a definition given there. *)
      accepts
        (defs
       ^ {|
record Magma : Set₁ where
  field
    Carrier : Set
  open Defs Carrier
  Unary : Set
  Unary = Carrier → Carrier
  field
    _∙_ : Op
    inv : Unary
  twice : Unary
  twice x = x ∙ x
nat : Magma
nat = record { Carrier = ℕ ; _∙_ = _+_ ; inv = suc }
a : Magma.twice nat 2 ≡ 4
a = refl
b : Magma.Unary nat ≡ (ℕ → ℕ)
b = refl
c : Magma.inv nat 1 ≡ 2
c = refl
|}
        );
      (* A module may be named there, a definition may take arguments and may
     be private, *)
      accepts
        (defs
       ^ {|
record R : Set₁ where
  field
    A : Set
  module D = Defs A
  private
    id′ : A → A
    id′ y = y
  same = id′
  field
    op : D.Op
    x : A
  y : A
  y = same (op x x)
r : R
r = record { A = ℕ ; op = _+_ ; x = 2 }
t : R.y r ≡ 4
t = refl
|}
        );
      (* bind hidden variables, *)
      accepts
        {|
record R : Set₁ where
  field
    F : ℕ → Set
    f : ∀ {n} → F n
  private
    g : ∀ {n} → F n
    g {n} = f {n}
  field
    p : g {0} ≡ f
|};
      (* What a module opened there holds is not the record's, *)
      rejects
        (defs
       ^ {|
record Magma : Set₁ where
  field
    Carrier : Set
  open Defs Carrier
  field
    _∙_ : Op
x : Magma → Set
x m = Magma.Op m
|}
        )
        "not in scope: Magma.Op";
      (* and nothing but these may stand before the last field. *)
      let refused declaration =
        rejects
          ("record R : Set₁ where\n  field\n    A : Set\n" ^ declaration
         ^ "  field\n    x : A\n")
          "this declaration cannot stand before the last field of a record"
      in
      refused "  data D : Set where\n    d : D\n";
      refused "  f : ℕ → ℕ\n  f zero = zero\n  f (suc n) = n\n";
      refused "  postulate\n    p : A\n";
      refused "  B : Set\n  B = A\n    where\n    C = A\n";
      refused "  B : {n : ℕ} → Set\n  B {zero} = A\n  B {suc n} = A\n";
      refused "  B : ⦃ n : ℕ ⦄ → Set\n  B ⦃ zero ⦄ = A\n");
  it "should match a parenthesized postfix name between fields" (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source lhs =
        {|
open import Agda.Builtin.Nat
record R : Set₁ where
  field
    P : Nat → Set
  infix 40 _♭
  _♭ : {n : Nat} → P n → P n
  |}
        ^ lhs
        ^ {| = x
  field
    test : (n : Nat) → P n
    keep : {n : Nat} → P n → Set
    sample : (n : Nat) → keep {n} ((test n) ♭)
|}
      in
      Source_cases.accepts ~bare:true ~options (source "(_♭) {_} x");
      List.iter
        (fun lhs ->
          Source_cases.rejects ~bare:true ~options (source lhs)
            "this declaration cannot stand before the last field of a record")
        [ "(_♭) {zero} x"; "(_♯) {_} x" ]);
  it "should match a parenthesized infix head and its trailing binders"
    (fun () ->
      let source clause =
        {|
record R : Set where
  field
    seed : ℕ
  _◇_ : ℕ → ℕ → ℕ → ℕ
  |}
        ^ clause
        ^ {|
  field
    law : (zero ◇ zero) seed ≡ seed
sample : R
sample = record { seed = suc zero ; law = refl }
|}
      in
      accepts (source "(x ◇ y) z = z");
      accepts (source "(_◇_ x y) z = z");
      accepts (source "(_ ◇ _) z = z");
      rejects (source "(x ◇ y) z = x") "!=<";
      List.iter
        (fun lhs ->
          rejects
            (source (lhs ^ " = seed"))
            "this declaration cannot stand before the last field of a record")
        [
          "(x ◆ y) z";
          "(_◇_ zero y) z";
          "(zero ◇ y) z";
          "(x ◇ zero) z";
          "(x ◇ y) zero";
          "((suc x) ◇ y) z";
        ]);
  it "should check the binder selected by a hidden label between fields"
    (fun () ->
      let source clause =
        {|
record R : Set where
  field
    first : ℕ
  select : {x y : ℕ} → ℕ → ℕ
  |}
        ^ clause
        ^ {|
  field
    law : select {first} {zero} first ≡ zero

sample : R
sample = record { first = suc zero ; law = refl }
|}
      in
      accepts (source "select {y = z} n = z");
      accepts (source "select {y = _} n = zero");
      rejects
        (source "select {y = zero} n = zero")
        "this declaration cannot stand before the last field of a record";
      rejects
        (source "select {w = z} n = z")
        "unexpected hidden argument pattern";
      rejects (source "select {y = z} n = y") "not in scope: y";
      rejects (source "select {y = z} n = n") "!=<");
  it "should check an anonymous definition before the field that uses it"
    (fun () ->
      let source binding =
        {|record Class (A : Set) : Set where
  field op : A → A

module _ {A : Set} (c : Class A) where
  record Package : Set₁ where
    open Class {{...}}
    instance
|}
        ^ binding
        ^ {|    field
      a : A
      P : A → Set
      p : P (op a)
|}
      in
      let signature = "      _ : Class A\n" in
      let body = "      _ = c\n" in
      accepts ~bare:true (source (signature ^ body));
      accepts ~bare:true (source body);
      rejects ~bare:true
        (source (signature ^ "      _ = Set\n"))
        "Set₁ !=< Class A";
      rejects ~bare:true (source signature) "before the last field");
  it "should select a later instance binder between fields" (fun () ->
      accepts
        {|
record R : Set where
  field first : ℕ
  select : ⦃ x y : ℕ ⦄ → ℕ
  select ⦃ y = z ⦄ = z
  field law : select ⦃ first ⦄ ⦃ zero ⦄ ≡ zero

sample : R
sample = record { first = suc zero ; law = refl }
|});
  it "should bind named and anonymous instance arguments between fields"
    (fun () ->
      accepts
        {|
record R : Set where
  field
    n : ℕ
  private
    add : ⦃ ℕ ⦄ → ℕ
    add ⦃ m ⦄ = m + n
    fixed : ⦃ ℕ ⦄ → ℕ
    fixed ⦃ _ ⦄ = n
  field
    p : add ⦃ 1 ⦄ ≡ suc (fixed ⦃ 2 ⦄)
r : R
r = record { n = 3 ; p = refl }
|});
  it "should ensure that a field takes a name that is free" (fun () ->
      rejects "record R (A : Set) : Set where\n  field\n    A : ℕ\n"
        "duplicate definition of A";
      rejects "record R : Set where\n  field\n    a : ℕ\n    a : ℕ\n"
        "duplicate definition of a";
      rejects "record R : Set where\n  field\n    a : ℕ\n  a : ℕ\n  a = 0\n"
        "duplicate definition of a";
      rejects "record R : Set where\n  field\n    refl : ℕ\n"
        "duplicate definition of refl";
      (* Records may share a field name, also where one of them is open. *)
      accepts
        {|
record R : Set where
  field
    a : ℕ
open R
record S : Set where
  field
    a : ℕ
|});
  it "should ensure that a field's type is generalized like a signature"
    (fun () ->
      let variables =
        {|
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
variable
  ℓ ℓ′ : Level
  A B : Set ℓ
  x y : A
|}
      in
      accepts
        (variables
       ^ {|
record RawFunctor (F : Set ℓ → Set ℓ′) : Set (lsuc ℓ ⊔ ℓ′) where
  field
    _<$>_ : (A → B) → F A → F B
  ignore : A → F B → F A
  ignore v w = (λ _ → v) <$> w
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
map : {A B : Set} → (A → B) → Maybe A → Maybe B
map f nothing = nothing
map f (just v) = just (f v)
functor : RawFunctor Maybe
functor = record { _<$>_ = map }
t : RawFunctor._<$>_ functor suc (just 1) ≡ just 2
t = refl
record Sub (R : ℕ → ℕ → Set) : Set₁ where
  field
    IsS : R x y → Set
    pick : ∀ (r : R x y) → IsS r → ℕ
|}
        );
      (* The hidden arguments count towards the field's universe. *)
      rejects
        (variables ^ "record Bad : Set where\n  field\n    f : A → A\n")
        "a field does not fit in the universe of its record")
