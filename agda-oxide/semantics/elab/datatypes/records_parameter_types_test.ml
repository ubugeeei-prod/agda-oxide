let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should erase only the record parameters of its constructor" (fun () ->
      let options = "{-# OPTIONS --safe --without-K --erasure #-}\n" in
      let source body =
        {|
module Demo where
module M (A : Set) where
  record R (B : Set) : Set where
    constructor box
    field fieldA : A
          fieldB : B
|}
        ^ body
      in
      accepts ~bare:true ~options
        (source
           {|
test : {A : Set} {@0 B : Set} → A → B → M.R A B
test {A} {B} = M.box {A} {B}
|});
      rejects ~bare:true ~options
        (source
           {|
test : {@0 A : Set} {B : Set} → A → B → M.R A B
test {A} {B} = M.box {A} {B}
|})
        "Variable A is declared erased";
      rejects ~bare:true ~options
        (source
           {|
test : {A B : Set} → A → (@0 y : B) → M.R A B
test x y = M.box x y
|})
        "Variable y is declared erased");
  it "should infer a constructor parameter under erased composition" (fun () ->
      let options = "{-# OPTIONS --safe --without-K --erasure #-}\n" in
      let source body =
        {|
record Erased (@0 A : Set) : Set where
  no-eta-equality
  pattern
  constructor [_]
  field @0 erased : A
data Empty : Set where
Not : Set → Set
Not A = A → Empty
record DN (A : Set) : Set where
  constructor wrap
  field run : Not (Not A)
_∘_ : {@0 A : Set} {@0 B : A → Set} {@0 C : {x : A} → B x → Set} →
  (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) → (x : A) → C (g x)
f ∘ g = λ x → f (g x)
from : {@0 A : Set} → Erased A → Not (Not A)
from [ x ] f = absurd [ f x ]
  where
  absurd : Erased Empty → Empty
  absurd [ () ]
|}
        ^ body
      in
      accepts ~bare:true ~options
        (source {|
test : {@0 A : Set} → Erased A → DN A
test = wrap ∘ from
|});
      rejects ~bare:true ~options
        (source
           {|
build : {A : Set} → Not (Not A) → DN A
build x = wrap x
test : {@0 A : Set} → Erased A → DN A
test = build ∘ from
|})
        "unsolved metavariable");
  it "should retain instance goals until fields determine a record parameter"
    (fun () ->
      let source endpoint =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
record M (A B : Set) : Set where
  field act : A → B → A
open M {{...}}
instance
  n : M Nat Nat
  n = record { act = λ a _ → a }
variable
  a x : Nat
postulate E : ∀ {i : Nat} → i ≡ zero → Set
record R t (p : ∀ j → act a j ≡ zero) : Set where
  field f : E (p x) → t ≡ x
probe : R {zero} zero (λ _ → refl) → E {zero} refl → zero ≡ |}
        ^ endpoint ^ "\nprobe r = R.f r {zero}\n"
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "1") "!=<");
  it "should infer record levels across mixed parameter annotations" (fun () ->
      let source carrier =
        {|
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
private
  variable
    a : Level
    A : Set a
    i : |}
        ^ carrier
        ^ {|
record R (I : Set i) s : Set (i ⊔ lsuc s) where
  field
    F : I → Set s
use : Set → Set₁
use X = R {lzero} X lzero
|}
      in
      accepts (source "A");
      rejects (source "Set") "Set !=< Level");
  it "should distinguish module arguments from erased projection arguments"
    (fun () ->
      let body =
        {|
module M (X : Set) where
  record R (A : Set) : Set where
    field f : A → X
module N = M ℕ
open module R′ (@0 A : Set) (r : N.R A) = N.R {A = A} r
|}
      in
      rejects ~options:"{-# OPTIONS --erasure #-}\n" body
        "[VariableIsErased] Variable A is declared erased";
      accepts ~options:"{-# OPTIONS --erase-record-parameters #-}\n" body);
  it "should erase projection parameters under ordinary erasure" (fun () ->
      accepts ~options:"{-# OPTIONS --erasure #-}\n"
        {|
record R (x : ℕ) : Set where
  field y : ℕ
  index : ℕ
  index = x

extract : {@0 x : ℕ} → R x → ℕ
extract = R.y
|});
  it "should keep the record receiver available when erasing parameters"
    (fun () ->
      accepts ~options:"{-# OPTIONS --erase-record-parameters #-}\n"
        {|
record R (x : ℕ) : Set where
  field y : ℕ
  alias : ℕ
  alias = y
  @0 index : ℕ
  index = x

use : (@0 x : ℕ) → R x → ℕ
use x r = R.alias {x} r
|});
  it "should reject runtime use of direct and enclosing record parameters"
    (fun () ->
      let options = "{-# OPTIONS --erase-record-parameters #-}\n" in
      rejects ~options
        {|
record R (x : ℕ) : Set where
  index : ℕ
  index = x
|}
        "[VariableIsErased] Variable x is declared erased";
      rejects ~options
        {|
module M (outer : ℕ) where
  record R (x : ℕ) : Set where
    answer : ℕ
    answer = outer
|}
        "[VariableIsErased] Variable outer is declared erased");
  it "should infer an untyped carrier's universe from a later field" (fun () ->
      let prefix =
        {|
open import Agda.Primitive using (lzero; lsuc; _⊔_)

data AtLevel {ℓ} (A : Set ℓ) : Set ℓ where
  witness : A → AtLevel A
|}
      in
      let header sort =
        prefix ^ "\nrecord Relation a b Carrier : Set " ^ sort
        ^ " where\n  field\n    relates : Carrier → Carrier → Set b\n"
      in
      let level = "    checkLevel : AtLevel {a} Carrier\n" in
      accepts
        (header "(lsuc (a ⊔ b))" ^ level
       ^ {|
example : Relation lzero lzero ℕ
example = record { relates = λ x y → x ≡ y ; checkLevel = witness 0 }
|}
        );
      rejects (header "(lsuc (a ⊔ b))") "unsolved metavariable";
      rejects
        (header "(lsuc (lsuc (a ⊔ b)))"
        ^ level ^ "    conflict : AtLevel {lsuc a} Carrier\n")
        "!=<";
      rejects
        (header "(lsuc (a ⊔ b))" ^ "    missing : _\n" ^ level)
        "unsolved metavariable");
  it "should infer the level of a record method from its later use" (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let prefix =
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)

Pred : {α : Level} → Set α → (β : Level) → Set (α ⊔ lsuc β)
Pred A β = A → Set β
|}
      in
      let predicate = {|
  P : Set _
  P = Pred A _
|} in
      let row = {|
  row : (x : A) → P
  row x y = rel x y
|} in
      let record =
        prefix
        ^ {|
record Relation {α β : Level} (A : Set α) : Set (α ⊔ lsuc β) where
  field rel : A → A → Set β
|}
        ^ predicate
      in
      accepts ~bare:true ~options (record ^ row);
      rejects ~bare:true ~options record "unsolved metavariable";
      rejects ~bare:true ~options
        (record ^ row ^ {|
  conflict : (x : A) → P
  conflict x y = A
|})
        "Set α !=< Set β";
      rejects ~bare:true ~options
        (prefix
       ^ {|
module Ordinary {α β : Level} (A : Set α) (rel : A → A → Set β) where
|}
       ^ predicate ^ row)
        "unsolved metavariable");
  it "should ensure that a variable of the record's sort is a parameter"
    (fun () ->
      (* A record has no indices, so a generalizable variable that only its
         sort mentions becomes a hidden parameter, with or without others. *)
      accepts
        {|
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
variable
  ℓ ℓ′ : Level

record Box : Set (lsuc ℓ) where
  field
    A : Set ℓ

b : Box {lzero}
b = record { A = ℕ }

record Tagged (A : Set ℓ) : Set (ℓ ⊔ lsuc ℓ′) where
  field
    Tag : Set ℓ′
    value : A

t : Tagged {ℓ′ = lzero} ℕ
t = record { Tag = ℕ ; value = 0 }

e : Box.A b ≡ ℕ
e = refl
|});
  it "should ensure that a parameter's variables are its own" (fun () ->
      (* [g] has a type of its own, [Y → X] here, as in a signature. *)
      accepts
        {|
Inverse : {X Y : Set} → (X → Y) → (Y → X) → Set
Inverse {X} f g = (x : X) → g (f x) ≡ x

variable
  X Y : Set
  f g : X → Y

record Inv {f : X → Y} (r : Inverse f g) : Set where
  field
    back : Y → X

id : {A : Set} → A → A
id a = a

i : Inv {X = Bool} {Y = Bool} {g = id} {f = id} (λ x → refl)
i = record { back = λ x → x }
|});
  it "should type a parameter written without a type from the fields" (fun () ->
      accepts
        {|
record Holder (A : Set) a : Set where
  field
    get : A
    same : get ≡ a
h : Holder ℕ 3
h = record { get = 3 ; same = refl }
|};
      rejects "record Loose a : Set₁ where\n  field\n    x : Set\n" "unsolved");
  it "should let a later field determine an implicit universe" (fun () ->
      let source =
        {|module Probe where
open import Agda.Primitive
P : {v u : Level} → Set u → Set (u ⊔ lsuc v)
P {v} A = A → Set v
postulate use : ∀ {u} {A : Set u} → P {u} A → Set
record R {u : Level} (A : Set u) : Set (lsuc u) where
  field
    point : P A
|}
      in
      let property = "    property : use {A = A} point\n" in
      accepts ~bare:true (source ^ property);
      accepts ~bare:true (source ^ "  field\n" ^ property);
      rejects ~bare:true source "unsolved metavariable");
  it "should infer the family of a dependent pair from a later field" (fun () ->
      let source =
        {|{-# OPTIONS --safe --cubical #-}
module Probe where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Unit
use : {I : Set} (G : I → Set) {i : I} {a : G i} →
      _≡_ {A = Σ I G} (i , a) (i , a) → Set
use _ _ = ⊤

record R (I : Set) (G : I → Set) (f : I → I) (x : I) (a : G (f x)) : Set where
  field
    p : (f x , a) ≡ (f x , a)
|}
      in
      let use = "    q : use G {i = f x} {a = a} p\n" in
      accepts ~bare:true (source ^ use);
      accepts ~bare:true (source ^ "  field\n" ^ use);
      rejects ~bare:true source "unsolved metavariable";
      rejects ~bare:true
        (source ^ "    q : use (λ _ → ⊤) {i = f x} {a = tt} p\n")
        "!=< ⊤");
  it "should infer an open parameter sort from a field bounded by Set"
    (fun () ->
      let box sort =
        Printf.sprintf "record Box A : %s where\n  field value : A\n" sort
      in
      accepts
        (box "Set"
       ^ {|
record Relation A (_≈_ : A → A → Set) : Set where
  field reflexive : ∀ {x : A} → x ≈ x

boxed : Box ℕ
boxed = record { value = 2 }

value : Box.value boxed ≡ 2
value = refl
|}
        );
      rejects (box "Set₁") "unsolved metavariable";
      rejects ~options:"{-# OPTIONS --prop #-}\n" (box "Set")
        "unsolved metavariable");
  it "should ensure that the constructor is not in scope inside its record"
    (fun () ->
      rejects
        {|
record Pair′ (A B : Set) : Set where
  constructor _,′_
  field
    fst′ : A
    snd′ : B
  swap : Pair′ B A
  swap = snd′ ,′ fst′
|}
        "is not a function type, but it is applied";
      accepts
        {|
record Pair′ (A B : Set) : Set where
  constructor _,′_
  field
    fst′ : A
    snd′ : B
  swap : Pair′ B A
  swap = record { fst′ = snd′ ; snd′ = fst′ }
a : Pair′.swap (1 ,′ true) ≡ (true ,′ 1)
a = refl
|});
  it "should ensure that a coinductive record has no eta" (fun () ->
      let loop =
        "record Loop : Set where\n\
        \  coinductive\n\
        \  eta-equality\n\
        \  constructor delay\n\
        \  field\n\
        \    force : Loop\n\
         open Loop\n"
      in
      (* Agda ignores the directive, with a warning. *)
      rejects
        (loop ^ "eta : (l : Loop) → l ≡ delay (force l)\neta l = refl\n")
        "!=";
      accepts
        (loop
       ^ "{-# ETA Loop #-}\n\
          eta : (l : Loop) → l ≡ delay (force l)\n\
          eta l = refl\n");
      rejects ~options:"{-# OPTIONS --safe #-}\n"
        (loop ^ "{-# ETA Loop #-}\n")
        "Cannot use ETA pragma with safe flag.");
  it "should name a record's constructor as R.constructor" (fun () ->
      (* Pinned Agda 2.8.0 accepts the expressions and the bare pattern, and
         cannot parse the applied pattern. *)
      let records =
        "record Named : Set where\n\
        \  constructor mk\n\
        \  field\n\
        \    x : ℕ\n\
         record Anon : Set where\n\
        \  field\n\
        \    y : ℕ\n"
      in
      accepts
        (records
       ^ "n : Named\n\
          n = Named.constructor 1\n\
          a : Anon\n\
          a = Anon.constructor 2\n\
          same : Anon.constructor 2 ≡ record { y = 2 }\n\
          same = refl\n");
      rejects
        (records ^ "get : Anon → ℕ\nget (Anon.constructor k) = k\n")
        "could not parse the left-hand side";
      rejects
        (records ^ "get : Anon → ℕ\nget Anon.constructor = 0\n")
        "too few arguments in a constructor pattern");
  it "should ensure that unsupported record features are named" (fun () ->
      rejects "record R where\n  field\n    n : ℕ\n"
        "the record R has no signature";
      rejects "record R : Set\nx : ℕ\nx = 0\n" "missing definition of R")
