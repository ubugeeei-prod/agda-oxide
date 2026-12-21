let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head application" @@ fun it ->
  it "should obtain omitted pair parameters from a hidden map's result"
    (fun () ->
      let source body =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Sigma using (Σ; _,_)

use : {@0 A : Set} {f : A → A} → A → A
use {f = f} = f

test : {@0 A : Set} {@0 P : A → Set} → Σ A P → Σ A P
test {A} = use {f = λ (x , y) → %s}
|}
          body
      in
      accepts ~bare:true (source "x , y");
      rejects ~bare:true (source "_,_ {A = A} x y") "VariableIsErased";
      rejects ~bare:true (source "x , _") "unsolved metavariable");
  it
    "should infer a dependent function before applying it to wrapped erased \
     arguments" (fun () ->
      let source body =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_)
record Erased (@0 A : Set) : Set where
  no-eta-equality
  pattern
  constructor [_]
  field
    @0 erased : A

module M (@0 A : Set) (@0 x : A) (P : (@0 y : A) → @0 x ≡ y → Set) where
  Left : Set
  Left = (@0 y : A) (@0 p : x ≡ y) → P y p
  Right : Set
  Right = (([ y ]) : Erased A) (([ p ]) : Erased (x ≡ y)) → P y p
  infer : {B C : Set} → (B → C) → (C → B) → Σ (B → C) (λ _ → C → B)
  infer = _,_
  id : {B : Set} → B → B
  id b = b
  test : Σ (Left → Right) (λ _ → Right → Left)
  test = id (infer (λ e ([ y ]) ([ p ]) → e y p)
                   (λ e (@0 y p) → %s))
|}
          body
      in
      accepts ~bare:true (source "e [ y ] [ p ]");
      accepts ~bare:true (source "e [ y ] [ _ ]");
      rejects ~bare:true (source "e [ y ] [ y ]") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should keep erased indices when a dependent operand waits for its motive"
    (fun () ->
      let source quantity index =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Sigma using (Σ; fst; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

Hyp : Set₁
Hyp = (A : Set) (%s x : A) (P : (@0 y : A) → @0 x ≡ y → Set)
      (r : P x refl) → Σ ((@0 y : A) (@0 eq : x ≡ y) → P y eq) (λ e → e x refl ≡ r)

Elim : Set₁
Elim = {A : Set} {@0 x y : A} (P : {@0 y : A} → @0 x ≡ y → Set) →
       P refl → (@0 eq : x ≡ y) → P eq

test : Hyp → Elim
test hyp {A} {x} = λ P r → hyp _ %s (λ _ → P) r .fst _
|}
          quantity index
      in
      accepts ~bare:true (source "@0" "_");
      accepts ~bare:true (source "@0" "x");
      rejects ~bare:true (source "" "_") "unsolved metavariable";
      rejects ~bare:true (source "" "x") "VariableIsErased");
  it "should infer a relation from its source before checking the clauses"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source branch =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (zero)
data Box (A : Set) : Set where
  box : Box A
via : {A B : Set} (P : A → B → Set)
    → ((x : A) (y : B) → P x y → B)
    → Box A → Box B
via _ _ _ = box
test : Box Bool → Box Bool
test src = via (λ { true _ → Bool ; false _ → Bool })
               (λ { true y p → %s ; false y p → p }) src
|}
          branch
      in
      accepts ~options ~bare:true (source "p");
      rejects ~options ~bare:true (source "zero") "Nat !=< Bool");
  it
    "should infer the universe of a transported path family before its \
     endpoints" (fun () ->
      let source point =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical --no-import-sorts #-}
module Demo where
open import Agda.Primitive using (Level) renaming (Set to Type)
open import Agda.Primitive.Cubical using (primTransp; i0)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
refl : ∀ {ℓ} {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} i = a

subst : ∀ {ℓ ℓ'} {A : Type ℓ} {x y : A} (B : A → Type ℓ') → x ≡ y → B x → B y
subst B p a = primTransp (λ i → B (p i)) i0 a
data Bouquet {ℓ : Level} (A : Type ℓ) : Type ℓ where
  base : Bouquet A
  loop : A → base ≡ base

code : ∀ {ℓ} {A : Type ℓ} → Bouquet A → Type ℓ
code {A = A} _ = A

looping : ∀ {ℓ} {A : Type ℓ} → A → base {A = A} ≡ base
looping _ = refl

module Test {ℓ} {A : Type ℓ} (a : A) where
  path : PathP (λ i → code (loop a i) → base ≡ loop a i) looping
                (subst (λ z → code z → %s ≡ z) (loop a) looping) → Type ℓ
  path _ = A
|}
          point
      in
      accepts ~bare:true (source "base");
      rejects ~bare:true (source "base {A = A → A}") "!=<");
  it "should infer the arguments of addition through a dependent pair path"
    (fun () ->
      let source ?(lossy = true) args =
        let options =
          if lossy then "{-# OPTIONS --safe --cubical --lossy-unification #-}\n"
          else "{-# OPTIONS --safe --cubical #-}\n"
        in
        options
        ^ Printf.sprintf
            {|
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

assoc : ∀ m n o → m + (n + o) ≡ (m + n) + o
assoc zero n o i = n + o
assoc (suc m) n o i = suc (assoc m n o i)

pair : ∀ {A : Set} {B : A → Set} {x y : Σ A B}
     → Σ (fst x ≡ fst y) (λ p → PathP (λ i → B (p i)) (snd x) (snd y))
     → x ≡ y
pair (p , q) i = p i , q i

test : ∀ a b c → _≡_ {A = Σ Nat (λ _ → Nat)} ((a + (b + c)) , 0) (((a + b) + c) , 0)
test a b c = pair (assoc %s , (λ i → zero))
|}
            args
      in
      accepts ~bare:true (source "_ _ _");
      accepts ~bare:true (source ~lossy:false "a b c");
      rejects ~bare:true (source "b a c") "!=<";
      rejects ~bare:true (source ~lossy:false "_ _ _") "unsolved metavariable");
  it
    "should infer endpoints through application before checking an inverse \
     field" (fun () ->
      let source inv =
        Printf.sprintf
          {|
{-# OPTIONS --cubical --lossy-unification #-}
module test where
open import Agda.Builtin.Cubical.Path using (_≡_)

record Cat : Set₁ where
  field Obj : Set
        Hom : Obj → Obj → Set
        _⋆_ : ∀ {x y z} → Hom x y → Hom y z → Hom x z

record Iso (A B : Set) : Set where
  field fun : A → B
        inv : B → A
        sec : (x : B) → fun (inv x) ≡ x

record Space : Set₁ where
  constructor space
  field carrier : Set

postulate
  lift : {X Y : Space} → Space.carrier X ≡ Space.carrier Y → X ≡ Y
  path : {A B : Set} → Iso A B → A ≡ B
  goal : {A : Set} (x y : A) → x ≡ y

apply : {A : Set₁} {B : A → Set₁} → ((x : A) → B x) → (x : A) → B x
apply f x = f x

module _ (c : Cat) where
  module C = Cat c
  test : {x y z : C.Obj} → C.Hom y z → C.Hom z y → space (C.Hom x y) ≡ space (C.Hom x z)
  test f g = apply lift (path λ {
    .Iso.fun → C._⋆ f ;
    .Iso.inv → C._⋆ %s ;
    .Iso.sec _ → goal _ _ })
|}
          inv
      in
      accepts ~bare:true (source "g");
      rejects ~bare:true (source "f") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should let a relation fix both indices before inserting hidden arguments"
    (fun () ->
      let source ?(base = "{x y : Nat} → x ≡ y") body =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_)
H : Nat → Set → Set
H zero A = A
H (suc zero) A = A
H (suc (suc n)) A = {x y : A} → H (suc n) (x ≡ y)
postulate
  Le : Nat → Nat → Set
  lift : {m n : Nat} {A : Set} → Le m n → H m A → H n A
  lem : (n : Nat) → Le 2 (suc (suc n))
  base : %s
law : (n : Nat) → H (suc (suc n)) Nat
law n = %s
|}
          base body
      in
      let body = "lift (lem n) base" in
      accepts ~bare:true (source body);
      accepts ~bare:true (source ~base:"H 2 Nat" body);
      let applied = "lift (lem n) (base n)" in
      accepts ~bare:true (source ~base:"Nat → H 2 Nat" applied);
      rejects ~bare:true (source ~base:"Nat → H 1 Nat" applied) "!=<";
      rejects ~bare:true (source ~base:"(x y : Nat) → x ≡ y" body) "!=<";
      rejects ~bare:true (source ~base:"{x y : Nat} → x ≡ x" body) "!=<";
      rejects ~bare:true (source "lift (lem (suc n)) base") "!=<";
      rejects ~bare:true (source "lift _ base") "unsolved metavariable");
  it "should check a dependent result against its written index" (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tag (n : Nat) : Set where
  tag : Tag n

move : (n : Nat) → Tag n → Tag (suc n)
move n x = tag

result : Tag %s
result = move zero tag
|}
          result
      in
      accepts ~bare:true (source "(suc zero)");
      rejects ~bare:true (source "zero") "!=<")
