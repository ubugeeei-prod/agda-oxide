let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should recover a bundle from named predicates in a local pair type"
    (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source family =
        Printf.sprintf
          {|open import Agda.Builtin.Sigma using (Σ; snd)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
record Bundle : Set₁ where
  field
    Carrier : Set
    label : Nat
Pair : Set → Set → Set
Pair A B = Σ A (λ _ → B)
Property : (b : Bundle) → Bundle.Carrier b → Set
Property b n = (x : Bundle.Carrier b) → x ≡ n
Family : (b : Bundle) → Bundle.Carrier b → Set
Family b n = %s
postulate
  given : (b : Bundle) → Σ (Bundle.Carrier b) (λ n → Family b n)
recover : (b : Bundle) → (n : Bundle.Carrier b) → Family b n → Bundle
recover b _ _ = b
example : Bundle → Bundle
example b = recover _ n witness
  where
  n = Σ.fst (given b)
  witness = snd (given b)
check : (b : Bundle) → example b ≡ b
check b = refl
|}
          family
      in
      accepts ~options (source "Pair (Property b n) (Property b n)");
      rejects ~options
        (source "Pair (Bundle.Carrier b) (n ≡ n)")
        "unsolved metavariable";
      rejects ~options (source "Property b n") "unsolved metavariable");
  it
    "should require evidence for the hidden telescope of a dependent pair field"
    (fun () ->
      let source decl body =
        {|open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Equality using (_≡_)
postulate
  A : Set
  P : A → Set
F : A → Set
F a = {x y : P a} → x ≡ y → x ≡ y
Pair = Σ A P
R = Σ A F
postulate
  input : Σ Pair (λ p → F (fst p))
  use : |}
        ^ decl ^ {|
test : A
test = use (λ { ((a , b) , c) → a , |} ^ body
      in
      let apply = source "{X : Set} → (X → R) → X → A" in
      accepts ~bare:true (apply "c }) input");
      rejects ~bare:true (apply "b }) input") "!=<";
      rejects ~bare:true
        (source "{B : Pair → Set} → (Σ Pair B → R) → A" "c })")
        "unsolved metavariable");
  it "should recover nested pattern domains under an implicit function type"
    (fun () ->
      let source proof =
        {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Sigma using (Σ; _,_)
infixr 0 _$_
_$_ : {A : Set} {@0 B : A → Set} → ((x : A) → B x) → (x : A) → B x
f $ x = f x
record Erased (@0 A : Set) : Set where
  no-eta-equality
  pattern
  constructor [_]
  field
    @0 erased : A
record R : Set₁ where
  no-eta-equality
  field
    _≡_ : {A : Set} → A → A → Set
record C : Set₁ where
  no-eta-equality
  field
    r : R
module M (c : Set → C) (U : Set) where
 open R (C.r (c U)) using (_≡_)
 postulate
  cong : {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
  ext : {A : Set} {B : A → Set} {f g : (x : A) → B x} → ((x : A) → f x ≡ g x) → f ≡ g

  impl : {A : Set} {B : A → Set} {f g : {x : A} → B x} → ((x : A) → f {x} ≡ g {x}) → (λ {x} → f {x}) ≡ g
 A = Erased U
 postulate
  f : A → A
  g h : {x y : A} → f x ≡ f y → x ≡ y
  p : {x y : A} (e : f x ≡ f y) → g e ≡ h e
  q : {x y : A} (e : f x ≡ f y) → h e ≡ g e
 test : _≡_ {A = Σ (A → A) (λ j → {x y : A} → j x ≡ j y → x ≡ y)}
         (f , λ {_ _} → g) (f , λ {_ _} → h)
 test = cong (_ ,_) $ impl λ { [ _ ] →
                      impl λ { [ _ ] →
                      ext λ e → |}
        ^ proof ^ " }}\n"
      in
      accepts ~bare:true (source "p e");
      rejects ~bare:true (source "q e") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should constrain a pair section through a nested relation field"
    (fun () ->
      let source proof =
        {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Sigma using (Σ; _,_)
infixr 0 _$_
_$_ : {A : Set} {@0 B : A → Set} → ((x : A) → B x) → (x : A) → B x
f $ x = f x
record R : Set₁ where
  no-eta-equality
  field
    _≡_ : {A : Set} → A → A → Set
record C : Set₁ where
  no-eta-equality
  field
    r : R
module M (c : Set → C) (U : Set) where
 open R (C.r (c U)) using (_≡_)
 postulate
  cong : {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
  ext : {A : Set} {B : A → Set} {f g : (x : A) → B x} → ((x : A) → f x ≡ g x) → f ≡ g

  A : Set
  f : A → A
  g h : (x : A) → f x ≡ x
  p : (x : A) → g x ≡ h x

  q : (x : A) → h x ≡ g x
 test : _≡_ {A = Σ (A → A) (λ j → (x : A) → Σ A (λ y → j y ≡ x))}
         ((λ a → f a) , (λ x → x , g x)) ((λ a → f a) , (λ x → x , h x))
 test = cong (_ ,_) $ ext λ x → cong (x ,_) |}
        ^ proof ^ "\n"
      in
      accepts ~bare:true (source "(p x)");
      rejects ~bare:true (source "(q x)") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should wait for the result to determine a non-eta pattern domain"
    (fun () ->
      let source directive result =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
record Erased (@0 A : Set) : Set where
  no-eta-equality
  %s
  constructor [_]
  field
    @0 erased : A
postulate
  apply : {A B : Set} → (A → B) → A → B
  wrap : {A : Set} → A → A
ok : {A : Set} → Erased A → Erased A
ok = wrap (apply (λ ([ x ]) → %s))
|}
          directive result
      in
      accepts ~bare:true (source "pattern" "[ x ]");
      rejects ~bare:true (source "" "[ x ]")
        "a pattern binder needs the constructor";
      rejects ~bare:true (source "pattern" "_") "unsolved metavariable");
  it "should infer a section returning a partial application" (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source args =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
choose : {b : Bool} → (b ≡ false → Bool) → (b ≡ true → Bool) → Bool
choose {false} f g = f refl
choose {true} f g = g refl
left : {b : Bool} {f : b ≡ false → Bool} {g : b ≡ true → Bool}
       (p : b ≡ false) → choose {b} f g ≡ f p
left refl = refl
rev : {x y : Bool} → x ≡ y → y ≡ x
rev refl = refl
chain : (x : Bool) {y z : Bool} → x ≡ y → y ≡ z → x ≡ z
chain x refl q = q
act : Bool → Bool → Bool
act x false = x
act x true = true
step : Bool → Bool
step false = false
step true = true
move : {v : Bool} → v ≡ false → step v ≡ false
move refl = refl
module Test (a b : Bool) where
 section : Bool → Bool
 section = act a
 raw : Bool → ((Bool → Bool) → Bool) → Bool
 raw v f = choose {v} (λ _ → f section) (λ _ → true)
 test : (v : Bool) (f : (Bool → Bool) → Bool) (p : v ≡ false) → f section ≡ raw (step v) f
 test v f p = chain (f section) (rev (left %s(move p))) refl
|}
          args
      in
      accepts ~bare:true ~options (source "");
      rejects ~bare:true ~options (source "{f = λ _ → false} ") "!=<");
  it "should infer both relation arguments through a local pair operation"
    (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source ?(relation = "Rel") operation =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair : Set where
  constructor pair
  field
    fst snd : Nat
choose : Pair → Pair → Pair
choose (pair x y) (pair u v) = pair x v
Rel : Pair → Pair → Set
Rel x y = Pair.fst x ≡ Pair.fst y
Other : Pair → Pair → Set
Other x y = Pair.fst x ≡ Pair.fst y
postulate
  bound : (x y : Pair) → Rel (choose x y) y
  use : (x y : Pair) → %s x y → Nat
test : Pair → Nat → Nat
test q n =
  let small m = %s
  in use (small n) q (bound _ _)
|}
          relation operation
      in
      let joined = source "choose (pair m (suc m)) q" in
      accepts ~bare:true ~options joined;
      accepts ~bare:true ~options
        (source ~relation:"Other" "choose (pair m (suc m)) q");
      rejects ~bare:true ~options
        (source ~relation:"Other" "pair m (suc m)")
        "unsolved metavariable";
      rejects ~bare:true joined "unsolved metavariable";
      rejects ~bare:true ~options (source "pair m (suc m)")
        "unsolved metavariable");
  it "should check either section of an opened binary method under congruence"
    (fun () ->
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let source left right =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
record Ops (A : Set) : Set where
  field
    _∨_ : A → A → A
    _∧_ : A → A → A
cong : ∀ {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a)
     → (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
test : (L : Σ Set Ops) (x y z w : fst L) → z ≡ w →
  Ops._∨_ (snd L) (Ops._∧_ (snd L) x y) z ≡ Ops._∨_ (snd L) (Ops._∧_ (snd L) x y) w
test L x y z w p = answer where
  open Ops (snd L)
  answer : ((x ∧ y) ∨ z) ≡ ((x ∧ y) ∨ w)
  answer = cong ((%s) ∨_) p
  also : (z ∨ (x ∧ y)) ≡ (w ∨ (x ∧ y))
  also = cong (_∨ (%s)) p
|}
          left right
      in
      accepts ~bare:true ~options (source "x ∧ y" "x ∧ y");
      rejects ~bare:true ~options (source "y ∧ x" "x ∧ y") "!=<";
      rejects ~bare:true ~options (source "x ∧ y" "y ∧ x") "!=<");
  it "should check a delayed motive before applying its result to an interval"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source endpoint point =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
data One : Set where
  one : One
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
elim : {A : Set} (P : A → Set) → (x : A) → P x → P x
elim P x p = p
law : zero ≡ |}
        ^ endpoint ^ "\nlaw i = elim (λ { one → zero ≡ zero }) one refl "
        ^ point ^ "\n"
      in
      accepts ~bare:true ~options (source "zero" "i");
      rejects ~bare:true ~options (source "zero" "zero") "Nat !=< I";
      rejects ~bare:true ~options (source "suc zero" "i") "0 != 1");
  it "should infer a shared type argument without expanding its solution"
    (fun () ->
      let source =
        Source.of_string
          {|{-# OPTIONS --cubical #-}
module family where

open import Agda.Builtin.Cubical.Equiv
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

data Pair (A B : Set) : Set where
  both : A → B → Pair A B

tower : Nat → Set → Set
tower zero A = A
tower (suc n) A = tower n (Pair A A)

data Wrap (A : Set) : Set where
  wrap : Wrap A

postulate
  input : (A : Set) → Wrap A
  examine : {A : Set} → Wrap A → Bool

run : Bool
run = examine (input (tower 18 Bool))
|}
      in
      let before = Gc.allocated_bytes () in
      ignore (Result.get_ok (Check.run ~max_steps:100_000 source));
      Test.require
        (Gc.allocated_bytes () -. before < 24_000_000.)
        "expanded the implicit type argument during readback or evaluation");
  it
    "should check an equivalence over a shared carrier without expanding its \
     tree" (fun () ->
      let source =
        Source.of_string
          {|{-# OPTIONS --cubical --safe #-}
module shared_carrier where

open import Agda.Builtin.Cubical.Equiv
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

data Pair (A B : Set) : Set where
  both : A → B → Pair A B

tower : Nat → Set → Set
tower zero A = A
tower (suc n) A = tower n (Pair A A)

data Tag (A : Set) : Set where
  tag : Tag A

run : ((A : Set) → Tag A ≃ Tag Bool) → Tag Bool
run f = equivFun (f (tower 24 Bool)) tag
|}
      in
      let check max_steps = Check.run ~max_steps source in
      ignore (Result.get_ok (check 100_000));
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error (check 100)).kind);
  it "should use both declared carriers of a checked equivalence" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let family =
        {|
open import Agda.Builtin.Cubical.Equiv
left : ℕ → Set
left m = m ≡ m
right : ℕ → Set
right n = suc n ≡ suc n
module _ (f : (m n : ℕ) → left m ≃ right n) where
  use : (m n : ℕ) → left m → right n
  use m n a = equivFun (f m n) a
|}
      in
      accepts ~options family;
      let global =
        {|
open import Agda.Builtin.Cubical.Equiv
pass : {n : ℕ} → (A : Set) → A ≃ (n ≡ n) → A ≃ (n ≡ n)
pass A e = e
run : (i : ℕ) (e : Bool ≃ (i ≡ i)) → i ≡ i
run i e = equivFun (pass Bool e) |}
      in
      accepts ~options (global ^ "true\n");
      rejects ~options (global ^ "zero\n") "!=<";
      rejects ~options (global ^ "_\n") "unsolved metavariable");
  it "should keep local equivalence captures in their original scope" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let local input =
        {|
open import Agda.Builtin.Cubical.Equiv
use : (P : ℕ → Set) (n : ℕ) → ((k : ℕ) → P k ≃ P n)
    → (m : ℕ) → P m → P n
use P n f m x = equivFun (f |}
        ^ input ^ ") x\n"
      in
      accepts ~options (local "m");
      rejects ~options (local "n") "!=<";
      accepts ~options
        {|
open import Agda.Builtin.Cubical.Equiv
use : (e : ℕ ≃ ℕ) (x : ℕ) → ℕ
use e x = equivFun {A = ℕ} {B = ℕ} e x
|});
  it
    "should recover the middle object from the second projection of a checked \
     pair" (fun () ->
      let declarations =
        {|{-# OPTIONS --cubical #-}
module composition where
open import Agda.Builtin.Cubical.Equiv
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

data Pair (A B : Set) : Set where
  both : A → B → Pair A B

tower : Nat → Set → Set
tower zero A = A
tower (suc n) A = tower n (Pair A A)

data R (X Y : Set) : Set where
  rel : R X Y

D : Set → Set → Set
D X Y = Σ Bool (λ b → R Y X)

compose : {X Y Z : Set} → R X Y → R Y Z → R X Z
compose rel rel = rel

postulate
  convert : (X Z : Set) → R X Z ≃ Bool
  backward : ∀ {a} {A : Set a} {b} {B : Set b} → A ≃ B → B → A
|}
      in
      let source =
        Source.of_string
          (declarations
         ^ {|
run : ((C : Set) → D C Bool ≃ D C Nat) → Bool
run ex = equivFun (convert Nat Bool)
           (compose (equivFun (ex (tower 18 Bool)) (true , rel) .snd) rel)
|}
          )
      in
      let before = Gc.allocated_bytes () in
      ignore (Result.get_ok (Check.run ~max_steps:100_000 source));
      Test.require
        (Gc.allocated_bytes () -. before < 40_000_000.)
        "rebuilt the expanded middle object";
      let call ?(compose = "compose") ?(apply = "equivFun") x y z proof =
        declarations
        ^ {|
run : ((C : Set) → D C Bool ≃ D C Nat) → R Bool Bool → Bool
run ex p = equivFun (convert |}
        ^ x ^ " " ^ z ^ ") (" ^ compose ^ " (" ^ apply ^ " (ex " ^ y
        ^ ") (true , rel) .snd) " ^ proof ^ ")\n"
      in
      accepts ~bare:true (call "Nat" "Bool" "Bool" "p");
      accepts ~bare:true (call ~apply:"backward" "Bool" "Bool" "Bool" "p");
      rejects ~bare:true (call ~apply:"backward" "Nat" "Bool" "Bool" "p") "!=<";
      rejects ~bare:true (call "Bool" "Bool" "Bool" "p") "!=<";
      rejects ~bare:true (call "Nat" "Nat" "Bool" "p") "!=<";
      rejects ~bare:true (call "Nat" "Bool" "Nat" "p") "!=<";
      rejects ~bare:true
        (call ~compose:"compose {Y = Nat}" "Nat" "Bool" "Bool" "p")
        "!=<";
      rejects ~bare:true (call "Nat" "_" "Bool" "rel") "unsolved metavariable";
      rejects ~bare:true (call "Nat" "Bool" "Bool" "_") "unsolved metavariable");
  it "should restrict the interval bound by a path constructor" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source endpoint =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
data D : Set where
  pt : D
  loop : pt ≡ pt
f : D → Nat
f pt = 0
f (loop i) = primHComp (λ _ → λ { (i = i0) → 0 ; (i = i1) → |}
        ^ endpoint ^ " }) 0\n"
      in
      accepts ~bare:true ~options (source "0");
      rejects ~bare:true ~options (source "1") "0 != 1 of type Nat";
      let overlap endpoint =
        source "0"
        ^ {|
g : D → I → Nat
g pt j = 0
g (loop i) j = primHComp (λ _ → λ { (i = i0) → 0 ; (i = i1) → 0 ; (j = i1) → |}
        ^ endpoint ^ " }) 0\n"
      in
      accepts ~bare:true ~options (overlap "0");
      rejects ~bare:true ~options (overlap "1") "0 != 1");
  it "should infer a chain index through an eta record pattern" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
Container : Set₁
Container = Σ Set (λ A → A → Set)
pair : (A : Set) (B : A → Set) → Set
pair = Σ
P : Container → Set → Set
P (A , B) X = pair A (λ a → B a → X)
W : Container → Nat → Set
W S zero = Nat
W S (suc n) = P S (W S n)
foo : (S : Container) (n : Nat) (p : {k : Nat} → W S (suc k) → W S k)
      (u : W S (suc n)) → W S n
foo S n p u = |}
        ^ argument ^ "\n"
      in
      accepts ~bare:true ~options (source "p u");
      rejects ~bare:true ~options (source "p {zero} u") "!=<");
  it "should leave an index hidden by a non-eta record split unsolved"
    (fun () ->
      rejects ~bare:true ~options:"{-# OPTIONS --safe --cubical #-}\n"
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
record Container : Set₁ where
  no-eta-equality
  pattern
  constructor _,,_
  field A : Set
        B : A → Set
P : Container → Set → Set
P (A ,, B) X = Σ A (λ a → B a → X)
W : Container → Nat → Set
W S zero = Nat
W S (suc n) = P S (W S n)
foo : (S : Container) (n : Nat) (p : {k : Nat} → W S (suc k) → W S k)
      (u : W S (suc n)) → W S n
foo S n p u = p u
|}
        "this implicit argument cannot be inferred");
  it "should exclude arrow domains from copattern captures under with"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let types =
        {|
record R : Set where
  no-eta-equality
  field get : Bool
open R

data Stamp (r : R) : Bool → Set where
  yes : Stamp r true

|}
      in
      let clause domain =
        types ^ "test : (f : Bool → Bool) (x : Bool) → " ^ domain
        ^ {|
       Stamp (λ where .get → x) (f x)
test f x eq with f x
test f x refl | true = yes
|}
      in
      accepts ~options (clause "f x ≡ true →");
      List.iter
        (fun binder ->
          rejects ~options (clause binder)
            "the type of the generated with-function is not well-formed")
        [ "(p : f x ≡ true) →"; "(_ : f x ≡ true) →" ];
      accepts ~options
        (types
       ^ {|
test : (f : Bool → Bool) (x : Bool) → f x ≡ true → (y : Bool) →
       Stamp (λ where .get → y) (f x)
test f x eq y with f x
test f x refl y | true = yes
|}
        ));
  it "should specialize a polymorphic proof before comparing relation indices"
    (fun () ->
      let proof ?(parameters = "{ℓ} {A : Set ℓ}") conclusion application =
        {|
open import Agda.Builtin.Equality
open import Agda.Primitive

Trans : {A : Set} → (A → A → Set) → Set
Trans R = ∀ {i j k} → R i j → R j k → R i k

trans : ∀ |}
        ^ parameters ^ {| {i j k : A} → i ≡ j → j ≡ k → |} ^ conclusion
        ^ {|
trans refl q = q

carry : {A : Set} {R : A → A → Set} → Trans R → Trans R
carry p = p

test : {A : Set} → Trans {A} _≡_
test {i = i} {k = k} = carry |}
        ^ application ^ " {k = k}\n"
      in
      let implicit = "trans {i = i}" in
      accepts ~bare:true (proof "i ≡ k" implicit);
      accepts ~bare:true
        (proof ~parameters:"{A : Set}" "i ≡ k" implicit
        ^ {|
open import Agda.Builtin.Nat
compute : test {Nat} {zero} {zero} {zero} refl refl ≡ refl
compute = refl
|}
        );
      accepts ~bare:true (proof "i ≡ k" ("{R = _≡_} " ^ implicit));
      rejects ~bare:true (proof "i ≡ k" "trans {i = k}") "!=<";
      rejects ~bare:true
        (proof ~parameters:"{T : Set} {ℓ} {A : Set ℓ}" "i ≡ k" implicit)
        "unsolved metavariable";
      rejects ~bare:true (proof "j ≡ k" implicit) "!=<");
  it "should let a later conversion determine the relation for symmetry"
    (fun () ->
      let fold target =
        {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

Sym : (Nat → Nat → Set) → Set
Sym S = ∀ {x y} → S x y → S y x

sym : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

data Box (R : Nat → Nat → Set) (x y : Nat) : Set where
  box : R x y → Box R x y

fold : {R S : Nat → Nat → Set} → Sym S →
       (∀ {x y} → R x y → S x y) → (∀ {x y} → Box R x y → S y x)
fold flip convert (box p) = flip (convert p)

convert : ∀ {x y} → x ≡ y → suc x ≡ suc y
convert refl = refl

test : ∀ {x y} → Box _≡_ x y → |}
        ^ target ^ "\ntest = fold sym convert\n"
      in
      accepts ~bare:true (fold "suc y ≡ suc x");
      rejects ~bare:true (fold "y ≡ x") "!=<");
  it "should let a later path determine interval application in a family"
    (fun () ->
      let keep endpoints operands =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
apply : {A : Set} {B : A → Set} (x : A) → B x → B x
apply x y = y
module _ {D : Set} {a b : D} (P : D → Set) (x : P a) (y : P b)
         (r : a ≡ b) (pr : PathP (λ i → P (r i)) x y) where
  keep : PathP (λ i → P (r i)) x y
  keep = apply {B = λ p → PathP (λ i → P (p i)) |}
        ^ endpoints ^ "} " ^ operands ^ "\n"
      in
      accepts ~bare:true (keep "x y" "r pr");
      rejects ~bare:true (keep "y y" "r pr") "P b !=< P a";
      rejects ~bare:true (keep "x x" "r pr") "P a !=< P b";
      rejects ~bare:true (keep "x y" "(λ i → r (primINeg i)) pr") "P a !=<";
      rejects ~bare:true (keep "x y" "r (λ _ → x)") "P a !=<")
