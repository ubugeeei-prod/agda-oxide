let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer the pair universe before comparing a dependent result"
    (fun () ->
      let source =
        {|
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

data Tag (a b : Level) (T : Set a) (x : T) : Set where
  tag : Tag a b T x

give : ∀ {k} {T : Set k} (x : T) → Tag k k T x
give _ = tag

use : ∀ (i j : Level) {m} {T : Set ((i ⊔ j) ⊔ m)} {x : T} →
      Tag ((i ⊔ j) ⊔ m) m T x → Level
use i j {m} _ = m

module _ {i j : Level} {A : Set i} {B : Set j} (x : A) (y : B) where
  packed : Σ A (λ _ → B)
  packed = x , y

  direct : use i j (give (x , y)) ≡ (i ⊔ j)
  direct = refl

  named : use i j (give packed) ≡ (i ⊔ j)
  named = refl
|}
      in
      accepts ~bare:true source;
      rejects ~bare:true
        (source ^ "  wrong : use i j (give packed) ≡ i\n  wrong = refl\n")
        "!=<");
  it "should leave reciprocal level proofs without type evidence open"
    (fun () ->
      rejects ~bare:true
        {|
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)
select : (i j : Level) {k : Level} →
         ((i ⊔ j) ⊔ k) ≡ (i ⊔ j) → (k ⊔ (j ⊔ i)) ≡ k → Level
select i j {k} _ _ = k
value : Level → Level → Level
value i j = select i j refl refl
|}
        "unsolved metavariable");
  it "should join universe lower bounds and allow a later larger level"
    (fun () ->
      let options = "{-# OPTIONS --cumulativity #-}\n" in
      let source =
        {|open import Agda.Primitive
data At (ℓ : Level) : Set where
  at : At ℓ

choose : ∀ {ℓ} → Set ℓ → Set ℓ → At ℓ
choose A B = at

joined = λ {a b} (A : Set a) (B : Set b) → choose A B

witness : ∀ {a b} (A : Set a) (B : Set b) → At (a ⊔ b)
witness A B = joined A B

higher : At (lsuc (lsuc (lsuc lzero)))
higher = choose Set Set₁
|}
      in
      accepts ~bare:true ~options source;
      rejects ~bare:true ~options
        (source ^ "tooSmall : At (lsuc lzero)\ntooSmall = choose Set Set₁\n")
        "!=<");
  it "should wait for the mutual block before defaulting a level" (fun () ->
      accepts ~bare:true ~options:"{-# OPTIONS --cumulativity #-}\n"
        {|open import Agda.Primitive

module _ (a : Level) where
  mutual
    L : Level
    L = _

    widen : Set L → Set a
    widen A = A

    close : Set₁
    close = Set
      where
      narrow : Set a → Set L
      narrow A = A
|});
  it
    "should compare repeated universe applications after inferring both indices"
    (fun () ->
      let source ?(extra = "") indices level =
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
module _ (α : Level → Level) (β : Level → Level → Level) where
  data F (l m n : Level) : Set where
    c : F l m n
  use : {i j : Level} → F |}
        ^ indices ^ " (" ^ extra
        ^ {|β i i ⊔ β i j ⊔ β j j) → Set
  use _ = Level
  test : (l : Level) → F l l |}
        ^ level ^ " → Set\n  test l x = use x\n"
      in
      accepts (source "i j" "(β l l)");
      let mixed = source ~extra:"α i ⊔ " "i j" in
      accepts (mixed "(β l l ⊔ α l)");
      rejects (mixed "(β l l)") "!=<";
      rejects (mixed "(β l l ⊔ α l ⊔ l)") "!=<";
      rejects (mixed "(β l l ⊔ lsuc (α l))") "!=<";
      rejects (source "i j" "(lsuc (β l l))") "!=<";
      rejects (source "i j" "(β l l ⊔ l)") "!=<";
      rejects (source "i i" "(β l l)") "unsolved metavariable");
  it "should infer a pruned pair family through pointwise composition"
    (fun () ->
      let source fields result =
        {|
open import Agda.Builtin.Sigma
compose : {A B C : Set} → (B → C) → (A → B) → A → C
compose i f x = i (f x)
point : {A B : Set} → (A → B) → (A → B) → A → Set
point f g x = f x ≡ g x
C : {A B S : Set} → (S → A) → (S → B) → Set → Set
C {A} {B} f g X =
  Σ (A → X) (λ i → Σ (B → X) (λ j → ∀ s → point (compose i f) (compose j g) s))
make : {A B S X : Set} (f : S → A) (g : S → B) → C f g X → C f g X
make f g (i , j , h) = let c = (|}
        ^ fields ^ ") in " ^ result ^ "\n"
      in
      let options = "{-# OPTIONS --safe --lossy-unification #-}\n" in
      accepts ~options (source "i , j , h" "c");
      rejects ~options (source "j , i , h" "c") "!=<";
      rejects ~options (source "i , j , i" "c") "!=<";
      rejects ~options
        (source "i , j , h" "(i , j , h)")
        "unsolved metavariable");
  it "should avoid unfolding abstract calls and guessing predecessors"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source block index result =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
record U : Set where
  constructor unit
data Box : Set where
  pack : Nat → Box
  alt : Nat → Box
Tr : Nat → Set
Tr zero = U
Tr (suc n) = Box
|}
        ^ block
        ^ {|
  inc : (n : Nat) → Nat → Tr n
  inc zero x = unit
  inc (suc n) x = pack x
test : inc |}
        ^ index ^ " 0 ≡ " ^ result ^ " 0\ntest i = pack 0\n"
      in
      accepts ~bare:true ~options (source "private" "1" "pack");
      rejects ~bare:true ~options (source "abstract" "1" "pack") "endpoint i0";
      rejects ~bare:true ~options (source "private" "1" "alt") "endpoint i1";
      rejects ~bare:true ~options
        (source "private" "_" "pack")
        "unsolved metavariable");
  it "should check recursive square boundaries under retained calls" (fun () ->
      let source image =
        {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Demo where
import Agda.Builtin.Cubical.Path as P
refl : {A : Set} {x : A} → P._≡_ x x
refl {x = x} i = x
data T : Set where
  z : T
  a : T → T
  line : (x : T) → P._≡_ (a x) (a x)
  square : (x : T) → P._≡_ refl (line x)

line' : (x : T) → P._≡_ (a x) (a x)
line' x = line x
square' : (x : T) → P._≡_ refl (line' x)
square' x i j = square x i j

copy : T → T
copy z = z
copy (a x) = a (copy x)
copy (line x i) = line' (copy x) i
copy (square x i j) = square' |}
        ^ image ^ " i j\n"
      in
      accepts ~bare:true (source "(copy x)");
      rejects ~bare:true (source "z") "unsolved constraint";
      rejects ~bare:true (source "(copy (a x))") "termination checking failed");
  it "should infer and check endpoints of paths solved by overloaded lines"
    (fun () ->
      let source endpoint =
        {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Demo where
import Agda.Builtin.Cubical.Path as P

data Other : Set where
  line : (x : Other) → P._≡_ x x

data T : Set where
  z : T
  a : T → T
  line : (x : T) → P._≡_ x (a x)

choose : ∀ {A : Set} {a b c : A}
  (p : P._≡_ a b) (q q' : P._≡_ b c)
  (s : P.PathP (λ i → P._≡_ (p i) (q i)) p q') → A
choose {a = first} p q r s = first

probe : T → T
probe x = choose |}
        ^ endpoint ^ "_ _ _ (λ i j → line (line x j) i)\n"
      in
      accepts ~bare:true (source "");
      rejects ~bare:true (source "{a = z} ") "!=<");
  it "should infer a transposed square and its recursive edge under a map"
    (fun () ->
      let source arg =
        {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Demo where
import Agda.Builtin.Cubical.Path as P

data T : Set where
  z : T
  a : T → T

refl : {x : T} → P._≡_ x x
refl {x} i = x

raise : T → T
raise z = a z
raise (a x) = a (a x)

shift : T → T
shift z = z
shift (a x) = raise (shift x)

first : {x : T} {q : P._≡_ x x}
  {p : P.PathP (λ j → P._≡_ (q j) (q j)) refl refl} →
  P._≡_ {A = P._≡_ q q} (λ i j → p j i) (λ i j → p j i) → P._≡_ x x
first {p = p} s i = p i i

rec : (x : T) → P._≡_ (shift x) (shift x)
rec z = refl
rec (a x) = first (λ k i j → raise (rec |}
        ^ arg ^ " j))\n"
      in
      accepts ~bare:true (source "x");
      rejects ~bare:true (source "z") "!=");
  it "should compare a named path with its constructor at a fresh point"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prelude =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
data D : Set where
  pt : D
  edge other : Nat → pt ≡ pt
reverse : (x : Nat) → pt ≡ pt
reverse x i = edge x (primINeg i)
cong : {A B : Set} {x y : A} (f : A → B) (p : x ≡ y) → f x ≡ f y
cong f p i = f (p i)
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
|}
      in
      let source left right =
        prelude ^ "test : (x : Nat) → " ^ left ^ " ≡ " ^ right
        ^ "\ntest x = refl\n"
      in
      let named = "cong (λ x → x) (edge x)" in
      accepts ~bare:true ~options (source named "edge x");
      accepts ~bare:true ~options (source "edge x" named);
      rejects ~bare:true ~options (source named "other x") "!=<";
      rejects ~bare:true ~options (source "reverse x" "edge x") "!=<";
      rejects ~bare:true ~options (source named "edge (suc x)") "!=<";
      let delayed value =
        prelude
        ^ {|
choose : (x : Nat) (p : pt ≡ pt) → cong (λ x → x) p ≡ edge x → p ≡ |}
        ^ value
        ^ {| → D
choose _ _ _ _ = pt
test : Nat → D
test x = choose x _ refl refl
|}
      in
      accepts ~bare:true ~options (delayed "edge x");
      rejects ~bare:true ~options (delayed "other x") "!=<";
      rejects ~bare:true ~options (delayed "_") "unsolved metavariable");
  it "should recover a captured function line after a with-split" (fun () ->
      let source ?(ends = "f ≡ g") predicate =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
G : Bool → Bool → Set
G true false = Nat
G _ _ = Bool
F : (Nat → Bool) → Set
F f = (x : Nat) → %s
data D : (I → Set) → Set₁ where
  wrap : (f : I → Set) → D f
module _ (f g : Nat → Bool) where
  line : Bool → f ≡ g → f ≡ g → f ≡ g
  line b p q i x with b
  ... | true = p i x
  ... | false = q i x
  consume : {r : %s} → D (λ i → F (r i)) → Bool
  consume _ = true
  test : (b : Bool) (p q : f ≡ g) → D (λ i → F (line b p q i)) → Bool
  test b p q z = consume z
|}
          predicate ends
      in
      let observed = "G (f x) (f (suc x))" in
      accepts ~bare:true (source observed);
      accepts ~bare:true (source "f x ≡ f (suc x)");
      let open_goal body = rejects ~bare:true body "unsolved metavariable" in
      open_goal (source ~ends:"g ≡ g" observed);
      open_goal (source ~ends:"f ≡ f" observed);
      open_goal (source "Bool");
      open_goal (source "f zero ≡ f zero"));
  it "should abstract a path point before the argument of a stuck call"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source ?(index = "x") endpoints =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
r : ∀ {a b : Nat} → a ≡ b → Nat → a ≡ b
r p zero = p
r p (suc n) = p
data D : (Nat → I → Nat → Nat) → Set where
  wrap : (f : Nat → I → Nat → Nat) → D f
unwrap : {p : Nat → zero ≡ zero} → D (λ n i x → p x i) → Nat
unwrap _ = zero
test : (q : %s) → D (λ n i x → r q %s i) → Nat
test q y = unwrap y
|}
          endpoints index
      in
      rejects ~bare:true ~options
        (source ~index:"(x + n)" "zero ≡ zero")
        "unsolved metavariable";
      accepts ~bare:true ~options (source "zero ≡ zero");
      rejects ~bare:true ~options (source "zero ≡ 1") "unsolved metavariable";
      rejects ~bare:true ~options (source "1 ≡ zero") "unsolved metavariable");
  it "should infer a reversed line of functions before introducing the argument"
    (fun () ->
      let source endpoints =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
module _ (X Y : Set) (f g : X → Y) where
  data D : (I → X → Y) → Set where
    wrap : (h : I → X → Y) → D h
  pick : {p : %s} → D (λ i → p i) → %s
  pick {p} _ = p
  test : (q : f ≡ g) → D (λ i x → q (primINeg i) x) → %s
  test q y = pick y
|}
          endpoints endpoints endpoints
      in
      accepts ~bare:true (source "g ≡ f");
      rejects ~bare:true (source "f ≡ f") "unsolved metavariable";
      rejects ~bare:true (source "g ≡ g") "unsolved metavariable");
  it "should infer a function-valued path under one fresh argument" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source extra binders args index =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
id : Nat → %sNat
id x %s = x
P : Set
P = id ≡ id
data D : (Nat → P) → Set where
  wrap : (p : Nat → P) → D p
unwrap : {p : P} → D (λ n i x %s → p i %s) → Nat
unwrap _ = zero
test : (q : Nat → P) → D (λ n i x %s → q %s i %s) → Nat
test q y = unwrap y
|}
          extra binders binders args binders index args
      in
      accepts ~bare:true ~options (source "" "" "x" "zero");
      rejects ~bare:true ~options (source "" "" "x" "n") "unsolved metavariable";
      rejects ~bare:true ~options
        (source "Nat → " "y" "x x" "zero")
        "unsolved metavariable");
  it "should infer a path of function types only when both endpoints agree"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source left right =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data F (A : I → Set) : Set where
  wrap : F A
pick : {X Y : Set} {P : X ≡ Y} → F (λ i → P i) → X ≡ Y
pick {P = P} _ = P
test : (X Y : Set) (p : X ≡ Y) → F (λ i → p i → p (primINeg i)) → |}
        ^ left ^ " ≡ " ^ right ^ "\ntest X Y p a = pick a\n"
      in
      let x = "(X → Y)" and y = "(Y → X)" and wrong = "(X → X)" in
      accepts ~bare:true ~options (source x y);
      rejects ~bare:true ~options (source wrong y) "unsolved metavariable";
      rejects ~bare:true ~options (source x wrong) "unsolved metavariable");
  it "should keep a hole open when a let or alias discards the argument"
    (fun () ->
      let definition body =
        {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
second : Nat → Nat → Nat
second a b = b

g : Nat → Nat → Nat
g a zero = zero
g a (suc n) = |}
        ^ body ^ "\n"
      in
      let equality = {|
ok : ∀ x y z → g x z ≡ g y z
ok x y z = refl
|} in
      let hole =
        {|
proof : ∀ x y → g x y ≡ g x y
proof x y = refl
test : ∀ x y → g x y ≡ g x y
test x y = proof _ y
|}
      in
      List.iter
        (fun body ->
          accepts ~bare:true (definition body ^ equality);
          rejects ~bare:true (definition body ^ hole) "unsolved metavariable")
        [ "let m = n in m"; "second a n" ];
      List.iter
        (fun body ->
          rejects ~bare:true (definition body ^ equality) "!=<";
          accepts ~bare:true (definition body ^ hole))
        [ "let m = a in m"; "second n a" ]);
  it "should omit an empty eta field while inverting a record argument"
    (fun () ->
      let lifted declaration type_ value =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record Lift (A : Set) : Set where
  constructor lift
  field lower : A
|}
        ^ declaration ^ "\nU = Lift " ^ type_
        ^ {|
module Paste (g : U → Bool) (p : g (lift |} ^ value
        ^ {|) ≡ true) where
  apply = g
open Paste _ refl
test : (u : U) → apply u ≡ true
test u = refl
|}
      in
      let full =
        "record One : Set where\n  constructor one\n  field value : Bool"
      in
      accepts ~bare:true
        (lifted "record One : Set where\n  constructor one" "One" "one");
      let blocked declaration type_ value =
        rejects ~bare:true
          (lifted declaration type_ value)
          "unsolved metavariable"
      in
      blocked "record One : Set where\n  no-eta-equality\n  constructor one"
        "One" "one";
      blocked "data One : Set where\n  one : One" "One" "one";
      blocked "" "Bool" "true";
      blocked full "One" "(one true)";
      blocked full "(Bool → One)" "one");
  it "should infer a pruned index only for an empty record with eta" (fun () ->
      let indexed declaration binder =
        {|
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
|}
        ^ declaration
        ^ {|

data Tag {I : Set} (i : I) : Set where
  mark : Tag i

forget : {I : Set} {i : I} → Tag i → I → I
forget _ x = x

P : Key → Set
P _ = ⊤

test : ∀ {|}
        ^ binder ^ {|} → P (forget t k)
test = tt
|}
      in
      let unit = "record Key : Set where\n  constructor k" in
      accepts ~bare:true (indexed unit "t");
      let bit = "Key = Bool\nk = true" in
      accepts ~bare:true (indexed bit "t : Tag k");
      let unresolved declaration =
        rejects ~bare:true (indexed declaration "t") "unsolved metavariable"
      in
      unresolved bit;
      unresolved "record Key : Set where\n  no-eta-equality\n  constructor k";
      unresolved "data Key : Set where\n  k : Key";
      unresolved
        {|
record Key : Set where
  constructor mk
  field bit : Bool
k = mk true
|});
  it "should infer an addend from a recursive projection awaiting its clauses"
    (fun () ->
      let source arguments =
        {|
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma using (Σ; _,_)
module PendingSummand where
  open Σ

  step : ∀ m n → m + suc n ≡ suc (m + n)
  step zero n = refl
  step (suc m) n rewrite step m n = refl

  build : (n : ℕ) → Σ ℕ (λ k → k + suc n ≡ suc (k + n))
  build zero = zero , refl
  build (suc n) = build n .fst , step |}
        ^ arguments ^ "\n"
      in
      accepts ~bare:true (source "_ _");
      rejects ~bare:true (source "zero _") "unsolved constraint";
      rejects ~bare:true (source "_ n") "!=<");
  it "should infer a projected path without assuming record eta" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source arguments =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
record R : Set₁ where
  no-eta-equality
  field val : Set
open R
ext : {x y : R} → val x ≡ val y → x ≡ y
ext p i .val = p i
copy : R → R
copy x .val = val x
module _ (D : R → Set)
         (lift : {x y : R} {p : x ≡ y} {a : D x} {b : D y}
               → Set → PathP (λ i → D (p i)) a b) where
  test : (x y : R) (α : I → val x ≡ val y) (a : D x) (b : D y)
       → Set → PathP (λ i → D (ext {x} {y} (α i) i)) a b
  test x y α a b u = lift |}
        ^ arguments ^ " u\n"
      in
      accepts ~bare:true ~options (source "");
      rejects ~bare:true ~options (source "{x = copy x}") "!=<";
      rejects ~bare:true ~options (source "{y = copy y}") "!=<");
  it "should infer a line at a call stuck on its argument" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let line endpoints =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
step : Nat → Nat
step zero = 1
step (suc n) = n

data F (f : I → Nat) : Set where
  tag : F f

pick : (n : Nat) {p : |}
        ^ endpoints
        ^ {|} → F (λ i → p i) → Nat
pick n f = n
infer : (n : Nat) → F (λ _ → step n) → Nat
infer n f = pick n f
|}
      in
      accepts ~bare:true ~options (line "step n ≡ step n");
      rejects ~bare:true ~options (line "step n ≡ n") "unsolved metavariable";
      rejects ~bare:true ~options (line "n ≡ step n") "unsolved metavariable");
  it "should infer a square only when all four faces agree" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let square ?(boundary = "{r : x ≡ y} (s : q ≡ r)") body =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

module _ (x y : Nat) (q p : x ≡ y) (F : (I → I → Nat) → Set) where
  helper : |}
        ^ boundary
        ^ {| → F (λ i j → s i j) → F (λ i j → s i j)
  helper _ t = t
  test : F (λ i j → |}
        ^ body ^ ") → F (λ i j → " ^ body ^ ")\n  test t = helper _ t\n"
      in
      accepts ~bare:true ~options (square "q j");
      let mismatch source =
        rejects ~bare:true ~options source "unsolved metavariable"
      in
      mismatch (square "x");
      mismatch (square ~boundary:"(s : q ≡ p)" "q j");
      (* Leave both i faces unchanged and break one j face at a time. *)
      mismatch (square "q (primIMax j (primIMin i (primINeg i)))");
      mismatch (square "q (primIMin j (primIMax i (primINeg i)))"));
  it "should infer a record square before projecting its fields" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let square ?(points = "i j") body =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
R = Σ Nat (λ _ → Nat)
module _ (x y z : Nat) (q : x ≡ y) (F : (I → I → R) → Set) where
  line : (z , x) ≡ (z , y)
  line j = z , q j
  helper : (s : line ≡ line) → F (λ i j → s |}
        ^ points ^ ") → F (λ i j → s " ^ points
        ^ {|)
  helper _ t = t
  test : F (λ i j → |} ^ body ^ ") → F (λ i j → "
        ^ body ^ ")\n  test t = helper _ t\n"
      in
      accepts ~bare:true ~options (square "z , q j");
      let mismatch source =
        rejects ~bare:true ~options source "unsolved metavariable"
      in
      mismatch (square "suc z , q j");
      mismatch (square ~points:"i i" "z , q j");
      (* Both i faces pass. Failure on either j face rolls back the trial. *)
      mismatch (square "z , q (primIMax j (primIMin i (primINeg i)))");
      mismatch (square "z , q (primIMin j (primIMax i (primINeg i)))"))
