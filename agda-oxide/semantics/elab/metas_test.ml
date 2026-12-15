let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "metas" @@ fun it ->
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
      mismatch (square "z , q (primIMin j (primIMax i (primINeg i)))"));
  it "should settle an independent square before checking the motive" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let program point =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
R = Σ Bool (λ _ → Bool)
u : R
u = true , false
substP : {A : Set} {x y : A} → (B : A → Set) → x ≡ y → B x → B y
substP B p v = primTransp (λ i → B (p i)) i0 v
sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym p i = p (primINeg i)
flip : {a b c d : R} {r : a ≡ b} {s : c ≡ d} {p : a ≡ c} {q : b ≡ d}
      → PathP (λ i → p i ≡ q i) r s → PathP (λ i → r i ≡ s i) p q
flip s i j = s j i
module _ (v : false ≡ false) (fix : PathP (λ i → u ≡ (true , v i)) (λ _ → u) (λ _ → u)) where
  test : PathP (λ i → fst u ≡ fst u) (λ _ → true) (λ _ → true)
  test = substP (λ r → PathP (λ i → fst (r i) ≡ fst (r i)) (λ _ → true) (λ _ → true))
          (sym (flip fix)) (λ i _ → |}
        ^ point ^ ")\n"
      in
      accepts ~bare:true ~options (program "true");
      rejects ~bare:true ~options (program "false") "false != true");
  it "should require closed solutions under --allow-unsolved-metas" (fun () ->
      let options = "{-# OPTIONS --allow-unsolved-metas #-}\n" in
      let id = "id : {A : Set} → A → A\nid x = x\n" in
      accepts ~options (id ^ "n : ℕ\nn = id {_} 3\n");
      rejects ~options "n : ℕ\nn = _\n" "unsolved metavariable";
      rejects ~options "n : ℕ\nn = ?\n" "unsolved goal";
      rejects ~options "f = λ { zero → zero ; (suc n) → n }\n"
        "unsolved constraint";
      let modules =
        [ ("Dep", options ^ "module Dep where\nA : Set\nA = _\n") ]
      in
      rejects ~modules "import Dep\n" "unsolved metavariable";
      rejects ~options "postulate pick : {n : ℕ} → ℕ\nn : ℕ\nn = pick\n"
        "unsolved metavariable";
      rejects ~options:"{-# OPTIONS --safe --allow-unsolved-metas #-}\n" id
        "[SafeFlagPragma]");
  it "should check erasure in inferred metavariable solutions" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let declarations =
        {|postulate
  @0 A : Set
  @0 n : ℕ
  P : Set → Set
  p : (X : Set) → P X
  q : (@0 X : Set) → P X
  h : {X : Set} → P X
  i : {@0 X : Set} → P X
  Irrelevant : .Set → Set
  erasedIrrelevant : .{@0 X : Set} → Irrelevant X
  ordinaryIrrelevant : .{X : Set} → Irrelevant X
  forget : @0 Set → Set
  Fn : (ℕ → ℕ) → Set
  getFn : (f : ℕ → ℕ) → Fn f

data Box (B : Set) : Set where
  node : @0 B → Box B

postulate
  Shape : Box ℕ → Set
  shape : (box : Box ℕ) → Shape box
|}
      in
      List.iter
        (fun source ->
          rejects ~options (declarations ^ source) "[MetaErasedSolution]")
        [
          "bad : P A\nbad = p _\n";
          "bad : P A\nbad = h\n";
          "bad : P (A → ℕ)\nbad = p _\n";
          "bad : P (Box A)\nbad = p _\n";
          "bad : Fn (λ _ → n)\nbad = getFn _\n";
        ];
      rejects ~options
        (declarations ^ "bad : Irrelevant A\nbad = ordinaryIrrelevant\n")
        "unsolved metavariable: the solution uses an erased definition";
      accepts ~options
        (declarations
       ^ {|explicit : P A
explicit = q _
implicit : P A
implicit = i
both : Irrelevant A
both = erasedIrrelevant
@0 metaAtCompileTime : P A
metaAtCompileTime = p _
erasedArgument : P (forget A)
erasedArgument = p _
erasedDomain : P (@0 A → ℕ)
erasedDomain = p _
erasedField : Shape (node n)
erasedField = shape _
|}
        ));
  it "should infer erased locals only inside erased arguments" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let declarations =
        {|postulate
  forget : @0 ℕ → ℕ
  expose : ℕ → ℕ
  P : ℕ → Set
  infer : {x : ℕ} → P x
|}
      in
      let check index rhs =
        declarations ^ "test : (@0 n : ℕ) → P (" ^ index ^ ")\ntest n = " ^ rhs
        ^ "\n"
      in
      List.iter
        (fun rhs ->
          accepts ~options (check "forget n" rhs);
          accepts ~options (check "expose (forget n)" rhs);
          rejects ~options (check "n" rhs) "unsolved metavariable";
          rejects ~options (check "expose n" rhs) "unsolved metavariable")
        [ "infer"; "infer {_}" ]);
  it "should recheck erasure after a blocked solution reduces" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let declarations =
        {|postulate
  @0 A : Set
  P : Set → Set
  p : (X : Set) → P X
  wrap : Set → Set

F : Set → Set
test : P (F A)
test = p _
|}
      in
      accepts ~options (declarations ^ "F X = ℕ\n");
      rejects ~options (declarations ^ "F X = X\n") "[MetaErasedSolution]";
      rejects ~options
        (declarations ^ "F X = wrap X\n")
        "[UnsolvedConstraints] Cannot solve erasure constraint");
  it "should require evidence for an inferred monomorphic universe" (fun () ->
      let options = "{-# OPTIONS --no-universe-polymorphism #-}\n" in
      accepts ~options ~bare:true "higher : ∀ X → Set₁\nhigher X = X\n";
      rejects ~options ~bare:true "id : ∀ {A} → A → A\nid x = x\n"
        "unsolved metavariable";
      accepts ~options ~bare:true "id : {A : Set} → A → A\nid x = x\n");
  it "should type a header parameter from the module body" (fun () ->
      (* [{ℓ}] has no type; its use as a level in the body gives it one. *)
      accepts ~bare:true
        {|module test {ℓ} where
open import Agda.Primitive
record Box : Set (lsuc ℓ) where
  field
    A : Set ℓ
|};
      rejects ~bare:true "module test {x} where\n" "unsolved");
  it "should leave an input unresolved when two constructors can return zero"
    (fun () ->
      rejects
        {|
data Fin : ℕ → Set where
  fzero : ∀ {n} → Fin (suc n)
  fsuc : ∀ {n} → Fin n → Fin (suc n)

rank : ∀ {n} → Fin n → ℕ
rank fzero = zero
rank (fsuc _) = zero

bad : ∀ n → (∀ {i j : Fin (suc n)} → rank i ≡ rank j → ℕ) → ℕ
bad n prove = prove {fzero} refl
|}
        "unsolved metavariable");
  let polymorphism = "open import Agda.Primitive using (Level; _⊔_)\n" in

  it "should wait for the indices under a shifted level application" (fun () ->
      let source input output =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Sigma using (Σ; fst)

Box : (l : Level) → Set (lsuc l)
Box l = Σ (Set l) (λ A → A)
unbox : {l : Level} → Box l → Set l
unbox P = fst P

module Family {α : Level → Level} {β : Level → Level → Level}
  (A : (l : Level) → Set (α l))
  (R : {l k : Level} → A l → A k → Box (|}
        ^ input ^ ")) where\n  rel : {l k : Level} → A l → A k → Set (" ^ output
        ^ ")\n  rel x y = unbox (R x y)\n"
      in
      let plain = source "β l k" and joined = source "β l k ⊔ l ⊔ k" in
      accepts ~bare:true (plain "β l k");
      accepts ~bare:true (joined "β l k ⊔ l ⊔ k");
      rejects ~bare:true (plain "β k l") "!=<";
      rejects ~bare:true (plain "lsuc (β l k)") "!=<";
      rejects ~bare:true (joined "β k l ⊔ l ⊔ k") "!=<");
  it "should infer a local level only from both reciprocal bounds" (fun () ->
      let choose upper lower =
        polymorphism ^ "choose : {a b : Level} → a ⊔ b ≡ " ^ upper
        ^ " → b ⊔ a ≡ " ^ lower
        ^ {| → Level
choose {b = b} _ _ = b
test : Level → Level
test a = choose {a} refl refl
|}
      in
      accepts
        (choose "a" "b" ^ "computes : ∀ a → test a ≡ a\ncomputes a = refl\n");
      rejects (choose "a" "a") "unsolved metavariable";
      rejects (choose "b" "b") "unsolved metavariable");

  it "should require both bounds under generalized and explicit binders"
    (fun () ->
      let meets left right =
        {|open import Agda.Primitive
open import Agda.Builtin.Equality

variable
  ℓ : Level
  A : Set ℓ

data Meets {a b : Level} (p : a ⊔ b ≡ |}
        ^ left ^ ") (q : b ⊔ a ≡ " ^ right
        ^ {|) : Set where
  ok : Meets p q

test : (x y : A) → Meets {ℓ} refl refl
test x y = ok
|}
      in
      accepts ~bare:true (meets "a" "b");
      accepts ~bare:true (meets "b" "a");
      rejects ~bare:true (meets "a" "a") "unsolved metavariable";
      rejects ~bare:true (meets "b" "b") "unsolved metavariable";
      rejects ~bare:true (meets "a" "lsuc b") "unsolved metavariable");

  it "should infer a motive level only when both bounds determine it" (fun () ->
      let motive left right =
        {|
open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool

private variable a : Level

data Box : Set where
  box : Bool → Box

elim : ∀ {c} {P : Box → Set c} → ((x : Bool) → P (box x)) → (t : Box) → P t
elim k (box x) = k x

data Wrap (a b : Level) (t : Box) : Set (lsuc (a ⊔ b)) where
  wrap : (a ⊔ b) ≡ |}
        ^ left ^ " → (a ⊔ b) ≡ " ^ right
        ^ {| → Wrap a b t

test : (t : Box) → Wrap a _ t
test = elim (λ x → wrap refl refl)
|}
      in
      accepts ~bare:true (motive "a" "b");
      accepts ~bare:true (motive "b" "a");
      rejects ~bare:true (motive "a" "a") "unsolved metavariable";
      rejects ~bare:true (motive "b" "b") "unsolved metavariable";
      rejects ~bare:true (motive "a" "(lsuc a)") "!=<");

  it "should infer the level of a relation path from its endpoints" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let relation left right sort =
        {|
open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

module _ {a b : Level} {A : Set a} (R : A → A → Set b)
         (S : A → A → Set (lsuc b)) where
  RelPath : Set |}
        ^ sort ^ "\n  RelPath = PathP (λ i → A → A → Set _) " ^ left ^ " "
        ^ right ^ "\n"
      in
      let sort = "(a ⊔ lsuc b)" in
      accepts ~bare:true ~options (relation "R" "R" sort);
      accepts ~bare:true ~options (relation "R" "R" "_");
      rejects ~bare:true ~options (relation "R" "S" sort) "!=<";
      rejects ~bare:true ~options (relation "R" "R" "(a ⊔ lsuc (lsuc b))") "!=<";
      rejects ~bare:true ~options
        (relation "(λ _ _ → _)" "(λ _ _ → _)" sort)
        "unsolved metavariable");

  it "should solve the missing level only when the maximum forces a raise"
    (fun () ->
      let lift maximum level =
        polymorphism ^ "open import Agda.Primitive using (lsuc)\n"
        ^ "record L {i j : Level} (A : Set i) : Set (" ^ maximum
        ^ ") where\n  field lower : A\nlift : ∀ {i} → Set i → Set (" ^ level
        ^ ")\nlift A = L A\n"
      in
      accepts (lift "i ⊔ j" "lsuc i");
      accepts (lift "j ⊔ i" "lsuc i");
      rejects (lift "i ⊔ j" "i") "unsolved metavariable";
      rejects (lift "lsuc i ⊔ j" "lsuc i") "unsolved metavariable");

  it "should infer a universe under arrows that the clauses match" (fun () ->
      (* An arrow's codomain is outside its binder, as in Agda 2.8.0. *)
      accepts
        (polymorphism
       ^ {|
variable
  a b : Level

Select : Set a → Bool → Set b → Set _
Select A true B = A → B
Select A false B = B → A

identity : Select ℕ true ℕ
identity n = n
|}
        );
      rejects {|
Choose : Bool → Set _
Choose true = Set
Choose false = ℕ
|}
        "!=<";
      (* A named binder is in scope of the level, and a solution could
         match on it: Agda 2.8.0 leaves the level unsolved. *)
      rejects
        (polymorphism
       ^ {|
Named : (b : Bool) (ℓ : Level) → Set _
Named true ℓ = Set ℓ
Named false ℓ = Set ℓ
|}
        )
        "unsolved metavariable");

  it "should type a lambda's bound type through its universe" (fun () ->
      (* Using [A] as a type makes [_B] a universe whose level cannot
         depend on [A]; its type [Set₁] then fixes the level. *)
      let source result =
        {|
postulate
  P : {B : Set₁} {R : |} ^ result
        ^ {|} → (B → R) → Set

x : Set
x = P (λ A → A → A)
|}
      in
      accepts (source "Set₁");
      rejects (source "Set₂") "Set₁ !=< Set₂");

  it "should solve a metavariable applied to a pair of variables" (fun () ->
      (* As [curry′ ?f] meets [curry′ (uncurry′ g)] in the product of two
         monoidal categories: comparing them at their function type leaves
         [?f (x , y)], and Agda's [inverseSubst] solves it through the
         projections. Pinned Agda 2.8.0 accepts the first module and leaves
         [?f (x , x)] unsolved. *)
      let source arguments =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma

postulate
  A : Set
  h : Σ A (λ _ → A) → A

P : Set
P = Σ (Σ A (λ _ → A)) (λ _ → Σ A (λ _ → A))

test : ∀ {f : Σ A (λ _ → A) → A} → ((p : P) (x : A) → f %s ≡ h %s) → Set
test _ = A

t : ((p : P) (x : A) → h %s ≡ h %s) → Set
t = test
|}
          arguments arguments arguments arguments
      in
      accepts (source "(x , p .snd .fst)");
      accepts (source "(p .fst .snd , x)");
      rejects (source "(x , x)") "unsolved metavariable");

  it "should infer a pair eliminator's motive across a recursive call"
    (fun () ->
      (* Reduced from agda-unimath's classical-finite-types. The unused
         argument k permits pruning both projections of step n k. *)
      let source ?(extra = " k") index argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)

elim : {A : Set} {B : A → Set} {C : Σ A B → Set} →
       ((x : A) (y : B x) → C (x , y)) → (t : Σ A B) → C t
elim f (x , y) = f x y

data Unit : Set where
  star : Unit

bound : Nat → Nat → Set
bound zero n = Unit
bound (suc x) zero = Nat
bound (suc x) (suc n) = bound x n

step : (n%s : Nat) → Σ Nat (λ x → bound x n)
step zero%s = zero , star
step (suc n)%s = elim (λ x p → %s , p) (step %s)
|}
          extra extra extra index argument
      in
      accepts ~bare:true (source "suc x" "n k");
      let reject src = rejects ~bare:true src "unsolved metavariable" in
      reject (source ~extra:"" "suc x" "n");
      reject (source "suc x" "n n");
      reject (source "suc x" "k n");
      reject (source "suc (suc x)" "n k"));

  it "should reconstruct a pair inside an inferred family" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      (* Reduced from agda-unimath's cones-over-cospan-diagrams. The
         expected type mentions t under equality. Both projections of t
         must be available to abstract it into D. *)
      let source witness fields target =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
Pair = Σ ℕ (λ _ → ℕ)
build : {D : ℕ → ℕ → Set} → D %s → Σ Pair (λ t → D %s)
build d = (0 , 1) , d

goal : Σ Pair (λ t → t ≡ %s)
goal = build refl

β : fst goal ≡ (0 , 1)
β = refl
|}
          witness fields target
      in
      let forward = source "0 1" "(fst t) (snd t)" in
      accepts ~options (forward "(0 , 1)");
      accepts ~options (source "1 0" "(snd t) (fst t)" "(0 , 1)");
      rejects ~options (forward "(1 , 0)") "!=<";
      rejects ~options
        (source "0 0" "(fst t) (fst t)" "(0 , 1)")
        "unsolved metavariable");

  it "should keep projections from different pairs separate" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source owner =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
Pair = Σ ℕ (λ _ → ℕ)
data Tag (A : Set) : Set where
  ok : Tag A
build : {D : ℕ → ℕ → Set} →
        Tag (Σ Pair (λ s → Σ Pair (λ t → D (fst t) (snd %s))))
build = ok
goal : Tag (Σ Pair (λ s → Σ Pair (λ t → t ≡ t)))
goal = build
|}
          owner
      in
      accepts ~options (source "t");
      rejects ~options (source "s") "unsolved metavariable");

  it "should reconstruct the argument of a family under nested pairs" (fun () ->
      (* The outer family uses Q t k. The variable k is bound under
         the first pair. The inner application must infer a second family. *)
      accepts ~options:"{-# OPTIONS --safe --without-K #-}\n"
        {|
open import Agda.Builtin.Sigma
data Tag (X : Set) : Set where
  ok : Tag X

T : {A : Set} → (A → Set) → Set
T {A} P = Tag (Σ A P)

build : {A : Set} {B C : A → Set} {D : (x : A) → B x → C x → Set}
  → T C → (t : Σ A C) → T (λ y → D (fst t) y (snd t))
  → T {Σ A B} (λ t → Σ (C (fst t)) (D (fst t) (snd t)))
build _ _ _ = ok

Pair = Σ ℕ (λ _ → ℕ)
Triple = Σ ℕ (λ _ → Pair)
goal : (Q : (t : Triple) → zero ≡ fst t → zero ≡ fst (snd t) → Set) →
       T {Triple} (λ t → Σ (zero ≡ fst t) (λ k → Σ (zero ≡ fst (snd t)) (Q t k)))
goal Q =
  build {C = λ n → zero ≡ n} ok (zero , refl)
    (build {C = λ n → zero ≡ n} ok (zero , refl) ok)
|});

  it "should reconstruct a pair under a function type with retained projections"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --without-K --lossy-unification #-}\n"
      in
      let source fields =
        {|
open import Agda.Builtin.Sigma using (Σ; fst; snd)
Pair = Σ ℕ (λ _ → ℕ)
data Tag (X : Set) : Set where
  ok : Tag X
build : {D : ℕ → ℕ → ℕ → Set} →
  Tag (Σ Pair (λ s → Σ Pair (λ t → Σ ℕ (D |}
        ^ fields
        ^ {|))))
build = ok
goal : (Q : Pair → ℕ → ℕ → Set) →
  Tag (Σ Pair (λ s → Σ Pair (λ t → Σ ℕ (λ k → (n : ℕ) → Q t k n))))
goal Q = build
|}
      in
      accepts ~options (source "(fst t) (snd t)");
      accepts ~options (source "(snd t) (fst t)");
      rejects ~options (source "(fst t) (fst t)") "unsolved metavariable";
      rejects ~options (source "(fst t) (snd s)") "unsolved metavariable");
  it "should recover the declared faces of a copattern path without eta"
    (fun () ->
      let source kind field side =
        {|{-# OPTIONS --safe --cubical #-}
module test where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; i0; i1; Partial; primIMax; primINeg)
open import Agda.Builtin.Nat using (Nat)
record R : Set where
  no-eta-equality
  constructor wrap
  field out : Nat
open R using (out)
same : (a : R) → |}
        ^ kind ^ "\nout (same a i) = " ^ field
        ^ {|
p : (a : R) (i : I) → Partial (primIMax i (primINeg i)) R
p a i = λ { (i = i0) → a ; (i = i1) → |}
        ^ side
        ^ {| }
test : (a : R) (i : I) (P : Partial (primIMax i (primINeg i)) R → Set) →
       P (λ _ → same a i) → P (p a i)
test a i P x = x
|}
      in
      accepts ~bare:true (source "a ≡ a" "out a" "a");
      let distinct = source "a ≡ wrap (out a)" "out a" in
      accepts ~bare:true (distinct "wrap (out a)");
      rejects ~bare:true (distinct "a") "!=<";
      rejects ~bare:true (source "I → R" "out a" "a") "!=<";
      rejects ~bare:true (source "a ≡ a" "out a" "wrap (out a)") "!=<";
      rejects ~bare:true (source "a ≡ a" "0" "a") "at the endpoint i0");
  it "should compare a transport awaiting its element at a fresh argument"
    (fun () ->
      let source body =
        {|{-# OPTIONS --safe --cubical #-}
module test where
open import Agda.Primitive.Cubical using (I; i0; i1; primTransp)
module _ (T : I → Set) (z : T i1) (P : (T i0 → T i1) → Set) where
  tr : T i0 → T i1
  tr x = |}
        ^ body ^ {|
  test : P tr → P (primTransp T i0)
  test x = x
|}
      in
      accepts ~bare:true (source "primTransp T i0 x");
      rejects ~bare:true (source "z") "!=<");
  it "should invert both fields of a packed argument in projection order"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source ?(eta = "") ?(packed = "") fields =
        "record R : Set where\n" ^ eta
        ^ {|  constructor pair
  field left right : ℕ
open R using (left; right)
record P : Set where
|}
        ^ packed
        ^ {|  constructor pack
  field f g : ℕ
pick : (to : R → P) (back : P → R) → ((x : R) → back (to x) ≡ x) → R
pick _ back _ = back (pack 2 3)
value : R → R
value y = pick (λ x → pack |}
        ^ fields ^ ") _ (λ x → refl)\n"
      in
      let check result =
        "β : (y : R) → value y ≡ pair " ^ result ^ "\nβ y = refl\n"
      in
      let direct = "(left x) (right x)" in
      accepts ~options (source direct ^ check "2 3");
      accepts ~options (source "(right x) (left x)" ^ check "3 2");
      rejects ~options (source direct ^ check "3 2") "!=<";
      let no_eta = "  no-eta-equality\n" in
      List.iter
        (fun body -> rejects ~options body "unsolved metavariable")
        [
          source "(left x) (left x)";
          source "(left x) (right y)";
          source ~eta:no_eta direct;
          source ~packed:no_eta direct;
        ]);
  it "should reconstruct a record from its only projection with eta" (fun () ->
      let use fields =
        "record R : Set where\n" ^ fields
        ^ {|
postulate
  use : (g : ℕ → R) → ((r : R) → g (R.key r) ≡ r) → ℕ
test : ℕ
test = use _ (λ _ → refl)
|}
      in
      accepts (use "  field key : ℕ");
      rejects (use "  no-eta-equality\n  field key : ℕ") "unsolved metavariable";
      rejects (use "  field key value : ℕ") "unsolved metavariable");
  it "should read a field that a match determined from its variable" (fun () ->
      (* [refl : fst x ≡ fst y] refines [y] to [(fst x , snd y)], where
         Agda eta-expands both variables and binds the second field of [y]
         on its own. The implicit arguments of [snd x] then stay solvable.
         Pinned Agda 2.8.0 accepts the module. *)
      accepts
        {|
open import Agda.Builtin.Sigma

module _ {S X : Set} where
  first : ∀ {x y : Σ S (λ _ → X)} → fst x ≡ fst y → X
  first {x} {y} refl = snd x

  second : ∀ {x y : Σ S (λ _ → X)} → fst x ≡ fst y → X
  second {x} {y} refl = snd y
|});

  it "should prune a fresh variable trapped under a neutral case split"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let prelude =
        {|open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
record U {a : Level} : Set a where
  constructor tt
data _⊕_ {a b : Level} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  l : A → A ⊕ B
  r : B → A ⊕ B
ap : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f refl = refl
unit : ∀ {a} (x y : U {a}) → x ≡ y
unit x y = refl
open import Agda.Builtin.Bool
|}
      in
      let source right =
        prelude
        ^ Printf.sprintf
            {|test : (v : Level) → U {v} ⊕ U {v}
test v = ψ true
 where
  φ : U ⊕ U → Bool
  φ (l x) = true
  φ (r x) = %s
  ψ : (p : Bool) → U ⊕ U
  ψ true = l tt
  ψ false = r tt
  ψφ : (z : U ⊕ U) → ψ (φ z) ≡ z
  ψφ (l x) = ap l (unit tt x)
  ψφ (r x) = ap r (unit tt x)
|}
            right
      in
      accepts ~bare:true ~options (source "false");
      rejects ~bare:true ~options (source "true") "!=<";
      rejects ~bare:true ~options
        (prelude
       ^ {|
test : (v : Level) → U {v}
test v = ψ true
 where
  φ : U → Bool
  φ x = true
  ψ : (p : Bool) → U
  ψ p = tt
  ψφ : (z : U) → ψ (φ z) ≡ z
  ψφ x = ap (λ z → z) (unit tt x)
|}
        )
        "unsolved metavariable");
  it "should infer an omitted domain in Setω from a signature or record value"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source rest =
        {|
open import Agda.Primitive using (Level; lsuc; Setω)
record R (l : Level) : Set (lsuc l) where
  field A : Set l
record E (r : (l : Level) → R l) : Set where
|}
        ^ rest
      in
      accepts ~options
        (source
           {|
test : ∀ {l r} → E r → R l
test {l} {r} _ = r l

record P : Setω where
  field T : (l : Level) → Set l
pack : ∀ t → P
pack t = record { T = t }
|});
      rejects ~options
        (source "small : Set₁\nsmall = ∀ r → E r")
        "Setω !=< Set₁";
      rejects ~options
        (source "record Small : Set₁ where\n  field f : ∀ r → E r")
        "Setω !=< Set";
      rejects ~options
        (source "test : ∀ {l} (r : Set) → E r → R l\ntest _ _ = _")
        "Set !=<";
      rejects ~options
        (source "test : ∀ {l r} → E r → R l\ntest {l} {r} _ = r")
        "!=< R";
      rejects ~options
        (source "test : ∀ {l r} → R l → R l\ntest x = x")
        "unsolved metavariable");
  it "should preserve a rigid level among open codomain levels" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      (* Reduced from agda-unimath's universal-property-truncation. The
         level of Pred h needs inference. A rigid occurrence of l in the
         domain of C still makes the enclosing product live in Setω. *)
      let source universe carrier =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; _⊔_; Setω)
open import Agda.Builtin.Sigma
Pred : {a b : Level} {A : Set a} {B : Set b} → (A → B) → Set (a ⊔ b)
Pred {A = A} {B} f = A → B

goal : %s
goal = {l : Level} (C : %s) → Σ (ℕ → C) (λ h → Pred h)
|}
          universe carrier
      in
      accepts ~options (source "Setω" "Set l");
      accepts ~options (source "Set₁" "Set");
      rejects ~options (source "Set₁" "Set l") "!=<";
      rejects ~options (source "Setω" "Set") "!=<");

  it "should infer a predicate universe from the sort of its domain" (fun () ->
      (* The argument domain is Nat → Set ?b. Its sort supplies lsuc ?b
         even while ?b itself is unknown. *)
      let source sort value =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ)

type : ∀ {a b} {A : Set a} → (A → Set b) → Set (a ⊔ b)
type {A = A} P = Σ A P

postulate
  is-initial : {b : Level} → (Nat → Set b) → Set b

initial : (b : Level) → %s
initial b = %s
|}
          sort value
      in
      let small = source "Set (lsuc b)" in
      accepts ~bare:true (small "type is-initial");
      accepts ~bare:true (small "type (λ X → is-initial X)");
      rejects ~bare:true (small "type (is-initial {lsuc b})") "!=<";
      rejects ~bare:true (small "type {A = Nat} is-initial") "!=<";
      rejects ~bare:true
        (source "Set b" "type is-initial")
        "unsolved metavariable";
      rejects ~bare:true (small "type _") "unsolved metavariable");

  it "should fix the level of a function type once its codomain is known"
    (fun () ->
      (* The type [B → A] of [_≡_] is solved while the universe of [A] is
         still open, so its sort can be read only after [!] puts [A] in
         [Set]. Agda compares the sort when it solves the type. Pinned Agda
         2.8.0 accepts both modules. *)
      accepts
        {|
postulate
  B : Set
  ! : {A : Set} → B → A

T : Set₁
T = ∀ {A} (f : B → A) → ! ≡ f
|};
      accepts
        {|
record IsInitial (B : Set) : Set₁ where
  field
    ! : {A : Set} → B → A
    !-unique : ∀ {A} (f : B → A) → ! ≡ f
|});

  it "should compare calls of a function declared ahead of its clauses"
    (fun () ->
      (* Agda 2.8.0 does not wait for [Coeff]'s clauses to solve [i]. *)
      accepts
        {|
data Flat : ℕ → Set
Coeff : ℕ → Set
Normalised : ∀ {i} → List (Coeff i) → Set

data Flat where
  K : Flat zero
  S : ∀ {n} (xs : List (Coeff n)) {xn : Normalised xs} → Flat (suc n)

Coeff n = Flat n

Normalised _ = ℕ
|};
      (* Nor does it wait to find that the arguments differ. *)
      rejects
        {|
F : ℕ → Set

postulate x : F (suc zero)

G : F zero → Set
G y = ℕ

z : Set
z = G x

F n = ℕ
|}
        "F 1 !=< F 0";
      (* A call stuck on another function's missing clauses is neutral
         too: [fresh _ (fromList rs)] and [fresh r (fromList rs)] agree
         when their arguments do, as in Data.List.Fresh. The first argument
         of [fresh] is compared only when a clause uses it. *)
      let fresh result =
        {|
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

data ⊤ : Set where
  tt : ⊤

module _ (A : Set) (R : A → A → Set) where
  data Fresh : Set
  fresh : A → Fresh → Set

  data Fresh where
    [] : Fresh
    cons : (x : A) (xs : Fresh) → fresh x xs → Fresh

  fresh a [] = ⊤
  fresh a (cons x xs _) = |}
        ^ result
        ^ {|

  fromList : List A → Fresh

  postulate
    fromList-# : (x : A) (xs : List A) → fresh x (fromList xs)

  fromList [] = []
  fromList (r ∷ rs) = cons _ (fromList rs) (fromList-# r rs)
|}
      in
      accepts (fresh "R a x × fresh a xs");
      rejects (fresh "fresh a xs") "unsolved metavariable");

  it "should preserve argument polarity through a function type alias"
    (fun () ->
      let example arrow body argument =
        {|
data Unit : Set where
  tt : Unit

postulate A B : Set

Drop : Set → Set₁
Drop _ = Set

Arrow : Set₁
Arrow = |}
        ^ arrow ^ {|

Family : Unit → Arrow
Family tt X = |} ^ body
        ^ {|

postulate
  u : Unit
  f : (Z : Set) → Family u Z

v : Family u B
v = f |}
        ^ argument ^ "\n"
      in
      let simple = example "Set → Set" in
      rejects ~bare:true (simple "A" "_") "unsolved metavariable";
      accepts ~bare:true (simple "A" "A");
      accepts ~bare:true (simple "X" "_");
      (* The result mentions X even though Drop X reduces to Set. *)
      rejects ~bare:true (example "(X : Set) → Drop X" "A" "A") "!=<");

  it "should infer a witness used by an empty eta-record split" (fun () ->
      let example impossible clause =
        {|
data Empty : Set where

record Unit : Set where
  constructor unit

record Hidden (A : Set) : Set where
  constructor hide
  field .witness : A

data Decision : Set where
  no yes : Decision

choose : Bool → Decision
choose true = yes
choose false = no

Witness : Decision → Set
Witness no = Hidden |}
        ^ impossible
        ^ {|
Witness yes = Unit

number : {d : Decision} → Witness d → ℕ
number {no} |}
        ^ clause
        ^ {|
number {yes} _ = zero

index : (b : Bool) → {w : Witness (choose b)} → ℕ
index b {w} = number {d = choose b} w

data Trace : ℕ → Set where
  known : (n : ℕ) → Trace n

test : (b : Bool) {w : Witness (choose b)} → Trace (index b)
test b {w} = known (number {d = choose b} w)
|}
      in
      accepts (example "Empty" "()");
      rejects (example "Unit" "(hide _) = suc zero") "unsolved metavariable");
  it "should skip the arguments a recursive call only passes on" (fun () ->
      (* Upstream's polarity: [go]'s where-module parameters reach it only
         through its own recursive call, so they are nonvariant and the
         two stuck calls agree. *)
      accepts
        {|
data Fin : ℕ → Set where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)

data _≤′_ (m : ℕ) : ℕ → Set where
  ≤′-refl : m ≤′ m
  ≤′-step : ∀ {n} → m ≤′ n → m ≤′ suc n

space : ∀ {n} → Fin n → ℕ
space f = suc (go f)
  where
  go : ∀ {n} → Fin n → ℕ
  go {suc n} zero = n
  go (suc x) = go x

space≤′n : ∀ {n} (x : Fin n) → space x ≤′ n
space≤′n zero = ≤′-refl
space≤′n (suc x) = ≤′-step (space≤′n x)
|};
      (* Nothing then determines the skipped argument. *)
      rejects
        {|
f : ℕ → ℕ → ℕ
f zero m = zero
f (suc n) m = f n m

postulate
  k : ℕ
  P : ℕ → Set
  g : ∀ n m → P (f n m)

h : ∀ n → P (f n k)
h n = g n _
|}
        "unsolved metavariable");

  it "should compare a stuck call with one blocked on a metavariable" (fun () ->
      (* Every clause of [F] returns a known head or a bare pattern
         variable, so Agda 2.8.0 inverts it and compares the arguments. *)
      let family body =
        {|
F : ℕ → Set₁ → Set₁
F zero b = b
F (suc n) b = |} ^ body
        ^ {|

postulate g : ∀ n → F n Set → Set

h : ∀ {n} → F n Set → Set
h = g _
|}
      in
      accepts (family "ℕ → F n b");
      (* A clause that returns another stuck call hides its head. *)
      rejects (family "F n b") "unsolved metavariable";
      (* The argument a clause returns must have a head of its own that is
         not the same function: [select c r] could reduce to either side. *)
      let selection argument other =
        {|
data Choice : Set where chosen : Choice

select : Choice → Set → Set
select chosen r = r

postulate
  c : Choice
  r : Set
  g : (h : Choice) → select h |}
        ^ argument ^ {| → Set

f : |} ^ other ^ {| → Set
f = g _
|}
      in
      accepts (selection "r" "select c r");
      rejects
        (selection "(select c r)" "select c (select c r)")
        "unsolved metavariable");
  it "should recognize a constructor passed through an application alias"
    (fun () ->
      let setup =
        {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

data Tree : Set where
  tree : Nat → Tree

apply : {A B : Set} → (A → B) → A → B
apply f x = f x

via : {A B : Set} → (A → B) → A → B
via = apply
|}
      in
      let goal fn argument =
        setup ^ {|
insert : Tree → Tree
insert (tree n) = |} ^ fn
        ^ {| tree (suc n)

witness : {t : Tree} → insert t ≡ insert t
witness = refl

test : (s : Tree) → insert s ≡ insert s
test s = witness|}
        ^ argument ^ "\n"
      in
      accepts ~bare:true (goal "apply" "");
      accepts ~bare:true (goal "via" "");
      rejects ~bare:true (goal "via" " {tree zero}") "!=<";
      rejects ~bare:true
        (setup
       ^ {|
insert : (Tree → Tree) → Tree → Tree
insert f (tree n) = via f (tree n)

witness : {f : Tree → Tree} {t : Tree} → insert f t ≡ insert f t
witness = refl

test : (f : Tree → Tree) (s : Tree) → insert f s ≡ insert f s
test f s = witness {f}
|}
        )
        "unsolved metavariable");

  (* The conformance programs of record 0525. Pinned Agda 2.8.0 gives the
     same answer to each. *)
  it "should invert a blocked call only through its single candidate clause"
    (fun () ->
      let three =
        "data Three : Set where a b c : Three\n\n\
         f : ℕ → Three\n\
         f zero = a\n\
         f (suc n) = b\n\n\
         two : ℕ → Three\n\
         two zero = a\n\
         two (suc n) = two n\n\n\
         h : ℕ → Three\n\
         h zero = a\n\
         h (suc n) = two n\n"
      in
      let goal type_ = three ^ "x : " ^ type_ ^ "\nx = refl\n" in
      accepts (goal "f _ ≡ a");
      (* The successor clause is the candidate, and [n] stays free. *)
      rejects (goal "f _ ≡ b") "unsolved metavariable";
      (* Both clauses can return [a]: the recursive one has an unknown head. *)
      rejects (goal "two _ ≡ a") "unsolved metavariable";
      rejects (goal "h _ ≡ a") "unsolved metavariable";
      rejects (goal "f _ ≡ c") "!=<";
      (* The unknown clause is the only candidate. It unfolds to [two _n],
         which waits for [_n]. *)
      rejects (goal "h _ ≡ b") "unsolved metavariable";
      (* A single-clause function is unfolded, as upstream's [reduceHead]
         does, so [k n] has the head [c]. *)
      rejects
        (three
       ^ "k : ℕ → Three\n\
          k _ = c\n\n\
          g : ℕ → Three\n\
          g zero = a\n\
          g (suc n) = k n\n\n\
          x : g _ ≡ b\n\
          x = refl\n")
        "!=<";
      accepts
        (three
       ^ "k : ℕ → Three\n\
          k _ = c\n\n\
          g : ℕ → Three\n\
          g zero = a\n\
          g (suc n) = k n\n\n\
          x : g _ ≡ a\n\
          x = refl\n"));
  it "should fix a constructor's index argument when it inverts a clause"
    (fun () ->
      (* Upstream's clause has a dot pattern for [n] in [suc {n} zero], so
         inverting [g] through its second clause leaves nothing unknown.
         Pinned Agda 2.8.0 accepts. *)
      let fin =
        {|
data Fin : ℕ → Set where
  fzero : {n : ℕ} → Fin (suc n)
  fsuc  : {n : ℕ} → Fin n → Fin (suc n)

data Two : Set where
  a b : Two

g : Fin 2 → Two
g fzero = a
g (fsuc fzero) = b
|}
      in
      accepts (fin ^ "x : g _ ≡ b\nx = refl\n");
      accepts (fin ^ "y : g _ ≡ a\ny = refl\n");
      (* A field that the type leaves open stays unknown. *)
      rejects
        (fin
       ^ {|
h : ℕ → Fin 2 → Two
h zero _ = a
h (suc n) _ = b

z : h _ fzero ≡ b
z = refl
|}
        )
        "unsolved metavariable");
  it "should retry projected occurrences once a later argument fixes the record"
    (fun () ->
      let pair =
        {|
record Pair : Set where
  no-eta-equality
  pattern
  constructor pair
  field
    first : ℕ
    second : ℕ
open Pair
|}
      in
      let retry left right =
        pair ^ "postulate use : {r : Pair} → " ^ left ^ " → r ≡ " ^ right
        ^ " → Bool\nresult : Bool\nresult = use refl refl\n"
      in
      accepts (retry "pair 1 (second r) ≡ r" "pair 1 2");
      accepts (retry "r ≡ pair 1 (second r)" "pair 1 2");
      rejects (retry "pair 1 (second r) ≡ r" "pair 0 2") "!=<";
      rejects (retry "pair 1 (suc (second r)) ≡ r" "pair 1 2") "!=<";
      rejects
        (pair
       ^ "postulate use : {r : Pair} → pair 1 (second r) ≡ r → Bool\n\
          bad : Bool\n\
          bad = use refl\n")
        "unsolved metavariable";
      rejects
        (pair
       ^ "bad : (r : Pair) → pair (first r) (second r) ≡ r\nbad r = refl\n")
        "!=<");
  it "should retry a projection even when the field is applied" (fun () ->
      let use body =
        {|
record Box : Set where
  no-eta-equality
  pattern
  constructor box
  field read : ℕ → ℕ
open Box
postulate use : {r : Box} → box (λ n → |}
        ^ body
        ^ ") ≡ r → r ≡ box suc → Bool\nresult : Bool\nresult = use refl refl\n"
      in
      accepts (use "read r n");
      rejects (use "suc (read r n)") "!=<");
  it "should restrict an inferred function under a map stuck on a variable"
    (fun () ->
      let mapped =
        {|map : (ℕ → ℕ) → List ℕ → List ℕ
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
h : List ℕ → List ℕ
h [] = []
h (x ∷ xs) = h xs
postulate
  P : List ℕ → Set
  test : {ys : List ℕ} → ((i : ℕ) → P ys) → P (h ys)
  mapped : {f : ℕ → ℕ} → (xs : List ℕ) → P (map f xs)
ok : (xs : List ℕ) → P (h (map suc xs))
|}
      in
      accepts (mapped ^ "ok xs = test (λ i → mapped xs)\n");
      rejects
        (mapped ^ "ok xs = test (λ i → mapped {λ _ → i} xs)\n")
        "unsolved metavariable";
      rejects (mapped ^ "ok xs = test (λ i → mapped {λ _ → 0} xs)\n") "!=<");
  it "should let an occurrence under a stuck call or a metavariable wait"
    (fun () ->
      (* Upstream's occurs check fails only for a strongly rigid occurrence.
         Pinned Agda 2.8.0 accepts [r] and [Indiscrete], and reports the
         metavariable of [q] as unsolved. *)
      let stuck =
        {|
f : ℕ → ℕ
f zero = zero
f (suc n) = n

p : {x : ℕ} → x ≡ f x → x ≡ zero → ℕ
p _ _ = 0
|}
      in
      accepts (stuck ^ "r : ℕ\nr = p refl refl\n");
      rejects (stuck ^ "q : _ ≡ zero → ℕ\nq = p refl\n") "unsolved metavariable";
      accepts
        {|
open import Agda.Builtin.Unit using (⊤)

record Lift (A : Set) : Set where
  constructor lift
  field lower : A

record Category (Obj : Set) : Set₁ where
  field
    _⇒_       : Obj → Obj → Set
    id        : ∀ {a} → a ⇒ a
    _∘_       : ∀ {a b c} → b ⇒ c → a ⇒ b → a ⇒ c
    identity² : ∀ {a} → (id {a} ∘ id) ≡ id

Indiscrete : (A : Set) → Category A
Indiscrete A = record
  { _⇒_       = λ _ _ → Lift ⊤
  ; id        = _
  ; _∘_       = _
  ; identity² = refl
  }
|};
      rejects "s : {x : ℕ} → x ≡ suc x → ℕ\ns _ = 0\n\nt : ℕ\nt = s refl\n"
        "!=<");
  it "should rule out an instance that makes a postponed equation fail"
    (fun () ->
      (* [_%_] reduces to [mod-helper], so [?m % ?o = o % (p * m)] waits.
         As upstream's [checkCandidateForMeta], each candidate for the
         irrelevant [NonZero ?o] retries it, which rules out
         [NonZero (p * m)]. *)
      accepts
        {|
open import Agda.Builtin.Unit using (⊤)

T : Bool → Set
T true = ⊤
T false = ⊥

not-zero : ℕ → Bool
not-zero zero = false
not-zero (suc _) = true

record NonZero (n : ℕ) : Set where
  field nonZero : T (not-zero n)

instance
  suc-nonzero : ∀ {n} → NonZero (suc n)
  suc-nonzero = _

infixl 7 _%_
_%_ : (dividend divisor : ℕ) .{{_ : NonZero divisor}} → ℕ
m % suc n = m + n

postulate
  lemma : ∀ m n .{{_ : NonZero n}} → m % n ≡ m * n
  %-congˡ : ∀ {m n o} .{{_ : NonZero o}} → m ≡ n → m % o ≡ n % o

test : ∀ m p o .{{_ : NonZero m}} .{{_ : NonZero (p * m)}} →
       o % (p * m) % m ≡ o * (p * m) % m
test m p o = %-congˡ (lemma o (p * m))
|});

  it "should infer the unique enum argument from a blocked type" (fun () ->
      let declarations =
        {|
data Choice : Set where first second third : Choice

Result : ℕ → Choice → ℕ → Set
Result _ first _ = ℕ
Result _ second _ = Bool
|}
      in
      let definition =
        {|
pass : ∀ {t} → Result 0 t 0 → Result 0 t 0
pass x = x

checked : ℕ → ℕ
checked = pass
|}
      in
      accepts (declarations ^ "Result _ third _ = ℕ → ℕ\n" ^ definition);
      rejects
        (declarations ^ "Result _ third _ = ℕ\n" ^ definition)
        "unsolved metavariable");
  let nominal_family =
    {|
data Kind : Set where first second : Kind
data Flag : Set where on off : Flag
data Selected : Set where selected : Selected
data Unselected : Set where unselected : Unselected
data Impossible : Set where impossible : Impossible

Pick : Flag → Set
Pick on = Selected
Pick off = Unselected

data Front (A : Set) : Set where front : Front A
data Back (A : Set) : Set where back : Back A
|}
  in
  it "should infer a unique datatype head before comparing its arguments"
    (fun () ->
      let source =
        nominal_family
        ^ {|
Shape : Kind → Set → Set
Shape first A = Front A
Shape second A = Back A

make : {k : Kind} {f : Flag} → Shape k (Pick f)
make {first} = front
make {second} = back

inferred : Front Selected
inferred = make

other : Back Unselected
other = make

explicit : Front Selected
explicit = make {first} {on}
|}
      in
      accepts source;
      rejects
        (source ^ "invalid : Front Impossible\ninvalid = make\n")
        (* Pinned Agda 2.8.0 inverts [Shape] and reports
           [Pick _f != Impossible]. *)
        "!=<");
  it "should leave two inputs with the same datatype head ambiguous" (fun () ->
      rejects
        (nominal_family
       ^ {|
Shape : Kind → Set → Set
Shape first A = Front A
Shape second A = Front A

make : {k : Kind} {f : Flag} → Shape k (Pick f)
make {first} = front
make {second} = front

ambiguous : Front Selected
ambiguous = make
|}
        )
        "unsolved metavariable");
  it
    "should keep an input whose datatype head still depends on another argument"
    (fun () ->
      rejects
        (nominal_family
       ^ {|
Other : Flag → Set
Other on = Front Selected
Other off = Back Unselected

Shape : Kind → Flag → Set
Shape first f = Front (Pick f)
Shape second f = Other f

make : {k : Kind} {f : Flag} → Shape k f
make {first} = front
make {second} {on} = front
make {second} {off} = back

ambiguous : Front Selected
ambiguous = make
|}
        )
        "unsolved metavariable");
  it "should not try each input of a family whose clauses share a head"
    (fun () ->
      (* Only [first] fits, but both clauses return [Tag], so pinned
         Agda 2.8.0 leaves [Result _c _A =< Tag One Two] blocked on [_c]. *)
      rejects
        {|
data Choice : Set where first second : Choice
data One : Set where one : One
data Two : Set where two : Two
data Tag (A B : Set) : Set where tag : Tag A B

Result : Choice → Set → Set
Result first A = Tag A One
Result second A = Tag One A

make : {c : Choice} {A : Set} → Result c A
make {first} = tag
make {second} = tag

checked : Tag One Two
checked = make
|}
        "unsolved metavariable");
  it "should infer an enum input through a checked map" (fun () ->
      let declarations =
        {|
data Code : Set where nat flag : Code
data Choice : Set where one two : Choice

Result : Code → Set
Result nat = ℕ
Result flag = Bool

as-code : Choice → Code
as-code one = nat
|}
      in
      let use =
        {|
pass : ∀ {c} → Result (as-code c) → Result (as-code c)
pass x = x

checked : ℕ → ℕ
checked = pass
|}
      in
      accepts (declarations ^ "as-code two = flag\n" ^ use);
      rejects
        (declarations ^ "as-code two = nat\n" ^ use)
        "unsolved metavariable");
  it "should infer the suffix of a blocked recursive witness from its arguments"
    (fun () ->
      (* While [find] has no clauses, both [append] calls are stuck on them
         and compared by their arguments, as upstream's [compareElims]
         ([0597]). The suffix is used, so the two suffixes are equated. *)
      let witness append_cases =
        {|
open import Agda.Builtin.Sigma using (Σ; _,_)

append : List Bool → List Bool → List Bool
|}
        ^ append_cases
        ^ {|
data Pointwise : List Bool → List Bool → Set where
  empty : Pointwise [] []
  step : ∀ {x y xs ys} → x ≡ y → Pointwise xs ys → Pointwise (x ∷ xs) (y ∷ ys)

data Inside : List Bool → Set where
  here : Inside (true ∷ [])
  there : ∀ {x xs} → Inside xs → Inside (x ∷ xs)

Witness : List Bool → Set
Witness source = Σ (List Bool) λ before → Σ (List Bool) λ after →
                 Σ Bool λ selected → Pointwise source (append before (selected ∷ after))

find : ∀ {xs} → Inside xs → Witness xs
find here = [] , [] , true , step refl empty
find (there {x} inside) =
  let before , _ , _ , proof = find inside
  in x ∷ before , _ , _ , step refl proof
|}
      in
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options
        (witness "append [] ys = ys\nappend (x ∷ xs) ys = x ∷ append xs ys\n");
      rejects ~options
        (witness
           "append [] ys = true ∷ []\nappend (x ∷ xs) ys = x ∷ append xs ys\n")
        "unsolved metavariable";
      rejects ~options
        (witness "append [] ys = ys\nappend (x ∷ xs) ys = x ∷ append ys xs\n")
        "unsolved metavariable";
      (* Each cons clause that does not copy the head onto the recursive
         append is refused, as Agda 2.8.0 refuses it. *)
      List.iter
        (fun cons ->
          rejects ~options
            (witness ("append [] ys = ys\nappend (x ∷ xs) ys = " ^ cons ^ "\n"))
            "")
        [ "x ∷ append xs xs"; "true ∷ append xs ys"; "append xs ys"; "x ∷ ys" ];
      (* Nothing depends on the order in which the list type declares its
         constructors. *)
      accepts ~options
        {|
open import Agda.Builtin.Sigma using (Σ; _,_)

data L : Set where
  _∷'_ : Bool → L → L
  nil : L

append : L → L → L
append nil ys = ys
append (x ∷' xs) ys = x ∷' append xs ys

data Pointwise : L → L → Set where
  empty : Pointwise nil nil
  step : ∀ {x y xs ys} → x ≡ y → Pointwise xs ys → Pointwise (x ∷' xs) (y ∷' ys)

data Inside : L → Set where
  here : Inside (true ∷' nil)
  there : ∀ {x xs} → Inside xs → Inside (x ∷' xs)

Witness : L → Set
Witness source = Σ L λ before → Σ L λ after →
                 Σ Bool λ selected → Pointwise source (append before (selected ∷' after))

find : ∀ {xs} → Inside xs → Witness xs
find here = nil , nil , true , step refl empty
find (there {x} inside) =
  let before , _ , _ , proof = find inside
  in x ∷' before , _ , _ , step refl proof
|});
  it "should infer parameter scope through nested datatypes" (fun () ->
      accepts
        {|
data Box (A : Set) : Set where box : A → Box A

wrap : ∀ {A : Set} → Box (Box A) → Box (Box A)
wrap v = v

read : Box (Box ℕ) → ℕ
read x = value x refl
  where
  value : ∀ v → wrap v ≡ v → ℕ
  value (box (box n)) proof = n

checked : read (box (box 7)) ≡ 7
checked = refl
|});
  it "should allow a signature's level to depend on a data index" (fun () ->
      let family =
        {|
open import Agda.Primitive using (Level; lsuc; lzero)

level : ℕ → Level
level zero = lzero
level (suc n) = lsuc (level n)

Family : (n : ℕ) → Set _
Family n = Set (level n)
|}
      in
      accepts (family ^ "at-one : Family 1\nat-one = Set\n");
      rejects
        (family ^ "bad : Set₁\nbad = (n : ℕ) → Family n\n")
        "Setω !=< Set₁");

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
      rejects (pick "(x : ℕ)" "ℕ → ℕ → ℕ" "F x x ≡ x") "unsolved");
  it "should type the variables of an inverted clause" (fun () ->
      (* As [Relation.Nary.∃⟨_⟩]: [Arrows _n _as (Set _r)] is inverted
         through its [suc] clause twice and its [zero] clause once. The
         clause's pattern variables become the fields of [_as], whose types
         come from [Sets]: the last is the unit [Lift] and the levels of
         the others are those of [A] and [B]. [⨆ _n _ls = lzero] is a
         blocked call compared with zero and is inverted too. *)
      let definitions =
        {|
open import Agda.Primitive
open import Agda.Builtin.Unit renaming (⊤ to ⊤₀)
open import Agda.Builtin.Sigma

|}
        ^ {|record Lift {a} ℓ (A : Set a) : Set (a ⊔ ℓ) where
  constructor lift
  field lower : A

⊤ : {ℓ : Level} → Set ℓ
⊤ {ℓ} = Lift ℓ ⊤₀

_×_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)

Levels : ℕ → Set
Levels zero = ⊤
Levels (suc n) = Level × Levels n

⨆ : ∀ n → Levels n → Level
⨆ zero _ = lzero
⨆ (suc n) (l , ls) = l ⊔ ⨆ n ls

Sets : ∀ n (ls : Levels n) → Set (lsuc (⨆ n ls))
Sets zero _ = ⊤
Sets (suc n) (l , ls) = Set l × Sets n ls

Arrows : ∀ n {r ls} → Sets n ls → Set r → Set (r ⊔ ⨆ n ls)
Arrows zero _ b = b
Arrows (suc n) (a , as) b = a → Arrows n as b

_⇉_ : ∀ {n ls r} → Sets n ls → Set r → Set (r ⊔ (⨆ n ls))
_⇉_ = Arrows _

Satisfiable : ∀ {i l} {I : Set i} → (I → Set l) → Set (i ⊔ l)
Satisfiable {I = I} P = Σ I P

quantₙ : ∀ {r} → (∀ {i l} {I : Set i} → (I → Set l) → Set (i ⊔ l)) →
         ∀ n {ls} {as : Sets n ls} →
         Arrows n as (Set r) → Set (r ⊔ (⨆ n ls))
quantₙ Q zero     f = f
quantₙ Q (suc n)  f = Q (λ x → quantₙ Q n (f x))

∃⟨_⟩ : ∀ {n ls r} {as : Sets n ls} → as ⇉ Set r → Set (r ⊔ (⨆ n ls))
∃⟨_⟩ = quantₙ Satisfiable _

|}
      in
      accepts
        (definitions
       ^ {|postulate
  A : Set
  R : A → A → Set

T : Set
T = ∃⟨ R ⟩

module _ {a} {B : Set a} (S : B → B → Set) where
  U : Set a
  U = ∃⟨ S ⟩
|}
        );
      rejects
        (definitions
       ^ "postulate\n  A : Set\n  P : A → A\n\nT : Set\nT = ∃⟨ P ⟩\n")
        "!=<");
  it "should compare an inverted field with an outer variable's type" (fun () ->
      (* As [Data.List.Fresh]'s [∀[ R ⇒ S on f ]]: inverting [Arrows]
         solves a field of [_as] under the binder [x] with the metavariable
         of the generalized [R.A], made outside it. Its type [Set R.a]
         fixes the level field of [_ls]. *)
      let definitions =
        {|
open import Agda.Primitive
open import Agda.Builtin.Sigma

record ⊤ {ℓ : Level} : Set ℓ where
  constructor tt

_×_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)

Levels : ℕ → Set
Levels zero = ⊤
Levels (suc n) = Level × Levels n

⨆ : ∀ n → Levels n → Level
⨆ zero _ = lzero
⨆ (suc n) (l , ls) = l ⊔ ⨆ n ls

Sets : ∀ n (ls : Levels n) → Set (lsuc (⨆ n ls))
Sets zero _ = ⊤
Sets (suc n) (l , ls) = Set l × Sets n ls

Arrows : ∀ n {r ls} → Sets n ls → Set r → Set (r ⊔ ⨆ n ls)
Arrows zero _ b = b
Arrows (suc n) (a , as) b = a → Arrows n as b

postulate
  ∀[_] : ∀ {n ls r} {as : Sets n ls} → Arrows n as (Set r) →
         Set (lsuc r ⊔ ⨆ n ls)

Rel : ∀ {a} → Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Rel A ℓ = A → A → Set ℓ

|}
      in
      accepts
        (definitions
       ^ {|private
  variable
    a r : Level
    A : Set a
    R : Rel A r

h : (x : A) → ∀[ R ] → Set
h x all = ⊤

module _ (x : A) (all : ∀[ R ]) where
  g : Set
  g = ⊤
|}
        );
      rejects
        (definitions
       ^ "postulate\n\
         \  N : Set\n\n\
          private\n\
         \  variable\n\
         \    A : Set\n\
         \    P : A → N\n\n\
          h : (x : A) → ∀[ P ] → Set\n\
          h x all = ⊤\n")
        "!=<");
  it "should check a definition again once a later use solves its signature"
    (fun () ->
      (* As [Reflection.AST.Term.lit-injective]: [lit] is an overloaded
         constructor, so the signature leaves the type of [x] and both sides
         open, and matching [refl] is stuck. Upstream postpones checking the
         definition. The forward declared [_≟_] keeps the mutual block open
         until its clause uses [lit-injective] at [Lit], and the definition
         is then checked. Without that block, or without such a use before
         it ends, the definition stays stuck. *)
      let prefix =
        {|
data Lit : Set where
  nat : ℕ → Lit

data Sort : Set where
  lit : ℕ → Sort

data Term : Set where
  lit : Lit → Term
  sort : Sort → Term

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → ℕ) → Dec A

map′ : {A B : Set} → (A → B) → (B → A) → Dec A → Dec B
map′ f g (yes a) = yes (f a)
map′ f g (no h) = no (λ b → h (g b))

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

postulate _≟-Lit_ : (l l′ : Lit) → Dec (l ≡ l′)
|}
      and injective =
        {|
lit-injective : ∀ {x y} → lit x ≡ lit y → x ≡ y
lit-injective refl = refl
|}
      and decide =
        {|
lit l ≟ lit l′ = map′ (cong lit) lit-injective (l ≟-Lit l′)
_ ≟ _ = no (λ _ → 0)
|}
      and declaration = "\n_≟_ : (t u : Term) → Dec (t ≡ u)\n" in
      accepts (prefix ^ declaration ^ injective ^ decide);
      (* Another forward declaration keeps the block open after [_≟_]:
         the definition is checked once its signature is solved, and a
         declaration that solves nothing leaves it waiting. *)
      accepts
        (prefix ^ declaration ^ "\nother : ℕ\n" ^ injective
       ^ "\nunrelated : ℕ\nunrelated = 0\n" ^ decide ^ "\nother = 1\n");
      List.iter
        (fun source -> rejects source "cannot decide whether the constructor")
        [
          prefix ^ injective ^ declaration ^ decide;
          (* The block ends without a use that solves the signature. *)
          prefix ^ declaration ^ injective
          ^ "\nlit l ≟ lit l′ = no (λ _ → 1)\n_ ≟ _ = no (λ _ → 0)\n";
          prefix ^ injective
          ^ "\n\
             use : (l l′ : Lit) → lit l ≡ lit l′ → l ≡ l′\n\
             use l l′ p = lit-injective p\n";
        ];
      (* The clauses are checked again in the scope they are written in:
         a name that is declared, or opened, later in the block stays out
         of them, as upstream rejects both with NotInScope. *)
      let stuck =
        {|
lit-injective : ∀ {x y} → lit x ≡ lit y → x ≡ y
lit-injective refl = later
|}
      and later = "later : {A : Set} {x : A} → x ≡ x\nlater = refl\n" in
      List.iter
        (fun source -> rejects source "not in scope: later")
        [
          prefix ^ declaration ^ stuck ^ later ^ decide;
          prefix
          ^ "\n\
             module M where\n\
            \  later : {A : Set} {x : A} → x ≡ x\n\
            \  later = refl\n" ^ declaration ^ stuck ^ "\nopen M\n" ^ decide;
        ]);
  it "should infer sibling projections through two motive arguments" (fun () ->
      let source eta left right =
        {|
open import Agda.Builtin.Nat
module M (R : Nat → Nat → Set) (choose : (n m : Nat) → R n m) where
  record Pair : Set where
|}
        ^ eta
        ^ {|
    field fst snd : Nat
  open Pair
  apply : {P : Nat → Nat → Set} → ((x y : Nat) → P x y) → (x y : Nat) → P x y
  apply f x y = f x y
  infer : (x y : Pair) → R (|}
        ^ left ^ ") (" ^ right
        ^ {|)
  infer x y = apply (λ _ _ → choose _ _) (snd x) (snd y)
|}
      in
      accepts (source "" "fst x" "fst y");
      accepts (source "" "fst y" "fst x");
      rejects (source "" "snd x" "fst y") "unsolved metavariable";
      rejects
        (source "    no-eta-equality" "fst x" "fst y")
        "unsolved metavariable");
  it "should prune only unused nested fields from a binary motive" (fun () ->
      let source eta left right =
        {|
open import Agda.Builtin.Nat
record Pair (A B : Set) : Set where
|}
        ^ eta
        ^ {|
  field fst : A
        snd : B
open Pair
module M (R : Nat → Nat → Set) (choose : (n m : Nat) → R n m) where
  apply : {P : Nat → Nat → Set} → ((x y : Nat) → P x y) → (x y : Nat) → P x y
  apply f x y = f x y
  D = Pair Nat (Pair Nat Nat)
  infer : (x y : D) → R (|}
        ^ left ^ " + fst y) (suc (" ^ right
        ^ {| (snd y)))
  infer x y = apply (λ _ _ → choose _ _) (snd (snd x)) (snd (snd y))
|}
      in
      accepts (source "" "fst x" "fst");
      rejects (source "" "snd (snd x)" "fst") "unsolved metavariable";
      rejects (source "" "fst x" "snd") "unsolved metavariable";
      rejects (source "  no-eta-equality" "fst x" "fst") "unsolved metavariable");
  it "should check nested field use on both sides of a function type" (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
Pair = Σ Set (λ _ → Σ Set (λ _ → Set))
module M (R : Set → Set) (choose : (A : Set) → R A) where
  apply : {P : Set → Set} → ((x : Set) → P x) → (x : Set) → P x
  apply f x = f x
  infer : (x : Pair) → R (|}
        ^ index ^ {|)
  infer x = apply (λ _ → choose _) (snd (snd x))
|}
      in
      accepts (source "fst x → Nat");
      accepts (source "Nat → fst (snd x)");
      rejects (source "snd (snd x) → Nat") "unsolved metavariable";
      rejects (source "Nat → snd (snd x)") "unsolved metavariable");
  it "should expand a projected record metavariable" (fun () ->
      (* After [Product 1], the last clause sees [n] as a successor, so
         [Sets n _ls] unfolds to the projections [_ls .fst] and
         [_ls .snd]. Comparing them expands [_ls] into a pair, and the
         level [⨆ n (_ls .snd)] waits until the pair is solved. *)
      accepts
        ({|
open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit renaming (⊤ to ⊤₀)
record ⊤ {ℓ} : Set ℓ where
  constructor tt
_×_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)
Levels : ℕ → Set
Levels zero = ⊤₀
Levels (suc n) = Level × Levels n
⨆ : ∀ n → Levels n → Level
⨆ zero _ = lzero
⨆ (suc n) (l , ls) = l ⊔ ⨆ n ls
Sets : ∀ n (ls : Levels n) → Set (lsuc (⨆ n ls))
Sets zero _ = ⊤
Sets (suc n) (l , ls) = Set l × Sets n ls
|}
       ^ {|
Product : ∀ n {ls} → Sets n ls → Set (⨆ n ls)
Product 0 _ = ⊤
Product 1 (a , _) = a
Product (suc n) (a , as) = a × Product n as
|}
        ));
  it "should expand a projected function into a record by its fields" (fun () ->
      (* The equivalence of [?D] is a function into a record. Comparing the
         products projects it under binders, and its fields solve once it
         is the record of field functions. *)
      let category =
        {|
record IsE {A : Set} (R : A → A → Set) : Set where
  field
    refl′ : ∀ {x} → R x x

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

record Cat : Set₁ where
  field
    Obj : Set
    Hom : Obj → Obj → Set
    Eq : ∀ {a b} → Hom a b → Hom a b → Set
    equiv : ∀ {a b} → IsE (Eq {a} {b})

Prod : Cat → Cat → Cat
Prod C D = record
  { Obj = Pair (Cat.Obj C) (Cat.Obj D)
  ; Hom = λ a b → Pair (Cat.Hom C (Pair.fst a) (Pair.fst b))
                       (Cat.Hom D (Pair.snd a) (Pair.snd b))
  ; Eq = λ f g → Pair (Cat.Eq C (Pair.fst f) (Pair.fst g))
                      (Cat.Eq D (Pair.snd f) (Pair.snd g))
  ; equiv = record
    { refl′ = IsE.refl′ (Cat.equiv C) , IsE.refl′ (Cat.equiv D) }
  }

record Fun (C D : Cat) : Set where
  field
    F₀ : Cat.Obj C → Cat.Obj D

pair : ∀ {C D₁ D₂} → Fun C D₁ → Fun C D₂ → Fun C (Prod D₁ D₂)
pair F G = record { F₀ = λ x → Fun.F₀ F x , Fun.F₀ G x }

idF : ∀ {C} → Fun C C
idF = record { F₀ = λ x → x }

const : ∀ {C D} → Cat.Obj D → Fun C D
const d = record { F₀ = λ _ → d }
|}
      in
      accepts
        (category
       ^ {|
constˡ : ∀ {C D} → Cat.Obj C → Fun D (Prod C D)
constˡ c = pair (const c) idF
|}
        );
      (* Nothing determines the first category here. *)
      rejects
        (category
       ^ {|
loose : ∀ {D} → Fun D (Prod _ D)
loose = pair (const _) idF
|})
        "unsolved");
  it "should apply a variable whose type waits on a non-pattern metavariable"
    (fun () ->
      (* Pinned Agda 2.8.0 accepts [fresh] and rejects the others. The type
         of [k] is a metavariable over [v] and [k]'s first argument, so
         [k (suc n)] has a type that cannot be solved until [Ran] fixes it. *)
      let code =
        {|
data Code : Set where
  out : ℕ → Code
record Ran (k : ℕ → ℕ → Code) (v : ℕ) : Set where
  field
    runs : k v v ≡ out v
|}
      in
      accepts
        (code
       ^ "fresh : ∀ v k n → k (suc n) n ≡ out n → Ran k v → Ran k v\n\
          fresh v k n eq r = r\n");
      (* Solved later to a type that is no function type, it is an error. *)
      rejects
        (code
       ^ "record Run (k : ℕ → Code) (v : ℕ) : Set where\n\
         \  field\n\
         \    runs : k v ≡ out v\n\
          wrong : ∀ v k n → k (suc n) n ≡ out n → Run k v → Run k v\n\
          wrong v k n eq r = r\n")
        "Code !=< Nat → Code";
      (* Never solved, it stays unsolved. *)
      rejects
        (code
       ^ "loose : ∀ v k n → k (suc n) n ≡ out (v + n) → ℕ\nloose v k n eq = n\n"
        )
        "unsolved";
      rejects "bad : (k : ℕ) → ℕ\nbad k = k 1\n"
        "Nat is not a function type, but it is applied");
  it "should wait for something else to give an applied variable its type"
    (fun () ->
      (* Pinned Agda 2.8.0 postpones [p n] until the type of [p] is known:
         it rejects a module where nothing else determines that type, with
         UnsolvedConstraints, and checks the waiting application once it
         is. A lambda refines its type to a function type at once. *)
      let code = "data P : Set where\n  a b : P\n" in
      List.iter
        (fun body -> rejects (code ^ body) "unsolved")
        [
          "f : ∀ (n : ℕ) p → p n ≡ a → ℕ\nf n p e = n\n";
          "f : ∀ p (n : ℕ) → p n ≡ a → ℕ\nf p n e = n\n";
          "f : ∀ (q : ℕ → P) p n → (∀ m → q m ≡ p m) → q n ≡ p n\n\
           f q p n r = r n\n";
        ];
      accepts
        (code
       ^ "f : ∀ p (n : ℕ) → p n ≡ a → (q : ℕ → P) → p ≡ q → ℕ\n\
          f p n e q r = n\n\
          g : ∀ (q : ℕ → P) p (n : ℕ) → p ≡ q → p n ≡ a → ℕ\n\
          g q p n r e = n\n\
          h : ∀ p → p ≡ (λ n → n) → p 0 ≡ 0 → ℕ\n\
          h p e e′ = 0\n");
      rejects
        (code
       ^ "f : ∀ p (n : ℕ) → p n ≡ a → (q : P) → p ≡ q → ℕ\nf p n e q r = n\n")
        "P !=< Nat → P";
      rejects
        (code
       ^ "f : ∀ p (n : ℕ) → p n ≡ a → (q : P → P) → p ≡ q → ℕ\n\
          f p n e q r = n\n")
        "P → P !=< Nat → P";
      (* The implicit argument of [_∘′_] is created where [k] and [m] are
         bound. Agda's occurs check prunes them from it when the type of
         [k] is solved with a function type over it. Pinned Agda 2.8.0
         accepts [f] and leaves that argument unsolved in [g]. *)
      let fold =
        {|
fold : {A : Set} → A → (A → A) → ℕ → A
fold z s zero = z
fold z s (suc n) = s (fold z s n)
_∘′_ : {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘′ g) x = f (g x)
|}
      in
      accepts
        (fold
       ^ "f : ∀ (z : ℕ) (s : ℕ → ℕ) {k} m → fold k (s ∘′_) m z ≡ z → ℕ\n\
          f z s m e = m\n");
      rejects
        (fold
       ^ "g : ∀ (z : ℕ) (s : ℕ → ℕ) {k} m → fold k (_∘′_ {B = ℕ} s) m ≡ k → ℕ\n\
          g z s m e = m\n")
        "unsolved")

(* Generated level equations and bounds compared with pinned Agda 2.8.0. *)
let () =
  describe "level differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let module Level = struct
    type t = Zero | Var of string | Suc of t | Max of t * t
  end in
  let rec print = function
    | Level.Zero -> "lzero"
    | Level.Var name -> name
    | Level.Suc level -> "(lsuc " ^ print level ^ ")"
    | Level.Max (left, right) -> "(" ^ print left ^ " ⊔ " ^ print right ^ ")"
  in
  (* A level over the variables in scope, built from lzero, lsuc, and ⊔. *)
  let rec level state variables depth =
    let atom () =
      match pick state (List.length variables + 1) with
      | 0 -> Level.Zero
      | k -> Level.Var (List.nth variables (k - 1))
    in
    if depth = 0 then atom ()
    else
      match pick state 5 with
      | 0 -> atom ()
      | 1 | 2 -> Level.Suc (level state variables (depth - 1))
      | _ ->
          Level.Max
            ( level state variables (depth - 1),
              level state variables (depth - 1) )
  in
  (* An equal level: commute, reassociate, distribute lsuc over ⊔, and add
     lzero or a copy of a part below it. *)
  let rec rewrite state level =
    match (pick state 6, level) with
    | 0, Level.Max (left, right) ->
        Level.Max (rewrite state right, rewrite state left)
    | 1, Level.Max (Level.Max (a, b), c) ->
        Level.Max (rewrite state a, Level.Max (rewrite state b, rewrite state c))
    | 2, Level.Suc (Level.Max (left, right)) ->
        Level.Max
          (Level.Suc (rewrite state left), Level.Suc (rewrite state right))
    | 3, _ -> Level.Max (rewrite state level, Level.Zero)
    | 4, Level.Suc inner -> Level.Max (rewrite state level, inner)
    | 5, _ -> Level.Max (level, level)
    | _, Level.Suc inner -> Level.Suc (rewrite state inner)
    | _, Level.Max (left, right) ->
        Level.Max (rewrite state left, rewrite state right)
    | _, (Level.Zero | Level.Var _) -> level
  in
  (* Sometimes a different level: one more lsuc, or another variable. *)
  let rec perturb state = function
    | Level.Var _ as level when pick state 2 = 0 -> Level.Suc level
    | Level.Var name -> Level.Var (if name = "a" then "b" else "a")
    | Level.Zero -> Level.Suc Level.Zero
    | Level.Suc inner ->
        if pick state 2 = 0 then inner else Level.Suc (perturb state inner)
    | Level.Max (left, right) ->
        if pick state 2 = 0 then Level.Max (perturb state left, right)
        else Level.Max (left, perturb state right)
  in
  let related state level =
    let equal = rewrite state (rewrite state level) in
    if pick state 3 = 0 then perturb state equal else equal
  in
  (* One declaration under the module parameters a, b, and c: a conversion
     between two universes, a data type or record whose fields must fit its
     sort, or an application that solves one or two level metavariables. *)
  let generate state =
    let closed () = level state [ "a"; "b"; "c" ] (1 + pick state 3) in
    let first = closed () in
    match pick state 6 with
    | 0 | 1 ->
        Printf.sprintf "  t : Set %s → Set %s\n  t X = X\n" (print first)
          (print (related state first))
    | 2 ->
        Printf.sprintf "  data W : Set %s where\n    w : Set %s → W\n"
          (print (related state (Level.Suc first)))
          (print first)
    | 3 ->
        Printf.sprintf "  data W (A : Set %s) : Set %s where\n    w : A → W A\n"
          (print first)
          (print (related state first))
    | 4 ->
        Printf.sprintf "  record W : Set %s where\n    field f : Set %s\n"
          (print (related state (Level.Max (Level.Suc first, closed ()))))
          (print first)
    | _ ->
        let two = pick state 2 = 0 in
        let metas = if two then [ "m"; "n" ] else [ "m" ] in
        let pattern =
          level state (metas @ [ "a"; "b"; "c" ]) (1 + pick state 3)
        in
        (* The pattern at closed levels, so that a solution exists. *)
        let second = closed () in
        let rec instance = function
          | Level.Var "m" -> first
          | Level.Var "n" -> second
          | (Level.Zero | Level.Var _) as level -> level
          | Level.Suc inner -> Level.Suc (instance inner)
          | Level.Max (left, right) -> Level.Max (instance left, instance right)
        in
        Printf.sprintf
          "  K : ∀ {%s : Level} → Set %s → Set\n\
          \  K _ = ⊤\n\
          \  t : Set %s → Set\n\
          \  t X = K X\n"
          (String.concat " " metas) (print pattern)
          (print (related state (instance pattern)))
  in
  let source name body =
    "module " ^ name
    ^ " where\n\
       open import Agda.Primitive\n\
       record ⊤ : Set where\n\
      \  constructor tt\n\
       module _ (a b c : Level) where\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "L%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 1,500 cases from seed 1, in order:
     [A]ccepted or [R]ejected. *)
  let agda =
    "AAAAAAAAAAAAAAAARRRRARARARAAARRAAAAAAAAARARAAARAAAAAAAARAAAARRAAAAAARAAARRAAAARRAAARARARAAAAAAAARAAAARAAAAAAAAARARARAAAAARAAARARAARAAAARAARAAAAAAAARAARARARAAAAARAAAAARAAARAAAAAAAAAAAAAAAAARRARRARAARAAAAAAAAAAAARAAARAAARAAAAARAAARARRAARAAAARAARAARAAARRRAAAARAAAAARAAARAARRAAARRAARARAAAARRAAAARARAAAAARAARAAARAAAAARAAAAAAAAAAAAAAAAAAAAAARAAAAAARAAAAARAAARARAAAARAARAAAAAAAAAAARRAAAAAAAAARRARAAARAAAARARAAAAAAAAAAAAARAAARAAAAAAARARAAAAAAAAARAAAAARAAARAAAARAARAARRAAAAAARAAAAARAAAAAAAAARAAARAAAAAAAAAARAAAAAAAAAAAAAAARARAARAARAAAAAARAAARARAAAAAAAAAAARARAAAAAAAAAAARRAAAAAAAAAAAAAAARAAARAAAARAAAAARARRARARAAAAAAAAAAAAAARAAAAARAAAAAAARAAARARARARAAAAAAAAAAAAAAAAAAAAAAAARRARAAAARAAAAAAARAAAARARRAAAAAARARRAAAAARAARAAARARARAARRAARAAAAAAAAARRRAAAARARAARAAARAAAARAAAAAAARAAARAARARAAAAAAAAAAAARARRRAAAAAARARRARRAAAAARAARARARAARRAAAAAAAAAAAAAARAAAARAAARARAAARAAAAARAAAAARAAAAAARARAAAARAARAARARRAAAAAARRAAAARARRARRRARAARAAAAAARAARRAAAAAAAAAAAAAAARRAAARAARRAAAAAAAAAAARRAARARAAAAAARAAAAARAAAAAAAAAARRAAAARAARRARAAARARRRAAAAARRARAAAAAAAAARRAAAAAAAAARARAAARARAARRRARRAARRRAAAAAAAAAAAAARAAAAAAARAAARAAAAAAAAARRARRAARRRAAAAAARARAAAAAAARAAAAAAAAAAAAARAAAAAARAAAARAAAAAAAARAAAARAARAAAARRAARAARRAAAAAARAAAAAAAAAAAAAAAARARAAARARAARAARAAAARAAAARAAAAAAAAAAAAAAARARARAAAARARRRAAARRRRRARAAAAAAAAAAAAARRAAAARAARRAARRAARAARAAAAAAAAAAARAAARAAARAAAAAARAAAAAAAARRARAAARAAAARAARAAAARAAAAARAAAAARAAAAARAAAAAARAAAAAAAAAAAARARAAAARARAARRAAARAARAAAAAAAAAARARAARAAARRRARRRAARARRAAAAARAARRRAAAARRAAAAAAAAAARAAAAAAAAARAARARAAAAAAAAARAAARRR"
  in
  it "should decide generated level constraints as pinned Agda does" (fun () ->
      let cases = cases 1 1500 in
      Test.equal_string ~expected:"62024c9f77a45e27248ebf4ba038dba9"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let expected = agda.[i] in
          let actual = verdict name body in
          if actual <> expected then
            disagree :=
              Printf.sprintf "L%d: agx %c, expected %c (Agda %c)\n%s" i actual
                expected agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases changed; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_LEVEL_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_LEVEL_SEED") in
          let count = int_of_string (Sys.getenv "AGX_LEVEL_COUNT") in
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
