let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a hidden path beneath a later binder" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source endpoint target body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
module M (A : Set) (x y : A) (s : Σ A (λ _ → A)) (P : (I → Set) → Set) where
  D : A → Set
  D a = (z : A) → z ≡ a
  projected : ({p : snd s ≡ snd s} → P (λ i → D (p i))) → P (λ i → D (snd s))
  projected use = use
  test : ({p : x ≡ |}
        ^ endpoint ^ "} → P (λ i → D (p i))) → " ^ target ^ "\n  test " ^ body
        ^ " = use\n"
      in
      let line = "(q : x ≡ y) → P (λ i → D (q i))" in
      let applied codomain =
        source "y"
          ("(q : (λ (_ : A) → x) ≡ (λ _ → y)) → P (λ i → " ^ codomain ^ ")")
          "use q"
      in
      accepts ~bare:true ~options (source "y" line "use q");
      accepts ~bare:true ~options (applied "D (q i x)");
      accepts ~bare:true ~options (source "x" "P (λ i → D x)" "use");
      let reject src =
        rejects ~bare:true ~options src "unsolved metavariable"
      in
      reject (source "x" line "use q");
      reject (applied "(z : A) → z ≡ q i z");
      reject
        (source "y" "(q : A → x ≡ y) → P (λ i → (z : A) → z ≡ q z i)" "use q"));
  it "should infer a mapped path beneath a later binder" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(domain = "(z : A) → z") endpoints target =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
record R (A : Set) (x y : A) : Set where
  field
    map : A → A → A
    line : (λ (_ : A) → x) ≡ (λ _ → y)
module M (A : Set) (x y : A) (r : R A x y) (s : Σ A (λ _ → A)) (P : (I → Set) → Set) where
  open R r renaming (map to g ; line to q)
  D : A → Set
  D a = |}
        ^ domain ^ {| ≡ a
  test : ({p : |} ^ endpoints
        ^ "} → P (λ i → D (p i))) → P (λ i → " ^ target
        ^ ")\n  test use = use\n"
      in
      let endpoints = "g x x ≡ g x y" and target = "D (g x (q i x))" in
      accepts ~bare:true ~options (source endpoints target);
      accepts ~bare:true ~options (source endpoints "D (g x (q i (fst s)))");
      let reject boundary family =
        rejects ~bare:true ~options (source boundary family)
          "unsolved metavariable"
      in
      reject "g x x ≡ g x x" target;
      reject "g x y ≡ g x y" target;
      reject endpoints "(z : A) → z ≡ g z (q i x)";
      reject endpoints "(z : A) → z ≡ g x (q i z)";
      let domain = "(w : Σ A (λ _ → A)) → fst w" in
      rejects ~bare:true ~options
        (source ~domain endpoints (domain ^ " ≡ g x (q i (fst w))"))
        "unsolved metavariable");
  it "should wait for both remaining dimensions of a cube" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
postulate
  use : {A : I → Set} {x : A i0} {y z : A i1} → PathP A x y → y ≡ z → PathP A x z
  ind : {P : (y : Nat) → zero ≡ y → Set} → P zero (λ _ → zero) → (y : Nat) (q : zero ≡ y) → P y q
p : zero ≡ zero
p i = zero
s : p ≡ p
s i = p
t : (y : Nat) (q : zero ≡ y) → s ≡ s
t = ind (use (λ i j k → |}
        ^ body ^ {|) (λ k i j → zero))
|}
      in
      accepts ~bare:true ~options (source "zero");
      rejects ~bare:true ~options (source "suc zero") "1 != 0");
  it "should wait for a later type before applying a square to both coordinates"
    (fun () ->
      let source domain result value =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
module _ (A : Set) (a b : A) where
  S : A → Set
  S x = _≡_ {A = x ≡ x} (λ _ → x) (λ _ → x)
  data Tag (x : A) : S x → Set where
    wrap : (s : S x) → Tag x s
  data Family : (I → I → Set) → Set₁ where
    box : (F : I → I → Set) → Family F
  data Fn : (I → I → A) → Set where
    fn : (f : I → I → A) → Fn f
  use : ∀ h → %s → %s h
  use h _ = %s h
|}
          domain result value
      in
      let square domain = source domain "Tag a" "wrap" in
      let ordinary domain = source domain "Fn" "fn" in
      accepts ~bare:true (square "Tag a (λ i j → h j i)");
      accepts ~bare:true (square "Family (λ i j → h i j ≡ a)");
      accepts ~bare:true (square "Family (λ i j → a ≡ (h i j))");
      accepts ~bare:true (ordinary "Fn (λ i j → h j i)");
      rejects ~bare:true (square "Tag b (λ i j → h j i)") "a != b of type A";
      rejects ~bare:true (ordinary "Tag a (λ i j → h j i)") "h i0 i != a";
      rejects ~bare:true (square "Family (λ i j → h i j ≡ i)") "I !=< A");
  it "should split on a path constructor returned by a function" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source target =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data S : Set where
  base : S
  edge : Nat → base ≡ base
step : S → S
step base = base
step (edge n i) = edge n i
alias : Nat → base ≡ base
alias n = edge n
go : base ≡ base → I → S
go p i = step (p i)
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
goal : (n : Nat) (i : I) → go (alias n) i ≡ |}
        ^ target ^ "\ngoal n i = refl\n"
      in
      accepts ~bare:true ~options (source "edge n i");
      let reject target =
        rejects ~bare:true ~options (source target) "!=< PathP"
      in
      reject "edge (suc n) i";
      reject "base";
      reject "edge n (primINeg i)");
  it "should wait for the domain of a grouped path lambda" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(arg = "q") domain body =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
id : Nat → Nat
id x = x
choose : {A : Set} → (f : A → zero ≡ zero) → (f ≡ f) → A → zero ≡ zero
choose f _ = f
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
test : (|}
        ^ domain ^ ") → zero ≡ zero\ntest q = choose (λ p " ^ body ^ ") refl "
        ^ arg ^ "\n"
      in
      let path = source "zero ≡ zero" in
      let grouped = "i → id (p i)" in
      let check = accepts ~bare:true ~options in
      check (path grouped);
      check (path "→ λ i → id (p i)");
      check (path "i → p i");
      let reject = rejects ~bare:true ~options in
      reject (path "i → suc (p i)") "1 != 0";
      reject (source "zero ≡ suc zero" grouped) "1 != 0";
      reject (source "I → Nat" grouped) "p i0 != 0";
      reject (source ~arg:"_" "zero ≡ zero" grouped) "p i0 != 0";
      reject (path "(i : I) → id (p i)") "typed binder");
  it "should wait for the type of a local path used inside a path lambda"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source fn =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data E {A B : Set} (f : A → B) : Set where
  ok : E f
value : {A B : Set} (f : A → B) → E f
value f = ok
cong : {x y : Nat} (p : x ≡ y) → suc x ≡ suc y
cong p i = suc (p i)
loop : {x y : Nat} → x ≡ y → x ≡ y
loop p = p
step : Nat → Nat
step n = suc (suc n)
test : (x : Nat) → E (cong {x} {x})
test x = value (λ q → loop (λ i → |}
        ^ fn ^ " (q i)))\n"
      in
      accepts ~bare:true ~options (source "suc");
      rejects ~bare:true ~options (source "step")
        "suc (suc x) != suc x of type Nat");
  it "should let a later argument distinguish a path from a function after a Pi"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source carrier binder body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
use : {A : Set} (f : Nat → A) (a : A) → f zero ≡ f zero
use f a i = f zero
test : (x y : Nat) (p : |}
        ^ carrier ^ {|) → p ≡ p
test x y p = use (λ _ |} ^ binder ^ " → " ^ body
        ^ ") p\n"
      in
      let path = source "x ≡ y" in
      accepts ~bare:true ~options (path "i" "p i");
      accepts ~bare:true ~options (source "Nat → Nat" "i" "p i");
      rejects ~bare:true ~options (path "i" "p i0") "x != y of type Nat";
      rejects ~bare:true ~options (path "i" "p i1") "y != x of type Nat";
      rejects ~bare:true ~options (path "(i : I)" "p i") "!=< I → Nat";
      rejects ~bare:true ~options (path "{i}" "p i") "!=< Nat";
      rejects ~bare:true ~options (path "i" "_") "unsolved metavariable");
  it "should let a later argument determine a binder inside a path lambda"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source carrier result =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
use : {A : Set} (H : (a : A) → a ≡ a) (a : A) → H a ≡ H a
use H a i = H a
asPath : zero ≡ zero → zero ≡ zero
asPath q = q
test : (p : |}
        ^ carrier
        ^ {|) → PathP (λ _ → p ≡ p) (λ _ → p) (λ _ → p)
test p = use (λ q i j → |}
        ^ result ^ ") p\n"
      in
      let path = source "zero ≡ zero" in
      accepts ~bare:true ~options (path "asPath q j");
      accepts ~bare:true ~options (source "Nat → Nat" "q j");
      rejects ~bare:true ~options (path "suc (asPath q j)") "1 != 0";
      rejects ~bare:true ~options (path "asPath q i0") "!=<");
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
