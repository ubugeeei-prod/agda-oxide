let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer an opaque line argument through path eta" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source last =
        {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool; true; false)
opaque
  line : Bool → true ≡ true
  line b i = true
reveal : {b : Bool} → (λ i → line b i) ≡ line b
reveal {b} j i = line b i
test : line true ≡ line |}
        ^ last ^ "\ntest = reveal\n"
      in
      accepts ~bare:true ~options (source "true");
      rejects ~bare:true ~options (source "false") "!=<");
  it "should retry a partial pair only at its face after checking the path"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source first second =
        {|open import Agda.Primitive.Cubical using (I; Partial; primINeg)
open import Agda.Builtin.Cubical.Sub using (Sub; primSubOut; inS)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
module _ (A : Set) (b : A) where
  R : Set
  R = Σ A (λ x → x ≡ x)
  test : ((i : I) (p : Partial i R) → Sub R i p) → (i : I) (p : Partial i R) → Sub R i p
  test e = ctr where
    pick : (i : I) (p : Partial i R) → R
    pick i p = primSubOut (e i p)
    module _ (i : I) (p : Partial i R) where
      ctr : Sub (Σ _ _) _ _
      ctr = inS (|}
        ^ first ^ " , (λ j → " ^ second ^ "))\n"
      in
      let first = "fst (pick i p)" and second = "snd (pick i p) j" in
      accepts ~bare:true ~options (source first second);
      rejects ~bare:true ~options (source "b" second) "!=<";
      rejects ~bare:true ~options (source first first) "!=<";
      rejects ~bare:true ~options
        (source first "snd (pick i p) (primINeg j)")
        "!=<");
  it "should compare partial elements under a shared function binder" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source face endpoint =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical using (I; i0; i1; primINeg)
open import Agda.Builtin.Cubical.Sub using (Sub)
test : (A : Set) (a : I → A)
     → ((i : I) → Sub A %s (λ _ → a i))
     → ((i : I) → Sub A %s (λ _ → a %s))
test A a f = f
|}
          face face endpoint
      in
      accepts ~bare:true ~options (source "i" "i1");
      accepts ~bare:true ~options (source "(primINeg i)" "i0");
      rejects ~bare:true ~options (source "i" "i0") "!=<";
      rejects ~bare:true ~options (source "(primINeg i)" "i1") "!=<");
  it "should compare a path lambda at the type of each endpoint" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source ?(partial = "λ _ → y") extension point =
        {|open import Agda.Primitive.Cubical using (I; i0; Partial)
open import Agda.Builtin.Cubical.Sub using (Sub; primSubOut)
open import Agda.Builtin.Cubical.Path using (_≡_)
opaque
  empty : {A : Set} → Partial i0 A
  empty = λ ()
  test : {A : Set} (P : Partial i0 A → Set) → P (λ ()) → P (λ ())
  test P p = p
  law : {A : Set} (x y : A) (ex ey : (i : I) (p : Partial i A) → Sub A i p)
      → primSubOut (ex i0 (|}
        ^ partial ^ {|)) ≡ x
  law x y ex ey = λ i → primSubOut (|} ^ extension
        ^ " i (λ _ → " ^ point ^ "))\n"
      in
      accepts ~bare:true ~options (source "ex" "x");
      accepts ~bare:true ~options (source ~partial:"λ ()" "ex" "x");
      rejects ~bare:true ~options
        (source ~partial:"_" "ex" "x")
        "Missing type signature for opaque definition law.";
      rejects ~bare:true ~options (source ~partial:"λ ()" "ey" "x") "!=";
      rejects ~bare:true ~options (source "ey" "x") "!=";
      rejects ~bare:true ~options (source "ex" "y") "y != x");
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
      rejects ~bare:true ~options (path "asPath q i0") "!=<")
