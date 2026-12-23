let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let without_k = "{-# OPTIONS --safe --without-K #-}\n"

let () =
  describe "declarations" @@ fun it ->
  it "should generalize a predicate on a projected domain" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source result =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
record Graph (o : Level) : Set (lsuc o) where
  field Ob : Set o
Pred : ∀ {o} → Set o → (ℓ : Level) → Set (o ⊔ lsuc ℓ)
Pred A ℓ = A → Set ℓ
module _ {o} (C : Graph o) where
  open Graph C
  private variable
    ℓ : Level
    T : Pred Ob ℓ
  test : (x : Ob) → T x → %s
  test _ y = y
|}
          result
      in
      accepts ~bare:true ~options (source "T x");
      rejects ~bare:true ~options (source "Ob") "!=<");
  it "should check a slice indexed by a projected module object" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source endpoint =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Graph (o : Level) : Set (lsuc o) where
  field Ob : Set o
module _ {o} (C : Graph o) where
  open Graph C
  private variable x : Ob
  record Slice (a : Ob) : Set o where
    field point : Ob
  private variable s t : Slice x
  test : s ≡ %s
  test {s = r} i = r
|}
          endpoint
      in
      accepts ~bare:true ~options (source "s");
      rejects ~bare:true ~options (source "t") "endpoint i1");
  it "should read a record sort under generalized record parameters" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source endpoint =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Graph (o : Level) : Set (lsuc o) where
  field Ob : Set o
record Map {o} (C D : Graph o) : Set o where
  field act : Graph.Ob C → Graph.Ob D
private variable
  o : Level
  C D : Graph o
  f g : Map C D
test : f ≡ %s
test {f = r} i = r
|}
          endpoint
      in
      accepts ~bare:true ~options (source "f");
      rejects ~bare:true ~options (source "g") "endpoint i1");
  it "should read the sort of a type projected from a module parameter"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source receiver endpoint =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Cat (o h : Level) : Set (lsuc o) where
  field Ob : Set o
module _ {o h} {C : Cat o h} where
  private variable a b : Cat.Ob %s
  id : (x : Cat.Ob C) → Cat.Ob C
  id x = x
  test : a ≡ %s
  test {a} i = a
|}
          receiver endpoint
      in
      accepts ~bare:true ~options (source "C" "a");
      rejects ~bare:true ~options (source "o" "a") "!=<";
      rejects ~bare:true ~options (source "C" "b") "endpoint i1");
  it "should check the generalized sort of a record indexed by a universe map"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source tail =
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
private variable
  u v w : Level
  S : Set u → Set v

record Family {a b} (c : Level) (F : Set a → Set b)
              : Set (lsuc (a ⊔ c) ⊔ b) where
  field
    op : (X : Set a) → F X → Set c

private variable
  p : |}
        ^ tail ^ "\n"
      in
      accepts ~bare:true ~options
        (source
           {|Family w S
identity : {X : Set u} {x : S X} → Family.op p X x → Family.op p X x
identity a = a
|});
      rejects ~bare:true ~options (source "Family w _")
        "CantGeneralizeOverSorts");
  it "should read generalized object sorts inside a record module" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source argument =
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Cubical.Path
record Graph (o h : Level) : Set (lsuc (o ⊔ h)) where
  field
    Ob : Set o
    Hom : Ob → Ob → Set h
module _ {o h} (C : Graph o h) where private
  open module G = Graph C
  variable
    A B : G.Ob
    a b : G.Hom A |}
        ^ argument ^ {|
  test : a ≡ a
  test {a = f} i = f
|}
      in
      accepts ~bare:true ~options (source "B");
      rejects ~bare:true ~options (source "G.Ob") "Set o !=< C .Ob");
  it "should infer a local copattern domain from a later record" (fun () ->
      let program first body extra =
        Printf.sprintf
          {|
record Op (A : Set) : Set where
  field apply : A → A

record Bundle (A : Set) : Set where
  field op : Op A

bundle : Bundle ℕ
bundle = later
  where
  early : Op _
  %s
  Op.apply early (suc n) = %s
  %s
  later : Bundle _
  Bundle.op later = early
|}
          first body extra
      in
      let zero = "Op.apply early zero = zero" in
      accepts
        (program zero "n" ""
       ^ "ok : Op.apply (Bundle.op bundle) 3 ≡ 2\nok = refl\n");
      rejects (program "" "n" "") "incomplete pattern matching";
      rejects (program zero "ℕ" "") "Set !=<";
      rejects
        (program zero "hidden n" "hidden : ℕ → ℕ\n  hidden n = n")
        "not in scope: hidden");
  it "should let the enclosing use determine a local copattern record"
    (fun () ->
      let program name type_ rhs where_ body =
        Printf.sprintf
          {|open import Agda.Builtin.Sigma using (Σ; _,_)

record Rel {A : Set} : Set₁ where
  no-eta-equality
  field rel : A → A → Set
  go : A → A → Set
  go = rel

Pair : Set
Pair = Σ ℕ (λ _ → ℕ)

%s : %s
%s = %s %s
  r : Rel
  r .Rel.rel (a , b) (c , d) = %s
|}
          name type_ name rhs where_ body
      in
      let relation = "a + d ≡ c + b" and pairs = "Pair → Pair → Set" in
      let computes name =
        Printf.sprintf "\nok : %s (1 , 2) (3 , 0) ≡ (1 ≡ 5)\nok = refl\n" name
      in
      accepts
        (program "plain" pairs "Rel.go r" "where" relation ^ computes "plain");
      accepts
        (program "named" pairs "Rel.go r" "module M where" relation
        ^ computes "named");
      accepts
        (program "later" pairs "Rel.go r" "module M where" relation
        ^ "  unused : ℕ\n  unused = zero\n" ^ computes "later");
      rejects
        (program "stuck" "Set₁" "Set" "where" relation)
        "cannot match on a value of type";
      rejects
        (program "stuck" "Set₁" "Set" "module M where" relation)
        "cannot match on a value of type";
      rejects (program "wrong" pairs "Rel.go r" "module M where" "a") "!=< Set");
  it "should resolve earlier local imports before declaring a recursive helper"
    (fun () ->
      let header = "copy : ℕ → ℕ\ncopy = go where\n" in
      let opened =
        "  open import Agda.Builtin.Nat using () renaming (suc to next)\n"
      in
      let separate =
        "  import Agda.Builtin.Nat as X\n\
        \  open X using () renaming (suc to next)\n"
      in
      let body rhs =
        "  go = λ where\n    zero → zero\n    (suc n) → " ^ rhs ^ "\n"
      in
      let recursive = body "next (go n)" in
      let reject = rejects ~options:without_k in
      accepts ~options:without_k
        (header ^ opened ^ recursive ^ "law : copy 2 ≡ 2\nlaw = refl\n");
      accepts ~options:without_k (header ^ separate ^ recursive);
      reject (header ^ recursive ^ opened) "not in scope: next";
      reject
        (header ^ separate ^ recursive ^ "bad : ℕ\nbad = next zero\n")
        "not in scope: next";
      reject (header ^ "  open go\n" ^ recursive) "no module go in scope";
      reject
        (header
       ^ "  open import Agda.Builtin.Nat using () renaming (suc to go)\n"
       ^ body "suc (go n)")
        "duplicate definition of go";
      reject
        (header ^ opened ^ body "go (next n)")
        "termination checking failed");
  it
    "should let an inferred where lambda refer to itself and its captured \
     argument" (fun () ->
      let body base step =
        "add : ℕ → ℕ → ℕ\nadd k = go where go = λ where\n  zero → " ^ base
        ^ "\n  (suc n) → " ^ step ^ "\n"
      in
      accepts ~options:without_k
        (body "k" "suc (go n)" ^ "law : add 1 2 ≡ 3\nlaw = refl\n");
      let reject = rejects ~options:without_k in
      reject (body "k" "go (suc n)") "termination checking failed";
      reject (body "k" "add k (suc n)") "termination checking failed";
      reject (body "true" "go n") "Bool !=< Nat";
      reject (body "_" "go n") "unsolved metavariable";
      reject "bad : ℕ → ℕ\nbad = go where go = λ where\n  (suc n) → go n\n"
        "incomplete pattern matching";
      reject
        {|
bad : ℕ → ℕ
bad = let go = λ where
            zero → zero
            (suc n) → go n
      in go
|}
        "not in scope: go");
  it "should resolve a local operator used without its holes" (fun () ->
      let source rhs =
        "copy : ℕ → ℕ\n\
         copy = step_ where step_ = λ where\n\
        \  zero → zero\n\
        \  (suc n) → " ^ rhs ^ "\n"
      in
      accepts ~options:without_k
        (source "suc (step n)" ^ "law : copy 1 ≡ 1\nlaw = refl\n");
      rejects ~options:without_k (source "step (suc n)")
        "termination checking failed");
  it "should check a recursive where lambda under a projected instance field"
    (fun () ->
      accepts ~options:without_k
        {|
record Size (A : Set) : Set where
  field size : A → ℕ
instance
  lists : ∀ {A : Set} → ⦃ Size A ⦄ → Size (List A)
  lists ⦃ p ⦄ .Size.size = go where go = λ where
    [] → zero
    (x ∷ xs) → suc (go xs)
|});
  Block_instances_test.register ~without_k it;
  it "should recognize a datatype at the generalized level of its parameter"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source =
        {|open import Agda.Primitive using (Level)
open import Agda.Builtin.Maybe using (Maybe)
data Tree {u} (A : Set u) : Set u where
  leaf : A → Tree A
private variable
  u : Level
  A : Set u
|}
      in
      accepts ~bare:true ~options (source ^ "  t : Tree A\n  m : Maybe A\n");
      rejects ~bare:true ~options (source ^ "  t : _\n")
        "CantGeneralizeOverSorts");
  it "should check a generalized record with a closed named parameter"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source =
        {|
open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Nat using (Nat)
Index : Set
Index = Nat
record Family (i : Level) (k : Index) : Set (lsuc i) where
  field
    X : Set i
private variable
  u : Level
  n : Index
|}
      in
      accepts ~bare:true ~options (source ^ "  f : Family u n\n");
      rejects ~bare:true ~options
        (source ^ "  f : Family u u\n")
        "Level !=< Nat");
  it "should check both generalized level parameters of a record" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source =
        {|open import Agda.Primitive using (Level; lsuc; _⊔_)
record Family (i j : Level) : Set (lsuc (i ⊔ j)) where
  field
    X : Set i
    Y : X → Set j
private variable
  u v : Level
|}
      in
      accepts ~bare:true ~options (source ^ "  f : Family u v\n");
      rejects ~bare:true ~options (source ^ "  f : _\n")
        "CantGeneralizeOverSorts");
  it "should recover a record sort through a predicate alias" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source =
        {|
open import Agda.Primitive
open import Agda.Builtin.Nat
record R (u : Level) (n : Nat) : Set (lsuc u) where
  field Carrier : Set u
Pred : {a : Level} → Set a → (u : Level) → Set (a ⊔ lsuc u)
Pred A u = A → R u 1
private variable
  a u : Level
  A : Set a
|}
      in
      let typed =
        source
        ^ {|
  P Q : Pred A u
value : (x : A) → R.Carrier (P x) → R.Carrier (P x)
|}
      in
      accepts ~bare:true ~options (typed ^ "value _ p = p\n");
      rejects ~bare:true ~options (typed ^ "value x _ = x\n") "A !=<";
      rejects ~bare:true ~options (source ^ "  P Q : _\n")
        "CantGeneralizeOverSorts");
  it "should recover a generalized predicate from its reduced arrow" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source =
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
Pred : {a : Level} (A : Set a) (u : Level) → Set (a ⊔ lsuc u)
Pred A u = A → Set u
private variable
  a u : Level
  A : Set a
|}
      in
      let typed =
        source ^ "  P : Pred A u\ntest : {x : A} → P x → P x\ntest {x = x} p = "
      in
      accepts ~bare:true ~options (typed ^ "p\n");
      rejects ~bare:true ~options (typed ^ "x\n") "A !=< P x";
      rejects ~bare:true ~options (source ^ "  P : _\n")
        "CantGeneralizeOverSorts");
  it "should use the declared sort after a datatype index" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source =
        {|
open import Agda.Builtin.Nat
open import Agda.Primitive using (Level)
data Ix : Nat → Set where
  point : (n : Nat) → Ix n
data V {u : Level} (A : Set u) : Nat → Set u where
  one : A → V A 1
private variable
  n : Nat
  u : Level
  A : Set u
  i : Ix n
|}
      in
      let typed = source ^ "  xs : V A n\nid : Ix n → Ix n\nid x = " in
      accepts ~bare:true ~options (typed ^ "x\n");
      rejects ~bare:true ~options (typed ^ "point 0\n") "Ix 0 !=< Ix n";
      rejects ~bare:true ~options (source ^ "  xs : _\n")
        "CantGeneralizeOverSorts");
  it "should infer the carrier of a reflexivity witness under warning errors"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source signature =
        {|open import Agda.Primitive using (Level)
private variable
  u v : Level
  A : Set u
  R : A → A → Set v
  r : |}
        ^ signature ^ "\n"
      in
      accepts ~bare:true ~options (source "∀ a → R a a");
      accepts ~bare:true ~options (source "(a : A) → R a a");
      rejects ~bare:true ~options (source "∀ a → _") "CantGeneralizeOverSorts");
  it "should abstract a matched clause module in pattern order" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source body args =
        {|open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
pick : (k n : Nat) (P : n ≡ k) (x : Nat) → Nat
pick k zero P x = zero
pick k (suc n) P zero = zero
pick zero (suc n) P (suc x) = zero
pick (suc k) (suc n) P (suc x) = aux
  module _ where
  aux : Nat
  aux = |}
        ^ body
        ^ {|
goal : (k n : Nat) → suc n ≡ suc k → Nat → Nat
goal k n p x = aux |}
        ^ args ^ "\n"
      in
      let check = source "k + n + x" in
      accepts ~bare:true ~options (check "k n p x");
      let reject = rejects ~bare:true ~options in
      reject (check "n k p x") "!=< PathP";
      reject (check "k n x p") "Nat !=< PathP";
      reject (source "P" "k n p x") "!=< Nat");
  it "should infer projected path domains from a later local use" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(second = "J (λ { one q → refl ≡ q }) refl p i") boundary =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data One : Set where
  one : One
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
J : {A : Set} {x : A} (P : (y : A) → x ≡ y → Set) → P x refl → {y : A} (p : x ≡ y) → P y p
J P d p = primTransp (λ i → P (p i) (λ j → p (primIMin i j))) i0 d
data Other : Set where
  one : Other
pt : One
pt = one
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
Box : {A : Set} → A → Set
Box x = Σ ⊤ (λ _ → x ≡ x)
law : (p : Box pt) → |}
        ^ boundary ^ "\nlaw = use where\n  f : (p : Box one) → " ^ boundary
        ^ {|
  f (tt , p) i .fst = tt
|}
        ^ (if second = "" then "" else "  f (tt , p) i .snd = " ^ second ^ "\n")
        ^ "  use : (p : Box pt) → " ^ boundary ^ "\n  use = f\n"
      in
      accepts ~bare:true ~options (source "(tt , refl) ≡ p");
      rejects ~bare:true ~options
        (source ~second:"" "(tt , refl) ≡ p")
        "no clause defines the field snd";
      rejects ~bare:true ~options
        (source ~second:"use (tt , p) i .snd" "(tt , refl) ≡ p")
        "not in scope: use";
      rejects ~bare:true ~options
        (source "p ≡ (tt , refl)")
        "at the endpoint i0");
  it "should pass generalized predicates to a signature's pattern lambda"
    (fun () ->
      let family =
        {|
open import Agda.Builtin.Sigma

data Holds (F : Σ Bool (λ _ → Bool) → Set) : Set where
  intro : F (true , false) → Holds F
|}
      in
      let clause field body =
        family
        ^ {|
variable P : Bool → Set
test : P true → Holds (λ { (x , y) → P |}
        ^ field ^ " })\ntest p = intro " ^ body ^ "\n"
      in
      accepts ~options:without_k (clause "x" "p");
      rejects ~options:without_k (clause "y" "p") "P true !=< P false";
      rejects ~options:without_k (clause "x" "_") "unsolved metavariable";
      accepts ~options:without_k
        (family
       ^ {|
module Outer (T : Set) where
  variable P : Set → Bool → Bool → Set
  test : (b : Bool) → P T b true → Holds (λ { (x , y) → P T b x })
  test b p = intro p
|}
        ));
  it "should infer a local function from the enclosing application" (fun () ->
      let local use clauses =
        {|
apply : {A : Set} → (A → A) → A → A
apply f x = f x

test : ℕ
test = |}
        ^ use ^ {|
  where
  d : _
  |} ^ clauses ^ "\n"
      in
      let used = local "apply d 0" in
      accepts
        (used "d zero = suc zero\n  d (suc a) = a"
        ^ "ok : test ≡ 1\nok = refl\n");
      rejects (used "d a = ℕ") "Set !=< Nat";
      rejects (used "d a b = a") "too many arguments";
      rejects (used "d a = _") "unsolved metavariable";
      rejects (local "0" "d a = a") "too many arguments";
      rejects (used "d a = d a") "termination checking failed";
      rejects
        (used "d a = later a\n  later : ℕ → ℕ\n  later x = x")
        "not in scope: later");
  it "should check both endpoints of a local path inferred from its use"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let path body =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
use : zero ≡ zero → Nat
use _ = zero
test : zero ≡ suc zero → Nat
test p = use path
  where
  path : _
  path i = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true ~options (path "zero");
      rejects ~bare:true ~options (path "suc zero") "at the endpoint i0";
      rejects ~bare:true ~options (path "p i") "at the endpoint i1");
  Block_grouping_test.register it;
  Face_systems_test.register it;
  Declaration_lambdas_test.register it;
  Lambda_trees_test.register ~without_k it;
  Lambda_captures_test.register ~without_k it;
  Declaration_order_test.register_mutual it;
  Declaration_modules_test.register it;
  Declaration_order_test.register_fixities it;
  Signature_blocks_test.register it;
  Declared_sorts_test.register it;
  Sealed_blocks_test.register it;
  it "should unfold a signature let while keeping abstract bodies sealed"
    (fun () ->
      let calls argument =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
abstract
  call : (b : Bool) →
    let is = b ≡_
    in (is b → Bool) → Bool
  call b k = k refl
take : |}
        ^ argument
        ^ {| → Bool
take _ = true
test : Bool
test = call true (λ p → take p)
|}
      in
      let valid = calls "∀ {b : Bool} → b ≡ b" in
      accepts ~bare:true valid;
      rejects ~bare:true (calls "true ≡ false") "!=<";
      rejects ~bare:true (valid ^ "leak : test ≡ true\nleak = refl\n") "!=<";
      rejects ~bare:true
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
abstract
  secret : Bool
  secret = true
  call : let x = secret in x ≡ true → Bool
  call _ = false
leak : Bool
leak = call refl
|}
        "!=<");
  it "should check an inferred macro signature under warning errors" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source value =
        {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
postulate run : Term → TC ⊤
macro m = |}
        ^ value ^ "\n"
      in
      accepts ~bare:true ~options (source "run");
      rejects ~bare:true ~options (source "tt") "Result type of a macro must be");
  it "should ensure that unsupported declarations are named" (fun () ->
      rejects "macro\n  m : ℕ\n  m = 0\n" "a tactic needs the AGDATERM builtin";
      rejects "overlap\n  instance\n    i : ℕ\n    i = 0\n"
        "unsupported: overlapping instance fields")

let () = Declarations_mutual_differential_test.run ()
let () = Declarations_sealing_differential_test.run ()
