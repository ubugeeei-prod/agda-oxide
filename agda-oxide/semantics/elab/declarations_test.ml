let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let without_k = "{-# OPTIONS --safe --without-K #-}\n"

let () =
  describe "declarations" @@ fun it ->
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
  it "should stop instance marking at a module and resume after it" (fun () ->
      let read = "read : ⦃ ℕ ⦄ → ℕ\nread ⦃ n ⦄ = n\n" in
      accepts ~options:without_k
        (read
       ^ {|
pick : ⦃ Bool ⦄ → Bool
pick ⦃ b ⦄ = b
instance
  module _ where
    plain : ℕ
    plain = zero
    inferred = plain
  module _ where instance
    chosen : Bool
    chosen = true
  outer : ℕ
  outer = suc inferred
law : read ≡ suc zero
law = refl
nested : pick ≡ true
nested = refl
|}
        );
      let module_body body =
        read ^ "instance\n  marker : Bool\n  marker = true\n  module _ where\n"
        ^ body ^ "\nbad : ℕ\nbad = read\n"
      in
      List.iter
        (fun body ->
          rejects ~options:without_k (module_body body) "No instance of type")
        [ "    n : ℕ\n    n = zero"; "    n = zero" ];
      rejects ~options:without_k
        (module_body "    n : ℕ\n    n = true")
        "Bool !=< Nat");
  it "should respect private modules inside instance blocks" (fun () ->
      let source =
        {|
read : ⦃ ℕ ⦄ → ℕ
read ⦃ n ⦄ = n
module Parent where
  instance
    private module Hidden where
      n : ℕ
      n = zero
    first : ℕ
    first = suc Hidden.n
law : read ≡ suc zero
law = refl
|}
      in
      accepts ~options:without_k source;
      rejects ~options:without_k
        (source ^ "bad : ℕ\nbad = Parent.Hidden.n\n")
        "not in scope: Parent.Hidden.n");
  it "should make an inferred instance available only to later siblings"
    (fun () ->
      let source =
        {|
read : ⦃ ℕ ⦄ → ℕ
read ⦃ n ⦄ = n
data Wrap : Set where
  wrap : ℕ → Wrap
instance
|}
      in
      let first = "  first = suc zero\n"
      and second = "  second = wrap read\n" in
      accepts ~options:without_k
        (source ^ first ^ second
       ^ "law : second ≡ wrap (suc zero)\nlaw = refl\n");
      rejects ~options:without_k (source ^ second ^ first) "No instance of type");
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
  let interleaved = "interleaved mutual\n" in
  it "should group interleaved clauses at the first clause" (fun () ->
      let signatures = "  f : ℕ → ℕ\n  g : ℕ → ℕ\n" in
      let clauses = "  f zero = 0\n  g m = f m\n" in
      let both = interleaved ^ signatures ^ clauses in
      accepts (both ^ "  f (suc n) = g n\ntest : f 2 ≡ 0\ntest = refl\n");
      rejects (both ^ "  f (suc n) = g (suc n)\n") "termination checking failed";
      rejects
        (interleaved ^ "  f zero = 0\n" ^ signatures)
        "missing type signature";
      rejects
        (interleaved
       ^ "  f : ℕ → ℕ\n\
         \  f zero = 0\n\
         \  g : ℕ → ℕ\n\
         \  g n = n\n\
         \  f (suc n) = g n\n")
        "not in scope: g");
  it "should close signatures within the interleaved block" (fun () ->
      rejects (interleaved ^ "  f : ℕ → ℕ\nf x = x\n") "missing definition of f";
      rejects
        (interleaved ^ "  data D : Set\ndata D where\n  c : D\n")
        "missing definition of D";
      rejects
        ("f : ℕ → ℕ\n" ^ interleaved ^ "  f n = n\n")
        "cannot complete an earlier signature");
  it "should assign constructors to declared datatypes before coverage"
    (fun () ->
      let d = interleaved ^ "  data D : Set where\n    a : D\n" in
      accepts
        (d
       ^ "  data E : Set\n\
         \  data _ where\n\
         \    b : D\n\
         \    c : E\n\
         \  f : D → E\n\
         \  f a = c\n\
         \  f b = c\n");
      rejects
        (d ^ "  f : D → ℕ\n  f a = 0\n  data D where\n    b : D\n")
        "incomplete pattern matching";
      rejects (d ^ "  data D where\n    a : D\n") "duplicate constructor";
      rejects
        (d ^ "  data D where\n    bad : (D → D) → D\n")
        "not strictly positive";
      rejects (d ^ "  data _ where\n    b : ℕ\n") "no matching data signature");
  it "should bind interleaved constructors with the header parameters"
    (fun () ->
      let d = interleaved ^ "  data D (A : Set) : Set\n" in
      accepts (d ^ "  data _ where\n    c : A → D A\n");
      accepts (d ^ "  data D B where\n    c : A → D A\n");
      rejects (d ^ "  data D B where\n    c : B → D B\n") "not in scope: B");
  it "should preserve operands around closed mixfix lambda patterns" (fun () ->
      accepts
        {|
module Boxes where
  data Box : Set where
    ⌞_⌟ : ℕ → Box

combine : ℕ → {seed : ℕ} → Boxes.Box → Boxes.Box → ℕ
combine = λ where p {seed = n} Boxes.⌞ m ⌟ Boxes.⌞ k ⌟ → p + n + m * k

computed : combine 5 {seed = 2} (Boxes.⌞ 3 ⌟) (Boxes.⌞ 4 ⌟) ≡ 19
computed = refl

read : Boxes.Box → ℕ
read = λ { Boxes.⌞ n ⌟ → n }

reads : read (Boxes.⌞ 7 ⌟) ≡ 7
reads = refl
|});
  it "should omit unused captures before a retained implicit binder" (fun () ->
      accepts ~options:without_k
        {|
choose : ℕ → ∀ {x y : ℕ} → x ≡ y → ℕ
choose ignored {x} = λ { refl → x }

agrees : ∀ {x y : ℕ} (p : x ≡ y) → choose 1 p ≡ choose 2 p
agrees p = refl
|});
  it "should retain the domain dependencies of a captured record" (fun () ->
      accepts ~options:without_k
        {|
record Box (size : ℕ) : Set where
  field entry : ℕ

read : ℕ → (size : ℕ) → Box size → ∀ {n : ℕ} → zero ≡ n → ℕ
read ignored size value = λ { refl → value .Box.entry }

agrees : ∀ size (value : Box size) {n : ℕ} (p : zero ≡ n) →
  read 1 size value p ≡ read 2 size value p
agrees size value p = refl
|});
  it "should rename deep bodies and dependent branch refinements" (fun () ->
      let source =
        without_k ^ "module test where\n" ^ Source_cases.prelude
        ^ {|
data Choice (seed : ℕ) : ℕ → Set where
  marked : ℕ → Choice seed (suc seed)
  unmarked : Choice seed zero

sum : (seed ignored : ℕ) → {n : ℕ} → Choice seed n → ℕ → ℕ → ℕ
sum seed ignored =
  λ { (marked delta) → λ x y → seed + delta + x + y
    ; unmarked → λ x y → seed + x + y
    }

agrees : ∀ seed {n : ℕ} (p : Choice seed n) x y →
  sum seed 1 p x y ≡ sum seed 2 p x y
agrees seed p x y = refl

_ : sum 3 10 (marked 4) 5 6 ≡ 18
_ = refl

_ : sum 3 10 unmarked 5 6 ≡ 14
_ = refl
|}
      in
      let checked =
        match Check.run (Source.of_string source) with
        | Ok checked -> checked
        | Error diagnostic -> Test.failf "%s" diagnostic.message
      in
      let rec lambda_id id =
        if id = Check.Hir.global_count checked then
          Test.failf "missing pattern lambda"
        else if Check.Hir.global_name checked id = "test.λ-1" then id
        else lambda_id (id + 1)
      in
      let id = lambda_id Check.Hir.first_definition in
      match Check.Hir.definition checked id with
      | _, Core.Function { tree = Some (Bind (Bind (Bind (Split split)))); _ }
        -> (
          Test.assert_eq ~expected:2 split.slot;
          match split.index_refinements with
          | Some facts -> (
              match Iarray.get facts 0 with
              | [ (key, Core.App (Con constructor, Var offset)) ] ->
                  Test.assert_eq ~expected:2 key;
                  Test.assert_eq ~expected:"Agda.Builtin.Nat.suc"
                    (Check.Hir.global_name checked constructor);
                  Test.assert_eq ~expected:3 offset
              | _ ->
                  Test.failf "expected the branch index to refine to suc seed")
          | None -> Test.failf "missing dependent branch refinements")
      | _ ->
          Test.failf "expected three binders and the indexed constructor split");
  it "should omit a signature's unused argument from a lambda in its type"
    (fun () ->
      (* The lambda after [size t k ≡ v →] does not use the equation, so
         abstracting [test k′ k] leaves its type well-formed, as in Agda,
         where the codomain of an arrow is outside the arrow's binder. *)
      accepts
        {|
open import Agda.Builtin.String using (String)

data Tree : ℕ → Set where
  leaf : Tree zero
  node : ∀ {n} → ℕ → Tree n → Tree (suc n)

postulate test : ℕ → ℕ → Bool

size : ∀ {n} → Tree n → ℕ → ℕ
size leaf k = zero
size (node k′ t) k with test k′ k
... | true = k′
... | false = size t k

data Any (P : ℕ → Set) : ∀ {n} → Tree n → Set where
  here : ∀ {n k} {t : Tree n} → P k → Any P (node k t)

variable m : ℕ

postulate any : ∀ {n} (t : Tree n) (k v : ℕ) → Any (λ { k′ → k′ ≡ v }) t

prop : (t : Tree m) (k v : ℕ) → size t k ≡ v → Any (λ { k′ → k′ ≡ v }) t
prop leaf k v eq = any _ k v
prop (node k′ t) k v eq with test k′ k
... | true = any _ k v
... | false = any _ k v

Pick : (t : Tree m) (v : ℕ) → size t v ≡ v → ℕ → Set
Pick t v eq = λ { zero → v ≡ v ; (suc _) → Bool }

picked : (t : Tree m) (v : ℕ) (eq : size t v ≡ v) → Pick t v eq zero
picked t v eq = refl

Named : (t : Tree m) (v : ℕ) → size t v ≡ v → String → Set
Named t v eq = λ { "v" → v ≡ v ; _ → Bool }

named : (t : Tree m) (v : ℕ) (eq : size t v ≡ v) → Named t v eq "v"
named t v eq = refl
|});
  it "should keep captures used only by a nested lifted lambda" (fun () ->
      rejects ~options:without_k
        {|
choose : ℕ → {n : ℕ} → zero ≡ n → Bool → ℕ
choose captured = λ { refl → λ { true → captured ; false → 0 } }

different : ∀ {n : ℕ} (p : zero ≡ n) → choose 1 p true ≡ choose 2 p true
different p = refl
|}
        "!=<");
  it
    "should require grouping around open operators and constructor applications"
    (fun () ->
      let data =
        {|
data Box : Set where
  box_ : ℕ → Box
  _pair_ : ℕ → ℕ → Box
  plain : ℕ → Box

read : Box → ℕ
|}
      in
      accepts
        (data
       ^ {|
read = λ where
  (box n) → n
  (m pair n) → m
  (plain n) → n
|});
      rejects (data ^ "read = λ where box n → n\n") "could not parse";
      rejects (data ^ "read = λ { m pair n → m }\n") "could not parse";
      rejects
        {|
data Box : Set where
  plain : ℕ → Box

read : Box → ℕ
read = λ where plain n → n
|}
        "too few arguments in a constructor pattern");
  it "should select a unique reading of a constructor part that is also a name"
    (fun () ->
      accepts
        {|
data Box : Set where
  left : Box
  left_right : ℕ → Box

read : ℕ → Box → ℕ
read = λ where
  n left → n
  n left m right → m

reads : read 9 (left_right 7) ≡ 7
reads = refl
|};
      accepts
        {|
module Boxes where
  data Box : Set where
    left_right : ℕ → Box
  left : ℕ
  left = 0

right : ℕ
right = 1

read : Boxes.Box → ℕ
read = λ where Boxes.left n right → n
|};
      rejects
        {|
data Box : Set where
  left right : Box
  left_right : ℕ → Box

read : Box → ℕ
read = λ where left n right → n
|}
        "ambiguous mixfix patterns");
  it "should keep names from ordinary function notation as separate operands"
    (fun () ->
      accepts
        {|
left_right : ℕ → ℕ
left n right = n

middle : ℕ → ℕ → ℕ → ℕ
middle = λ where left n right → n

computed : middle 1 3 5 ≡ 3
computed = refl
|});
  it "should resolve a closed pattern synonym in a lambda" (fun () ->
      accepts
        {|
data Box : Set where
  box : ℕ → Box

pattern ⌈_⌉ n = box n

read : Box → ℕ
read = λ where ⌈ n ⌉ → n

computed : read (box 7) ≡ 7
computed = refl
|});
  it "should report the operand ambiguity limit as resource exhaustion"
    (fun () ->
      rejects
        {|
data Box : Set where
  left right : Box
  left_right : ℕ → Box

many : Box → Box → Box → Box → Box → Box
many = λ where left right left right left → left
|}
        "checking resource budget exhausted");
  it "should verify coverage after grouping lambda operands" (fun () ->
      rejects
        {|
data Box : Set where
  empty : Box
  ⌞_⌟ : ℕ → Box

read : Box → ℕ
read = λ where ⌞ n ⌟ → n
|}
        "incomplete pattern matching");
  it "should check absurd patterns nested inside a braced lambda clause"
    (fun () ->
      let box = {|
data Box (A : Set) : Set where
  box : A → Box A
|} in
      accepts (box ^ "f : Box ⊥ → ℕ\nf = λ { (box ()) }\n");
      rejects (box ^ "f : Box ℕ → ℕ\nf = λ { (box ()) }\n") "not absurd");
  it "should ensure that mutual blocks declare before they define" (fun () ->
      accepts
        {|
mutual
  even : ℕ → Bool
  even zero = true
  even (suc n) = odd n
  odd : ℕ → Bool
  odd zero = false
  odd (suc n) = even n
a : even 10 ≡ true
a = refl
|};
      accepts
        {|
mutual
  data Tree : Set where
    node : Forest → Tree
  data Forest : Set where
    nil : Forest
    cons : Tree → Forest → Forest
|};
      (* Signatures in nested [abstract] and [private] blocks come first too,
         and keep their sealing. *)
      let sealed =
        {|
mutual
  abstract
    even : ℕ → Bool
    even zero = true
    even (suc n) = odd n
  private
    odd : ℕ → Bool
    odd zero = false
    odd (suc n) = even n
|}
      in
      accepts sealed;
      rejects (sealed ^ "a : even 0 ≡ true\na = refl\n") "!=<";
      rejects "mutual\n  f : ℕ → ℕ\n  g : ℕ → ℕ\n  g n = f n\n"
        "missing definition of f";
      (* Signatures themselves are still read in order. *)
      rejects "mutual\n  f : ℕ → T\n  f n = n\n  T : Set\n  T = ℕ\n"
        "not in scope: T";
      rejects
        "mutual\n\
        \  loop : ℕ → ℕ\n\
        \  loop n = spin n\n\
        \  spin : ℕ → ℕ\n\
        \  spin n = loop n\n"
        "termination checking failed";
      (* A module or a nested mutual block has no place in a mutual block. *)
      rejects "mutual\n  module M where\n    x : ℕ\n    x = 0\n"
        "module definitions in mutual blocks are not supported";
      rejects "mutual\n  mutual\n    x : ℕ\n    x = 0\n"
        "mutual blocks in mutual blocks are not supported";
      accepts
        "module N where\n\
        \  x : ℕ\n\
        \  x = 0\n\
         mutual\n\
        \  module K = N\n\
        \  y : ℕ\n\
        \  y = K.x\n");
  it "should ensure that modules qualify and parameterise their contents"
    (fun () ->
      accepts
        {|
module Outer where
  module Inner where
    x : ℕ
    x = 1
  y : ℕ
  y = Inner.x
a : Outer.Inner.x + Outer.y ≡ 2
a = refl
open Outer
open Inner
b : x + y ≡ 2
b = refl
module With (n : ℕ) where
  add : ℕ → ℕ
  add m = m + n
c : With.add 2 3 ≡ 5
c = refl
|};
      rejects "module M where\n  x : ℕ\n  x = 1\ny : ℕ\ny = x\n"
        "not in scope: x";
      rejects "open Missing\n" "no module Missing in scope";
      rejects "module M where\n  x : ℕ\ny : ℕ\ny = 0\n"
        "missing definition of x");
  it "should ensure that a module can be given another name" (fun () ->
      let m =
        "module M where\n\
        \  x : ℕ\n\
        \  x = 1\n\
        \  y : ℕ\n\
        \  y = 2\n\
        \  module Inner where\n\
        \    z : ℕ\n\
        \    z = 3\n"
      in
      accepts
        (m
       ^ {|
module N = M renaming (x to one) hiding (y)
a : N.one ≡ 1
a = refl
b : N.Inner.z ≡ 3
b = refl
open module O = M using (y)
c : y + O.y ≡ 4
c = refl
module P = M.Inner
d : P.z ≡ 3
d = refl
|}
        );
      rejects
        (m ^ "module N = M hiding (y)\na : ℕ\na = N.y\n")
        "not in scope: N.y";
      rejects (m ^ "module N = Missing\n") "no module Missing in scope";
      (* A new module may take parameters of its own, which the arguments may
     mention; what it holds takes them first. *)
      accepts
        {|
module M (n : ℕ) where
  x : ℕ
  x = n
module N (k : ℕ) = M (suc k)
a : N.x 2 ≡ 3
a = refl
record R : Set where
  field
    get : ℕ
  next : ℕ
  next = suc get
module Again (r : R) = R r
b : Again.next (record { get = 1 }) ≡ 2
b = refl
|});
  it "should filter an opening without filtering its qualified alias" (fun () ->
      let definitions =
        {|
module M (n : ℕ) where
  value : ℕ
  value = n
  next : ℕ
  next = suc n

module Outer where
  open module Applied = M 2 public using () renaming (value to selected)
|}
      in
      accepts
        (definitions
       ^ {|
qualified : Outer.Applied.next ≡ 3
qualified = refl
original : Outer.Applied.value ≡ 2
original = refl
exported : Outer.selected ≡ 2
exported = refl
|}
        );
      rejects
        (definitions ^ "bad : ℕ\nbad = Outer.next\n")
        "not in scope: Outer.next";
      rejects
        (definitions ^ "bad : ℕ\nbad = Outer.Applied.selected\n")
        "not in scope: Outer.Applied.selected";
      accepts
        {|
module M (n : ℕ) where
  next : ℕ
  next = suc n

private
  open module Applied = M 4 using ()

local : Applied.next ≡ 5
local = refl
|});
  it "should ensure that a module may be opened in a telescope" (fun () ->
      let definitions =
        {|
module Definitions (A : Set) (x : A) where
  Self : Set
  Self = x ≡ x
  twice : A → A
  twice y = y
|}
      in
      (* What it brings into scope is known to the parameters after it and to
     the body, *)
      accepts
        (definitions
       ^ {|
module Use (A : Set) (x : A) (open Definitions A x) (p : Self) where
  it : Self
  it = p
  again : A
  again = twice x
t : Use.it ℕ 3 refl ≡ refl
t = refl
u : Use.again ℕ 3 refl ≡ 3
u = refl
|}
        );
      (* and is not among what the module exports. *)
      rejects
        (definitions
       ^ {|
module Use (A : Set) (x : A) (open Definitions A x) (p : Self) where
  it : Self
  it = p
leak : Set
leak = Use.Self ℕ 3 refl
|}
        )
        "not in scope: Use.Self";
      rejects "f : (open M) → ℕ\nf = 0\n" "no module M in scope");
  it "should ensure that private names stay inside their module" (fun () ->
      accepts
        {|
module M where
  private
    hidden : ℕ
    hidden = 1
  shown : ℕ
  shown = hidden
a : M.shown ≡ 1
a = refl
|};
      rejects
        {|
module M where
  private
    hidden : ℕ
    hidden = 1
a : ℕ
a = M.hidden
|}
        "not in scope");
  it "should ensure that a definition cannot reuse the name of a bound variable"
    (fun () ->
      rejects "f : ℕ → ℕ\nf n = n\n  where\n  n : ℕ\n  n = 7\n"
        "duplicate definition of n";
      rejects "f : ℕ → ℕ\nf n = m\n  where\n  m = n\n  n = 7\n"
        "duplicate definition of n";
      rejects "module M (n : ℕ) where\n  n : ℕ\n  n = 7\n"
        "duplicate definition of n";
      rejects "f : ℕ → ℕ\nf n = 0\n  where\n  data D : Set where\n    n : D\n"
        "duplicate definition of n";
      rejects
        "f : ℕ → ℕ\nf n = 0\n  where\n  module L where\n    n : ℕ\n    n = 7\n"
        "duplicate definition of n";
      rejects "f : ℕ → ℕ\nf n = 0\n  where\n  private\n    n : ℕ\n    n = 7\n"
        "duplicate definition of n";
      (* A hidden argument that the clause does not bind is not a variable. *)
      accepts "f : {n : ℕ} → ℕ → ℕ\nf m = n\n  where\n  n : ℕ\n  n = m\n");
  it "should turn clause captures into parameters of the named module"
    (fun () ->
      accepts
        {|
module Parent (base : ℕ) where
  f : {A : Set} → (x : A) → ℕ → A
  f {A} x _ = helper
    module Captured where
      helper : A
      helper = x

  local : Captured.helper {ℕ} 2 91 ≡ 2
  local = refl

outside : Parent.Captured.helper 7 {ℕ} 2 91 ≡ 2
outside = refl

module Applied = Parent.Captured 7 {ℕ} 2 91
applied : Applied.helper ≡ 2
applied = refl

inferred = helper
  module Inferred where
    helper : ℕ
    helper = 5

computed : Inferred.helper ≡ inferred
computed = refl
|});
  it "should limit an exported where block to its qualified names" (fun () ->
      let parent =
        {|
f : ℕ → ℕ
f n = helper
  module Named where
    helper : ℕ
    helper = n
|}
      in
      rejects (parent ^ "bad : ℕ\nbad = helper\n") "not in scope: helper";
      rejects
        {|
f : ℕ → ℕ
f n = Named.helper
  module Named where
    helper : ℕ
    helper = n
|}
        "not in scope: Named.helper";
      rejects (parent ^ parent) "duplicate definition of f";
      rejects
        ("module Named where\n  value = 0\n" ^ parent)
        "duplicate definition of module Named";
      rejects "f : ℕ → ℕ\nf n = n\n  module Named where\n    missing : ℕ\n"
        "missing definition of missing";
      rejects
        "f : ℕ → ℕ\nf n = n\n  module Named where\n    bad : ℕ\n    bad = Set\n"
        "!=<");
  it "should carry parent and member privacy into the module exports" (fun () ->
      let parent =
        {|
module Parent where
  private
    f : ℕ → ℕ
    f n = hidden
      module Internal where
        private
          hidden : ℕ
          hidden = n

        shown : ℕ
        shown = hidden

  module Public = Internal 3
|}
      in
      accepts (parent ^ "test : Parent.Public.shown ≡ 3\ntest = refl\n");
      rejects
        (parent ^ "test : ℕ\ntest = Parent.Internal.shown 3\n")
        "not in scope: Parent.Internal.shown";
      rejects
        (parent ^ "test : ℕ\ntest = Parent.Public.hidden\n")
        "not in scope: Parent.Public.hidden");
  it "should export only the pattern variables of each named where module"
    (fun () ->
      accepts
        {|
f : ℕ → ℕ
f zero = helper
  module AtZero where
    helper = 7
f (suc n) = AtZero.helper
g : ℕ → ℕ
g zero = 0
g (suc n) = helper
  module AtSuccessor where
    helper = n
zero-case : AtZero.helper ≡ 7
zero-case = refl
later-clause : f 3 ≡ 7
later-clause = refl
successor-case : AtSuccessor.helper 5 ≡ 5
successor-case = refl
|};
      rejects
        {|
f : ℕ → ℕ
f (suc n) = AtZero.helper
f zero = helper
  module AtZero where
    helper = 7
|}
        "not in scope: AtZero.helper");
  it "should open public anonymous where names over the pattern variables"
    (fun () ->
      accepts
        {|
f : ℕ → ℕ
f zero = base
  module _ where
    base = 7
f (suc n) = helper
  module _ where
    helper = n + base
check : helper 2 ≡ 9
check = refl
|};
      rejects
        {|
f : ℕ → ℕ
f zero = base
f (suc n) = base
  module _ where
    base = 7
|}
        "not in scope: base");
  it "should infer codomain dependencies only for accessible arguments"
    (fun () ->
      rejects "identity : ℕ → _\nidentity n = refl {x = n}\n"
        "unsolved metavariable";
      accepts
        {|
identity : (n : ℕ) → _
identity n = refl {x = n}

example : identity 3 ≡ refl {x = 3}
example = refl
|});
  it "should ensure that duplicate signatures are rejected" (fun () ->
      rejects "data D : Set\ndata D : Set where\n  c : D\n"
        "duplicate definition of D";
      rejects "record R : Set\nrecord R : Set where\n  field\n    n : ℕ\n"
        "duplicate definition of R";
      accepts "data D : Set\ndata D where\n  c : D\n";
      accepts "record R : Set\nrecord R where\n  field\n    n : ℕ\n");
  it "should ensure that fixities apply to the whole block" (fun () ->
      accepts
        {|
a : ℕ
a = 1 ⊕ 2 ⊕ 3
  where
  infixl 6 _⊕_
  _⊕_ : ℕ → ℕ → ℕ
  m ⊕ n = m + n
six : a ≡ 6
six = refl
|};
      accepts
        {|
module M where
  infixr 5 _∙_
  _∙_ : ℕ → ℕ → ℕ
  m ∙ n = m + n
open M
b : 1 ∙ 2 ∙ 3 ≡ 6
b = refl
|});
  it "should ensure that a name takes one fixity in its block" (fun () ->
      let operator = "_⊕_ : ℕ → ℕ → ℕ\nm ⊕ n = m\n" in
      let conflict = "multiple fixity or syntax declarations for _⊕_" in
      rejects (operator ^ "infixl 5 _⊕_\ninfixr 6 _⊕_\n") conflict;
      rejects (operator ^ "infixl 5 _⊕_\ninfixl 5 _⊕_\n") conflict;
      (* Nested blocks of the same level count, and so does an undeclared
         name. *)
      rejects (operator ^ "infixl 5 _⊕_\nprivate\n  infixl 6 _⊕_\n") conflict;
      rejects "infixl 5 _⊕_\ninfixl 6 _⊕_\n" conflict;
      (* One declaration may list a name twice, and a module is another
         block. *)
      accepts (operator ^ "infixl 5 _⊕_ _⊕_\n");
      accepts
        (operator
       ^ "infixl 5 _⊕_\nmodule M where\n  infixr 6 _⊕_\n  x : ℕ\n  x = 0\n"));
  it "should ensure that blocks accept only what belongs in them" (fun () ->
      rejects "postulate\n  x : ℕ\n  x = 0\n"
        "only type signatures can be postulated";
      (* A private block in a postulate block keeps its names to the module,
         as pinned Agda 2.8.0 does. *)
      let hidden =
        "module M where\n  postulate\n    a : ℕ\n    private\n      b : ℕ\n"
      in
      accepts (hidden ^ "x : ℕ\nx = M.a\n");
      rejects (hidden ^ "x : ℕ\nx = M.b\n") "not in scope: M.b";
      rejects "postulate\n  private\n    x : ℕ\n    x = 0\n"
        "only type signatures can be postulated";
      rejects "variable\n  x = 0\n"
        "only type signatures can declare generalizable variables";
      rejects "field\n  x : ℕ\n" "a field block belongs in a record declaration";
      rejects "{x} : ℕ\n" "only record fields can be declared hidden";
      rejects "constructor c\n" "this directive belongs in a record declaration");
  it "should unfold abstract definitions only in abstract definitions"
    (fun () ->
      let block = "abstract\n  secret : ℕ\n  secret = 2\n" in
      accepts
        (block
       ^ "  known : secret ≡ 2\n\
         \  known = refl\n\
          used : secret ≡ 2\n\
          used = known\n");
      rejects
        (block ^ "leaks : secret ≡ 2\nleaks = refl\n")
        "secret ≡ secret !=< secret ≡ 2";
      (* The block of the definition seals it, wherever its signature is. *)
      rejects "private\n  q : ℕ\nabstract\n  q = 0\nt : q ≡ 0\nt = refl\n"
        "q ≡ q !=< q ≡ 0";
      (* A type signature does not unfold them, even in the block. *)
      rejects
        "abstract\n\
        \  Num : Set\n\
        \  Num = ℕ\n\
        \  same : (n : Num) → n + 0 ≡ n\n\
        \  same n = refl\n"
        "Num !=< Nat";
      (* Nor does a sibling module, or a parent through its child. *)
      rejects
        "module A where\n\
        \  abstract\n\
        \    one : ℕ\n\
        \    one = 1\n\
         module B where\n\
        \  abstract\n\
        \    seen : A.one ≡ 1\n\
        \    seen = refl\n"
        "!=<";
      accepts
        "abstract\n\
        \  one : ℕ\n\
        \  one = 1\n\
         module Child where\n\
        \  abstract\n\
        \    seen : one ≡ 1\n\
        \    seen = refl\n";
      (* A separate file named as a child module is no submodule. *)
      let sealed =
        ( "Sealed",
          "module Sealed where\n\
           open import Agda.Builtin.Nat\n\
           abstract\n\
          \  secret : Nat\n\
          \  secret = 1\n" )
      in
      let child =
        ( "Sealed.Child",
          "module Sealed.Child where\n\
           open import Agda.Builtin.Equality\n\
           open import Sealed\n\
           abstract\n\
          \  peek : secret ≡ 1\n\
          \  peek = refl\n" )
      in
      rejects ~modules:[ sealed; child ] "open import Sealed.Child\n" "!=<");
  it "should compare sealed applications only by their arguments" (fun () ->
      let block = "abstract\n  same : ℕ → ℕ\n  same n = n\n" in
      accepts (block ^ "equal : same 1 ≡ same 1\nequal = refl\n");
      rejects (block ^ "apart : same 1 ≡ same 2\napart = refl\n") "!=<";
      rejects (block ^ "value : same 1 ≡ 1\nvalue = refl\n") "!=<";
      (* A metavariable equal to a sealed application does not unfold it. *)
      rejects
        (block
       ^ "first : {n : ℕ} → n ≡ 1 → ℕ\n\
          first _ = 0\n\
          use : ℕ\n\
          use = first {same 1} refl\n")
        "!=<");
  it "should hide the constructors and eta-equality of abstract types"
    (fun () ->
      let block =
        "abstract\n  data D : Set where\n    c : D\n  record U : Set where\n"
      in
      rejects (block ^ "d : D\nd = c\n")
        "Constructor c is abstract, thus, not in scope here";
      rejects
        (block ^ "f : D → ℕ\nf c = 0\n")
        "cannot split on abstract data type D";
      rejects
        (block ^ "f : D → ℕ\nf ()\n")
        "cannot split on abstract data type D";
      rejects (block ^ "u : (a b : U) → a ≡ b\nu a b = refl\n") "!=<";
      accepts
        (block ^ "  d : D\n  d = c\n  u : (a b : U) → a ≡ b\n  u a b = refl\n");
      (* An abstract datatype is checked where abstract definitions unfold,
         a transparent one is not. *)
      let alias = "abstract\n  T : Set₁\n  T = Set\n  N : Set\n  N = ℕ\n" in
      accepts
        (alias
       ^ "  data E : T where\n\
         \    e : (n : N) → n ≡ 0 → E\n\
         \  record S : Set where\n\
         \    field\n\
         \      n : N\n\
         \      zero-n : n ≡ 0\n");
      rejects
        (alias ^ "data E : Set where\n  e : (n : N) → n ≡ 0 → E\n")
        "Nat !=< N");
  it "should seal where helpers and check termination through seals" (fun () ->
      rejects
        "abstract\n\
        \  value : ℕ\n\
        \  value = helper\n\
        \    module Helpers where\n\
        \    helper : ℕ\n\
        \    helper = 1\n\
         open Helpers using (helper)\n\
         one : helper ≡ 1\n\
         one = refl\n"
        "!=<";
      rejects "abstract\n  loop : ℕ → ℕ\n  loop n = loop n\n"
        "termination checking failed for loop";
      rejects "abstract\n  x : _\n  x = 0\n"
        "Missing type signature for abstract definition x.";
      rejects "opaque\n  x = 0\n"
        "Missing type signature for opaque definition x.");
  it "should keep the enclosing index when checking a local opaque signature"
    (fun () ->
      let source ?(local = "make 1") ?(target = "use c f") ?(value = "c") proof
          =
        Printf.sprintf
          {|
postulate
  F : ℕ → Set
  make : {n : ℕ} → ℕ → F n
  T : (n : ℕ) → F n → Set
  witness : {n : ℕ} (x : F n) → T n x
  use : {n : ℕ} (x : F n) → T n x → F n

test : F 0
test = %s
  where
  c = %s
  opaque
    f : T _ %s
    f = %s
|}
          target local value proof
      in
      accepts (source "witness c");
      accepts (source ~local:"make {0} 1" "witness c");
      accepts (source ~target:"make {0} 1" "witness {1} c");
      rejects (source "witness {1} c") "!=<";
      rejects (source ~target:"make {0} 1" "witness c") "unsolved metavariable";
      rejects
        (source ~value:"(make 1)" "witness {0} c")
        "Missing type signature for opaque definition f.";
      rejects
        (source "witness c" ^ "    g : F _\n    g = make {0} 1\n")
        "Missing type signature for opaque definition g.");
  it "should keep earlier blocks sealed after an empty unfolding list"
    (fun () ->
      let block = "opaque\n  x : ℕ\n  x = 3\nopaque\n  unfolding\n" in
      accepts (block ^ "  p : x ≡ x\n  p = refl\n");
      rejects (block ^ "  p : x ≡ 3\n  p = refl\n") "!=<";
      rejects "unfolding\n" "Unfolding declarations can only appear");
  it "should unfold opaque definitions in the blocks that unfold them"
    (fun () ->
      let block = "opaque\n  x : ℕ\n  x = 3\n  y : ℕ\n  y = 4\n" in
      accepts (block ^ "  known : x ≡ 3\n  known = refl\n");
      rejects (block ^ "leaks : x ≡ 3\nleaks = refl\n") "!=<";
      rejects (block ^ "opaque\n  other : x ≡ 3\n  other = refl\n") "!=<";
      (* Unfolding one name of a block unfolds the whole block, and a block
         that unfolds it, transitively. *)
      accepts
        (block
       ^ "opaque\n\
         \  unfolding x\n\
         \  z : ℕ\n\
         \  z = y\n\
          opaque\n\
         \  unfolding z\n\
         \  seen : z ≡ 4\n\
         \  seen = refl\n");
      rejects
        (block
       ^ "opaque\n\
         \  unfolding x\n\
         \  sum : ℕ\n\
         \  sum = x\n\
         \  late : sum ≡ 3\n\
         \  late = refl\n\
          unseen : sum ≡ 3\n\
          unseen = refl\n")
        "!=<";
      rejects
        (block ^ "opaque\n  z : ℕ\n  z = 0\n  unfolding x\n")
        "Unfolding declarations can only appear as the first declaration");
  it "should unfold through a module application but not through an alias"
    (fun () ->
      (* A copy made by applying a module unfolds as its original. *)
      accepts
        "module M (n : ℕ) where\n\
        \  opaque\n\
        \    secret : ℕ\n\
        \    secret = n\n\
         module N = M 1\n\
         opaque\n\
        \  unfolding N.secret\n\
        \  known : N.secret ≡ 1\n\
        \  known = refl\n";
      (* Pinned Agda warns that a transparent name in an unfolding clause has
         no effect, so the opaque name it mentions stays sealed. *)
      rejects
        "opaque\n\
        \  secret : ℕ\n\
        \  secret = 1\n\
         alias : ℕ\n\
         alias = secret\n\
         opaque\n\
        \  unfolding alias\n\
        \  known : secret ≡ 1\n\
        \  known = refl\n"
        "!=<");
  (* Conformance with SealedDefinitions in core/eval.agda (record 0485):
     outside its scope a sealed definition is a constant, so the answers
     there do not depend on its body, and a transparent definition that
     mentions it keeps it sealed when it unfolds. *)
  it "should give the same answers outside a seal for every sealed body"
    (fun () ->
      List.iter
        (fun body ->
          let block =
            "abstract\n  d : ℕ\n  d = " ^ body
            ^ "\n\
              \  inside : d + 1 ≡ suc d\n\
              \  inside = refl\n\
               e : ℕ\n\
               e = suc d\n\
               kept : e ≡ suc d\n\
               kept = refl\n"
          in
          accepts block;
          rejects
            (block ^ "stuck : d + 1 ≡ suc d\nstuck = refl\n")
            "(d + 1) ≡ (d + 1) !=< (d + 1) ≡ suc d";
          rejects (block ^ "value : e ≡ suc " ^ body ^ "\nvalue = refl\n") "!=<")
        [ "0"; "5" ]);
  it "should keep imported sealed definitions sealed" (fun () ->
      let lib =
        ( "Sealed",
          "module Sealed where\n\
           open import Agda.Builtin.Nat\n\
           abstract\n\
          \  hidden : Nat\n\
          \  hidden = 1\n\
           opaque\n\
          \  closed : Nat\n\
          \  closed = 2\n" )
      in
      rejects ~modules:[ lib ]
        "open import Sealed\nleaks : hidden ≡ 1\nleaks = refl\n" "!=<";
      rejects ~modules:[ lib ]
        "open import Sealed\nabstract\n  leaks : hidden ≡ 1\n  leaks = refl\n"
        "!=<";
      rejects ~modules:[ lib ]
        "open import Sealed\nleaks : closed ≡ 2\nleaks = refl\n" "!=<";
      accepts ~modules:[ lib ]
        "open import Sealed\n\
         opaque\n\
        \  unfolding closed\n\
        \  seen : closed ≡ 2\n\
        \  seen = refl\n");
  it "should ensure that unsupported declarations are named" (fun () ->
      rejects "macro\n  m : ℕ\n  m = 0\n" "a tactic needs the AGDATERM builtin";
      rejects "overlap\n  instance\n    i : ℕ\n    i = 0\n"
        "unsupported: overlapping instance fields")

(* Generated mutual blocks with forward declarations, mixing data types,
   records, and functions, compared with pinned Agda 2.8.0. *)
let () =
  describe "mutual block differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: a
     wrong index or field, a call that does not decrease, a negative
     occurrence, a missing definition or inductive keyword, or a
     definition without its parameters. *)
  let generate state =
    let buffer = Buffer.create 1024 in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let s = string_of_int d in
      let lines list =
        List.iter
          (fun line ->
            Buffer.add_string buffer
              (String.concat s (String.split_on_char (Char.chr 35) line));
            Buffer.add_char buffer '\n')
          list
      in
      match pick state 16 with
      | 0 ->
          lines
            [
              "data Even# : ℕ → Set";
              "data Odd# : ℕ → Set";
              "data Even# where";
              "  ez# : Even# zero";
              "  es# : {n : ℕ} → Odd# n → Even# (suc n)";
              "data Odd# where";
              "  os# : {n : ℕ} → Even# n → Odd# (suc n)";
              "two# : Even# " ^ pick2 "2" "1";
              "two# = es# (os# ez#)";
            ]
      | 1 ->
          lines
            [
              "isEven# : ℕ → Bool";
              "isOdd# : ℕ → Bool";
              "isEven# zero = true";
              "isEven# (suc n) = isOdd# n";
              "isOdd# zero = false";
              "isOdd# (suc n) = isEven# " ^ pick2 "n" "(suc n)";
            ]
      | 2 ->
          lines
            ([
               "record Box# : Set";
               "data Item# : Set where";
               "  leaf# : Item#";
               "  box# : Box# → Item#";
               "record Box# where";
             ]
            @ (if wrong then [] else [ "  inductive" ])
            @ [
                "  constructor mkBox#";
                "  field";
                "    item# : Item#";
                "depth# : Item# → ℕ";
                "depth# leaf# = 0";
                "depth# (box# (mkBox# i)) = suc (depth# i)";
              ])
      | 3 ->
          lines
            ([ "data V# : Set"; "f# : V# → ℕ" ]
            @ (if wrong then [] else [ "data V# where"; "  v# : V#" ])
            @ [ "f# x = 0" ])
      | 4 ->
          lines
            [
              "data Neg# : Set";
              "data Wrap# : Set where";
              "  w# : " ^ pick2 "(ℕ → Neg#)" "(Neg# → ℕ)" ^ " → Wrap#";
              "data Neg# where";
              "  n# : Wrap# → Neg#";
            ]
      | 5 ->
          lines
            [
              "mutual";
              "  data U# : Set where";
              "    nat# : U#";
              "    pi# : (a : U#) → (El# a → U#) → U#";
              "  El# : U# → Set";
              "  El# nat# = ℕ";
              "  El# (pi# a b) = (x : El# a) → El# (b " ^ pick2 "x" "(El# a)"
              ^ ")";
            ]
      | 6 ->
          lines
            [
              "data Par# : ℕ → Set";
              "par# : (n : ℕ) → Par# n";
              "data Par# where";
              "  pz# : Par# zero";
              "  ps# : {n : ℕ} → Par# n → Par# (suc n)";
              "par# zero = pz#";
              "par# (suc n) = ps# (par# " ^ pick2 "n" "(suc n)" ^ ")";
            ]
      | 7 ->
          lines
            [
              "F# : ℕ → Set";
              "g# : F# 0";
              "F# zero = ℕ";
              "F# (suc n) = Bool";
              "g# = " ^ pick2 "5" "true";
            ]
      | 8 ->
          lines
            [
              "record A# : Set";
              "record B# : Set where";
              "  field bA# : ℕ";
              "record A# where";
              "  field aB# : B#";
              "mkA# : A#";
              "mkA# = record { aB# = " ^ pick2 "record { bA# = 1 }" "1" ^ " }";
            ]
      | 9 ->
          lines
            [
              "data Fin2# : ℕ → Set";
              "double# : ℕ → ℕ";
              "double# zero = zero";
              "double# (suc n) = suc (suc (double# n))";
              "data Fin2# where";
              "  f2# : {n : ℕ} → Fin2# (double# (suc n))";
              "x# : Fin2# " ^ pick2 "2" "1";
              "x# = f2#";
            ]
      | 10 ->
          lines
            [
              "data Rose# : Set";
              "data Forest# : Set";
              "data Rose# where";
              "  rose# : ℕ → Forest# → Rose#";
              "data Forest# where";
              "  fnil# : Forest#";
              "  fcons# : Rose# → Forest# → Forest#";
              "count# : Rose# → ℕ";
              "countF# : Forest# → ℕ";
              "count# (rose# _ f) = suc (countF# f)";
              "countF# fnil# = 0";
              "countF# (fcons# r f) = count# " ^ pick2 "r" "(rose# 0 f)"
              ^ " + countF# f";
            ]
      | 11 ->
          lines
            [
              "data L# (A : Set) : Set";
              "data L# " ^ pick2 "A " "" ^ "where";
              "  lnil# : L# A";
              "  lcons# : A → L# A → L# A";
            ]
      | 12 ->
          lines
            ([ "h# : ℕ" ]
            @ if wrong then [ "k# : ℕ"; "k# = 1" ] else [ "h# = 1" ])
      | 13 ->
          lines
            [
              "mutual";
              "  record Pt# : Set where";
              "    inductive";
              "    field";
              "      here# : ℕ";
              "      more# : Ms#";
              "  data Ms# : Set where";
              "    none# : Ms#";
              "    some# : " ^ pick2 "Pt#" "(Pt# → ℕ)" ^ " → Ms#";
            ]
      | 14 ->
          lines
            [
              "data Tm# : Set";
              "eval# : Tm# → ℕ";
              "data Tm# where";
              "  lit# : ℕ → Tm#";
              "  add# : Tm# → Tm# → Tm#";
              "  ev# : (t : Tm#) → eval# t ≡ " ^ pick2 "eval# t" "true"
              ^ " → Tm#";
              "eval# (lit# n) = n";
              "eval# (add# a b) = eval# a + eval# b";
              "eval# (ev# t _) = eval# t";
            ]
      | _ ->
          lines
            [
              "record Stack# : Set";
              "push# : ℕ → Stack# → Stack#";
              "record Stack# where";
              "  inductive";
              "  constructor st#";
              "  field";
              "    top# : ℕ";
              "    rest# : List ℕ";
              "push# n s = st# n (Stack#.top# s ∷ Stack#.rest# s)";
              "pushed# : Stack#.top# (push# 1 (st# 0 [])) ≡ " ^ pick2 "1" "0";
              "pushed# = refl";
            ]
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "B%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_MUTUAL_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_MUTUAL_SEED") in
          let count = int_of_string (Sys.getenv "AGX_MUTUAL_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None ->
      (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
         [A]ccepted or [R]ejected. *)
      let agda =
        "RRRARAARAARARAAARARAARRARRRARRRAAARRARRRRAAAAAARRRARAARRRRRARAAAARARARRAARARAAAARAAAARARARAAAARRAAAAARRRARARAARAARRARRARAAAARAAAAAAAARARRAAARAAARAARAAARAAAAAAAAAARRAAAARARRAARAARAAAAARARAARRRRARAAAAAAAARARARRRARRRRAAAAAAAAAAARRRAARARRRARRRAARRRARAAAAARRAAAARARAAAAAAARRAARRARRRAARAAAARAAAAAARRRRAAARRAAAAARARARARARAAAARRRRAAAARAAAAAAARARRAAAAAAAARAAAAAAAARARRRARRARARARAAAAAARAAAARAARARAARARAAAAARRAARRAAARARARARRAARAARRRRRARAARRARAAARRRRRAARAARRRAAAARARARAARRRARARRARAARAAAARRAAARRARRAARRAAAARAARAARAAAAAARARRAAARAARRARARARARRRAARARRARAAAARAARARARARRAAAAARRARAARRRRAAAAARRARAAARRRAAARRARAAARARARARAAAAAARRAAARARAAAARAAAAAARRRRAARARRAAARARARARRRAARAARRRRRAARRARRARAARRRARRRAAAAAAAAAARRRAAARAAAARAARRAARAAARAARARAARARRRRARRAAAAAAARRAAARRAAARRRARRARRARRAAARRAAARAAAAARARRAAARAARRARRRAAAAAARAARRAAAAARAAARARARAARAARAAAAAAARAAARAAAAAARARARARRRRRRRAARAAAAAAAAAAAARAARRRARRAARRRARAAAAARRAARRRAARRRRRARRARRRARRARRRAAAAAAAARRAARAARARARRAARAAARRRRARRRARRRRAARAAAARAARARAARAAARAAARAAAAAARRRRRRAAAAARAARRAAARAARAAAARRAARAAAARAAAARRARRAAAAARARRRRRARAARAAAARAAAAAAARRRARRRARRRRARARRRRARRARARARARRARAARAAARAARAAAARAAARARAARARAAAARRAAAAARRAAAAARRRAAAAARARARRARRARAAARAAAARRARARARAAAAAAARARRARRRRAAARAAARAARRAAAARAARAAAAARARARAARRAARARRARARRAARRARARARRAAARRAAAAARAAARARRRARAARARARRRARAAAARRRARRAAARRAARAARRAARRARARAARARRRAAAAAARAAARAAAARAAARRAAAAAAARAAARRRARARRARAAAAARAARAARARAAARAAARAAARARRRRRRAAARAAAAAARRAAAAAAARAAARRARAAAAAAARRRAAARAAAAARARRRRAAARRRRARARARAAAAAAAARRARARRARARRARRARARAAAARAAAARARARARAARRARARARRAARARARAAARAAAAARAARRRAAARRAAAAAARAARAAAAAARARRARRAAARAAAARRRAARRRAAARARRARRARAARAAAARAAARAAAAAARAARAARARAARARAARAAAARARRARARARARAAAAAAAAARAAARRARRARRRAARARRAAAAARRRRARRRAARRRAARRRAARARARARARRRRARAARARAAAARRRAARARAARAAAARRAAARARAARAARAAAAAARRRARRRAARARRARAAAARRAAAAAAAARRARRRAAAARARRAARARAARARRRAARARAARAAAAARAAAARAARRAARARARARAAAARRRRARARAAAAAAAARARARARARRRAAAAAAARRRRRAARRRRARAARRARARRARRRRAARRAAAARAAARAAARRAARRARARARRARAAAARAAAAAARAARRRAAAARAAAAARAAARARAARAARRARRARAAAAAARAAAAAAAARARRAAARARRARRARAARRRAAARAAAAAAARRAARARAAAAARARAAAAARAAAARARAARAAAAAAARRARARRRRRARAARRARARAAARAAARARRRAAAAARRARRRRRARRRRAARRARAAAAARRRAAAARRAARAAAARAARAAAAAAARAAARARAAAAAAAAARAAAAAAAARRARAAAAAARRRARRAARAARRAAARRARARRAAAAARAARAARAARRRRRRRRAAAAARAAAAAAAAARAAAAAARARAARAARAAARRRAARRAAAAAAAARRAARRRARAARRAARAARAAARAAARARRRARARARRARRRAARRRAAAARAARRRRAARRAAAAAAAAAAARARAAAAARAAARARRAAARAARAAAAARAAAAAARRAAAARRARRRAAAAAAAARAAAAARARAAAAAAARAAARARRRRAARRAARAAARAAAARAAARAARRAAAARAARARAAAAARARAARRAARRRAAARAARRARRRARAARAARARAARRAAAARAARRRRAAAAAAARARRRRARRAAAAARAAARARRARRARARARRARAARARAAAARARAARAAAARARAARAAAAAAAARRARARRRRARRRAARAAAARRAAAARAAAARARRAAAAARAARARAARRRRARAARAAARAAAARAAARARRAARRRAAARAAAARRAARAAARAAAAARARRRARAAAARRRAARAAAAARAARRARRRARRAAAARRARARAAARARARRRARARRRRARAAAARAARAAAARRAARAAARAAAAAAAARARRARAAAAARRRARARARAAAARRRRAAAARRRAARRRAAARAARAAARARRAAAARARRAAARAARAAAARAAARARRAARRRAAAAAARRARAARAARARAAAARARRRRRARARRAARAAAAAARAAAARRRARARRRRAAARARARARRAARRAAAARARAARRRAARRAARAAAARRRAAAAAARRAARAARRRARRARAAAAARAARRARARAR"
      in
      it "should decide generated mutual blocks as pinned Agda does" (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"d993b6ede596f70c69e6690882d72bc3"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "B%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)

(* Generated opaque, unfolding, and abstract blocks, compared with pinned
   Agda 2.8.0. *)
let () =
  describe "sealing differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: a
     sealed body used where it does not unfold, an unfolding clause that
     names a transparent alias or is missing, or an equation the bodies do
     not meet. Where pinned Agda's scope of an abstract block is the
     question, both placements are generated. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let n = pick state 5 in
      (* The proof [k] of an equation, inside the block above it or after. *)
      let proof equation =
        add
          (Printf.sprintf "%sk%d : %s\n%sk%d = refl\n" (pick2 "  " "") d
             equation (pick2 "  " "") d)
      in
      match pick state 18 with
      | 0 ->
          add (Printf.sprintf "opaque\n  x%d : ℕ\n  x%d = %d\n" d d n);
          proof (Printf.sprintf "x%d ≡ %d" d n)
      | 1 ->
          add
            (Printf.sprintf
               "opaque\n\
               \  x%d : ℕ\n\
               \  x%d = %d\n\
                opaque\n\
                %s  k%d : x%d ≡ %d\n\
               \  k%d = refl\n"
               d d n
               (pick2 (Printf.sprintf "  unfolding x%d\n" d) "")
               d d n d)
      | 2 ->
          add
            (Printf.sprintf
               "opaque\n\
               \  x%d : ℕ\n\
               \  x%d = %d\n\
                opaque\n\
               \  unfolding x%d\n\
               \  y%d : ℕ\n\
               \  y%d = x%d + 1\n\
                opaque\n\
                %s  k%d : y%d ≡ %d\n\
               \  k%d = refl\n"
               d d n d d d d
               (if wrong && pick state 2 = 0 then ""
                else Printf.sprintf "  unfolding y%d\n" d)
               d d
               (if wrong then n + 2 else n + 1)
               d)
      | 3 ->
          add (Printf.sprintf "abstract\n  a%d : ℕ\n  a%d = %d\n" d d n);
          proof (Printf.sprintf "a%d ≡ %d" d n)
      | 4 ->
          add
            (Printf.sprintf
               "abstract\n\
               \  data D%d : Set where\n\
               \    c%d : D%d\n\
                %st%d : D%d\n\
                %st%d = c%d\n"
               d d d (pick2 "  " "") d d (pick2 "  " "") d d)
      | 5 ->
          add
            (Printf.sprintf
               "abstract\n\
               \  a%d : ℕ\n\
               \  a%d = %d\n\
                e%d : ℕ\n\
                e%d = suc a%d\n\
                k%d : e%d ≡ %s\n\
                k%d = refl\n"
               d d n d d d d d
               (pick2 (Printf.sprintf "suc a%d" d) (Printf.sprintf "suc %d" n))
               d)
      | 6 ->
          let k = pick state 3 in
          add
            (Printf.sprintf
               "module M%d (n : ℕ) where\n\
               \  opaque\n\
               \    s : ℕ\n\
               \    s = n + %d\n\
                module N%d = M%d %d\n\
                opaque\n\
                %s  k%d : N%d.s ≡ %d\n\
               \  k%d = refl\n"
               d k d d n
               (if wrong && pick state 2 = 0 then ""
                else Printf.sprintf "  unfolding N%d.s\n" d)
               d d
               (if wrong then n + k + 1 else n + k)
               d)
      | 7 ->
          add
            (Printf.sprintf
               "opaque\n\
               \  x%d : ℕ\n\
               \  x%d = %d\n\
               \  l%d : x%d ≡ %d\n\
               \  l%d = refl\n\
                k%d : x%d ≡ %d\n\
                k%d = l%d\n"
               d d n d d n d d d
               (pick2 n (n + 1))
               d d)
      | 8 ->
          let k = 1 + pick state 3 in
          add
            (Printf.sprintf
               "opaque\n\
               \  f%d : ℕ → ℕ\n\
               \  f%d m = m * %d\n\
                k%d : f%d 2 ≡ %s\n\
                k%d = refl\n"
               d d k d d
               (pick2 (Printf.sprintf "f%d 2" d) (string_of_int (2 * k)))
               d)
      | 9 ->
          add
            (Printf.sprintf
               "opaque\n\
               \  s%d : ℕ\n\
               \  s%d = %d\n\
                alias%d : ℕ\n\
                alias%d = s%d\n\
                opaque\n\
               \  unfolding %s\n\
               \  k%d : s%d ≡ %d\n\
               \  k%d = refl\n"
               d d n d d d
               (pick2 (Printf.sprintf "s%d" d) (Printf.sprintf "alias%d" d))
               d d n d)
      | 10 ->
          add
            (Printf.sprintf
               "opaque\n  T%d : Set\n  T%d = ℕ\n%st%d : T%d\n%st%d = %d\n" d d
               (pick2 "  " "") d d (pick2 "  " "") d n)
      | 11 ->
          add
            (Printf.sprintf
               "abstract\n\
               \  record U%d : Set where\n\
                %sk%d : (a b : U%d) → a ≡ b\n\
                %sk%d a b = refl\n"
               d (pick2 "  " "") d d (pick2 "  " "") d)
      | 12 ->
          add
            (Printf.sprintf
               "opaque\n\
               \  x%d : ℕ\n\
               \  x%d = %d\n\
                opaque\n\
               \  unfolding x%d\n\
               \  y%d : ℕ\n\
               \  y%d = x%d\n"
               d d n d d d d);
          proof (Printf.sprintf "y%d ≡ %d" d n)
      | 13 ->
          add
            (Printf.sprintf
               "abstract\n\
               \  data D%d : Set where\n\
               \    c%d d%d : D%d\n\
                %sg%d : D%d → ℕ\n\
                %sg%d c%d = 0\n\
                %sg%d d%d = %d\n"
               d d d d (pick2 "  " "") d d (pick2 "  " "") d d (pick2 "  " "") d
               d n)
      | 14 ->
          add
            (Printf.sprintf
               "module A%d where\n  abstract\n    a : ℕ\n    a = %d\n%s" d n
               (if pick state 2 = 0 then
                  Printf.sprintf "  abstract\n    k : a ≡ %d\n    k = refl\n"
                    (pick2 n (n + 1))
                else
                  Printf.sprintf "abstract\n  k%d : A%d.a ≡ %d\n  k%d = refl\n"
                    d d
                    (pick2 n (n + 1))
                    d))
      | 15 ->
          add
            (Printf.sprintf
               "abstract\n\
               \  a%d : ℕ\n\
               \  a%d = %d\n\
                module B%d where\n\
               \  abstract\n\
               \    k : a%d ≡ %d\n\
               \    k = refl\n"
               d d n d d
               (pick2 n (n + 1)))
      | 16 ->
          add
            (Printf.sprintf
               "module A%d where\n\
               \  opaque\n\
               \    x : ℕ\n\
               \    x = %d\n\
                opaque\n\
                %s  k%d : A%d.x ≡ %d\n\
               \  k%d = refl\n"
               d n
               (pick2 (Printf.sprintf "  unfolding A%d.x\n" d) "")
               d d n d)
      | _ ->
          add
            (Printf.sprintf
               "opaque\n\
               \  x%d : ℕ\n\
               \  x%d = %d\n\
               \  y%d : ℕ\n\
               \  y%d = %d\n\
                k%d : x%d ≡ %s\n\
                k%d = refl\n"
               d d n d d n d d
               (pick2 (Printf.sprintf "x%d" d) (Printf.sprintf "y%d" d))
               d)
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "O%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_SEALING_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_SEALING_SEED") in
          let count = int_of_string (Sys.getenv "AGX_SEALING_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None ->
      (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
         [A]ccepted or [R]ejected. agx agrees on every case. *)
      let agda =
        "RAARARAAARRARARARRARARRARAAARRRARRAAARRAARARAAAARRARARAAARAAAARRRRARRAAAARAAARRRRRRAAAARRARARRARRRRAARRRARAAAAAARAARARARAARAARRARAAAARARAAARRAARRRAAAARAARRRRARRRARAAARRRRAAARARARAAAAAARRRAAARAARARARARARARAARRARAARRARARAAAAAARAAAAARRAARRRRAARAARAAAARARRRAAARARRAAAAARAAARRAAAAAARRAAARRARRAARAARRRRARARRRRRRRRRRAARARARRAAAAARAAARRAARRARAAARRRRARRRARRAARAAAAAARARRRAAAAAAAARRAAAAAAARAAAAAARARAARRAARAARRRAAAARRAAARRRARRRRRARRARRAARRRRRRARRRRAARRAAAARAARRRAAARAARAARAAAAAARRARRRARAAAAARARARARARAAARRAARAARARAAAARARARRRAAAARAAARAAAARAARRARAARARARAARRAARRARRRARARARAARRAARARARAAARRAARAARRRARRRAARAARAARAAAAARAAAARARRRARRAAARARARRRRRAAAAARAARARAARAARRARARRAARRARAARAAAARRRRRRAARRRRARAAARARRARAAARAAAAARARRRARAAARARRAARRRRRAAAAAAAAARAARARARAARAARAAARAARRAARRAAAAARRRRARRRRAARRARRRRRAARRRARRRARARAARAAAAARAAARARRAARRRARRARRRARARAAARRRARRAARAAAARARAARRRRRRRARRAAARRARAAAARARARRRAARRRRRRAAARRARARAAARAAAAAAARARARRRARAAARARRRRRAARARARRRARRARARRAARARRARRRAAARARRAARAAARRRRAARARRAARARAARRRARARARAARRRRARRRAAAARAAAAARAARAAARAAARRARRRRARRAAARRRAAARRAARRAAAAAAARRRRRRAAAAAARRARAAAAAAAAAAAAARRAARARRRARARAARRARARARAAARRRRARARRRRAARRRRRRRRARRAAARARRRARARRAARARARARAAAAAARRAARAARAAAAAAARARAAARRAAARRAAARARRAARRAAAAARRRAAAAARAARAARARARRAAAAARRRRRRARAAAARARRARRARRAAAARARRARRRARRRRARARAAARARRRAAAAAARRARAAAARARRAAAAAARRRAAAARRAARARARRRAAAAAAAAAARAAAAAARARRRRRRARAARRAARAAARRRARARARRRRRRAARARRAARAARRRRRRRAAARAAARARRAARRRRRRAARAARARAARARRRAARAAAAARAARARAARARAAARAAAARRAAAARAARRRARRRAARAAAARAARAAARRAAAAARRARAARAAARARRAARARRARRAAAARRRARAAAAARAAAAAAARAAAAARRRARRRRARRARARRRRRAAARAAAARRARRARARAAAAAARAARAAAARRAAAARARARRRRARRAAARRAAARRRARRRRRRRRRAAAAARRAARAAAARAAAARRAAARRRAAARAAARRARAARRRAAAAAAAARRRAAARRARARRRRARARARAAAARARRAAARAARARAAARRRRRARRAAAAAAAAAAAAARARRAARAARARRARRAARRARARAARRRAAAAARRAAARAAARAARRRRRRARRAAAARRRRARRAARRAARAARARRARRAARRRRRRARARRAARARAAAARARARRAARAAAAAAAAARAARARAARARARAARAAARRAAAARRAAARRRRARRRARARAAAAARARAARRAAAAAARAARRARAAAAAAARRRARRRRAAAARRAAARRARARRAARRAARARRAAAAARAAARARRARAAAARARRARRARARAAARRRRRAARRRRARAARRAARARARAAAARRRRAARAAAARRAAAAAARAARARRARAAAAAAAAAAAARRRARRRARARRARARRARARARAAARRRRARARARRRRRAAAAAAARAARRRARARARRAAAARRAARARAARAAAARARRAAAAAAAARARRARAAARRRRRRRRARRRAARRARRRAARRARARARRRARRAAAARRRRARRRRAARAARARRRARARRRARRAAARAAARRRARAAAARRARARARARAAARAAAARAAARAARARRARRARRAAARAAARARAARAAAAAAAAARRAAARARARAAARARRAARAARARRARRAAARAAAARRARAARRRRARRARAARARRRAAARAARRRAARRAAAAAARRAARRAARRAARRARAAAAAARAARRRRAARRARAARARARAARARAARARRRARAAAAARARRRRRRAARAAAAAAAAAAARARAARRAARAARRAARRRAARRARAAAARAARRRARRRRARRARAAARARRAARRAAARRRRRARRAARRAAARARRARRRARARAARRAAAAAAARRAAAARRAAAAARRRAAARRRRRAAAAAAAAAAARAARRRAAARRRRARAAARRRRARARRRAAAAAARRRARRARARRAAAARARRARRAARRARARARARARRAARAAARAAARRRARRARRRAAARARARRAARARAAAAAAARAARARAARAARRRRRRAAARAAARAAAAARRRARARRARRRAAAARAARARARAARAAARRARAARRRRRARRRRAARRAAAAAAAAARRAAARRAARAAAARRARRAAAARARRRAARARRARRRAAAARAAARARAAAAAARRRARRRARAARRAARARARARRARAARRRRARRAAAARRRAARRAARRAARRRRRRRARARRAARRAARRRRAAAAARARARRAARARARRRARRAAAAAAARRRRAARRRRAAARRARRARARRRRRAAAAARRRAAARRRAARAAA"
      in
      it "should check generated sealed definitions as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"4c2e2b5f615909ac8c6ed426f5a0818e"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "O%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
