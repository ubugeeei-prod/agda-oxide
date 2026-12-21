let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should retain both indices of a nested inferred relation" (fun () ->
      let source depth arg =
        Source.of_string
          (Printf.sprintf
             {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Same {a : Level} {A : Set a} : A → A → Set a where
  refl : {x : A} → Same x x
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = later (λ y → fork (grow n x) (grow n y))
build : Nat → Nat → Tree
build n = λ z → fork (leaf n) (grow %d z)
make : (n : Nat) → Same (build n) (build n)
make n = refl
test : (n : Nat) → Same (build n) (build n)
test n = aux n
  where
    aux : (k : Nat) → Same (build n) (build n)
    aux k = step
      where
        step = make %s
|}
             depth arg)
      in
      List.iter
        (fun eval_mode ->
          let check max_steps depth arg =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda" (source depth arg)
          in
          Test.require
            (Result.is_ok (check 5_000 7 "n"))
            "expanded the indices of the inferred relation";
          List.iter
            (fun arg ->
              Test.assert_eq ~expected:Check.Typing
                (Result.get_error (check 5_000 3 arg)).kind)
            [ "k"; "(suc n)"; "z" ];
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 5_000 12 "n")).kind;
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 100 7 "n")).kind)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should compare the sides and bases of nested natural number compositions"
    (fun () ->
      let source value =
        Printf.sprintf
          {|{-# OPTIONS --cubical #-}
module Demo where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat

postulate f : Nat → Nat → Nat → Nat

box : I → Nat → Nat
box i x = primHComp {φ = i} (λ j → λ { (i = i1) → f 1 x x }) (f 1 x x)

stack : I → Nat → Nat
stack i x = box i (box i (box i (box i (box i (box i (box i (box i x)))))))

postulate A : Nat → Set
test : (i : I) → A (stack i 1) → A (stack i %d)
test i p = p
|}
          value
      in
      List.iter
        (fun eval_mode ->
          let check max_steps value =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
              (Source.of_string (source value))
          in
          Test.require (Result.is_ok (check 2048 1)) "equal nested compositions";
          let error = Result.get_error (check 1_000_000 2) in
          Test.assert_eq ~expected:Check.Typing error.kind)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should retry a family applied to projections of its recursive call"
    (fun () ->
      let source arg k =
        Printf.sprintf
          {|open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
postulate B : Nat → Set
shift : {P : Nat → Set} {Q : {a : Nat} → P a → Nat → Set}
      → (∀ {a} (b : P a) → Q b (suc a))
      → ((a , b) : Σ Nat P)
      → Σ Nat (Q b)
shift f (a , b) = suc a , f b
step : Nat → Nat
step zero = zero
step (suc x) = x
postulate seed : B zero
F : Nat → Nat → Set
F zero a = B a
F (suc n) a = F n (step a)
go : (n : Nat) → %sΣ Nat (F n)
go zero%s = zero , seed
go (suc n)%s = shift (λ x → x) (go n%s)
|}
          arg k k k
      in
      accepts ~bare:true (source "Nat → " " k");
      rejects ~bare:true (source "" "")
        "this implicit argument cannot be inferred");
  it "should preserve erasure when a local pair split waits for its use"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical --erasure #-}\n" in
      let source result use quantity body =
        Printf.sprintf
          {|open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Bool using (Bool; true)
record Box (A : Set) : Set where
  constructor box
  field @0 val : A
test : %s
test = %s where
  %sgo : Σ Bool _ → Bool
  go (x , box y) = %s
|}
          result use quantity body
      in
      let plain = "Σ Bool (λ _ → Box Bool) → Bool" in
      let boxed = source ("Box (" ^ plain ^ ")") in
      let reject program = rejects ~bare:true ~options program in
      accepts ~bare:true ~options (boxed "box go" "@0 " "y");
      reject (boxed "box go" "" "y") "VariableIsErased";
      reject (source plain "go" "@0 " "y") "DefinitionIsErased";
      reject (boxed "box go" "@0 " "box y") "!=< Bool";
      reject (boxed "box (λ _ → true)" "@0 " "y") "cannot match");
  it "should retry a local split whose index moved to another helper" (fun () ->
      let source signature body proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data At : Nat → Set where
  here : ∀ {n} → At (suc n)

pass : ∀ {n} → (At n → Nat) → At n → Nat
pass f = f

test : %s
  where
    local : At _ → Nat
    local here = %s
    next = pass local
%s
|}
          signature body proof
      in
      let used = source "At (suc zero) → Nat\ntest = next" in
      let proof = "law : test here ≡ zero\nlaw = refl" in
      accepts ~bare:true (used "zero" proof);
      rejects ~bare:true (used "suc zero" proof) "!=<";
      rejects ~bare:true (used "local here" "") "termination checking failed";
      rejects ~bare:true (used "_" "") "unsolved metavariable";
      rejects ~bare:true
        (source "Nat\ntest = zero" "zero" "")
        "cannot decide whether the constructor here applies");
  it "should retry a split whose local type family is still pending" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source body =
        Printf.sprintf
          {|
open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
Obj : {ℓ : Level} → Set (lsuc ℓ)
Obj {ℓ} = Σ (Set ℓ) (λ X → Σ X (λ _ → X))
module _ {ℓ : Level} where
  check : (a : Obj {ℓ}) → Nat
  check a = run a (make a)
    where
    Ar : Obj → Set ℓ
    Ar (X , x , _) = Σ X (λ _ → X)
    make : (a : Obj) → Ar a
    make (X , x , y) = x , y
    run : (a : Obj) → Ar a → Nat
    run a (x , y) = %s
|}
          body
      in
      accepts ~options ~bare:true
        (source "0" ^ "proof : check (Nat , 0 , 0) ≡ 0\nproof = refl\n");
      let reject body = rejects ~options ~bare:true (source body) in
      reject "x" "!=< Nat";
      reject "_" "unsolved metavariable";
      reject "run a (x , y)" "termination checking failed for run";
      reject "check a" "termination checking failed for check");
  it "should infer a local pair pattern from its dependent result family"
    (fun () ->
      let helper lhs body =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
infixr 4 _,_
record Pair (X : Set) (Y : X → Set) : Set where
  constructor _,_
  field
    fst : X
    snd : Y fst
open Pair
postulate
  P : Nat → Set
  Q : Nat → Set
  g : (x : Nat) → P x → P x
  gg : (x : Nat) (p : P x) → g x (g x p) ≡ p
  ap : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
A = Pair Nat P
B = Pair A (λ a → Q (fst a))
step : B → B
step ((x , p) , i) = (x , g x p) , i
test : (b : B) → %s ≡ b
test = helper
 where
  helper = λ ((x , p) , i) → %s
|}
          lhs body
      in
      let source lhs index proof =
        helper lhs (Printf.sprintf "ap (λ z → (%s , z) , i) (%s)" index proof)
      in
      let twice = source "step (step b)" in
      accepts ~bare:true (twice "x" "gg x p");
      rejects ~bare:true (twice "x" "refl") "!=<";
      rejects ~bare:true (twice "x" "_") "unsolved metavariable";
      rejects ~bare:true (twice "suc x" "gg x p") "!=<";
      rejects ~bare:true (source "step b" "x" "gg x p") "!=<";
      rejects ~bare:true
        (helper "step (step b)" "test ((x , p) , i)")
        "termination checking failed");
  it "should infer a bare alias with its hidden carrier and universe" (fun () ->
      let source quantifier last =
        Printf.sprintf
          {|open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Bool using (Bool; true)
identity : %s → A → A
identity x = x
alias : _
alias = identity
first : Nat
first = alias zero
second : %s
second = alias true
|}
          quantifier last
      in
      List.iter
        (fun quantifier ->
          accepts ~bare:true (source quantifier "Bool");
          rejects ~bare:true (source quantifier "Nat") "Bool !=< Nat")
        [ "{A : Set}"; "∀ {ℓ} {A : Set ℓ}" ];
      let family = "P = ∀ {ℓ} → Set ℓ → Set ℓ\n" in
      accepts ~bare:true (family ^ "alias : _\nalias = P\n");
      rejects ~bare:true (family ^ "alias : Set _\nalias = P\n") "Setω !=< Set";
      rejects ~bare:true "alias : _\nalias = _\n" "unsolved metavariable");
  it "should preserve the hidden arguments of a projected local alias"
    (fun () ->
      let source call =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
P = Σ ℕ (λ _ → {x y : ℕ} → x ≡ y)
test : P → 0 ≡ 1
test p = %s
  where
    h : _
    h = snd p
|}
          call
      in
      accepts (source "h {0} {1}");
      rejects (source "h {1} {0}") "!=<";
      rejects (source "h {0} {true}") "Bool !=< Nat";
      let constant signature =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma
P = Σ ℕ (λ _ → {x y : ℕ} → ℕ)
test : P → ℕ
test p = h {0} {1}
  where
    h : %s
    h = snd p
|}
          signature
      in
      accepts (constant "_");
      rejects (constant "{x y : ℕ} → ℕ") "unsolved metavariable");
  it "should let a use determine whether a local lambda describes a path"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source binder target =
        Printf.sprintf
          {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Primitive.Cubical using (I)

use : {x y : Nat} → x ≡ y → x ≡ y
use p = p

test : (f g : Nat → Nat) → f ≡ g → %s
test f g p = let inv = (λ %s → p t zero) in use inv
|}
          target binder
      in
      let path = "f zero ≡ g zero" in
      accepts ~bare:true ~options (source "t" path);
      rejects ~bare:true ~options (source "t" "g zero ≡ f zero") "f 0 != g 0";
      rejects ~bare:true ~options (source "(t : I)" path) "I → Nat !=<";
      let ordinary target body =
        Printf.sprintf
          {|open import Agda.Builtin.Nat using (Nat; zero)
test : (f : Nat → Nat → Nat) → %s
test f = let inv = (λ t → f t zero) in %s
|}
          target body
      in
      accepts ~bare:true ~options (ordinary "Nat → Nat" "inv");
      rejects ~bare:true ~options
        (ordinary "Nat" "inv zero")
        "unsolved constraint");
  it "should infer a projected case motive from a path over a sibling field"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source sort right =
        Printf.sprintf
          {|open import Agda.Primitive using (SSet)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Cubical.Path using (_≡_)

case_return_of_ : ∀ {A : Set} (x : A) (B : A → %s) → (∀ y → B y) → B x
case x return B of f = f x

data Either (A B : Set) : Set where
  left : A → Either A B
  right : B → Either A B

record R (n : Nat) : Set where
  field
    rem : Nat
    b : Either (rem ≡ zero) (rem ≡ zero)
open R using (rem; b)

module _ (n : Nat) (r : R n) where
  pick : Nat → r .rem ≡ zero
  pick x = case r .b return _ of λ
    { (left q) → q
    ; (right q) → %s }
|}
          sort right
      in
      accepts ~bare:true ~options (source "Set" "q");
      rejects ~bare:true ~options (source "SSet" "q") "Set !=< SSet";
      rejects ~bare:true ~options (source "Set" "zero") "Nat !=<");
  it "should retain the index of a pair field under a local path" (fun () ->
      let source endpoint =
        Printf.sprintf
          {|{-# OPTIONS --cubical --lossy-unification #-}
module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)

data Tree : Set where
  leaf : Tree
  branch : (Nat → Tree) → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero k = leaf
grow (suc n) k = fork (grow n k) (grow n (suc k))
data Box (t : Tree) : Set where
  box : Box t
f : Nat → Tree
f k = branch (λ _ → grow 10 k)
test : Nat → zero ≡ zero
test k = helper (box , zero) where
  helper : Σ (Box (f k)) (λ _ → Nat) → zero ≡ zero
  helper (x , y) = answer x where
    answer : Box (f k) → zero ≡ zero
    answer _ i = %s
|}
          endpoint
      in
      List.iter
        (fun mode ->
          let check fuel endpoint =
            Check.run ~eval_mode:mode ~max_steps:fuel ~path:"Demo.agda"
              (Source.of_string (source endpoint))
          in
          Test.require
            (Result.is_ok (check 5_000 "zero"))
            "expected a compact signature";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 100 "zero")).kind;
          let error = Result.get_error (check 5_000 "suc zero") in
          Test.assert_eq ~expected:Check.Typing error.kind;
          Test.require
            (Test.contains error.message "at the endpoint i0")
            error.message)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should infer the carrier of a local path before applying its motive"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source boundary =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data One : Set where
  one : One
data Other : Set where
  one : Other
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
J : {A : Set} {x : A} (P : (y : A) → x ≡ y → Set) → P x refl → {y : A} (p : x ≡ y) → P y p
J P d p = primTransp (λ i → P (p i) (λ j → p (primIMin i j))) i0 d
pt : One
pt = one
law : (p : pt ≡ pt) → |}
        ^ boundary ^ "\nlaw = f where\n  f : (p : one ≡ one) → " ^ boundary
        ^ "\n  f p i = J (λ { one q → refl ≡ q }) refl p i\n"
      in
      accepts ~bare:true ~options (source "refl ≡ p");
      rejects ~bare:true ~options (source "p ≡ refl") "at the endpoint i0");
  it "should split into a fibrant function before inferring its result level"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source sort domain =
        Printf.sprintf
          {|import Agda.Primitive as P
open import Agda.Builtin.Bool using (Bool; true; false)

data Box (ℓ : P.Level) : %s ℓ where
  box : Box ℓ

use : ∀ {ℓ} → (Bool → %s → Box ℓ) → Bool
use f = true

small : Box P.lzero
small = box

test : Bool
test = use (λ { true → λ _ → small ; false → λ _ → small })
|}
          sort domain
      in
      accepts ~bare:true ~options (source "Set" "Bool");
      List.iter
        (fun s -> rejects ~bare:true ~options s "Cannot eliminate fibrant type")
        [ source "P.SSet" "Bool"; source "Set" "P.SSet" ]);
  it "should infer a local split motive before checking its fibrancy" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --guardedness #-}\n" in
      let source target first rest =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
test : (f : Nat → Nat) → Nat → |}
        ^ target
        ^ {|
test f n = disc (f n) (λ _ → f n) where
  disc : ∀ m → f n ≡ m → _
  disc zero b = |}
        ^ first ^ "\n" ^ rest
      in
      let suc body = "  disc (suc _) b = " ^ body ^ "\n" in
      accepts ~bare:true ~options (source "Bool" "true" (suc "false"));
      rejects ~bare:true ~options
        (source "SSet₁" "SSet" (suc "SSet"))
        "Cannot eliminate fibrant type";
      rejects ~bare:true ~options (source "Bool" "true" "")
        "incomplete pattern matching";
      rejects ~bare:true ~options
        (source "Bool" "true" (suc "zero"))
        "Nat !=< Bool");
  it "should infer a local with-clause motive from its enclosing use" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(motive = "_") target first rest =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
test : (Bool → Bool) → Bool → |}
        ^ target ^ {|
test f b = helper where
  helper : |} ^ motive
        ^ {|
  helper with f b
  ... | true = |} ^ first ^ "\n" ^ rest
      in
      let otherwise value = "  ... | false = " ^ value ^ "\n" in
      accepts ~bare:true ~options (source "Nat" "0" (otherwise "1"));
      rejects ~bare:true ~options
        (source ~motive:"SSet₁" "SSet₁" "SSet" (otherwise "SSet"))
        "Cannot eliminate fibrant type";
      rejects ~bare:true ~options
        (source "SSet₁" "SSet" (otherwise "SSet"))
        "SSet₂ !=< Set";
      rejects ~bare:true ~options (source "Nat" "0" "")
        "incomplete pattern matching";
      rejects ~bare:true ~options
        (source "Nat" "0" (otherwise "true"))
        "Bool !=< Nat";
      rejects ~bare:true ~options
        (source "Nat" "0" (otherwise "helper"))
        "termination checking failed");
  it "should check a local untyped lambda against the enclosing path" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical
|}
        ^ body
      in
      let path end_ =
        source ("p : zero ≡ " ^ end_ ^ "\np = f where\n  f = λ i → zero\n")
      in
      accepts ~bare:true ~options (path "zero");
      rejects ~bare:true ~options (path "suc zero") "0 != 1";
      rejects ~bare:true ~options
        (source "f : I → Nat\nf i = zero\np : zero ≡ zero\np = f\n")
        "I → Nat !=<";
      rejects ~bare:true ~options
        (source "p : zero ≡ zero\np i = zero where\n  f = λ i → ?\n")
        "unsolved");
  it "should check both nested point endpoints after terminating the recursor"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let count left right value =
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

data T : Set where
  leaf : T
  node : T → T
  step : (x : T) → |}
        ^ left ^ " ≡ " ^ right
        ^ {|

count : T → Nat
count leaf = zero
count (node x) = suc (count x)
count (step x i) = |}
        ^ value ^ "\n"
      in
      let twice = "node (node x)" and two = "suc (suc (count x))" in
      accepts ~options ~bare:true (count twice twice two);
      let reject = rejects ~options ~bare:true in
      reject (count twice twice "suc (count x)") "at the endpoint i0";
      reject (count twice "node x" two) "unsolved constraint";
      reject (count "node x" twice two) "unsolved constraint";
      reject (count twice twice "suc (suc zero)") "unsolved constraint";
      reject
        (count twice twice "suc (suc (count (step x i)))")
        "termination checking failed";
      reject (count twice twice "suc (suc _)") "unsolved metavariable");
  it "should infer a forward signature from a later clause of its mutual block"
    (fun () ->
      let declarations = "f : _ → Bool\ng : ℕ → Bool\n" in
      accepts (declarations ^ "f _ = true\ng n = f n\n");
      accepts
        (declarations ^ "h : ℕ → Bool\nf _ = true\nh _ = true\ng n = f n\n");
      rejects (declarations ^ "f _ = true\ng n = f (f n)\n") "Nat !=< Bool");
  it "should wait for the split that makes a projected argument neutral"
    (fun () ->
      let source target proof clauses =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)

subst : ∀ {x y : Nat} → (P : Nat → Set) → x ≡ y → P x → P y
subst P refl p = p
postulate R : Nat → Nat → Set

mutual
  go : Nat → Σ Nat (λ _ → Nat)
  f : (k n : Nat) → fst (go k) ≡ 0 → R n (fst (go k)) → R n %s
  f k n eq r = subst (λ x → R _ x) eq %s
  %s
|}
          target proof clauses
      in
      let split = "go 0 = 0 , 0\n  go (suc k) = go k" in
      accepts ~bare:true (source "0" "r" split);
      let reject = rejects ~bare:true in
      reject (source "0" "r" "go k = 0 , 0") "unsolved metavariable";
      reject (source "0" "_" split) "unsolved metavariable";
      reject (source "1" "r" split) "!=<";
      reject
        (source "0" "r" "go 0 = 0 , 0\n  go (suc k) = go (suc k)")
        "termination checking failed");
  it
    "should require signature and body holes to be solved before leaving the \
     block" (fun () ->
      let rejects_open source = rejects source "unsolved metavariable" in
      rejects_open "f : _ → Bool\ng : ℕ → Bool\nf _ = true\ng n = true\n";
      rejects_open "f : _ → Bool\ng : ℕ → Bool\nf _ = _\ng n = f n\n";
      rejects_open "f : _ → Bool\nf _ = true\ng : ℕ → Bool\ng n = f n\n");
  it "should use captured evidence only inside a dotted let value" (fun () ->
      let local body =
        "ignore : .ℕ → ℕ\nignore _ = zero\nf : .ℕ → ℕ\nf x = " ^ body ^ "\n"
      in
      accepts (local "let .p : ℕ; p = suc x in ignore p");
      accepts (local "let .p : ℕ; p = let q : ℕ; q = suc x in q in ignore p");
      accepts (local "let .p : .ℕ → ℕ; p y = suc x in ignore (p x)");
      rejects (local "let .p : ℕ; p = suc x in p") "p is declared irrelevant";
      List.iter
        (fun body -> rejects (local body) "x is irrelevant")
        [
          "let .p : ℕ; p = suc x in suc x";
          "let .p : ℕ; p = suc x; q : ℕ; q = suc x in ignore p";
          "let p : ℕ; p = suc x in ignore p";
          "ignore p\n  where\n    .p : ℕ\n    p = suc x";
        ];
      rejects ".f : .ℕ → ℕ\nf x = suc x\n" "x is irrelevant");
  it "should preserve new irrelevant binders and captured erasure" (fun () ->
      let local body =
        "ignore : .ℕ → ℕ\nignore _ = zero\nf : .ℕ → ℕ\nf x = let .p : .ℕ → ℕ; "
        ^ body ^ " in ignore (p x)\n"
      in
      rejects (local "p y = suc y") "y is irrelevant";
      rejects (local "p = λ y → suc y") "y is irrelevant";
      rejects ~options:"{-# OPTIONS --erasure #-}\n"
        "ignore : .ℕ → ℕ\n\
         ignore _ = zero\n\
         f : (@0 x : ℕ) → ℕ\n\
         f x = let .p : ℕ; p = suc x in ignore p\n"
        "[VariableIsErased]")
