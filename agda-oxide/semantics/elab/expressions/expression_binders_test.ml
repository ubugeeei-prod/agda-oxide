let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should retain a named projection in the type of an inferred let"
    (fun () ->
      let source proj value proof =
        Printf.sprintf
          {|{-# OPTIONS --without-K --lossy-unification #-}
module test where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

postulate
  Pos : Bool → Set
  good : Pos true
Q = Σ Bool Pos
one : Q
one = true , good
to : Q → Bool
to x = fst x
postulate
  lift : {x y : Q} → %s x ≡ %s y → x ≡ y
  rel : Bool → Bool → Set
  step : (x y : Bool) → rel x y → rel x y
lt : Q → Q → Set
lt x y = rel (%s x) (%s y)
postulate small : lt one one
back : (B : Q → Set) {x y : Q} → y ≡ x → B x → B y
back B refl t = t

goal : (q : Q) → %s q ≡ %s → lt one q
goal q e =
  let l = small
  in back (lt one) (lift e) (step _ _ %s)
|}
          proj proj proj proj proj value proof
      in
      accepts ~bare:true (source "to" "true" "l");
      rejects ~bare:true (source "fst" "true" "l") "unsolved metavariable";
      rejects ~bare:true (source "to" "true" "_") "unsolved metavariable";
      rejects ~bare:true (source "to" "false" "l") "!=<");
  it "should infer a lambda domain through a sealed family" (fun () ->
      let source last =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
opaque
  R : Bool → Bool → Bool → Set
  R _ _ _ = Bool
  consume : ∀ {a} → R a true true → Bool
  consume _ = true
  make : ∀ {b} → R true b %s
  make = false

test : Bool → Bool
test = let lemma = λ h → consume h in λ x → lemma make
|}
          last
      in
      accepts ~bare:true (source "true");
      rejects ~bare:true (source "false")
        "R true true false !=< R true true true");
  it "should keep a local pair and its projections over a completed family"
    (fun () ->
      let source result =
        Source.of_string
          ({|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree

grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = later (λ y → fork (grow n x) (grow n y))
build : Nat → Nat → Tree
build n = λ z → grow 14 z
record Box (v : Nat → Tree) : Set where
  constructor box

pair : Nat → Σ Nat (λ m → Box (build m))
pair n = n , box
tag : Nat → Nat
tag n = let p = pair n in let m , b = p in m
check : (n : Nat) → tag n ≡ |}
         ^ result ^ {|
check n = refl
|})
      in
      List.iter
        (fun eval_mode ->
          let check max_steps result =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda" (source result)
          in
          Test.require
            (Result.is_ok (check 3_000 "n"))
            "expanded an unused local family";
          Test.assert_eq ~expected:Check.Typing
            (Result.get_error (check 3_000 "suc n")).kind;
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 100 "n")).kind)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should keep a completed family in a lifted where signature" (fun () ->
      let source depth arg suffix =
        Source.of_string
          (Printf.sprintf
             {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = later (λ y → fork (grow n x) (grow n y))
build : Nat → Nat → Tree
build n = λ z → fork (leaf n) (grow %d z)
data Box (v : Nat → Tree) : Set where
  box : Box v
make : (n : Nat) → Box (build n)
make n = box
check : (n : Nat) → Box (build n)
check n = p
  where
    p = make %s
%s|}
             depth arg suffix)
      in
      let escape = "escape : (n : Nat) → Box (build n)\nescape n = p\n" in
      List.iter
        (fun eval_mode ->
          let check max_steps depth arg suffix =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
              (source depth arg suffix)
          in
          Test.require
            (Result.is_ok (check 3_500 12 "n" ""))
            "expanded the inferred where type";
          Test.assert_eq ~expected:Check.Typing
            (Result.get_error (check 3_500 3 "(suc n)" "")).kind;
          let error = Result.get_error (check 3_500 12 "n" escape) in
          Test.assert_eq ~expected:Check.Typing error.kind;
          Test.assert_eq ~expected:"not in scope: p" error.message;
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 100 12 "n" "")).kind)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should check grouped unrestricted pair patterns against the domain"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source domain =
        Printf.sprintf
          {|
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (Nat)
P = Σ Nat (λ _ → Nat)
fst : %s → Nat
fst = λ (@ω (a , b)) → a
third : Nat → Nat → P → Nat
third = λ (@ω x y p@(a , b)) → b
|}
          domain
      in
      accepts ~bare:true ~options (source "P");
      rejects ~bare:true ~options (source "@0 P") "WrongQuantityInLambda");
  it "should infer a hidden domain projected through an instance carrier"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source argument =
        {|
open import Agda.Primitive
open import Agda.Builtin.Sigma
record Underlying {ℓ} (T : Set ℓ) : Setω where
  field
    level : Level
    El : T → Set level
open Underlying ⦃ ... ⦄
instance
  types : ∀ {ℓ} → Underlying (Set ℓ)
  types {ℓ} .Underlying.level = ℓ
  types .Underlying.El A = A
record Pack {a b r} (A : Set a) ⦃ _ : Underlying A ⦄ (B : Set b) (R : Set r) : Setω where
  field pack : (X : A) (F : El X → B) → R
  syntax pack X (λ x → F) = Pack[ x ∈ X ] F
open Pack ⦃ ... ⦄
instance
  sums : ∀ {a b} {A : Set a} ⦃ u : Underlying A ⦄ → Pack A (Set b) (Set (Underlying.level u ⊔ b))
  sums .Pack.pack X = Σ (El X)
record WESet (o ℓ : Level) : Set (lsuc (o ⊔ ℓ)) where
  no-eta-equality
  field
    Ob : Set o
    _<_ : Ob → Ob → Set ℓ
Ordinal : ∀ ℓ → Set (lsuc ℓ)
Ordinal ℓ = Pack[ W ∈ WESet ℓ ℓ ] (∀ {x} → WESet._<_ W x |}
        ^ argument ^ ")\n"
      in
      accepts ~bare:true ~options (source "x");
      rejects ~bare:true ~options (source "W") "!=<");
  it "should wait for a later equality before splitting a blocked record domain"
    (fun () ->
      let options = "{-# OPTIONS --rewriting #-}\n" in
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality.Rewrite
record Pair : Set where
  constructor _,_
  field
    fst snd : Nat
postulate
  T : Set
  W V : T → Set
  pair : T
  decode : V pair ≡ Pair
{-# REWRITE decode #-}
postulate
  bind : {A : T} → W A → (V A → Nat) → Nat
  select : {B : Set} {x y : B} → (f : B → Nat) → x ≡ y → f x ≡ f y
  w : W pair
  w′ : W pair
  eq : w ≡ w′
test : bind w (λ (x , _) → x) ≡ bind w′ (λ (x , _) → x)
test = select (λ e → bind e λ (l , _) → %s) eq
|}
          result
      in
      accepts ~bare:true ~options (source "l");
      rejects ~bare:true ~options (source "Pair") "Set !=< Nat");
  it "should check explicit unrestricted lambda binders against their domains"
    (fun () ->
      let source body =
        "open import Agda.Builtin.Nat using (Nat; zero)\n" ^ body
      in
      let options = "{-# OPTIONS --no-erasure --warning=error #-}\n" in
      accepts ~bare:true ~options
        (source
           "f : (@ω n : Nat) → {@ω p q : Nat} → Nat → Nat\n\
            f = λ n {@ω p q : Nat} (@plenty _ : Nat) → p");
      accepts ~bare:true ~options
        (source "f = λ {@ω p q : Nat} (@ω _ : Nat) → q");
      let options = "{-# OPTIONS --erasure --warning=error #-}\n" in
      accepts ~bare:true ~options
        (source "f : (@0 n : Nat) → Nat\nf = λ n → zero");
      List.iter
        (fun body ->
          rejects ~bare:true ~options (source body) "WrongQuantityInLambda")
        [
          "f : (@0 n : Nat) → Nat\nf = λ (@ω n : Nat) → zero";
          "f : Nat → {@0 n : Nat} → Nat\nf = λ x {@plenty n} → zero";
        ];
      rejects ~bare:true ~options
        (source "f : Nat → Nat\nf = λ (@0 n : Nat) → zero")
        "an erased lambda binder");
  it "should preserve erased binders when inferring a function type" (fun () ->
      let options = "{-# OPTIONS --erasure --without-K #-}\n" in
      let source body =
        {|
open import Agda.Builtin.Bool using (Bool)
postulate
  use : {A : Set} → A → A → Bool
  f : {@0 x : Bool} → Bool
test : Bool
test = use (λ (@0 x) → |}
        ^ body ^ ") (λ (@0 y) → f {y})\n"
      in
      accepts ~bare:true ~options (source "f {x}");
      rejects ~bare:true ~options (source "x") "VariableIsErased");
  it "should infer an interval sort for a written domain hole" (fun () ->
      let source body =
        {|
open import Agda.Primitive.Cubical using (Partial; primIMax)
open import Agda.Builtin.Nat using (Nat; zero)
|}
        ^ body
      in
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      accepts ~bare:true ~options
        (source "f : (i j : _) → Partial (primIMax i j) Nat\nf i j _ = zero");
      accepts ~bare:true ~options
        (source "f : {i : _} → Partial i Nat\nf _ = zero");
      rejects ~bare:true ~options
        (source "f : (i j : _) → Partial i Nat\nf i j _ = j")
        "I !=< Nat";
      rejects ~bare:true ~options
        (source "f : (i : _) → Nat\nf i = zero")
        "unsolved metavariable");
  it "should recover a type operator when its section was pruned" (fun () ->
      let source proof =
        Printf.sprintf
          {|{-# OPTIONS --without-K --lossy-unification #-}
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Primitive using (Level; lsuc)

next : Set → Level → Level
next P u = lsuc u

postulate Op : {l : Level} → Nat → Set l → Set l
opaque
  bound : Nat → Nat → Σ Nat (λ _ → Nat)
  bound x y = x , y
select : Set → Nat → Nat
select P n = fst (bound n n)
F : Set → (Nat → Set) → Nat → Set
F P Q n = Op (select P n) (Q n)

data Wrap (l : Level) (A : Set) : Set where
  hold : A → Wrap l A

box : {A : Set} → A → A
box x = x

goal : (P : Set) (u : Level) (Q : Nat → Set) (f : ∀ x → Wrap (next P u) (F P Q x))
       (x : Nat) → Σ Nat (λ i → Wrap (next P u) (F P Q i))
goal P u Q f = aux
  where
    aux : Nat → _
    aux x = box (x , %s)
|}
          proof
      in
      accepts ~bare:true (source "f x");
      rejects ~bare:true (source "f (suc x)") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should infer an existential pair through a projected opaque operation"
    (fun () ->
      let source proof =
        Printf.sprintf
          {|{-# OPTIONS --lossy-unification #-}
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit

infixr 4 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

postulate X : Set
Q = X × X
Box = Q × ⊤
abstract opaque
  half : Box → Box
  half x = x
postulate
  R : Q → Set
  add : Q → Q → Q
  h : Q → X
sub : Q → Q → Q
sub x y = fst x , h y
postulate
  right : (x y : Q) → x ≡ add y (sub x y)
  ok : (q : Q) → R q
  Tr : Set → Set
  intro : {A : Set} {B : A → Set} (a : A) → B a → Tr (Σ A B)

module _ (v : Q) where
  sum : Q → Set
  sum q = Tr (Σ (Q × Q) (λ (p , r) → R p × R r × (q ≡ add p r)))
  test : (q x y : Q) → sum q
  test q x z =
    let w@(y , _) = half (z , tt)
    in intro (sub x y , sub q (sub x y))
      (ok (sub x y) , ok (sub q (sub x y)) , %s)
|}
          proof
      in
      accepts ~bare:true (source "right q (sub x y)");
      rejects ~bare:true (source "right v (sub x y)") "!=<";
      rejects ~bare:true (source "right q (sub x v)") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should expose a projected local result before checking a second binder"
    (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source result target use forward tail =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Bool using (Bool)
record Pack : Set₁ where
  constructor pack
  field C : Set
        key : Nat
postulate
  ext : {p q : Pack} → (Pack.C p → Pack.C q) → (Pack.C q → Pack.C p) → p ≡ q
test : pack %s zero ≡ pack %s zero
test = %s
  where
  h = ext (λ %s) (λ %s)
|}
          result target use forward tail
      in
      let typed = "(x : Nat) (y : Bool) → x" in
      let package result use = source result "Nat" use "_ → zero" in
      let fn = "(Bool → Nat)" in
      let check = package fn "h" in
      let maps = source fn fn "h" in
      accepts ~options ~bare:true (check typed);
      accepts ~options ~bare:true (check "x y → x");
      accepts ~options ~bare:true (maps "f x → f x" "g y → g y");
      List.iter
        (fun body -> rejects ~options ~bare:true body "!=<")
        [
          check "(x : Bool) (y : Bool) → x";
          check "(x : Nat) (y : Nat) → x";
          check "(x : Nat) (y : Bool) → y";
          package "Bool" "h" typed;
          maps "f x → f zero" "g y → g y";
          maps "f x → f x" "g y → g zero";
        ];
      rejects ~options ~bare:true
        (package fn "ext (λ _ → zero) (λ x _ → x)" typed)
        "unsolved metavariable");
  it "should introduce an expected instance before checking a let" (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
record Evidence : Set where
  constructor ev
  field key : Nat
it : {{i : Evidence}} → Evidence
it {{i}} = i
use : ({{i : Evidence}} → Nat) → Nat
use f = f {{ev zero}}
test : ({{i : Evidence}} → Σ Nat (λ _ → Nat)) → Nat
test hyp = |}
      in
      let check body = accepts ~bare:true (source ^ body ^ "\n") in
      check "use (let x , y = hyp in x)";
      check "use (let x = Evidence.key it in x)";
      check "use (λ {{i}} → let x , y = hyp in x)";
      rejects ~bare:true
        (source ^ "let x , y = hyp in x\n")
        "No instance of type Evidence";
      rejects ~bare:true
        (source ^ "use (let y = zero in λ {{i}} → y)\n")
        "a lambda cannot have the type Nat");
  it "should ensure that lambdas need a function type" (fun () ->
      rejects "bad : ℕ\nbad = λ x → x\n" "a lambda cannot have the type";
      accepts "f : ℕ → ℕ → ℕ\nf = λ x y → x + y\n";
      accepts "f : (A : Set) → A → A\nf = λ A (x : A) → x\n";
      rejects "f : (A : Set) → A → A\nf = λ A (x : ℕ) → x\n" "!=<";
      (* Without an expected type the binder's type is found from its use. *)
      accepts "a : (λ x → x + 1) 1 ≡ 2\na = refl\n");
  it "should check dependent record binders through lexical projections"
    (fun () ->
      let body =
        {|
open import Agda.Builtin.Sigma

second : (A : Set) (B : A → Set) (p : Σ A B) → B (fst p)
second = λ A B (_ , y) → y

neutral : (p : Σ ℕ (λ _ → Bool)) → second ℕ (λ _ → Bool) p ≡ snd p
neutral p = refl

nested : ℕ → Σ ℕ (λ _ → Σ ℕ (λ _ → ℕ)) → ℕ → ℕ
nested x = λ (x , (y , z)) tail → x + y + z + tail

nested-value : nested 10 (1 , (2 , 3)) 4 ≡ 10
nested-value = refl

typed : Σ ℕ (λ _ → ℕ) → ℕ
typed = λ ((x , y) : Σ ℕ (λ _ → ℕ)) → y

typed-value : typed (2 , 3) ≡ 3
typed-value = refl
|}
      in
      accepts body;
      rejects (body ^ "bad : ℕ\nbad = y\n") "not in scope: y");
  it "should reject refutable, repeated, or irrelevant lambda patterns"
    (fun () ->
      rejects "bad : ℕ → ℕ\nbad = λ (suc n) → n\n"
        "needs the constructor of a record with eta";
      rejects
        {|
record R : Set where
  no-eta-equality
  constructor wrap
  field
    value : ℕ

bad : R → ℕ
bad = λ (wrap v) → v
|}
        "needs the constructor of a record with eta";
      rejects
        {|
open import Agda.Builtin.Sigma
bad : Σ ℕ (λ _ → ℕ) → ℕ
bad = λ (x , x) → x
|}
        "repeated pattern variable: x";
      rejects
        {|
record Secret : Set where
  constructor pack
  field
    .hidden : ℕ

bad : Secret → ℕ
bad = λ (pack hidden) → hidden
|}
        "hidden is declared irrelevant";
      rejects
        {|
record Secret : Set where
  constructor pack
  field
    value : ℕ
    .hidden : ℕ
bad : ℕ
bad = (λ .((pack n p) : Secret) → n) (pack 1 2)
|}
        "an irrelevant pattern in a lambda binder";
      rejects
        {|
open import Agda.Builtin.Sigma
bad : .(Σ ℕ (λ _ → ℕ)) → ℕ
bad = λ (x , y) → x
|}
        "an irrelevant pattern in a lambda binder");
  it "should ensure that let and underscore are checked" (fun () ->
      accepts
        {|
a : ℕ
a = let x = 1 ; y = x + x in y * y
b : a ≡ 4
b = refl
c : ℕ
c = let f : ℕ → ℕ
        f n = suc n
    in f (f 0)
d : c ≡ 2
d = refl
pair : {A : Set} → A → A → List A
pair x y = x ∷ y ∷ []
e : List ℕ
e = pair {_} 1 2
|};
      rejects "a : ℕ\na = let x = true in x\n" "!=<";
      (* A let-bound function has a single clause. *)
      rejects
        "a : ℕ\n\
         a = let pred : ℕ → ℕ\n\
        \        pred zero = zero\n\
        \        pred (suc m) = m\n\
        \    in pred 3\n"
        "not a valid let binding";
      rejects
        "a : ℕ\n\
         a = let f : ℕ → ℕ\n\
        \        f n = m\n\
        \          where m = n\n\
        \    in f 3\n"
        "not a valid let binding";
      (* Its patterns are binders: only record constructors can match. *)
      let boxed declaration =
        declaration
        ^ "unbox : Box → ℕ\n\
           unbox b = let f : Box → ℕ\n\
          \              f (box n) = n\n\
          \          in f b\n"
      in
      rejects
        (boxed "data Box : Set where\n  box : ℕ → Box\n")
        "match only on a record constructor";
      accepts
        (boxed "record Box : Set where\n  constructor box\n  field unbox : ℕ\n");
      rejects
        "a : ℕ → ℕ\na m = let f : ℕ → ℕ\n          f .m = m\n      in f m\n"
        "not a valid let binding";
      (* An argument is not named by an as-pattern; one inside a record
         pattern is a binder of its own. *)
      let pairs pattern =
        "record P : Set where\n\
        \  constructor _,_\n\
        \  field\n\
        \    a b : ℕ\n\
         g : ℕ\n\
         g = let f : P → ℕ\n\
        \        f " ^ pattern ^ " = 0\n    in f (1 , 2)\n"
      in
      rejects (pairs "p@(x , y)") "an as-pattern cannot name an argument";
      rejects (pairs "p@_") "an as-pattern cannot name an argument";
      accepts (pairs "(x , p)");
      (* A let is not recursive: its own name means what it meant around
         the let. *)
      let shadowed body =
        "g : ℕ → ℕ\ng x = x\nh : ℕ → ℕ\nh y = let g : ℕ → ℕ\n          g z = "
        ^ body ^ "\n      in g y\n"
      in
      accepts (shadowed "g (suc z)");
      rejects
        "h : ℕ → ℕ\nh y = let k : ℕ → ℕ\n          k z = k z\n      in k y\n"
        "not in scope: k");
  it "should infer a proof domain from the use of a quantified variable"
    (fun () ->
      let options = "{-# OPTIONS --prop #-}\n" in
      let source goal =
        {|
postulate
  A : Prop
  B : Set
  f g : A → B
  ext : (|} ^ goal
        ^ ") → f ≡ g\n"
      in
      accepts ~options (source "∀ x → f x ≡ g x");
      accepts ~options (source "∀ (x : _) → f x ≡ g x");
      accepts ~options (source "∀ (x y : _) → f x ≡ g y");
      rejects ~options (source "∀ x → f x ≡ x") "A !=< B";
      rejects ~options (source "∀ x → B") "unsolved metavariable");
  it "should preserve the irrelevance of an inferred proof argument" (fun () ->
      accepts ~options:"{-# OPTIONS --prop #-}\n"
        {|
postulate
  A : Prop
  B : Set
  f g : A → B
  agree : ∀ x → f x ≡ g x
test : (x : A) → f x ≡ g x
test = agree
|});
  it "should infer proof relevance for a guarded function application"
    (fun () ->
      let options = "{-# OPTIONS --prop #-}\n" in
      let declarations =
        {|
postulate
  P Q : Prop
  B : Set
  cong : {A : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
|}
      in
      accepts ~options
        (declarations
       ^ {|
test : {f g : P → B} → f ≡ g → (u : P) → f u ≡ g u
test h u = cong (λ x → x u) h
|}
        );
      rejects ~options
        (declarations
       ^ {|
test : {f g : P → B} → f ≡ g → (u : Q) → {p : P} → f p ≡ g p
test h u {p} = cong (λ x → x u) h
|}
        )
        "!=<")
