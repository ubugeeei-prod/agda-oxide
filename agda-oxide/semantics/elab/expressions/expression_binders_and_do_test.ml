let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a pattern lambda over an erased type without reviving values"
    (fun () ->
      let source body =
        {|{-# OPTIONS --erasure #-}
module Test where
ok : {@0 A : Set} → (@0 y : A) → A → A
ok y = local
  where
  local = λ { x → |}
        ^ body ^ " }\n"
      in
      accepts ~bare:true (source "x");
      rejects ~bare:true (source "y") "Variable y is declared erased";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should wait for an erased input to a projection in a record field"
    (fun () ->
      let source field =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; fst; snd)
data Tag (@0 x : Bool) : Set where
  tag : Tag x
record R : Set where
  field val : Tag true
record Pack (A : Set) : Set where
  constructor pack
  field run : A → R
make : {A : Set} → (A → R) → Pack A
make = pack
T : Set
T = (@0 b : Bool) → Σ (Tag b) (λ _ → Bool)
test : Pack T
id : {A : Set} → A → A
id x = x
test = id (make (λ f → record { val = %s }))
|}
          field
      in
      accepts ~bare:true (source "f _ .fst");
      accepts ~bare:true (source "f true .fst");
      rejects ~bare:true (source "f false .fst") "!=<";
      rejects ~bare:true (source "f _ .snd") "!=<");
  it "should wait for a record pattern after erased inputs or another pattern"
    (fun () ->
      let source domain args directive result =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
open import Agda.Builtin.Bool using (Bool; true)
record Box (A : Set) : Set where
  no-eta-equality
  %s
  constructor box
  field value : A
use : {A : Set} → (Bool → A) → A
use f = f true
test : %s → Box Bool → Bool
test = use (λ f %s (box x) → %s)
|}
          directive domain args result
      in
      List.iter
        (fun example ->
          accepts ~bare:true (example "pattern" "x");
          rejects ~bare:true (example "" "x") "a pattern binder needs";
          rejects ~bare:true (example "pattern" "_") "unsolved metavariable")
        [ source "(@0 x y : Bool)" "(@0 _ _)"; source "Box Bool" "(box _)" ]);
  it "should retain erased types in an inferred lambda domain" (fun () ->
      let source body =
        {|{-# OPTIONS --erasure --hidden-argument-puns #-}
module Test where
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Primitive using (Level)
postulate Erased : {a : Level} → @0 Set a → Set a
module M {a b : Level} where
  test : {@0 A : Set a} {@0 B : Set b} {@0 f : A → B} → (@0 g : B → A) → Set b
  test {f} g = lemma g
    where
    lemma = λ (@0 h) → |}
        ^ body
      in
      accepts ~bare:true (source "Erased (∀ x → f (h x) ≡ x)");
      rejects ~bare:true
        (source "∀ x → f (h x) ≡ x")
        "Variable f is declared erased";
      rejects ~bare:true
        (source "Erased (∀ x → f (h x) ≡ _)")
        "unsolved metavariable");
  it "should infer an eta record motive before its pair of indices" (fun () ->
      let source pattern body =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Test where
open import Agda.Builtin.Sigma using (Σ; _,_)
infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
data Empty : Set where
data Either (A B : Set) : Set where
  yes : A → Either A B
  no : B → Either A B
Dec : {A : Set} → (A → Set) → A → Set
Dec {A} P x = Either (P x) ((y : A) → P y → Empty)
private variable
  A : Set
  P Q : A → Set
  x y : A
both : Dec P x → Dec Q y → Dec (λ (%s) → P u × Q v) (x , y)
both (no f) _ = no (λ _ (p , _) → f _ p)
both (yes _) (no g) = no (λ _ (_ , q) → %s)
both (yes p) (yes q) = yes (p , q)
|}
          pattern body
      in
      List.iter
        (fun pattern ->
          accepts ~bare:true (source pattern "g _ q");
          rejects ~bare:true (source pattern "g _ _") "unsolved metavariable";
          rejects ~bare:true (source pattern "g _ g") "!=<")
        [ "u , v"; "_,_ u v" ]);
  it "should wait for equality to fix a record pattern in a motive" (fun () ->
      let source directive body =
        Printf.sprintf
          {|module Test where
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
record R (A : Set) : Set where
  no-eta-equality
  %s
  constructor mk
  field b : A
subst : {A : Set} {x y : A} → (P : A → Set) → x ≡ y → P x → P y
subst P refl p = p
wrap : {x y : Bool} → x ≡ y → mk x ≡ mk y
wrap refl = refl
test : {x y : Bool} (P : Bool → Set) → x ≡ y → P x → P y
test P eq = subst (λ (mk b) → %s) (wrap eq)
|}
          directive body
      in
      accepts ~bare:true (source "pattern" "P b");
      rejects ~bare:true (source "" "P b") "a pattern binder needs";
      rejects ~bare:true (source "pattern" "P true") "!=<";
      rejects ~bare:true (source "pattern" "_") "unsolved metavariable");
  it "should bind the fields of a qualified record constructor in a let"
    (fun () ->
      let source body =
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
module UI where
  record R : Set where
    constructor mk
    field
      {hidden} : Nat
      x y : Nat
  id : R → R
  id x = x
  data D : Set where
    c : Nat → D
    d : D
  record S : Set where
    constructor pair
    field a b : Nat
open UI using (R)
module L = UI
|}
        ^ body
      in
      let sample pattern value n =
        source
          (Printf.sprintf
             {|f : R → Nat
f = λ r → let %s = UI.id r in %s
check : f (UI.mk {0} 1 2) ≡ %d
check = refl
|}
             pattern value n)
      in
      accepts ~bare:true (sample "UI.mk x y" "y" 2);
      accepts ~bare:true (sample "L.mk {n} x y" "n" 0);
      accepts ~bare:true
        (source
           {|f : R → Nat
f r = let a = r
          UI.mk x y = UI.id a
          UI.mk z u = UI.mk {0} y x
      in u
check : f (UI.mk {0} 1 2) ≡ 1
check = refl
|});
      let reject pattern = rejects ~bare:true (sample pattern "x" 1) in
      reject "UI.id x" "expected a function clause";
      reject "L.unknown x" "expected a function clause";
      reject "UI.pair x y" "record with eta";
      reject "UI.mk x x" "repeated pattern variable";
      reject "UI.mk x" "too few arguments";
      reject "UI.mk {bad = a} x y" "unexpected hidden pattern";
      rejects ~bare:true (sample "UI.mk x y" "y" 1) "!=<";
      rejects ~bare:true
        (source "f : UI.D → Nat\nf = λ r → let UI.c x = r in x\n")
        "record with eta";
      rejects ~bare:true
        (source "f : R → Nat\nf r = y where\n  UI.mk x y = UI.id r\n")
        "expected a function clause");
  it "should resolve a bare constructor from a use of an untyped let" (fun () ->
      let source tail =
        {|module Demo where
data X : Set where c : X
data Y : Set where c : Y
use : X → Set
use _ = X
|}
        ^ tail
      in
      accepts ~bare:true (source "f : let a = c in use a\nf = X.c");
      accepts ~bare:true (source "f : Y\nf = let a = c in a");
      rejects ~bare:true (source "f : X\nf = let a = c in X.c") "ambiguous";
      rejects ~bare:true (source "f : let a = c in use a\nf = Y.c") "Y !=< X");
  it "should infer a dependent pair before matching the second fiber" (fun () ->
      let source result =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; suc)

Fiber : {A B : Set} → (A → B) → B → Set
Fiber f y = Σ _ λ x → f x ≡ y
Surj : {A B : Set} → (A → B) → Set
Surj f = ∀ y → Fiber f y

module Ops (C : Set) where
  _>>=_ : {A : Set} → A → (A → C) → C
  _>>=_ x f = f x

test : {A : Set} (B : A → Set) (gs : Σ (Nat → A) Surj)
       (f : ∀ a → Nat → B a) (t : ∀ a → Surj (f a)) →
       (p : Σ A B) → Σ Nat (λ i → B (fst gs i))
test B gs f t =
 let
   onto = λ (a , b) →
    let open Ops (Σ Nat (λ i → B (fst gs i)))
    in do
      (i , refl) ← snd gs a
      (j , refl) ← t a b
      %s
 in onto
|}
          result
      in
      accepts ~bare:true (source "i , b");
      rejects ~bare:true (source "i , j") "!=<";
      rejects ~bare:true (source "suc i , b") "!=<");
  it "should recover both arguments under a composed relation" (fun () ->
      let source ?(mode = " --lossy-unification") ?(operand = "a") y proof =
        Printf.sprintf
          {|{-# OPTIONS --without-K%s #-}
module test where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

postulate
  A : Set
  P : A → Set
  combine : A → A → A
  val : (a b : A) → P (combine a b)
  rel : A → A → Set
I = Σ A P
mul : I → I → I
mul (a , _) (b , _) = combine a b , val a b

record Prop' : Set₁ where
  constructor pack
  field prop : Set
open Prop'
open import Agda.Primitive using (Level; lzero)
get : {l : Level} → Prop' → Set
get z = prop z
bracket : I → A → Prop'
bracket (a , _) q = pack (rel q %s)
below : I → A → Set
below x q = get {lzero} (bracket x q)

postulate
  comm : (x y : I) → mul x y ≡ mul y x

tr : {A : Set} (B : A → Set) {x y : A} → x ≡ y → B x → B y
tr B refl t = t

compose : {A : Set} → ({x : A} → Prop' → Set) → (A → Prop') → A → Set
compose g f x = g {x} (f x)

goal : (x y : I) (q : A) →
  compose {Σ I (λ _ → I)} (λ {_} → get {lzero})
    (λ (a , b) → bracket (mul a b) q) (x , y) →
  compose {Σ I (λ _ → I)} (λ {_} → get {lzero})
    (λ (a , b) → bracket (mul a b) q) (%s , x)
goal x y q p = tr (λ j → below j q) (comm _ _) %s
|}
          mode operand y proof
      in
      accepts ~bare:true (source "y" "p");
      rejects ~bare:true (source "x" "p") "!=<";
      rejects ~bare:true (source "y" "_") "unsolved metavariable";
      rejects ~bare:true (source ~operand:"q" "y" "p") "unsolved metavariable";
      rejects ~bare:true (source ~mode:"" "y" "p") "unsolved metavariable");
  it "should infer a projected let receiver only at its checked field"
    (fun () ->
      let source ?(mode = " --lossy-unification")
          ?(pair = "combine a b , positive a b p q") ?(field = "fst")
          ?(value = "v") proof =
        Printf.sprintf
          {|{-# OPTIONS --without-K%s #-}
module test where
open import Agda.Builtin.Sigma
postulate
  A : Set
  P : A → Set
  combine : A → A → A
  positive : (a b : A) → P a → P b → P (combine a b)
  rel : A → A → Set

Q = Σ A P
to : Q → A
to x = fst x
min : Q → Q → Q
min (a , p) (b , q) = %s

both : Q → Q → Q
both x y = min x y
view : Q → Q → A
view x y = (both x y) .fst

lt : Q → Q → Set
lt x y = rel (%s x) (%s y)
postulate left : (x y : Q) → lt (min x y) x

goal : (x y : Q) → lt (min x y) x
goal x@(a , _) y =
  let z@(v , _) = min x y
      p : rel (%s) a
      p = %s
  in p
|}
          mode pair field field value proof
      in
      accepts ~bare:true (source "left _ _");
      rejects ~bare:true
        (source ~value:"view x y" "left _ _")
        "unsolved metavariable";
      rejects ~bare:true (source "left y y") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable";
      rejects ~bare:true (source ~mode:"" "left _ _") "unsolved metavariable";
      rejects ~bare:true (source ~field:"to" "left _ _") "unsolved metavariable";
      rejects ~bare:true
        (source ~pair:"a , p" "left _ _")
        "unsolved metavariable");
  it "should infer the action type before resolving a dependent format"
    (fun () ->
      let source args =
        {|open import Agda.Builtin.FromString
open import Agda.Builtin.String
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Char
postulate M : Set → Set
postulate action : M ℕ
instance
  text : IsString String
  text .IsString.Constraint _ = ⊤
  text .fromString s = s
Args : List Char → Set → Set
Args [] A = M A
Args (_ ∷ xs) A = ℕ → Args xs A
record Bind (F : ⊤ → ⊤ → Set → Set) : Set₁ where
  field _>>=_ : ∀ {A B i j k} → F i j A → (A → F j k B) → F i k B
open Bind {{...}}
postulate instance bindM : Bind (λ _ _ → M)
open import Agda.Builtin.Maybe using (Maybe)
postulate instance other : Bind (λ _ _ → Maybe)
postulate printf : {A : Set} → (s : String) → Args (primStringToList s) A
nested : M ⊤
nested = do
  x ← action
  y ← action
  printf "ab" |}
        ^ args ^ "\n"
      in
      accepts (source "x y");
      rejects (source "x true") "!=<";
      rejects (source "x _") "unsolved");
  it "should refresh earlier indices for a nested pattern continuation"
    (fun () ->
      let source result =
        {|open import Agda.Builtin.Unit
open import Agda.Builtin.Maybe using (Maybe)
postulate M : Set → Set
record Bind (F : ⊤ → ⊤ → Set → Set) : Set₁ where
  field _>>=_ : ∀ {A B i j k} → F i j A → (A → F j k B) → F i k B
open Bind {{...}}
postulate instance bindM : Bind (λ _ _ → M)
postulate instance other : Bind (λ _ _ → Maybe)
postulate erase : ℕ → ℕ
data Box : ℕ → Set where
  box : (n : ℕ) → Box (erase n)
postulate
  action : (n : ℕ) → M (Box n)
  eq : (x y : ℕ) → M (x ≡ y)
  done : {A : Set} → M A
nested : (a b : ℕ) → M ℕ
nested a b = do
  box (suc x) ← action a
    where box zero → done
  box y ← action b
  refl ← eq x y
  |}
        ^ result ^ "\n"
      in
      accepts (source "done");
      rejects (source "action b") "!=<";
      rejects (source "_") "unsolved");
  it "should apply do operands through in-scope operators" (fun () ->
      accepts
        {|
module _ (_>>=_ : ℕ → (ℕ → ℕ) → ℕ) (_>>_ : ℕ → ℕ → ℕ) where
  infixl 2 _>>_
  steps : ℕ → ℕ
  steps x = do
    x ← suc x
    3
    y <- suc x
    _ ← 9
    x + y

  same : (x : ℕ) → steps x ≡
         _>>=_ (suc x) (λ y → _>>_ 3 (_>>=_ (suc y) (λ z → _>>=_ 9 (λ _ → y + z))))
  same x = refl

single : (do ℕ)
single = do 7
|};
      accepts
        {|
apply : (F : Set → Set) → ({A : Set} → A → F A) →
        ({A B : Set} → F A → (A → F B) → F B) →
        {A B : Set} → F (A → B) → F A → F B
apply F wrap _>>=_ mf mx = do
  f ← mf
  x ← mx
  wrap (f x)
|};
      rejects
        "postulate\n  _>>=_ : ℕ → (ℕ → ℕ) → ℕ\nbad : ℕ\nbad = do\n  1\n  2\n"
        "not in scope for do notation: _>>_";
      rejects "bad : ℕ\nbad = do\n  x ← 1\n  x\n"
        "not in scope for do notation: _>>=_";
      rejects
        "postulate\n\
        \  _>>=_ : ℕ → (ℕ → ℕ) → ℕ\n\
         bad : ℕ\n\
         bad = do\n\
        \  x ← x\n\
        \  x\n"
        "not in scope: x";
      rejects
        "postulate\n\
        \  _>>=_ : ℕ → (ℕ → ℕ) → ℕ\n\
         bad : ℕ\n\
         bad = do\n\
        \  zero ← 1\n\
        \  zero\n"
        "incomplete pattern matching");
  it "should bind a hidden lambda argument by its name" (fun () ->
      let apply =
        {|
apply : ({A : Set} {B : ℕ} → ℕ) → ℕ
apply k = k {ℕ} {7}
|}
      in
      accepts
        (apply
       ^ {|
second : apply (λ {B = b} → b) ≡ 7
second = refl

both : ({x : ℕ} {y : ℕ} → ℕ → ℕ) → ℕ
both k = k {1} {2} 3

sum : both (λ {x = a} {y = _} c → a + c) ≡ 4
sum = refl
|}
        );
      rejects
        (apply ^ "wrong : ℕ\nwrong = apply (λ {C = c} → c)\n")
        "a lambda cannot have the type");
  it "should match the alternatives of a bind and scope do lets" (fun () ->
      accepts
        {|
open import Agda.Builtin.Maybe

_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= _ = nothing
just x >>= k = k x

pred? : ℕ → Maybe ℕ
pred? zero = nothing
pred? (suc n) = just n

twice : ℕ → Maybe ℕ
twice n = do
  just m ← just (pred? n) where nothing → just 100
  zero ← pred? m
    where suc k → just k
  let r = m + 1
      s = r + r
  just s

values : twice 5 ≡ just 2
values = refl

fallback : twice 0 ≡ just 100
fallback = refl

doubled : twice 2 ≡ just 4
doubled = refl
|};
      rejects
        {|
open import Agda.Builtin.Maybe

_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= _ = nothing
just x >>= k = k x

partial : Maybe ℕ → Maybe ℕ
partial m = do
  just n ← just m where just _ → nothing
  just n
|}
        "incomplete pattern matching");
  it "should determine a do-bound telescope before looking up a hidden name"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source type_ argument =
        {|
open import Agda.Primitive using (Setω)
record Monad (M : ∀ {ℓ} → Set ℓ → Set ℓ) : Setω where
  field _>>=_ : ∀ {a b} {A : Set a} {B : Set b} → M A → (A → M B) → M B
open Monad ⦃ ... ⦄ using (_>>=_)

record Ops (M : ∀ {ℓ} → Set ℓ → Set ℓ) : Setω where
  field
    get : ∀ {a} {A : Set a} → ℕ → M A
    put : ∀ {a} {A : Set a} → A → M ℕ
open Ops ⦃ ... ⦄ using (get; put)

module _ {M : ∀ {ℓ} → Set ℓ → Set ℓ} ⦃ _ : Monad M ⦄ ⦃ _ : Ops M ⦄
         {N : ∀ {ℓ} → Set ℓ → Set ℓ} ⦃ _ : Monad N ⦄ ⦃ _ : Ops N ⦄
         {a b} (A : Set a) (B : A → Set b) where
  demo : ℕ → A → M ℕ
  demo m x = do
    f ← get {A = |}
        ^ type_ ^ "} m\n    put (f " ^ argument ^ ")\n"
      in
      let hidden = source "∀ {y : A} → B y" in
      accepts ~options (hidden "{y = x}");
      accepts ~options (source "∀ ⦃ y : A ⦄ → B y" "⦃ y = x ⦄");
      rejects ~options (hidden "{y = m}") "!=<";
      rejects ~options (hidden "{z = x}") "not a function type";
      rejects ~options (hidden "⦃ y = x ⦄") "not a function type";
      rejects ~options (source "A" "{y = x}") "not a function type");
  it "should require exhaustive patterns in a do bind" (fun () ->
      let pair =
        {|
record Pair : Set where
  constructor _,_
  field
    first second : ℕ

_>>=_ : {A B : Set} → A → (A → B) → B
x >>= k = k x
|}
      in
      accepts
        (pair
       ^ {|
swap : Pair → Pair
swap p = do
  (a , b) ← p
  b , a

swapped : swap (1 , 2) ≡ (2 , 1)
swapped = refl
|}
        );
      rejects
        (pair
       ^ {|
data Maybe : Set where
  nothing : Maybe
  just : ℕ → Maybe

unwrap : Maybe → ℕ
unwrap m = do
  just n ← m
  n
|}
        )
        "incomplete pattern matching");
  it "should respect shadowing of generated operators under a do bind"
    (fun () ->
      let bind = {|
_>>=_ : {A B : Set} → A → (A → B) → B
x >>= k = k x
|} in
      let sequence_block =
        {|
sequence : ℕ
sequence = do
  _>>_ ← (λ (_ _ : ℕ) → 7)
  1
  2
|}
      in
      accepts
        (bind ^ {|
_>>_ : ℕ → ℕ → ℕ
x >> y = x + y
|} ^ sequence_block
       ^ {|
sequence-result : sequence ≡ 7
sequence-result = refl

bind-result : (do
  _>>=_ ← (λ (_ : ℕ) (_ : ℕ → ℕ) → 8)
  x ← 1
  x) ≡ 8
bind-result = refl
|}
        );
      rejects (bind ^ sequence_block) "not in scope for do notation: _>>_")
