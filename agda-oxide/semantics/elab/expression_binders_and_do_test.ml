let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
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
      rejects (bind ^ sequence_block) "not in scope for do notation: _>>_");
  it "should ensure that hidden arguments are inserted and can be given"
    (fun () ->
      accepts
        {|
id : {A : Set} → A → A
id x = x
a : ℕ
a = id 1
b : ℕ
b = id {ℕ} 1
c : ℕ
c = id {A = ℕ} 1
const : {A : Set} {B : Set} → A → B → A
const x _ = x
d : ℕ
d = const {B = Bool} 1 true
|};
      rejects {|
id : {A : Set} → A → A
id x = x
bad : ℕ
bad = id {Bool} 1
|}
        "!=<";
      rejects {|
f : ℕ → ℕ
f x = x
bad : ℕ
bad = f {ℕ} 1
|}
        "unexpected hidden argument");
  it "should ensure that hidden lambdas are inserted for hidden function types"
    (fun () ->
      accepts
        {|
id : {A : Set} → A → A
id = λ x → x
id″ : {A : Set} → A → A
id″ {A} = λ (x : A) → x
use : ({A : Set} → A → A) → ℕ
use f = f 1
a : use id ≡ 1
a = refl
|};
      rejects "f : ℕ → ℕ\nf = λ {x} → x\n" "hidden";
      (* The clause already binds the hidden argument, as upstream's does. *)
      rejects "id′ : {A : Set} → A → A\nid′ = λ {A} x → x\n" "hidden");
  (* Pinned Agda 2.8.0 accepts the first module and rejects the others. *)
  it "should bind a named hidden lambda argument with or without its type"
    (fun () ->
      accepts
        {|
use : ({A : Set} → A → A) → ℕ
use f = f 1
typed : use (λ {A = B : Set} (x : B) → x) ≡ 1
typed = refl
three : ℕ
three = let g = λ {A = B : Set} (x : B) → x in g 3
four : ℕ
four = let g = λ {A = B} (x : B) → x in g {A = ℕ} 4
|};
      rejects "t : ℕ\nt = let g = λ {A = B} (x : B) → x in g {B = ℕ} 3\n"
        "unexpected hidden argument";
      rejects
        "use : ({A : Set} → A → A) → ℕ\n\
         use f = f 1\n\
         t : ℕ\n\
         t = use (λ {A = B : ℕ} (x : B) → x)\n"
        "Nat !=< Set");
  (* Agda checks an inferred lambda's body against a new metavariable,
     which inserts the trailing hidden and instance arguments of a name or
     application below the binders. Pinned Agda 2.8.0 accepts the first
     module and rejects the others. *)
  it "should insert the trailing arguments of an inferred lambda's body"
    (fun () ->
      let f = "f : ⦃ _ : ℕ ⦄ → ℕ\nf ⦃ n ⦄ = n\n" in
      accepts
        (f
       ^ {|t : ℕ
t = (λ ⦃ x ⦄ → f) ⦃ 3 ⦄
u : ℕ
u = let g = λ ⦃ x : ℕ ⦄ → f in g ⦃ 4 ⦄
ok : t + u ≡ 7
ok = refl
|}
        );
      rejects
        (f ^ "t : ℕ\nt = (λ (x : ℕ) → f) 3\n")
        "No instance of type Nat was found in scope.";
      rejects
        (f ^ "t : ℕ\nt = (λ ⦃ x ⦄ ⦃ y ⦄ → f) ⦃ 3 ⦄ ⦃ 4 ⦄\n")
        "Resolve instance argument of type Nat";
      (* The hidden argument depends on the lambda's variable, which a
         literal later instantiates, so it stays unsolved. *)
      rejects
        "id : {A : Set} → A → A\nid x = x\nt : ℕ\nt = (λ (x : ℕ) → id) 0 3\n"
        "this implicit argument cannot be inferred");
  it "should preserve local evidence with an implicit function argument"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let record =
        {|
P : ℕ → ℕ → Set
P x y = ∀ {k : ℕ} → k ≡ x → k ≡ y

record R : Set where
  no-eta-equality
  pattern
  constructor mk
  field
    x y : ℕ
    .p : P x y
|}
      in
      accepts ~options
        (record
       ^ {|
cong : ∀ {x y z w} .{a : P x z} .{b : P y w} →
       x ≡ y → z ≡ w → mk x z a ≡ mk y w b
cong refl refl = refl

test : (r s : R) → R.x r ≡ R.x s → R.y r ≡ R.y s → r ≡ s
test (mk x z _) (mk y w _) = cong
|}
        );
      rejects ~options
        (record ^ "bad : (x y : ℕ) → .(P x x) → R\nbad x y f = mk x y f\n")
        "!=<";
      rejects ~options
        (record ^ "bad : (x y : ℕ) → R\nbad x y = mk x y _\n")
        "this implicit argument cannot be inferred";
      rejects ~options
        {|
P : Set
P = ∀ {k : ℕ} → ℕ → ℕ
data R : Set where
  mk : .P → R
bad : .P → R
bad f = mk f
|}
        "this implicit argument cannot be inferred");
  it "should infer a family from the rigid arguments of a polymorphic operand"
    (fun () ->
      accepts
        {|
open import Agda.Builtin.Sigma

module _ (A : Set) (_∼_ : A → A → Set)
  (trans : {x y z : A} → x ∼ y → y ∼ z → x ∼ z) where

  join : (R : A → A → Set) →
         ({x y z : A} → R x y → R y z → R x z) →
         {x y : A} → Σ A (λ k → Σ (R x k) (λ _ → R k y)) → R x y
  join _ step (_ , left , right) = step left right

  inferred : {x y : A} → Σ A (λ k → Σ (x ∼ k) (λ _ → k ∼ y)) → x ∼ y
  inferred = join _ trans

  same : {x y : A} (p : Σ A (λ k → Σ (x ∼ k) (λ _ → k ∼ y))) →
         inferred p ≡ join _∼_ trans p
  same p = refl
|};
      accepts
        {|
poly : {n : ℕ} → n ≡ n
poly = refl
fixed : {unused : ℕ} → 3 ≡ 3
fixed = poly
|};
      accepts
        {|
open import Agda.Builtin.Sigma using (Σ; snd)

compose : {A : Set} {B : A → Set} {C : {x : A} → B x → Set₁} →
          ({x : A} (y : B x) → C y) → (g : (x : A) → B x) →
          (x : A) → C (g x)
compose f g x = f (g x)

module _ (I : Set) (Code : I → Set) (decode : {i : I} → Code i → Set) where
  unpack : Σ I Code → Set
  unpack = compose decode snd
|};
      rejects
        "poly : {n : ℕ} → n ≡ n\n\
         poly = refl\n\
         bad : {unused : ℕ} → 3 ≡ 4\n\
         bad = poly\n"
        "!=<");
  it
    "should ensure that functions are applied to as many arguments as they take"
    (fun () ->
      rejects "f : ℕ → ℕ\nf x = x\nbad : ℕ\nbad = f 1 2\n"
        "is not a function type";
      rejects "bad : ℕ\nbad = 1 2\n" "is not a function type";
      accepts
        {|
apply : {A B : Set} → (A → B) → A → B
apply f x = f x
a : apply suc 1 ≡ 2
a = refl
b : apply (apply (λ f → f) suc) 1 ≡ 2
b = refl
|});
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
        "not in scope: k")
