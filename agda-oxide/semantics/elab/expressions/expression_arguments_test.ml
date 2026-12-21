let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should check anonymous endpoints after a consumer fixes their type"
    (fun () ->
      let source domain =
        {|
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_)
U = |}
        ^ domain
        ^ {|
postulate
  r : (x : U) → x ≡ x
  apply : {A B : Set} → A → (A → B) → B
P = (x y : U) → U → x ≡ y
postulate end : Σ P (λ _ → P) → U
test : U
test = apply ((λ _ _ _ → r _) , (λ _ _ _ → r _)) end
|}
      in
      accepts ~bare:true (source "⊤");
      rejects ~bare:true (source "Nat") "!=<");
  it "should infer a constant family only over a singleton record" (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let source directive domain point =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_)
record Lift (A : Set) : Set where
  %s
  constructor lift
  field lower : A
U = Lift %s
E : Nat → (U → Set) → Set
E zero P = ⊤
E (suc n) P = P (lift %s)
postulate
  make : {A : Set} {x y : A} → (n : Nat) → E n (λ _ → x ≡ y)
test : {A : Set} (n : Nat) (g h : U → A) → E n (λ i → g i ≡ h i)
test n g h = make n
|}
          directive domain point
      in
      accepts ~bare:true ~options (source "" "⊤" "tt");
      List.iter
        (fun input -> rejects ~bare:true ~options input "unsolved metavariable")
        [ source "" "Nat" "zero"; source "no-eta-equality" "⊤" "tt" ]);
  it "should wait for a function applied to an erased implicit binder"
    (fun () ->
      let options = "{-# OPTIONS --without-K --erasure #-}\n" in
      let source quantity =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
postulate
  cong : {A B : Set} {x y : A} → (h : A → B) → x ≡ y → h x ≡ h y
  g : %sBool → Bool
test : _≡_ {A = {@0 x : Bool} → Bool} (λ {x = x} → g x) (λ {x = x} → g x)
test = cong {B = {@0 x : Bool} → Bool} (λ f {x = x} → f x) (refl {x = g})
|}
          quantity
      in
      accepts ~bare:true ~options (source "@0 ");
      rejects ~bare:true ~options (source "") "VariableIsErased");
  it "should infer a transported function before introducing its hidden inputs"
    (fun () ->
      let source body =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
module _ (A : Set) (R : A → A → Set) where
  M : (A → A) → Set
  M f = ∀ {x y} → R x y → R (f x) (f y)
  postulate
    subst : ∀ {X : Set} {x y : X} (P : X → Set) → x ≡ y → P x → P y
    comp-refl : ∀ {X : Set} {x : X} (P : X → Set) (p : P x) → subst P refl p ≡ p
    step : ∀ {X : Set} (x y : X) → x ≡ y → x ≡ y
  syntax step x y p = x ≡⟨ p ⟩∎ y ∎
  law : (f : A → A) (g h : M f) → _≡_ {A = M f} (subst M refl g) g
  law f g h = |}
        ^ body ^ "\n"
      in
      let chain fn proof =
        source
          (Printf.sprintf
             "subst _ (refl {x = f}) (λ {_ _} → %s) ≡⟨ %s ⟩∎ (λ {_ _} → g) ∎" fn
             proof)
      in
      accepts ~bare:true (chain "g" "comp-refl _ _");
      accepts ~bare:true
        (source
           "step (subst _ (refl {x = f}) (λ {_ _} → g)) (λ {_ _} → g) \
            (comp-refl _ _)");
      rejects ~bare:true (chain "h" "comp-refl _ _") "constructor conflicts";
      rejects ~bare:true (chain "g" "_") "unsolved metavariable");
  it "should wait for section and lambda domains in a dependent pair" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source =
        {|
open import Agda.Builtin.Nat using (zero)
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma
Apply : Bool → Set
Apply true = Bool → Bool
Apply false = Bool
record Act (m : Bool) : Set where
  field _$_ : Bool → Apply m
open Act ⦃ ... ⦄
instance
  point : Act true
  point ._$_ x y = x
postulate
  consume : {X : Set} → Σ (X → Bool) (λ _ → X) → Bool
  choose : {X : Set} → (X → Σ Bool (λ _ → Bool)) → X → Bool
  wrap : Bool → Σ Bool (λ _ → Bool)
test : Bool
|}
      in
      accepts ~bare:true ~options
        (source ^ "test = consume ((true $_) , false)\n");
      rejects ~bare:true ~options
        (source ^ "test = consume ((true $_) , zero)\n")
        "Nat !=< Bool";
      let action value =
        source ^ "test = consume (choose (λ x → wrap (true $ x)) , " ^ value
        ^ ")\n"
      in
      accepts ~bare:true ~options (action "false");
      rejects ~bare:true ~options (action "zero") "Nat !=< Bool");
  it "should wait for a pair of binders at an unknown family endpoint"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical using (I; i0; i1)
Apply : Bool → Set
Apply true = Bool → Bool
Apply false = Bool
record Act (m : Bool) : Set where
  field act : Bool → Apply m
open Act ⦃ ... ⦄
instance
  point : Act true
  point .act x y = x
open import Agda.Builtin.Nat
H : Nat → Set → Set
H zero X = Bool
H (suc zero) X = Bool
H (suc (suc n)) X = (x y : X) → H (suc n) (x ≡ y)
postulate choose : {F : I → Set} (h : Nat) → H (suc h) (F i1) → (x : F i0) (y : F i1) → H h (PathP F x y)
postulate wrap : (n : Nat) (X : Set) → Bool → H (suc n) X
test : (n : Nat) → H (suc (suc n)) Bool
|}
      in
      let action value =
        source ^ "test n = choose (suc n) λ x y → wrap n (x ≡ y) (act true "
        ^ value ^ ")\n"
      in
      accepts ~bare:true ~options (action "false");
      rejects ~bare:true ~options (action "zero") "Nat !=< Bool");
  it "should infer a unique function index from an explicit lambda" (fun () ->
      let source other body =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
data K : Set where
  fn other : K
F : K → Set
F fn = K → K
F other = |}
        ^ other
        ^ {|
postulate
  run : {k : K} → F k → K
test : K
test = run (λ x → |}
        ^ body ^ {|)
chosen : test ≡ run {fn} (λ x → x)
chosen = refl
|}
      in
      accepts ~bare:true (source "K" "x");
      rejects ~bare:true (source "K → K" "x") "a lambda cannot have the type";
      rejects ~bare:true (source "K" "Set") "!=<");
  it "should insert trailing hidden arguments once a local head has a type"
    (fun () ->
      let prefix =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
S : Set → Set
S A = {x y : A} → (p q : x ≡ y) → p ≡ q
postulate
  C : Set
  c : C
  take : S C → C
  run : {X : Set} → (X → C) → (X → C) → C
|}
      in
      accepts
        (prefix
       ^ {|
test : C
test = run (λ f → take (f {_})) (λ (s : S C) → take s)
same : test ≡ run (λ (f : S C) → take f) (λ (s : S C) → take s)
same = refl
|}
        );
      rejects
        (prefix
       ^ {|
test : C
test = run (λ f → take (f {_})) (λ (s : C → C) → s c)

|})
        "unexpected hidden argument");
  it "should invert a blocked family only for a unique function result"
    (fun () ->
      let source ?(input = "A") other use =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
data K : Set where
  fn other : K
F : K → Set → Set
F fn A = A → A
F other A = |}
        ^ other ^ {|
postulate
  h : {k : K} {A : Set} → |} ^ input
        ^ {| → F k A
use : (x : K) → K
use x = |} ^ use
        ^ {|
chosen : (x : K) → use x ≡ h {fn} x x
chosen x = refl
|}
      in
      accepts ~bare:true (source "A" "h x x");
      accepts ~bare:true (source "K" "h x x");
      accepts ~bare:true (source ~input:"K" "K" "h x x");
      rejects ~bare:true (source "A → A" "h x x") "is not a function type";
      rejects ~bare:true (source "A" "h {other} x x") "is not a function type";
      rejects ~bare:true (source "A" "h x Set") "!=<");
  it "should check overloaded operands of a transported relation" (fun () ->
      let source index =
        {|open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_)
data D : Set where
  Π : Nat → Nat → D
data T : Set where
  Π : Nat → T
postulate
  subst : {A : Set₁} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  R S : Nat → D → D → Set
  law : ∀ k → R k ≡ S k
_≈_∈_ : {A : Set} → A → A → (A → A → Set) → Set
a ≈ b ∈ P = P a b
test : ∀ i j k → R k (Π i j) (Π j (j + i)) → S k (Π i j) (Π j (j + i))
test i j k p = subst (Π _ _ ≈ Π |}
        ^ index ^ {| (j + _) ∈_) (law _) p
|}
      in
      accepts ~bare:true (source "_");
      rejects ~bare:true (source "i") "!=< R k");
  it "should check the shared constructor index across an equality chain"
    (fun () ->
      let source index =
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data D : Set where
  mk : Nat → D
data E : Set where
  mk : Nat → E
chain : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
chain refl p = p
via : ∀ {A : Set} {x y z : A} → x ≡ z → x ≡ y → y ≡ z
via p refl = p
same : ∀ {A : Set} (x : A) → x ≡ x
same x = refl
example : (n : Nat) → _≡_ {A = D} (mk n) (mk n)
example n = chain (same (mk _)) (via (same (mk |}
        ^ index ^ ")) refl)\n"
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "(suc n)") "constructor conflicts");
  it "should keep shared endpoint calls when applying a path to a point"
    (fun () ->
      let source =
        Source.of_string
          {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Branches where
open import Agda.Primitive.Cubical using (I)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tree : Set where
  leaf : Tree
  fork : Tree → Tree → Tree

grow : Nat → Tree → Tree
grow zero x = x
grow (suc n) x = grow n (fork x x)

at : (x y : Tree) → grow 14 x ≡ grow 14 y → I → Tree
at x y p i = p i
|}
      in
      let check eval_mode =
        let run max_steps =
          Check.run ~eval_mode ~max_steps ~path:"Branches.agda" source
        in
        (match run 700 with
        | Ok checked -> Test.assert_eq ~expected:5 (Check.declarations checked)
        | Error diagnostic -> Test.failf "%s" diagnostic.message);
        Test.assert_eq ~expected:Check.Resource
          (Result.get_error (run 400)).kind
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should distinguish the endpoints of a retained path signature" (fun () ->
      let source point =
        {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Points where

open import Agda.Primitive.Cubical using (I; i0; i1)
open import Agda.Builtin.Cubical.Path using (_≡_)

data Tree : Set where
  leaf : Tree
  fork : Tree → Tree → Tree

dup : Tree → Tree
dup t = fork t t

at : (x y : Tree) → dup x ≡ dup y → I → Tree
at x y p i = p i

left : (x y : Tree) (p : dup x ≡ dup y) → at x y p |}
        ^ point ^ {| ≡ fork x x
left x y p _ = dup x
|}
      in
      accepts ~bare:true (source "i0");
      rejects ~bare:true (source "i1") "at the endpoint");
  it "should retry a blocked action after recovering a reversed path family"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source instances domain =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Cubical.Path using (PathP)
open import Agda.Primitive.Cubical using (I; i0; i1; primINeg)
record Reverse {A B : Set} (R : A → B → Set) (S : B → A → Set) : Set₁ where
  no-eta-equality
  field rev : {x : A} {y : B} → R x y → S y x
open Reverse ⦃ ... ⦄ using (rev)
Action : Bool → Set → Set → Set
Action true A B = A → B
Action false A B = B
record Act (m : Bool) (F A : Set) (B : F → Set) : Set₁ where
  no-eta-equality
  field act : (f : F) → Action m A (B f)
open Act ⦃ ... ⦄ using (act)
instance
  backward : {A : I → Set}
           → Reverse (λ x y → PathP A x y)
                     (λ y x → PathP (λ j → A (primINeg j)) y x)
  backward .rev p j = p (primINeg j)
|}
        ^ instances
        ^ {|  constant : Act false Bool Bool (λ _ → Bool)
  constant .act b = b
use : {A : I → Set} {B : Set} {f : A i0 → B} {g : A i1 → B}
    → (p : PathP (λ j → A j → B) f g) (i : I) → |}
        ^ domain ^ " → B\nuse p i x = act (rev p i) x\n"
      in
      let point =
        {|  point : {A B : Set} → Act true (A → B) A (λ _ → B)
  point .act f x = f x
|}
      in
      let reversed = "A (primINeg i)" in
      accepts ~bare:true ~options (source point reversed);
      rejects ~bare:true ~options (source point "A i") "A i !=< A (primINeg i)";
      rejects ~bare:true ~options (source "" reversed)
        "Bool is not a function type";
      rejects ~bare:true ~options
        (source
           (point
          ^ {|  other : {A B : Set} → Act true (A → B) A (λ _ → B)
  other .act f x = f x
|}
           )
           reversed)
        "candidates point, other");
  it "should resolve a result family before applying it to an interval"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source result =
        {|
open import Agda.Primitive.Cubical using (I; i0)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Act (A : Set) (R : A → A → Set) : Set where
  no-eta-equality
  field hold : (x y : A) → x ≡ y → R x y
open Act ⦃ ... ⦄ using (hold)
|}
        ^ result
        ^ {|
test : {A : Set} (x y : A) → x ≡ y → I → A
test x y p i = hold x y p i
|}
      in
      let path =
        source
          {|
instance
  via : {A : Set} → Act A _≡_
  via .hold x y p = p
|}
      in
      let law endpoint =
        path ^ "law : {A : Set} (x y : A) (p : x ≡ y) → test x y p i0 ≡ "
        ^ endpoint ^ "\nlaw x y p = λ _ → x\n"
      in
      accepts ~bare:true ~options (law "x");
      rejects ~bare:true ~options (law "y") "x != y";
      rejects ~bare:true ~options (source "") "No instance of type Act";
      accepts ~bare:true ~options
        (source
           {|
instance
  via : {A : Set} → Act A (λ _ _ → I → A)
  via .hold x y p i = x
|}));
  it "should retain overloaded constructor heads inside parentheses" (fun () ->
      let source result head value =
        {|module tpbase where
data N : Set where z : N
data Pair : Set where _,_ : N → N → Pair
data Other : Set where _,_ : N → Pair → Other
data Id (A : Set) : Set where wrap : A → Id A
postulate map : ∀ {A B} → (A → B) → Id A → Id B
f : (x : N) → Id |}
        ^ result ^ "\nf x = map (" ^ head ^ " x) (wrap " ^ value ^ ")\n"
      in
      accepts ~bare:true (source "Pair" "(_,_)" "z");
      accepts ~bare:true (source "Pair" "((_,_))" "z");
      accepts ~bare:true (source "Other" "(_,_)" "(z , z)");
      rejects ~bare:true (source "Pair" "(_,_)" "(z , z)") "no constructor";
      rejects ~bare:true (source "N" "(_,_)" "z") "no constructor";
      rejects ~bare:true (source "Pair" "(_,_)" "_") "unsolved metavariable");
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
|})
