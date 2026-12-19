let accepts, rejects = Source_cases.(accepts, rejects)
let polymorphism = "open import Agda.Primitive using (Level; _⊔_)\n"

let register it =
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
  it "should distinguish bound from captured erased variables in inferred types"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source result =
        {|postulate
  P : Set → Set
  p : {X : Set} → P X
  @0 T : Set
testFn : {A : Set} (B : A → Set) (@0 a : A) → P (|}
        ^ result ^ ")\ntestFn B a = p\n"
      in
      let explicit = "(@0 x : A) → " in
      accepts ~bare:true ~options (source (explicit ^ "B x"));
      accepts ~bare:true ~options (source "{@0 x : A} → B x");
      accepts ~bare:true ~options (source (explicit ^ "(@0 y : A) → B x"));
      rejects ~bare:true ~options
        (source (explicit ^ "B a"))
        "unsolved metavariable";
      rejects ~bare:true ~options
        (source (explicit ^ "(@0 y : A) → B a"))
        "unsolved metavariable";
      rejects ~bare:true ~options (source (explicit ^ "T")) "MetaErasedSolution");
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
      rejects ~bare:true (source "suc x" "k n") "bound x1 x2 !=< bound x1 x4";
      rejects ~bare:true (source "suc (suc x)" "n k") "!=< bound (suc x1)");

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
|})
