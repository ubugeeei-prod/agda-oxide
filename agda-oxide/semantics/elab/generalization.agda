{-# OPTIONS --safe --without-K #-}

module generalization where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Nat using (zero; suc; _+_; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

module EndpointLevel where
  private
    variable
      a b : Level
      A : Set a
      x y : A
      xy : x ≡ y

  id : A → A
  id t = t
  symm : x ≡ y → y ≡ x
  symm refl = refl
  subst : (P : A → Set b) → x ≡ y → P x → P y
  subst P refl z = z
  opaque
    law : symm xy ≡ subst (λ z → x ≡ z → z ≡ x) xy id xy
    law {xy = refl} = refl

module WrittenArguments where
  module Names where
    variable
      A : Set
      x : A
  open Names using (A; x)
  open Names using () renaming (x to other)
  variable
    y : A
    xy : x ≡ y

  ident : {B : Set} → B → B
  ident v = v

  alias : ident {B = x ≡ x} ≡ ident {B = other ≡ other}
  alias = refl

  shared : ident {B = x ≡ y} xy ≡ ident {B = x ≡ y} xy
  shared = refl

module IndependentFamily where
  variable
    ℓ : Level
    A B : Set ℓ
    P : A → Set ℓ
    x y : A
    f : (x : A) → P x
    xy : x ≡ y

  cong : ∀ {a b} {A : Set a} {B : Set b} {x y : A}
         (f : A → B) → x ≡ y → f x ≡ f y
  cong f refl = refl
  under-binder : (u : A) → cong f xy ≡ cong f xy
  under-binder u = refl

-- A variable with a solved length can still carry a fresh predecessor.
-- The constructor target determines this predecessor before abstraction.
module InheritedPredecessor (T : ℕ → Set) (lam : ∀ {n} → T (suc n) → T n) where
  variable
    k : ℕ
    t : T k

  data Head {n : ℕ} : T n → Set where
    intro : Head (lam t)

  at-length : ∀ {n} (body : T (suc n)) → Head (lam body)
  at-length body = intro {t = body}

  determines-length : ∀ {m n : ℕ} → suc m ≡ suc n → m ≡ n
  determines-length refl = refl

-- The input pair is mentioned left to right. Its right component is
-- fixed first by ev, before the left component is introduced by curry.
module Inherited
  (O : Set) (pair pow : O → O → O) (Hom : O → O → Set)
  (ev : {b a : O} → Hom (pair (pow b a) a) b)
  (curry : {c a b : O} → Hom (pair c a) b → Hom c (pow b a))
  (ident : {a : O} → Hom a a)
  (tensor : {a b c d : O} → Hom a b → Hom c d → Hom (pair a c) (pair b d))
  (compose : {a b c : O} → Hom b c → Hom a b → Hom a c) where
  data Rel {a b : O} (x y : Hom a b) : Set where
    witness : Rel x y

  variable
    X Y : O
    f : Hom X Y

  proof : Rel (compose ev (tensor (curry f) ident)) f
  proof = witness

  ordered : (x y z : O) (g : Hom (pair x y) z) →
            Rel (compose ev (tensor (curry g) ident)) g
  ordered x y z g = proof {z} {y} {x} {g}

  computes : (x y z : O) (g : Hom (pair x y) z) →
             ordered x y z g ≡ witness
  computes x y z g = refl

-- The index of T must precede k. The independent u still follows k.
module LaterIndex where
  data T (m : ℕ) : Set where
  data R (v : ℕ) {A : Set} {m : ℕ} (f : A → T m) (u : ℕ) : Set where
    done : R v f u
  variable
    u v : ℕ
    U V : Set
    k : U → V
  test : R v k u
  test {v = v} {k = k} {u = u} = done

  computes : (g : ℕ → T 3) → test {9} {ℕ} {3} {g} {11} ≡ done
  computes g = refl

module IndexedRelation where
  private
    variable
      a b c ℓ : Level
      A : Set a
      B : Set b
      R : A → B → Set ℓ

  infixr 5 _∷_

  data Pointwise {A : Set a} {B : Set b} (R : A → B → Set ℓ) : List A → List B → Set (a ⊔ b ⊔ ℓ) where
    [] : Pointwise R [] []
    _∷_ : ∀ {x y xs ys} → R x y → Pointwise R xs ys → Pointwise R (x ∷ xs) (y ∷ ys)

  -- Once R is generalized, the head R determines the indices of rel.
  fold : (P : ∀ {xs ys} → Pointwise R xs ys → Set c) →
         (∀ {x y xs ys} {tail : Pointwise R xs ys} → (rel : R x y) → P tail → P (rel ∷ tail)) →
         P [] → ∀ {xs ys} (proof : Pointwise R xs ys) → P proof
  fold P step base [] = base
  fold P step base (rel ∷ tail) = step rel (fold P step base tail)

  one : fold {R = _≡_} (λ _ → ℕ) (λ _ count → suc count) 0 ((refl {x = 3}) ∷ []) ≡ 1
  one = refl

-- A signature is elaborated with a metavariable for each generalizable
-- variable it mentions. Those that are left unsolved become hidden
-- arguments: the metavariables are replaced by new variables.
--
-- Terms here have the variables of the context the signature stands in,
-- numbered from the outside, and metavariables. The new variables are
-- numbered after the context's.

infixl 7 _·_

data Term : Set where
  var : ℕ → Term
  meta : ℕ → Term
  _·_ : Term → Term → Term

-- The metavariables to abstract are the first count of them: metavariable
-- i becomes variable k + i, where k is the size of the context.
pick : Bool → ℕ → ℕ → Term
pick true k i = var (k + i)
pick false k i = meta i

abstract-metas : ℕ → ℕ → Term → Term
abstract-metas count k (var x) = var x
abstract-metas count k (meta i) = pick (i < count) k i
abstract-metas count k (s · t) =
  abstract-metas count k s · abstract-metas count k t

-- Putting the metavariables back: a variable beyond the context was one.
_∸_ : ℕ → ℕ → ℕ
m ∸ zero = m
zero ∸ suc n = zero
suc m ∸ suc n = m ∸ n

back : Bool → ℕ → ℕ → Term
back true k x = var x
back false k x = meta (x ∸ k)

restore : ℕ → Term → Term
restore k (var x) = back (x < k) k x
restore k (meta i) = meta i
restore k (s · t) = restore k s · restore k t

-- A term of the context mentions only the context's variables.
data Scoped (k : ℕ) : Term → Set where
  var : ∀ {x} → (x < k) ≡ true → Scoped k (var x)
  meta : ∀ i → Scoped k (meta i)
  _·_ : ∀ {s t} → Scoped k s → Scoped k t → Scoped k (s · t)

+-∸ : ∀ k i → (k + i) ∸ k ≡ i
+-∸ zero i = refl
+-∸ (suc k) i = +-∸ k i

beyond : ∀ k i → (k + i < k) ≡ false
beyond zero i = refl
beyond (suc k) i = beyond k i

restore-pick : ∀ b k i → restore k (pick b k i) ≡ meta i
restore-pick false k i = refl
restore-pick true k i rewrite beyond k i | +-∸ k i = refl

-- Nothing is lost: the term can be had back from its generalization. So
-- two signatures with the same generalization were the same signature.
restore-abstract : ∀ count k {t} → Scoped k t →
  restore k (abstract-metas count k t) ≡ t
restore-abstract count k (var {x} p) rewrite p = refl
restore-abstract count k (meta i) = restore-pick (i < count) k i
restore-abstract count k (s · t)
  rewrite restore-abstract count k s | restore-abstract count k t = refl

-- A signature that mentions no generalizable variable is left as it is.
unchanged : ∀ k t → abstract-metas 0 k t ≡ t
unchanged k (var x) = refl
unchanged k (meta i) = refl
unchanged k (s · t) rewrite unchanged k s | unchanged k t = refl

-- A binder may use only the dependencies registered before it. Model
-- the remaining open parameters after solving by consecutive meta IDs
-- in registration order. At a binder with p predecessors the first p
-- IDs are available. k counts variables in the enclosing context.
module DependencyScope where
  data Available (k p : ℕ) : Term → Set where
    bound : ∀ {x} → (x < k) ≡ true → Available k p (var x)
    earlier : ∀ {i} → (i < p) ≡ true → Available k p (meta i)
    apply : ∀ {s t} → Available k p s → Available k p t → Available k p (s · t)

  -- The generalized binder type must have no remaining metavariables.
  data Resolved (size : ℕ) : Term → Set where
    local : ∀ {x} → (x < size) ≡ true → Resolved size (var x)
    app : ∀ {s t} → Resolved size s → Resolved size t → Resolved size (s · t)

  weaken : ∀ x k n → (x < k) ≡ true → (x < k + n) ≡ true
  weaken zero (suc k) n h = refl
  weaken (suc x) (suc k) n h = weaken x k n h

  offset : ∀ k i p → (i < p) ≡ true → (k + i < k + p) ≡ true
  offset zero i p h = h
  offset (suc k) i p h = offset k i p h

  resolve : ∀ {k p t} → Available k p t → Resolved (k + p) (abstract-metas p k t)
  resolve {k} {p} (bound {x} h) = local (weaken x k p h)
  resolve {k} {p} (earlier {i} h) rewrite h = local (offset k i p h)
  resolve (apply s t) = app (resolve s) (resolve t)

  -- Conversely, a forward reference (including to the owner itself)
  -- leaves a meta, which has no constructor in Resolved.
  dependencies : ∀ {k t} p → Scoped k t →
    Resolved (k + p) (abstract-metas p k t) → Available k p t
  dependencies p (var h) r = bound h
  dependencies p (meta i) r with i < p in h
  ... | true = earlier h
  ... | false with r
  ...   | ()
  dependencies p (s · t) (app f x) = apply (dependencies p s f) (dependencies p t x)

  -- Registering more variables later cannot change a resolved type.
  stable : ∀ {k p t} n → Available k p t →
    abstract-metas (p + n) k t ≡ abstract-metas p k t
  stable n (bound h) = refl
  stable {p = p} n (earlier {i} h) rewrite weaken i p n h | h = refl
  stable n (apply s t) rewrite stable n s | stable n t = refl

  extension : ∀ {k t} p n → Scoped k t → Resolved (k + p) (abstract-metas p k t) →
    abstract-metas (p + n) k t ≡ abstract-metas p k t
  extension p n scoped r = stable n (dependencies p scoped r)

-- What the rule means for a signature. The variables that the type of a
-- variable mentions are that variable's own: A and B below each have a
-- level, so conv applies at two universes at once.
variable
  a : Level
  A B : Set a

conv : (A → B) → A → B
conv f x = f x

two-universes : (Set → ℕ) → Set → ℕ
two-universes = conv

-- The arguments stand in the order the variables are first needed, each
-- after the variables its type mentions.
in-order : (Set → ℕ) → Set → ℕ
in-order = conv {lsuc lzero} {Set} {lzero} {ℕ}

-- The hidden parameter of Wrap fixes A's level in the constructor
-- result. A itself remains a field, followed by its element.
module ConstructorTarget where
  data Wrap {ℓ : Level} : Set ℓ → Set (lsuc ℓ) where
    pack : A → Wrap A

  unwrap : Wrap A → A
  unwrap (pack x) = x

  roundtrip : (x : A) → unwrap (pack x) ≡ x
  roundtrip x = refl

  sample : unwrap (pack {A = ℕ} 7) ≡ 7
  sample = refl

-- The two unnamed arguments of v precede v, which precedes n.
-- Specializing both arguments leaves only v to supply.
module Unnamed where
  data V (T : Set) (i : ℕ) : Set where
    wrap : T → V T i

  variable
    v : V _ _
    n : ℕ

  remember : v ≡ v → n ≡ n
  remember _ = refl

  ordered : (w : V ℕ 3) → remember {ℕ} {3} {w} {4} refl ≡ refl
  ordered w = refl

  Fixed : V ℕ 2 → Set
  Fixed w = w ≡ w

  specialized : Fixed v
  specialized = refl

  solved : (w : V ℕ 2) → specialized {w} ≡ refl
  solved w = refl

-- An equation can make an earlier variable depend on a later one.
module Dependency where
  data Cell (n : ℕ) : Set where
    box : Cell n

  variable
    T : Set
    x : T
    n : ℕ

  swap : x ≡ box {n = n} → box {n = n} ≡ x
  swap refl = refl

  ordered : box {n = 0} ≡ box {n = 0}
  ordered = swap {0} {box} refl

-- A nested section's parameter of the same spelling does not change an
-- earlier variable's type. The variable still takes a natural number
-- when the nested section's parameter is Bool.
module Declaring (X : Set) where
  variable
    u : X

  module Using (X : Set) where
    keep : X → u ≡ u
    keep x = refl

capture : Declaring.Using.keep ℕ Bool {u = 0} true ≡ refl
capture = refl

-- A generalizable record is one argument even when several of its fields
-- are ordinary types that could separately have been generalized.
module Records where
  record PairOfTypes : Set₁ where
    field
      left right : Set

  variable
    R : PairOfTypes

  module _ (r : PairOfTypes) where
    record Box : Set where
      field value : PairOfTypes.left r

  get : Box R → PairOfTypes.left R
  get = Box.value

  example : PairOfTypes
  example = record { left = ℕ ; right = Bool }

  gets-value : get {R = example} (record { value = 7 }) ≡ 7
  gets-value = refl

module RetryIndex where
  data At : ℕ → Set where
    here : (n : ℕ) → At (suc n)

  position : ∀ {n} → At n → ℕ
  position (here n) = n

  lower : ∀ {n} (i : At (suc n)) → n ≡ position i → ℕ
  lower (here n) _ = n

  variable
    n : ℕ
    i j : At n

  -- The proofs determine the index after the occurrences of i and j in
  -- lower. The two indices therefore use suc n with no new argument.
  known : ∀ {p : n ≡ position i} {q : n ≡ position j} →
          lower i p ≡ lower j q → n ≡ position i
  known {n} {i} {j} {p} {q} _ = p

  sample : known {2} {here 2} {here 2} {refl} {refl} refl ≡ refl
  sample = refl

module CapturedValues where
  data Tagged (T : Set a) : Set a where
    tag : T → ℕ → Tagged T

  observe : Tagged A → ℕ
  observe (tag _ n) = n

  inferred : (x : Tagged A) → let n = observe x in suc n ≡ suc (observe x)
  inferred x = refl

  annotated : (x : Tagged A) →
    let n : ℕ
        n = observe x
    in suc n ≡ suc (observe x)
  annotated x = refl

  record Pair : Set where
    constructor pair
    field first second : ℕ

  both : Tagged A → Pair
  both x = pair (observe x) zero

  projected : (x : Tagged A) →
    let (pair n _) = both x in suc n ≡ suc (observe x)
  projected x = refl

-- Recover the structures of a map from an argument in a generalized
-- signature. Each projected field belongs to the same bound parameter.
module GeneralizedImage where
  open import Agda.Builtin.Sigma using (Σ; fst; snd)
  record Point (A : Set) : Set where
    field base : A

  Bundle : Set₁
  Bundle = Σ Set Point
  variable
    G H : Bundle

  record Preserves {A B : Set} (s : Point A) (f : A → B) (t : Point B) : Set where
    field law : f (Point.base s) ≡ Point.base t

  Map : Bundle → Bundle → Set
  Map X Y = Σ (fst X → fst Y) (λ f → Preserves (snd X) f (snd Y))

  Image : Map G H → fst H → Set
  Image {G = G} f y = Σ (fst G) (λ x → fst f x ≡ y)

  idImage : (f : Map G H) (y : fst H) → Image f y → Image f y
  idImage f y i = i
