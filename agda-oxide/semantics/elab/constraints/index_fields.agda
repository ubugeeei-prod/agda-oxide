{-# OPTIONS --safe --without-K #-}

module index_fields where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

open import index_equations using (¬_)

-- A constructor can carry the path that determines an earlier index.
-- The occurrence of refl in the nested witness determines y by path induction.
module DependentWitness where
  data At {A : Set} (x : A) : A → Set where
    at : ∀ {y} → x ≡ y → At x y

  data Mark {A : Set} {x : A} : (y : A) → At x y → A → Set where
    marked : Mark x (at refl) x

  unique : ∀ {A : Set} {x y u v : A} {witness : At x y} →
           Mark y witness u → Mark y witness v → u ≡ v
  unique marked marked = refl

-- Deletion: a reflexive equation x = x carries no information, but removing
-- it by matching is uniqueness of identity proofs. With --without-K the
-- unifier refuses; the statement below is exactly what it would assume.
Deletion : Set₁
Deletion = ∀ (A : Set) (x : A) (p : x ≡ x) → p ≡ refl

-- This file is checked with --without-K, so no proof of Deletion is given.
-- The executable cases check that such a match is rejected under the flag.

-- Unlike an arbitrary endpoint, this constructor reduces to a single
-- empty eta record. The equation telescope has no residual fields.
module EmptyRecordEndpoint where
  record One : Set where
    constructor star

  data Wrap (A : Set) : Set where
    value : A → Wrap A
    exception : One → Wrap A

  unique : ∀ {A} (p : _≡_ {A = exception {A} star ≡ exception star} refl refl) →
           p ≡ refl
  unique refl = refl

  computes : unique {ℕ} refl ≡ refl
  computes = refl

-- A constructor with no fields can still retain a path in its index.
-- Mark fixes the parameter x. At index y it has the same information
-- as x ≡ y, even when y happens to be x at the point of use.
module FixedEndpoint (A : Set) (x : A) where
  data Mark : A → Set where
    mark : Mark x

  encode : ∀ {y} → x ≡ y → Mark y
  encode refl = mark

  decode : ∀ {y} → Mark y → x ≡ y
  decode mark = refl

  recover : ∀ {y} (p : x ≡ y) → decode (encode p) ≡ p
  recover refl = refl

  recover-mark : ∀ {y} (m : Mark y) → encode (decode m) ≡ m
  recover-mark mark = refl

  ap : ∀ {B C : Set} (f : B → C) {u v} → u ≡ v → f u ≡ f v
  ap f refl = refl

  join : ∀ {B : Set} {u v w : B} → u ≡ v → v ≡ w → u ≡ w
  join refl q = q

  reverse : ∀ {B : Set} {u v : B} → u ≡ v → v ≡ u
  reverse refl = refl

  -- Keep the second endpoint p free so that path induction is legal.
  recover-loop : ∀ {p : x ≡ x} (q : refl ≡ p) →
    join (ap decode (ap encode q)) (recover p) ≡ q
  recover-loop refl = refl

  -- Deleting the empty field list as if it settled the whole equation
  -- would also settle arbitrary second loops at x (decision 0742).
  deletion-implies-loop : ((r : mark ≡ mark) → r ≡ refl) →
    (q : _≡_ {A = x ≡ x} refl refl) → q ≡ refl
  deletion-implies-loop delete q with recover-loop q
  ... | roundtrip rewrite delete (ap encode q) = reverse roundtrip

  recover-equation : ∀ {m : Mark x} (r : mark ≡ m) →
    join (ap encode (ap decode r)) (recover-mark m) ≡ r
  recover-equation refl = refl

  -- Conversely, evidence for the residual obligation suffices.
  loop-implies-deletion : ((q : _≡_ {A = x ≡ x} refl refl) → q ≡ refl) →
    (r : mark ≡ mark) → r ≡ refl
  loop-implies-deletion solve r with recover-equation r
  ... | roundtrip rewrite solve (ap decode r) = reverse roundtrip

-- At a closed constructor index, reconstruction discharges the equation.
module ClosedEndpoint where
  open FixedEndpoint ℕ 0 using (mark; deletion-implies-loop)

  delete-zero : (r : mark ≡ mark) → r ≡ refl
  delete-zero refl = refl

  second-zero : (q : _≡_ {A = (0 ≡ 0)} refl refl) → q ≡ refl
  second-zero = deletion-implies-loop delete-zero

-- Decision 0757. A relevant payload carries a dependent irrelevant
-- witness. The payload equation retains the whole path between the
-- packed values, including any nontrivial loops in the payload.
module IrrelevantField (A : Set) (P : A → Set) where
  data Packed : Set where
    pack : (x : A) → .(P x) → Packed

  payload : Packed → A
  payload (pack x _) = x

  project : ∀ {p q} → p ≡ q → payload p ≡ payload q
  project refl = refl

  lift : ∀ p q → payload p ≡ payload q → p ≡ q
  lift (pack x _) (pack y _) refl = refl

  project-lift : ∀ p q (e : payload p ≡ payload q) → project (lift p q e) ≡ e
  project-lift (pack x _) (pack y _) refl = refl

  lift-project : ∀ p q (e : p ≡ q) → lift p q (project e) ≡ e
  lift-project (pack x _) ._ refl = refl

-- Asking for equality of the witnesses as well would be unsound.
module WitnessCounterexample where
  open IrrelevantField ℕ (λ _ → Bool) using (pack)

  same-payload : pack 0 true ≡ pack 0 false
  same-payload = refl

  different : ¬ (true ≡ false)
  different ()

  no-recovery : ¬ (∀ (u v : Bool) → pack 0 u ≡ pack 0 v → u ≡ v)
  no-recovery recover = different (recover true false same-payload)

-- Decisions 0757 and 0759. Number fields in the order in which they
-- reach the solver. An erased pair occupies a slot even though it adds
-- no equation. The output records the source slots of pending equations.
module FieldPositions (forced : ℕ → Bool) where
  open import Agda.Builtin.List using (List; []; _∷_)

  data Field : Set where
    both-erased convertible unresolved : Field

  retain : ℕ → Field → Bool
  retain i both-erased = false
  retain i unresolved = true
  retain i convertible with forced i
  ... | true = false
  ... | false = true

  collect : ℕ → List Field → List ℕ → List ℕ
  collect i [] pending = pending
  collect i (f ∷ fs) pending with retain i f
  ... | true = collect (suc i) fs (i ∷ pending)
  ... | false = collect (suc i) fs pending

  selected : ℕ → List Field → List ℕ
  selected i [] = []
  selected i (f ∷ fs) with retain i f
  ... | true = i ∷ selected (suc i) fs
  ... | false = selected (suc i) fs

  reverse-onto : List ℕ → List ℕ → List ℕ
  reverse-onto [] ys = ys
  reverse-onto (x ∷ xs) ys = reverse-onto xs (x ∷ ys)

  -- Preserve multiplicities and the order of the pending suffix.
  order : ∀ i fs pending → collect i fs pending ≡ reverse-onto (selected i fs) pending
  order i [] pending = refl
  order i (f ∷ fs) pending with retain i f
  ... | true = order (suc i) fs (i ∷ pending)
  ... | false = order (suc i) fs pending

  data _∈_ (j : ℕ) : List ℕ → Set where
    head : ∀ {js} → j ∈ (j ∷ js)
    tail : ∀ {i js} → j ∈ js → j ∈ (i ∷ js)

  -- A retained field at absolute slot j in an input starting at i.
  data Required (i : ℕ) : List Field → ℕ → Set where
    first : ∀ {f fs} → retain i f ≡ true → Required i (f ∷ fs) i
    later : ∀ {f fs j} → Required (suc i) fs j → Required i (f ∷ fs) j

  ordinary : ∀ i fs → forced i ≡ false → Required i (convertible ∷ fs) i
  ordinary i fs h = first required
    where
    required : retain i convertible ≡ true
    required rewrite h = refl

  preserved : ∀ i fs {pending j} → j ∈ pending → j ∈ collect i fs pending
  preserved i [] p = p
  preserved i (f ∷ fs) p with retain i f
  ... | true = preserved (suc i) fs (tail p)
  ... | false = preserved (suc i) fs p

  complete : ∀ {i fs j} pending → Required i fs j → j ∈ collect i fs pending
  complete {i} {f ∷ fs} pending (first h) rewrite h = preserved (suc i) fs head
  complete {i} {f ∷ fs} pending (later req) with retain i f
  ... | true = complete (i ∷ pending) req
  ... | false = complete pending req

  data Source (i : ℕ) (fs : List Field) (pending : List ℕ) (j : ℕ) : Set where
    old : j ∈ pending → Source i fs pending j
    new : Required i fs j → Source i fs pending j

  -- Every output entry comes either from the pending list or from a
  -- required slot. Skipped fields cannot contribute spurious entries.
  source : ∀ i fs pending {j} → j ∈ collect i fs pending → Source i fs pending j
  source i [] pending p = old p
  source i (f ∷ fs) pending p with retain i f in kept
  ... | true with source (suc i) fs (i ∷ pending) p
  ...   | old head = new (first kept)
  ...   | old (tail q) = old q
  ...   | new req = new (later req)
  source i (f ∷ fs) pending p | false with source (suc i) fs pending p
  ...   | old q = old q
  ...   | new req = new (later req)

-- In mk : (n x : ℕ) → .ℕ → R n the solver sees the erased field,
-- then x, then n. Even when x agrees definitionally it stays pending.
module MixedFields where
  open import Agda.Builtin.List using ([]; _∷_)

  forced : ℕ → Bool
  forced 2 = true
  forced _ = false

  open FieldPositions forced using (both-erased; convertible; unresolved; collect)

  keep-payload : collect 0 (both-erased ∷ convertible ∷ convertible ∷ []) [] ≡ (1 ∷ [])
  keep-payload = refl

  keep-unsolved-index :
    collect 0 (both-erased ∷ convertible ∷ unresolved ∷ []) [] ≡ (2 ∷ 1 ∷ [])
  keep-unsolved-index = refl

-- A projected binary operation is definitionally equal to its eta
-- expansion. Matching the path determines only that operation.
module ProjectedOperation where
  record Pair : Set where
    constructor pair
    field op : ℕ → ℕ → ℕ
          tag : ℕ

  record Bundle : Set where
    constructor pack
    field inner : Pair

  open Pair using (op; tag)
  open Bundle using (inner)

  refine : (b : Bundle) (p : Pair) →
           (λ x y → op p x y) ≡ (λ x y → op (inner b) x y) →
           p ≡ pair (op (inner b)) (tag p)
  refine b p refl = refl

-- Pulling a relation back along F determines the hom field. The tag
-- remains an independent parameter of the implicit argument in observe.
module ReindexedRelation where
  record Relation (A : Set) : Set₁ where
    constructor rel
    field
      hom : A → A → Set
      tag : ℕ

  record Space : Set₁ where
    constructor space
    field
      carrier : Set
      structure : Relation carrier

  open Relation using (hom; tag)
  open Space using (carrier; structure)

  witness : (n : ℕ) → n ≡ n
  witness n = refl

  module _ (X Y : Space) (F : carrier X → carrier Y) where
    pull : carrier X → carrier X → Set
    pull = λ x y → hom (structure Y) (F x) (F y)

    recover : (hom (structure X) ≡ pull) →
      X ≡ space (carrier X) (rel pull (tag (structure X)))
    recover refl = refl

    observe : (hom (structure X) ≡ pull) → tag (structure X) ≡ tag (structure X)
    observe refl = witness _

  computes : (A : Set) (R : A → A → Set) (n : ℕ) →
    let X = space A (rel R n)
    in observe X X (λ x → x) refl ≡ refl
  computes A R n = refl

-- The first field is determined by a constant lambda. The second
-- field remains independent, including under a local module parameter.
module ConstantField where
  record Pair : Set where
    constructor pair
    field
      f : Bool → Bool
      tag : Bool

  open Pair using (f; tag)

  module _ (p : Pair) where
    alias : Bool → Bool
    alias = f p

    recover : alias ≡ (λ _ → true) → p ≡ pair (λ _ → true) (tag p)
    recover refl = refl

  computes : (b : Bool) → recover (pair (λ _ → true) b) refl ≡ refl
  computes b = refl
