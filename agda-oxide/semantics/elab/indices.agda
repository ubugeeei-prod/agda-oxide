{-# OPTIONS --safe --without-K #-}

module indices where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

data ⊥ : Set where

infix 3 ¬_

¬_ : Set → Set
¬ A = A → ⊥

-- Eta expansion introduces no new information about the two families.
eta-index : (F G : ℕ → ℕ → Set) →
            (λ x y → F x y) ≡ (λ x y → G x y) → F 0 1 ≡ G 0 1
eta-index F G refl = refl

eta-index-β : eta-index (λ _ _ → ℕ) (λ _ _ → ℕ) refl ≡ refl
eta-index-β = refl

transport-field : ∀ {A : Set} (B : A → Set) {x y} → x ≡ y → B x → B y
transport-field B refl value = value

module PairEquality {A : Set} {B : A → Set} {p@(x , u) q@(y , v) : Σ A B} where
  from-fields : Σ (x ≡ y) (λ eq → transport-field B eq u ≡ v) → p ≡ q
  from-fields (refl , refl) = refl

  to-fields : p ≡ q → Σ (x ≡ y) (λ eq → transport-field B eq u ≡ v)
  to-fields refl = refl , refl

  rebuild : (eq : p ≡ q) → from-fields (to-fields eq) ≡ eq
  rebuild refl = refl

  recover : (fields : Σ (x ≡ y) (λ eq → transport-field B eq u ≡ v)) →
            to-fields (from-fields fields) ≡ fields
  recover (refl , refl) = refl

-- The two second fields can live in different families. Refinement at
-- the first projection transports the right payload in its own family.
module Compare {I : Set} (A B : I → Set)
               ((x , u) : Σ I A) ((y , v) : Σ I B) where
  align : x ≡ y → B y → B x
  align refl w = w

  keep : x ≡ y → B x
  keep refl = v

keeps-right : {I : Set} (A B : I → Set) (x : I) (u : A x) (v : B x) →
              Compare.keep A B (x , u) (x , v) refl ≡ v
keeps-right A B x u v = refl

-- Solving for the point of a nested eta pair preserves its carrier
-- and transports the payload in the outer record.
module NestedPoint where
  record Pointed : Set₁ where
    constructor pt
    field Carrier : Set
          point : Carrier
  open Pointed using (Carrier; point)

  record Bundle (P : Pointed → Set) : Set₁ where
    constructor box
    field base : Pointed
          tag : P base
  open Bundle using (base; tag)

  keep : {P : Pointed → Set} (n : Bundle P) (f : ℕ → Carrier (base n)) (x : ℕ) →
         point (base n) ≡ f x → P (pt (Carrier (base n)) (f x))
  keep n f x refl = tag n

  keep-β : {P : Pointed → Set} {A : Set} (f : ℕ → A) (x : ℕ) (v : P (pt A (f x))) →
           keep {P} (box (pt A (f x)) v) f x refl ≡ v
  keep-β f x v = refl

-- Refining the first field against a constructor transports the payload
-- to its selected type. The computation rule preserves the value.
module Selected where
  record Choice (P : Bool → Set) : Set where
    constructor choose
    field
      tag : Bool
      payload : P tag
  open Choice using (tag; payload)

  keep : ∀ {P} (d : Choice P) → tag d ≡ true → P true
  keep d refl = d .payload

  keep-β : ∀ {P : Bool → Set} (x : P true) → keep (choose {P} true x) refl ≡ x
  keep-β x = refl

-- A second projection can select a new tag without changing the
-- payload. In the branch its type is indexed by the selected tag.
module NestedField where
  open Selected using (Choice; choose)
  open Choice using (tag; payload)

  record Bundle (P : Bool → Set) : Set where
    constructor bundle
    field target : Choice P
  open Bundle using (target)

  keep : ∀ {P} (b : Bundle P) (d : Choice P) →
         tag d ≡ tag (target b) → P (tag (target b))
  keep b d refl = payload d

  keep-β : ∀ {P : Bool → Set} (i : Bool) (x y : P i) →
           keep (bundle {P} (choose i x)) (choose i y) refl ≡ y
  keep-β i x y = refl

-- Matching on a value of an indexed family unifies the family's indices with
-- those of each constructor. The unifier uses four rules; these are the facts
-- about constructors that justify them, stated for ℕ.

-- Injectivity: c x = c y reduces to x = y.
injectivity : ∀ {m n} → suc m ≡ suc n → m ≡ n
injectivity refl = refl

-- Conflict: distinct constructors are never equal, so the case is impossible.
conflict : ∀ {n} → ¬ (zero ≡ suc n)
conflict ()

conflict′ : ∀ {n} → ¬ (suc n ≡ zero)
conflict′ ()

-- Cycle: a value is never a proper part of itself, so the case is impossible.
cycle : ∀ n → ¬ (n ≡ suc n)
cycle zero ()
cycle (suc n) p = cycle n (injectivity p)

cycle₂ : ∀ n → ¬ (n ≡ suc (suc n))
cycle₂ zero ()
cycle₂ (suc n) p = cycle₂ n (injectivity p)

-- Solution: an equation x = t with x a variable is eliminated by replacing x.
-- Anything that holds of t holds of x.
solution : ∀ (P : ℕ → Set) {x t} → x ≡ t → P t → P x
solution P refl p = p

solution′ : ∀ (P : ℕ → Set) {x t} → t ≡ x → P t → P x
solution′ P refl p = p

-- Injectivity repeats through nested constructors.
injectivity₂ : ∀ {m n} → suc (suc m) ≡ suc (suc n) → m ≡ n
injectivity₂ p = injectivity (injectivity p)

-- The indices of these values already fix both arguments preceding the
-- evidence. Matching their equality determines the evidence, without any
-- reflexive equation on the fixed arguments.
infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

evidence-injectivity : ∀ {m n} {p q : m ≤ n} → s≤s p ≡ s≤s q → p ≡ q
evidence-injectivity refl = refl

-- The length of a cons cell is fixed by the type of its tail, so the
-- indices of here fix n twice without making n a repeated index.
data Vec (A : Set) : ℕ → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

data Any {A : Set} (P : A → Set) : ∀ {n} → Vec A n → Set where
  here : ∀ {n x} {xs : Vec A n} → P x → Any P (x ∷ xs)

here-injective : ∀ {A : Set} {P : A → Set} {n x} {xs : Vec A n} {p q : P x} →
                 here {P = P} {xs = xs} p ≡ here q → p ≡ q
here-injective refl = refl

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

-- A record with eta-equality has a value exactly when each field has one, so
-- one empty field makes the record empty and an absurd pattern may stand for
-- it. A datatype is different: its constructors are looked at, not what they
-- take.
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open _×_ using (fst; snd)

-- The index determines k, m and ks through a list constructor and an
-- eta pair. The head and tail remain independent payloads.
module IndexedArgs (Kind : Set) (Term : Kind → ℕ → Set) where
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Nat using (_+_)

  data Args : ℕ → List (Kind × ℕ) → Set where
    nil : ∀ {n} → Args n []
    cons : ∀ {n k m ks} → Term k (m + n) → Args n ks → Args n ((k , m) ∷ ks)

  module _ {n k m ks} {t u : Term k (m + n)} {ts us : Args n ks} where
    split : cons {m = m} t ts ≡ cons {m = m} u us → (t ≡ u) × (ts ≡ us)
    split refl = refl , refl

    join : (t ≡ u) × (ts ≡ us) → cons {m = m} t ts ≡ cons {m = m} u us
    join (refl , refl) = refl

    rebuild : (p : cons {m = m} t ts ≡ cons {m = m} u us) → join (split p) ≡ p
    rebuild refl = refl

    recover : (q : (t ≡ u) × (ts ≡ us)) → split (join q) ≡ q
    recover (refl , refl) = refl

empty-field₁ : ∀ {A B : Set} → ¬ A → ¬ (A × B)
empty-field₁ ¬a p = ¬a (fst p)

empty-field₂ : ∀ {A B : Set} → ¬ B → ¬ (A × B)
empty-field₂ ¬b p = ¬b (snd p)

-- The rule reaches through records nested in records.
empty-nested : ∀ {A B C : Set} → ¬ C → ¬ (A × (B × C))
empty-nested ¬c = empty-field₂ (empty-field₂ ¬c)

-- The converse: a record whose fields all have values has one.
inhabited : ∀ {A B : Set} → A → B → A × B
inhabited a b = a , b

-- Refining n through the equality makes the record's field empty.
record ZeroOnly (n : ℕ) : Set where
  field
    evidence : n ≡ zero

absurd-before-equality : ∀ {n} → .{{ZeroOnly n}} → n ≡ suc zero → ⊥
absurd-before-equality {{()}} refl

absurd-after-equality : ∀ {n} → n ≡ suc zero → ZeroOnly n → ⊥
absurd-after-equality refl ()

-- Decision 0749. Model an empty datatype and finite eta records with
-- zero or two independent fields. Search the left field first, stopping
-- on an empty field or on exhaustion.
module RecordSearch where
  open import Agda.Builtin.Nat using (_+_)
  open import Agda.Builtin.Unit using (⊤; tt)

  data Shape : Set where
    void unit : Shape
    pair : Shape → Shape → Shape

  Value : Shape → Set
  Value void = ⊥
  Value unit = ⊤
  Value (pair a b) = Value a × Value b

  data Result : Set where
    empty occupied exhausted : Result

  then-check : Result → Result → Result
  then-check empty _ = empty
  then-check exhausted _ = exhausted
  then-check occupied r = r

  search : ℕ → Shape → Result
  search d void = empty
  search d unit = occupied
  search zero (pair a b) = exhausted
  search (suc d) (pair a b) = then-check (search d a) (search d b)

  -- A path to a record whose fields would require one more descent.
  data Beyond : ℕ → Shape → Set where
    limit : ∀ {a b} → Beyond zero (pair a b)
    left : ∀ {d a b} → Beyond d a → Beyond (suc d) (pair a b)
    right : ∀ {d a b} → Beyond d b → Beyond (suc d) (pair a b)

  Evidence : ℕ → Shape → Result → Set
  Evidence d t empty = ¬ Value t
  Evidence d t occupied = Value t
  Evidence d t exhausted = Beyond d t

  combine : ∀ d a b r s → Evidence d a r → Evidence d b s →
    Evidence (suc d) (pair a b) (then-check r s)
  combine d a b empty s no _ = empty-field₁ no
  combine d a b exhausted s path _ = left path
  combine d a b occupied empty _ no = empty-field₂ no
  combine d a b occupied occupied x y = inhabited x y
  combine d a b occupied exhausted _ path = right path

  sound : ∀ d t → Evidence d t (search d t)
  sound d void = λ x → x
  sound d unit = tt
  sound zero (pair a b) = limit
  sound (suc d) (pair a b) =
    combine d a b (search d a) (search d b) (sound d a) (sound d b)

  -- Increasing the budget can only change a previous exhaustion.
  data Refines : Result → Result → Set where
    still-empty : Refines empty empty
    still-occupied : Refines occupied occupied
    resume : ∀ {r} → Refines exhausted r

  refine-pair : ∀ {r r′ s s′} → Refines r r′ → Refines s s′ →
    Refines (then-check r s) (then-check r′ s′)
  refine-pair still-empty _ = still-empty
  refine-pair still-occupied next = next
  refine-pair resume _ = resume

  monotone : ∀ d n t → Refines (search d t) (search (d + n) t)
  monotone d n void = still-empty
  monotone d n unit = still-occupied
  monotone zero n (pair a b) = resume
  monotone (suc d) n (pair a b) =
    refine-pair (monotone d n a) (monotone d n b)

  -- A chain of records with one varying field and one trivial field.
  wrap : ℕ → Shape → Shape
  wrap zero t = t
  wrap (suc n) t = pair (wrap n t) unit

  same : ∀ r → then-check r occupied ≡ r
  same empty = refl
  same occupied = refl
  same exhausted = refl

  -- At any boundary, precisely the remaining search has to decide.
  boundary : ∀ d t → search d (wrap d t) ≡ search zero t
  boundary zero t = refl
  boundary (suc d) t rewrite boundary d t = same (search zero t)

  empty-at-limit : ∀ d → search d (wrap d void) ≡ empty
  empty-at-limit d = boundary d void

  fieldless-at-limit : ∀ d → search d (wrap d unit) ≡ occupied
  fieldless-at-limit d = boundary d unit

  past-limit : ∀ d t → search d (wrap d (pair t unit)) ≡ exhausted
  past-limit d t = boundary d (pair t unit)

  short-circuit : search 1 (pair void (pair unit unit)) ≡ empty
  short-circuit = refl

------------------------------------------------------------------------
-- The cycle rule needs a strongly rigid occurrence

-- `unify_indices` meets an equation `x = t` with x a flexible variable.
-- If x occurs in t, the equation is impossible only when the occurrence is
-- strongly rigid: reached from the root of t through constructors alone.
-- An occurrence under a function call, such as n in `suc (pred n)`, does
-- not rule the equation out: n = 1 solves it. Treating every occurrence
-- under a constructor head as a cycle would let a clause refute a
-- satisfiable equation and prove ⊥.
--
-- The model is first-order. A term is a variable, a constructor applied to
-- terms, or a stuck head (a defined function, postulate, or projection)
-- applied to terms. A value is a finite tree of constructors, so the model
-- covers inductive datatypes only; coinductive constructors (a stream
-- `xs = cons a xs` is solvable) and records with eta-equality are not
-- modelled, and the rule below must not be read as covering them. Stuck heads may denote any function on values. It omits
-- binders, metavariables, literals, and the other unification rules. This
-- is a specification of the rule. It is not a proof about `indices.ml`;
-- the executable cases in `indices_test.ml` check the implementation.

module Occurs where
  open import Agda.Builtin.Nat using (_+_; _==_)
  open import Agda.Builtin.List using (List; []; _∷_)

  data Term : Set where
    var : ℕ → Term
    con : ℕ → List Term → Term
    stuck : ℕ → List Term → Term

  data Value : Set where
    node : ℕ → List Value → Value

  -- An assignment of values to variables, and a meaning for each stuck head.
  Assignment : Set
  Assignment = ℕ → Value

  Heads : Set
  Heads = ℕ → List Value → Value

  mutual
    eval : Assignment → Heads → Term → Value
    eval σ φ (var x) = σ x
    eval σ φ (con c ts) = node c (evals σ φ ts)
    eval σ φ (stuck f ts) = φ f (evals σ φ ts)

    evals : Assignment → Heads → List Term → List Value
    evals σ φ [] = []
    evals σ φ (t ∷ ts) = eval σ φ t ∷ evals σ φ ts

  -- x occurs in t from the root through constructors alone.
  mutual
    data Rigid (x : ℕ) : Term → Set where
      here : Rigid x (var x)
      under : ∀ {c ts} → RigidIn x ts → Rigid x (con c ts)

    data RigidIn (x : ℕ) : List Term → Set where
      now : ∀ {t ts} → Rigid x t → RigidIn x (t ∷ ts)
      later : ∀ {t ts} → RigidIn x ts → RigidIn x (t ∷ ts)

  -- x occurs anywhere in t, the test that `mentions` performs.
  mutual
    data Mentions (x : ℕ) : Term → Set where
      here : Mentions x (var x)
      in-con : ∀ {c ts} → MentionsIn x ts → Mentions x (con c ts)
      in-stuck : ∀ {f ts} → MentionsIn x ts → Mentions x (stuck f ts)

    data MentionsIn (x : ℕ) : List Term → Set where
      now : ∀ {t ts} → Mentions x t → MentionsIn x (t ∷ ts)
      later : ∀ {t ts} → MentionsIn x ts → MentionsIn x (t ∷ ts)

  ≤-refl : ∀ n → n ≤ n
  ≤-refl zero = z≤n
  ≤-refl (suc n) = s≤s (≤-refl n)

  ≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
  ≤-trans z≤n q = z≤n
  ≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

  ≤-left : ∀ m n → m ≤ m + n
  ≤-left zero n = z≤n
  ≤-left (suc m) n = s≤s (≤-left m n)

  ≤-right : ∀ m n → n ≤ m + n
  ≤-right zero n = ≤-refl n
  ≤-right (suc m) n = ≤-trans (≤-right m n) (≤-suc (m + n))
    where
    ≤-suc : ∀ k → k ≤ suc k
    ≤-suc zero = z≤n
    ≤-suc (suc k) = s≤s (≤-suc k)

  suc-≰ : ∀ n → suc n ≤ n → ⊥
  suc-≰ (suc n) (s≤s p) = suc-≰ n p

  -- The number of constructors in a value.
  mutual
    size : Value → ℕ
    size (node c vs) = suc (sizes vs)

    sizes : List Value → ℕ
    sizes [] = 0
    sizes (v ∷ vs) = size v + sizes vs

  -- A strongly rigid occurrence's value is part of the whole value.
  mutual
    rigid-part : ∀ {x t} σ φ → Rigid x t → size (σ x) ≤ size (eval σ φ t)
    rigid-part {x} σ φ here = ≤-refl (size (σ x))
    rigid-part σ φ (under inside) = ≤-trans (rigid-parts σ φ inside) (≤-right 1 _)

    rigid-parts : ∀ {x ts} σ φ → RigidIn x ts → size (σ x) ≤ sizes (evals σ φ ts)
    rigid-parts {ts = t ∷ ts} σ φ (now inside) =
      ≤-trans (rigid-part σ φ inside) (≤-left (size (eval σ φ t)) _)
    rigid-parts {ts = t ∷ ts} σ φ (later inside) =
      ≤-trans (rigid-parts σ φ inside) (≤-right (size (eval σ φ t)) _)

  cong-size : ∀ {u v} → u ≡ v → size u ≡ size v
  cong-size refl = refl

  ≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
  ≡-≤ {m} refl = ≤-refl m

  -- Cycle: a strongly rigid occurrence below a constructor makes `x = t`
  -- false under every assignment and every meaning of the stuck heads.
  rigid-cycle : ∀ {x c ts} → RigidIn x ts →
    ∀ σ φ → ¬ (σ x ≡ eval σ φ (con c ts))
  rigid-cycle inside σ φ equal =
    suc-≰ _ (≤-trans (s≤s (rigid-parts σ φ inside)) (≡-≤ (cong-size (sym′ equal))))
    where
    sym′ : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
    sym′ refl = refl

  -- An occurrence under a stuck head does not: `n = suc (pred n)` mentions
  -- n below the constructor suc, yet n = 1 solves it.
  pred-term : Term
  pred-term = con 1 (stuck 0 (var 0 ∷ []) ∷ [])

  one : Value
  one = node 1 (node 0 [] ∷ [])

  predecessor : Heads
  predecessor f (node 1 (v ∷ []) ∷ []) = v
  predecessor f vs = node 0 []

  mentioned : Mentions 0 pred-term
  mentioned = in-con (now (in-stuck (now here)))

  solved : (λ _ → one) 0 ≡ eval (λ _ → one) predecessor pred-term
  solved = refl

  -- So refuting every equation whose constructor-headed side mentions the
  -- variable is unsound: some such equation has a solution.
  mentions-unsound : ¬ (∀ {x c ts} → MentionsIn x ts → ∀ σ φ → ¬ (σ x ≡ eval σ φ (con c ts)))
  mentions-unsound refute =
    refute {0} {1} {stuck 0 (var 0 ∷ []) ∷ []} (now (in-stuck (now here))) (λ _ → one) predecessor refl

  -- The same equation on ℕ, as the elaborator sees it.
  pred : ℕ → ℕ
  pred zero = zero
  pred (suc n) = n

  pred-solvable : Σ ℕ (λ n → n ≡ suc (pred n))
  pred-solvable = suc zero , refl

  -- A decision procedure for strong rigidity. Its `true` answers are sound,
  -- so a unifier that reports a cycle only when it returns `true` is sound.
  _∨_ : Bool → Bool → Bool
  true ∨ b = true
  false ∨ b = b

  mutual
    rigid? : ℕ → Term → Bool
    rigid? x (var y) = x == y
    rigid? x (con c ts) = rigid-in? x ts
    rigid? x (stuck f ts) = false

    rigid-in? : ℕ → List Term → Bool
    rigid-in? x [] = false
    rigid-in? x (t ∷ ts) = rigid? x t ∨ rigid-in? x ts

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero p = refl
  ==-sound (suc m) (suc n) p = cong-suc (==-sound m n p)
    where
    cong-suc : ∀ {a b} → a ≡ b → suc a ≡ suc b
    cong-suc refl = refl

  mutual
    rigid?-sound : ∀ x t → rigid? x t ≡ true → Rigid x t
    rigid?-sound x (var y) found with ==-sound x y found
    ... | refl = here
    rigid?-sound x (con c ts) found = under (rigid-in?-sound x ts found)

    rigid-in?-sound : ∀ x ts → rigid-in? x ts ≡ true → RigidIn x ts
    rigid-in?-sound x (t ∷ ts) found with rigid? x t in at
    ... | true = now (rigid?-sound x t at)
    ... | false = later (rigid-in?-sound x ts found)

  -- The checked rule: a cycle is reported only for a strongly rigid
  -- occurrence below a constructor, and then no assignment solves it.
  decided-cycle : ∀ x c ts → rigid-in? x ts ≡ true →
    ∀ σ φ → ¬ (σ x ≡ eval σ φ (con c ts))
  decided-cycle x c ts found = rigid-cycle (rigid-in?-sound x ts found)

  -- Solution: when x does not occur in t at all, assigning x the value of t
  -- solves `x = t`, so such an equation is never impossible.
  mutual
    mentions? : ℕ → Term → Bool
    mentions? x (var y) = x == y
    mentions? x (con c ts) = mentions-in? x ts
    mentions? x (stuck f ts) = mentions-in? x ts

    mentions-in? : ℕ → List Term → Bool
    mentions-in? x [] = false
    mentions-in? x (t ∷ ts) = mentions? x t ∨ mentions-in? x ts

  update : Assignment → ℕ → Value → Assignment
  update σ x v y with x == y
  ... | true = v
  ... | false = σ y

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  update-at : ∀ σ x v → update σ x v x ≡ v
  update-at σ x v with x == x | ==-refl x
  ... | true | refl = refl

  ∨-false : ∀ a b → (a ∨ b) ≡ false → Σ (a ≡ false) (λ _ → b ≡ false)
  ∨-false false false refl = refl , refl

  mutual
    fresh-eval : ∀ σ φ x v t → mentions? x t ≡ false → eval (update σ x v) φ t ≡ eval σ φ t
    fresh-eval σ φ x v (var y) fresh with x == y
    fresh-eval σ φ x v (var y) () | true
    ... | false = refl
    fresh-eval σ φ x v (con c ts) fresh = cong-node (fresh-evals σ φ x v ts fresh)
      where
      cong-node : ∀ {us vs} → us ≡ vs → node c us ≡ node c vs
      cong-node refl = refl
    fresh-eval σ φ x v (stuck f ts) fresh = cong-head (fresh-evals σ φ x v ts fresh)
      where
      cong-head : ∀ {us vs} → us ≡ vs → φ f us ≡ φ f vs
      cong-head refl = refl

    fresh-evals : ∀ σ φ x v ts → mentions-in? x ts ≡ false →
      evals (update σ x v) φ ts ≡ evals σ φ ts
    fresh-evals σ φ x v [] fresh = refl
    fresh-evals σ φ x v (t ∷ ts) fresh with ∨-false (mentions? x t) _ fresh
    ... | head , rest with fresh-eval σ φ x v t head | fresh-evals σ φ x v ts rest
    ... | p | q = cong-∷ p q
      where
      cong-∷ : ∀ {a b : Value} {as bs} → a ≡ b → as ≡ bs → (a ∷ as) ≡ (b ∷ bs)
      cong-∷ refl refl = refl

  solution-solves : ∀ σ φ x t → mentions? x t ≡ false →
    let σ′ = update σ x (eval σ φ t) in σ′ x ≡ eval σ′ φ t
  solution-solves σ φ x t fresh =
    trans′ (update-at σ x (eval σ φ t)) (sym′ (fresh-eval σ φ x (eval σ φ t) t fresh))
    where
    sym′ : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
    sym′ refl = refl
    trans′ : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
    trans′ refl q = q

------------------------------------------------------------------------
-- Natural-number literals are constructor trees

-- `unify_indices` decides an equation between a `Nat` literal and a
-- literal or a constructor without unfolding the literal: equal literals
-- agree, `n = zero` holds only for n = 0, `n = suc t` becomes `n - 1 = t`
-- for n > 0, and every other case is impossible. In the term model of
-- `Occurs` a literal stands for its constructor tree, with constructor 0
-- as `zero` and 1 as `suc`. The proofs below show that each of these
-- decisions keeps exactly the solutions of the equation it replaces. They
-- do not cover other literal types, which are compared by value, or
-- whether the elaborator's `ZERO` and `SUC` builtins are these
-- constructors.

module Literals where
  open import Agda.Builtin.List using (List; []; _∷_)
  open Occurs using (Term; con; Value; node; eval; Assignment; Heads)

  lit : ℕ → Term
  lit zero = con 0 []
  lit (suc n) = con 1 (lit n ∷ [])

  numeral : ℕ → Value
  numeral zero = node 0 []
  numeral (suc n) = node 1 (numeral n ∷ [])

  -- A literal has the same value under every assignment.
  lit-value : ∀ σ φ n → eval σ φ (lit n) ≡ numeral n
  lit-value σ φ zero = refl
  lit-value σ φ (suc n) rewrite lit-value σ φ n = refl

  peel : ∀ {u v} → node 1 (u ∷ []) ≡ node 1 (v ∷ []) → u ≡ v
  peel refl = refl

  -- Equal literals agree and different ones conflict.
  numeral-injective : ∀ m n → numeral m ≡ numeral n → m ≡ n
  numeral-injective zero zero equal = refl
  numeral-injective zero (suc n) ()
  numeral-injective (suc m) zero ()
  numeral-injective (suc m) (suc n) equal with numeral-injective m n (peel equal)
  ... | refl = refl

  -- A literal against a constructor: either `zero` with no fields and the
  -- literal 0, or `suc` with one field holding the predecessor. Any other
  -- constructor or field count, and 0 against `suc`, are impossible.
  data Against (n c : ℕ) (vs : List Value) : Set where
    at-zero : n ≡ 0 → c ≡ 0 → vs ≡ [] → Against n c vs
    at-suc : ∀ k → n ≡ suc k → c ≡ 1 → vs ≡ (numeral k ∷ []) → Against n c vs

  against : ∀ n c vs → numeral n ≡ node c vs → Against n c vs
  against zero .0 .[] refl = at-zero refl refl refl
  against (suc k) .1 .(numeral k ∷ []) refl = at-suc k refl refl refl

  -- So `suc k = suc t` holds exactly when `k = t` does …
  suc-step : ∀ σ φ k t →
    numeral (suc k) ≡ eval σ φ (con 1 (t ∷ [])) → numeral k ≡ eval σ φ t
  suc-step σ φ k t equal = peel equal

  suc-step′ : ∀ σ φ k t →
    numeral k ≡ eval σ φ t → numeral (suc k) ≡ eval σ φ (con 1 (t ∷ []))
  suc-step′ σ φ k t equal rewrite equal = refl

  -- … `0 = suc t` never holds …
  zero-suc : ∀ σ φ t → ¬ (numeral 0 ≡ eval σ φ (con 1 (t ∷ [])))
  zero-suc σ φ t ()

  -- … and no literal equals a constructor other than `zero` and `suc`.
  other : ∀ σ φ n c ts → ¬ (c ≡ 0) → ¬ (c ≡ 1) → ¬ (numeral n ≡ eval σ φ (con c ts))
  other σ φ n c ts not-zero not-suc equal with against n c _ equal
  ... | at-zero _ is-zero _ = not-zero is-zero
  ... | at-suc _ _ is-suc _ = not-suc is-suc

------------------------------------------------------------------------
-- A cycle through the field of an eta record

-- Agda eta-expands a variable of an eta record type before its cycle
-- check. `b = box (suc (unbox b))` becomes the field equation
-- `unbox b = suc (unbox b)`, a strongly rigid cycle, so Agda accepts
-- `eta b ()`. agx does not follow record constructors in
-- `occurs_strongly_rigid` and leaves the equation undecided (record 0469),
-- which is incomplete but sound. This section states when following a
-- record constructor is sound.
--
-- The model extends the terms of `Occurs` with projections. A projection
-- reads a field of a value. `RigidField x i t` says that the projection
-- `proj i (var x)` occurs in t from the root through constructors alone.
-- The section proves:
--
-- * `eta-cycle`: if field i of the record constructor holds a constructor
--   below which `proj i (var x)` occurs strongly rigidly, then
--   `x = con r ts` has no solution under any assignment and any meaning
--   of the stuck heads.
-- * `eta-cycle?-sound`: a boolean check of that condition, field by
--   field, answers `true` only when it holds.
-- * Two equations that the rule must leave alone, each with a solution:
--   `b = box (unbox b)` holds for every record value, since eta makes it
--   reflexive, and `p = (suc (snd p) , zero)` mentions `snd p` below a
--   constructor in the first field yet p = (1 , 0) solves it.
--
-- Only a projection of the same field counts, read directly; a cycle
-- that passes through other fields, such as `p = (suc (snd p) , fst p)`,
-- needs the field equations to be solved one after another, and the
-- check leaves it undecided. The model assumes that a record value is
-- its constructor applied to its fields, which is what eta-equality
-- gives, and omits types, irrelevant fields, and coinductive records.
-- It is a specification of the rule, not a proof about `indices.ml`.
module EtaCycles where
  open import Agda.Builtin.Nat using (_==_; _+_)
  open import Agda.Builtin.List using (List; []; _∷_)
  open Occurs using
    (Value; node; size; sizes; ≤-refl; ≤-trans; ≤-left; ≤-right; suc-≰;
     cong-size; ≡-≤; Heads; Assignment; _∨_; ==-sound)

  data Term : Set where
    var : ℕ → Term
    con : ℕ → List Term → Term
    stuck : ℕ → List Term → Term
    proj : ℕ → Term → Term

  field-at : ℕ → List Value → Value
  field-at _ [] = node 0 []
  field-at zero (v ∷ vs) = v
  field-at (suc i) (v ∷ vs) = field-at i vs

  project : ℕ → Value → Value
  project i (node c vs) = field-at i vs

  eval : Assignment → Heads → Term → Value
  evals : Assignment → Heads → List Term → List Value

  eval σ φ (var x) = σ x
  eval σ φ (con c ts) = node c (evals σ φ ts)
  eval σ φ (stuck f ts) = φ f (evals σ φ ts)
  eval σ φ (proj i t) = project i (eval σ φ t)

  evals σ φ [] = []
  evals σ φ (t ∷ ts) = eval σ φ t ∷ evals σ φ ts

  -- proj i (var x) occurs in t from the root through constructors alone.
  data RigidField (x i : ℕ) : Term → Set
  data RigidFields (x i : ℕ) : List Term → Set

  data RigidField x i where
    here : RigidField x i (proj i (var x))
    under : ∀ {c ts} → RigidFields x i ts → RigidField x i (con c ts)

  data RigidFields x i where
    now : ∀ {t ts} → RigidField x i t → RigidFields x i (t ∷ ts)
    later : ∀ {t ts} → RigidFields x i ts → RigidFields x i (t ∷ ts)

  -- The value of such an occurrence is part of the whole value.
  field-part : ∀ {x i t} σ φ → RigidField x i t →
    size (project i (σ x)) ≤ size (eval σ φ t)
  fields-part : ∀ {x i ts} σ φ → RigidFields x i ts →
    size (project i (σ x)) ≤ sizes (evals σ φ ts)

  field-part {x} {i} σ φ here = ≤-refl (size (project i (σ x)))
  field-part σ φ (under inside) = ≤-trans (fields-part σ φ inside) (≤-right 1 _)

  fields-part {ts = t ∷ ts} σ φ (now inside) =
    ≤-trans (field-part σ φ inside) (≤-left (size (eval σ φ t)) _)
  fields-part {ts = t ∷ ts} σ φ (later inside) =
    ≤-trans (fields-part σ φ inside) (≤-right (size (eval σ φ t)) _)

  -- The field at position i of a list of terms.
  data At : ℕ → List Term → Term → Set where
    first : ∀ {t ts} → At zero (t ∷ ts) t
    next : ∀ {i t u ts} → At i ts t → At (suc i) (u ∷ ts) t

  at-field : ∀ {i ts t} σ φ → At i ts t → field-at i (evals σ φ ts) ≡ eval σ φ t
  at-field σ φ first = refl
  at-field σ φ (next a) = at-field σ φ a

  cong-project : ∀ i {u v} → u ≡ v → project i u ≡ project i v
  cong-project i refl = refl

  trans : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
  trans refl q = q

  -- Cycle: a field that holds its own projection below a constructor.
  eta-cycle : ∀ {x r i ts c us} → At i ts (con c us) → RigidFields x i us →
    ∀ σ φ → ¬ (σ x ≡ eval σ φ (con r ts))
  eta-cycle {x} {r} {i} {ts} {c} {us} a inside σ φ equal =
    suc-≰ _ (≤-trans (s≤s (fields-part σ φ inside)) (≡-≤ (cong-size same)))
    where
      same : eval σ φ (con c us) ≡ project i (σ x)
      same = trans (sym′ (at-field σ φ a)) (sym′ (cong-project i equal))
        where
          sym′ : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
          sym′ refl = refl

  -- The check: some field i is a constructor below which proj i (var x)
  -- occurs strongly rigidly.
  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ b = false

  proj-here? : ℕ → ℕ → ℕ → Term → Bool
  proj-here? x i j (var y) = (i == j) ∧ (x == y)
  proj-here? x i j (con _ _) = false
  proj-here? x i j (stuck _ _) = false
  proj-here? x i j (proj _ _) = false

  rigid? : ℕ → ℕ → Term → Bool
  rigid-in? : ℕ → ℕ → List Term → Bool

  rigid? x i (var y) = false
  rigid? x i (con c ts) = rigid-in? x i ts
  rigid? x i (stuck f ts) = false
  rigid? x i (proj j t) = proj-here? x i j t

  rigid-in? x i [] = false
  rigid-in? x i (t ∷ ts) = rigid? x i t ∨ rigid-in? x i ts

  below? : ℕ → ℕ → Term → Bool
  below? x i (var _) = false
  below? x i (con c us) = rigid-in? x i us
  below? x i (stuck _ _) = false
  below? x i (proj _ _) = false

  fields? : ℕ → ℕ → List Term → Bool
  fields? x i [] = false
  fields? x i (t ∷ ts) = below? x i t ∨ fields? x (suc i) ts

  eta-cycle? : ℕ → List Term → Bool
  eta-cycle? x ts = fields? x zero ts

  -- Its `true` answers are sound.
  ∨-elim : ∀ {A : Set} a {b} → (a ∨ b) ≡ true → (a ≡ true → A) → (b ≡ true → A) → A
  ∨-elim true _ f _ = f refl
  ∨-elim false p _ g = g p

  ∧-left : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
  ∧-left {true} _ = refl
  ∧-left {false} ()

  ∧-right : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
  ∧-right {true} p = p
  ∧-right {false} ()

  at-here : ∀ {x i j y} → i ≡ j → x ≡ y → RigidField x i (proj j (var y))
  at-here refl refl = here

  rigid?-sound : ∀ x i t → rigid? x i t ≡ true → RigidField x i t
  rigid-in?-sound : ∀ x i ts → rigid-in? x i ts ≡ true → RigidFields x i ts

  rigid?-sound x i (var y) ()
  rigid?-sound x i (con c ts) p = under (rigid-in?-sound x i ts p)
  rigid?-sound x i (stuck f ts) ()
  rigid?-sound x i (proj j (var y)) p =
    at-here (==-sound i j (∧-left p)) (==-sound x y (∧-right {i == j} p))
  rigid?-sound x i (proj j (con _ _)) ()
  rigid?-sound x i (proj j (stuck _ _)) ()
  rigid?-sound x i (proj j (proj _ _)) ()

  rigid-in?-sound x i [] ()
  rigid-in?-sound x i (t ∷ ts) p =
    ∨-elim (rigid? x i t) p (λ q → now (rigid?-sound x i t q))
      (λ q → later (rigid-in?-sound x i ts q))

  record Found (x i : ℕ) (ts : List Term) : Set where
    constructor found
    field
      {index cons} : ℕ
      {args} : List Term
      position : At index ts (con cons args)
      rigid : RigidFields x (index + i) args

  subst : ∀ {A : Set} (P : A → Set) {a b} → a ≡ b → P a → P b
  subst P refl p = p

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero n = refl
  +-suc (suc m) n = cong-suc (+-suc m n)
    where
      cong-suc : ∀ {a b} → a ≡ b → suc a ≡ suc b
      cong-suc refl = refl

  +-zero : ∀ m → m + zero ≡ m
  +-zero zero = refl
  +-zero (suc m) = cong-suc (+-zero m)
    where
      cong-suc : ∀ {a b} → a ≡ b → suc a ≡ suc b
      cong-suc refl = refl

  shift : ∀ {x i t ts} → Found x (suc i) ts → Found x i (t ∷ ts)
  shift {x} {i} (found {j} {c} {us} a r) =
    found (next a) (subst (λ k → RigidFields x k us) (+-suc j i) r)

  below?-sound : ∀ x i t ts → below? x i t ≡ true → Found x i (t ∷ ts)
  below?-sound x i (var _) ts ()
  below?-sound x i (con c us) ts p = found first (rigid-in?-sound x i us p)
  below?-sound x i (stuck _ _) ts ()
  below?-sound x i (proj _ _) ts ()

  fields?-sound : ∀ x i ts → fields? x i ts ≡ true → Found x i ts
  fields?-sound x i [] ()
  fields?-sound x i (t ∷ ts) p =
    ∨-elim (below? x i t) p (λ q → below?-sound x i t ts q)
      (λ q → shift (fields?-sound x (suc i) ts q))

  eta-cycle?-sound : ∀ x r ts → eta-cycle? x ts ≡ true →
    ∀ σ φ → ¬ (σ x ≡ eval σ φ (con r ts))
  eta-cycle?-sound x r ts p with fields?-sound x zero ts p
  ... | found {j} {c} {us} a rigid =
    eta-cycle a (subst (λ k → RigidFields x k us) (+-zero j) rigid)

  -- `b = box (suc (unbox b))`, with box and suc numbered 0 and 1, is a cycle.
  unbox-b : Term
  unbox-b = proj 0 (var 0)

  _ : eta-cycle? 0 (con 1 (unbox-b ∷ []) ∷ []) ≡ true
  _ = refl

  -- `b = box (unbox b)` is reflexive under eta: every record value solves
  -- it, and the check leaves it alone.
  _ : eta-cycle? 0 (unbox-b ∷ []) ≡ false
  _ = refl

  eta-reflexive : ∀ v φ → let σ = λ (_ : ℕ) → node 0 (v ∷ []) in
    σ 0 ≡ eval σ φ (con 0 (unbox-b ∷ []))
  eta-reflexive v φ = refl

  -- `p = (suc (snd p) , zero)` mentions snd p below suc in the first field,
  -- yet p = (1 , 0) solves it, and the check leaves it alone.
  one-zero : Value
  one-zero = node 0 (node 1 (node 0 [] ∷ []) ∷ node 0 [] ∷ [])

  other-field : List Term
  other-field = con 1 (proj 1 (var 0) ∷ []) ∷ con 0 [] ∷ []

  _ : eta-cycle? 0 other-field ≡ false
  _ = refl

  other-solvable : ∀ φ → let σ = λ (_ : ℕ) → one-zero in
    σ 0 ≡ eval σ φ (con 0 other-field)
  other-solvable φ = refl

  -- A cycle through the other field is not found by this check.
  _ : eta-cycle? 0 (con 1 (proj 1 (var 0) ∷ []) ∷ proj 0 (var 0) ∷ []) ≡ false
  _ = refl
