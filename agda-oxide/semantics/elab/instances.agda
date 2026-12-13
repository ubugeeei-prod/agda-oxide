{-# OPTIONS --safe --without-K #-}

module instances where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)

record Ready (n : ℕ) : Set where
  field
    evidence : ⊤

instance
  ready : {n : ℕ} → Ready (suc n)
  ready = _

use : (n : ℕ) → .{{Ready n}} → ℕ
use n = n

erase-after-search : (n : ℕ) → use (suc n) ≡ use (suc n) {{ready}}
erase-after-search n = refl

-- A local witness and a visible global witness can both justify the call.
use-local : (n : ℕ) → .{{local : Ready (suc n)}} → ℕ
use-local n = use (suc n)

use-local-β : use-local 4 {{ready}} ≡ 5
use-local-β = refl

data Tagged (n : ℕ) : Set where
  tagged : Tagged n

read-tag : ∀ {n} → .{{Ready n}} → Tagged n → ℕ
read-tag {n} _ = n

read-local : ∀ n → .{{Ready n}} → ℕ
read-local n = read-tag (tagged {n})

read-local-β : read-local 3 ≡ 3
read-local-β = refl

supply : ∀ {n} → .{{Ready n}} → Tagged n
supply = tagged

shared-index : ∀ {n} → Tagged n → Tagged n → ℕ
shared-index {n} _ _ = n

-- The second argument fixes the index requested by the first one.
relay : ∀ n → .{{_ : Ready n}} → .{{_ : Ready (suc n)}} → ℕ
relay n = shared-index supply (tagged {n})

relay-β : relay 3 {{ready}} {{ready}} ≡ 3
relay-β = refl

record Witness (n : ℕ) : Set where
  field
    amount : ℕ

value : (n : ℕ) → {{Witness n}} → ℕ
value n {{proof}} = Witness.amount proof

instance
  next : {n : ℕ} → Witness (suc n)
  next {n} = record { amount = n }

recover-index : (n : ℕ) → value (suc n) ≡ n
recover-index n = refl

record Regional (n : ℕ) : Set where
  field amount : ℕ

read-regional : (n : ℕ) → {{Regional n}} → ℕ
read-regional n {{proof}} = Regional.amount proof

local-result : ℕ → ℕ
local-result n = read-regional n
  where instance
    candidate : Regional n
    candidate = record { amount = n }

local-result-β : local-result (suc 0) ≡ suc 0
local-result-β = refl

next-regional : (n : ℕ) → Regional (suc n)
next-regional n = record { amount = suc n }

anonymous-result : ℕ → ℕ
anonymous-result n = read-regional (suc n)
  where instance
    _ : Regional n
    _ = record { amount = n }
    _ = next-regional n

anonymous-result-β : anonymous-result 0 ≡ suc 0
anonymous-result-β = refl

module ExpectedResult where
  data Permit (n : ℕ) : Set where permit : Permit n
  data Box (n : ℕ) : Set where box : Box n
  data Holds (sum divisor : ℕ) : Set where witness : Holds sum divisor

  left : {m : ℕ} (n : ℕ) {d : ℕ} .{{_ : Permit d}} → Box d → Holds (m + n) d
  left n _ = witness

  module _ (commute : (m n : ℕ) → m + n ≡ n + m) where
    right : (m : ℕ) {n d : ℕ} .{{_ : Permit d}} → Box d → Holds (m + n) d
    right m {n} rewrite commute m n = left {n} m

module ConsecutiveBlocks where
  record First : Set where
    constructor first
    field first-number : ℕ

  record Second : Set where
    constructor second
    field second-number : ℕ

  combine : {{a : First}} → {{b : Second}} → ℕ
  combine {{a}} {{b}} = First.first-number a + Second.second-number b

  together : ℕ
  together = let instance _ = first 2 ; instance _ = second 5 in combine

  together-value : together ≡ 7
  together-value = refl

module Prerequisites where
  data Raw (m : ℕ) : Set where raw : Raw m
  data Derived (n : ℕ) : Set where derived : Derived n

  derive : ∀ n {m} → .{{_ : Raw m}} → Derived n
  derive n = derived

  read-derived : ∀ n → .{{_ : Derived n}} → ℕ
  read-derived n = n

  with-prerequisite : ∀ n m → .{{_ : Raw m}} → ℕ
  with-prerequisite n m = read-derived n
    where instance _ = derive n

  reads-derived : with-prerequisite 3 4 {{raw}} ≡ 3
  reads-derived = refl

------------------------------------------------------------------------
-- Instance search does not depend on the order of the table

-- Agda solves an instance goal with the one candidate that fits. When
-- several fit, it drops candidates that an overlap rule lets a more
-- specific candidate beat, such as an OVERLAPPING instance with a more
-- specific type, and it treats candidates that are the same instance as
-- one. Any other remainder is an ambiguity error. This section states an
-- order-independent version of that rule. Agda 2.8.0 and `instances.ml`
-- (record 0483_instance_search) apply the overlap rules and drop equal
-- candidates incrementally, and an irrelevant goal takes the first
-- survivor, so they can depend on the order of the table where this model
-- does not; record 0487 lists the known differences.
--
-- `InstanceChoice` takes three parameters: whether a candidate fits the
-- goal, whether one candidate beats another, and whether two candidates
-- are the same, which must be an equivalence. A candidate survives when it
-- fits and no fitting candidate beats it. `search` answers none, the
-- unique survivor up to sameness, or ambiguous. The section proves:
--
-- * `search-unique`: a unique answer fits, is not beaten, and is the same
--   as every other survivor.
-- * `search-none` and `search-ambiguous`: no answer means no survivor, and
--   two survivors that are not the same give an ambiguity.
-- * `order-independent`: two tables with the same candidates, in any order
--   and with any repetition, give agreeing answers.
-- * `InstanceExamples` evaluates the rule: two fitting candidates are
--   ambiguous; an overlapping candidate wins in either order; the same
--   candidate reached twice is unique.
--
-- The model omits how fitting is decided, including unification,
-- postponement on unsolved metavariables, and nested instance goals. It
-- also omits the INCOHERENT pragma and the exact specificity test that
-- decides `beats`. It is a specification of the rule, not a proof about
-- `instances.ml`.
module InstanceChoice
  {Cand : Set}
  (fits : Cand → Bool)
  (beats : Cand → Cand → Bool)
  (same : Cand → Cand → Bool)
  (same-refl : ∀ c → same c c ≡ true)
  (same-sym : ∀ c d → same c d ≡ true → same d c ≡ true)
  (same-trans : ∀ c d e → same c d ≡ true → same d e ≡ true → same c e ≡ true)
  where
  data Empty : Set where

  infixr 4 _,_
  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  absurd : {A : Set} → Empty → A
  absurd ()

  infix 4 _∈_
  infixr 6 _&&_
  infixr 5 _||_

  data _∈_ (x : Cand) : List Cand → Set where
    here : ∀ {xs} → x ∈ (x ∷ xs)
    there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

  _&&_ : Bool → Bool → Bool
  true && b = b
  false && _ = false

  _||_ : Bool → Bool → Bool
  true || _ = true
  false || b = b

  not : Bool → Bool
  not true = false
  not false = true

  -- Some fitting candidate of the table beats c by an overlap rule.
  beaten : List Cand → Cand → Bool
  beaten [] c = false
  beaten (d ∷ ds) c = (fits d && beats d c) || beaten ds c

  when : Bool → Cand → List Cand → List Cand
  when true c rest = c ∷ rest
  when false c rest = rest

  filter : (Cand → Bool) → List Cand → List Cand
  filter p [] = []
  filter p (c ∷ cs) = when (p c) c (filter p cs)

  alive : List Cand → Cand → Bool
  alive table c = fits c && not (beaten table c)

  survivors : List Cand → List Cand
  survivors table = filter (alive table) table

  data Result : Set where
    none : Result
    unique : Cand → Result
    ambiguous : Result

  all-same : Cand → List Cand → Bool
  all-same c [] = true
  all-same c (d ∷ ds) = same c d && all-same c ds

  decide : Bool → Cand → Result
  decide true c = unique c
  decide false c = ambiguous

  classify : List Cand → Result
  classify [] = none
  classify (c ∷ rest) = decide (all-same c rest) c

  search : List Cand → Result
  search table = classify (survivors table)

  -- Boolean facts.
  &&-left : ∀ {a b} → (a && b) ≡ true → a ≡ true
  &&-left {true} _ = refl
  &&-left {false} ()

  &&-right : ∀ {a b} → (a && b) ≡ true → b ≡ true
  &&-right {true} p = p
  &&-right {false} ()

  &&-intro : ∀ {a b} → a ≡ true → b ≡ true → (a && b) ≡ true
  &&-intro refl refl = refl

  not-true : ∀ {a} → not a ≡ true → a ≡ false
  not-true {false} _ = refl
  not-true {true} ()

  not-false : ∀ {a} → a ≡ false → not a ≡ true
  not-false refl = refl

  clash : ∀ {A : Set} {a : Bool} → a ≡ true → a ≡ false → A
  clash refl ()

  bool-ext : ∀ a b → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  bool-ext true true _ _ = refl
  bool-ext false false _ _ = refl
  bool-ext true false f _ = clash (f refl) refl
  bool-ext false true _ g = clash (g refl) refl

  -- Membership facts.
  record Rival (table : List Cand) (c : Cand) : Set where
    constructor rival
    field
      {by} : Cand
      member : by ∈ table
      wins : (fits by && beats by c) ≡ true

  or-cases : ∀ {A : Set} a {b} → (a || b) ≡ true → (a ≡ true → A) → (b ≡ true → A) → A
  or-cases true _ f _ = f refl
  or-cases false p _ g = g p

  beaten-sound : ∀ table c → beaten table c ≡ true → Rival table c
  beaten-sound [] c ()
  beaten-sound (d ∷ ds) c p =
    or-cases (fits d && beats d c) p (λ q → rival here q)
      (λ q → shift (beaten-sound ds c q))
    where
      shift : Rival ds c → Rival (d ∷ ds) c
      shift (rival m w) = rival (there m) w

  ||-true : ∀ a → (a || true) ≡ true
  ||-true true = refl
  ||-true false = refl

  beaten-complete : ∀ table c {d} → d ∈ table → (fits d && beats d c) ≡ true →
    beaten table c ≡ true
  beaten-complete (d ∷ ds) c here w rewrite w = refl
  beaten-complete (e ∷ ds) c (there m) w
    rewrite beaten-complete ds c m w = ||-true (fits e && beats e c)

  record Same (xs ys : List Cand) : Set where
    constructor same-members
    field
      forth : ∀ {c} → c ∈ xs → c ∈ ys
      back : ∀ {c} → c ∈ ys → c ∈ xs

  flip : ∀ {xs ys} → Same xs ys → Same ys xs
  flip (same-members f b) = same-members b f

  beaten-same : ∀ {xs ys} → Same xs ys → ∀ c → beaten xs c ≡ beaten ys c
  beaten-same {xs} {ys} s c = bool-ext (beaten xs c) (beaten ys c)
    (λ p → carry s (beaten-sound xs c p))
    (λ p → carry (flip s) (beaten-sound ys c p))
    where
      carry : ∀ {us vs} → Same us vs → Rival us c → beaten vs c ≡ true
      carry {vs = vs} s (rival m w) = beaten-complete vs c (Same.forth s m) w

  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  subst : ∀ {A : Set} (P : A → Set) {x y} → x ≡ y → P x → P y
  subst P refl p = p

  -- Filtering keeps exactly the members that satisfy the test.
  record Kept (p : Cand → Bool) (xs : List Cand) (d : Cand) : Set where
    constructor kept
    field
      member : d ∈ xs
      holds : p d ≡ true

  lift : ∀ {p c cs d} → Kept p cs d → Kept p (c ∷ cs) d
  lift (kept m h) = kept (there m) h

  when-kept : ∀ b p {c cs d} → p c ≡ b → d ∈ when b c (filter p cs) →
    (d ∈ filter p cs → Kept p cs d) → Kept p (c ∷ cs) d
  when-kept true p q here _ = kept here q
  when-kept true p q (there m) f = lift (f m)
  when-kept false p q m f = lift (f m)

  filter-sound : ∀ p xs {d} → d ∈ filter p xs → Kept p xs d
  filter-sound p [] ()
  filter-sound p (c ∷ cs) m = when-kept (p c) p refl m (filter-sound p cs)

  when-has : ∀ b p {c cs d} → p c ≡ b → d ∈ (c ∷ cs) → p d ≡ true →
    (d ∈ cs → d ∈ filter p cs) → d ∈ when b c (filter p cs)
  when-has true p q here h f = here
  when-has true p q (there m) h f = there (f m)
  when-has false p q here h f = clash h q
  when-has false p q (there m) h f = f m

  filter-complete : ∀ p xs {d} → d ∈ xs → p d ≡ true → d ∈ filter p xs
  filter-complete p (c ∷ cs) m h =
    when-has (p c) p refl m h (λ n → filter-complete p cs n h)

  -- Survivors are the fitting candidates that no fitting candidate beats.
  record Alive (table : List Cand) (c : Cand) : Set where
    constructor alive-in
    field
      member : c ∈ table
      fit : fits c ≡ true
      unbeaten : beaten table c ≡ false

  survivor-alive : ∀ table {c} → c ∈ survivors table → Alive table c
  survivor-alive table m with filter-sound (alive table) table m
  ... | kept n h = alive-in n (&&-left h) (not-true (&&-right {fits _} h))

  alive-survivor : ∀ table {c} → Alive table c → c ∈ survivors table
  alive-survivor table (alive-in m f u) =
    filter-complete (alive table) table m (&&-intro f (not-false u))

  alive-same : ∀ {xs ys} → Same xs ys → ∀ {c} → Alive xs c → Alive ys c
  alive-same s {c} (alive-in m f u) =
    alive-in (Same.forth s m) f (trans (sym (beaten-same s c)) u)

  -- The classification of the survivors.
  all-same-sound : ∀ c ds {d} → all-same c ds ≡ true → d ∈ ds → same c d ≡ true
  all-same-sound c (d ∷ ds) p here = &&-left p
  all-same-sound c (e ∷ ds) p (there m) = all-same-sound c ds (&&-right {same c e} p) m

  all-same-complete : ∀ c ds → (∀ {d} → d ∈ ds → same c d ≡ true) → all-same c ds ≡ true
  all-same-complete c [] f = refl
  all-same-complete c (d ∷ ds) f =
    &&-intro (f here) (all-same-complete c ds (λ m → f (there m)))

  record Picked (zs : List Cand) (c : Cand) : Set where
    constructor picked
    field
      member : c ∈ zs
      agrees : ∀ {d} → d ∈ zs → same c d ≡ true

  decide-unique : ∀ b c′ rest {c} → b ≡ all-same c′ rest → decide b c′ ≡ unique c →
    Picked (c′ ∷ rest) c
  decide-unique true c′ rest q refl =
    picked here (λ { here → same-refl c′ ; (there m) → all-same-sound c′ rest (sym q) m })
  decide-unique false c′ rest q ()

  classify-unique : ∀ zs {c} → classify zs ≡ unique c → Picked zs c
  classify-unique [] ()
  classify-unique (c′ ∷ rest) p = decide-unique (all-same c′ rest) c′ rest refl p

  decide-none : ∀ b {c} → decide b c ≡ none → Empty
  decide-none true ()
  decide-none false ()

  classify-none : ∀ zs {d} → classify zs ≡ none → d ∈ zs → Empty
  classify-none (c ∷ rest) p _ = decide-none (all-same c rest) p

  none-of : ∀ zs → (∀ {d} → d ∈ zs → Empty) → classify zs ≡ none
  none-of [] f = refl
  none-of (c ∷ rest) f = absurd (f here)

  record Twin (zs : List Cand) (c : Cand) : Set where
    constructor twin
    field
      {other} : Cand
      chosen : classify zs ≡ unique other
      related : same c other ≡ true

  decide-true : ∀ {b c} → b ≡ true → decide b c ≡ unique c
  decide-true refl = refl

  unique-of : ∀ zs c → c ∈ zs → (∀ {d} → d ∈ zs → same c d ≡ true) → Twin zs c
  unique-of (c′ ∷ rest) c m agree =
    twin {other = c′}
      (decide-true (all-same-complete c′ rest
        (λ n → same-trans c′ c _ (same-sym c c′ (agree here)) (agree (there n)))))
      (agree here)

  -- What search answers.
  search-unique : ∀ table {c} → search table ≡ unique c →
    Alive table c × (∀ {d} → Alive table d → same c d ≡ true)
  search-unique table p with classify-unique (survivors table) p
  ... | picked m agrees =
    survivor-alive table m , (λ a → agrees (alive-survivor table a))

  search-none : ∀ table {c} → search table ≡ none → Alive table c → Empty
  search-none table p a = classify-none (survivors table) p (alive-survivor table a)

  search-ambiguous : ∀ table {c d} → Alive table c → Alive table d → same c d ≡ false →
    search table ≡ ambiguous
  search-ambiguous table {c} {d} ac ad different = go (search table) refl
    where
      go : ∀ r → search table ≡ r → r ≡ ambiguous
      go none q = absurd (search-none table q ac)
      go (unique e) q with search-unique table q
      ... | _ , agrees =
        clash (same-trans c e d (same-sym e c (agrees ac)) (agrees ad)) different
      go ambiguous _ = refl

  -- The answer depends only on which candidates the table holds.
  transfer-none : ∀ {xs ys} → Same xs ys → search xs ≡ none → search ys ≡ none
  transfer-none {xs} {ys} s p =
    none-of (survivors ys)
      (λ m → search-none xs p (alive-same (flip s) (survivor-alive ys m)))

  transfer-unique : ∀ {xs ys c} → Same xs ys → search xs ≡ unique c → Twin (survivors ys) c
  transfer-unique {xs} {ys} {c} s p with search-unique xs p
  ... | ac , agrees =
    unique-of (survivors ys) c (alive-survivor ys (alive-same s ac))
      (λ m → agrees (alive-same (flip s) (survivor-alive ys m)))

  data Agrees : Result → Result → Set where
    both-none : Agrees none none
    both-unique : ∀ {c d} → same c d ≡ true → Agrees (unique c) (unique d)
    both-ambiguous : Agrees ambiguous ambiguous

  none-ambiguous : _≡_ {A = Result} none ambiguous → Empty
  none-ambiguous ()

  unique-ambiguous : ∀ {c} → _≡_ {A = Result} (unique c) ambiguous → Empty
  unique-ambiguous ()

  order-independent : ∀ {xs ys} → Same xs ys → Agrees (search xs) (search ys)
  order-independent {xs} {ys} s = go (search xs) refl
    where
      go : ∀ r → search xs ≡ r → Agrees r (search ys)
      go none q = subst (Agrees none) (sym (transfer-none s q)) both-none
      go (unique c) q with transfer-unique s q
      ... | twin chosen related = subst (Agrees (unique c)) (sym chosen) (both-unique related)
      go ambiguous q = other (search ys) refl
        where
          other : ∀ r → search ys ≡ r → Agrees ambiguous r
          other none q′ = absurd (none-ambiguous (trans (sym (transfer-none (flip s) q′)) q))
          other (unique d) q′ with transfer-unique (flip s) q′
          ... | twin chosen _ = absurd (unique-ambiguous (trans (sym chosen) q))
          other ambiguous _ = both-ambiguous

-- Candidates numbered 0 to 3. Candidate 3 does not fit the goal. Candidate
-- 1 overlaps candidate 0, as an OVERLAPPING instance with a more specific
-- type, so 0 is dropped when 1 fits. Candidates are the same when their
-- numbers are.
module InstanceExamples where
  open import Agda.Builtin.Nat using (zero; _==_)

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero _ = refl
  ==-sound (suc m) (suc n) p with ==-sound m n p
  ... | refl = refl

  ==-sym : ∀ m n → (m == n) ≡ true → (n == m) ≡ true
  ==-sym m n p with ==-sound m n p
  ... | refl = ==-refl m

  ==-trans : ∀ m n k → (m == n) ≡ true → (n == k) ≡ true → (m == k) ≡ true
  ==-trans m n k p q with ==-sound m n p | ==-sound n k q
  ... | refl | refl = ==-refl m

  fits : ℕ → Bool
  fits 3 = false
  fits _ = true

  beats : ℕ → ℕ → Bool
  beats 1 0 = true
  beats _ _ = false

  open InstanceChoice fits beats _==_ ==-refl ==-sym ==-trans
    using (search; ambiguous; unique; none)

  -- Two distinct fitting candidates are ambiguous.
  _ : search (0 ∷ 2 ∷ []) ≡ ambiguous
  _ = refl

  -- The overlap rule drops 0 in favour of 1, in either order.
  _ : search (0 ∷ 1 ∷ []) ≡ unique 1
  _ = refl

  _ : search (1 ∷ 0 ∷ []) ≡ unique 1
  _ = refl

  -- The rule does not settle 1 against 2.
  _ : search (0 ∷ 1 ∷ 2 ∷ []) ≡ ambiguous
  _ = refl

  -- One candidate reached twice, such as a local and a global name for the
  -- same instance, is not ambiguous. A candidate that does not fit is
  -- ignored.
  _ : search (2 ∷ 3 ∷ 2 ∷ []) ≡ unique 2
  _ = refl

  _ : search (3 ∷ []) ≡ none
  _ = refl

-- Agda's overlap resolution inserts the candidates one at a time
-- (`resolveInstanceOverlap` in Agda 2.8.0's InstanceArguments.hs, and
-- `resolve_overlap` in `instances.ml`). `overlaps n o` is
-- `doesCandidateOverlap n o`: n is strictly more specific than o, and n is
-- overlapping or o is overlappable. The state keeps surviving candidates
-- and guards, which are dropped candidates that can still knock out later
-- ones. `insert-new` follows `insertNew` case by case, including its
-- condition for keeping a dropped candidate as a guard.
--
-- `resolve-exact` proves that, when `overlaps` is irreflexive and
-- transitive, a candidate survives exactly when it is in the table and no
-- candidate of the table overlaps it, the rule of `InstanceChoice` with every
-- candidate fitting. `resolve-order` concludes that tables with the same
-- members then have survivors with the same members. `OverlapExamples` shows
-- that without transitivity the survivors depend on the order.
--
-- The model omits the incoherent and record-field shortcuts, the final
-- `sinkIncoherent` step, and how specificity is decided. It is a
-- specification proof about this transcription of Agda's procedure, not a
-- proof about Agda or `instances.ml`.
module OverlapInsertion
  {Cand : Set}
  (overlaps : Cand → Cand → Bool)
  (overlapping : Cand → Bool)
  where
  data Empty : Set where

  absurd : {A : Set} → Empty → A
  absurd ()

  infixr 4 _,_
  record Σ (A : Set) (B : A → Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B fst

  infixr 2 _×_
  _×_ : Set → Set → Set
  A × B = Σ A (λ _ → B)

  infixr 1 _⊎_
  data _⊎_ (A B : Set) : Set where
    left : A → A ⊎ B
    right : B → A ⊎ B

  infix 4 _∈_
  data _∈_ (x : Cand) : List Cand → Set where
    here : ∀ {xs} → x ∈ (x ∷ xs)
    there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

  _&&_ : Bool → Bool → Bool
  true && b = b
  false && _ = false

  _||_ : Bool → Bool → Bool
  true || _ = true
  false || b = b

  not : Bool → Bool
  not true = false
  not false = true

  any : (Cand → Bool) → List Cand → Bool
  any f [] = false
  any f (x ∷ xs) = f x || any f xs

  filter : (Cand → Bool) → List Cand → List Cand
  filter p [] = []
  filter p (c ∷ cs) = keep (p c) c (filter p cs)
    where
      keep : Bool → Cand → List Cand → List Cand
      keep true c rest = c ∷ rest
      keep false c rest = rest

  record State : Set where
    constructor state
    field
      items : List Cand
      guards : List Cand
  open State using (items; guards)

  -- `newold`: the new candidate overlaps the old one, which is dropped.
  -- Unless the new candidate is not overlapping and the old one is, the
  -- old one becomes a guard.
  retire : Bool → Cand → State → State
  retire true old s = s
  retire false old (state is gs) = state is (old ∷ gs)

  -- `oldnew`: the old candidate overlaps the new one. Unless the new
  -- candidate is overlapping and the old one is not, insertion stops. In
  -- that case the new candidate becomes a guard and knocks out the old
  -- candidates it overlaps.
  dropped : Bool → List Cand → Cand → List Cand → State
  dropped true gs new olds = state olds gs
  dropped false gs new olds = state (filter (λ x → not (overlaps new x)) olds) (new ∷ gs)

  step : Bool → Bool → List Cand → Cand → Cand → List Cand → State → State
  step true _ gs new old olds rest = retire (not (overlapping new) && overlapping old) old rest
  step false true gs new old olds rest =
    dropped (overlapping old || not (overlapping new)) gs new (old ∷ olds)
  step false false gs new old olds (state is gs′) = state (old ∷ is) gs′

  insert-new : List Cand → Cand → List Cand → State
  insert-new gs new [] = state (new ∷ []) gs
  insert-new gs new (old ∷ olds) =
    step (overlaps new old) (overlaps old new) gs new old olds (insert-new gs new olds)

  admit : Bool → Cand → State → State
  admit true new s = s
  admit false new (state is gs) = insert-new gs new is

  insert : Cand → State → State
  insert new s = admit (any (λ g → overlaps g new) (guards s)) new s

  run : List Cand → State
  run [] = state [] []
  run (c ∷ cs) = insert c (run cs)

  resolve : List Cand → List Cand
  resolve cs = items (run cs)

  -- Boolean and list facts.
  split : {A : Set} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
  split true t f = t refl
  split false t f = f refl

  clash : ∀ {A : Set} {a : Bool} → a ≡ true → a ≡ false → A
  clash refl ()

  any-true : ∀ f xs → any f xs ≡ true → Σ Cand (λ x → x ∈ xs × f x ≡ true)
  any-true f [] ()
  any-true f (x ∷ xs) p = split (f x) (λ q → x , here , q) (λ q → go q p)
    where
      go : f x ≡ false → (f x || any f xs) ≡ true → Σ Cand (λ y → y ∈ (x ∷ xs) × f y ≡ true)
      go q p′ with f x
      go () _ | true
      ... | false with any-true f xs p′
      ...   | y , m , r = y , there m , r

  any-false : ∀ f xs → any f xs ≡ false → ∀ {x} → x ∈ xs → f x ≡ false
  any-false f (x ∷ xs) p here with f x
  any-false f (x ∷ xs) () here | true
  ... | false = refl
  any-false f (y ∷ xs) p (there m) with f y
  any-false f (y ∷ xs) () (there m) | true
  ... | false = any-false f xs p m

  not-false : ∀ {a} → not a ≡ true → a ≡ false
  not-false {false} _ = refl
  not-false {true} ()

  filter-sound : ∀ p xs {x} → x ∈ filter p xs → x ∈ xs × p x ≡ true
  filter-sound p (c ∷ cs) m with p c in eq
  filter-sound p (c ∷ cs) here | true = here , eq
  filter-sound p (c ∷ cs) (there m) | true with filter-sound p cs m
  ... | n , q = there n , q
  filter-sound p (c ∷ cs) m | false with filter-sound p cs m
  ... | n , q = there n , q

  filter-complete : ∀ p xs {x} → x ∈ xs → p x ≡ true → x ∈ filter p xs
  filter-complete p (c ∷ cs) here q with p c
  filter-complete p (c ∷ cs) here () | false
  ... | true = here
  filter-complete p (c ∷ cs) (there m) q with p c
  ... | true = there (filter-complete p cs m q)
  ... | false = filter-complete p cs m q

  -- The specification: no candidate of the table overlaps x.
  Top : List Cand → Cand → Set
  Top table x = ∀ {y} → y ∈ table → overlaps y x ≡ false

  Survives : List Cand → Cand → Set
  Survives table x = x ∈ table × Top table x

  module Exact
    (irreflexive : ∀ x → overlaps x x ≡ false)
    (transitive : ∀ x y z → overlaps x y ≡ true → overlaps y z ≡ true → overlaps x z ≡ true)
    where
    -- Above y: y itself, or a candidate that overlaps it.
    Above : Cand → Cand → Set
    Above m y = (m ≡ y) ⊎ (overlaps m y ≡ true)

    above-trans : ∀ {m z y} → overlaps m z ≡ true → Above z y → overlaps m y ≡ true
    above-trans p (left refl) = p
    above-trans {m} {z} {y} p (right q) = transitive m z y p q

    -- Every candidate of a finite table lies below a top candidate.
    Dominated : List Cand → Cand → Set
    Dominated table y = Σ Cand (λ m → m ∈ table × Top table m × Above m y)

    top-cons : ∀ {z zs m} → Top zs m → overlaps z m ≡ false → Top (z ∷ zs) m
    top-cons t q here = q
    top-cons t q (there n) = t n

    -- z is overlapped by nothing in z ∷ zs, or by a top candidate of zs
    -- that z does not overlap.
    raise : ∀ z zs → (∀ {y} → y ∈ zs → Dominated zs y) → Dominated (z ∷ zs) z
    raise z zs ih = split (any (λ w → overlaps w z) zs) beaten free
      where
        free : any (λ w → overlaps w z) zs ≡ false → Dominated (z ∷ zs) z
        free q = z , here , top-cons (any-false _ zs q) (irreflexive z) , left refl

        beaten : any (λ w → overlaps w z) zs ≡ true → Dominated (z ∷ zs) z
        beaten q with any-true _ zs q
        ... | w , m , wz with ih m
        ...   | t , mt , top , above =
          t , there mt , top-cons top (split (overlaps z t) cycle (λ r → r)) ,
            right (above-trans′ above wz)
          where
            above-trans′ : Above t w → overlaps w z ≡ true → overlaps t z ≡ true
            above-trans′ (left refl) wz′ = wz′
            above-trans′ (right tw) wz′ = transitive t w z tw wz′

            cycle : overlaps z t ≡ true → overlaps z t ≡ false
            cycle zt = clash (transitive z t z zt (above-trans′ above wz)) (irreflexive z)

    dominated : ∀ table {y} → y ∈ table → Dominated table y
    dominated (z ∷ zs) here = raise z zs (dominated zs)
    dominated (z ∷ zs) {y} (there m) with dominated zs m
    ... | t , mt , top , above =
      split (overlaps z t) beaten (λ q → t , there mt , top-cons top q , above)
      where
        beaten : overlaps z t ≡ true → Dominated (z ∷ zs) y
        beaten zt with raise z zs (dominated zs)
        ... | t′ , mt′ , top′ , above′ = t′ , mt′ , top′ , right (chain above′)
          where
            zy : overlaps z y ≡ true
            zy = above-trans zt above

            chain : Above t′ z → overlaps t′ y ≡ true
            chain (left refl) = zy
            chain (right t′z) = transitive t′ z y t′z zy

    -- A top candidate does not overlap new when nothing in the table does.
    nothing-above : ∀ table new → (∀ {m} → m ∈ table → Top table m → overlaps m new ≡ false) →
      Top table new
    nothing-above table new tops {y} m = split (overlaps y new) bad (λ q → q)
      where
        bad : overlaps y new ≡ true → overlaps y new ≡ false
        bad yn with dominated table m
        ... | t , mt , top , above = clash (above-trans′ above) (tops mt top)
          where
            above-trans′ : Above t y → overlaps t new ≡ true
            above-trans′ (left refl) = yn
            above-trans′ (right ty) = transitive t y new ty yn

    -- `insert-new` against old candidates that are all top candidates of S.
    module Walk (S : List Cand) where
      AllTop : List Cand → Set
      AllTop os = ∀ {o} → o ∈ os → o ∈ S × Top S o

      NoneAbove : List Cand → Cand → Set
      NoneAbove os new = ∀ {o} → o ∈ os → overlaps o new ≡ false

      -- An old candidate that overlaps new overlaps everything new does,
      -- so new overlaps no top candidate.
      shadowed : ∀ {os old new} → AllTop os → old ∈ os → overlaps old new ≡ true →
        ∀ {x} → x ∈ os → overlaps new x ≡ false
      shadowed {old = old} {new} tops mo on {x} mx =
        split (overlaps new x) (λ nx → clash (transitive old new x on nx)
          (Σ.snd (tops mx) (Σ.fst (tops mo)))) (λ q → q)

      Result : List Cand → Cand → Cand → Set
      Result os new x = (x ∈ os × overlaps new x ≡ false) ⊎ ((x ≡ new) × NoneAbove os new)

      walk-sound : ∀ gs new os → AllTop os → ∀ {x} → x ∈ items (insert-new gs new os) → Result os new x
      walk-sound gs new [] _ here = right (refl , λ ())
      walk-sound gs new (old ∷ olds) tops m
        with overlaps new old in no | overlaps old new in on
      ... | true | _ = retire-sound (not (overlapping new) && overlapping old)
              (walk-sound gs new olds (λ n → tops (there n))) m
        where
          retire-sound : ∀ b {x} → (∀ {x} → x ∈ items (insert-new gs new olds) → Result olds new x) →
            x ∈ items (retire b old (insert-new gs new olds)) → Result (old ∷ olds) new x
          retire-sound b {x} ih m′ = lift (retire-items b m′)
            where
              retire-items : ∀ b → x ∈ items (retire b old (insert-new gs new olds)) →
                x ∈ items (insert-new gs new olds)
              retire-items true m″ = m″
              retire-items false m″ with insert-new gs new olds
              ... | state _ _ = m″

              lift : x ∈ items (insert-new gs new olds) → Result (old ∷ olds) new x
              lift m″ with ih m″
              ... | left (mx , q) = left (there mx , q)
              ... | right (refl , none) = right (refl , λ { here → old-new ; (there n) → none n })
                where
                  old-new : overlaps old new ≡ false
                  old-new = split (overlaps old new)
                    (λ r → clash (transitive new old new no r) (irreflexive new)) (λ r → r)
      ... | false | true = dropped-sound (overlapping old || not (overlapping new)) m
        where
          dropped-sound : ∀ b {x} → x ∈ items (dropped b gs new (old ∷ olds)) → Result (old ∷ olds) new x
          dropped-sound true mx = left (mx , shadowed tops here on mx)
          dropped-sound false mx with filter-sound (λ y → not (overlaps new y)) (old ∷ olds) mx
          ... | mx′ , q = left (mx′ , not-false q)
      ... | false | false = neither (insert-new gs new olds)
              (walk-sound gs new olds (λ n → tops (there n))) m
        where
          neither : ∀ s {x} → (∀ {x} → x ∈ items s → Result olds new x) →
            x ∈ items (step false false gs new old olds s) → Result (old ∷ olds) new x
          neither (state is gs′) ih here = left (here , no)
          neither (state is gs′) ih (there mx) with ih mx
          ... | left (my , q) = left (there my , q)
          ... | right (refl , none) = right (refl , λ { here → on ; (there n) → none n })

      walk-keeps : ∀ gs new os → AllTop os → ∀ {x} → x ∈ os → overlaps new x ≡ false →
        x ∈ items (insert-new gs new os)
      walk-keeps gs new (old ∷ olds) tops mx q
        with overlaps new old in no | overlaps old new in on
      walk-keeps gs new (old ∷ olds) tops here q | true | _ = clash no q
      walk-keeps gs new (old ∷ olds) tops (there mx) q | true | _ =
        retire-keeps (not (overlapping new) && overlapping old) (insert-new gs new olds)
          (walk-keeps gs new olds (λ n → tops (there n)) mx q)
        where
          retire-keeps : ∀ b s {x} → x ∈ items s → x ∈ items (retire b old s)
          retire-keeps true s m = m
          retire-keeps false (state _ _) m = m
      ... | false | true = dropped-keeps (overlapping old || not (overlapping new))
        where
          dropped-keeps : ∀ b → _ ∈ items (dropped b gs new (old ∷ olds))
          dropped-keeps true = mx
          dropped-keeps false = filter-complete (λ y → not (overlaps new y)) (old ∷ olds) mx (not-true q)
            where
              not-true : ∀ {a} → a ≡ false → not a ≡ true
              not-true refl = refl
      ... | false | false = neither (insert-new gs new olds) mx
          (λ m → walk-keeps gs new olds (λ n → tops (there n)) m q)
        where
          neither : ∀ s {x} → x ∈ (old ∷ olds) → (x ∈ olds → x ∈ items s) →
            x ∈ items (step false false gs new old olds s)
          neither (state _ _) here _ = here
          neither (state _ _) (there m) k = there (k m)

      walk-adds : ∀ gs new os → NoneAbove os new → new ∈ items (insert-new gs new os)
      walk-adds gs new [] _ = here
      walk-adds gs new (old ∷ olds) none
        with overlaps new old | overlaps old new in on
      ... | _ | true = clash on (none here)
      ... | true | false =
        retire-keeps (not (overlapping new) && overlapping old) (insert-new gs new olds)
          (walk-adds gs new olds (λ n → none (there n)))
        where
          retire-keeps : ∀ b s {x} → x ∈ items s → x ∈ items (retire b old s)
          retire-keeps true s m = m
          retire-keeps false (state _ _) m = m
      ... | false | false = neither (insert-new gs new olds) (walk-adds gs new olds (λ n → none (there n)))
        where
          neither : ∀ s → new ∈ items s → new ∈ items (step false false gs new old olds s)
          neither (state _ _) m = there m

      walk-guards : ∀ gs new os {g} → g ∈ guards (insert-new gs new os) →
        (g ∈ gs ⊎ g ∈ os) ⊎ (g ≡ new)
      walk-guards gs new [] m = left (left m)
      walk-guards gs new (old ∷ olds) m with overlaps new old | overlaps old new
      ... | true | _ = retire-guards (not (overlapping new) && overlapping old) (insert-new gs new olds)
          (walk-guards gs new olds) m
        where
          widen : ∀ {g} → (g ∈ gs ⊎ g ∈ olds) ⊎ (g ≡ new) → (g ∈ gs ⊎ g ∈ (old ∷ olds)) ⊎ (g ≡ new)
          widen (left (left n)) = left (left n)
          widen (left (right n)) = left (right (there n))
          widen (right e) = right e

          retire-guards : ∀ b s → (∀ {g} → g ∈ guards s → (g ∈ gs ⊎ g ∈ olds) ⊎ (g ≡ new)) →
            ∀ {g} → g ∈ guards (retire b old s) → (g ∈ gs ⊎ g ∈ (old ∷ olds)) ⊎ (g ≡ new)
          retire-guards true s ih m′ = widen (ih m′)
          retire-guards false (state _ _) ih here = left (right here)
          retire-guards false (state _ _) ih (there m′) = widen (ih m′)

      ... | false | true = dropped-guards (overlapping old || not (overlapping new)) m
        where
          dropped-guards : ∀ b {g} → g ∈ guards (dropped b gs new (old ∷ olds)) →
            (g ∈ gs ⊎ g ∈ (old ∷ olds)) ⊎ (g ≡ new)
          dropped-guards true m′ = left (left m′)
          dropped-guards false here = right refl
          dropped-guards false (there m′) = left (left m′)
      ... | false | false = neither (insert-new gs new olds) (walk-guards gs new olds) m
        where
          neither : ∀ s → (∀ {g} → g ∈ guards s → (g ∈ gs ⊎ g ∈ olds) ⊎ (g ≡ new)) →
            ∀ {g} → g ∈ guards (step false false gs new old olds s) →
            (g ∈ gs ⊎ g ∈ (old ∷ olds)) ⊎ (g ≡ new)
          neither (state _ _) ih m′ with ih m′
          ... | left (left n) = left (left n)
          ... | left (right n) = left (right (there n))
          ... | right e = right e

    -- The invariant of `run`: the surviving candidates are exactly the top
    -- candidates, and every guard comes from the table.
    record Invariant (S : List Cand) (s : State) : Set where
      field
        sound : ∀ {x} → x ∈ items s → Survives S x
        complete : ∀ {x} → Survives S x → x ∈ items s
        guarded : ∀ {g} → g ∈ guards s → g ∈ S
    open Invariant using (sound; complete; guarded)

    top-tail : ∀ {new S x} → Top (new ∷ S) x → Top S x
    top-tail t m = t (there m)

    top-extend : ∀ {new S x} → Top S x → overlaps new x ≡ false → Top (new ∷ S) x
    top-extend t q here = q
    top-extend t q (there m) = t m

    insert-invariant : ∀ new S s → Invariant S s → Invariant (new ∷ S) (insert new s)
    insert-invariant new S (state is gs) inv =
      split (any (λ g → overlaps g new) gs) blocked open′
      where
        open Walk S using (AllTop; walk-sound; walk-adds; walk-keeps; walk-guards)

        tops : AllTop is
        tops m = sound inv m

        blocked : any (λ g → overlaps g new) gs ≡ true → Invariant (new ∷ S) (insert new (state is gs))
        blocked q with any-true _ gs q
        ... | g , mg , gn = admitted
          where
            -- new overlaps no top candidate, since the guard g would too.
            spare : ∀ {x} → Top S x → overlaps new x ≡ false
            spare {x} t = split (overlaps new x)
              (λ nx → clash (transitive g new x gn nx) (t (guarded inv mg))) (λ r → r)

            inv′ : Invariant (new ∷ S) (state is gs)
            sound inv′ m with sound inv m
            ... | mx , t = there mx , top-extend t (spare t)
            complete inv′ (here , t) = clash gn (t (there (guarded inv mg)))
            complete inv′ (there mx , t) = complete inv (mx , top-tail t)
            guarded inv′ m = there (guarded inv m)

            admitted : Invariant (new ∷ S) (insert new (state is gs))
            admitted rewrite q = inv′

        open′ : any (λ g → overlaps g new) gs ≡ false → Invariant (new ∷ S) (insert new (state is gs))
        open′ q rewrite q = inv′
          where
            inv′ : Invariant (new ∷ S) (insert-new gs new is)
            sound inv′ m with walk-sound gs new is tops m
            ... | left (mx , nx) with sound inv mx
            ...   | mx′ , t = there mx′ , top-extend t nx
            sound inv′ m | right (refl , none) =
              here , top-extend
                (nothing-above S _ (λ mm t → none (complete inv (mm , t))))
                (irreflexive _)
            complete inv′ (here , t) =
              walk-adds gs new is (λ mo → t (there (Σ.fst (sound inv mo))))
            complete inv′ (there mx , t) =
              walk-keeps gs new is tops (complete inv (mx , top-tail t)) (t here)
            guarded inv′ m with walk-guards gs new is m
            ... | left (left n) = there (guarded inv n)
            ... | left (right n) = there (Σ.fst (sound inv n))
            ... | right refl = here

    run-invariant : ∀ cs → Invariant cs (run cs)
    run-invariant [] = record { sound = λ () ; complete = λ { (() , _) } ; guarded = λ () }
    run-invariant (c ∷ cs) = insert-invariant c cs (run cs) (run-invariant cs)

    -- A candidate survives Agda's procedure exactly when no candidate of
    -- the table overlaps it.
    resolve-sound : ∀ cs {x} → x ∈ resolve cs → Survives cs x
    resolve-sound cs = sound (run-invariant cs)

    resolve-complete : ∀ cs {x} → Survives cs x → x ∈ resolve cs
    resolve-complete cs = complete (run-invariant cs)

    -- Tables with the same members have survivors with the same members.
    resolve-order : ∀ cs ds → (∀ {x} → x ∈ cs → x ∈ ds) → (∀ {x} → x ∈ ds → x ∈ cs) →
      ∀ {x} → x ∈ resolve cs → x ∈ resolve ds
    resolve-order cs ds to from m with resolve-sound cs m
    ... | mx , t = resolve-complete ds (to mx , λ my → t (from my))

-- Without transitivity, Agda's procedure depends on the order. Candidate
-- 0 is the most specific and has no pragma, 1 is OVERLAPS, and 2 is the
-- most general and has no pragma. 0 overlaps 1 because 1 is overlappable,
-- and 1 overlaps 2 because 1 is overlapping, but 0 does not overlap 2. With
-- 2 first, 0 drops 1 without keeping it as a guard, so 2 survives and the
-- goal is ambiguous. In every other order 2 is dropped by 1 first.
module OverlapExamples where

  overlaps : ℕ → ℕ → Bool
  overlaps 0 1 = true
  overlaps 1 2 = true
  overlaps _ _ = false

  overlapping : ℕ → Bool
  overlapping 1 = true
  overlapping _ = false

  open OverlapInsertion overlaps overlapping using (resolve)

  _ : resolve (2 ∷ 0 ∷ 1 ∷ []) ≡ 0 ∷ 2 ∷ []
  _ = refl

  _ : resolve (0 ∷ 1 ∷ 2 ∷ []) ≡ 0 ∷ []
  _ = refl

  _ : resolve (2 ∷ 1 ∷ 0 ∷ []) ≡ 0 ∷ []
  _ = refl

-- The instance supplies the index before the next argument is checked.
module IndexedApplication where
  open import Agda.Builtin.Nat using (zero)
  open import Agda.Builtin.FromNat using (Number; fromNat)

  instance
    numbers : Number ℕ
    numbers = record { Constraint = λ _ → ⊤ ; fromNat = λ n → n }

  Family : ℕ → Set
  Family zero = ℕ
  Family (suc n) = ℕ → ℕ

  apply : (n : ℕ) → Family n
  apply zero = zero
  apply (suc n) = suc

  computes : apply 1 zero ≡ suc zero
  computes = refl

  consume-indexed : (n : ℕ) → Family n → ℕ
  consume-indexed zero x = x
  consume-indexed (suc n) f = f zero

  lambda-computes : consume-indexed 1 (λ x → x) ≡ zero
  lambda-computes = refl

  open import Agda.Builtin.Nat using (mod-helper)

  remainder : ℕ → ℕ → ℕ
  remainder x zero = 0
  remainder x (suc n) = mod-helper zero n x n

  inferred-divisor : (x n : ℕ) → remainder x _ ≡ mod-helper zero n x n
  inferred-divisor x n = refl
