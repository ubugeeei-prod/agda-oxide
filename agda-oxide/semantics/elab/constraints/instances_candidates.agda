{-# OPTIONS --safe --without-K #-}

module instances_candidates where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)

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

-- Instance fields of a non-eta record can supply a dictionary directly
-- inside its own module. The result must be the particular field of
-- the receiver, even when the dictionary has more than one inhabitant.
module RecordInstance where
  data Choice : Set where
    left right : Choice

  select : {{choice : Choice}} → Choice
  select {{choice}} = choice

  record Owner : Set where
    no-eta-equality
    field {{choice}} : Choice

    method : Choice
    method = select

  projects-receiver : (r : Owner) → Owner.method r ≡ Owner.choice r
  projects-receiver r = refl

-- An instance declared in the inner module is still an instance
-- when its two module arguments are supplied in separate openings.
module NestedInstance where
  record Identity (T : Set) : Set where
    constructor box
    field action : T → T
  open Identity {{...}} using (action)

  module Family (A : Set) where
    module At (B : Set) where
      instance
        chosen : Identity B
        chosen = box (λ b → b)

  open Family Bool using (module At)

  apply : (B : Set) → B → B
  apply B x = run x
    where
      open At B using (chosen)
      run : B → B
      run b = action b

  computes : ∀ B (x : B) → apply B x ≡ x
  computes B x = refl

-- Applying the module of a record copies the record's own module. Its
-- instance field stays one, and is found once that copy is opened at a record.
module CopiedInstanceField where
  record Identity (T : Set) : Set where
    constructor box
    field action : T → T
  open Identity {{...}} using (action)

  module Library (A : Set) where
    record Evidence (B : Set) : Set where
      no-eta-equality
      field
        default : A
        instance
          {{chosen}} : Identity B

  open Library Bool using (Evidence; module Evidence)

  apply : {B : Set} → Evidence B → B → B
  apply {B} evidence x = run x
    where
      open Evidence evidence using (chosen)
      run : B → B
      run b = action b

  projects : {B : Set} (evidence : Evidence B) (x : B) →
    apply evidence x ≡ Identity.action (Evidence.chosen evidence) x
  projects evidence x = refl
