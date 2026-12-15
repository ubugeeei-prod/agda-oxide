{-# OPTIONS --safe --without-K #-}

module index_unification where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

open import index_equations using (⊥; ¬_; _≤_; z≤n; s≤s)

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
