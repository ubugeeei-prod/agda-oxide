{-# OPTIONS --safe --without-K #-}

module unify_level_order where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level; _⊔_)
open import unify_arguments using (trans; cong)
open import unify_patterns using (module PatternFragment)
open import unify_inference using (module ReciprocalLevels)

------------------------------------------------------------------------
-- The level order is sound

-- `level_leq` in `unify_level_order.ml` decides a ≤ b by normalizing a ⊔ b with
-- `level_maximum` and comparing it with b by `level_equal`. `sort_leq`
-- uses it when a constructor must fit in its datatype's sort, and the
-- rule that index types fit in the data sort without K will use it too.
--
-- A level in normal form is a constant and a list of atoms, each a
-- variable plus an offset; its value under an environment ρ is the
-- maximum of the constant and of ρ x + k over its atoms. `maximum` models
-- `level_maximum`: atoms of the right are inserted into the left, a shared
-- variable keeps the larger offset, and `make` drops a constant that some
-- offset reaches. `equal` models the equal-length case of `level_equal`
-- on distinct atoms. The native comparison checks both inclusions,
-- as modeled by LevelAtoms.mutual-equal-sound in eval.agda.
-- The section proves:
--
-- * `leq-sound`: if `leq a b` holds, then a ≤ b under every environment.
--   So a check built on `level_leq` never admits a larger sort.
-- * `leq-closed`: on closed levels, `leq` holds whenever c ≤ d.
-- * Examples evaluate `leq` on the sorts of Agda's large-index errors and
--   on sorts that fit, and `a-not-below-b` shows that rejecting Set a in
--   Set b is right: some environment makes a larger.
--
-- Completeness with variables, that `leq a b` holds whenever a ≤ b under
-- every environment, needs the normal-form invariants (distinct
-- variables, a constant above every offset or zero) and is not proved.
-- The model treats atoms as variables compared by number. It omits
-- metavariables, blocked atoms, and the special case of `level_maximum`
-- that puts a single new left atom in front instead of at the end, which
-- changes only an order that `level_equal` ignores. This is a
-- specification of the algorithm on the model, not a proof about
-- `unify.ml`.
module LevelOrder where
  data Empty : Set where

  data Either (A B : Set) : Set where
    left : A → Either A B
    right : B → Either A B

  cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
  cong-suc refl = refl

  max : ℕ → ℕ → ℕ
  max zero n = n
  max (suc m) zero = suc m
  max (suc m) (suc n) = suc (max m n)

  infix 4 _≤_ _∈_

  data _≤_ : ℕ → ℕ → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  ≤-refl : ∀ n → n ≤ n
  ≤-refl zero = z≤n
  ≤-refl (suc n) = s≤s (≤-refl n)

  ≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  ≤-trans z≤n _ = z≤n
  ≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

  ≤-suc : ∀ n → n ≤ suc n
  ≤-suc zero = z≤n
  ≤-suc (suc n) = s≤s (≤-suc n)

  max-left : ∀ m n → m ≤ max m n
  max-left zero n = z≤n
  max-left (suc m) zero = ≤-refl (suc m)
  max-left (suc m) (suc n) = s≤s (max-left m n)

  max-right : ∀ m n → n ≤ max m n
  max-right zero n = ≤-refl n
  max-right (suc m) zero = z≤n
  max-right (suc m) (suc n) = s≤s (max-right m n)

  max-least : ∀ {m n k} → m ≤ k → n ≤ k → max m n ≤ k
  max-least {zero} _ q = q
  max-least {suc m} {zero} p _ = p
  max-least {suc m} {suc n} (s≤s p) (s≤s q) = s≤s (max-least p q)

  max-≤ : ∀ {m n} → m ≤ n → max m n ≡ n
  max-≤ {zero} _ = refl
  max-≤ {suc m} {suc n} (s≤s p) = cong-suc (max-≤ p)

  +-left : ∀ r {k j} → k ≤ j → r + k ≤ r + j
  +-left zero p = p
  +-left (suc r) p = s≤s (+-left r p)

  ≤-+ : ∀ r k → k ≤ r + k
  ≤-+ zero k = ≤-refl k
  ≤-+ (suc r) k = ≤-trans (≤-+ r k) (≤-suc (r + k))

  -- Levels in normal form and their values.
  record Atom : Set where
    constructor atom
    field
      var shift : ℕ

  record Lvl : Set where
    constructor lvl
    field
      constant : ℕ
      atoms : List Atom

  Env : Set
  Env = ℕ → ℕ

  value : Atom → Env → ℕ
  value (atom x k) ρ = ρ x + k

  sem* : List Atom → Env → ℕ
  sem* [] ρ = zero
  sem* (a ∷ as) ρ = max (value a ρ) (sem* as ρ)

  sem : Lvl → Env → ℕ
  sem (lvl c as) ρ = max c (sem* as ρ)

  -- The algorithm.
  infixr 6 _&&_
  infixr 5 _||_

  _&&_ : Bool → Bool → Bool
  true && b = b
  false && _ = false

  _||_ : Bool → Bool → Bool
  true || _ = true
  false || b = b

  _≤ᵇ_ : ℕ → ℕ → Bool
  zero ≤ᵇ _ = true
  suc m ≤ᵇ zero = false
  suc m ≤ᵇ suc n = m ≤ᵇ n

  step : Bool → ℕ → ℕ → List Atom → List Atom → ℕ → List Atom
  step true y j as rest k = atom y (max j k) ∷ as
  step false y j as rest k = atom y j ∷ rest

  insert : List Atom → ℕ → ℕ → List Atom
  insert [] x k = atom x k ∷ []
  insert (atom y j ∷ as) x k = step (x == y) y j as (insert as x k) k

  merge : List Atom → List Atom → List Atom
  merge as [] = as
  merge as (atom x k ∷ bs) = merge (insert as x k) bs

  covered : ℕ → List Atom → Bool
  covered c [] = false
  covered c (atom _ k ∷ as) = (c ≤ᵇ k) || covered c as

  choose : Bool → ℕ → List Atom → Lvl
  choose true c as = lvl zero as
  choose false c as = lvl c as

  make : ℕ → List Atom → Lvl
  make zero as = lvl zero as
  make (suc c) as = choose (covered (suc c) as) (suc c) as

  maximum : Lvl → Lvl → Lvl
  maximum (lvl c as) (lvl d bs) = make (max c d) (merge as bs)

  same-atom : Atom → Atom → Bool
  same-atom (atom x k) (atom y j) = (x == y) && (k == j)

  elem : Atom → List Atom → Bool
  elem a [] = false
  elem a (b ∷ bs) = same-atom a b || elem a bs

  all-in : List Atom → List Atom → Bool
  all-in [] bs = true
  all-in (a ∷ as) bs = elem a bs && all-in as bs

  size : List Atom → ℕ
  size [] = zero
  size (_ ∷ as) = suc (size as)

  equal : Lvl → Lvl → Bool
  equal (lvl c as) (lvl d bs) =
    (c == d) && (size as == size bs) && all-in as bs

  leq : Lvl → Lvl → Bool
  leq a b = equal (maximum a b) b

  -- Boolean and numeric facts.
  &&-left : ∀ {a b} → (a && b) ≡ true → a ≡ true
  &&-left {true} _ = refl
  &&-left {false} ()

  &&-right : ∀ {a b} → (a && b) ≡ true → b ≡ true
  &&-right {true} p = p
  &&-right {false} ()

  ||-cases : ∀ {a b} → (a || b) ≡ true → Either (a ≡ true) (b ≡ true)
  ||-cases {true} _ = left refl
  ||-cases {false} p = right p

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero _ = refl
  ==-sound zero (suc n) ()
  ==-sound (suc m) zero ()
  ==-sound (suc m) (suc n) p = cong-suc (==-sound m n p)

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  ≤ᵇ-sound : ∀ m n → (m ≤ᵇ n) ≡ true → m ≤ n
  ≤ᵇ-sound zero n _ = z≤n
  ≤ᵇ-sound (suc m) zero ()
  ≤ᵇ-sound (suc m) (suc n) p = s≤s (≤ᵇ-sound m n p)

  -- An atom below some atom of a list is below the list's value.
  data _∈_ {A : Set} (a : A) : List A → Set where
    here : ∀ {as} → a ∈ (a ∷ as)
    there : ∀ {b as} → a ∈ as → a ∈ (b ∷ as)

  member-≤ : ∀ {a as} ρ → a ∈ as → value a ρ ≤ sem* as ρ
  member-≤ {a} ρ (here {as}) = max-left (value a ρ) (sem* as ρ)
  member-≤ ρ (there {b} {as} m) =
    ≤-trans (member-≤ ρ m) (max-right (value b ρ) (sem* as ρ))

  record Below (a : Atom) (bs : List Atom) : Set where
    constructor below
    field
      {higher} : ℕ
      member : atom (Atom.var a) higher ∈ bs
      bound : Atom.shift a ≤ higher

  below-≤ : ∀ {a bs} ρ → Below a bs → value a ρ ≤ sem* bs ρ
  below-≤ {atom x k} ρ (below m le) = ≤-trans (+-left (ρ x) le) (member-≤ ρ m)

  below-there : ∀ {a b bs} → Below a bs → Below a (b ∷ bs)
  below-there (below m le) = below (there m) le

  self-below : ∀ {a as} → a ∈ as → Below a as
  self-below {atom x k} m = below m (≤-refl k)

  all-below : ∀ ρ as bs → (∀ a → a ∈ as → Below a bs) → sem* as ρ ≤ sem* bs ρ
  all-below ρ [] bs f = z≤n
  all-below ρ (a ∷ as) bs f =
    max-least (below-≤ ρ (f a here)) (all-below ρ as bs (λ b m → f b (there m)))

  -- Insertion and merging keep every atom below the result.
  step-keeps : ∀ {a} e y j as rest k → Below a (atom y j ∷ as) →
    (Below a as → Below a rest) → Below a (step e y j as rest k)
  step-keeps true y j as rest k (below here le) _ = below here (≤-trans le (max-left j k))
  step-keeps true y j as rest k (below (there m) le) _ = below (there m) le
  step-keeps false y j as rest k (below here le) _ = below here le
  step-keeps false y j as rest k (below (there m) le) f = below-there (f (below m le))

  insert-keeps : ∀ {a} as x k → Below a as → Below a (insert as x k)
  insert-keeps [] x k (below () _)
  insert-keeps (atom y j ∷ as) x k b =
    step-keeps (x == y) y j as (insert as x k) k b (insert-keeps as x k)

  merge-keeps : ∀ {a} as bs → Below a as → Below a (merge as bs)
  merge-keeps as [] b = b
  merge-keeps as (atom x k ∷ bs) b = merge-keeps (insert as x k) bs (insert-keeps as x k b)

  -- Choosing a constant keeps the atoms and covers the constant.
  make-atoms : ∀ c as ρ → sem* as ρ ≤ sem (make c as) ρ
  make-atoms zero as ρ = ≤-refl (sem* as ρ)
  make-atoms (suc c) as ρ = chosen (covered (suc c) as)
    where
      chosen : ∀ e → sem* as ρ ≤ sem (choose e (suc c) as) ρ
      chosen true = ≤-refl (sem* as ρ)
      chosen false = max-right (suc c) (sem* as ρ)

  covered-sound : ∀ c as ρ → covered c as ≡ true → c ≤ sem* as ρ
  covered-sound c [] ρ ()
  covered-sound c (atom x k ∷ as) ρ p with ||-cases {c ≤ᵇ k} p
  ... | left q =
    ≤-trans (≤ᵇ-sound c k q)
      (≤-trans (≤-+ (ρ x) k) (max-left (ρ x + k) (sem* as ρ)))
  ... | right q =
    ≤-trans (covered-sound c as ρ q) (max-right (ρ x + k) (sem* as ρ))

  make-constant : ∀ c as ρ → c ≤ sem (make c as) ρ
  make-constant zero as ρ = z≤n
  make-constant (suc c) as ρ = chosen (covered (suc c) as) (covered-sound (suc c) as ρ)
    where
      chosen : ∀ e → (e ≡ true → suc c ≤ sem* as ρ) →
        suc c ≤ sem (choose e (suc c) as) ρ
      chosen true f = f refl
      chosen false _ = max-left (suc c) (sem* as ρ)

  -- The left level is below the normalized maximum.
  maximum-above : ∀ a b ρ → sem a ρ ≤ sem (maximum a b) ρ
  maximum-above (lvl c as) (lvl d bs) ρ =
    max-least
      (≤-trans (max-left c d) (make-constant (max c d) (merge as bs) ρ))
      (≤-trans
        (all-below ρ as (merge as bs) (λ a m → merge-keeps as bs (self-below m)))
        (make-atoms (max c d) (merge as bs) ρ))

  -- An equal level is below the level it equals.
  exact : ∀ {x y k j bs} → x ≡ y → k ≡ j → Below (atom x k) (atom y j ∷ bs)
  exact {k = k} refl refl = below here (≤-refl k)

  elem-below : ∀ a bs → elem a bs ≡ true → Below a bs
  elem-below a [] ()
  elem-below (atom x k) (atom y j ∷ bs) p with ||-cases {(x == y) && (k == j)} p
  ... | left q =
    exact (==-sound x y (&&-left q)) (==-sound k j (&&-right {x == y} q))
  ... | right q = below-there (elem-below (atom x k) bs q)

  all-in-below : ∀ as bs → all-in as bs ≡ true → ∀ a → a ∈ as → Below a bs
  all-in-below (a ∷ as) bs p a here = elem-below a bs (&&-left p)
  all-in-below (b ∷ as) bs p a (there m) =
    all-in-below as bs (&&-right {elem b bs} p) a m

  ≤-max-≡ : ∀ {c d} s → c ≡ d → c ≤ max d s
  ≤-max-≡ {c} s refl = max-left c s

  equal-≤ : ∀ m b ρ → equal m b ≡ true → sem m ρ ≤ sem b ρ
  equal-≤ (lvl c ms) (lvl d bs) ρ p =
    max-least (≤-max-≡ (sem* bs ρ) (==-sound c d (&&-left p)))
      (≤-trans
        (all-below ρ ms bs
          (all-in-below ms bs
            (&&-right {size ms == size bs} (&&-right {c == d} p))))
        (max-right d (sem* bs ρ)))

  leq-sound : ∀ a b → leq a b ≡ true → ∀ ρ → sem a ρ ≤ sem b ρ
  leq-sound a b p ρ =
    ≤-trans (maximum-above a b ρ) (equal-≤ (maximum a b) b ρ p)

  -- On closed levels the order is decided completely.
  closed-equal : ∀ d → equal (make d []) (lvl d []) ≡ true
  closed-equal zero = refl
  closed-equal (suc d) rewrite ==-refl d = refl

  leq-closed : ∀ c d → c ≤ d → leq (lvl c []) (lvl d []) ≡ true
  leq-closed c d p rewrite max-≤ p = closed-equal d

  -- Sorts of indices and data types: Set and Set₁, Set a, Set (suc a),
  -- and Set b, with a numbered 0 and b numbered 1.
  set₀ set₁ set-a set-suc-a set-b : Lvl
  set₀ = lvl 0 []
  set₁ = lvl 1 []
  set-a = lvl 0 (atom 0 0 ∷ [])
  set-suc-a = lvl 0 (atom 0 1 ∷ [])
  set-b = lvl 0 (atom 1 0 ∷ [])

  -- `data Is : Set → Set` has an index type in Set₁; Agda reports
  -- NotLeqSort without K.
  _ : leq set₁ set₀ ≡ false
  _ = refl

  _ : leq set₀ set₀ ≡ true
  _ = refl

  -- `_≡_ {a} {A : Set a}` has an index type in Set a.
  _ : leq set-a set-a ≡ true
  _ = refl

  _ : leq set-a set-suc-a ≡ true
  _ = refl

  _ : leq set-suc-a set-a ≡ false
  _ = refl

  -- Set₁ fits Set (suc a): the constant 1 is dropped from 1 ⊔ (a + 1).
  _ : leq set₁ set-suc-a ≡ true
  _ = refl

  _ : maximum set₁ set-suc-a ≡ set-suc-a
  _ = refl

  _ : leq set-a set-b ≡ false
  _ = refl

  -- Rejecting Set a in Set b is right: a may exceed b.
  a-is-one : Env
  a-is-one zero = 1
  a-is-one (suc _) = 0

  one-not-≤-zero : suc zero ≤ zero → Empty
  one-not-≤-zero ()

  a-not-below-b : (∀ ρ → sem set-a ρ ≤ sem set-b ρ) → Empty
  a-not-below-b f = one-not-≤-zero (f a-is-one)

  -- Without K, every index type must fit in the data sort.
  fits : (without-K : Bool) → Lvl → List Lvl → Bool
  fits false d is = true
  fits true d [] = true
  fits true d (i ∷ is) = leq i d && fits true d is

  fits-sound : ∀ d is → fits true d is ≡ true →
    ∀ i → i ∈ is → ∀ ρ → sem i ρ ≤ sem d ρ
  fits-sound d (i ∷ is) p i here = leq-sound i d (&&-left p)
  fits-sound d (j ∷ is) p i (there m) =
    fits-sound d is (&&-right {leq j d} p) i m

  _ : fits true set₀ (set₁ ∷ []) ≡ false
  _ = refl

  _ : fits false set₀ (set₁ ∷ []) ≡ true
  _ = refl

  _ : fits true set-a (set-a ∷ set-a ∷ []) ≡ true
  _ = refl

------------------------------------------------------------------------
-- Reciprocal bounds on applied level metavariables

-- A bound postponed under fewer binders can meet the new bound if
-- both applications still read the same variables in the same order.
-- The two functions must then agree on every tuple of that arity.
module AppliedLevelBounds where
  open import Agda.Primitive using (lzero)
  open PatternFragment lzero using (Env; _∈_; map; map-cong; count; Distinct; unique; sym)

  Meta : Set
  Meta = List Level → Level

  -- Each assignment to the original variables can be extended to the
  -- other scope without changing a slot mentioned in the spine.
  Preserves : List ℕ → (Env → Env) → Set
  Preserves xs extend = ∀ ρ x → x ∈ xs → extend ρ x ≡ ρ x

  Bound : List ℕ → Meta → Meta → Env → Set
  Bound xs f g ρ = f (map ρ xs) ≡ (f (map ρ xs) ⊔ g (map ρ xs))

  module Meet (xs : List ℕ) (f g : Meta) (extend : Env → Env)
              (same : Preserves xs extend)
              (first : ∀ ρ → Bound xs f g ρ)
              (opposite : ∀ ρ → Bound xs g f (extend ρ)) where
    -- Matching the spines transports the opposite bound back through
    -- the additional binders. The join itself may be written backwards.
    restored : ∀ ρ → Bound xs g f ρ
    restored ρ with opposite ρ
    ... | eq rewrite map-cong (extend ρ) ρ xs (same ρ) = eq

    pointwise : ∀ ρ → f (map ρ xs) ≡ g (map ρ xs)
    pointwise ρ = ReciprocalLevels.antisymmetry (first ρ) (restored ρ)

    -- Distinctness lets us realize any tuple as the values of xs.
    -- No function extensionality or equality at other arities is needed.
    all-arguments : Distinct xs → ∀ vs → count vs ≡ count xs → f vs ≡ g vs
    all-arguments distinct =
      unique xs (λ ρ → f (map ρ xs)) f g distinct
        (λ ρ → refl) (λ ρ → sym (pointwise ρ))

  -- Conversely, identifying the two functions at the given arity
  -- satisfies either bound in any scope.
  arity : ∀ ρ xs → count (map ρ xs) ≡ count xs
  arity ρ [] = refl
  arity ρ (x ∷ xs) rewrite arity ρ xs = refl

  equal-bound : ∀ {a b : Level} → a ≡ b → a ≡ (a ⊔ b)
  equal-bound refl = refl

  satisfies : ∀ xs f g → (∀ vs → count vs ≡ count xs → f vs ≡ g vs) →
    ∀ ρ → Bound xs f g ρ
  satisfies xs f g agree ρ = equal-bound (agree (map ρ xs) (arity ρ xs))

-- Two counterexamples in the natural-number interpretation of levels.
-- Different projections can meet both bounds under every assignment
-- when the spines differ, or when a repeated slot hides their difference.
module UnmatchedLevelSpines where
  open PatternFragment zero using (Env; map; count)
  open LevelOrder using (max; max-≤; ≤-refl; Empty)

  left right : List ℕ → ℕ
  left [] = 0
  left (x ∷ _) = x
  right [] = 0
  right (_ ∷ xs) = left xs

  data Both (a b : ℕ) : Set where
    both : max a b ≡ a → max b a ≡ b → Both a b

  identical : ∀ a → Both a a
  identical a = both (max-≤ (≤-refl a)) (max-≤ (≤-refl a))

  exchanged : ∀ (ρ : Env) →
    Both (left (map ρ (0 ∷ 1 ∷ []))) (right (map ρ (1 ∷ 0 ∷ [])))
  exchanged ρ = identical (ρ 0)

  repeated : ∀ (ρ : Env) →
    Both (left (map ρ (0 ∷ 0 ∷ []))) (right (map ρ (0 ∷ 0 ∷ [])))
  repeated ρ = identical (ρ 0)

  disagree : (∀ vs → count vs ≡ 2 → left vs ≡ right vs) → Empty
  disagree equal with equal (0 ∷ 1 ∷ []) refl
  ... | ()

------------------------------------------------------------------------
-- Zero is the only addend that returns the other

-- `invert_successor_sum` in `unify.ml` solves `?x + m ≟ m`, with m a
-- variable, by assigning zero (record 0473). Committing to one solution is
-- sound only when the equation has no other; otherwise the checker would
-- fix a value that the program leaves open, as the pattern fragment
-- section explains. `zero-solves` and `only-zero` prove
-- that zero solves `x + m ≡ m` for every m and that no other x does, so
-- the assignment loses no solution whatever m later becomes.
--
-- The model is addition on ℕ with Agda's clauses. It does not model the
-- unifier, the forms it leaves open, such as `?x + suc m ≟ suc m`, or
-- metavariables; it is a specification of the rule, not a proof about
-- `unify.ml`.
module ZeroSum where
  data Empty : Set where

  suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-injective refl = refl

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero n = refl
  +-suc (suc m) n rewrite +-suc m n = refl

  -- A successor never returns its second addend.
  never-back : ∀ x m → suc (x + m) ≡ m → Empty
  never-back x zero ()
  never-back x (suc m) p rewrite +-suc x m = never-back x m (suc-injective p)

  zero-solves : ∀ m → zero + m ≡ m
  zero-solves m = refl

  only-zero : ∀ x m → x + m ≡ m → x ≡ zero
  only-zero zero m _ = refl
  only-zero (suc x) m p with never-back x m p
  ... | ()

------------------------------------------------------------------------
-- The level order is complete on simple levels

-- `LevelOrder` proves `leq` sound for every normal-form level and complete
-- for closed ones. This section proves it complete for the levels of
-- `Set n` and `Set (ℓ + k)`: a constant, or one variable plus an offset,
-- the sorts that most datatype and index declarations use. On these,
-- `leq a b` holds exactly when a ≤ b in every environment
-- (`simple-complete` with `leq-sound`). `Holds` lists the cases: two
-- constants in order, a constant at most the offset of a shifted
-- variable, and one variable with a larger offset. A shifted variable is
-- never below a constant, and two different variables are unordered;
-- `order-holds` finds the environment that shows it. Levels with several
-- variables, or a variable and a constant together, are not covered here.
-- This is a specification of the algorithm on the model, not a proof
-- about `unify.ml`.
module LevelCompleteness where
  open LevelOrder using
    (Empty; max; _≤_; z≤n; s≤s; ≤-trans; max-≤; Lvl; lvl; atom; Env; sem; _≤ᵇ_; leq; ==-sound
    ; ==-refl; leq-closed)

  data Simple : Lvl → Set where
    constant : ∀ n → Simple (lvl n [])
    shifted : ∀ x k → Simple (lvl 0 (atom x k ∷ []))

  data Holds : Lvl → Lvl → Set where
    nn : ∀ {c d} → c ≤ d → Holds (lvl c []) (lvl d [])
    nx : ∀ {c y j} → c ≤ j → Holds (lvl c []) (lvl 0 (atom y j ∷ []))
    xx : ∀ {x k j} → k ≤ j → Holds (lvl 0 (atom x k ∷ [])) (lvl 0 (atom x j ∷ []))

  ≤ᵇ-complete : ∀ {m n} → m ≤ n → (m ≤ᵇ n) ≡ true
  ≤ᵇ-complete z≤n = refl
  ≤ᵇ-complete (s≤s p) = ≤ᵇ-complete p

  -- The check accepts every pair that `Holds` relates.
  holds-leq : ∀ {a b} → Holds a b → leq a b ≡ true
  holds-leq (nn {c} {d} p) = leq-closed c d p
  holds-leq (nx {zero} {y} {j} p) rewrite ==-refl y | ==-refl j = refl
  holds-leq (nx {suc c} {y} {j} p)
    rewrite ≤ᵇ-complete p | ==-refl y | ==-refl j = refl
  holds-leq (xx {x} {k} {j} p)
    rewrite ==-refl x | max-≤ p | ==-refl x | ==-refl j = refl

  -- An environment that gives x the value v and every other variable 0.
  pick : Bool → ℕ → ℕ
  pick true v = v
  pick false v = zero

  at : ℕ → ℕ → Env
  at x v y = pick (x == y) v

  at-here : ∀ x v → at x v x ≡ v
  at-here x v rewrite ==-refl x = refl

  at-other : ∀ x y v → (x == y) ≡ false → at x v y ≡ zero
  at-other x y v p rewrite p = refl

  max-zero : ∀ c → max c zero ≡ c
  max-zero zero = refl
  max-zero (suc c) = refl

  sem-shifted : ∀ x k ρ → sem (lvl 0 (atom x k ∷ [])) ρ ≡ ρ x + k
  sem-shifted x k ρ = max-zero (ρ x + k)

  ≤-≡ : ∀ {a b c d} → a ≡ b → c ≡ d → a ≤ c → b ≤ d
  ≤-≡ refl refl p = p

  not-suc-≤ : ∀ n → suc n ≤ n → Empty
  not-suc-≤ zero ()
  not-suc-≤ (suc n) (s≤s p) = not-suc-≤ n p

  ≤-+-left : ∀ m k → m ≤ (m + k)
  ≤-+-left zero k = z≤n
  ≤-+-left (suc m) k = s≤s (≤-+-left m k)

  absurd : {A : Set} → Empty → A
  absurd ()

  -- Two variables ordered in every environment are the same variable.
  same-var : ∀ x y k j → (∀ v → (v + k) ≤ (at x v y + j)) → x ≡ y
  same-var x y k j f = by-cases (x == y) refl
    where
      by-cases : ∀ b → (x == y) ≡ b → x ≡ y
      by-cases true p = ==-sound x y p
      by-cases false p =
        absurd (not-suc-≤ j
          (≤-trans (≤-+-left (suc j) k)
            (≤-≡ refl (cong (λ n → n + j) (at-other x y (suc j) p)) (f (suc j)))))

  -- The check's answers are the order's on simple levels.
  order-holds : ∀ {a b} → Simple a → Simple b → (∀ ρ → sem a ρ ≤ sem b ρ) → Holds a b
  order-holds (constant c) (constant d) f =
    nn (≤-≡ (max-zero c) (max-zero d) (f (λ _ → zero)))
  order-holds (constant c) (shifted y j) f =
    nx (≤-≡ (max-zero c) (sem-shifted y j (λ _ → zero)) (f (λ _ → zero)))
  order-holds (shifted x k) (constant d) f =
    absurd (not-suc-≤ d (≤-trans (≤-+-left (suc d) k)
      (≤-≡ (trans (sem-shifted x k (at x (suc d))) (cong (λ v → v + k) (at-here x (suc d))))
        (max-zero d) (f (at x (suc d))))))
  order-holds (shifted x k) (shifted y j) f
    with same-var x y k j (λ v →
      ≤-≡ (trans (sem-shifted x k (at x v)) (cong (λ w → w + k) (at-here x v)))
        (sem-shifted y j (at x v)) (f (at x v)))
  ... | refl = xx (≤-≡ (max-zero k) (max-zero j) (f (λ _ → zero)))

  simple-complete : ∀ {a b} → Simple a → Simple b →
    (∀ ρ → sem a ρ ≤ sem b ρ) → leq a b ≡ true
  simple-complete sa sb f = holds-leq (order-holds sa sb f)
