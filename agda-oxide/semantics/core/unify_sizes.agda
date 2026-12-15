{-# OPTIONS --safe --without-K #-}

module unify_sizes where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Size constraints of `--sized-types`, read in ℕ extended with ∞, where
-- ↑ ∞ = ∞. A constraint relates two size terms, each a variable or ∞
-- with a number of successors added. The model shows why a positive
-- cycle forces ∞, and why ∞ < ∞ breaks the well-foundedness that
-- termination by size decrease relies on.
module SizeConstraints where
  data Empty : Set where

  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  data Size : Set where
    fin : ℕ → Size
    ∞ : Size

  -- n applications of ↑
  ups : Size → ℕ → Size
  ups (fin m) n = fin (n + m)
  ups ∞ _ = ∞

  data _≤ℕ_ : ℕ → ℕ → Set where
    z≤n : ∀ {n} → zero ≤ℕ n
    s≤s : ∀ {m n} → m ≤ℕ n → suc m ≤ℕ suc n

  data _≤_ : Size → Size → Set where
    fin≤fin : ∀ {m n} → m ≤ℕ n → fin m ≤ fin n
    ≤∞ : ∀ {a} → a ≤ ∞

  _<_ : Size → Size → Set
  a < b = ups a 1 ≤ b

  -- Agda 2.8.0 accepts ∞ : Size< ∞. The model agrees.
  ∞<∞ : ∞ < ∞
  ∞<∞ = ≤∞

  data Acc (a : Size) : Set where
    acc : (∀ b → b < a → Acc b) → Acc a

  -- No descending argument can end at ∞, so ∞ is not accessible.
  ∞-inaccessible : Acc ∞ → Empty
  ∞-inaccessible (acc below) = ∞-inaccessible (below ∞ ∞<∞)

  ≤ℕ-trans : ∀ {a b c} → a ≤ℕ b → b ≤ℕ c → a ≤ℕ c
  ≤ℕ-trans z≤n _ = z≤n
  ≤ℕ-trans (s≤s p) (s≤s q) = s≤s (≤ℕ-trans p q)

  weaken : ∀ {c m n} → c < fin m → m ≤ℕ n → c < fin n
  weaken {fin _} (fin≤fin q) p = fin≤fin (≤ℕ-trans q p)

  -- Below a finite bound, every size is finite and accessible.
  below : ∀ n b → b < fin n → Acc b
  below zero (fin _) (fin≤fin ())
  below (suc n) (fin m) (fin≤fin (s≤s p)) = acc (λ c q → below n c (weaken q p))

  finite-accessible : ∀ n → Acc (fin n)
  finite-accessible n = acc (below n)

  -- A size term ↑ⁿ x for a variable x, or ∞.
  data Term : Set where
    var : ℕ → ℕ → Term
    inf : Term

  value : (ℕ → Size) → Term → Size
  value ρ (var x n) = ups (ρ x) n
  value ρ inf = ∞

  -- lower ≤ upper
  record Constraint : Set where
    constructor _≼_
    field
      lower upper : Term

  Holds : (ℕ → Size) → Constraint → Set
  Holds ρ (a ≼ b) = value ρ a ≤ value ρ b

  data All (ρ : ℕ → Size) : List Constraint → Set where
    [] : All ρ []
    _∷_ : ∀ {c cs} → Holds ρ c → All ρ cs → All ρ (c ∷ cs)

  -- The solver may accept a constraint under hypotheses, such as the
  -- bounds of `i : Size< j` in the context, only when every assignment
  -- that satisfies the hypotheses satisfies it.
  Entails : List Constraint → Constraint → Set
  Entails hyps c = ∀ ρ → All ρ hyps → Holds ρ c

  ≤ℕ-step : ∀ {m n} → m ≤ℕ n → m ≤ℕ suc n
  ≤ℕ-step z≤n = z≤n
  ≤ℕ-step (s≤s p) = s≤s (≤ℕ-step p)

  -- From i < j, accept i ≤ j: Size< j is a subtype of Size.
  i<j⇒i≤j : Entails (var 0 1 ≼ var 1 0 ∷ []) (var 0 0 ≼ var 1 0)
  i<j⇒i≤j ρ (h ∷ []) = go (ρ 0) (ρ 1) h
    where
      go : ∀ a b → ups a 1 ≤ ups b 0 → ups a 0 ≤ ups b 0
      go _ ∞ _ = ≤∞
      go (fin _) (fin _) (fin≤fin (s≤s p)) = fin≤fin (≤ℕ-step p)
      go ∞ (fin _) ()

  -- From i < j, reject j ≤ i: i = 0, j = 1 satisfies the hypothesis.
  sample : ℕ → Size
  sample zero = fin 0
  sample (suc _) = fin 1

  j≤i-rejected : Entails (var 0 1 ≼ var 1 0 ∷ []) (var 1 0 ≼ var 0 0) → Empty
  j≤i-rejected entails with entails sample (fin≤fin (s≤s z≤n) ∷ [])
  ... | fin≤fin ()

  -- A cycle that adds a successor has no finite solution: x + 1 ≤ y and
  -- y ≤ x force both to ∞. A solver must assign ∞ there, and ∞ is the
  -- size at which descent is not well-founded.
  cycle-infinite : ∀ ρ → All ρ (var 0 1 ≼ var 1 0 ∷ var 1 0 ≼ var 0 0 ∷ []) →
    (ρ 0 ≡ ∞) × (ρ 1 ≡ ∞)
  cycle-infinite ρ (up ∷ down ∷ []) = go (ρ 0) (ρ 1) up down
    where
      no-shrink : ∀ {m n} → suc m ≤ℕ n → n ≤ℕ m → Empty
      no-shrink (s≤s p) (s≤s q) = no-shrink p q

      go : ∀ a b → ups a 1 ≤ ups b 0 → ups b 0 ≤ ups a 0 → (a ≡ ∞) × (b ≡ ∞)
      go ∞ ∞ _ _ = refl , refl
      go (fin m) (fin n) (fin≤fin p) (fin≤fin q) with no-shrink p q
      ... | ()
      go (fin _) ∞ _ ()
      go ∞ (fin _) () _

  -- Both ∞ satisfy it.
  cycle-solved : All (λ _ → ∞) (var 0 1 ≼ var 1 0 ∷ var 1 0 ≼ var 0 0 ∷ [])
  cycle-solved = ≤∞ ∷ ≤∞ ∷ []

  -- Termination by a size bound. A plain argument `j : Size< i` may be ∞
  -- when `i` is, so the bound alone allows a call chain that never ends:
  -- every step of the constant chain at ∞ descends.
  forever : ℕ → Size
  forever _ = ∞

  descends-forever : ∀ n → forever (suc n) < forever n
  descends-forever n = ∞<∞

  -- A size that a constructor pattern binds names a subterm instead. A
  -- sized natural number at ↑ i has its predecessor at i, with ↑ ∞ = ∞ as
  -- in Agda, so there are values at ∞ with predecessors at ∞.
  data SNat : Size → Set where
    zero : ∀ {i} → SNat (ups i 1)
    suc : ∀ {i} → SNat i → SNat (ups i 1)

  record Sized : Set where
    constructor sized
    field
      size : Size
      number : SNat size

  -- The immediate subterm order: the field of a `suc` pattern.
  _⊏_ : Sized → Sized → Set
  smaller ⊏ sized _ zero = Empty
  smaller ⊏ sized _ (suc {i} n) = smaller ≡ sized i n

  data Reachable (v : Sized) : Set where
    reach : (∀ w → w ⊏ v → Reachable w) → Reachable v

  -- Every value, at every size including ∞, is accessible for the subterm
  -- order, so a call that passes a constructor's field descends in a
  -- well-founded order even where the sizes do not.
  values-accessible : ∀ {s} (n : SNat s) → Reachable (sized s n)
  values-accessible zero = reach (λ _ ())
  values-accessible (suc n) = reach λ { _ refl → values-accessible n }

  -- A value at ∞ whose predecessor is also at ∞: the size does not
  -- decrease, and the value still is accessible.
  one-at-∞ : SNat ∞
  one-at-∞ = suc {∞} (zero {∞})

  one-at-∞-reachable : Reachable (sized ∞ one-at-∞)
  one-at-∞-reachable = values-accessible one-at-∞
