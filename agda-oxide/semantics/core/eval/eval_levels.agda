{-# OPTIONS --safe --without-K #-}

module eval_levels where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_bounds using (⌊_,_⌋; +-suc; +-∸-cancelʳ; sym)

-- A scope of l + suc k variables has l variables outside the one at level l
-- and k inside it.

-- The variable at level l has index k …
level⇒index : ∀ l k → ⌊ l + suc k , l ⌋ ≡ k
level⇒index zero k = refl
level⇒index (suc l) k = level⇒index l k

-- … and the variable at index k has level l, so quoting a value and
-- evaluating the result name the same variable.
index⇒level : ∀ l k → ⌊ l + suc k , k ⌋ ≡ l
index⇒level l k rewrite +-suc l k = +-∸-cancelʳ l k

-- The conversion is an involution on variables in scope.
⌊⌋-involutive : ∀ l k → ⌊ l + suc k , ⌊ l + suc k , l ⌋ ⌋ ≡ l
⌊⌋-involutive l k rewrite level⇒index l k = index⇒level l k

-- The innermost variable has index 0 and the highest level.
innermost : ∀ n → ⌊ suc n , n ⌋ ≡ 0
innermost zero = refl
innermost (suc n) = innermost n

-- Entering a binder shifts every existing index by one and leaves every
-- level unchanged, which is why values need no shifting.
under-binder : ∀ l k → ⌊ suc (l + suc k) , l ⌋ ≡ suc ⌊ l + suc k , l ⌋
under-binder l k rewrite level⇒index l k | +-suc l k = shifted l k
  where
  shifted : ∀ l k → suc (l + k) - l ≡ suc k
  shifted zero k = refl
  shifted (suc l) k = shifted l k

-- This is the arithmetic of variables only. Closures, case trees, and the
-- level normal form are covered by the executable cases and by core.agda.

module Levels where
  open import Agda.Primitive using (Level; lsuc; _⊔_)

  -- Adding an independent atom to a maximum keeps the meaning of its tail.
  independent : ∀ {a b c : Level} →
    Set (a ⊔ (b ⊔ c)) → Set ((a ⊔ b) ⊔ c)
  independent A = A

  -- Repeated atoms still contribute the largest offset.
  repeated : ∀ {a b : Level} →
    Set (a ⊔ (b ⊔ lsuc a)) → Set (lsuc a ⊔ b)
  repeated A = A

------------------------------------------------------------------------
-- Level maxima compare atoms both ways

-- `level_maximum` merges the atoms of a maximum by `same_atom`, a
-- syntactic comparison of quoted atoms, and `Unify.level_equal` compares
-- them by conversion. This section uses the normal-form model of
-- `unify.agda` (module `LevelOrder`) to state what that mismatch costs.
module LevelAtoms where
  import unify
  open import Agda.Builtin.Nat using (_==_)
  open unify.LevelOrder using
    (Empty; Either; left; right; z≤n; s≤s; max-right; max-least; Atom; atom; Lvl; lvl; Env
    ; sem*; sem; _&&_; elem; all-in; size; &&-left; &&-right; ||-cases; ==-sound; _∈_; here
    ; there; all-below; all-in-below; ≤-max-≡; one-not-≤-zero)
    renaming
    (equal to one-sided; _≤_ to _≤ₗ_; ≤-trans to ≤ₗ-trans; cong-suc to cong-sucₗ)

  -- One-sided inclusion is sound only for normal forms. `one-sided`
  -- (`LevelOrder.equal`) asks that every left atom appear on the right and
  -- that the counts agree, which forces the lists to hold the same atoms
  -- only when the left list has no two atoms that compare equal. The
  -- model's `maximum` keeps that invariant, because it merges atoms by the
  -- same variable comparison that `one-sided` uses. Here `level_maximum`
  -- merges by `same_atom` while `level_equal` compared by conversion, so
  -- `f x` and `f tt` with `x : ⊤` stayed apart in a maximum yet played the
  -- part of two copies of one variable below: `f x ⊔ f tt` was found equal
  -- to `f tt ⊔ c`, which gave `Set : Set`. `level_equal` now checks both
  -- inclusions, as `mutual-equal` does.
  twice-a a-or-b : Lvl
  twice-a = lvl 0 (atom 0 0 ∷ atom 0 0 ∷ [])
  a-or-b = lvl 0 (atom 0 0 ∷ atom 1 0 ∷ [])

  _ : one-sided twice-a a-or-b ≡ true
  _ = refl

  b-is-one : Env
  b-is-one zero = 0
  b-is-one (suc _) = 1

  _ : sem twice-a b-is-one ≡ 0
  _ = refl

  _ : sem a-or-b b-is-one ≡ 1
  _ = refl

  -- So `one-sided` alone does not give equal values on every list.
  one-sided-unsound :
    (∀ a b → one-sided a b ≡ true → ∀ ρ → sem b ρ ≤ₗ sem a ρ) → Empty
  one-sided-unsound f = one-not-≤-zero (f twice-a a-or-b refl b-is-one)

  -- Inclusion both ways needs no invariant: it is sound for any lists,
  -- whatever comparison found the atoms, as long as that comparison
  -- implies equal values.
  mutual-equal : Lvl → Lvl → Bool
  mutual-equal (lvl c as) (lvl d bs) = (c == d) && all-in as bs && all-in bs as

  ≤-both : ∀ {m n} → m ≤ₗ n → n ≤ₗ m → m ≡ n
  ≤-both z≤n z≤n = refl
  ≤-both (s≤s p) (s≤s q) = cong-sucₗ (≤-both p q)

  included : ∀ c d as bs ρ → c ≡ d → all-in as bs ≡ true →
    sem (lvl c as) ρ ≤ₗ sem (lvl d bs) ρ
  included c d as bs ρ constants incl =
    max-least (≤-max-≡ (sem* bs ρ) constants)
      (≤ₗ-trans (all-below ρ as bs (all-in-below as bs incl))
        (max-right d (sem* bs ρ)))

  ≡-sym : ∀ {m n : ℕ} → m ≡ n → n ≡ m
  ≡-sym refl = refl

  mutual-equal-sound : ∀ a b → mutual-equal a b ≡ true →
    ∀ ρ → sem a ρ ≡ sem b ρ
  mutual-equal-sound (lvl c as) (lvl d bs) p ρ =
    ≤-both
      (included c d as bs ρ constants (&&-left incl))
      (included d c bs as ρ (≡-sym constants) (&&-right {all-in as bs} incl))
    where
      constants = ==-sound c d (&&-left p)
      incl = &&-right {c == d} p

  -- It refuses the pair that `equal` accepted.
  _ : mutual-equal twice-a a-or-b ≡ false
  _ = refl

  -- Pigeonhole: one-sided inclusion with equal counts is sound when the
  -- left list holds no atom twice under the comparison `one-sided` uses.
  -- Every left atom is on the right and the counts agree, so a right atom
  -- missing on the left would leave the left atoms inside one fewer
  -- places. That is the invariant `level_maximum` must keep for a
  -- one-sided `level_equal` to be sound; with `same_atom` coarser than
  -- conversion it did not, and `level_equal` checks both inclusions.
  open unify.LevelCompleteness using (not-suc-≤; absurd) renaming (≤-≡ to ≤ₗ-≡)
  open unify.LevelNormalCompleteness using
    (Distinct; none; cons; drop; drop-size; drop-keeps;
     elem-complete; all-in-complete)

  data Apart : List Atom → Set where
    nil : Apart []
    _∷_ : ∀ {a as} → (a ∈ as → Empty) → Apart as → Apart (a ∷ as)

  -- Normal forms keep variables apart, which keeps atoms apart.
  distinct-apart : ∀ {as} → Distinct as → Apart as
  distinct-apart none = nil
  distinct-apart (cons f d) = f ∷ distinct-apart d

  -- `elem` and `all-in` find exactly the members.
  same-head : ∀ {x y k j bs} → x ≡ y → k ≡ j → atom x k ∈ (atom y j ∷ bs)
  same-head refl refl = here

  elem-member : ∀ a bs → elem a bs ≡ true → a ∈ bs
  elem-member a [] ()
  elem-member (atom x k) (atom y j ∷ bs) p with ||-cases {(x == y) && (k == j)} p
  ... | left q = same-head (==-sound x y (&&-left q)) (==-sound k j (&&-right {x == y} q))
  ... | right q = there (elem-member (atom x k) bs q)

  all-in-member : ∀ as bs → all-in as bs ≡ true → ∀ {a} → a ∈ as → a ∈ bs
  all-in-member (a ∷ as) bs p here = elem-member a bs (&&-left p)
  all-in-member (b ∷ as) bs p (there m) = all-in-member as bs (&&-right {elem b bs} p) m

  true-false : true ≡ false → Empty
  true-false ()

  decide : ∀ a bs → Either (a ∈ bs) (a ∈ bs → Empty)
  decide a bs = go (elem a bs) refl
    where
      go : ∀ e → elem a bs ≡ e → Either (a ∈ bs) (a ∈ bs → Empty)
      go true p = left (elem-member a bs p)
      go false p = right (λ m → true-false (unify.trans (sym (elem-complete m)) p))

  -- An apart list inside another is no longer than it.
  apart-size : ∀ {L M} → Apart L → (∀ {a} → a ∈ L → a ∈ M) → size L ≤ₗ size M
  apart-size {[]} _ _ = z≤n
  apart-size {a ∷ L} (f ∷ d) sub =
    ≤ₗ-≡ refl (sym (drop-size (sub here))) (s≤s (apart-size d inner))
    where
      inner : ∀ {b} → b ∈ L → b ∈ drop (sub here)
      inner m with drop-keeps (sub here) (sub (there m))
      ... | left refl = absurd (f m)
      ... | right n = n

  pigeonhole : ∀ {as bs} → Apart as → (∀ {a} → a ∈ as → a ∈ bs) →
    size as ≡ size bs → ∀ {b} → b ∈ bs → b ∈ as
  pigeonhole {as} d sub counts {b} m with decide b as
  ... | left n = n
  ... | right out =
    absurd (not-suc-≤ _ (≤ₗ-≡ (unify.trans counts (drop-size m)) refl (apart-size d inner)))
    where
      inner : ∀ {a} → a ∈ as → a ∈ drop m
      inner n with drop-keeps m (sub n)
      ... | left refl = absurd (out n)
      ... | right k = k

  one-sided-sound : ∀ a b → Apart (Lvl.atoms a) → one-sided a b ≡ true →
    ∀ ρ → sem a ρ ≡ sem b ρ
  one-sided-sound (lvl c as) (lvl d bs) apart p ρ =
    ≤-both
      (included c d as bs ρ constants incl)
      (included d c bs as ρ (≡-sym constants)
        (all-in-complete bs (pigeonhole apart (all-in-member as bs incl) counts)))
    where
      constants = ==-sound c d (&&-left p)
      rest = &&-right {c == d} p
      counts = ==-sound (size as) (size bs) (&&-left rest)
      incl = &&-right {size as == size bs} rest

  -- A normal left side is enough.
  normal-sound : ∀ a b → Distinct (Lvl.atoms a) → one-sided a b ≡ true →
    ∀ ρ → sem a ρ ≡ sem b ρ
  normal-sound a b d = one-sided-sound a b (distinct-apart d)

  -- The invariant is needed on the left: the right side of the bad pair is
  -- apart, and its left side is not.
  a-not-after-b : atom 0 0 ∈ (atom 1 0 ∷ []) → Empty
  a-not-after-b (there ())

  b-alone : atom 1 0 ∈ [] → Empty
  b-alone ()

  right-apart : Apart (Lvl.atoms a-or-b)
  right-apart = a-not-after-b ∷ (b-alone ∷ nil)

  left-twice : Apart (Lvl.atoms twice-a) → Empty
  left-twice (f ∷ _) = f here
