{-# OPTIONS --safe --without-K #-}

module generalized_terms where

open import Agda.Builtin.Nat using (zero; suc; _+_; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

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
