{-# OPTIONS --safe --without-K #-}

module termination_group where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import termination_compare using (_<_; <-base; <-step; Acc; acc; <-wf)

-- Productivity: a guarded corecursive equation has exactly one solution

-- A stream is modelled by its elements, ℕ → A, so every stream in the
-- model is total. A corecursive definition `xs = F xs` is guarded when F
-- is contractive: if xs and ys agree on their first n elements, F xs and
-- F ys agree on their first n + 1. A call under a constructor, as in
-- `nats = 0 ∷ map suc nats`, is guarded in this sense; a call under a
-- destructor, as in `xs = 0 ∷ tail xs`, which Agda's guardedness check
-- refuses (decision 0494), is not.
--
-- `Fix` proves that a guarded equation over an inhabited A has a solution,
-- `solution`, built from finite unfoldings (`fixed`), and that any two
-- solutions agree everywhere (`unique`). So guarded corecursion denotes
-- exactly one total stream. `Unguarded` shows that `xs = 0 ∷ tail xs` has two
-- different solutions. `Delay` models the musical ∞ as a record without
-- eta: `♭ (♯ x)` reduces to x, and `♯ (♭ t)` does not reduce to t.
--
-- The model omits how guardedness is checked syntactically (call
-- matrices and the guardedness parameter of decision 0494), dependent and
-- indexed coinductive types, copatterns, and sizes. It is a specification
-- proof about the stream model, not a proof that `termination.ml` accepts
-- only contractive definitions.
module Productivity where
  open import Agda.Builtin.Nat using (_+_)

  record Σ (A : Set) (B : A → Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B fst

  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  +-zero : ∀ i → i + zero ≡ i
  +-zero zero = refl
  +-zero (suc i) = cong suc (+-zero i)

  +-suc : ∀ i j → i + suc j ≡ suc (i + j)
  +-suc zero j = refl
  +-suc (suc i) j = cong suc (+-suc i j)

  -- i < n leaves room for the elements after i.
  below : ∀ {i n} → i < n → Σ ℕ (λ j → n ≡ suc (i + j))
  below {i} <-base = zero , cong suc (sym (+-zero i))
  below {i} (<-step lt) with below lt
  ... | j , refl = suc j , cong suc (sym (+-suc i j))

  suc-< : ∀ {i n} → suc i < n → i < n
  suc-< <-base = <-step <-base
  suc-< (<-step lt) = <-step (suc-< lt)

  pred-< : ∀ {i n} → suc i < suc n → i < n
  pred-< <-base = <-base
  pred-< (<-step lt) = suc-< lt

  Stream : Set → Set
  Stream A = ℕ → A

  infixr 5 _∷_

  _∷_ : ∀ {A : Set} → A → Stream A → Stream A
  (x ∷ xs) zero = x
  (x ∷ xs) (suc i) = xs i

  tail : ∀ {A : Set} → Stream A → Stream A
  tail xs i = xs (suc i)

  map : ∀ {A B : Set} → (A → B) → Stream A → Stream B
  map f xs i = f (xs i)

  -- xs and ys agree on their first n elements.
  Agree : ∀ {A : Set} → ℕ → Stream A → Stream A → Set
  Agree n xs ys = ∀ {i} → i < n → xs i ≡ ys i

  Guarded : ∀ {A : Set} → (Stream A → Stream A) → Set
  Guarded {A} F = ∀ {n} {xs ys : Stream A} → Agree n xs ys → Agree (suc n) (F xs) (F ys)

  module Fix {A : Set} (d : A) (F : Stream A → Stream A) (guarded : Guarded F) where
    -- k unfoldings of the equation, starting anywhere.
    approx : ℕ → Stream A
    approx zero _ = d
    approx (suc k) = F (approx k)

    -- Element i is settled after i + 1 unfoldings.
    solution : Stream A
    solution i = approx (suc i) i

    stable : ∀ k j → Agree k (approx k) (approx (k + j))
    stable zero j ()
    stable (suc k) j = guarded (stable k j)

    solution-agree : ∀ n → Agree n solution (approx n)
    solution-agree n {i} lt with below lt
    ... | j , refl = stable (suc i) j <-base

    fixed : ∀ i → F solution i ≡ solution i
    fixed i = guarded (solution-agree i) <-base

    unique : ∀ (xs ys : Stream A) → (∀ i → F xs i ≡ xs i) → (∀ i → F ys i ≡ ys i) →
      ∀ i → xs i ≡ ys i
    unique xs ys fx fy i = all (suc i) <-base
      where
        all : ∀ n → Agree n xs ys
        all zero ()
        all (suc n) {k} lt = trans (sym (fx k)) (trans (guarded (all n) lt) (fy k))

  -- `nats = 0 ∷ map suc nats` is guarded, and its solution counts.
  module Nats where
    step : Stream ℕ → Stream ℕ
    step xs = 0 ∷ map suc xs

    guarded : Guarded step
    guarded same {zero} _ = refl
    guarded same {suc i} lt = cong suc (same (pred-< lt))

    open Fix 0 step guarded using (solution)

    _ : solution 3 ≡ 3
    _ = refl

  -- `xs = 0 ∷ tail xs` leaves every later element open.
  module Unguarded where
    step : Stream ℕ → Stream ℕ
    step xs = 0 ∷ tail xs

    zeros : Stream ℕ
    zeros _ = 0

    zero-ones : Stream ℕ
    zero-ones = 0 ∷ λ _ → 1

    zeros-fixed : ∀ i → step zeros i ≡ zeros i
    zeros-fixed zero = refl
    zeros-fixed (suc i) = refl

    zero-ones-fixed : ∀ i → step zero-ones i ≡ zero-ones i
    zero-ones-fixed zero = refl
    zero-ones-fixed (suc i) = refl

    data Empty : Set where

    differ : zeros 1 ≡ zero-ones 1 → Empty
    differ ()

    not-guarded : Guarded step → Empty
    not-guarded guarded =
      differ (Fix.unique 0 step guarded zeros zero-ones zeros-fixed zero-ones-fixed 1)

  -- The musical ∞ as a record without eta.
  module Delay where
    record ∞ (A : Set) : Set where
      no-eta-equality
      constructor delay
      field
        force : A

    ♯_ : ∀ {A : Set} → A → ∞ A
    ♯ x = delay x

    ♭ : ∀ {A : Set} → ∞ A → A
    ♭ = ∞.force

    flat-sharp : ∀ {A : Set} (x : A) → ♭ (♯ x) ≡ x
    flat-sharp x = refl
