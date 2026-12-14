{-# OPTIONS --safe --without-K #-}

-- Where a value is available and where code runs.
--
-- A signal or view is `ready` when it never waits, and `mayWait` when it
-- depends on an asynchronous signal. Combining two values waits if either
-- does. A program runs on the `server` or on the `client`; a type that
-- names one environment rejects the operations of the other.
module ui.availability where

open import prelude.equality using (_≡_; refl)

data Availability : Set where
  ready mayWait : Availability

infixr 6 _⊔_

_⊔_ : Availability → Availability → Availability
ready ⊔ q = q
mayWait ⊔ _ = mayWait

⊔-ready : ∀ p → p ⊔ ready ≡ p
⊔-ready ready = refl
⊔-ready mayWait = refl

⊔-mayWait : ∀ p → p ⊔ mayWait ≡ mayWait
⊔-mayWait ready = refl
⊔-mayWait mayWait = refl

⊔-comm : ∀ p q → p ⊔ q ≡ q ⊔ p
⊔-comm ready q = sym-ready q
  where
  sym-ready : ∀ q → q ≡ q ⊔ ready
  sym-ready ready = refl
  sym-ready mayWait = refl
⊔-comm mayWait q = sym-wait q
  where
  sym-wait : ∀ q → mayWait ≡ q ⊔ mayWait
  sym-wait ready = refl
  sym-wait mayWait = refl

⊔-assoc : ∀ p q r → (p ⊔ q) ⊔ r ≡ p ⊔ (q ⊔ r)
⊔-assoc ready q r = refl
⊔-assoc mayWait q r = refl

⊔-idem : ∀ p → p ⊔ p ≡ p
⊔-idem ready = refl
⊔-idem mayWait = refl

-- Whether a value may fail: an asynchronous task can reject.
data Faults : Set where
  never mayFail : Faults

infixr 6 _∪_

_∪_ : Faults → Faults → Faults
never ∪ φ = φ
mayFail ∪ _ = mayFail

data Environment : Set where
  server client : Environment
