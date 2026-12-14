{-# OPTIONS --safe --without-K #-}

-- Where a value is available and where code runs.
--
-- A signal or view is `ready` when it never waits, and `mayWait` when it
-- depends on an asynchronous signal. Combining two values waits if either
-- does. Its error row names the errors it may fail with. A program runs
-- on the `server` or on the `client`; a type that names one environment
-- rejects the operations of the other.
module ui.availability where

open import prelude.bool using (Bool; true; false; _∨_)
open import prelude.decidable using (yes; no; DecEq)
open import prelude.equality using (_≡_; refl)
open import prelude.logic using (¬_; ⊥-elim)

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

-- The name of an error: the kind of task operation that failed.
data ErrorName : Set where
  -- A task that called `failed`.
  rejected : ErrorName
  -- A fetch that did not reach its resource.
  network : ErrorName
  -- A server function that failed.
  remote : ErrorName

-- An error row: the names of the errors a value may fail with. A record of
-- one flag per name, so that the row of a union computes field by field.
record Faults : Set where
  constructor faults
  field
    rejects : Bool
    unreachable : Bool
    remotes : Bool

-- No error.
never : Faults
never = faults false false false

-- Every error.
mayFail : Faults
mayFail = faults true true true

-- One error.
only : ErrorName → Faults
only rejected = faults true false false
only network = faults false true false
only remote = faults false false true

infixr 6 _∪_

-- `never ∪ φ` is `φ` by computation and eta.
_∪_ : Faults → Faults → Faults
ε ∪ φ =
  faults (Faults.rejects ε ∨ Faults.rejects φ) (Faults.unreachable ε ∨ Faults.unreachable φ)
    (Faults.remotes ε ∨ Faults.remotes φ)

infix 4 _∈ᶠ_

-- An error row names an error. Instance search proves it for a known row.
data _∈ᶠ_ : ErrorName → Faults → Set where
  instance
    rejects-in : ∀ {n r} → rejected ∈ᶠ faults true n r
    unreachable-in : ∀ {j r} → network ∈ᶠ faults j true r
    remotes-in : ∀ {j n} → remote ∈ᶠ faults j n true

-- A row grows on both sides of a union.
∈-left : ∀ {e} ε φ → e ∈ᶠ ε → e ∈ᶠ ε ∪ φ
∈-left _ _ rejects-in = rejects-in
∈-left _ _ unreachable-in = unreachable-in
∈-left _ _ remotes-in = remotes-in

∈-right : ∀ {e} ε φ → e ∈ᶠ φ → e ∈ᶠ ε ∪ φ
∈-right (faults true _ _) _ rejects-in = rejects-in
∈-right (faults false _ _) _ rejects-in = rejects-in
∈-right (faults _ true _) _ unreachable-in = unreachable-in
∈-right (faults _ false _) _ unreachable-in = unreachable-in
∈-right (faults _ _ true) _ remotes-in = remotes-in
∈-right (faults _ _ false) _ remotes-in = remotes-in

-- Decide whether two error names are the same.
same-name : DecEq ErrorName
same-name rejected rejected = yes refl
same-name rejected network = no (λ ())
same-name rejected remote = no (λ ())
same-name network rejected = no (λ ())
same-name network network = yes refl
same-name network remote = no (λ ())
same-name remote rejected = no (λ ())
same-name remote network = no (λ ())
same-name remote remote = yes refl

infixl 7 _∖_

-- A row without one error: what remains once a task handles it.
_∖_ : Faults → ErrorName → Faults
φ ∖ rejected = faults false (Faults.unreachable φ) (Faults.remotes φ)
φ ∖ network = faults (Faults.rejects φ) false (Faults.remotes φ)
φ ∖ remote = faults (Faults.rejects φ) (Faults.unreachable φ) false

-- Removing `e` removes `e` ...
∖-removes : ∀ φ e → e ∈ᶠ φ ∖ e → ∀ {a} {X : Set a} → X
∖-removes φ rejected ()
∖-removes φ network ()
∖-removes φ remote ()

-- ... keeps every other name ...
∖-keeps : ∀ φ {e n} → ¬ (n ≡ e) → n ∈ᶠ φ → n ∈ᶠ φ ∖ e
∖-keeps _ {rejected} ne rejects-in = ⊥-elim (ne refl)
∖-keeps _ {network} ne rejects-in = rejects-in
∖-keeps _ {remote} ne rejects-in = rejects-in
∖-keeps _ {rejected} ne unreachable-in = unreachable-in
∖-keeps _ {network} ne unreachable-in = ⊥-elim (ne refl)
∖-keeps _ {remote} ne unreachable-in = unreachable-in
∖-keeps _ {rejected} ne remotes-in = remotes-in
∖-keeps _ {network} ne remotes-in = remotes-in
∖-keeps _ {remote} ne remotes-in = ⊥-elim (ne refl)

-- ... and adds none.
∖-within : ∀ φ e {n} → n ∈ᶠ φ ∖ e → n ∈ᶠ φ
∖-within (faults _ _ _) rejected unreachable-in = unreachable-in
∖-within (faults _ _ _) rejected remotes-in = remotes-in
∖-within (faults _ _ _) network rejects-in = rejects-in
∖-within (faults _ _ _) network remotes-in = remotes-in
∖-within (faults _ _ _) remote rejects-in = rejects-in
∖-within (faults _ _ _) remote unreachable-in = unreachable-in

-- `never` names no error.
∉-never : ∀ {e} → e ∈ᶠ never → ∀ {a} {X : Set a} → X
∉-never ()

data Environment : Set where
  server client : Environment
