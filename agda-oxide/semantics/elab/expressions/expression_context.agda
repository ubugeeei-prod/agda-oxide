{-# OPTIONS --safe --without-K #-}

module expression_context where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Decision 0760. After checking an inserted implicit lambda in an
-- irrelevant operand, expose the outer variable only if its application
-- uses the fresh binder. A slot contains a witness exactly when it is
-- in scope and its type converts to the expected dependent function.
module CheckedWitness (A : Set) (B : A → Set) where
  Witness : Set
  Witness = (k : A) → B k

  Slots : Set
  Slots = ℕ → Maybe Witness

  data Argument : Set where
    fresh different unsolved : Argument

  -- Inside the lambda, index zero is the new binder. An outer
  -- variable at index suc i becomes variable i outside the lambda.
  contract : Slots → ℕ → Argument → Maybe ℕ
  contract env zero a = nothing
  contract env (suc i) different = nothing
  contract env (suc i) unsolved = nothing
  contract env (suc i) fresh with env i
  ... | nothing = nothing
  ... | just w = just i

  data Eligible (env : Slots) : ℕ → Argument → ℕ → Set where
    checked : ∀ {i w} → env i ≡ just w → Eligible env (suc i) fresh i

  sound : ∀ env index a i → contract env index a ≡ just i → Eligible env index a i
  sound env zero a i ()
  sound env (suc j) different i ()
  sound env (suc j) unsolved i ()
  sound env (suc j) fresh i eq with env j in found
  sound env (suc j) fresh .j refl | just w = checked found

  complete : ∀ {env index a i} → Eligible env index a i → contract env index a ≡ just i
  complete (checked found) rewrite found = refl

  -- Evaluate the application to the new binder in the extended scope.
  apply-inner : Slots → ℕ → (k : A) → Maybe (B k)
  apply-inner env zero k = nothing
  apply-inner env (suc i) k with env i
  ... | nothing = nothing
  ... | just w = just (w k)

  -- The extracted slot contains one witness that agrees with the body
  -- for every value of the binder, even when its result type varies.
  record Preserved (env : Slots) (index i : ℕ) : Set where
    constructor preserved
    field
      witness : Witness
      outer : env i ≡ just witness
      inner : ∀ k → apply-inner env index k ≡ just (witness k)

  preserve : ∀ env index a i → contract env index a ≡ just i → Preserved env index i
  preserve env index a i eq with sound env index a i eq
  ... | checked {w = w} found = preserved w found body
    where
    body : ∀ k → apply-inner env (suc i) k ≡ just (w k)
    body k rewrite found = refl

-- Type agreement alone cannot justify replacing an arbitrary hidden
-- argument with the bound variable. These functions have the same type
-- and disagree at 1 because only one passes on the hidden argument.
module DifferentArgument where
  P : Set
  P = ∀ {k : ℕ} → ℕ → ℕ

  read : P
  read {k} n = k

  fixed : P
  fixed {k} n = read {0} n

  data Impossible : Set where

  changed : fixed {1} 0 ≡ read {1} 0 → Impossible
  changed ()

-- Exercise implicit insertion itself. In the erased argument of mk
-- the equality domain k ≡ x determines the hidden k. The payload
-- equalities alone then determine equality of the packed values.
module HiddenEvidence (A : Set) where
  P : A → A → Set
  P x y = ∀ {k : A} → k ≡ x → k ≡ y

  data Related : Set where
    mk : (x y : A) → .(P x y) → Related

  left-end : Related → A
  left-end (mk x _ _) = x

  right-end : Related → A
  right-end (mk _ y _) = y

  congruent : ∀ {x y z w} .{p : P x z} .{q : P y w} →
    x ≡ y → z ≡ w → mk x z p ≡ mk y w q
  congruent refl refl = refl

  determined : ∀ r s → left-end r ≡ left-end s → right-end r ≡ right-end s → r ≡ s
  determined (mk x z _) (mk y w _) = congruent
