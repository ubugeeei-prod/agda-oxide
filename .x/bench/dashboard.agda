{-# OPTIONS --safe --without-K #-}

module dashboard where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

-- A progress bar cannot present more completed work than its stated scope.
filled : Nat → Nat → Nat
filled zero done = zero
filled (suc total) zero = zero
filled (suc total) (suc done) = suc (filled total done)

bounded : ∀ total done → filled total done ≤ total
bounded zero done = z≤n
bounded (suc total) zero = z≤n
bounded (suc total) (suc done) = s≤s (bounded total done)

-- Each fixture consumes part of a reported total, accepted or incomplete
-- count. Overspending fails rather than saturating the count at zero.
consume : Nat → Nat → Maybe Nat
consume total zero = just total
consume zero (suc n) = nothing
consume (suc total) (suc n) = consume total n

consume-exact : ∀ total n remaining →
  consume total n ≡ just remaining → n + remaining ≡ total
consume-exact total zero .total refl = refl
consume-exact zero (suc n) remaining ()
consume-exact (suc total) (suc n) remaining p
  rewrite consume-exact total n remaining p = refl

-- Eligibility for one reconciled counter, including incomplete checks.
eligible : Bool → Maybe Nat → Bool
eligible true _ = false
eligible false nothing = false
eligible false (just zero) = true
eligible false (just (suc n)) = false

dirty-is-ineligible : ∀ balance → eligible true balance ≡ false
dirty-is-ineligible balance = refl

accounted-incomplete : ∀ n → eligible false (consume n n) ≡ true
accounted-incomplete zero = refl
accounted-incomplete (suc n) = accounted-incomplete n

-- Native tests cover paired CSV samples and SVG escaping. This model scopes
-- the count and the snapshot guard. Native refinement remains open.
