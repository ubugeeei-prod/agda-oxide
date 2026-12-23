{-# OPTIONS --safe --without-K #-}

module residual where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import admission using (beats)

-- Each window contains exactly n reached dispatches. An enclosing
-- specialization can bypass any number of would-be dispatches without
-- consuming a slot. A miss includes an unpaid guard or a resumed read.
data Window : Nat → Set where
  empty : Window zero
  bypass : ∀ {n} → Window n → Window n
  miss hit : ∀ {n} → Window n → Window (suc n)

hits : ∀ {n} → Window n → Nat
hits empty = zero
hits (bypass w) = hits w
hits (miss w) = hits w
hits (hit w) = suc (hits w)

erase : ∀ {n} → Window n → Window n
erase empty = empty
erase (bypass w) = erase w
erase (miss w) = miss (erase w)
erase (hit w) = hit (erase w)

residual-only : ∀ {n} (w : Window n) → hits (erase w) ≡ hits w
residual-only empty = refl
residual-only (bypass w) = residual-only w
residual-only (miss w) = residual-only w
residual-only (hit w) rewrite residual-only w = refl

-- Use the last losing hit count as the cutoff. Pricing supplies it
-- once per rule. Both complete windows must clear it.
both : Bool → Bool → Bool
both true b = b
both false _ = false

keep : ∀ {n} → Nat → Window (suc n) → Window (suc n) → Bool
keep cutoff a b = both (beats (hits a) cutoff) (beats (hits b) cutoff)

independent : ∀ {n} cutoff (a b : Window (suc n)) →
              keep cutoff (erase a) (erase b) ≡ keep cutoff a b
independent cutoff a b rewrite residual-only a | residual-only b = refl

-- Even a perfect first window cannot pay for vanished demand.
second-loses : ∀ {n} cutoff (a b : Window (suc n)) →
               beats (hits b) cutoff ≡ false → keep cutoff a b ≡ false
second-loses cutoff a b loss with beats (hits a) cutoff
... | false = refl
... | true = loss

-- Before local trials, charge each nonempty observation separately.
-- Another restart cannot turn a rejected aggregate into an offer.
charge-more : ∀ gain cost extra →
              beats gain cost ≡ false → beats gain (cost + extra) ≡ false
charge-more zero cost extra loss = refl
charge-more (suc gain) zero extra ()
charge-more (suc gain) (suc cost) extra loss =
  charge-more gain cost extra loss
