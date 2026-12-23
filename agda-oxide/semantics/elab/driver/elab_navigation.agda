{-# OPTIONS --safe --without-K #-}

module elab_navigation where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The texts of an index share one allowance. [spend] takes the size of a text
-- from what remains, and leaves the allowance alone when the text is refused.
data Outcome : Set where
  kept refused : Nat → Outcome

spend : Nat → Nat → Outcome
spend remaining zero = kept remaining
spend zero (suc size) = refused zero
spend (suc remaining) (suc size) with spend remaining size
... | kept left = kept left
... | refused all = refused (suc all)

held : Nat → List Nat → Nat
held remaining [] = zero
held remaining (size ∷ sizes) with spend remaining size
... | kept left = size + held left sizes
... | refused all = held all sizes

left-over : Nat → List Nat → Nat
left-over remaining [] = remaining
left-over remaining (size ∷ sizes) with spend remaining size
... | kept left = left-over left sizes
... | refused all = left-over all sizes

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c rewrite +-assoc a b c = refl

restores : Nat → Nat → Outcome → Set
restores remaining size (kept left) = size + left ≡ remaining
restores remaining size (refused all) = all ≡ remaining

spend-exact : ∀ remaining size →
  restores remaining size (spend remaining size)
spend-exact remaining zero = refl
spend-exact zero (suc size) = refl
spend-exact (suc remaining) (suc size)
  with spend remaining size | spend-exact remaining size
... | kept left | exact rewrite exact = refl
... | refused all | exact rewrite exact = refl

-- Whatever the texts are, what the index holds and what remains make up the
-- allowance, so the index never holds more.
within-allowance : ∀ remaining sizes →
  held remaining sizes + left-over remaining sizes ≡ remaining
within-allowance remaining [] = refl
within-allowance remaining (size ∷ sizes)
  with spend remaining size | spend-exact remaining size
... | kept left | exact
  rewrite +-assoc size (held left sizes) (left-over left sizes)
        | within-allowance left sizes = exact
... | refused all | exact rewrite within-allowance all sizes = exact
