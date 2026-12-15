{-# OPTIONS --safe --without-K #-}

module statements where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- An absurd final match must remain visible through parentheses and
-- aliases. No alternatives may follow it.
data Pattern : Set where
  absurd ordinary : Pattern
  paren alias : Pattern → Pattern

data Outcome : Set where
  finish reject : Outcome

last-match : Pattern → Nat → Outcome
last-match _ (suc _) = reject
last-match absurd zero = finish
last-match ordinary zero = reject
last-match (paren p) zero = last-match p zero
last-match (alias p) zero = last-match p zero

data Visible : Pattern → Set where
  direct : Visible absurd
  wrapped : ∀ {p} → Visible p → Visible (paren p)
  named : ∀ {p} → Visible p → Visible (alias p)

visible-end : ∀ p n → last-match p n ≡ finish → Visible p
visible-end p (suc n) ()
visible-end absurd zero _ = direct
visible-end ordinary zero ()
visible-end (paren p) zero ok = wrapped (visible-end p zero ok)
visible-end (alias p) zero ok = named (visible-end p zero ok)

finish-visible : ∀ {p} → Visible p → last-match p zero ≡ finish
finish-visible direct = refl
finish-visible (wrapped p) = finish-visible p
finish-visible (named p) = finish-visible p
