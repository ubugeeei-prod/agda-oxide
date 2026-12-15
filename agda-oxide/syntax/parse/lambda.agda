{-# OPTIONS --safe --without-K #-}

module lambda where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A layout clause with an absurd pattern can end before any enclosing
-- delimiter. A braced clause needs its own closer or a separator.
data End : Set where
  separator right-brace right-paren right-instance : End

data Group : Set where
  layout braced : Group

ends : Group → End → Bool
ends layout _ = true
ends braced separator = true
ends braced right-brace = true
ends braced _ = false

layout-accepts-braced-end : ∀ end →
  ends braced end ≡ true → ends layout end ≡ true
layout-accepts-braced-end end _ = refl

data BracedEnd : End → Set where
  next : BracedEnd separator
  close : BracedEnd right-brace

braced-end : ∀ end → ends braced end ≡ true → BracedEnd end
braced-end separator _ = next
braced-end right-brace _ = close
braced-end right-paren ()
braced-end right-instance ()
