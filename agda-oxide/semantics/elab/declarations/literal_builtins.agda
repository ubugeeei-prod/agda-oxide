{-# OPTIONS --safe --without-K #-}

module literal_builtins where

open import Agda.Builtin.Equality using (_≡_; refl)

-- The two constructors of BOOL or INTEGER take two roles. Each role has the
-- other as its rival, and never itself.
data Role : Set where
  first second : Role

other : Role → Role
other first = second
other second = first

data Empty : Set where

other-is-different : ∀ role → other role ≡ role → Empty
other-is-different first ()
other-is-different second ()

other-involutive : ∀ role → other (other role) ≡ role
other-involutive first = refl
other-involutive second = refl
