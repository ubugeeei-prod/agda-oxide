{-# OPTIONS --safe --without-K #-}

module reflection_builtins where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)

-- A wrapper's telescope is checked at its parent. A closed constructor
-- retains its fields even if it is nullary.
module Roles (Field : Set) where
  data Role : Set where
    wrapper : Role
    closed : List Field → Role

  fields : Role → Maybe (List Field)
  fields wrapper = nothing
  fields (closed xs) = just xs

  decode : Maybe (List Field) → Role
  decode nothing = wrapper
  decode (just xs) = closed xs

  preserves-role : ∀ role → decode (fields role) ≡ role
  preserves-role wrapper = refl
  preserves-role (closed xs) = refl

  data Empty : Set where

  nullary-is-not-wrapper : fields (closed []) ≡ fields wrapper → Empty
  nullary-is-not-wrapper ()
