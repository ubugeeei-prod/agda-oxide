{-# OPTIONS --safe --without-K #-}

module intrinsic_request where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Bool using (Bool; true; false)

-- An operation is installed only at the type that the kernel gives it.
module Installation (Operation : Set) where

  install : (matches : Bool) → Operation → Maybe Operation
  install true operation = just operation
  install false _ = nothing

  installed-matches : ∀ matches operation found →
    install matches operation ≡ just found → matches ≡ true
  installed-matches true _ _ _ = refl
  installed-matches false _ _ ()
