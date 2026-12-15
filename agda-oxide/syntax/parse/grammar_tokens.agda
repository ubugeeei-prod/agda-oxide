{-# OPTIONS --safe --without-K #-}

module grammar_tokens where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

-- After an opening brace, only an adjacent second brace can start
-- an ASCII instance argument. The Unicode opener is a single token.
data Opener : Set where
  brace instance-brace : Opener

data Visibility : Set where
  implicit instance-argument : Visibility

opening : Opener → Bool → Bool → Visibility
opening instance-brace _ _ = instance-argument
opening brace true true = instance-argument
opening brace _ _ = implicit

gap-keeps-implicit : ∀ next → opening brace false next ≡ implicit
gap-keeps-implicit next = refl

same-instance : ∀ adjacent next →
  opening instance-brace adjacent next ≡ opening brace true true
same-instance adjacent next = refl

needs-adjacency : ∀ adjacent next →
  opening brace adjacent next ≡ instance-argument → adjacent ≡ true
needs-adjacency false next ()
needs-adjacency true next _ = refl
