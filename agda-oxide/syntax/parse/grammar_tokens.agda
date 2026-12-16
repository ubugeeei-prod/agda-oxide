{-# OPTIONS --safe --without-K #-}

module grammar_tokens where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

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

-- A domain takes at most one relevance annotation. A dot counts as one.
-- [@irr] and [@irrelevant] mark irrelevance, and [@relevant] spells the
-- default.
data Relevance : Set where
  irrelevance relevance : Relevance

data Reading : Set where
  conflict : Reading
  domain : Bool → Reading

-- The first argument says whether a relevance annotation was seen and the
-- second whether the domain is irrelevant so far.
read : Bool → Bool → List Relevance → Reading
read _ irrelevant [] = domain irrelevant
read true _ (_ ∷ _) = conflict
read false _ (irrelevance ∷ rest) = read true true rest
read false irrelevant (relevance ∷ rest) = read true irrelevant rest

annotations : Bool → List Relevance → Reading
annotations dotted = read dotted dotted

relevant-is-default : annotations false (relevance ∷ []) ≡ annotations false []
relevant-is-default = refl

irrelevant-is-dot : annotations false (irrelevance ∷ []) ≡ annotations true []
irrelevant-is-dot = refl

dot-conflicts : ∀ first rest → annotations true (first ∷ rest) ≡ conflict
dot-conflicts first rest = refl

second-conflicts : ∀ first second rest →
  annotations false (first ∷ second ∷ rest) ≡ conflict
second-conflicts irrelevance second rest = refl
second-conflicts relevance second rest = refl

-- Only the zero quantity erases an arrow's domain: [@ω A → B] is A → B.
data Quantity : Set where
  zero-quantity unrestricted : Quantity

erases : Quantity → Bool
erases zero-quantity = true
erases unrestricted = false

unrestricted-is-plain : erases unrestricted ≡ false
unrestricted-is-plain = refl
