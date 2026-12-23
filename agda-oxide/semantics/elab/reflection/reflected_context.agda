{-# OPTIONS --safe --without-K #-}

module reflected_context where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _<_) renaming (Nat to ℕ)

-- A domain by the levels of the variables it mentions.
Domain : Set
Domain = List ℕ

both : Bool → Bool → Bool
both true b = b
both false _ = false

-- Whether a domain mentions only slots before its own.
closed-below : ℕ → Domain → Bool
closed-below slot [] = true
closed-below slot (level ∷ levels) = both (level < slot) (closed-below slot levels)

data Shown : Set where
  shown : Domain → Shown
  withheld : Shown

show : ℕ → Domain → Shown
show slot domain with closed-below slot domain
... | true = shown domain
... | false = withheld

-- A domain that is shown can be read in the context of the slots before it.
sound : ∀ slot domain {result} →
  show slot domain ≡ shown result → closed-below slot result ≡ true
sound slot domain eq with closed-below slot domain in closed
sound slot domain refl | true = closed

_ : show 1 (0 ∷ []) ≡ shown (0 ∷ [])
_ = refl

_ : show 1 (0 ∷ 1 ∷ []) ≡ withheld
_ = refl
