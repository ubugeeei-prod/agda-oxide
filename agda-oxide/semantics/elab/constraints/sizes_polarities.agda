{-# OPTIONS --safe --without-K #-}

module sizes_polarities where

open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Polarities

-- How an argument of a type former relates the types it builds: a larger
-- argument gives a larger type (co), a smaller one (contra), only an equal
-- one (inv), or the argument is unused (non).
data Polarity : Set where
  co contra inv non : Polarity

-- The polarity of an occurrence under a position of polarity p.
_∘_ : Polarity → Polarity → Polarity
non    ∘ q      = non
p      ∘ non    = non
inv    ∘ q      = inv
p      ∘ inv    = inv
co     ∘ q      = q
contra ∘ co     = contra
contra ∘ contra = co

-- Two occurrences of the same variable.
_⊓_ : Polarity → Polarity → Polarity
non    ⊓ q      = q
p      ⊓ non    = p
co     ⊓ co     = co
contra ⊓ contra = contra
_      ⊓ _      = inv

flip : Polarity → Polarity
flip co     = contra
flip contra = co
flip p      = p

-- A function domain flips the polarity of what occurs in it; flipping
-- twice changes nothing, and flipping is composition with a contravariant
-- position.
flip-involutive : ∀ p → flip (flip p) ≡ p
flip-involutive co     = refl
flip-involutive contra = refl
flip-involutive inv    = refl
flip-involutive non    = refl

flip-is-contravariance : ∀ p → flip p ≡ contra ∘ p
flip-is-contravariance co     = refl
flip-is-contravariance contra = refl
flip-is-contravariance inv    = refl
flip-is-contravariance non    = refl

∘-identityˡ : ∀ p → co ∘ p ≡ p
∘-identityˡ co     = refl
∘-identityˡ contra = refl
∘-identityˡ inv    = refl
∘-identityˡ non    = refl

∘-identityʳ : ∀ p → p ∘ co ≡ p
∘-identityʳ co     = refl
∘-identityʳ contra = refl
∘-identityʳ inv    = refl
∘-identityʳ non    = refl

∘-assoc : ∀ p q r → (p ∘ q) ∘ r ≡ p ∘ (q ∘ r)
∘-assoc co     co     co     = refl
∘-assoc co     co     contra = refl
∘-assoc co     co     inv    = refl
∘-assoc co     co     non    = refl
∘-assoc co     contra co     = refl
∘-assoc co     contra contra = refl
∘-assoc co     contra inv    = refl
∘-assoc co     contra non    = refl
∘-assoc co     inv    co     = refl
∘-assoc co     inv    contra = refl
∘-assoc co     inv    inv    = refl
∘-assoc co     inv    non    = refl
∘-assoc co     non    co     = refl
∘-assoc co     non    contra = refl
∘-assoc co     non    inv    = refl
∘-assoc co     non    non    = refl
∘-assoc contra co     co     = refl
∘-assoc contra co     contra = refl
∘-assoc contra co     inv    = refl
∘-assoc contra co     non    = refl
∘-assoc contra contra co     = refl
∘-assoc contra contra contra = refl
∘-assoc contra contra inv    = refl
∘-assoc contra contra non    = refl
∘-assoc contra inv    co     = refl
∘-assoc contra inv    contra = refl
∘-assoc contra inv    inv    = refl
∘-assoc contra inv    non    = refl
∘-assoc contra non    co     = refl
∘-assoc contra non    contra = refl
∘-assoc contra non    inv    = refl
∘-assoc contra non    non    = refl
∘-assoc inv    co     co     = refl
∘-assoc inv    co     contra = refl
∘-assoc inv    co     inv    = refl
∘-assoc inv    co     non    = refl
∘-assoc inv    contra co     = refl
∘-assoc inv    contra contra = refl
∘-assoc inv    contra inv    = refl
∘-assoc inv    contra non    = refl
∘-assoc inv    inv    co     = refl
∘-assoc inv    inv    contra = refl
∘-assoc inv    inv    inv    = refl
∘-assoc inv    inv    non    = refl
∘-assoc inv    non    co     = refl
∘-assoc inv    non    contra = refl
∘-assoc inv    non    inv    = refl
∘-assoc inv    non    non    = refl
∘-assoc non    co     co     = refl
∘-assoc non    co     contra = refl
∘-assoc non    co     inv    = refl
∘-assoc non    co     non    = refl
∘-assoc non    contra co     = refl
∘-assoc non    contra contra = refl
∘-assoc non    contra inv    = refl
∘-assoc non    contra non    = refl
∘-assoc non    inv    co     = refl
∘-assoc non    inv    contra = refl
∘-assoc non    inv    inv    = refl
∘-assoc non    inv    non    = refl
∘-assoc non    non    co     = refl
∘-assoc non    non    contra = refl
∘-assoc non    non    inv    = refl
∘-assoc non    non    non    = refl

⊓-comm : ∀ p q → p ⊓ q ≡ q ⊓ p
⊓-comm co     co     = refl
⊓-comm co     contra = refl
⊓-comm co     inv    = refl
⊓-comm co     non    = refl
⊓-comm contra co     = refl
⊓-comm contra contra = refl
⊓-comm contra inv    = refl
⊓-comm contra non    = refl
⊓-comm inv    co     = refl
⊓-comm inv    contra = refl
⊓-comm inv    inv    = refl
⊓-comm inv    non    = refl
⊓-comm non    co     = refl
⊓-comm non    contra = refl
⊓-comm non    inv    = refl
⊓-comm non    non    = refl
