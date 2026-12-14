{-# OPTIONS --safe --without-K #-}

-- Strings as the builtin type, converted to character lists for processing.
module prelude.string where

open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Char using (Char; primNatToChar)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_; div-helper; mod-helper)
  renaming (Nat to ℕ)
open import Agda.Builtin.String public
  using (String; primStringToList; primStringFromList; primStringAppend;
         primStringEquality)
open import Agda.Builtin.String.Properties using (primStringToListInjective)
open import prelude.char using (_≟ᶜ_)
open import prelude.decidable using (Dec; yes; no; DecEq; map′)
open import prelude.equality using (cong)

to-list : String → List Char
to-list = primStringToList

from-list : List Char → String
from-list = primStringFromList

infixr 5 _++ˢ_

_++ˢ_ : String → String → String
_++ˢ_ = primStringAppend

_==ˢ_ : String → String → Bool
_==ˢ_ = primStringEquality

-- Decidable equality through the character lists, which the builtin
-- conversion determines.
infix 4 _≟ˢ_

_≟ˢ_ : DecEq String
s ≟ˢ t = map′ (primStringToListInjective s t) (cong primStringToList)
  (list-eq (primStringToList s) (primStringToList t))
  where
  tail-injective : ∀ {c d : Char} {cs ds} → c ∷ cs ≡ d ∷ ds → cs ≡ ds
  tail-injective refl = refl
  list-eq : DecEq (List Char)
  list-eq [] [] = yes refl
  list-eq [] (d ∷ ds) = no (λ ())
  list-eq (c ∷ cs) [] = no (λ ())
  list-eq (c ∷ cs) (d ∷ ds) with c ≟ᶜ d | list-eq cs ds
  ... | yes refl | yes refl = yes refl
  ... | no ¬p | _ = no (λ { refl → ¬p refl })
  ... | yes _ | no ¬q = no (λ q → ¬q (tail-injective q))

-- Decimal digits of a natural number. The recursion is bounded by the
-- number itself, which always exceeds its digit count.
show-ℕ : ℕ → List Char
show-ℕ n = go (suc n) n []
  where
  digit : ℕ → Char
  digit d = primNatToChar (48 + d)
  go : ℕ → ℕ → List Char → List Char
  go zero m acc = acc
  go (suc fuel) m acc with div-helper 0 9 m 9
  ... | zero = digit (mod-helper 0 9 m 9) ∷ acc
  ... | suc q = go fuel (suc q) (digit (mod-helper 0 9 m 9) ∷ acc)
