{-# OPTIONS --safe --without-K #-}

module warnings_names where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just)
open import Agda.Builtin.String using (String)

-- If reading each spelling recovers its name, two different warnings
-- cannot have the same spelling. The executable test checks the premise
-- for every name in the pinned catalogue.
module Names (Name : Set) (spell : Name → String) (read : String → Maybe Name)
             (roundtrip : ∀ w → read (spell w) ≡ just w) where

  unique : ∀ {v : Maybe Name} {x y} → v ≡ just x → v ≡ just y → x ≡ y
  unique refl refl = refl

  recover : ∀ x s → spell x ≡ s → read s ≡ just x
  recover x .(spell x) refl = roundtrip x

  injective : ∀ x y → spell x ≡ spell y → x ≡ y
  injective x y same = unique (recover x (spell y) same) (roundtrip y)
