{-# OPTIONS --safe --without-K #-}

module erase_primitives where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.String using (String)

data Property : Set where
  lower digit alpha space ascii latin1 print hex-digit : Property

name : Property → String
name lower = "isLower"
name digit = "isDigit"
name alpha = "isAlpha"
name space = "isSpace"
name ascii = "isAscii"
name latin1 = "isLatin1"
name print = "isPrint"
name hex-digit = "isHexDigit"

property : String → Maybe Property
property "isLower" = just lower
property "isDigit" = just digit
property "isAlpha" = just alpha
property "isSpace" = just space
property "isAscii" = just ascii
property "isLatin1" = just latin1
property "isPrint" = just print
property "isHexDigit" = just hex-digit
property _ = nothing

-- A backend that reads the name computes the property that Agda named.
names : ∀ p → property (name p) ≡ just p
names lower = refl
names digit = refl
names alpha = refl
names space = refl
names ascii = refl
names latin1 = refl
names print = refl
names hex-digit = refl
