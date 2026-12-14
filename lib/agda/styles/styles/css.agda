{-# OPTIONS --safe --without-K #-}

-- Typed CSS properties after StyleX: each property has its own type of
-- values, so `padding ≔ auto` or `color ≔ px 4` is a type error.
module styles.css where

open import prelude.decidable using (Dec; yes; no; DecEq; map′)
open import prelude.equality using (_≡_; refl; sym; trans; cong)
open import prelude.nat using (ℕ; zero; suc; _≟ℕ_)
open import prelude.string using (String; _++ˢ_; from-list; show-ℕ)

-- When a declaration applies: always, under a pseudo-class, or on a wide
-- viewport.
data Condition : Set where
  base hover focus-visible wide : Condition

data Property : Set where
  color background-color border-color : Property
  display : Property
  padding margin gap width : Property
  font-size font-weight : Property

data Color : Set where
  rgb : ℕ → ℕ → ℕ → Color
  transparent current-color : Color

-- A length that every sizing property accepts.
data Length : Set where
  px rem percent : ℕ → Length

-- A length or `auto`, which margins and widths accept and padding does not.
data Extent : Set where
  length : Length → Extent
  auto : Extent

data Display : Set where
  block inline inline-block flex grid none : Display

data Weight : Set where
  regular medium bold : Weight

Value : Property → Set
Value color = Color
Value background-color = Color
Value border-color = Color
Value display = Display
Value padding = Length
Value margin = Extent
Value gap = Length
Value width = Extent
Value font-size = Length
Value font-weight = Weight

------------------------------------------------------------------------
-- Names and CSS text

decimal : ℕ → String
decimal n = from-list (show-ℕ n)

property-name : Property → String
property-name color = "color"
property-name background-color = "background-color"
property-name border-color = "border-color"
property-name display = "display"
property-name padding = "padding"
property-name margin = "margin"
property-name gap = "gap"
property-name width = "width"
property-name font-size = "font-size"
property-name font-weight = "font-weight"

color-text : Color → String
color-text (rgb r g b) =
  "rgb(" ++ˢ decimal r ++ˢ " " ++ˢ decimal g ++ˢ " " ++ˢ decimal b ++ˢ ")"
color-text transparent = "transparent"
color-text current-color = "currentColor"

length-text : Length → String
length-text (px n) = decimal n ++ˢ "px"
length-text (rem n) = decimal n ++ˢ "rem"
length-text (percent n) = decimal n ++ˢ "%"

extent-text : Extent → String
extent-text (length l) = length-text l
extent-text auto = "auto"

display-text : Display → String
display-text block = "block"
display-text inline = "inline"
display-text inline-block = "inline-block"
display-text flex = "flex"
display-text grid = "grid"
display-text none = "none"

weight-text : Weight → String
weight-text regular = "400"
weight-text medium = "500"
weight-text bold = "700"

value-text : (p : Property) → Value p → String
value-text color v = color-text v
value-text background-color v = color-text v
value-text border-color v = color-text v
value-text display v = display-text v
value-text padding v = length-text v
value-text margin v = extent-text v
value-text gap v = length-text v
value-text width v = extent-text v
value-text font-size v = length-text v
value-text font-weight v = weight-text v

-- A short code for a value, made of letters, digits and `_`, so that it
-- can be part of a class name.
color-code : Color → String
color-code (rgb r g b) =
  "c" ++ˢ decimal r ++ˢ "_" ++ˢ decimal g ++ˢ "_" ++ˢ decimal b
color-code transparent = "t"
color-code current-color = "cc"

length-code : Length → String
length-code (px n) = decimal n ++ˢ "px"
length-code (rem n) = decimal n ++ˢ "rem"
length-code (percent n) = decimal n ++ˢ "pc"

extent-code : Extent → String
extent-code (length l) = length-code l
extent-code auto = "auto"

value-code : (p : Property) → Value p → String
value-code color v = color-code v
value-code background-color v = color-code v
value-code border-color v = color-code v
value-code display v = display-text v
value-code padding v = length-code v
value-code margin v = extent-code v
value-code gap v = length-code v
value-code width v = extent-code v
value-code font-size v = length-code v
value-code font-weight v = weight-text v

------------------------------------------------------------------------
-- Decidable equality through a numbering

condition-index : Condition → ℕ
condition-index base = 0
condition-index hover = 1
condition-index focus-visible = 2
condition-index wide = 3

condition-at : ℕ → Condition
condition-at 1 = hover
condition-at 2 = focus-visible
condition-at 3 = wide
condition-at _ = base

condition-round : ∀ c → condition-at (condition-index c) ≡ c
condition-round base = refl
condition-round hover = refl
condition-round focus-visible = refl
condition-round wide = refl

property-index : Property → ℕ
property-index color = 0
property-index background-color = 1
property-index border-color = 2
property-index display = 3
property-index padding = 4
property-index margin = 5
property-index gap = 6
property-index width = 7
property-index font-size = 8
property-index font-weight = 9

property-at : ℕ → Property
property-at 1 = background-color
property-at 2 = border-color
property-at 3 = display
property-at 4 = padding
property-at 5 = margin
property-at 6 = gap
property-at 7 = width
property-at 8 = font-size
property-at 9 = font-weight
property-at _ = color

property-round : ∀ p → property-at (property-index p) ≡ p
property-round color = refl
property-round background-color = refl
property-round border-color = refl
property-round display = refl
property-round padding = refl
property-round margin = refl
property-round gap = refl
property-round width = refl
property-round font-size = refl
property-round font-weight = refl

-- Equality of numbered values, from the round trip through their numbers.
numbered : ∀ {A : Set} (index : A → ℕ) (at : ℕ → A) →
  (∀ x → at (index x) ≡ x) → DecEq A
numbered index at round x y =
  map′ (λ eq → trans (sym (round x)) (trans (cong at eq) (round y)))
    (cong index) (index x ≟ℕ index y)

infix 4 _≟ᶜ_ _≟ᵖ_

_≟ᶜ_ : DecEq Condition
_≟ᶜ_ = numbered condition-index condition-at condition-round

_≟ᵖ_ : DecEq Property
_≟ᵖ_ = numbered property-index property-at property-round
