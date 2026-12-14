{-# OPTIONS --safe --without-K #-}

-- Styles merged as `stylex.props` merges them, and the stylesheet that the
-- build extracts. Both checkers evaluate the checks.
module styles.examples where

open import prelude.equality using (_≡_; refl)
open import prelude.list using (List; []; _∷_; All; here; there; _∈_)
open import prelude.string using (String)
open import styles.css using
  (hover; wide; color; background-color; padding; margin; rgb; px; auto; length)
open import styles.atomic using
  (Style; _≔_; _∶_; props; class-attribute; extract; classes; Rule; extract-covers)

base : Style
base =
  padding ≔ px 8 ∷
  color ≔ rgb 0 0 0 ∷
  hover ∶ color ≔ rgb 0 0 255 ∷
  wide ∶ margin ≔ auto ∷ []

primary : Style
primary =
  color ≔ rgb 255 255 255 ∷
  background-color ≔ rgb 0 0 255 ∷ []

table : List Style
table = base ∷ primary ∷ []

-- `primary` comes last, so its color wins; the hover color and the wide
-- margin of `base` stay, each as its own atomic class.
merged : props (base ∷ primary ∷ []) ≡
  "x0_0_c255_255_255" ∷ "x0_1_c0_0_255" ∷ "x0_4_8px" ∷ "x1_0_c0_0_255" ∷
  "x3_5_auto" ∷ []
merged = refl

-- In the other order the color of `base` wins.
reversed : props (primary ∷ base ∷ []) ≡
  "x0_0_c0_0_0" ∷ "x0_1_c0_0_255" ∷ "x0_4_8px" ∷ "x1_0_c0_0_255" ∷
  "x3_5_auto" ∷ []
reversed = refl

attribute : class-attribute (base ∷ []) ≡ "x0_0_c0_0_0 x0_4_8px x1_0_c0_0_255 x3_5_auto"
attribute = refl

stylesheet : List String
stylesheet = rules (extract table)
  where
  rules : List Rule → List String
  rules [] = []
  rules (r ∷ rs) = Rule.css r ∷ rules rs

extracted : stylesheet ≡
  ".x0_4_8px{padding:8px}" ∷
  ".x0_0_c0_0_0{color:rgb(0 0 0)}" ∷
  ".x1_0_c0_0_255:hover{color:rgb(0 0 255)}" ∷
  "@media (min-width: 768px){.x3_5_auto{margin:auto}}" ∷
  ".x0_0_c255_255_255{color:rgb(255 255 255)}" ∷
  ".x0_1_c0_0_255{background-color:rgb(0 0 255)}" ∷ []
extracted = refl

-- Every class of the merged styles has a rule in the stylesheet.
covered : All (_∈ classes (extract table))
  (props (base ∷ primary ∷ []))
covered = extract-covers table (base ∷ primary ∷ []) (here refl ∷ there (here refl) ∷ [])
