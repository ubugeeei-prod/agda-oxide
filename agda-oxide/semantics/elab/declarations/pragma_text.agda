{-# OPTIONS --safe --without-K #-}

module pragma_text where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The body of a pragma is a list of letters and blanks. Its words are the
-- nonempty runs of letters.

data Char (Letter : Set) : Set where
  blank : Char Letter
  letter : Letter → Char Letter

module _ {Letter : Set} where

  -- Put a letter in front of the first word, or start one before a blank.
  extend : (starts-word : Bool) → Letter → List (List Letter) →
    List (List Letter)
  extend true l words = (l ∷ []) ∷ words
  extend false l [] = (l ∷ []) ∷ []
  extend false l (word ∷ words) = (l ∷ word) ∷ words

  ends-here : List (Char Letter) → Bool
  ends-here [] = true
  ends-here (blank ∷ _) = true
  ends-here (letter _ ∷ _) = false

  words : List (Char Letter) → List (List Letter)
  words [] = []
  words (blank ∷ rest) = words rest
  words (letter l ∷ rest) = extend (ends-here rest) l (words rest)

  data NonEmpty : List Letter → Set where
    nonempty : ∀ {l word} → NonEmpty (l ∷ word)

  data All (P : List Letter → Set) : List (List Letter) → Set where
    [] : All P []
    _∷_ : ∀ {word words} → P word → All P words → All P (word ∷ words)

  extend-nonempty : ∀ starts l {ws} → All NonEmpty ws →
    All NonEmpty (extend starts l ws)
  extend-nonempty true l ps = nonempty ∷ ps
  extend-nonempty false l [] = nonempty ∷ []
  extend-nonempty false l (_ ∷ ps) = nonempty ∷ ps

  words-nonempty : ∀ body → All NonEmpty (words body)
  words-nonempty [] = []
  words-nonempty (blank ∷ rest) = words-nonempty rest
  words-nonempty (letter l ∷ rest) =
    extend-nonempty (ends-here rest) l (words-nonempty rest)

  -- Blanks before the first word do not matter.
  leading-blank : ∀ body → words (blank ∷ body) ≡ words body
  leading-blank body = refl

-- Repeated blanks separate words once.
_ : words (letter true ∷ letter false ∷ blank ∷ blank ∷ letter true ∷ blank ∷ [])
      ≡ (true ∷ false ∷ []) ∷ (true ∷ []) ∷ []
_ = refl

-- Delimiters, qualified names, and string literals are covered by the
-- executable cases.
