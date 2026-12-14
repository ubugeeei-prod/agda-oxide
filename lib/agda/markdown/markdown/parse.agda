{-# OPTIONS --safe --without-K #-}

-- Parsing a whole input, and the bound on every position it reports.
module markdown.parse where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String; primStringToList)
open import prelude.equality using (subst; sym)
open import prelude.logic using (tt)
open import prelude.list using (List; []; _∷_; length; map; All; All-map)
open import prelude.nat using (ℕ; suc; _<_)
open import markdown.position using
  (Point; point; Located; Position; Span; span; locate; forget)
open import markdown.tree using
  (Document; document; map-document; document-points; document-natural;
   heading; paragraph; text; emphasis)
open import markdown.lines using (split-lines)
open import markdown.block using (blocks)
open import markdown.options using (Options; Reference; github)
open import prelude.list using (_++_)
open import prelude.logic using (_,_)
open import markdown.tree using
  (Block; Item; item; blockquote; list; footnote-definition; definition)

-- The link reference definitions of blocks, in document order.
references : ∀ {P} → List (Block P) → List Reference
references-of-items : ∀ {P} → List (Item P) → List Reference
references [] = []
references (definition _ l d t ∷ bs) = (l , d , t) ∷ references bs
references (blockquote _ cs ∷ bs) = references cs ++ references bs
references (list _ _ _ is ∷ bs) = references-of-items is ++ references bs
references (footnote-definition _ _ cs ∷ bs) = references cs ++ references bs
references (_ ∷ bs) = references bs
references-of-items [] = []
references-of-items (item _ _ bs ∷ is) = references bs ++ references-of-items is

-- Parse located characters: once to find the link reference definitions,
-- then with them. The fuel is one more than the number of characters.
parse-located : ∀ {P} → Options → List (Located P) → Document P
parse-located opts xs =
  document (blocks opts (references (blocks opts [] fuel lines)) fuel lines)
  where
  fuel = suc (length xs)
  lines = split-lines xs

-- Every position names a character of the input.
parse-bounded : Options → (cs : List Char) → Document (Position (length cs))
parse-bounded opts cs = parse-located opts (locate cs)

-- The bounded parse with its bounds forgotten.
parse-chars-with : Options → List Char → Document Point
parse-chars-with opts cs = map-document forget (parse-bounded opts cs)

-- GitHub Flavored Markdown is the default.
parse-chars : List Char → Document Point
parse-chars = parse-chars-with github

parse-with : Options → String → Document Point
parse-with opts s = parse-chars-with opts (primStringToList s)

parse : String → Document Point
parse = parse-with github

-- Every point of a parsed document lies inside its input.
offsets-bounded : ∀ opts cs →
  All (λ p → Point.offset p < length cs) (document-points (parse-chars-with opts cs))
offsets-bounded opts cs =
  subst (All (λ p → Point.offset p < length cs))
    (sym (document-natural forget (parse-bounded opts cs)))
    (All-map (bounded (document-points (parse-bounded opts cs))))
  where
  bounded : ∀ ps → All (λ p → Point.offset (forget p) < length cs) ps
  bounded [] = []
  bounded (p ∷ ps) = Position.bound p tt ∷ bounded ps
