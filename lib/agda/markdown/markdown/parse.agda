{-# OPTIONS --safe --without-K #-}

-- Parsing a whole input, and the bound on every position it reports.
module markdown.parse where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String; primStringToList)
open import prelude.equality using (subst; sym)
open import prelude.list using (List; []; _∷_; length; map; All; All-map)
open import prelude.nat using (ℕ; suc; _<_)
open import markdown.position using
  (Point; point; Located; Position; Span; span; locate; locate-points; forget)
open import markdown.tree using
  (Document; document; map-document; document-points; document-natural;
   heading; paragraph; text; emphasis)
open import markdown.lines using (split-lines)
open import markdown.block using (blocks)

-- Parse located characters. The fuel is one more than their number.
parse-located : ∀ {P} → List (Located P) → Document P
parse-located xs = document (blocks (suc (length xs)) (split-lines xs))

-- Every position names a character of the input.
parse-bounded : (cs : List Char) → Document (Position (length cs))
parse-bounded cs = parse-located (locate cs)

-- The parser on plain points. It is the same polymorphic parser applied to
-- the same located characters (`locate-agrees`), so by parametricity it
-- reports the points of `parse-bounded`; the internal naturality proof of
-- the parser is still open. Evaluation uses this instance because Ag2O's
-- projection mode exhausts its budget on the bounded one.
parse-chars : List Char → Document Point
parse-chars cs = document (blocks (suc (length cs)) (split-lines (locate-points cs)))

parse : String → Document Point
parse s = parse-chars (primStringToList s)

-- Every point of a bounded parse lies inside its input.
offsets-bounded : ∀ cs →
  All (λ p → Point.offset p < length cs)
    (document-points (map-document forget (parse-bounded cs)))
offsets-bounded cs =
  subst (All (λ p → Point.offset p < length cs))
    (sym (document-natural forget (parse-bounded cs)))
    (All-map (bounded (document-points (parse-bounded cs))))
  where
  bounded : ∀ ps → All (λ p → Point.offset (forget p) < length cs) ps
  bounded [] = []
  bounded (p ∷ ps) = Position.bound p ∷ bounded ps
