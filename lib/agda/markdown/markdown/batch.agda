{-# OPTIONS --safe --without-K #-}

-- Rendering many documents in one call, for compiled use: the inputs and
-- the outputs are separated by NUL characters.
module markdown.batch where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import prelude.bool using (Bool; true; false)
open import prelude.char using (_==ᶜ_)
open import prelude.list using (List; []; _∷_; _++_; reverse)
open import markdown.parse using (parse-chars-with)
open import markdown.options using (Options; commonmark; github)
open import markdown.render using (render)

-- The pieces of a text between NUL characters.
split : List Char → List (List Char)
split cs = go [] cs
  where
  go : List Char → List Char → List (List Char)
  pick : List Char → Char → List Char → Bool → List (List Char)
  go acc [] = reverse acc ∷ []
  go acc (c ∷ cs) = pick acc c cs (c ==ᶜ '\0')
  pick acc c cs true = reverse acc ∷ go [] cs
  pick acc c cs false = go (c ∷ acc) cs

-- The HTML of each Markdown document, in order.
render-each : Options → List (List Char) → List Char
render-each o [] = []
render-each o (d ∷ []) = render (parse-chars-with o d)
render-each o (d ∷ ds@(_ ∷ _)) = render (parse-chars-with o d) ++ '\0' ∷ render-each o ds

-- With the GitHub Flavored Markdown extensions.
render-all : String → String
render-all s = primStringFromList (render-each github (split (primStringToList s)))

-- CommonMark alone.
render-all-commonmark : String → String
render-all-commonmark s =
  primStringFromList (render-each commonmark (split (primStringToList s)))

render-all-example :
  render-all "*a*\0# b" ≡ "<p><em>a</em></p>\n\0<h1>b</h1>\n"
render-all-example = refl
