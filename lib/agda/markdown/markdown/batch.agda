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
open import markdown.parse using (parse-chars)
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
render-each : List (List Char) → List Char
render-each [] = []
render-each (d ∷ []) = render (parse-chars d)
render-each (d ∷ ds@(_ ∷ _)) = render (parse-chars d) ++ '\0' ∷ render-each ds

render-all : String → String
render-all s = primStringFromList (render-each (split (primStringToList s)))

render-all-example :
  render-all "*a*\0# b" ≡ "<p><em>a</em></p>\n\0<h1>b</h1>\n"
render-all-example = refl
