{-# OPTIONS --safe --without-K #-}

-- The HTML5 named character references, after the WHATWG list
-- (https://html.spec.whatwg.org/entities.json), in the semicolon-terminated
-- forms that CommonMark recognizes, grouped by their first letter. Copied
-- from ox-content's `crates/ox_content_parser/src/parser/inline/entities.txt`.
module markdown.entities where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)
open import prelude.bool using (Bool; true; false; _∧_)
open import prelude.char using (_==ᶜ_)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (_,_)
open import prelude.maybe using (Maybe; just; nothing)
open import markdown.entity_group using (Entry; Groups)
open import markdown.entities_upper using (uppercase)
open import markdown.entities_lower_a_k using (lower-a-k)
open import markdown.entities_lower_l_r using (lower-l-r)
open import markdown.entities_lower_s_z using (lower-s-z)

private
  -- Build one list by supplying the next range as the tail of each range.
  table : Groups
  table = uppercase (lower-a-k (lower-l-r (lower-s-z [])))

  same : List Char → List Char → Bool
  same [] [] = true
  same (a ∷ as) (b ∷ bs) = (a ==ᶜ b) ∧ same as bs
  same _ _ = false

  in-group : List Char → List Entry → Maybe (List Char)
  pick : List Char → String → List Entry → Bool → Maybe (List Char)
  in-group name [] = nothing
  in-group name ((n , v) ∷ es) = pick name v es (same name (primStringToList n))
  pick name v es true = just (primStringToList v)
  pick name v es false = in-group name es

  group : Char → List Char → Groups → Maybe (List Char)
  group-at : Char → List Char → List Entry → Groups → Bool → Maybe (List Char)
  group c name [] = nothing
  group c name ((k , es) ∷ gs) = group-at c name es gs (c ==ᶜ k)
  group-at c name es gs true = in-group name es
  group-at c name es gs false = group c name gs

-- The characters a named reference `&name;` stands for.
named : List Char → Maybe (List Char)
named [] = nothing
named name@(c ∷ _) = group c name table

private
  open import Agda.Builtin.Equality using (_≡_; refl)

  amp-example : named ('a' ∷ 'm' ∷ 'p' ∷ []) ≡ just ('&' ∷ [])
  amp-example = refl

  two-characters : named (primStringToList "NotEqualTilde") ≡ just ('≂' ∷ '\x338' ∷ [])
  two-characters = refl

  last-name : named (primStringToList "zwnj") ≡ just ('\x200C' ∷ [])
  last-name = refl

  wrong-case : named (primStringToList "AmP") ≡ nothing
  wrong-case = refl
