{-# OPTIONS --safe --without-K #-}

-- A catalogue written in Markdown. Second-level headings name sections,
-- third-level headings name topics within a section, and each list item
-- is a link followed by a colon and a description:
--
--   ## Foundations
--
--   ### Agda basics
--
--   - [Vectors and their lengths](01_foundations/vectors.agda): A list whose
--     length is part of its type.
--
-- `catalogue` lists the entries in document order. An item of another
-- shape becomes an entry with an empty destination, so a caller can reject
-- it rather than lose it. `catalogue-encoded`, compiled to JavaScript,
-- writes each entry as five fields in the stream format of
-- `markdown.file_map`: section, topic, destination, title and description.
module docs_site.catalogue where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import prelude.list using (List; []; _∷_; _++_)
open import markdown.file_map using (escape-onto)
open import markdown.parse using (parse-chars)
open import markdown.position using (Point)
open import markdown.tree using
  (Block; Inline; Item; children; paragraph; heading; list; item; text;
   emphasis; strong; delete; inline-code; hard-break; link; image; html;
   footnote-reference)

-- An entry: the section and topic it is listed under, the link's
-- destination and text, and the description after the link.
record Entry : Set where
  constructor entry
  field
    section topic destination title description : List Char

private
  -- The text of inlines, with each line break as a space.
  plain : List (Inline Point) → List Char
  plain-one : Inline Point → List Char
  spaced : List Char → List Char
  spaced [] = []
  spaced ('\n' ∷ cs) = ' ' ∷ spaced cs
  spaced (c ∷ cs) = c ∷ spaced cs
  plain-one (text _ cs) = spaced cs
  plain-one (emphasis _ xs) = plain xs
  plain-one (strong _ xs) = plain xs
  plain-one (delete _ xs) = plain xs
  plain-one (inline-code _ cs) = cs
  plain-one (hard-break _) = ' ' ∷ []
  plain-one (link _ _ _ xs) = plain xs
  plain-one (image _ _ _ alt) = alt
  plain-one (html _ cs) = cs
  plain-one (footnote-reference _ _) = []
  plain [] = []
  plain (x ∷ xs) = plain-one x ++ plain xs

  -- The description after a link: the text without its leading colon.
  after-colon : List Char → List Char
  after-colon (':' ∷ ' ' ∷ cs) = cs
  after-colon (':' ∷ cs) = cs
  after-colon cs = cs

  item-entry : List Char → List Char → Item Point → Entry
  item-entry s t (item _ _ (paragraph _ (link _ u _ xs ∷ rest) ∷ [])) =
    entry s t u (plain xs) (after-colon (plain rest))
  item-entry s t (item _ _ _) = entry s t [] [] []

  items : List Char → List Char → List (Item Point) → List Entry
  items s t [] = []
  items s t (i ∷ is) = item-entry s t i ∷ items s t is

  walk : List Char → List Char → List (Block Point) → List Entry
  walk s t [] = []
  walk s t (heading _ 2 xs ∷ bs) = walk (plain xs) [] bs
  walk s t (heading _ 3 xs ∷ bs) = walk s (plain xs) bs
  walk s t (list _ _ _ is ∷ bs) = items s t is ++ walk s t bs
  walk s t (_ ∷ bs) = walk s t bs

  field-onto : List Char → List Char → List Char
  field-onto f rest = escape-onto f ('\0' ∷ rest)

  encode-entries : List Entry → List Char
  encode-entries [] = []
  encode-entries (entry s t u x d ∷ es) =
    field-onto s (field-onto t (field-onto u (field-onto x (field-onto d (encode-entries es)))))

-- The entries of a catalogue, in document order.
catalogue : List Char → List Entry
catalogue cs = walk [] [] (children (parse-chars cs))

catalogue-encoded : String → String
catalogue-encoded input = primStringFromList (encode-entries (catalogue (primStringToList input)))

------------------------------------------------------------------------
-- Executable cases, checked by evaluation

private
  s : String → List Char
  s = primStringToList

  sections-and-topics :
    catalogue (s "- [Blank](blank.agda): Empty.\n\n## Foundations\n\n### Basics\n\n- [Vectors](01_foundations/vectors.agda): A list\n  with a length.\n\n## Algorithms\n\n- [Sorting](03_algorithms/sorting.agda)\n- Not a link\n") ≡
    entry [] [] (s "blank.agda") (s "Blank") (s "Empty.") ∷
    entry (s "Foundations") (s "Basics") (s "01_foundations/vectors.agda") (s "Vectors")
      (s "A list with a length.") ∷
    entry (s "Algorithms") [] (s "03_algorithms/sorting.agda") (s "Sorting") [] ∷
    entry (s "Algorithms") [] [] [] [] ∷ []
  sections-and-topics = refl
