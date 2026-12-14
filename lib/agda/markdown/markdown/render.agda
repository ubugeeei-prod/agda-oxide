{-# OPTIONS --safe --without-K #-}

-- HTML rendering in the layout of the CommonMark reference renderer and
-- cmark-gfm: one block per line, tight list items without paragraph
-- tags, task items with a disabled checkbox, tables with `thead` and
-- `tbody`. Footnote definitions are collected into one section at the end
-- of the document.
module markdown.render where

open import Agda.Builtin.Char using (Char)
open import prelude.bool using (Bool; true; false; not; if_then_else_)
open import prelude.list using (List; []; _∷_; _++_; map; concat-map)
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc; _==ℕ_)
open import prelude.string using (show-ℕ)
open import markdown.text using (encode-url)
open import markdown.options using (Raw-html; escaped; allowlisted)
open import markdown.allowlist renaming (allowlisted to allowlisted-nodes) using ()
open import markdown.tree using
  (Inline; text; emphasis; strong; delete; inline-code; hard-break; link; image;
   footnote-reference;
   Block; paragraph; heading; thematic-break; blockquote; list; code; table;
   footnote-definition; html-block; definition; html;
   Item; item; Align; align-none; align-left; align-center;
   align-right; List-kind; bullet; ordered; Document; document)
open import markdown.html using
  (Node; element; void; start-tag; newline; Attribute; _≔_; text-of; empty; url; serialize;
   Tag; h1; h2; h3; h4; h5; h6; p; em; del; a; img; br; hr; ul; ol; li; pre;
   thead; tbody; tr; th; td; sup; section; input;
   Name; href; src; alt; class; id; start; type; align; checked; disabled;
   title-attribute)
  renaming (text to text-node; code to code-tag; table to table-tag;
            blockquote to blockquote-tag; strong to strong-tag)

private
  fn : List Char → List Char
  fn label = 'f' ∷ 'n' ∷ '-' ∷ label

  fnref : List Char → List Char
  fnref label = 'f' ∷ 'n' ∷ 'r' ∷ 'e' ∷ 'f' ∷ '-' ∷ label

  heading-tag : ℕ → Tag
  heading-tag 1 = h1
  heading-tag 2 = h2
  heading-tag 3 = h3
  heading-tag 4 = h4
  heading-tag 5 = h5
  heading-tag _ = h6

  align-attribute : Align → List Attribute
  align-attribute align-none = []
  align-attribute align-left = (align ≔ text-of ('l' ∷ 'e' ∷ 'f' ∷ 't' ∷ [])) ∷ []
  align-attribute align-center =
    (align ≔ text-of ('c' ∷ 'e' ∷ 'n' ∷ 't' ∷ 'e' ∷ 'r' ∷ [])) ∷ []
  align-attribute align-right =
    (align ≔ text-of ('r' ∷ 'i' ∷ 'g' ∷ 'h' ∷ 't' ∷ [])) ∷ []

  language : List Char → List Attribute
  language [] = []
  language l@(_ ∷ _) =
    (class ≔ text-of ('l' ∷ 'a' ∷ 'n' ∷ 'g' ∷ 'u' ∷ 'a' ∷ 'g' ∷ 'e' ∷ '-' ∷ l)) ∷ []

  task-box : Maybe Bool → List Node
  task-box nothing = []
  task-box (just done) =
    start-tag input
      ((if done then (checked ≔ empty) ∷ [] else []) ++
       (disabled ≔ empty) ∷
       (type ≔ text-of ('c' ∷ 'h' ∷ 'e' ∷ 'c' ∷ 'k' ∷ 'b' ∷ 'o' ∷ 'x' ∷ [])) ∷ []) ∷
    text-node (text-of (' ' ∷ [])) ∷ []

  titled : Maybe (List Char) → List Attribute
  titled (just t) = (title-attribute ≔ text-of t) ∷ []
  titled nothing = []

  list-element : List-kind → List Node → Node
  list-element (bullet _) = element ul []
  list-element (ordered 1 _) = element ol []
  list-element (ordered n _) = element ol ((start ≔ text-of (show-ℕ n)) ∷ [])

  footnote-item : List Char → List Node → List Node
  footnote-item label content =
    element li ((id ≔ text-of (fn label)) ∷ []) (newline ∷ content) ∷ newline ∷ []

  footnote-section : List Node → List Node
  footnote-section [] = []
  footnote-section items@(_ ∷ _) =
    element section
      ((class ≔ text-of ('f' ∷ 'o' ∷ 'o' ∷ 't' ∷ 'n' ∷ 'o' ∷ 't' ∷ 'e' ∷ 's' ∷ [])) ∷ [])
      (newline ∷ element ol [] (newline ∷ items) ∷ newline ∷ []) ∷
    newline ∷ []

module _ {P : Set} (raw : Raw-html) where

  raw-nodes : List Char → List Node
  raw-nodes cs = choose raw
    where
    choose : Raw-html → List Node
    choose escaped = text-node (text-of cs) ∷ []
    choose allowlisted = allowlisted-nodes cs

  inline-nodes : Inline P → List Node
  inlines-nodes : List (Inline P) → List Node

  inline-nodes (text _ cs) = text-node (text-of cs) ∷ []
  inline-nodes (emphasis _ xs) = element em [] (inlines-nodes xs) ∷ []
  inline-nodes (strong _ xs) = element strong-tag [] (inlines-nodes xs) ∷ []
  inline-nodes (delete _ xs) = element del [] (inlines-nodes xs) ∷ []
  inline-nodes (inline-code _ cs) =
    element code-tag [] (text-node (text-of cs) ∷ []) ∷ []
  inline-nodes (hard-break _) = void br [] ∷ newline ∷ []
  inline-nodes (link _ u t xs) =
    element a (url href (encode-url u) ∷ titled t) (inlines-nodes xs) ∷ []
  inline-nodes (image _ u t description) =
    void img (url src (encode-url u) ∷ (alt ≔ text-of description) ∷ titled t) ∷ []
  inline-nodes (html _ cs) = raw-nodes cs
  inline-nodes (footnote-reference _ label) =
    element sup []
      (element a ((href ≔ text-of ('#' ∷ fn label)) ∷ (id ≔ text-of (fnref label)) ∷ [])
        (text-node (text-of label) ∷ []) ∷ []) ∷ []

  inlines-nodes [] = []
  inlines-nodes (x ∷ xs) = inline-nodes x ++ inlines-nodes xs

  private
    cell-nodes : Tag → List Align → List (List (Inline P)) → List Node
    cell-nodes tag (al ∷ als) (c ∷ cs) =
      element tag (align-attribute al) (inlines-nodes c) ∷ newline ∷
      cell-nodes tag als cs
    cell-nodes tag _ _ = []

    row-nodes : Tag → List Align → List (List (Inline P)) → List Node
    row-nodes tag als cells =
      element tr [] (newline ∷ cell-nodes tag als cells) ∷ newline ∷ []

    body-nodes : List Align → List (List (List (Inline P))) → List Node
    body-nodes als [] = []
    body-nodes als rows@(_ ∷ _) =
      element tbody [] (newline ∷ concat-map (row-nodes td als) rows) ∷ newline ∷ []

    table-nodes : List Align → List (List (List (Inline P))) → List Node
    table-nodes als [] = []
    table-nodes als (header ∷ rows) =
      element table-tag []
        (newline ∷ element thead [] (newline ∷ row-nodes th als header) ∷
         newline ∷ body-nodes als rows) ∷ newline ∷ []

  block-nodes : Block P → List Node
  blocks-nodes : List (Block P) → List Node
  items-nodes : Bool → List (Item P) → List Node
  -- The blocks of a list item. In a tight list a paragraph shows only its
  -- content; the flag says whether the output is at the start of a line.
  item-blocks : Bool → Bool → List (Block P) → List Node

  block-nodes (paragraph _ xs) = element p [] (inlines-nodes xs) ∷ newline ∷ []
  block-nodes (heading _ d xs) =
    element (heading-tag d) [] (inlines-nodes xs) ∷ newline ∷ []
  block-nodes (thematic-break _) = void hr [] ∷ newline ∷ []
  block-nodes (blockquote _ bs) =
    element blockquote-tag [] (newline ∷ blocks-nodes bs) ∷ newline ∷ []
  block-nodes (list _ kind loose is) =
    list-element kind (newline ∷ items-nodes (not loose) is) ∷ newline ∷ []
  block-nodes (code _ lang value) =
    element pre []
      (element code-tag (language lang) (text-node (text-of value) ∷ []) ∷ []) ∷
    newline ∷ []
  block-nodes (table _ als rows) = table-nodes als rows
  block-nodes (html-block _ cs) = raw-nodes cs
  block-nodes (definition _ _ _ _) = []
  block-nodes (footnote-definition _ label bs) =
    footnote-section (footnote-item label (blocks-nodes bs))

  blocks-nodes [] = []
  blocks-nodes (b ∷ bs) = block-nodes b ++ blocks-nodes bs

  items-nodes tight [] = []
  items-nodes tight (item _ task bs ∷ is) =
    element li [] (task-box task ++ item-blocks tight false bs) ∷ newline ∷
    items-nodes tight is

  item-blocks tight fresh [] = []
  item-blocks true fresh (paragraph _ xs ∷ []) = inlines-nodes xs
  item-blocks true fresh (paragraph _ xs ∷ b ∷ bs) =
    inlines-nodes xs ++ newline ∷ item-blocks true true (b ∷ bs)
  item-blocks tight true (b ∷ bs) = block-nodes b ++ item-blocks tight true bs
  item-blocks tight false (b ∷ bs) =
    newline ∷ block-nodes b ++ item-blocks tight true bs


  private
    body : List (Block P) → List (Block P)
    body [] = []
    body (footnote-definition _ _ _ ∷ bs) = body bs
    body (b ∷ bs) = b ∷ body bs

    notes : List (Block P) → List Node
    notes [] = []
    notes (footnote-definition _ label cs ∷ bs) =
      footnote-item label (blocks-nodes cs) ++ notes bs
    notes (_ ∷ bs) = notes bs

  -- The nodes of a document, its footnotes last.
  document-nodes-with : Document P → List Node
  document-nodes-with (document bs) = blocks-nodes (body bs) ++ footnote-section (notes bs)

  render-with : Document P → List Char
  render-with d = serialize (document-nodes-with d)

-- Raw HTML escaped, the default.
document-nodes : ∀ {P} → Document P → List Node
document-nodes = document-nodes-with escaped

render : ∀ {P} → Document P → List Char
render = render-with escaped
