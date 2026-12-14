{-# OPTIONS --safe --without-K #-}

-- Parser options and the link reference definitions that inline parsing
-- consults.
module markdown.options where

open import Agda.Builtin.Char using (Char)
open import prelude.bool using (Bool; true; false)
open import prelude.list using (List)
open import prelude.logic using (_×_)
open import prelude.maybe using (Maybe)

record Options : Set where
  constructor options
  field
    -- GitHub Flavored Markdown: tables, task list items, strikethrough,
    -- extended autolinks and footnotes.
    gfm : Bool

commonmark : Options
commonmark = options false

github : Options
github = options true

-- A link reference definition: the normalized label, the destination and
-- the title.
Reference : Set
Reference = List Char × List Char × Maybe (List Char)

-- How raw HTML is rendered: escaped as text, or rebuilt from the
-- allowlist of `markdown.allowlist`.
data Raw-html : Set where
  escaped allowlisted : Raw-html
