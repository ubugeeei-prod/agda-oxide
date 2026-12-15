{-# OPTIONS --safe --without-K #-}

-- The names omit the leading ampersand and trailing semicolon.
module markdown.entity_group where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String)
open import prelude.list using (List)
open import prelude.logic using (_×_)

Entry : Set
Entry = String × String

-- Each group pairs an initial letter with all names that start with it.
Groups : Set
Groups = List (Char × List Entry)
