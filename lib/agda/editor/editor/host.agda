{-# OPTIONS --safe --without-K #-}

-- The functions a host page calls, as top-level definitions so that
-- `ag2o build --target js --export …` can name them. Offsets and line
-- numbers count from zero, in UTF-16 code units.
module editor.host where

open import Agda.Builtin.String using (String)
open import prelude.bool using (Bool)
open import prelude.list using (List)
open import prelude.nat using (ℕ)
open import editor.rope using (Segment)
open import editor.rope as rope using ()
open import editor.selection using (Range)
open import editor.document as document using (Document)

-- A document from the chunks of a file: at most 1024 code units and 64
-- lines each, with line endings normalized to "\n".
open-text : List String → Document
open-text = document.open-document

-- Replace every selection by typed text, at time t in milliseconds.
type-text : ℕ → String → Document → Document
type-text t s = document.insert t (rope.of-string s)

-- Replace every selection by text in a history entry of its own.
type-apart : ℕ → String → Document → Document
type-apart t s = document.insert-apart t (rope.of-string s)

-- Replace every selection by pasted text, in chunks as for `open-text`.
paste : ℕ → List String → Document → Document
paste t chunks = document.insert t (rope.of-strings chunks)

backspace : ℕ → Document → Document
backspace = document.delete-backward

delete-forward : ℕ → Document → Document
delete-forward = document.delete-forward

undo : Document → Document
undo = document.undo

redo : Document → Document
redo = document.redo

select : List Range → Document → Document
select = document.select

move-horizontal : Bool → Bool → Document → Document
move-horizontal = document.move-horizontal

move-vertical : Bool → Bool → Document → Document
move-vertical = document.move-vertical

selections : Document → List Range
selections = Document.selections

version : Document → ℕ
version = Document.version

text-size : Document → ℕ
text-size d = rope.size (Document.text d)

line-count : Document → ℕ
line-count d = rope.line-count (Document.text d)

line-start : ℕ → Document → ℕ
line-start j d = rope.line-start j (Document.text d)

line-of : ℕ → Document → ℕ
line-of i d = rope.line-of i (Document.text d)

-- The host strings that hold code units i to j.
segments : ℕ → ℕ → Document → List Segment
segments i j d = rope.segments i j (Document.text d)
