{-# OPTIONS --safe --without-K #-}

-- Editing sessions evaluated by both checkers: each `refl` runs the
-- commands and compares the text with the expected code units.
module editor.examples where

open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (true; false)
open import prelude.list using (List; []; _∷_)
open import prelude.nat using (ℕ)
open import editor.units using (units)
open import editor.rope using (flatten; of-string; line-start; line-of; line-count; size)
open import editor.selection using (Range; range; cursor)
open import editor.document
  using ( Document; open-document; insert; insert-apart; delete-backward; delete-forward; undo; redo; select
        ; move-horizontal; move-vertical )

text : Document → List ℕ
text d = flatten (Document.text d)

selections : Document → List Range
selections = Document.selections

-- A module in two chunks.
start : Document
start = open-document ("module M where\n" ∷ "x = 1\n" ∷ "y = x\n" ∷ [])

opened : text start ≡ units "module M where\nx = 1\ny = x\n"
opened = refl

lines : line-count (Document.text start) ≡ 4
lines = refl

second-line : line-start 1 (Document.text start) ≡ 15
second-line = refl

line-of-x : line-of 16 (Document.text start) ≡ 1
line-of-x = refl

----------------------------------------------------------------------
-- Typing at two cursors at once

commented : Document
commented = insert 0 (of-string "-- ") (select (cursor 15 ∷ cursor 21 ∷ []) start)

typed-twice : text commented ≡ units "module M where\n-- x = 1\n-- y = x\n"
typed-twice = refl

cursors-follow : selections commented ≡ cursor 18 ∷ cursor 27 ∷ []
cursors-follow = refl

-- Undo removes both insertions and restores both cursors; redo replays them.
undone : text (undo commented) ≡ text start
undone = refl

cursors-restored : selections (undo commented) ≡ cursor 15 ∷ cursor 21 ∷ []
cursors-restored = refl

redone : text (redo (undo commented)) ≡ text commented
redone = refl

----------------------------------------------------------------------
-- Typing within half a second joins one undo entry

word : Document
word = insert 300 (of-string "c") (insert 200 (of-string "b") (insert 100 (of-string "a") (select (cursor 0 ∷ []) start)))

word-typed : text word ≡ units "abcmodule M where\nx = 1\ny = x\n"
word-typed = refl

word-undone : text (undo word) ≡ text start
word-undone = refl

-- A pause starts a new entry.
paused : Document
paused = insert 2000 (of-string "!") word

paused-undone : text (undo paused) ≡ text word
paused-undone = refl

----------------------------------------------------------------------
-- Deleting

backspaced : Document
backspaced = delete-backward 5000 (select (cursor 16 ∷ cursor 22 ∷ []) start)

backspace-at-two : text backspaced ≡ units "module M where\n = 1\n = x\n"
backspace-at-two = refl

-- A selection is deleted whole; the cursor at the end deletes forwards
-- nothing.
deleted : Document
deleted = delete-forward 5000 (select (range 0 7 ∷ cursor 27 ∷ []) start)

delete-selection : text deleted ≡ units "M where\nx = 1\ny = x\n"
delete-selection = refl

delete-undone : text (undo deleted) ≡ text start
delete-undone = refl

----------------------------------------------------------------------
-- Moving

-- Down from column 3 of the first line keeps the column; down again past a
-- shorter line ends at its end.
moved-down : selections (move-vertical false false (select (cursor 3 ∷ []) start)) ≡ cursor 18 ∷ []
moved-down = refl

clamped : selections (move-vertical false false (select (cursor 12 ∷ []) start)) ≡ cursor 20 ∷ []
clamped = refl

-- Shift+Right extends; overlapping selections merge into one.
extended : selections (move-horizontal false true (select (range 0 2 ∷ cursor 2 ∷ []) start)) ≡ range 0 3 ∷ []
extended = refl

-- Characters outside the Basic Multilingual Plane count two code units.
astral : size (of-string "a𝔸b") ≡ 4
astral = refl

----------------------------------------------------------------------
-- An input-method translation is undone alone

abbreviated : Document
abbreviated = insert 100 (of-string "\\to") (select (cursor 0 ∷ []) start)

translated : Document
translated = insert-apart 150 (of-string "→") (select (range 0 3 ∷ []) abbreviated)

translated-text : text translated ≡ units "→module M where\nx = 1\ny = x\n"
translated-text = refl

translation-undone : text (undo translated) ≡ text abbreviated
translation-undone = refl
