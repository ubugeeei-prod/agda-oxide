{-# OPTIONS --safe --without-K #-}

-- The state of an open document and the commands that change it: the
-- text, the selections, and the undo history. This is the module the host
-- page calls. The host passes the time of each command, so the core stays a
-- pure function.
module editor.document where

open import Agda.Builtin.String using (String)
open import prelude.bool using (Bool; true; false; _∧_)
open import prelude.list using (List; []; _∷_; reverse)
open import prelude.logic using (_×_; _,_; fst; snd)
open import prelude.nat using (ℕ; zero; suc; _+_; _∸_; _<ᵇ_; _≤ᵇ_; _==ℕ_)
open import editor.units using (smaller; larger)
open import editor.rope using (Rope; empty; of-strings; size; line-start; line-of; breaks)
open import editor.edit using (Step; perform-all; undo-all; redo-all)
open import editor.selection
  using (Range; range; cursor; start; end; empty?; normalize; collapse; shift-range)
open import editor.change using (before; after)

----------------------------------------------------------------------
-- Documents

-- What a history entry did, for grouping consecutive commands.
data Kind : Set where
  typing deleting other : Kind

record Entry : Set where
  constructor entry
  field
    -- The transactions of the entry, newest first; each lists its steps
    -- newest first.
    changes : List (List Step)
    selections-before : List Range
    selections-after : List Range
    kind : Kind
    time : ℕ

record Document : Set where
  constructor document
  field
    text : Rope
    selections : List Range
    done : List Entry
    undone : List Entry
    version : ℕ

-- A document from the chunks of a file (see `editor.rope.of-strings`).
open-document : List String → Document
open-document chunks = document (of-strings chunks) (cursor 0 ∷ []) [] [] 0

----------------------------------------------------------------------
-- History

private
  same-kind : Kind → Kind → Bool
  same-kind typing typing = true
  same-kind deleting deleting = true
  same-kind _ _ = false

  -- Typing or deleting within half a second joins the previous entry.
  joins : Kind → ℕ → List Entry → Bool
  joins other t done = false
  joins k t [] = false
  joins k t (entry _ _ _ k′ t′ ∷ _) = same-kind k k′ ∧ (t ∸ t′ <ᵇ 500)

  push : Kind → ℕ → List Step → List Range → List Range → List Entry → List Entry
  push k t steps before′ after′ done with joins k t done
  push k t steps before′ after′ (entry cs b _ _ _ ∷ rest) | true = entry (steps ∷ cs) b after′ k t ∷ rest
  push k t steps before′ after′ done | _ = entry (steps ∷ []) before′ after′ k t ∷ done

  commit : Kind → ℕ → Rope × List Step → List Range → Document → Document
  commit k t (text′ , steps) after′ (document _ sel done _ v) =
    document text′ after′ (push k t steps sel after′ done) [] (suc v)

  undo-changes : List (List Step) → Rope → Rope
  undo-changes [] r = r
  undo-changes (c ∷ cs) r = undo-changes cs (undo-all c r)

  redo-changes : List (List Step) → Rope → Rope
  redo-changes [] r = r
  redo-changes (c ∷ cs) r = redo-changes cs (redo-all c r)

-- Undo the newest entry and restore the selections before it.
undo : Document → Document
undo d@(document _ _ [] _ _) = d
undo (document r _ (e@(entry cs b _ _ _) ∷ done) undone v) =
  document (undo-changes cs r) b done (e ∷ undone) (suc v)

-- Redo the newest undone entry.
redo : Document → Document
redo d@(document _ _ _ [] _) = d
redo (document r _ done (e@(entry cs _ a _ _) ∷ undone) v) =
  document (redo-changes (reverse cs) r) a (e ∷ done) undone (suc v)

----------------------------------------------------------------------
-- Editing at every selection

private
  -- The ranges, which are ascending, as replacements from the last to the
  -- first, each by `ins`.
  descending : List Range → Rope → List (ℕ × ℕ × Rope) → List (ℕ × ℕ × Rope)
  descending [] ins acc = acc
  descending (x ∷ xs) ins acc = descending xs ins ((start x , end x ∸ start x , ins) ∷ acc)

  -- The cursor after each range when each was replaced by n units: the
  -- ranges before it moved it by `added ∸ removed`.
  placed : List Range → ℕ → ℕ → ℕ → List Range → List Range
  placed [] n added removed acc = reverse acc
  placed (x ∷ xs) n added removed acc =
    placed xs n (added + n) (removed + (end x ∸ start x))
      (cursor ((start x + added) ∸ removed + n) ∷ acc)

-- Replace every selection by the text `ins`, leaving a cursor after each.
insert : ℕ → Rope → Document → Document
insert t ins d =
  commit typing t (perform-all (descending sel ins []) (Document.text d)) (placed sel (size ins) 0 0 []) d
  where
  sel = Document.selections d

-- Replace every selection by `ins` as a history entry of its own, which
-- typing before or after never joins: an input-method translation or an
-- accepted completion, which undo then takes back alone.
insert-apart : ℕ → Rope → Document → Document
insert-apart t ins d =
  commit other t (perform-all (descending sel ins []) (Document.text d)) (placed sel (size ins) 0 0 []) d
  where
  sel = Document.selections d

private
  -- Extend each empty selection by one unit backwards or forwards.
  widen : Bool → ℕ → Range → Range
  widen back limit x with empty? x
  ... | false = x
  ... | true with back
  ...   | true = range (start x ∸ 1) (start x)
  ...   | false = range (start x) (smaller (suc (start x)) limit)

  widen-all : Bool → ℕ → List Range → List Range → List Range
  widen-all back limit [] acc = reverse acc
  widen-all back limit (x ∷ xs) acc = widen-all back limit xs (widen back limit x ∷ acc)

  delete-ranges : ℕ → List Range → Document → Document
  delete-ranges t ranges d =
    commit deleting t (perform-all (descending sel empty []) (Document.text d)) (placed sel 0 0 0 []) d
    where
    sel = normalize ranges

-- Delete each selection, or the unit before each cursor.
delete-backward : ℕ → Document → Document
delete-backward t d = delete-ranges t (widen-all true (size (Document.text d)) (Document.selections d) []) d

-- Delete each selection, or the unit after each cursor.
delete-forward : ℕ → Document → Document
delete-forward t d = delete-ranges t (widen-all false (size (Document.text d)) (Document.selections d) []) d

----------------------------------------------------------------------
-- Selections

-- Replace the selections. They are clamped to the text and normalized.
select : List Range → Document → Document
select xs (document r _ done undone v) = document r (normalize (clamp xs [])) done undone v
  where
  clamp : List Range → List Range → List Range
  clamp [] acc = acc
  clamp (range a h ∷ xs) acc = clamp xs (range (smaller a (size r)) (smaller h (size r)) ∷ acc)

private
  map-ranges : (Range → Range) → List Range → List Range → List Range
  map-ranges f [] acc = reverse acc
  map-ranges f (x ∷ xs) acc = map-ranges f xs (f x ∷ acc)

  horizontal : Bool → ℕ → Bool → Range → Range
  horizontal back limit extend (range a h) with extend
  ... | true with back
  ...   | true = range a (h ∸ 1)
  ...   | false = range a (smaller (suc h) limit)
  horizontal back limit extend x | false with empty? x | back
  ... | false | true = collapse before x
  ... | false | false = collapse after x
  ... | true | true = cursor (start x ∸ 1)
  ... | true | false = cursor (smaller (suc (start x)) limit)

  -- The offset in line j at the column of offset p in its own line, or the
  -- end of line j when it is shorter.
  column-in : Rope → ℕ → ℕ → ℕ
  column-in r p j =
    smaller (line-start j r + (p ∸ line-start (line-of p r) r))
            (line-end j)
    where
    line-end : ℕ → ℕ
    line-end j with j <ᵇ breaks r
    ... | true = line-start (suc j) r ∸ 1
    ... | false = size r

  moved : Bool → Range → ℕ → Range
  moved true (range a h) p = range a p
  moved false x p = cursor p

  -- The offset one line above or below h, or the start or the end of the
  -- text from the first or the last line.
  target : Rope → Bool → ℕ → ℕ
  target r true h with line-of h r
  ... | zero = 0
  ... | suc j = column-in r h j
  target r false h with line-of h r <ᵇ breaks r
  ... | true = column-in r h (suc (line-of h r))
  ... | false = size r

  vertical : Rope → Bool → Bool → Range → Range
  vertical r up extend x = moved extend x (target r up (Range.head x))

-- Move every cursor one unit left or right, extending the selections when
-- `extend` is true.
move-horizontal : Bool → Bool → Document → Document
move-horizontal back extend (document r sel done undone v) =
  document r (normalize (map-ranges (horizontal back (size r) extend) sel [])) done undone v

-- Move every cursor one line up or down, keeping its column where the line
-- is long enough.
move-vertical : Bool → Bool → Document → Document
move-vertical up extend (document r sel done undone v) =
  document r (normalize (map-ranges (vertical r up extend) sel [])) done undone v
