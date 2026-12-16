{-# OPTIONS --safe --without-K #-}

module config_text where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A file is modelled as the user's lines and at most one managed block,
-- appended after them; the begin and end markers delimit the body. The
-- implementation's byte offsets, blank separator and marker parsing are
-- exercised by the tests.
record File (Line : Set) : Set where
  constructor file
  field
    user : List Line
    managed : Maybe (List Line)

module _ {Line : Set} where
  set-block : List Line → File Line → File Line
  set-block body (file user _) = file user (just body)

  remove-block : File Line → File Line
  remove-block (file user _) = file user nothing

  block : File Line → Maybe (List Line)
  block (file _ managed) = managed

  -- Setting a block makes it the file's block.
  set-then-block : ∀ body f → block (set-block body f) ≡ just body
  set-then-block body (file user _) = refl

  -- Setting the same body twice changes nothing more: setup is idempotent.
  set-idempotent : ∀ body f → set-block body (set-block body f) ≡ set-block body f
  set-idempotent body (file user _) = refl

  -- Removing the block restores a file that had none.
  remove-after-set : ∀ body user →
    remove-block (set-block body (file user nothing)) ≡ file user nothing
  remove-after-set body user = refl

  -- Edits never change the user's lines.
  user-kept : ∀ body f → File.user (set-block body f) ≡ File.user f
  user-kept body (file user _) = refl
