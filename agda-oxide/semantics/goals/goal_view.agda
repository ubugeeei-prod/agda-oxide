{-# OPTIONS --safe --without-K #-}

module goal_view where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- A model of which slots of a context are listed. goal_view_test.ml checks
-- the native listing; this model does not prove it.

module _ (Name Value : Set) where

  data Standing : Set where
    itself copy : Standing
    copied-as : Name → Standing

  -- A name that the clause wrote, if any, and a value that was fixed.
  data Variable : Set where
    slot : Standing → Maybe Name → Maybe Value → Variable

  Listed : Variable → Bool
  Listed (slot (copied-as _) _ _) = false
  Listed (slot _ nothing (just _)) = false
  Listed (slot _ _ _) = true

  -- A named variable that is not listed is replaced by its copy.
  named-is-listed : ∀ standing name value →
    Listed (slot standing (just name) value) ≡ false →
    Σ Name λ by → standing ≡ copied-as by
  named-is-listed (copied-as by) _ _ _ = by , refl

  -- An unnamed variable keeps its entry unless its value is known.
  unknown-is-listed : ∀ name → Listed (slot itself name nothing) ≡ true
  unknown-is-listed nothing = refl
  unknown-is-listed (just _) = refl

  -- The copy itself is always listed when it has a name.
  copy-is-listed : ∀ name value → Listed (slot copy (just name) value) ≡ true
  copy-is-listed _ _ = refl

  -- Walking from the innermost variable and adding each entry in front
  -- lists the outermost one first.
  entries : List Variable → List Variable → List Variable
  entries [] shown = shown
  entries (slot (copied-as _) _ _ ∷ rest) shown = entries rest shown
  entries (slot _ nothing (just _) ∷ rest) shown = entries rest shown
  entries (v ∷ rest) shown = entries rest (v ∷ shown)

  outermost-first : ∀ inner outer {m n} →
    entries (slot itself (just inner) m ∷ slot itself (just outer) n ∷ []) []
      ≡ slot itself (just outer) n ∷ slot itself (just inner) m ∷ []
  outermost-first _ _ = refl
