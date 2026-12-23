{-# OPTIONS --safe --without-K #-}

module interface_replay where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- An importer replays the events of the modules that it imports. Leaving out
-- an event is sound when it would not change the view it meets there: the
-- import of a module without effects, or of one brought earlier.
module Replay (View Event : Set) (apply : View → Event → View) where

  replay : View → List Event → View
  replay view [] = view
  replay view (event ∷ events) = replay (apply view event) events

  -- [Kept view all some] says that [some] leaves out of [all] only events
  -- without effect on the views that they meet from [view] on.
  data Kept : View → List Event → List Event → Set where
    done : ∀ {view} → Kept view [] []
    keep : ∀ {view event all some} →
      Kept (apply view event) all some → Kept view (event ∷ all) (event ∷ some)
    drop : ∀ {view event all some} →
      apply view event ≡ view → Kept view all some → Kept view (event ∷ all) some
    -- An import that only passes another one on does what that one does.
    pass : ∀ {view event only all some} →
      apply view event ≡ apply view only →
      Kept (apply view only) all some → Kept view (event ∷ all) (only ∷ some)

  same : ∀ {view all some} → Kept view all some → replay view all ≡ replay view some
  same done = refl
  same (keep kept) = same kept
  same (drop still kept) rewrite still = same kept
  same (pass equal kept) rewrite equal = same kept
