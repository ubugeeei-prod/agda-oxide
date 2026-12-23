{-# OPTIONS --safe --without-K #-}

module block_frames where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

infixr 5 _++_

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

module _ (Fixities Declaration : Set) where

  -- What the declarations of a block can see, and what waits for a later one.
  record State : Set where
    constructor state
    field
      fixities : Fixities
      delayed : List Declaration

  open State using (fixities; delayed)

  -- The block sees its own fixities and starts with its own queue.
  enter : Fixities → List Declaration → State → State
  enter own queued _ = state own queued

  -- A keyword block shares the names of the block around it, so what still
  -- waits moves outwards. Any other block must have declared every target.
  close : Bool → State → State → Maybe State
  close _ outer (state _ []) = just outer
  close true outer (state _ waiting) =
    just (state (fixities outer) (waiting ++ delayed outer))
  close false _ (state _ (_ ∷ _)) = nothing

  -- A block whose queue is empty leaves nothing behind.
  restored : ∀ keyword outer own →
    close keyword outer (enter own [] outer) ≡ just outer
  restored true _ _ = refl
  restored false _ _ = refl

  -- Leaving a block always restores the fixities around it.
  restores-fixities : ∀ keyword outer inner {after} →
    close keyword outer inner ≡ just after → fixities after ≡ fixities outer
  restores-fixities true _ (state _ []) refl = refl
  restores-fixities false _ (state _ []) refl = refl
  restores-fixities true _ (state _ (_ ∷ _)) refl = refl

  -- A declaration still waiting at the end of a proper block is an error.
  refuses-waiting : ∀ outer own declaration rest →
    close false outer (state own (declaration ∷ rest)) ≡ nothing
  refuses-waiting _ _ _ _ = refl
