{-# OPTIONS --safe --without-K #-}

module block_steps where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A statement runs an action and keeps or drops its value. A block is a
-- list of statements with a result.
data Statement (Action : Set) : Set where
  then-do bind-to : Action → Statement Action

data Term (Action : Set) : Set where
  result : Action → Term Action
  _>>_ _>>=_ : Action → Term Action → Term Action

-- One step takes the first statement and leaves the rest as its operand.
step : {Action : Set} → Statement Action → Term Action → Term Action
step (then-do a) rest = a >> rest
step (bind-to a) rest = a >>= rest

block : {Action : Set} → List (Statement Action) → Action → Term Action
block [] r = result r
block (s ∷ ss) r = step s (block ss r)

action : {Action : Set} → Statement Action → Action
action (then-do a) = a
action (bind-to a) = a

written : {Action : Set} → List (Statement Action) → Action → List Action
written [] r = r ∷ []
written (s ∷ ss) r = action s ∷ written ss r

actions : {Action : Set} → Term Action → List Action
actions (result r) = r ∷ []
actions (a >> rest) = a ∷ actions rest
actions (a >>= rest) = a ∷ actions rest

prepend : {Action : Set} (a : Action) {xs ys : List Action} →
  xs ≡ ys → (a ∷ xs) ≡ (a ∷ ys)
prepend a refl = refl

-- The steps keep every action, in the order in which it is written.
keeps-actions : {Action : Set} (ss : List (Statement Action)) (r : Action) →
  actions (block ss r) ≡ written ss r
keeps-actions [] r = refl
keeps-actions (then-do a ∷ ss) r = prepend a (keeps-actions ss r)
keeps-actions (bind-to a ∷ ss) r = prepend a (keeps-actions ss r)
