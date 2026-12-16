{-# OPTIONS --safe --without-K #-}

module goal_explore where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of an explore handle: a part of a goal followed by steps. A
-- handle the server gives for a result is the request's handle with the
-- action appended, so replaying it reaches the same term, and exploring
-- nests by appending. goal_explore_test.ml and interaction_test.ml check
-- the native handles; this model does not prove them.

data Action : Set where
  normalise implicit unfold type : Action

data Step : Set where
  atom : Nat → Step
  act : Action → Step

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- The handle of an action's result, and of one of its spans.
result : List Step → Action → List Step
result steps action = steps ++ (act action ∷ [])

span : List Step → Nat → List Step
span steps index = steps ++ (atom index ∷ [])

-- Replaying a step list one step at a time.
replay : {S : Set} → (S → Step → S) → S → List Step → S
replay f s [] = s
replay f s (x ∷ xs) = replay f (f s x) xs

replay-++ : {S : Set} (f : S → Step → S) (s : S) (xs ys : List Step) →
            replay f s (xs ++ ys) ≡ replay f (replay f s xs) ys
replay-++ f s [] ys = refl
replay-++ f s (x ∷ xs) ys = replay-++ f (f s x) xs ys

-- Exploring a result's span continues from the result itself.
nests : {S : Set} (f : S → Step → S) (s : S) (steps : List Step) (a : Action) (n : Nat) →
        replay f s (span (result steps a) n) ≡ f (replay f s (result steps a)) (atom n)
nests f s steps a n = replay-++ f s (result steps a) (atom n ∷ [])
