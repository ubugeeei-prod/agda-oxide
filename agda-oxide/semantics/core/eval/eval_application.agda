{-# OPTIONS --safe --without-K #-}

module eval_application where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- Applying the remaining spine to the result of a consumed prefix
-- agrees with applying the full spine in source order. The binary
-- operation need not be associative.
module Spine (Value : Set) (apply : Value → Value → Value) where
  run : Value → List Value → Value
  run f [] = f
  run f (x ∷ xs) = run (apply f x) xs

  append : List Value → List Value → List Value
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  resume : ∀ f xs ys → run (run f xs) ys ≡ run f (append xs ys)
  resume f [] ys = refl
  resume f (x ∷ xs) ys = resume (apply f x) xs ys

-- A solved metavariable applied to its own context. [run] gives the weak
-- head for a solution under a key: the arity, the inference mode and the
-- retraction count, which fixes every other solution it can read. A saved
-- instance is used only when its solution and key match the request.
module Instances (Solution Key Head : Set) (run : Solution → Key → Head) where
  open import Agda.Builtin.Maybe using (Maybe; just; nothing)

  sym : {x y : Head} → x ≡ y → y ≡ x
  sym refl = refl

  record Instance : Set where
    constructor saved
    field
      solution : Solution
      key : Key
      forced : Head
      done : run solution key ≡ forced

  data Same (s : Solution) (k : Key) (i : Instance) : Set where
    same : Instance.solution i ≡ s → Instance.key i ≡ k → Same s k i

  module Lookup (match : ∀ s k i → Maybe (Same s k i)) where
    force : Solution → Key → Maybe Instance → Head
    force s k nothing = run s k
    force s k (just i) with match s k i
    ... | just _ = Instance.forced i
    ... | nothing = run s k

    agrees : ∀ s k cached → force s k cached ≡ run s k
    agrees s k nothing = refl
    agrees s k (just i) with match s k i
    ... | just (same refl refl) = sym (Instance.done i)
    ... | nothing = refl
