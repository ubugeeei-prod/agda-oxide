{-# OPTIONS --safe --without-K #-}

module lambda_deferral where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

infixr 5 _++_

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- The metavariables of a lambda's branches, each true once it is solved.
-- The declaration around the lambda can solve more of them.

settled : List Bool → Bool
settled [] = true
settled (true ∷ metas) = settled metas
settled (false ∷ metas) = false

data Outcome : Set where
  accepted : List Bool → Outcome
  refused : Outcome

-- A lambda that defers hands its metavariables on. Any other is accepted
-- only when all of them are solved, and leaves nothing.
branches : (defers : Bool) → List Bool → Outcome
branches true metas = accepted metas
branches false metas with settled metas
... | true = accepted []
... | false = refused

enclosing : List Bool → Outcome → Bool
enclosing own (accepted handed) = settled (handed ++ own)
enclosing own refused = false

settled-both : ∀ metas own →
  settled (metas ++ own) ≡ true → settled own ≡ true
settled-both [] own both = both
settled-both (true ∷ metas) own both = settled-both metas own both

settled-first : ∀ metas own →
  settled (metas ++ own) ≡ true → settled metas ≡ true
settled-first [] own both = refl
settled-first (true ∷ metas) own both = settled-first metas own both

settled-join : ∀ metas own → settled metas ≡ true → settled own ≡ true →
  settled (metas ++ own) ≡ true
settled-join [] own _ rest = rest
settled-join (true ∷ metas) own first rest = settled-join metas own first rest

-- Deferring never accepts a metavariable that stays unsolved.
sound : ∀ defers metas own →
  enclosing own (branches defers metas) ≡ true → settled metas ≡ true
sound true metas own done = settled-first metas own done
sound false metas own done with settled metas
... | true = refl

-- Where nothing is open, deferring makes no difference.
same : ∀ metas own → settled metas ≡ true → settled own ≡ true →
  enclosing own (branches true metas) ≡ enclosing own (branches false metas)
same metas own first rest
  rewrite first | settled-join metas own first rest | rest = refl
