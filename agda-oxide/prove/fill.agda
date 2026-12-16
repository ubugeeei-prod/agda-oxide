{-# OPTIONS --safe --without-K #-}
module fill where

-- A model of the candidate filter in fill.ml. The search proposes
-- candidates in its ranking; `run` checks at most `budget` of them, in
-- order, and keeps those the checker accepts. `accepts` stands for one
-- complete check of the document with the candidate's text in place of
-- the goal and every other goal an opaque constant.
--
-- The proofs show that every published fill is one the checker accepted,
-- that fills keep the search's order and come from its proposals, and that
-- no more than `budget` checks decide them. They do not cover the search,
-- the renderer, the checker itself, or the opaque constants.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data All {C : Set} (P : C → Set) : List C → Set where
  []  : All P []
  _∷_ : ∀ {c cs} → P c → All P cs → All P (c ∷ cs)

-- `kept ⊑ proposed`: kept is proposed with some elements left out.
data _⊑_ {C : Set} : List C → List C → Set where
  done : [] ⊑ []
  keep : ∀ {c kept proposed} → kept ⊑ proposed → (c ∷ kept) ⊑ (c ∷ proposed)
  skip : ∀ {c kept proposed} → kept ⊑ proposed → kept ⊑ (c ∷ proposed)

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

length : ∀ {C : Set} → List C → Nat
length [] = zero
length (c ∷ cs) = suc (length cs)

------------------------------------------------------------------------
-- The filter, as the fold in `run`

checked : ∀ {C : Set} → (C → Bool) → Nat → List C → List C
decide : ∀ {C : Set} → (C → Bool) → Nat → C → List C → Bool → List C

checked accepts zero proposals = []
checked accepts (suc budget) [] = []
checked accepts (suc budget) (c ∷ cs) = decide accepts budget c cs (accepts c)

decide accepts budget c cs true = c ∷ checked accepts budget cs
decide accepts budget c cs false = checked accepts budget cs

------------------------------------------------------------------------
-- Every published fill was accepted

Accepted : ∀ {C : Set} → (C → Bool) → C → Set
Accepted accepts c = accepts c ≡ true

sound : ∀ {C : Set} (accepts : C → Bool) budget proposals →
        All (Accepted accepts) (checked accepts budget proposals)
sound-decide : ∀ {C : Set} (accepts : C → Bool) budget c cs (verdict : Bool) →
               accepts c ≡ verdict →
               All (Accepted accepts) (decide accepts budget c cs verdict)

sound accepts zero proposals = []
sound accepts (suc budget) [] = []
sound accepts (suc budget) (c ∷ cs) = sound-decide accepts budget c cs (accepts c) refl

sound-decide accepts budget c cs true verdict = verdict ∷ sound accepts budget cs
sound-decide accepts budget c cs false verdict = sound accepts budget cs

------------------------------------------------------------------------
-- Fills are proposals, in the search's order

empty-prefix : ∀ {C : Set} (proposals : List C) → [] ⊑ proposals
empty-prefix [] = done
empty-prefix (c ∷ cs) = skip (empty-prefix cs)

ordered : ∀ {C : Set} (accepts : C → Bool) budget proposals →
          checked accepts budget proposals ⊑ proposals
ordered-decide : ∀ {C : Set} (accepts : C → Bool) budget c cs (verdict : Bool) →
                 decide accepts budget c cs verdict ⊑ (c ∷ cs)

ordered accepts zero proposals = empty-prefix proposals
ordered accepts (suc budget) [] = done
ordered accepts (suc budget) (c ∷ cs) = ordered-decide accepts budget c cs (accepts c)

ordered-decide accepts budget c cs true = keep (ordered accepts budget cs)
ordered-decide accepts budget c cs false = skip (ordered accepts budget cs)

------------------------------------------------------------------------
-- At most `budget` checks decide the fills

step-right : ∀ {m n} → m ≤ n → m ≤ suc n
step-right z≤n = z≤n
step-right (s≤s below) = s≤s (step-right below)

bounded : ∀ {C : Set} (accepts : C → Bool) budget proposals →
          length (checked accepts budget proposals) ≤ budget
bounded-decide : ∀ {C : Set} (accepts : C → Bool) budget c cs (verdict : Bool) →
                 length (decide accepts budget c cs verdict) ≤ suc budget

bounded accepts zero proposals = z≤n
bounded accepts (suc budget) [] = z≤n
bounded accepts (suc budget) (c ∷ cs) = bounded-decide accepts budget c cs (accepts c)

bounded-decide accepts budget c cs true = s≤s (bounded accepts budget cs)
bounded-decide accepts budget c cs false = step-right (bounded accepts budget cs)

------------------------------------------------------------------------
-- A checker that refuses everything publishes nothing

refuse : ∀ {C : Set} → C → Bool
refuse c = false

nothing-refused : ∀ {C : Set} budget (proposals : List C) →
                  checked refuse budget proposals ≡ []
nothing-refused zero proposals = refl
nothing-refused (suc budget) [] = refl
nothing-refused (suc budget) (c ∷ cs) = nothing-refused budget cs
