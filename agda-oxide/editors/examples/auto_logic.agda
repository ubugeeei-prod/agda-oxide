-- Propositional logic by proof search.
--
-- Under the propositions-as-types reading, `A → B` is implication,
-- `A × B` conjunction, `A ⊎ B` disjunction and `⊥` falsehood; `¬ A` is
-- `A → ⊥`. A tautology of intuitionistic logic is a type with a
-- program, and auto finds many of them.

module auto_logic where

infix 3 ¬_
infixr 2 _×_
infixr 1 _⊎_

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open _×_ using (fst; snd)

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

module _ {A B C : Set} where

  -- 1. The combinator K: A → B → A.
  K : A → B → A
  K = ?

  -- 2. The combinator S.
  S : (A → B → C) → (A → B) → A → C
  S = ?

  -- 3. Conjunction is commutative.
  ×-comm : A × B → B × A
  ×-comm = ?

  -- 4. Modus ponens inside a conjunction.
  modusPonens : (A → B) × A → B
  modusPonens = ?

  -- 5. A proposition implies its double negation.
  ¬¬-intro : A → ¬ ¬ A
  ¬¬-intro = ?

  -- 6. Contraposition.
  contraposition : (A → B) → ¬ B → ¬ A
  contraposition = ?

  -- 7. Triple negation reduces to single negation.
  ¬¬¬-elim : ¬ ¬ ¬ A → ¬ A
  ¬¬¬-elim = ?

  -- 8. One of De Morgan's laws: if neither holds, their disjunction fails.
  --    Auto needs a case split on the disjunction: split on `s` first.
  deMorgan : ¬ A × ¬ B → ¬ (A ⊎ B)
  deMorgan p s = {! s !}

  -- 9. Disjunction introduced on the right.
  ⊎-intro : B → A ⊎ B
  ⊎-intro = ?
