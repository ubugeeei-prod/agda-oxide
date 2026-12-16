-- Auto writes programs whose types leave no choice.
--
-- Auto (Ctrl+C Ctrl+A) searches for an expression of the goal's type
-- built from the context, constructors and definitions in scope, and
-- keeps only candidates the checker accepts. When a type is polymorphic
-- enough, the only well-typed program is the intended one, so auto writes
-- whole definitions, including the lambdas.
--
-- Try auto on every hole below before reading the hints.

module auto_programs where

open import Agda.Builtin.List using (List; []; _∷_)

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

  -- 1. The identity: the only value of type `A` in sight is `x`.
  identity : A → A
  identity x = ?

  -- 2. Composition: auto finds `g (f x)`.
  compose : (B → C) → (A → B) → A → C
  compose g f x = ?

  -- 3. A whole definition: auto introduces the three arguments itself.
  compose′ : (B → C) → (A → B) → A → C
  compose′ = ?

  -- 4. Pairs: auto projects and rebuilds.
  swap : A × B → B × A
  swap p = ?

  -- 5. Currying and uncurrying.
  curry : (A × B → C) → A → B → C
  curry f a b = ?

  uncurry : (A → B → C) → A × B → C
  uncurry f p = ?

  -- 6. Function application, flipped.
  flip : (A → B → C) → B → A → C
  flip = ?

  -- 7. Sums need a case split first: auto does not split. Split on `s`,
  --    then auto fills each clause.
  mirror : A ⊎ B → B ⊎ A
  mirror s = {! s !}

  -- 8. After splitting a list, auto fills the `[]` case. The `x ∷ xs`
  --    case needs recursion: auto proposes the first list that checks,
  --    which is not `map`. Types alone do not determine this one.
  map : (A → B) → List A → List B
  map f xs = {! xs !}
