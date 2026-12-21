{-# OPTIONS --safe --without-K #-}

module definitions where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

open import definition_clauses public
  using ( module LaterClause; Type; arity; close; size; arity-close; after
        ; after-close; close-empty; _++_; close-++; ι; _⇒_ )
open import definition_body public
  using ( Witness; Claim; use-local; use-local-β; use-named; use-named-β
        ; module NestedPoint; witness; module Named )

-- Each new binding is visible in the next binding's right-hand side.
-- Its own right-hand side still reads the surrounding variable.
record Pair : Set where
  constructor pair
  field first second : ℕ

from-pattern : ℕ → ℕ
from-pattern x =
  let pair x _ = pair (suc x) zero
      pair next _ = pair x zero
  in next

pattern-shadow : ∀ x → from-pattern x ≡ suc x
pattern-shadow x = refl

from-name : ℕ → ℕ
from-name x =
  let x = suc x
      next = x
  in next

name-shadow : ∀ x → from-name x ≡ suc x
name-shadow x = refl

-- A named field module closes over the argument before the projection
-- and the argument after it, in the same order as the field helper.
record Operator : Set where
  field apply : ℕ → ℕ

module Addition where
  add : ℕ → Operator
  add n .Operator.apply m = result module Field where
    result : ℕ
    result = n + m

field-application : ∀ n m → Addition.Field.result n m ≡ Operator.apply (Addition.add n) m
field-application n m = refl

-- An irrelevant local value can depend on an irrelevant field. Only
-- the visible component determines the result up to definitional equality.
record Bounded : Set where
  constructor bounded
  field
    value : ℕ
    .bound : ℕ

advance : Bounded → Bounded
advance (bounded n p) =
  let .q : ℕ
      q = suc p
  in bounded (suc n) q

advance-visible : ∀ n p → advance (bounded n p) ≡ bounded (suc n) zero
advance-visible n p = refl

-- The right-hand side sees the constructor. The body sees a natural.
module ConstructorLet where
  data Kind : Set where
    tm lvl : Kind

  choose : Kind → ℕ
  choose tm = suc zero
  choose lvl = zero

  chosen : ℕ
  chosen = let tm = choose tm in tm

  chosen-value : chosen ≡ suc zero
  chosen-value = refl

-- A typed let may change the type of an enclosing variable. Its own
-- right-hand side still refers to that variable. The next binding
-- receives the result, including when it shadows the same name again.
module SequentialLet {A B C : Set} (f : A → B) (g : B → C) where
  run : A → C
  run x =
    let x : B
        x = f x
        x : C
        x = g x
    in x

  composed : (x : A) → run x ≡ g (f x)
  composed x = refl
