{-# OPTIONS --safe --without-K #-}

module metas_records where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- A metavariable whose type is a record with eta-equality is replaced by the
-- record's constructor applied to metavariables for the fields. Nothing is
-- guessed by that: every value of the record has this form.

record Unit : Set where
  constructor unit

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open _×_ using (fst; snd)

-- A record without fields has one value, so the metavariable is solved,
unit-unique : (x : Unit) → x ≡ unit
unit-unique x = refl

-- through records of such records as well,
units-unique : (x : Unit × (Unit × Unit)) → x ≡ (unit , (unit , unit))
units-unique x = refl

-- and for any other record the expansion loses no solution.
expand : ∀ {A B : Set} (x : A × B) → x ≡ (fst x , snd x)
expand x = refl

-- The result of a unary function can be expanded before composing it.
-- Its second component keeps the type indexed by the first component.
expand-composite : ∀ {X A C : Set} {B : A → Set}
                   (f : Σ A B → C) (g : X → Σ A B)
                 → (λ x → f (g x))
                 ≡ (λ x → f (Σ.fst (g x) , Σ.snd (g x)))
expand-composite f g = refl

-- A function into a singleton is known pointwise, so the checker can
-- synthesize the lambda for an omitted term.
unit-function : ℕ → Unit × Unit
unit-function = _

unit-function-β : (n : ℕ) → unit-function n ≡ (unit , unit)
unit-function-β n = refl
