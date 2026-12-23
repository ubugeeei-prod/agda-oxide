{-# OPTIONS --safe --without-K #-}

module clauses_checked_bodies where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Each clause is checked under its own patterns before the case tree is
-- built. An earlier clause's split does not refine a later clause's body.
module OwnContext where
  data Empty : Set where

  data Dec (P : Set) : Set where
    yes : P → Dec P
    no : (P → Empty) → Dec P

  record Two : Set where
    constructor _,_
    field
      first second : ℕ

  -- In the shared branch the first clause unified c with c′. The second
  -- clause keeps them apart, so its pattern lambda needs no K.
  decide-two : ∀ {c c′ p p′ : ℕ} → Dec (c ≡ c′) → Dec (p ≡ p′) →
    Dec (_≡_ {A = Two} (c , p) (c′ , p′))
  decide-two (yes refl) (yes refl) = yes refl
  decide-two (yes _) (no ne) = no (λ { refl → ne refl })
  decide-two (no ne) _ = no (λ { refl → ne refl })

  -- The clauses of a with-function are checked the same way.
  decide-lists : ((x y : ℕ) → Dec (x ≡ y)) → (xs ys : List ℕ) → Dec (xs ≡ ys)
  decide-lists eq [] [] = yes refl
  decide-lists eq [] (d ∷ ds) = no (λ ())
  decide-lists eq (c ∷ cs) [] = no (λ ())
  decide-lists eq (c ∷ cs) (d ∷ ds) with eq c d | decide-lists eq cs ds
  ... | yes refl | yes refl = yes refl
  ... | no ¬p | _ = no (λ { refl → ¬p refl })
  ... | yes p | no ¬q = no (λ { refl → ¬q refl })

-- A body checked in the clause's own context is reused at a leaf by replacing
-- its variables. Evaluating the result agrees with evaluating the body where
-- each variable has the value of its replacement.
module Substitution (Value : Set) (_·ᵛ_ : Value → Value → Value) where
  data Term : Set where
    var : ℕ → Term
    _·_ : Term → Term → Term

  eval : (ℕ → Value) → Term → Value
  eval ρ (var slot) = ρ slot
  eval ρ (fn · argument) = eval ρ fn ·ᵛ eval ρ argument

  substitute : (ℕ → Term) → Term → Term
  substitute image (var slot) = image slot
  substitute image (fn · argument) =
    substitute image fn · substitute image argument

  agrees : ∀ image ρ term →
    eval ρ (substitute image term) ≡ eval (λ slot → eval ρ (image slot)) term
  agrees image ρ (var slot) = refl
  agrees image ρ (fn · argument)
    rewrite agrees image ρ fn | agrees image ρ argument = refl
