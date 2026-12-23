{-# OPTIONS --safe --without-K #-}

module reflected_lambdas where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A pattern lambda registers a callback for each clause body. The callbacks
-- belong to the auxiliary function that consumes them. The enclosing
-- definition gets back exactly the callbacks it had, whether or not the
-- auxiliary is accepted.
module ScopedCallbacks (Callback Term : Set) where

  data Outcome (A : Set) : Set where
    accepted : A → Outcome A
    refused : Outcome A

  record Run (A : Set) : Set where
    constructor _,_
    field
      outcome : Outcome A
      callbacks : List Callback

  open Run using (outcome; callbacks)

  Check : Set → Set
  Check A = List Callback → Run A

  scoped : {A : Set} → Check A → Check A
  scoped define saved = outcome (define saved) , saved

  register : List Callback → Check Term → Check Term
  register [] define saved = define saved
  register (new ∷ rest) define saved = register rest define (new ∷ saved)

  restores : ∀ {A} (define : Check A) saved →
    callbacks (scoped define saved) ≡ saved
  restores define saved = refl

  same-outcome : ∀ {A} (define : Check A) saved →
    outcome (scoped define saved) ≡ outcome (define saved)
  same-outcome define saved = refl

  restores-registered : ∀ new define saved →
    callbacks (scoped (register new define) saved) ≡ saved
  restores-registered new define saved = refl
