{-# OPTIONS --safe --without-K #-}

module test_modules where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The audit visits the modules of a stanza from its roots. This models the
-- visit over any modules, with the references of each module as a list, and
-- proves that it finds exactly the modules that a root reaches.

infixr 5 _++_

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

infix 4 _∈_

data _∈_ {A : Set} (x : A) : List A → Set where
  here : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

data Either (A B : Set) : Set where
  left : A → Either A B
  right : B → Either A B

split : {A : Set} {x : A} (xs : List A) {ys : List A} →
  x ∈ (xs ++ ys) → Either (x ∈ xs) (x ∈ ys)
split [] at = right at
split (y ∷ xs) here = left here
split (y ∷ xs) (there at) with split xs at
... | left in-xs = left (there in-xs)
... | right in-ys = right in-ys

in-left : {A : Set} {x : A} {xs : List A} (ys : List A) →
  x ∈ xs → x ∈ (xs ++ ys)
in-left ys here = here
in-left ys (there at) = there (in-left ys at)

in-right : {A : Set} {x : A} (xs : List A) {ys : List A} →
  x ∈ ys → x ∈ (xs ++ ys)
in-right [] at = at
in-right (y ∷ xs) at = there (in-right xs at)

module _ {Module : Set} (references : Module → List Module) where

  -- A module runs when it is a root or a module that runs refers to it.
  data Runs (roots : List Module) : Module → Set where
    root : ∀ {m} → m ∈ roots → Runs roots m
    referred : ∀ {m n} → Runs roots m → n ∈ references m → Runs roots n

  -- [Visit reached queue result]: the steps of the audit's loop.
  data Visit : List Module → List Module → List Module → Set where
    done : ∀ {reached} → Visit reached [] reached
    again : ∀ {reached m queue result} →
      m ∈ reached → Visit reached queue result → Visit reached (m ∷ queue) result
    new : ∀ {reached m queue result} →
      Visit (m ∷ reached) (references m ++ queue) result →
      Visit reached (m ∷ queue) result

  -- Only modules that run are reached.
  sound : ∀ {roots reached queue result} → Visit reached queue result →
    (∀ {m} → m ∈ reached → Runs roots m) →
    (∀ {m} → m ∈ queue → Runs roots m) →
    ∀ {m} → m ∈ result → Runs roots m
  sound done runs queued at = runs at
  sound (again _ visit) runs queued at =
    sound visit runs (λ later → queued (there later)) at
  sound {roots} (new {reached} {m} {queue} visit) runs queued at =
    sound visit runs′ queued′ at
    where
    runs′ : ∀ {n} → n ∈ (m ∷ reached) → Runs roots n
    runs′ here = queued here
    runs′ (there before) = runs before
    queued′ : ∀ {n} → n ∈ (references m ++ queue) → Runs roots n
    queued′ next with split (references m) next
    ... | left reference = referred (queued here) reference
    ... | right later = queued (there later)

  keeps : ∀ {reached queue result} → Visit reached queue result →
    ∀ {m} → m ∈ reached → m ∈ result
  keeps done at = at
  keeps (again _ visit) at = keeps visit at
  keeps (new visit) at = keeps visit (there at)

  drains : ∀ {reached queue result} → Visit reached queue result →
    ∀ {m} → m ∈ queue → m ∈ result
  drains (again seen visit) here = keeps visit seen
  drains (again _ visit) (there later) = drains visit later
  drains (new visit) here = keeps visit here
  drains (new {m = m} visit) (there later) =
    drains visit (in-right (references m) later)

  -- What the visit adds, it adds with its references.
  closes : ∀ {reached queue result} → Visit reached queue result →
    ∀ {m} → m ∈ result →
    Either (m ∈ reached) (∀ {n} → n ∈ references m → n ∈ result)
  closes done at = left at
  closes (again _ visit) at = closes visit at
  closes (new {queue = queue} visit) at with closes visit at
  ... | right closed = right closed
  ... | left here = right (λ reference → drains visit (in-left queue reference))
  ... | left (there before) = left before

  -- Every module that runs is reached, so a reported module never runs.
  complete : ∀ {roots result} → Visit [] roots result →
    ∀ {m} → Runs roots m → m ∈ result
  complete visit (root at) = drains visit at
  complete visit (referred runs reference)
    with closes visit (complete visit runs)
  ... | right closed = closed reference
  ... | left ()

-- Reading the stanzas and collecting the references of a source are covered
-- by the executable cases, and so is that the loop ends.
