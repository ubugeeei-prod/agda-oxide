{-# OPTIONS --safe --without-K #-}

module session_types where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc)

-- Reading the sort of a function type reads its domain and its codomain.
-- The reader remembers the domains that it has read. This model has no
-- variables, metavariables or unreadable types, and does not bound the
-- number of remembered domains.

infixr 5 _⇒_

data Type : Set where
  base : Nat → Type
  _⇒_ : Type → Type → Type

module Reader
  (join : Nat → Nat → Nat)
  (same : Type → Type → Bool)
  (sound : ∀ a b → same a b ≡ true → a ≡ b)
  where

  sort : Type → Nat
  sort (base level) = suc level
  sort (a ⇒ b) = join (sort a) (sort b)

  record Entry : Set where
    constructor entry
    field
      type : Type
      level : Nat
      correct : level ≡ sort type

  data Found (a : Type) : Set where
    missing : Found a
    found : (level : Nat) → level ≡ sort a → Found a

  private
    trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
    trans refl p = p

    cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
    cong _ refl = refl

    cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y : A} {u v : B} →
      x ≡ y → u ≡ v → f x u ≡ f y v
    cong₂ _ refl refl = refl

  find : (a : Type) → List Entry → Found a
  find a [] = missing
  find a (entry b level p ∷ rest) with same b a | sound b a
  ... | true | equal = found level (trans p (cong sort (equal refl)))
  ... | false | _ = find a rest

  mutual
    typed : List Entry → Type → Nat
    typed read (base level) = suc level
    typed read (a ⇒ b) =
      join (component read a) (component (remember read a) b)

    -- The domains read so far, with [a] and its sort.
    remember : List Entry → Type → List Entry
    remember read a = entry a (component read a) (component-sort read a) ∷ read

    component : List Entry → Type → Nat
    component read a with find a read
    ... | found level _ = level
    ... | missing = typed read a

    -- Remembering domains does not change the sort that is read.
    typed-sort : ∀ read a → typed read a ≡ sort a
    typed-sort read (base level) = refl
    typed-sort read (a ⇒ b) =
      cong₂ join (component-sort read a) (component-sort (remember read a) b)

    component-sort : ∀ read a → component read a ≡ sort a
    component-sort read a with find a read
    ... | found level p = p
    ... | missing = typed-sort read a
