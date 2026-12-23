{-# OPTIONS --safe --without-K #-}

module concrete_dump where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; _<_)

-- The parser keeps the fields of a record expression apart from its module
-- assignments. The dump merges them by the position of their first token.
data Entry : Set where
  field-at module-at : Nat → Entry

mutual
  entries : List Nat → List Nat → List Entry
  entries [] [] = []
  entries [] (m ∷ modules) = module-at m ∷ entries [] modules
  entries (f ∷ fields) modules = before f fields modules

  before : Nat → List Nat → List Nat → List Entry
  before f fields [] = field-at f ∷ entries fields []
  before f fields (m ∷ modules) = choose (f < m) f fields m modules

  choose : Bool → Nat → List Nat → Nat → List Nat → List Entry
  choose true f fields m modules = field-at f ∷ entries fields (m ∷ modules)
  choose false f fields m modules = module-at m ∷ before f fields modules

fields-of : List Entry → List Nat
fields-of [] = []
fields-of (field-at f ∷ rest) = f ∷ fields-of rest
fields-of (module-at _ ∷ rest) = fields-of rest

modules-of : List Entry → List Nat
modules-of [] = []
modules-of (field-at _ ∷ rest) = modules-of rest
modules-of (module-at m ∷ rest) = m ∷ modules-of rest

-- The merge prints every field once and in order, and invents none.
mutual
  keeps-fields : ∀ fields modules →
    fields-of (entries fields modules) ≡ fields
  keeps-fields [] [] = refl
  keeps-fields [] (m ∷ modules) = keeps-fields [] modules
  keeps-fields (f ∷ fields) modules = before-fields f fields modules

  before-fields : ∀ f fields modules →
    fields-of (before f fields modules) ≡ f ∷ fields
  before-fields f fields [] rewrite keeps-fields fields [] = refl
  before-fields f fields (m ∷ modules) with f < m
  ... | true rewrite keeps-fields fields (m ∷ modules) = refl
  ... | false = before-fields f fields modules

-- The same holds for the module assignments.
mutual
  keeps-modules : ∀ fields modules →
    modules-of (entries fields modules) ≡ modules
  keeps-modules [] [] = refl
  keeps-modules [] (m ∷ modules) rewrite keeps-modules [] modules = refl
  keeps-modules (f ∷ fields) modules = before-modules f fields modules

  before-modules : ∀ f fields modules →
    modules-of (before f fields modules) ≡ modules
  before-modules f fields [] = keeps-modules fields []
  before-modules f fields (m ∷ modules) with f < m
  ... | true = keeps-modules fields (m ∷ modules)
  ... | false rewrite before-modules f fields modules = refl

-- record { a = x ; M ; b = y ; N }
_ : entries (1 ∷ 7 ∷ []) (5 ∷ 11 ∷ []) ≡
    field-at 1 ∷ module-at 5 ∷ field-at 7 ∷ module-at 11 ∷ []
_ = refl
