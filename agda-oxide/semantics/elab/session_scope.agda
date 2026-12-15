{-# OPTIONS --safe --without-K #-}

module session_scope where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import session_entities using (Kind; constructs; projects; defines; shared; shares)

-- A name may also be taken where the block stands: declared in a block around
-- it, or brought in by opening a module. What the name stands for there
-- decides whether a declaration may take it. The scope itself is not modeled;
-- a lookup in it is the `Maybe Kind` below.

infixr 5 _∨_

_∨_ : Bool → Bool → Bool
true ∨ _ = true
false ∨ b = b

¬ᵇ_ : Bool → Bool
¬ᵇ true = false
¬ᵇ false = true

-- A name in scope is in the way, except inside a let, which may shadow it.
taken : Bool → Maybe Kind → Bool
taken _ nothing = false
taken inside-let (just _) = ¬ᵇ inside-let

-- Whether a declaration may take a name that stands for `found` where it is
-- written, and that its own block has `declared` or not.
admits : Bool → Maybe Kind → Bool → Kind → Bool
admits inside-let found declared naming =
  shared found naming ∨ ¬ᵇ (taken inside-let found ∨ declared)

∨-false : ∀ b → b ∨ false ≡ b
∨-false true = refl
∨-false false = refl

∨-true : ∀ b → b ∨ true ≡ true
∨-true true = refl
∨-true false = refl

-- A name that stands for nothing and is new to the block is admitted.
admits-free : ∀ inside-let naming → admits inside-let nothing false naming ≡ true
admits-free inside-let naming = refl

-- Outside a let, a name in scope is admitted exactly when it is shared.
admits-outside : ∀ found declared naming →
  admits false (just found) declared naming ≡ shares found naming
admits-outside found declared naming = ∨-false (shares found naming)

-- Nothing takes the name of a definition,
definition-refuses : ∀ declared naming →
  admits false (just defines) declared naming ≡ false
definition-refuses declared naming = refl

-- and a definition takes no name that is in scope.
definition-refused : ∀ found declared →
  admits false (just found) declared defines ≡ false
definition-refused defines declared = refl
definition-refused constructs declared = refl
definition-refused projects declared = refl

-- Inside a let only what the let itself declared is in the way.
admits-let : ∀ found naming → admits true found false naming ≡ true
admits-let nothing naming = refl
admits-let (just found) naming = ∨-true (shares found naming)

refuses-let : ∀ naming → admits true nothing true naming ≡ false
refuses-let naming = refl
