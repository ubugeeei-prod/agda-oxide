{-# OPTIONS --safe --without-K #-}

module usage_warnings where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A client's source is a list of positions. For each name with a usage
-- warning, a test tells whether the name is written at a position.

infixr 5 _or_

_or_ : Bool → Bool → Bool
true or _ = true
false or b = b

or-swap : ∀ a b c → a or (b or c) ≡ b or (a or c)
or-swap true true c = refl
or-swap true false c = refl
or-swap false b c = refl

or-assoc : ∀ a b c → (a or b) or c ≡ a or (b or c)
or-assoc true b c = refl
or-assoc false b c = refl

or-false : ∀ a → a or false ≡ a
or-false true = refl
or-false false = refl

module _ {Position : Set} where

  Name : Set
  Name = Position → Bool

  mentions : Name → List Position → Bool
  mentions name [] = false
  mentions name (p ∷ source) = name p or mentions name source

  written-at : List Name → Name
  written-at [] p = false
  written-at (name ∷ names) p = name p or written-at names p

  -- One pass over the source, trying every name at each position.
  mentions-any : List Name → List Position → Bool
  mentions-any names = mentions (written-at names)

  -- One pass over the source for every name.
  each : List Name → List Position → Bool
  each [] source = false
  each (name ∷ names) source = mentions name source or each names source

  mentions-or : ∀ (f g : Name) source →
    mentions (λ p → f p or g p) source ≡ mentions f source or mentions g source
  mentions-or f g [] = refl
  mentions-or f g (p ∷ source)
    rewrite mentions-or f g source
          | or-assoc (f p) (g p) (mentions f source or mentions g source)
          | or-assoc (f p) (mentions f source) (g p or mentions g source)
          | or-swap (g p) (mentions f source) (mentions g source) = refl

  mentions-none : ∀ source → mentions (λ _ → false) source ≡ false
  mentions-none [] = refl
  mentions-none (_ ∷ source) = mentions-none source

  -- The single pass finds a name exactly when the separate passes do.
  one-pass : ∀ names source → mentions-any names source ≡ each names source
  one-pass [] source = mentions-none source
  one-pass (name ∷ names) source
    rewrite mentions-or name (written-at names) source
          | one-pass names source = refl

-- Work limits, scoping, and the messages are covered by the executable cases.
