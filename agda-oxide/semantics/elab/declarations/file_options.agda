{-# OPTIONS --safe --without-K #-}

module file_options where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Of a module's options only two matter here: whether it is safe and whether
-- it uses an unsafe feature. A flag turns one of them on or off.

record Options : Set where
  constructor options
  field
    safe unsafe-feature : Bool

data Flag : Set where
  set-safe set-feature : Bool → Flag

data Result : Set where
  accepted : Options → Result
  refused : Result

set : Flag → Options → Options
set (set-safe on) (options _ feature) = options on feature
set (set-feature on) (options safe _) = options safe on

-- Check the options after every flag.
check : Options → Result
check (options true true) = refused
check opts = accepted opts

apply : Options → List Flag → Result
apply opts [] = accepted opts
apply opts (flag ∷ flags) with check (set flag opts)
... | refused = refused
... | accepted next = apply next flags

data Consistent : Options → Set where
  not-safe : ∀ {feature} → Consistent (options false feature)
  no-feature : ∀ {safe} → Consistent (options safe false)

check-consistent : ∀ opts {next} → check opts ≡ accepted next → Consistent next
check-consistent (options true true) ()
check-consistent (options true false) refl = no-feature
check-consistent (options false _) refl = not-safe

-- Options that are accepted never combine safety with an unsafe feature.
apply-consistent : ∀ opts flags {final} → Consistent opts →
  apply opts flags ≡ accepted final → Consistent final
apply-consistent opts [] consistent refl = consistent
apply-consistent opts (flag ∷ flags) consistent eq
  with check (set flag opts) | check-consistent (set flag opts)
... | refused | _ with eq
...   | ()
apply-consistent opts (flag ∷ flags) consistent eq
  | accepted next | next-consistent =
    apply-consistent next flags (next-consistent refl) eq

-- A later flag cannot take back a refused setting.
_ : apply (options true false) (set-feature true ∷ set-feature false ∷ [])
      ≡ refused
_ = refl

-- Library files, option names, and warnings are covered by the executable
-- cases.
